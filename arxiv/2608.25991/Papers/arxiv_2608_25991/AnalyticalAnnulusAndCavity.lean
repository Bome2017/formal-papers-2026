module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huilong Ren, "Plasticity as Directional
   Stationarity: Yielding, Flow, and Hardening from One Functional", arXiv:2608.25991 (v1),
   https://arxiv.org/abs/2608.25991v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2608_25991.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Analytical Solutions: Hill-Type Annulus and Elastic--Plastic Cavity Expansion

Closed-form directional-stationarity solutions for the pressure-sensitive Hill-type annulus with
non-associated plastic tangent and for plane-strain elastic--plastic cylindrical cavity expansion
with independent strength and dilatancy parameters, formalizing Sections 4.3 and 4.4 of Huilong
Ren (`arXiv:2608.25991v1`) under standard Lean axioms.

## Main declarations

- Polar stress measures, Hill power-law annulus stresses, collapse pressure, regular limit as
  $\alpha \to 0$, and non-associated normalized tangent:
  `polarEquilibriumResidual`, `polarStressDiff`, `polarStressSum`, `hillPolarTangent`,
  `hillExponent`, `hillAnnulusRadialStress`, `hillAnnulusHoopStress`,
  `hillAnnulusCollapsePressure`, `hillLimitRadialStress`, `hillLimitHoopStress`,
  `hillLimitCollapsePressure`, `hillNonAssocNormalizedTangent`,
  `hillAnnulus_polarEquilibriumResidual`, `hillAnnulus_hillPolarForce`,
  `tendsto_hillAnnulusRadialStress_zero`, `tendsto_hillAnnulusCollapsePressure_zero`,
  `hillNonAssocNormalizedTangent_pairing`, `hillPolarFlow_dilatation`.
- Plane-strain elastic--plastic cavity expansion stresses, pressure--plastic-radius relation,
  displacement field, and plastic activity:
  `cavityElasticRadialStress`, `cavityElasticHoopStress`, `cavityElasticDisp`,
  `planeStrainRadialElastic`, `planeStrainHoopElastic`, `cavityPlasticRadialStress`,
  `cavityPlasticHoopStress`, `cavityPressureRatio`, `cavityFlowIndex`, `cavityCoeffC0`,
  `cavityCoeffA`, `cavityCoeffB`, `cavityPlasticDisp`, `cavityPlasticActivity`,
  `cavityPlastic_polarEquilibriumResidual`, `tendsto_cavityPressureRatio_zero`,
  `cavityPlasticActivity_nonneg`, `hasDerivAt_cavityPlasticDisp`,
  `cavityPlasticDisp_div_eq`, `cavityPlasticDisp_ode`, `cavityPlasticDisp_wall`.

## Source correspondence

- `main.tex` (`arXiv:2608.25991v1`):
  - Section 4.3: `\label{eq:ss_hill_equilibrium}`, `\label{fig:ss_analytical_hill}`.
  - Section 4.4: `\label{eq:ss_cavity_boundary}`, `\label{fig:ss_analytical_cavity}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_25991

open Filter

/-! ### 1. Definitions for the Hill-Type Annulus and Non-Associated Tangent -/

/-- Polar radial equilibrium residual $\frac{\mathrm{d}\sigma_r}{\mathrm{d}r} +
\frac{\sigma_r - \sigma_\theta}{r}$. -/
noncomputable def polarEquilibriumResidual (σr σθ : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv σr r + (σr r - σθ r) / r
theorem polarEquilibriumResidual_def (σr σθ : ℝ → ℝ) :
    polarEquilibriumResidual σr σθ = fun r ↦ deriv σr r + (σr r - σθ r) / r := by rfl
@[simp, grind =] theorem polarEquilibriumResidual_apply (σr σθ : ℝ → ℝ) (r : ℝ) :
    polarEquilibriumResidual σr σθ r = deriv σr r + (σr r - σθ r) / r := by rfl

/-- Polar stress difference $d = \sigma_\theta - \sigma_r$. -/
def polarStressDiff (σr σθ : ℝ) : ℝ := σθ - σr
theorem polarStressDiff_def : polarStressDiff = fun σr σθ ↦ σθ - σr := by rfl
@[simp, grind =] theorem polarStressDiff_apply (σr σθ : ℝ) :
    polarStressDiff σr σθ = σθ - σr := by rfl

/-- Polar stress sum $s = \sigma_\theta + \sigma_r$. -/
def polarStressSum (σr σθ : ℝ) : ℝ := σθ + σr
theorem polarStressSum_def : polarStressSum = fun σr σθ ↦ σθ + σr := by rfl
@[simp, grind =] theorem polarStressSum_apply (σr σθ : ℝ) :
    polarStressSum σr σθ = σθ + σr := by rfl

/-- Unscaled polar plastic tangent pair $(M_r, M_\theta) = (\beta - 1, \beta + 1)$. -/
def hillPolarTangent (β : ℝ) : ℝ × ℝ := (β - 1, β + 1)
theorem hillPolarTangent_def : hillPolarTangent = fun β ↦ (β - 1, β + 1) := by rfl
@[simp, grind =] theorem hillPolarTangent_apply (β : ℝ) :
    hillPolarTangent β = (β - 1, β + 1) := by rfl

/-- Pressure-sensitivity power exponent $m(\alpha) = \frac{2\alpha}{1 + \alpha}$. -/
noncomputable def hillExponent (α : ℝ) : ℝ := 2 * α / (1 + α)
theorem hillExponent_def : hillExponent = fun α ↦ 2 * α / (1 + α) := by rfl
@[simp, grind =] theorem hillExponent_apply (α : ℝ) :
    hillExponent α = 2 * α / (1 + α) := by rfl

/-- Radial stress in the fully plastic pressure-sensitive Hill-type annulus for $\alpha \neq 0$,
with outer boundary pressure $p_o$ at $r = b$. -/
noncomputable def hillAnnulusRadialStress (α k b po r : ℝ) : ℝ :=
  k / (2 * α) + (-po - k / (2 * α)) * b ^ hillExponent α * r ^ (-hillExponent α)
theorem hillAnnulusRadialStress_def (α k b po : ℝ) :
    hillAnnulusRadialStress α k b po = fun r ↦
      k / (2 * α) + (-po - k / (2 * α)) * b ^ hillExponent α * r ^ (-hillExponent α) := by rfl
@[simp, grind =] theorem hillAnnulusRadialStress_apply (α k b po r : ℝ) :
    hillAnnulusRadialStress α k b po r =
      k / (2 * α) + (-po - k / (2 * α)) * b ^ hillExponent α * r ^ (-hillExponent α) := by rfl

/-- Hoop stress in the fully plastic pressure-sensitive Hill-type annulus for $\alpha \neq 0$. -/
noncomputable def hillAnnulusHoopStress (α k b po r : ℝ) : ℝ :=
  (k + (1 - α) * hillAnnulusRadialStress α k b po r) / (1 + α)
theorem hillAnnulusHoopStress_def (α k b po : ℝ) :
    hillAnnulusHoopStress α k b po = fun r ↦
      (k + (1 - α) * hillAnnulusRadialStress α k b po r) / (1 + α) := by rfl
@[simp, grind =] theorem hillAnnulusHoopStress_apply (α k b po r : ℝ) :
    hillAnnulusHoopStress α k b po r =
      (k + (1 - α) * hillAnnulusRadialStress α k b po r) / (1 + α) := by rfl

/-- Internal collapse pressure $p_i$ of the pressure-sensitive Hill-type annulus for
$\alpha \neq 0$. -/
noncomputable def hillAnnulusCollapsePressure (α k a b po : ℝ) : ℝ :=
  -(k / (2 * α)) + (po + k / (2 * α)) * (b / a) ^ hillExponent α
theorem hillAnnulusCollapsePressure_def (α k a b : ℝ) :
    hillAnnulusCollapsePressure α k a b = fun po ↦
      -(k / (2 * α)) + (po + k / (2 * α)) * (b / a) ^ hillExponent α := by rfl
@[simp, grind =] theorem hillAnnulusCollapsePressure_apply (α k a b po : ℝ) :
    hillAnnulusCollapsePressure α k a b po =
      -(k / (2 * α)) + (po + k / (2 * α)) * (b / a) ^ hillExponent α := by rfl

/-- Classical Hill constant-stress-difference radial stress $k \ln(r / b) - p_o$. -/
noncomputable def hillLimitRadialStress (k b po r : ℝ) : ℝ := k * Real.log (r / b) - po
theorem hillLimitRadialStress_def (k b po : ℝ) :
    hillLimitRadialStress k b po = fun r ↦ k * Real.log (r / b) - po := by rfl
@[simp, grind =] theorem hillLimitRadialStress_apply (k b po r : ℝ) :
    hillLimitRadialStress k b po r = k * Real.log (r / b) - po := by rfl

/-- Classical Hill constant-stress-difference hoop stress $\sigma_r(r) + k$. -/
noncomputable def hillLimitHoopStress (k b po r : ℝ) : ℝ := hillLimitRadialStress k b po r + k
theorem hillLimitHoopStress_def (k b po : ℝ) :
    hillLimitHoopStress k b po = fun r ↦ hillLimitRadialStress k b po r + k := by rfl
@[simp, grind =] theorem hillLimitHoopStress_apply (k b po r : ℝ) :
    hillLimitHoopStress k b po r = hillLimitRadialStress k b po r + k := by rfl

/-- Classical Hill collapse pressure $p_o + k \ln(b / a)$. -/
noncomputable def hillLimitCollapsePressure (k a b po : ℝ) : ℝ := po + k * Real.log (b / a)
theorem hillLimitCollapsePressure_def (k a b : ℝ) :
    hillLimitCollapsePressure k a b = fun po ↦ po + k * Real.log (b / a) := by rfl
@[simp, grind =] theorem hillLimitCollapsePressure_apply (k a b po : ℝ) :
    hillLimitCollapsePressure k a b po = po + k * Real.log (b / a) := by rfl

/-- Work-normalized non-associated polar tangent
$\widehat{\mathbf{M}}_\beta = \frac{d + \alpha s}{d + \beta s} (\beta - 1, \beta + 1)$. -/
noncomputable def hillNonAssocNormalizedTangent (α β σr σθ : ℝ) : ℝ × ℝ :=
  let d := σθ - σr
  let s := σθ + σr
  ((d + α * s) / (d + β * s)) • (β - 1, β + 1)
theorem hillNonAssocNormalizedTangent_def (α β : ℝ) :
    hillNonAssocNormalizedTangent α β = fun σr σθ ↦
      (((σθ - σr) + α * (σθ + σr)) / ((σθ - σr) + β * (σθ + σr)) * (β - 1),
        ((σθ - σr) + α * (σθ + σr)) / ((σθ - σr) + β * (σθ + σr)) * (β + 1)) := by rfl
@[simp, grind =] theorem hillNonAssocNormalizedTangent_apply (α β σr σθ : ℝ) :
    hillNonAssocNormalizedTangent α β σr σθ =
      (((σθ - σr) + α * (σθ + σr)) / ((σθ - σr) + β * (σθ + σr)) * (β - 1),
        ((σθ - σr) + α * (σθ + σr)) / ((σθ - σr) + β * (σθ + σr)) * (β + 1)) := by rfl

/-! ### 2. Definitions for Elastic--Plastic Cavity Expansion -/

/-- Elastic exterior radial stress $\sigma_r^e(r) = -\frac{k}{2}(c / r)^2$. -/
noncomputable def cavityElasticRadialStress (k c r : ℝ) : ℝ := -(k / 2) * (c / r) ^ 2
theorem cavityElasticRadialStress_def (k c : ℝ) :
    cavityElasticRadialStress k c = fun r ↦ -(k / 2) * (c / r) ^ 2 := by rfl
@[simp, grind =] theorem cavityElasticRadialStress_apply (k c r : ℝ) :
    cavityElasticRadialStress k c r = -(k / 2) * (c / r) ^ 2 := by rfl

/-- Elastic exterior hoop stress $\sigma_\theta^e(r) = \frac{k}{2}(c / r)^2$. -/
noncomputable def cavityElasticHoopStress (k c r : ℝ) : ℝ := (k / 2) * (c / r) ^ 2
theorem cavityElasticHoopStress_def (k c : ℝ) :
    cavityElasticHoopStress k c = fun r ↦ (k / 2) * (c / r) ^ 2 := by rfl
@[simp, grind =] theorem cavityElasticHoopStress_apply (k c r : ℝ) :
    cavityElasticHoopStress k c r = (k / 2) * (c / r) ^ 2 := by rfl

/-- Elastic exterior radial displacement $u^e(r) = \frac{(1 + \nu) k c^2}{2 E r}$. -/
noncomputable def cavityElasticDisp (E ν k c r : ℝ) : ℝ := (1 + ν) * k * c ^ 2 / (2 * E * r)
theorem cavityElasticDisp_def (E ν k c : ℝ) :
    cavityElasticDisp E ν k c = fun r ↦ (1 + ν) * k * c ^ 2 / (2 * E * r) := by rfl
@[simp, grind =] theorem cavityElasticDisp_apply (E ν k c r : ℝ) :
    cavityElasticDisp E ν k c r = (1 + ν) * k * c ^ 2 / (2 * E * r) := by rfl

/-- Plane-strain radial elastic strain
$\varepsilon_r^e = \frac{1 + \nu}{E} ((1 - \nu)\sigma_r - \nu\sigma_\theta)$. -/
noncomputable def planeStrainRadialElastic (E ν σr σθ : ℝ) : ℝ :=
  ((1 + ν) / E) * ((1 - ν) * σr - ν * σθ)
theorem planeStrainRadialElastic_def (E ν : ℝ) :
    planeStrainRadialElastic E ν = fun σr σθ ↦ ((1 + ν) / E) * ((1 - ν) * σr - ν * σθ) := by rfl
@[simp, grind =] theorem planeStrainRadialElastic_apply (E ν σr σθ : ℝ) :
    planeStrainRadialElastic E ν σr σθ = ((1 + ν) / E) * ((1 - ν) * σr - ν * σθ) := by rfl

/-- Plane-strain hoop elastic strain
$\varepsilon_\theta^e = \frac{1 + \nu}{E} ((1 - \nu)\sigma_\theta - \nu\sigma_r)$. -/
noncomputable def planeStrainHoopElastic (E ν σr σθ : ℝ) : ℝ :=
  ((1 + ν) / E) * ((1 - ν) * σθ - ν * σr)
theorem planeStrainHoopElastic_def (E ν : ℝ) :
    planeStrainHoopElastic E ν = fun σr σθ ↦ ((1 + ν) / E) * ((1 - ν) * σθ - ν * σr) := by rfl
@[simp, grind =] theorem planeStrainHoopElastic_apply (E ν σr σθ : ℝ) :
    planeStrainHoopElastic E ν σr σθ = ((1 + ν) / E) * ((1 - ν) * σθ - ν * σr) := by rfl

/-- Plastic-annulus radial stress
$\sigma_r^p(r) = \frac{k}{2\alpha}(1 - (1 + \alpha)(r / c)^{-m})$. -/
noncomputable def cavityPlasticRadialStress (α k c r : ℝ) : ℝ :=
  (k / (2 * α)) * (1 - (1 + α) * (r / c) ^ (-hillExponent α))
theorem cavityPlasticRadialStress_def (α k c : ℝ) :
    cavityPlasticRadialStress α k c = fun r ↦
      (k / (2 * α)) * (1 - (1 + α) * (r / c) ^ (-hillExponent α)) := by rfl
@[simp, grind =] theorem cavityPlasticRadialStress_apply (α k c r : ℝ) :
    cavityPlasticRadialStress α k c r =
      (k / (2 * α)) * (1 - (1 + α) * (r / c) ^ (-hillExponent α)) := by rfl

/-- Plastic-annulus hoop stress
$\sigma_\theta^p(r) = \frac{k}{2\alpha}(1 - (1 - \alpha)(r / c)^{-m})$. -/
noncomputable def cavityPlasticHoopStress (α k c r : ℝ) : ℝ :=
  (k / (2 * α)) * (1 - (1 - α) * (r / c) ^ (-hillExponent α))
theorem cavityPlasticHoopStress_def (α k c : ℝ) :
    cavityPlasticHoopStress α k c = fun r ↦
      (k / (2 * α)) * (1 - (1 - α) * (r / c) ^ (-hillExponent α)) := by rfl
@[simp, grind =] theorem cavityPlasticHoopStress_apply (α k c r : ℝ) :
    cavityPlasticHoopStress α k c r =
      (k / (2 * α)) * (1 - (1 - α) * (r / c) ^ (-hillExponent α)) := by rfl

/-- Dimensionless cavity pressure ratio
$\frac{p}{k} = \frac{(1 + \alpha)(c / a)^m - 1}{2\alpha}$. -/
noncomputable def cavityPressureRatio (α a c : ℝ) : ℝ :=
  ((1 + α) * (c / a) ^ hillExponent α - 1) / (2 * α)
theorem cavityPressureRatio_def (α a : ℝ) :
    cavityPressureRatio α a = fun c ↦ ((1 + α) * (c / a) ^ hillExponent α - 1) / (2 * α) := by rfl
@[simp, grind =] theorem cavityPressureRatio_apply (α a c : ℝ) :
    cavityPressureRatio α a c = ((1 + α) * (c / a) ^ hillExponent α - 1) / (2 * α) := by rfl

/-- Non-associated flow-index ratio $n(\beta) = \frac{\beta - 1}{\beta + 1}$. -/
noncomputable def cavityFlowIndex (β : ℝ) : ℝ := (β - 1) / (β + 1)
theorem cavityFlowIndex_def : cavityFlowIndex = fun β ↦ (β - 1) / (β + 1) := by rfl
@[simp, grind =] theorem cavityFlowIndex_apply (β : ℝ) :
    cavityFlowIndex β = (β - 1) / (β + 1) := by rfl

/-- Auxiliary displacement scale $C_0 = \frac{(1 + \nu) k}{2\alpha E}$. -/
noncomputable def cavityCoeffC0 (E ν α k : ℝ) : ℝ := (1 + ν) * k / (2 * α * E)
theorem cavityCoeffC0_def (E ν α : ℝ) :
    cavityCoeffC0 E ν α = fun k ↦ (1 + ν) * k / (2 * α * E) := by rfl
@[simp, grind =] theorem cavityCoeffC0_apply (E ν α k : ℝ) :
    cavityCoeffC0 E ν α k = (1 + ν) * k / (2 * α * E) := by rfl

/-- Dimensionless cavity displacement amplitude
$A_{\alpha\beta} = \frac{2\alpha(1 - \nu)(1 + \beta)}{1 - \alpha\beta}$. -/
noncomputable def cavityCoeffA (α β ν : ℝ) : ℝ :=
  2 * α * (1 - ν) * (1 + β) / (1 - α * β)
theorem cavityCoeffA_def (α β : ℝ) :
    cavityCoeffA α β = fun ν ↦ 2 * α * (1 - ν) * (1 + β) / (1 - α * β) := by rfl
@[simp, grind =] theorem cavityCoeffA_apply (α β ν : ℝ) :
    cavityCoeffA α β ν = 2 * α * (1 - ν) * (1 + β) / (1 - α * β) := by rfl

/-- Dimensionless cavity displacement amplitude
$B_{\alpha\beta} = \frac{(1 + \alpha)(1 + \alpha\beta - 2\nu)}{1 - \alpha\beta}$. -/
noncomputable def cavityCoeffB (α β ν : ℝ) : ℝ :=
  (1 + α) * (1 + α * β - 2 * ν) / (1 - α * β)
theorem cavityCoeffB_def (α β : ℝ) :
    cavityCoeffB α β = fun ν ↦ (1 + α) * (1 + α * β - 2 * ν) / (1 - α * β) := by rfl
@[simp, grind =] theorem cavityCoeffB_apply (α β ν : ℝ) :
    cavityCoeffB α β ν = (1 + α) * (1 + α * β - 2 * ν) / (1 - α * β) := by rfl

/-- Plastic-annulus radial displacement $u^p(r)$. -/
noncomputable def cavityPlasticDisp (E ν α β k c r : ℝ) : ℝ :=
  c * cavityCoeffC0 E ν α k *
    (cavityCoeffA α β ν * (r / c) ^ cavityFlowIndex β + (1 - 2 * ν) * (r / c) -
      cavityCoeffB α β ν * (r / c) ^ (1 - hillExponent α))
theorem cavityPlasticDisp_def (E ν α β k c : ℝ) :
    cavityPlasticDisp E ν α β k c = fun r ↦
      c * cavityCoeffC0 E ν α k *
        (cavityCoeffA α β ν * (r / c) ^ cavityFlowIndex β + (1 - 2 * ν) * (r / c) -
          cavityCoeffB α β ν * (r / c) ^ (1 - hillExponent α)) := by rfl
@[simp, grind =] theorem cavityPlasticDisp_apply (E ν α β k c r : ℝ) :
    cavityPlasticDisp E ν α β k c r =
      c * cavityCoeffC0 E ν α k *
        (cavityCoeffA α β ν * (r / c) ^ cavityFlowIndex β + (1 - 2 * ν) * (r / c) -
          cavityCoeffB α β ν * (r / c) ^ (1 - hillExponent α)) := by rfl

/-- Accumulated non-associated plastic activity
$\bar\lambda(r) = \frac{k(1 - \nu^2)}{E(1 - \alpha\beta)}((r / c)^{n - 1} - (r / c)^{-m})$. -/
noncomputable def cavityPlasticActivity (E ν α β k c r : ℝ) : ℝ :=
  (k * (1 - ν ^ 2) / (E * (1 - α * β))) *
    ((r / c) ^ (cavityFlowIndex β - 1) - (r / c) ^ (-hillExponent α))
theorem cavityPlasticActivity_def (E ν α β k c : ℝ) :
    cavityPlasticActivity E ν α β k c = fun r ↦
      (k * (1 - ν ^ 2) / (E * (1 - α * β))) *
        ((r / c) ^ (cavityFlowIndex β - 1) - (r / c) ^ (-hillExponent α)) := by rfl
@[simp, grind =] theorem cavityPlasticActivity_apply (E ν α β k c r : ℝ) :
    cavityPlasticActivity E ν α β k c r =
      (k * (1 - ν ^ 2) / (E * (1 - α * β))) *
        ((r / c) ^ (cavityFlowIndex β - 1) - (r / c) ^ (-hillExponent α)) := by rfl

/-! ### 3. Hill-Type Annulus, Regular Limit, and Non-Associated Tangent Theorems -/

private lemma hasDerivAt_hillExponent : HasDerivAt hillExponent 2 0 := by
  have hnum : HasDerivAt (fun α : ℝ ↦ 2 * α) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
  have hden : HasDerivAt (fun α : ℝ ↦ 1 + α) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
  have hdiv := hnum.fun_div hden (by norm_num)
  have hdiv' : HasDerivAt hillExponent ((2 * (1 + 0) - 2 * 0 * 1) / (1 + 0) ^ 2) 0 :=
    hdiv.congr_of_eventuallyEq (Eventually.of_forall hillExponent_apply)
  norm_num at hdiv'; exact hdiv'

private lemma hasDerivAt_rpow_hillExponent {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun α ↦ x ^ hillExponent α) (2 * Real.log x) 0 := by
  have hr := hasDerivAt_hillExponent.const_rpow hx
  have hval : hillExponent 0 = 0 := by simp [hillExponent_apply]
  simpa [hval, mul_comm, mul_assoc, mul_left_comm] using hr

private lemma tendsto_rpow_hillExponent_one {x : ℝ} (hx : 0 < x) :
    Tendsto (fun α ↦ x ^ hillExponent α) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
  have hc := (hasDerivAt_rpow_hillExponent hx).continuousAt.continuousWithinAt (s := {0}ᶜ)
  have hval : x ^ hillExponent 0 = 1 := by simp [hillExponent_apply]
  simpa [ContinuousWithinAt, hval] using hc

private lemma tendsto_rpow_hillExponent_slope {x : ℝ} (hx : 0 < x) :
    Tendsto (fun α ↦ (x ^ hillExponent α - 1) / α) (nhdsWithin 0 {0}ᶜ) (nhds (2 * Real.log x)) := by
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_rpow_hillExponent hx)
  have hval : x ^ hillExponent 0 = 1 := by simp [hillExponent_apply]
  refine hslope.congr fun α ↦ ?_
  simp only [zero_add, hval, smul_eq_mul]; ring

/-- Directional force $F_\alpha$ expressed in terms of polar stress difference and sum. -/
theorem hillPolarForce_eq_stressDiff_add (α k σr σθ : ℝ) :
    polarStressDiff σr σθ + α * polarStressSum σr σθ - k = hillPolarForce α k σr σθ := by
  simp only [polarStressDiff_apply, polarStressSum_apply, hillPolarForce_apply]

/-- Associated directional pairing $\sigma_r(\alpha - 1) + \sigma_\theta(\alpha + 1) - k$
reproduces $F_\alpha$. -/
theorem hillPolarForce_eq_tangent_pairing (α k σr σθ : ℝ) :
    σr * (α - 1) + σθ * (α + 1) - k = hillPolarForce α k σr σθ := by
  rw [hillPolarForce_apply]; ring

/-- Pairing with `hillPolarTangent α` reproduces $F_\alpha$. -/
theorem hillPolarForce_eq_hillPolarTangent (α k σr σθ : ℝ) :
    σr * (hillPolarTangent α).1 + σθ * (hillPolarTangent α).2 - k =
      hillPolarForce α k σr σθ := by
  rw [hillPolarTangent_apply, hillPolarForce_apply]; ring

/-- Radial derivative of the power-law Hill annulus radial stress for $r > 0$. -/
theorem hasDerivAt_hillAnnulusRadialStress (α k b po : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (hillAnnulusRadialStress α k b po)
      (-hillExponent α * (-po - k / (2 * α)) * b ^ hillExponent α *
        r ^ (-hillExponent α - 1)) r := by
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (-hillExponent α))
      (-hillExponent α * r ^ (-hillExponent α - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have hmul := hrpow.const_mul ((-po - k / (2 * α)) * b ^ hillExponent α)
  have hadd := hmul.const_add (k / (2 * α))
  have hcongr : HasDerivAt (hillAnnulusRadialStress α k b po)
      ((-po - k / (2 * α)) * b ^ hillExponent α * (-hillExponent α * r ^ (-hillExponent α - 1)))
      r :=
    hadd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦
      hillAnnulusRadialStress_apply α k b po t)
  have hder : (-po - k / (2 * α)) * b ^ hillExponent α *
        (-hillExponent α * r ^ (-hillExponent α - 1)) =
      -hillExponent α * (-po - k / (2 * α)) * b ^ hillExponent α *
        r ^ (-hillExponent α - 1) := by ring
  exact hder ▸ hcongr

/-- The power-law Hill annulus stress fields satisfy polar radial equilibrium for $r > 0$,
$\alpha \neq 0$, and $1 + \alpha \neq 0$. -/
theorem hillAnnulus_polarEquilibriumResidual {α k b po r : ℝ} (hr : 0 < r) (hα0 : α ≠ 0)
    (hα1 : 1 + α ≠ 0) :
    polarEquilibriumResidual (hillAnnulusRadialStress α k b po)
      (hillAnnulusHoopStress α k b po) r = 0 := by
  have hd := hasDerivAt_hillAnnulusRadialStress α k b po hr
  rw [polarEquilibriumResidual_apply, hd.deriv]
  have hpow : r ^ (-hillExponent α - 1) = r ^ (-hillExponent α) / r := by
    rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_neg_one, ← div_eq_mul_inv]
  rw [hpow, hillAnnulusHoopStress_apply, hillAnnulusRadialStress_apply]
  set e := r ^ (-hillExponent α)
  rw [hillExponent_apply]
  have hrne : r ≠ 0 := hr.ne'
  field_simp; ring

/-- The power-law Hill annulus stress fields lie on the active yield boundary $F_\alpha = 0$. -/
theorem hillAnnulus_hillPolarForce {α k b po r : ℝ} (hα1 : 1 + α ≠ 0) :
    hillPolarForce α k (hillAnnulusRadialStress α k b po r)
      (hillAnnulusHoopStress α k b po r) = 0 := by
  rw [hillPolarForce_apply, hillAnnulusHoopStress_apply]
  field_simp; ring

/-- Outer boundary traction condition $\sigma_r(b) = -p_o$ for $b > 0$. -/
theorem hillAnnulusRadialStress_outer (α k po : ℝ) {b : ℝ} (hb : 0 < b) :
    hillAnnulusRadialStress α k b po b = -po := by
  rw [hillAnnulusRadialStress_apply, mul_assoc, ← Real.rpow_add hb, add_neg_cancel,
    Real.rpow_zero, mul_one]
  ring

/-- Inner boundary condition $\sigma_r(a) = -p_i$ giving the Hill-type collapse pressure. -/
theorem hillAnnulusRadialStress_inner (α k po : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    hillAnnulusRadialStress α k b po a = -hillAnnulusCollapsePressure α k a b po := by
  have hpow : b ^ hillExponent α * a ^ (-hillExponent α) = (b / a) ^ hillExponent α := by
    rw [Real.div_rpow hb.le ha.le, Real.rpow_neg ha.le, div_eq_mul_inv]
  rw [hillAnnulusRadialStress_apply, mul_assoc, hpow, hillAnnulusCollapsePressure_apply]
  ring

/-- Radial derivative of the classical Hill limit radial stress for $b > 0$ and $r > 0$. -/
theorem hasDerivAt_hillLimitRadialStress (k po : ℝ) {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    HasDerivAt (hillLimitRadialStress k b po) (k / r) r := by
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / b) b⁻¹ r := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id r).div_const b
  have hlog := hdiv.log (div_pos hr hb).ne'
  have hmul := (hlog.const_mul k).sub_const po
  have hder : k * (b⁻¹ / (r / b)) = k / r := by
    have hbne : b ≠ 0 := hb.ne'; have hrne : r ≠ 0 := hr.ne'; field_simp
  simpa [hillLimitRadialStress_def, hder] using hmul

/-- Polar equilibrium and active yield condition $F_0 = 0$ for the classical Hill limit. -/
theorem hillLimit_polarEquilibriumResidual {k b po r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    polarEquilibriumResidual (hillLimitRadialStress k b po) (hillLimitHoopStress k b po) r = 0 := by
  have hd := hasDerivAt_hillLimitRadialStress k po hb hr
  rw [polarEquilibriumResidual_apply, hd.deriv, hillLimitHoopStress_apply]
  have hrne : r ≠ 0 := hr.ne'; field_simp; ring

theorem hillLimit_hillPolarForce (k b po r : ℝ) :
    hillPolarForce 0 k (hillLimitRadialStress k b po r) (hillLimitHoopStress k b po r) = 0 := by
  rw [hillPolarForce_apply, hillLimitHoopStress_apply]; ring

/-- Outer and inner boundary conditions for the classical Hill limit. -/
theorem hillLimitRadialStress_outer (k po : ℝ) {b : ℝ} (hb : 0 < b) :
    hillLimitRadialStress k b po b = -po := by
  rw [hillLimitRadialStress_apply, div_self hb.ne', Real.log_one]; ring

theorem hillLimitRadialStress_inner (k a b po : ℝ) :
    hillLimitRadialStress k b po a = -hillLimitCollapsePressure k a b po := by
  rw [hillLimitRadialStress_apply, hillLimitCollapsePressure_apply,
    show a / b = (b / a)⁻¹ from (inv_div b a).symm, Real.log_inv]
  ring

/-- Regular limit $\sigma_r(r; \alpha) \to k \ln(r / b) - p_o$ as $\alpha \to 0$. -/
theorem tendsto_hillAnnulusRadialStress_zero (k po : ℝ) {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    Tendsto (fun α ↦ hillAnnulusRadialStress α k b po r) (nhdsWithin 0 {0}ᶜ)
      (nhds (hillLimitRadialStress k b po r)) := by
  have hbr : 0 < b / r := div_pos hb hr
  have h1 := tendsto_rpow_hillExponent_one hbr
  have h2 := tendsto_rpow_hillExponent_slope hbr
  have hlim : Tendsto (fun α ↦ -po * (b / r) ^ hillExponent α -
        (k / 2) * (((b / r) ^ hillExponent α - 1) / α))
      (nhdsWithin 0 {0}ᶜ) (nhds (-po * 1 - (k / 2) * (2 * Real.log (b / r)))) :=
    (tendsto_const_nhds.mul h1).sub (tendsto_const_nhds.mul h2)
  have hval : -po * 1 - (k / 2) * (2 * Real.log (b / r)) = hillLimitRadialStress k b po r := by
    rw [hillLimitRadialStress_apply, show b / r = (r / b)⁻¹ from (inv_div r b).symm, Real.log_inv]
    ring
  rw [hval] at hlim
  refine hlim.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun α hα ↦ ?_))
  have hα0 : α ≠ 0 := hα
  have hpow : b ^ hillExponent α * r ^ (-hillExponent α) = (b / r) ^ hillExponent α := by
    rw [Real.div_rpow hb.le hr.le, Real.rpow_neg hr.le, ← div_eq_mul_inv]
  dsimp only
  rw [hillAnnulusRadialStress_apply, mul_assoc, hpow]; field_simp; ring

/-- Regular limit $\sigma_\theta(r; \alpha) \to \sigma_r^{\mathrm{Hill}}(r) + k$ as
$\alpha \to 0$. -/
theorem tendsto_hillAnnulusHoopStress_zero (k po : ℝ) {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    Tendsto (fun α ↦ hillAnnulusHoopStress α k b po r) (nhdsWithin 0 {0}ᶜ)
      (nhds (hillLimitHoopStress k b po r)) := by
  have hr_lim := tendsto_hillAnnulusRadialStress_zero k po hb hr
  have hid : Tendsto (fun α : ℝ ↦ α) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
    continuousAt_id.continuousWithinAt
  have hnum := (tendsto_const_nhds (x := k)).add
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hid).mul hr_lim)
  have hden := (tendsto_const_nhds (x := (1 : ℝ))).add hid
  have hdiv := hnum.div hden (by norm_num)
  have hval : (k + (1 - 0) * hillLimitRadialStress k b po r) / (1 + 0) =
      hillLimitHoopStress k b po r := by
    rw [hillLimitHoopStress_apply]; ring
  rw [hval] at hdiv
  exact hdiv.congr fun α ↦ by simp [hillAnnulusHoopStress_apply]

/-- Regular limit $p_i(\alpha) \to p_o + k \ln(b / a)$ as $\alpha \to 0$. -/
theorem tendsto_hillAnnulusCollapsePressure_zero (k po : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun α ↦ hillAnnulusCollapsePressure α k a b po) (nhdsWithin 0 {0}ᶜ)
      (nhds (hillLimitCollapsePressure k a b po)) := by
  have hba : 0 < b / a := div_pos hb ha
  have h1 := tendsto_rpow_hillExponent_one hba
  have h2 := tendsto_rpow_hillExponent_slope hba
  have hlim : Tendsto (fun α ↦ po * (b / a) ^ hillExponent α +
        (k / 2) * (((b / a) ^ hillExponent α - 1) / α))
      (nhdsWithin 0 {0}ᶜ) (nhds (po * 1 + (k / 2) * (2 * Real.log (b / a)))) :=
    (tendsto_const_nhds.mul h1).add (tendsto_const_nhds.mul h2)
  have hval : po * 1 + (k / 2) * (2 * Real.log (b / a)) =
      hillLimitCollapsePressure k a b po := by
    rw [hillLimitCollapsePressure_apply]; ring
  rw [hval] at hlim
  refine hlim.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun α hα ↦ ?_))
  have hα0 : α ≠ 0 := hα
  dsimp only
  rw [hillAnnulusCollapsePressure_apply]; field_simp; ring

/-- The normalized non-associated tangent reproduces $F_\alpha$ wherever $d + \beta s \neq 0$. -/
theorem hillNonAssocNormalizedTangent_pairing {α β k σr σθ : ℝ}
    (hden : (σθ - σr) + β * (σθ + σr) ≠ 0) :
    σr * (hillNonAssocNormalizedTangent α β σr σθ).1 +
      σθ * (hillNonAssocNormalizedTangent α β σr σθ).2 - k = hillPolarForce α k σr σθ := by
  rw [hillNonAssocNormalizedTangent_apply, hillPolarForce_apply]
  have hid : σr * (β - 1) + σθ * (β + 1) = (σθ - σr) + β * (σθ + σr) := by ring
  calc
    σr * (((σθ - σr) + α * (σθ + σr)) / ((σθ - σr) + β * (σθ + σr)) * (β - 1)) +
        σθ * (((σθ - σr) + α * (σθ + σr)) / ((σθ - σr) + β * (σθ + σr)) * (β + 1)) - k
      = (((σθ - σr) + α * (σθ + σr)) / ((σθ - σr) + β * (σθ + σr))) *
          (σr * (β - 1) + σθ * (β + 1)) - k := by ring
    _ = ((σθ - σr) + α * (σθ + σr)) - k := by rw [hid, div_mul_cancel₀ _ hden]

/-- For $\beta = \alpha$, the normalized tangent reduces to the associated tangent
$\mathbf{M}_\alpha$. -/
theorem hillNonAssocNormalizedTangent_assoc {α σr σθ : ℝ}
    (hden : (σθ - σr) + α * (σθ + σr) ≠ 0) :
    hillNonAssocNormalizedTangent α α σr σθ = hillPolarTangent α := by
  rw [hillNonAssocNormalizedTangent_apply, hillPolarTangent_apply, div_self hden, one_mul, one_mul]

/-- Positive normalization factor when both $d + \alpha s > 0$ and $d + \beta s > 0$. -/
theorem hillNonAssocNormalizedTangent_scale_pos {α β σr σθ : ℝ}
    (hα : 0 < (σθ - σr) + α * (σθ + σr)) (hβ : 0 < (σθ - σr) + β * (σθ + σr)) :
    0 < ((σθ - σr) + α * (σθ + σr)) / ((σθ - σr) + β * (σθ + σr)) :=
  div_pos hα hβ

/-- In-plane plastic dilatation $\delta\varepsilon_r^p + \delta\varepsilon_\theta^p =
2\beta\,\delta\lambda$. -/
theorem hillPolarFlow_dilatation (β δlam : ℝ) :
    (β - 1) * δlam + (β + 1) * δlam = 2 * β * δlam := by ring

/-! ### 4. Elastic--Plastic Cavity Expansion Theorems -/

/-- Radial derivative of the elastic exterior radial stress for $r > 0$. -/
theorem hasDerivAt_cavityElasticRadialStress (k c : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (cavityElasticRadialStress k c) (k * c ^ 2 / r ^ 3) r := by
  have hc := (hasDerivAt_const r c).fun_div (hasDerivAt_id r) hr.ne'
  have hmul := (hc.pow 2).const_mul (-(k / 2))
  have hcongr : HasDerivAt (cavityElasticRadialStress k c)
      (-(k / 2) * (↑2 * (c / id r) ^ (2 - 1) * ((0 * id r - c * 1) / id r ^ 2))) r :=
    hmul.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      simp [cavityElasticRadialStress_apply])
  have hder : -(k / 2) * (↑2 * (c / id r) ^ (2 - 1) * ((0 * id r - c * 1) / id r ^ 2)) =
      k * c ^ 2 / r ^ 3 := by
    have hrne : r ≠ 0 := hr.ne'
    simp only [id_eq, Nat.reduceSub, pow_one]
    field_simp; ring
  exact hder ▸ hcongr

/-- The elastic exterior stress field satisfies polar radial equilibrium for $r > 0$. -/
theorem cavityElastic_polarEquilibriumResidual (k c : ℝ) {r : ℝ} (hr : 0 < r) :
    polarEquilibriumResidual (cavityElasticRadialStress k c) (cavityElasticHoopStress k c) r =
      0 := by
  have hd := hasDerivAt_cavityElasticRadialStress k c hr
  rw [polarEquilibriumResidual_apply, hd.deriv, cavityElasticRadialStress_apply,
    cavityElasticHoopStress_apply]
  have hrne : r ≠ 0 := hr.ne'; field_simp; ring

/-- The elastic exterior displacement satisfies the plane-strain radial constitutive relation. -/
theorem hasDerivAt_cavityElasticDisp {E ν k c r : ℝ} (hE : 0 < E) (hr : 0 < r) :
    HasDerivAt (cavityElasticDisp E ν k c)
      (planeStrainRadialElastic E ν (cavityElasticRadialStress k c r)
        (cavityElasticHoopStress k c r)) r := by
  have hinv := (hasDerivAt_const r ((1 + ν) * k * c ^ 2 / (2 * E))).fun_div
    (hasDerivAt_id r) hr.ne'
  have hcongr : HasDerivAt (cavityElasticDisp E ν k c)
      ((0 * id r - (1 + ν) * k * c ^ 2 / (2 * E) * 1) / id r ^ 2) r :=
    hinv.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      simp only [cavityElasticDisp_apply, id_eq]; ring)
  have hder : (0 * id r - (1 + ν) * k * c ^ 2 / (2 * E) * 1) / id r ^ 2 =
      planeStrainRadialElastic E ν (cavityElasticRadialStress k c r)
        (cavityElasticHoopStress k c r) := by
    rw [planeStrainRadialElastic_apply, cavityElasticRadialStress_apply,
      cavityElasticHoopStress_apply]
    simp only [id_eq]
    have hEne : E ≠ 0 := hE.ne'; have hrne : r ≠ 0 := hr.ne'; field_simp; ring
  exact hder ▸ hcongr

/-- The elastic exterior displacement satisfies the plane-strain hoop constitutive relation. -/
theorem cavityElasticDisp_div_eq_planeStrainHoop {E ν k c r : ℝ} (hE : 0 < E) (hr : 0 < r) :
    cavityElasticDisp E ν k c r / r =
      planeStrainHoopElastic E ν (cavityElasticRadialStress k c r)
        (cavityElasticHoopStress k c r) := by
  rw [cavityElasticDisp_apply, planeStrainHoopElastic_apply, cavityElasticRadialStress_apply,
    cavityElasticHoopStress_apply]
  have hEne : E ≠ 0 := hE.ne'; have hrne : r ≠ 0 := hr.ne'; field_simp; ring

/-- Interface data of the elastic exterior at $r = c$ ($c \neq 0$, $E > 0$) and satisfaction of
the active yield condition $F_\alpha(-k/2, k/2) = 0$. -/
theorem cavityElasticRadialStress_interface (k : ℝ) {c : ℝ} (hc : c ≠ 0) :
    cavityElasticRadialStress k c c = -k / 2 := by
  rw [cavityElasticRadialStress_apply, div_self hc]; ring

theorem cavityElasticHoopStress_interface (k : ℝ) {c : ℝ} (hc : c ≠ 0) :
    cavityElasticHoopStress k c c = k / 2 := by
  rw [cavityElasticHoopStress_apply, div_self hc]; ring

theorem cavityElasticDisp_interface (ν k : ℝ) {E c : ℝ} (hE : 0 < E) (hc : c ≠ 0) :
    cavityElasticDisp E ν k c c = (1 + ν) * k * c / (2 * E) := by
  rw [cavityElasticDisp_apply]; have hEne : E ≠ 0 := hE.ne'; field_simp

theorem hillPolarForce_interface (α k : ℝ) : hillPolarForce α k (-k / 2) (k / 2) = 0 := by
  rw [hillPolarForce_apply]; ring

/-- Radial derivative of the plastic-annulus radial stress for $c > 0$, $r > 0$. -/
theorem hasDerivAt_cavityPlasticRadialStress {α k c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hα0 : α ≠ 0) (hα1 : 1 + α ≠ 0) :
    HasDerivAt (cavityPlasticRadialStress α k c)
      (k * (r / c) ^ (-hillExponent α) / r) r := by
  have hx : HasDerivAt (fun t : ℝ ↦ t / c) c⁻¹ r := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id r).div_const c
  have hxpos : 0 < r / c := div_pos hr hc
  have hrpow := hx.rpow_const (Or.inl hxpos.ne') (p := -hillExponent α)
  have hlin := ((hrpow.const_mul (1 + α)).const_sub 1).const_mul (k / (2 * α))
  have hcongr : HasDerivAt (cavityPlasticRadialStress α k c)
      (k / (2 * α) * -((1 + α) * (c⁻¹ * -hillExponent α * (r / c) ^ (-hillExponent α - 1)))) r :=
    hlin.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      rw [cavityPlasticRadialStress_apply])
  have hpow : (r / c) ^ (-hillExponent α - 1) = (r / c) ^ (-hillExponent α) / (r / c) := by
    rw [sub_eq_add_neg, Real.rpow_add hxpos, Real.rpow_neg_one, ← div_eq_mul_inv]
  have hder : k / (2 * α) * -((1 + α) * (c⁻¹ * -hillExponent α * (r / c) ^ (-hillExponent α - 1))) =
      k * (r / c) ^ (-hillExponent α) / r := by
    rw [hpow]
    set e := (r / c) ^ (-hillExponent α)
    rw [hillExponent_apply]
    have hcne : c ≠ 0 := hc.ne'; have hrne : r ≠ 0 := hr.ne'; field_simp
  exact hder ▸ hcongr

/-- The plastic-annulus stress field satisfies polar radial equilibrium. -/
theorem cavityPlastic_polarEquilibriumResidual {α k c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hα0 : α ≠ 0) (hα1 : 1 + α ≠ 0) :
    polarEquilibriumResidual (cavityPlasticRadialStress α k c)
      (cavityPlasticHoopStress α k c) r = 0 := by
  have hd := hasDerivAt_cavityPlasticRadialStress (k := k) hc hr hα0 hα1
  rw [polarEquilibriumResidual_apply, hd.deriv, cavityPlasticRadialStress_apply,
    cavityPlasticHoopStress_apply]
  have hrne : r ≠ 0 := hr.ne'; field_simp; ring

/-- The plastic-annulus stress field satisfies $F_\alpha = 0$ identically for $\alpha \neq 0$. -/
theorem cavityPlastic_hillPolarForce {α k c r : ℝ} (hα0 : α ≠ 0) :
    hillPolarForce α k (cavityPlasticRadialStress α k c r)
      (cavityPlasticHoopStress α k c r) = 0 := by
  rw [hillPolarForce_apply, cavityPlasticRadialStress_apply, cavityPlasticHoopStress_apply]
  field_simp; ring

/-- Continuity of radial and hoop stresses across the elastic--plastic interface $r = c$. -/
theorem cavityPlasticRadialStress_interface {α k c : ℝ} (hc : c ≠ 0) (hα0 : α ≠ 0) :
    cavityPlasticRadialStress α k c c = cavityElasticRadialStress k c c := by
  rw [cavityPlasticRadialStress_apply, cavityElasticRadialStress_apply, div_self hc,
    Real.one_rpow, mul_one]
  field_simp; ring

theorem cavityPlasticHoopStress_interface {α k c : ℝ} (hc : c ≠ 0) (hα0 : α ≠ 0) :
    cavityPlasticHoopStress α k c c = cavityElasticHoopStress k c c := by
  rw [cavityPlasticHoopStress_apply, cavityElasticHoopStress_apply, div_self hc,
    Real.one_rpow, mul_one]
  field_simp; ring

/-- Internal cavity wall pressure $-\sigma_r^p(a) = k \cdot (p/k)$ for $a > 0$, $c > 0$. -/
theorem cavityPlasticRadialStress_wall {α k a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hα0 : α ≠ 0) :
    -cavityPlasticRadialStress α k c a = k * cavityPressureRatio α a c := by
  have hpow : (a / c) ^ (-hillExponent α) = (c / a) ^ hillExponent α := by
    rw [Real.rpow_neg (div_nonneg ha.le hc.le), ← Real.inv_rpow (div_nonneg ha.le hc.le),
      inv_div]
  rw [cavityPlasticRadialStress_apply, hpow, cavityPressureRatio_apply]
  field_simp; ring

/-- Regular limit $p / k \to \frac{1}{2} + \ln(c / a)$ as $\alpha \to 0$. -/
theorem tendsto_cavityPressureRatio_zero {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    Tendsto (fun α ↦ cavityPressureRatio α a c) (nhdsWithin 0 {0}ᶜ)
      (nhds (1 / 2 + Real.log (c / a))) := by
  have hca : 0 < c / a := div_pos hc ha
  have h1 := tendsto_rpow_hillExponent_one hca
  have h2 := tendsto_rpow_hillExponent_slope hca
  have hlim : Tendsto (fun α ↦ (1 / 2 : ℝ) * (c / a) ^ hillExponent α +
        (1 / 2 : ℝ) * (((c / a) ^ hillExponent α - 1) / α))
      (nhdsWithin 0 {0}ᶜ) (nhds ((1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * (2 * Real.log (c / a)))) :=
    (tendsto_const_nhds.mul h1).add (tendsto_const_nhds.mul h2)
  have hval : (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * (2 * Real.log (c / a)) =
      1 / 2 + Real.log (c / a) := by ring
  rw [hval] at hlim
  refine hlim.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun α hα ↦ ?_))
  have hα0 : α ≠ 0 := hα
  dsimp only
  rw [cavityPressureRatio_apply]; field_simp; ring

/-- Auxiliary exponent gap identity
$D = 1 - n - m = \frac{2(1 - \alpha\beta)}{(1 + \alpha)(1 + \beta)}$. -/
theorem cavityExponentGap_eq {α β : ℝ} (hα1 : 1 + α ≠ 0) (hβ1 : 1 + β ≠ 0) :
    1 - cavityFlowIndex β - hillExponent α = 2 * (1 - α * β) / ((1 + α) * (1 + β)) := by
  have hβ1' : β + 1 ≠ 0 := fun h ↦ hβ1 (by linarith)
  rw [cavityFlowIndex_apply, hillExponent_apply]; field_simp; ring

/-- Displacement continuity $u^p(c) = u^e(c)$ at the elastic--plastic interface $r = c$. -/
theorem cavityPlasticDisp_interface {E ν α β k c : ℝ} (hc : c ≠ 0) (hα0 : α ≠ 0) (hE : E ≠ 0)
    (hαβ : 1 - α * β ≠ 0) :
    cavityPlasticDisp E ν α β k c c = cavityElasticDisp E ν k c c := by
  rw [cavityPlasticDisp_apply, cavityElasticDisp_apply, div_self hc, Real.one_rpow,
    Real.one_rpow, cavityCoeffC0_apply, cavityCoeffA_apply, cavityCoeffB_apply]
  field_simp; ring

/-- Vanishing accumulated plastic activity $\bar\lambda(c) = 0$ at the interface $r = c$. -/
theorem cavityPlasticActivity_interface (E ν α β k : ℝ) {c : ℝ} (hc : c ≠ 0) :
    cavityPlasticActivity E ν α β k c c = 0 := by
  rw [cavityPlasticActivity_apply, div_self hc, Real.one_rpow, Real.one_rpow, sub_self, mul_zero]

/-- Nonnegativity of accumulated plastic activity $\bar\lambda(r) \ge 0$ in the plastic annulus
$a \le r \le c$ for $0 < \alpha < 1$, $0 \le \beta < 1$, $k > 0$, $E > 0$, $|\nu| < 1$. -/
theorem cavityPlasticActivity_nonneg {E ν α β k a c r : ℝ} (ha : 0 < a) (har : a ≤ r)
    (hrc : r ≤ c) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hk : 0 < k)
    (hE : 0 < E) (hνl : -1 < ν) (hνu : ν < 1) :
    0 ≤ cavityPlasticActivity E ν α β k c r := by
  have hr : 0 < r := lt_of_lt_of_le ha har
  have hc : 0 < c := lt_of_lt_of_le hr hrc
  have hx0 : 0 < r / c := div_pos hr hc
  have hx1 : r / c ≤ 1 := (div_le_one hc).mpr hrc
  have h1α : 0 < 1 + α := by linarith
  have h1β : 0 < 1 + β := by linarith
  have hαβ : 0 < 1 - α * β := by nlinarith
  have hD : 0 < -hillExponent α - (cavityFlowIndex β - 1) := by
    have hgap := cavityExponentGap_eq h1α.ne' h1β.ne'
    have heq : -hillExponent α - (cavityFlowIndex β - 1) =
        1 - cavityFlowIndex β - hillExponent α := by ring
    rw [heq, hgap]
    exact div_pos (mul_pos zero_lt_two hαβ) (mul_pos h1α h1β)
  have hpow : (r / c) ^ (-hillExponent α) ≤ (r / c) ^ (cavityFlowIndex β - 1) :=
    Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith)
  have hpref : 0 ≤ k * (1 - ν ^ 2) / (E * (1 - α * β)) := by
    have hν2 : 0 < 1 - ν ^ 2 := by nlinarith
    exact div_nonneg (mul_nonneg hk.le hν2.le) (mul_nonneg hE.le hαβ.le)
  rw [cavityPlasticActivity_apply]
  exact mul_nonneg hpref (sub_nonneg.mpr hpow)

/-- Exact radial constitutive decomposition for the plastic-annulus displacement:
$u^p_{,r}(r) = \varepsilon_r^e(\sigma_r^p, \sigma_\theta^p) + (\beta - 1)\bar\lambda(r)$. -/
theorem hasDerivAt_cavityPlasticDisp {E ν α β k c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hα0 : α ≠ 0) (hα1 : 1 + α ≠ 0) (hβ1 : 1 + β ≠ 0) (hE : E ≠ 0) (hαβ : 1 - α * β ≠ 0) :
    HasDerivAt (cavityPlasticDisp E ν α β k c)
      (planeStrainRadialElastic E ν (cavityPlasticRadialStress α k c r)
        (cavityPlasticHoopStress α k c r) +
        (β - 1) * cavityPlasticActivity E ν α β k c r) r := by
  have hx : HasDerivAt (fun t : ℝ ↦ t / c) c⁻¹ r := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id r).div_const c
  have hxpos : 0 < r / c := div_pos hr hc
  have h1 := (hx.rpow_const (Or.inl hxpos.ne') (p := cavityFlowIndex β)).const_mul
    (cavityCoeffA α β ν)
  have h2 := hx.const_mul (1 - 2 * ν)
  have h3 := (hx.rpow_const (Or.inl hxpos.ne') (p := 1 - hillExponent α)).const_mul
    (cavityCoeffB α β ν)
  have hall := ((h1.add h2).sub h3).const_mul (c * cavityCoeffC0 E ν α k)
  have hcongr : HasDerivAt (cavityPlasticDisp E ν α β k c)
      (c * cavityCoeffC0 E ν α k *
        (cavityCoeffA α β ν * (c⁻¹ * cavityFlowIndex β * (r / c) ^ (cavityFlowIndex β - 1)) +
          (1 - 2 * ν) * c⁻¹ -
          cavityCoeffB α β ν *
            (c⁻¹ * (1 - hillExponent α) * (r / c) ^ (1 - hillExponent α - 1)))) r :=
    hall.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      rw [cavityPlasticDisp_apply]; rfl)
  have hexp : (r / c) ^ (1 - hillExponent α - 1) = (r / c) ^ (-hillExponent α) := by
    congr 1; ring
  have hder : c * cavityCoeffC0 E ν α k *
        (cavityCoeffA α β ν * (c⁻¹ * cavityFlowIndex β * (r / c) ^ (cavityFlowIndex β - 1)) +
          (1 - 2 * ν) * c⁻¹ -
          cavityCoeffB α β ν *
            (c⁻¹ * (1 - hillExponent α) * (r / c) ^ (1 - hillExponent α - 1))) =
      planeStrainRadialElastic E ν (cavityPlasticRadialStress α k c r)
        (cavityPlasticHoopStress α k c r) +
        (β - 1) * cavityPlasticActivity E ν α β k c r := by
    rw [hexp]
    have hβ1' : β + 1 ≠ 0 := fun h ↦ hβ1 (by linarith)
    have hcne : c ≠ 0 := hc.ne'
    simp only [cavityCoeffC0_apply, cavityCoeffA_apply, cavityCoeffB_apply,
      planeStrainRadialElastic_apply, cavityPlasticRadialStress_apply,
      cavityPlasticHoopStress_apply, cavityPlasticActivity_apply]
    set e1 := (r / c) ^ (cavityFlowIndex β - 1)
    set e2 := (r / c) ^ (-hillExponent α)
    simp only [cavityFlowIndex_apply, hillExponent_apply]
    field_simp; ring
  exact hder ▸ hcongr

/-- Exact hoop constitutive decomposition for the plastic-annulus displacement:
$u^p(r) / r = \varepsilon_\theta^e(\sigma_r^p, \sigma_\theta^p) + (\beta + 1)\bar\lambda(r)$. -/
theorem cavityPlasticDisp_div_eq {E ν α β k c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hα0 : α ≠ 0) (hβ1 : 1 + β ≠ 0) (hE : E ≠ 0) (hαβ : 1 - α * β ≠ 0) :
    cavityPlasticDisp E ν α β k c r / r =
      planeStrainHoopElastic E ν (cavityPlasticRadialStress α k c r)
        (cavityPlasticHoopStress α k c r) +
        (β + 1) * cavityPlasticActivity E ν α β k c r := by
  have hxpos : 0 < r / c := div_pos hr hc
  have hpow1 : (r / c) ^ cavityFlowIndex β / (r / c) = (r / c) ^ (cavityFlowIndex β - 1) := by
    rw [sub_eq_add_neg, Real.rpow_add hxpos, Real.rpow_neg_one, ← div_eq_mul_inv]
  have hpow2 : (r / c) ^ (1 - hillExponent α) / (r / c) = (r / c) ^ (-hillExponent α) := by
    rw [show -hillExponent α = (1 - hillExponent α) + (-1) by ring, Real.rpow_add hxpos,
      Real.rpow_neg_one, ← div_eq_mul_inv]
  have hdiv : cavityPlasticDisp E ν α β k c r / r =
      cavityCoeffC0 E ν α k *
        (cavityCoeffA α β ν * ((r / c) ^ cavityFlowIndex β / (r / c)) + (1 - 2 * ν) -
          cavityCoeffB α β ν * ((r / c) ^ (1 - hillExponent α) / (r / c))) := by
    rw [cavityPlasticDisp_apply]
    have hcne : c ≠ 0 := hc.ne'; have hrne : r ≠ 0 := hr.ne'; field_simp
  rw [hdiv, hpow1, hpow2]
  have hβ1' : β + 1 ≠ 0 := fun h ↦ hβ1 (by linarith)
  simp only [cavityCoeffC0_apply, cavityCoeffA_apply, cavityCoeffB_apply,
    planeStrainHoopElastic_apply, cavityPlasticRadialStress_apply, cavityPlasticHoopStress_apply,
    cavityPlasticActivity_apply]
  set e1 := (r / c) ^ (cavityFlowIndex β - 1)
  set e2 := (r / c) ^ (-hillExponent α)
  field_simp; ring

/-- Eliminating the plastic activity gives the compatibility ODE
$u^p_{,r} - n \frac{u^p}{r} = \varepsilon_r^e - n \varepsilon_\theta^e$. -/
theorem cavityPlasticDisp_ode {E ν α β k c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hα0 : α ≠ 0) (hα1 : 1 + α ≠ 0) (hβ1 : 1 + β ≠ 0) (hE : E ≠ 0) (hαβ : 1 - α * β ≠ 0) :
    deriv (cavityPlasticDisp E ν α β k c) r -
        cavityFlowIndex β * (cavityPlasticDisp E ν α β k c r / r) =
      planeStrainRadialElastic E ν (cavityPlasticRadialStress α k c r)
          (cavityPlasticHoopStress α k c r) -
        cavityFlowIndex β * planeStrainHoopElastic E ν (cavityPlasticRadialStress α k c r)
          (cavityPlasticHoopStress α k c r) := by
  have hd := hasDerivAt_cavityPlasticDisp (E := E) (ν := ν) (k := k) hc hr hα0 hα1 hβ1 hE hαβ
  have hhoop := cavityPlasticDisp_div_eq (E := E) (ν := ν) (k := k) hc hr hα0 hβ1 hE hαβ
  have hβ1' : β + 1 ≠ 0 := fun h ↦ hβ1 (by linarith)
  rw [hd.deriv, hhoop, cavityFlowIndex_apply]
  field_simp; ring

/-- Plastic volumetric dilatation $(u^p_{,r} - \varepsilon_r^e) + (u^p / r - \varepsilon_\theta^e) =
2\beta\bar\lambda(r)$ in the plastic annulus. -/
theorem cavityPlasticDisp_dilatancy {E ν α β k c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hα0 : α ≠ 0) (hα1 : 1 + α ≠ 0) (hβ1 : 1 + β ≠ 0) (hE : E ≠ 0) (hαβ : 1 - α * β ≠ 0) :
    (deriv (cavityPlasticDisp E ν α β k c) r -
        planeStrainRadialElastic E ν (cavityPlasticRadialStress α k c r)
          (cavityPlasticHoopStress α k c r)) +
      (cavityPlasticDisp E ν α β k c r / r -
        planeStrainHoopElastic E ν (cavityPlasticRadialStress α k c r)
          (cavityPlasticHoopStress α k c r)) =
      2 * β * cavityPlasticActivity E ν α β k c r := by
  have hd := hasDerivAt_cavityPlasticDisp (E := E) (ν := ν) (k := k) hc hr hα0 hα1 hβ1 hE hαβ
  have hhoop := cavityPlasticDisp_div_eq (E := E) (ν := ν) (k := k) hc hr hα0 hβ1 hE hαβ
  rw [hd.deriv, hhoop]; ring

/-- Normalized cavity-wall displacement ratio $u^p(a) / a$ in terms of $q = c / a$. -/
theorem cavityPlasticDisp_wall {E ν α β k a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    cavityPlasticDisp E ν α β k c a / a =
      cavityCoeffC0 E ν α k *
        (cavityCoeffA α β ν * (c / a) ^ (1 - cavityFlowIndex β) + (1 - 2 * ν) -
          cavityCoeffB α β ν * (c / a) ^ hillExponent α) := by
  have hxpos : 0 < a / c := div_pos ha hc
  have hpow1 : (a / c) ^ cavityFlowIndex β / (a / c) = (c / a) ^ (1 - cavityFlowIndex β) := by
    rw [show (a / c) ^ cavityFlowIndex β / (a / c) = (a / c) ^ (cavityFlowIndex β - 1) by
      rw [sub_eq_add_neg, Real.rpow_add hxpos, Real.rpow_neg_one, ← div_eq_mul_inv]]
    rw [show cavityFlowIndex β - 1 = -(1 - cavityFlowIndex β) by ring, Real.rpow_neg hxpos.le,
      ← Real.inv_rpow hxpos.le, inv_div]
  have hpow2 : (a / c) ^ (1 - hillExponent α) / (a / c) = (c / a) ^ hillExponent α := by
    rw [show (a / c) ^ (1 - hillExponent α) / (a / c) = (a / c) ^ (-hillExponent α) by
      rw [show -hillExponent α = (1 - hillExponent α) + (-1) by ring, Real.rpow_add hxpos,
        Real.rpow_neg_one, ← div_eq_mul_inv]]
    rw [Real.rpow_neg hxpos.le, ← Real.inv_rpow hxpos.le, inv_div]
  rw [cavityPlasticDisp_apply]
  have hrew : c * cavityCoeffC0 E ν α k *
        (cavityCoeffA α β ν * (a / c) ^ cavityFlowIndex β + (1 - 2 * ν) * (a / c) -
          cavityCoeffB α β ν * (a / c) ^ (1 - hillExponent α)) / a =
      cavityCoeffC0 E ν α k *
        (cavityCoeffA α β ν * ((a / c) ^ cavityFlowIndex β / (a / c)) + (1 - 2 * ν) -
          cavityCoeffB α β ν * ((a / c) ^ (1 - hillExponent α) / (a / c))) := by
    have hane : a ≠ 0 := ha.ne'; have hcne : c ≠ 0 := hc.ne'; field_simp
  rw [hrew, hpow1, hpow2]

end Papers.arxiv_2608_25991
