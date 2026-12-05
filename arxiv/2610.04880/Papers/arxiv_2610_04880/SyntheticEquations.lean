module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianan Zeng and Wei Su, "A general synthetic
   iterative scheme with high-order spatial discretization for rarefied gas mixture flows",
   arXiv:2610.04880, https://arxiv.org/abs/2610.04880. Original paper copyright (c) 2026 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical definitions, analyses, and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2610_04880/README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Macroscopic Synthetic Equations and Constitutive Coupling for Binary Gas Mixtures

Formalization of Section 2.2 (`Synthetic equations and constitutive coupling`,
`\eqref{eq:macro_equation}`–`\eqref{eq:getHoTs}`) and the cross-collision momentum identity
`\eqref{eq:ap-stiff-momentum-exchange}` of Jianan Zeng and Wei Su, *A general synthetic iterative
scheme with high-order spatial discretization for rarefied gas mixture flows* (`arXiv:2610.04880`).
Spatial fields are modeled on `EuclideanSpace ℝ (Fin 3)`, stress and momentum-flux tensors as
`Matrix (Fin 3) (Fin 3) ℝ`, and spatial derivatives via Fréchet derivatives `fderiv ℝ`.

## Main declarations

* **Interspecies exchange and exact collision conservation (`\eqref{momentum_exchange}`,
  `\eqref{eq:ap-stiff-momentum-exchange}`)**:
  `momentumExchangeCoeff`, `momentumExchangeCoeff_symm`,
  `momentumExchangeCoeff_pos`, `crossTotalEnergy`,
  `crossMomentumSource`, `crossEnergySource`,
  `crossMomentumSource_eq_neg_momentumExchangeCoeff_smul`,
  `crossMomentumSource_add_eq_zero`,
  `crossEnergySource_add_eq_zero`.
* **Constitutive and Knudsen-rescaled transport coefficients
  (`\eqref{eq:complete_heat_coefficients}`, `\eqref{eq:nominal_NSF_constitutive}`)**:
  `totalCollisionFreq`, `heatFluxRelaxTime`,
  `diffusionHeatCoeff`, `nominalViscosity`,
  `nominalThermalConductivity`, `effectiveThermalConductivity`,
  `viscousKnudsenFactor`, `thermalKnudsenFactor`,
  `viscousKnudsenFactor_le_one`, `thermalKnudsenFactor_le_one`,
  `viscousKnudsenFactor_eq_one_of_le`,
  `thermalKnudsenFactor_eq_one_of_le`,
  `refViscosity`, `refThermalConductivity`.
* **Spatial calculus, reference constitutive laws, and HoTs (`\eqref{eq:full_constitutive}`,
  `\eqref{eq:getHoTs}`)**:
  `velJacobian`, `spatialDiv`, `scalarGrad`,
  `matrixDiv`, `refStressTensor`, `refHeatFlux`,
  `hotStress`, `hotHeatFlux`,
  `syntheticStress`, `syntheticHeatFlux`,
  `trace_refStressTensor_eq_zero`, `isHermitian_refStressTensor`,
  `constitutive_recovery_of_state_eq`,
  `conservativeState`, `conservativeState_injective`.
* **Macroscopic synthetic PDE fluxes and residuals (`\eqref{eq:macro_equation}`)**:
  `macroMassFlux`, `macroMomentumFlux`,
  `macroEnergyFlux`, `macroMassResidual`,
  `macroMomentumResidual`, `macroEnergyResidual`,
  `steadyMomentumResidual`, `steadyEnergyResidual`,
  `steady_momentum_flux_cancellation`,
  `steady_energy_flux_cancellation`.
* **Non-vacuity witness**:
  `syntheticEquations_maxwellBinaryMixture_witness`.

## Source correspondence

* `2_kinetic.tex`: Section 2.2 (`\eqref{eq:macro_equation}`,
  `\eqref{momentum_exchange}`, `\eqref{eq:full_constitutive}`,
  `\eqref{eq:complete_heat_coefficients}`, `\eqref{eq:nominal_NSF_constitutive}`,
  `\eqref{eq:getHoTs}`).
* `3_ap.tex`: Section 3.2 (`\eqref{eq:ap-stiff-momentum-exchange}`,
  pairwise exchange cancellation and continuum Knudsen limit).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_04880

@[expose] public section

noncomputable section

open scoped Gradient Matrix
open InnerProductSpace (toDual)

section ExchangeAndConservation

/-- Symmetric interspecies momentum-exchange coefficient
`\mathcal{A}_{sr} = ρ_s ρ_r / (ρ_s τ_{rs} + ρ_r τ_{sr})`. -/
def momentumExchangeCoeff (ρs ρr τrs τsr : ℝ) : ℝ :=
  ρs * ρr / (ρs * τrs + ρr * τsr)

theorem momentumExchangeCoeff_def (ρs ρr τrs τsr : ℝ) :
    momentumExchangeCoeff ρs ρr τrs τsr = ρs * ρr / (ρs * τrs + ρr * τsr) := rfl

/-- Exact symmetry `\mathcal{A}_{sr} = \mathcal{A}_{rs}` of the momentum-exchange coefficient. -/
theorem momentumExchangeCoeff_symm (ρs ρr τrs τsr : ℝ) :
    momentumExchangeCoeff ρs ρr τrs τsr = momentumExchangeCoeff ρr ρs τsr τrs := by
  rw [momentumExchangeCoeff_def, momentumExchangeCoeff_def]
  ring

/-- `momentumExchangeCoeff` is strictly positive when densities and cross-relaxation times are
positive. -/
theorem momentumExchangeCoeff_pos {ρs ρr τrs τsr : ℝ} (hρs : 0 < ρs) (hρr : 0 < ρr)
    (hτrs : 0 < τrs) (hτsr : 0 < τsr) :
    0 < momentumExchangeCoeff ρs ρr τrs τsr := by
  rw [momentumExchangeCoeff_def]
  positivity

/-- `momentumExchangeCoeff` is nonnegative when densities and cross-relaxation times are
nonnegative. -/
theorem momentumExchangeCoeff_nonneg {ρs ρr τrs τsr : ℝ} (hρs : 0 ≤ ρs) (hρr : 0 ≤ ρr)
    (hτrs : 0 ≤ τrs) (hτsr : 0 ≤ τsr) :
    0 ≤ momentumExchangeCoeff ρs ρr τrs τsr := by
  rw [momentumExchangeCoeff_def]
  positivity

/-- Cross-collision auxiliary total-energy density
`E_{sr} = (3 / 2) * n_s * \hat{T}_{sr} + (1 / 2) * ρ_s * ‖\hat{u}_{sr}‖^2`
(`\eqref{momentum_exchange}`). Also gives `E_s` when evaluated at `(n_s, ρ_s, T_s, u_s)`. -/
def crossTotalEnergy (ns ρs THat : ℝ) (uHat : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  3 / 2 * ns * THat + 1 / 2 * ρs * ‖uHat‖ ^ 2

theorem crossTotalEnergy_def (ns ρs THat : ℝ) (uHat : EuclideanSpace ℝ (Fin 3)) :
    crossTotalEnergy ns ρs THat uHat = 3 / 2 * ns * THat + 1 / 2 * ρs * ‖uHat‖ ^ 2 := rfl

/-- `crossTotalEnergy` is nonnegative for nonnegative densities and temperature. -/
theorem crossTotalEnergy_nonneg {ns ρs THat : ℝ} (hns : 0 ≤ ns) (hρs : 0 ≤ ρs) (hT : 0 ≤ THat)
    (uHat : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ crossTotalEnergy ns ρs THat uHat := by
  rw [crossTotalEnergy_def]
  positivity

/-- Interspecies momentum source `Q_s^M = (ρ_s / τ_{sr}) • (\hat{u}_{sr} - u_s)` for a binary
mixture (`\eqref{momentum_exchange}`). -/
def crossMomentumSource (ρs τsr : ℝ) (uHat us : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (ρs / τsr) • (uHat - us)

theorem crossMomentumSource_def (ρs τsr : ℝ) (uHat us : EuclideanSpace ℝ (Fin 3)) :
    crossMomentumSource ρs τsr uHat us = (ρs / τsr) • (uHat - us) := rfl

@[simp, grind =]
theorem crossMomentumSource_self (ρs τsr : ℝ) (us : EuclideanSpace ℝ (Fin 3)) :
    crossMomentumSource ρs τsr us us = 0 := by
  simp [crossMomentumSource_def]

/-- Interspecies energy source `Q_s^E = (E_{sr} - E_s) / τ_{sr}` for a binary mixture
(`\eqref{momentum_exchange}`). -/
def crossEnergySource (Esr Es τsr : ℝ) : ℝ :=
  (Esr - Es) / τsr

theorem crossEnergySource_def (Esr Es τsr : ℝ) :
    crossEnergySource Esr Es τsr = (Esr - Es) / τsr := rfl

@[simp, grind =]
theorem crossEnergySource_self (Es τsr : ℝ) :
    crossEnergySource Es Es τsr = 0 := by
  simp [crossEnergySource_def]

/-- Momentum-exchange identity (`\eqref{eq:ap-stiff-momentum-exchange}`): substituting the Li
auxiliary velocity `\hat{u}_{sr} = u_s - (ρ_r τ_{sr} / (ρ_s τ_{rs} + ρ_r τ_{sr})) • X_{sr}` into
`crossMomentumSource` yields `Q_s^M = -\mathcal{A}_{sr} • X_{sr}` whenever `τ_{sr} ≠ 0`. -/
theorem crossMomentumSource_eq_neg_momentumExchangeCoeff_smul
    {ρs ρr τrs τsr : ℝ} (hτ : τsr ≠ 0) (us Xsr : EuclideanSpace ℝ (Fin 3)) :
    crossMomentumSource ρs τsr (us - (ρr * τsr / (ρs * τrs + ρr * τsr)) • Xsr) us =
      -(momentumExchangeCoeff ρs ρr τrs τsr) • Xsr := by
  rw [crossMomentumSource_def, momentumExchangeCoeff_def, sub_sub_cancel_left, smul_neg,
    smul_smul, neg_smul]
  congr 1
  field_simp [hτ]

/-- Expanded driving-force form of
`Q_s^M = -\mathcal{A}_{sr} (a_{sr} (u_s - u_r) + b_{sr} (∇ ln T_s + ∇ ln T_r))`
(`\eqref{eq:ap-stiff-momentum-exchange}`). -/
theorem crossMomentumSource_eq_neg_momentumExchangeCoeff_smul_driving
    {ρs ρr τrs τsr : ℝ} (hτ : τsr ≠ 0) (asr bsr : ℝ)
    (us ur gradLogTs gradLogTr : EuclideanSpace ℝ (Fin 3)) :
    let Xsr := asr • (us - ur) + bsr • (gradLogTs + gradLogTr)
    crossMomentumSource ρs τsr (us - (ρr * τsr / (ρs * τrs + ρr * τsr)) • Xsr) us =
      -(momentumExchangeCoeff ρs ρr τrs τsr) • Xsr :=
  crossMomentumSource_eq_neg_momentumExchangeCoeff_smul hτ us _

/-- Exact pairwise momentum conservation `\sum_s Q_s^M = 0` for any skew-symmetric driving force
`X₂₁ = -X₁₂` with nonzero cross-collision relaxation times `τ₁₂, τ₂₁ ≠ 0`. -/
theorem crossMomentumSource_add_eq_zero
    {ρ₁ ρ₂ τ₁₂ τ₂₁ : ℝ} (hτ₁₂ : τ₁₂ ≠ 0) (hτ₂₁ : τ₂₁ ≠ 0)
    {u₁ u₂ X₁₂ X₂₁ : EuclideanSpace ℝ (Fin 3)} (hX : X₂₁ = -X₁₂) :
    crossMomentumSource ρ₁ τ₁₂ (u₁ - (ρ₂ * τ₁₂ / (ρ₁ * τ₂₁ + ρ₂ * τ₁₂)) • X₁₂) u₁ +
      crossMomentumSource ρ₂ τ₂₁ (u₂ - (ρ₁ * τ₂₁ / (ρ₂ * τ₁₂ + ρ₁ * τ₂₁)) • X₂₁) u₂ = 0 := by
  rw [crossMomentumSource_eq_neg_momentumExchangeCoeff_smul hτ₁₂,
    crossMomentumSource_eq_neg_momentumExchangeCoeff_smul hτ₂₁,
    momentumExchangeCoeff_symm ρ₂ ρ₁ τ₁₂ τ₂₁, hX, smul_neg, neg_smul, neg_neg, neg_add_cancel]

/-- Pairwise momentum conservation specialized to symmetric `a₁₂ = a₂₁` and skew-symmetric
`b₁₂ = -b₂₁` driving forces. -/
theorem crossMomentumSource_add_eq_zero_of_params
    {ρ₁ ρ₂ τ₁₂ τ₂₁ a₁₂ a₂₁ b₁₂ b₂₁ : ℝ} (hτ₁₂ : τ₁₂ ≠ 0) (hτ₂₁ : τ₂₁ ≠ 0)
    (ha : a₁₂ = a₂₁) (hb : b₁₂ = -b₂₁)
    (u₁ u₂ gradLogT₁ gradLogT₂ : EuclideanSpace ℝ (Fin 3)) :
    let X₁₂ := a₁₂ • (u₁ - u₂) + b₁₂ • (gradLogT₁ + gradLogT₂)
    let X₂₁ := a₂₁ • (u₂ - u₁) + b₂₁ • (gradLogT₂ + gradLogT₁)
    crossMomentumSource ρ₁ τ₁₂ (u₁ - (ρ₂ * τ₁₂ / (ρ₁ * τ₂₁ + ρ₂ * τ₁₂)) • X₁₂) u₁ +
      crossMomentumSource ρ₂ τ₂₁ (u₂ - (ρ₁ * τ₂₁ / (ρ₂ * τ₁₂ + ρ₁ * τ₂₁)) • X₂₁) u₂ = 0 := by
  intro X₁₂ X₂₁
  refine crossMomentumSource_add_eq_zero hτ₁₂ hτ₂₁ ?_
  dsimp [X₁₂, X₂₁]
  rw [ha, hb]
  simp only [neg_smul]
  rw [← neg_sub u₁ u₂, smul_neg, add_comm gradLogT₂ gradLogT₁]
  abel

private lemma kineticEnergy_exchange_diff {ρs ρr τsr Dρ : ℝ}
    (hτ : τsr ≠ 0) (hDρ : Dρ ≠ 0) (us Xsr : EuclideanSpace ℝ (Fin 3)) :
    (1 / 2 * ρs * ‖us - (ρr * τsr / Dρ) • Xsr‖ ^ 2 - 1 / 2 * ρs * ‖us‖ ^ 2) / τsr =
      -(ρs * ρr / Dρ) * inner ℝ us Xsr + (ρs * ρr ^ 2 * τsr / (2 * Dρ ^ 2)) * ‖Xsr‖ ^ 2 := by
  have hnorm : ‖us - (ρr * τsr / Dρ) • Xsr‖ ^ 2 =
      ‖us‖ ^ 2 - 2 * (ρr * τsr / Dρ) * inner ℝ us Xsr + (ρr * τsr / Dρ) ^ 2 * ‖Xsr‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hnorm]
  field_simp [hτ, hDρ]
  ring

/-- Exact pairwise energy conservation `\sum_s Q_s^E = 0` for the Li auxiliary velocities and
temperatures, valid unconditionally for any skew-symmetric driving data `X₂₁ = -X₁₂` and
`Y₂₁ = -Y₁₂` whenever the relaxation times and denominators are nonzero. -/
theorem crossEnergySource_add_eq_zero
    {n₁ n₂ ρ₁ ρ₂ τ₁₂ τ₂₁ T₁ T₂ Y₁₂ Y₂₁ : ℝ}
    (hτ₁₂ : τ₁₂ ≠ 0) (hτ₂₁ : τ₂₁ ≠ 0)
    (hDρ : ρ₁ * τ₂₁ + ρ₂ * τ₁₂ ≠ 0) (hDn : n₁ * τ₂₁ + n₂ * τ₁₂ ≠ 0)
    {u₁ u₂ X₁₂ X₂₁ : EuclideanSpace ℝ (Fin 3)}
    (hX : X₂₁ = -X₁₂) (hY : Y₂₁ = -Y₁₂) :
    let Dρ₁₂ := ρ₁ * τ₂₁ + ρ₂ * τ₁₂
    let Dρ₂₁ := ρ₂ * τ₁₂ + ρ₁ * τ₂₁
    let Dn₁₂ := n₁ * τ₂₁ + n₂ * τ₁₂
    let Dn₂₁ := n₂ * τ₁₂ + n₁ * τ₂₁
    let uHat₁₂ := u₁ - (ρ₂ * τ₁₂ / Dρ₁₂) • X₁₂
    let uHat₂₁ := u₂ - (ρ₁ * τ₂₁ / Dρ₂₁) • X₂₁
    let THat₁₂ := T₁ - (n₂ * τ₁₂ / Dn₁₂) * Y₁₂ -
      (ρ₁ * ρ₂ * τ₁₂ * τ₂₁ * inner ℝ X₁₂ (X₁₂ - (2 : ℝ) • (u₁ - u₂))) / (3 * Dn₁₂ * Dρ₁₂)
    let THat₂₁ := T₂ - (n₁ * τ₂₁ / Dn₂₁) * Y₂₁ -
      (ρ₂ * ρ₁ * τ₂₁ * τ₁₂ * inner ℝ X₂₁ (X₂₁ - (2 : ℝ) • (u₂ - u₁))) / (3 * Dn₂₁ * Dρ₂₁)
    crossEnergySource (crossTotalEnergy n₁ ρ₁ THat₁₂ uHat₁₂) (crossTotalEnergy n₁ ρ₁ T₁ u₁) τ₁₂ +
      crossEnergySource (crossTotalEnergy n₂ ρ₂ THat₂₁ uHat₂₁) (crossTotalEnergy n₂ ρ₂ T₂ u₂) τ₂₁ =
        0 := by
  intro Dρ₁₂ Dρ₂₁ Dn₁₂ Dn₂₁ uHat₁₂ uHat₂₁ THat₁₂ THat₂₁
  have hDρ_eq : Dρ₂₁ = Dρ₁₂ := add_comm _ _
  have hDn_eq : Dn₂₁ = Dn₁₂ := add_comm _ _
  have hinner_quad : inner ℝ X₁₂ (X₁₂ - (2 : ℝ) • (u₁ - u₂)) =
      ‖X₁₂‖ ^ 2 - 2 * inner ℝ X₁₂ (u₁ - u₂) := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hinner_quad_symm : inner ℝ X₂₁ (X₂₁ - (2 : ℝ) • (u₂ - u₁)) =
      ‖X₁₂‖ ^ 2 - 2 * inner ℝ X₁₂ (u₁ - u₂) := by
    have hvec : X₂₁ - (2 : ℝ) • (u₂ - u₁) = -(X₁₂ - (2 : ℝ) • (u₁ - u₂)) := by
      rw [hX, ← neg_sub u₁ u₂, smul_neg, sub_neg_eq_add, neg_sub', sub_neg_eq_add]
    rw [hvec, hX, inner_neg_neg, hinner_quad]
  have hsplit₁ : crossEnergySource (crossTotalEnergy n₁ ρ₁ THat₁₂ uHat₁₂)
      (crossTotalEnergy n₁ ρ₁ T₁ u₁) τ₁₂ =
      (3 / 2 * n₁ * (THat₁₂ - T₁)) / τ₁₂ +
        (1 / 2 * ρ₁ * ‖uHat₁₂‖ ^ 2 - 1 / 2 * ρ₁ * ‖u₁‖ ^ 2) / τ₁₂ := by
    rw [crossEnergySource_def, crossTotalEnergy_def, crossTotalEnergy_def]
    ring
  have hsplit₂ : crossEnergySource (crossTotalEnergy n₂ ρ₂ THat₂₁ uHat₂₁)
      (crossTotalEnergy n₂ ρ₂ T₂ u₂) τ₂₁ =
      (3 / 2 * n₂ * (THat₂₁ - T₂)) / τ₂₁ +
        (1 / 2 * ρ₂ * ‖uHat₂₁‖ ^ 2 - 1 / 2 * ρ₂ * ‖u₂‖ ^ 2) / τ₂₁ := by
    rw [crossEnergySource_def, crossTotalEnergy_def, crossTotalEnergy_def]
    ring
  have hK₁ : (1 / 2 * ρ₁ * ‖uHat₁₂‖ ^ 2 - 1 / 2 * ρ₁ * ‖u₁‖ ^ 2) / τ₁₂ =
      -(ρ₁ * ρ₂ / Dρ₁₂) * inner ℝ u₁ X₁₂ + (ρ₁ * ρ₂ ^ 2 * τ₁₂ / (2 * Dρ₁₂ ^ 2)) * ‖X₁₂‖ ^ 2 :=
    kineticEnergy_exchange_diff hτ₁₂ hDρ u₁ X₁₂
  have hK₂ : (1 / 2 * ρ₂ * ‖uHat₂₁‖ ^ 2 - 1 / 2 * ρ₂ * ‖u₂‖ ^ 2) / τ₂₁ =
      (ρ₂ * ρ₁ / Dρ₁₂) * inner ℝ u₂ X₁₂ + (ρ₂ * ρ₁ ^ 2 * τ₂₁ / (2 * Dρ₁₂ ^ 2)) * ‖X₁₂‖ ^ 2 := by
    have hk := kineticEnergy_exchange_diff (ρs := ρ₂) (ρr := ρ₁) (Dρ := Dρ₂₁)
      hτ₂₁ (hDρ_eq ▸ hDρ) u₂ X₂₁
    have huHat₂₁_eq : uHat₂₁ = u₂ - (ρ₁ * τ₂₁ / Dρ₂₁) • X₂₁ := rfl
    rw [← huHat₂₁_eq, hDρ_eq, hX, inner_neg_right, norm_neg] at hk
    rw [hk]
    ring
  have hux : inner ℝ X₁₂ (u₁ - u₂) = inner ℝ u₁ X₁₂ - inner ℝ u₂ X₁₂ := by
    rw [inner_sub_right, real_inner_comm X₁₂ u₁, real_inner_comm X₁₂ u₂]
  rw [hsplit₁, hsplit₂, hK₁, hK₂]
  simp only [THat₁₂, THat₂₁, hDρ_eq, hDn_eq, hY, hinner_quad, hinner_quad_symm, hux]
  change (3 / 2 * n₁ * (T₁ - n₂ * τ₁₂ / Dn₁₂ * Y₁₂ -
      ρ₁ * ρ₂ * τ₁₂ * τ₂₁ * (‖X₁₂‖ ^ 2 - 2 * (inner ℝ u₁ X₁₂ - inner ℝ u₂ X₁₂)) /
        (3 * Dn₁₂ * Dρ₁₂) - T₁)) / τ₁₂ +
    (-(ρ₁ * ρ₂ / Dρ₁₂) * inner ℝ u₁ X₁₂ + ρ₁ * ρ₂ ^ 2 * τ₁₂ / (2 * Dρ₁₂ ^ 2) * ‖X₁₂‖ ^ 2) +
    ((3 / 2 * n₂ * (T₂ - n₁ * τ₂₁ / Dn₁₂ * (-Y₁₂) -
        ρ₂ * ρ₁ * τ₂₁ * τ₁₂ * (‖X₁₂‖ ^ 2 - 2 * (inner ℝ u₁ X₁₂ - inner ℝ u₂ X₁₂)) /
          (3 * Dn₁₂ * Dρ₁₂) - T₂)) / τ₂₁ +
      (ρ₂ * ρ₁ / Dρ₁₂ * inner ℝ u₂ X₁₂ + ρ₂ * ρ₁ ^ 2 * τ₂₁ / (2 * Dρ₁₂ ^ 2) * ‖X₁₂‖ ^ 2)) = 0
  have hclear : (3 / 2 * n₁ * (T₁ - n₂ * τ₁₂ / Dn₁₂ * Y₁₂ -
      ρ₁ * ρ₂ * τ₁₂ * τ₂₁ * (‖X₁₂‖ ^ 2 - 2 * (inner ℝ u₁ X₁₂ - inner ℝ u₂ X₁₂)) /
        (3 * Dn₁₂ * Dρ₁₂) - T₁)) / τ₁₂ +
      ((3 / 2 * n₂ * (T₂ - n₁ * τ₂₁ / Dn₁₂ * (-Y₁₂) -
          ρ₂ * ρ₁ * τ₂₁ * τ₁₂ * (‖X₁₂‖ ^ 2 - 2 * (inner ℝ u₁ X₁₂ - inner ℝ u₂ X₁₂)) /
            (3 * Dn₁₂ * Dρ₁₂) - T₂)) / τ₂₁) =
      -(ρ₁ * ρ₂ / (2 * Dρ₁₂)) * (‖X₁₂‖ ^ 2 - 2 * (inner ℝ u₁ X₁₂ - inner ℝ u₂ X₁₂)) := by
    have h1 : (3 / 2 * n₁ * (T₁ - n₂ * τ₁₂ / Dn₁₂ * Y₁₂ -
        ρ₁ * ρ₂ * τ₁₂ * τ₂₁ * (‖X₁₂‖ ^ 2 - 2 * (inner ℝ u₁ X₁₂ - inner ℝ u₂ X₁₂)) /
          (3 * Dn₁₂ * Dρ₁₂) - T₁)) / τ₁₂ +
        ((3 / 2 * n₂ * (T₂ - n₁ * τ₂₁ / Dn₁₂ * (-Y₁₂) -
            ρ₂ * ρ₁ * τ₂₁ * τ₁₂ * (‖X₁₂‖ ^ 2 - 2 * (inner ℝ u₁ X₁₂ - inner ℝ u₂ X₁₂)) /
              (3 * Dn₁₂ * Dρ₁₂) - T₂)) / τ₂₁) =
        -(n₁ * τ₂₁ + n₂ * τ₁₂) / Dn₁₂ * (ρ₁ * ρ₂ / (2 * Dρ₁₂)) *
          (‖X₁₂‖ ^ 2 - 2 * (inner ℝ u₁ X₁₂ - inner ℝ u₂ X₁₂)) := by
      field_simp [hτ₁₂, hτ₂₁, hDn, hDρ]; ring
    rw [h1, neg_div, div_self hDn]; ring
  have hkin : (-(ρ₁ * ρ₂ / Dρ₁₂) * inner ℝ u₁ X₁₂ +
      ρ₁ * ρ₂ ^ 2 * τ₁₂ / (2 * Dρ₁₂ ^ 2) * ‖X₁₂‖ ^ 2) +
      (ρ₂ * ρ₁ / Dρ₁₂ * inner ℝ u₂ X₁₂ +
      ρ₂ * ρ₁ ^ 2 * τ₂₁ / (2 * Dρ₁₂ ^ 2) * ‖X₁₂‖ ^ 2) =
      (ρ₁ * ρ₂ / (2 * Dρ₁₂)) * (‖X₁₂‖ ^ 2 - 2 * (inner ℝ u₁ X₁₂ - inner ℝ u₂ X₁₂)) := by
    have hinv : (ρ₁ * τ₂₁ + ρ₂ * τ₁₂) * Dρ₁₂⁻¹ ^ 2 = Dρ₁₂⁻¹ := by
      change Dρ₁₂ * Dρ₁₂⁻¹ ^ 2 = Dρ₁₂⁻¹
      rw [sq, ← mul_assoc, mul_inv_cancel₀ hDρ, one_mul]
    simp only [div_eq_mul_inv, mul_inv]
    calc
      -(ρ₁ * ρ₂ * Dρ₁₂⁻¹) * inner ℝ u₁ X₁₂ +
            ρ₁ * ρ₂ ^ 2 * τ₁₂ * (2⁻¹ * (Dρ₁₂ ^ 2)⁻¹) * ‖X₁₂‖ ^ 2 +
          (ρ₂ * ρ₁ * Dρ₁₂⁻¹ * inner ℝ u₂ X₁₂ +
            ρ₂ * ρ₁ ^ 2 * τ₂₁ * (2⁻¹ * (Dρ₁₂ ^ 2)⁻¹) * ‖X₁₂‖ ^ 2) =
          -(ρ₁ * ρ₂ * (inner ℝ u₁ X₁₂ - inner ℝ u₂ X₁₂) * Dρ₁₂⁻¹) +
            (ρ₁ * ρ₂ * 2⁻¹ * ‖X₁₂‖ ^ 2) * ((ρ₁ * τ₂₁ + ρ₂ * τ₁₂) * Dρ₁₂⁻¹ ^ 2) := by
        rw [← inv_pow Dρ₁₂ 2]; ring
      _ = -(ρ₁ * ρ₂ * (inner ℝ u₁ X₁₂ - inner ℝ u₂ X₁₂) * Dρ₁₂⁻¹) +
            (ρ₁ * ρ₂ * 2⁻¹ * ‖X₁₂‖ ^ 2) * Dρ₁₂⁻¹ := by
        rw [hinv]
      _ = ρ₁ * ρ₂ * (2⁻¹ * Dρ₁₂⁻¹) * (‖X₁₂‖ ^ 2 - 2 * (inner ℝ u₁ X₁₂ - inner ℝ u₂ X₁₂)) := by
        ring
  linear_combination hclear + hkin

/-- Pairwise energy conservation specialized to symmetric `a₁₂ = a₂₁`, `c₁₂ = c₂₁` and
skew-symmetric `b₁₂ = -b₂₁`, `d₁₂ = -d₂₁`. -/
theorem crossEnergySource_add_eq_zero_of_params
    {n₁ n₂ ρ₁ ρ₂ τ₁₂ τ₂₁ T₁ T₂ a₁₂ a₂₁ b₁₂ b₂₁ c₁₂ c₂₁ d₁₂ d₂₁ : ℝ}
    (hτ₁₂ : τ₁₂ ≠ 0) (hτ₂₁ : τ₂₁ ≠ 0)
    (hDρ : ρ₁ * τ₂₁ + ρ₂ * τ₁₂ ≠ 0) (hDn : n₁ * τ₂₁ + n₂ * τ₁₂ ≠ 0)
    (ha : a₁₂ = a₂₁) (hb : b₁₂ = -b₂₁) (hc : c₁₂ = c₂₁) (hd : d₁₂ = -d₂₁)
    (u₁ u₂ gradLogT₁ gradLogT₂ : EuclideanSpace ℝ (Fin 3)) :
    let Dρ₁₂ := ρ₁ * τ₂₁ + ρ₂ * τ₁₂
    let Dρ₂₁ := ρ₂ * τ₁₂ + ρ₁ * τ₂₁
    let Dn₁₂ := n₁ * τ₂₁ + n₂ * τ₁₂
    let Dn₂₁ := n₂ * τ₁₂ + n₁ * τ₂₁
    let X₁₂ := a₁₂ • (u₁ - u₂) + b₁₂ • (gradLogT₁ + gradLogT₂)
    let X₂₁ := a₂₁ • (u₂ - u₁) + b₂₁ • (gradLogT₂ + gradLogT₁)
    let Y₁₂ := c₁₂ * (T₁ - T₂) + d₁₂ * ‖u₁ - u₂‖ ^ 2
    let Y₂₁ := c₂₁ * (T₂ - T₁) + d₂₁ * ‖u₂ - u₁‖ ^ 2
    let uHat₁₂ := u₁ - (ρ₂ * τ₁₂ / Dρ₁₂) • X₁₂
    let uHat₂₁ := u₂ - (ρ₁ * τ₂₁ / Dρ₂₁) • X₂₁
    let THat₁₂ := T₁ - (n₂ * τ₁₂ / Dn₁₂) * Y₁₂ -
      (ρ₁ * ρ₂ * τ₁₂ * τ₂₁ * inner ℝ X₁₂ (X₁₂ - (2 : ℝ) • (u₁ - u₂))) / (3 * Dn₁₂ * Dρ₁₂)
    let THat₂₁ := T₂ - (n₁ * τ₂₁ / Dn₂₁) * Y₂₁ -
      (ρ₂ * ρ₁ * τ₂₁ * τ₁₂ * inner ℝ X₂₁ (X₂₁ - (2 : ℝ) • (u₂ - u₁))) / (3 * Dn₂₁ * Dρ₂₁)
    crossEnergySource (crossTotalEnergy n₁ ρ₁ THat₁₂ uHat₁₂) (crossTotalEnergy n₁ ρ₁ T₁ u₁) τ₁₂ +
      crossEnergySource (crossTotalEnergy n₂ ρ₂ THat₂₁ uHat₂₁) (crossTotalEnergy n₂ ρ₂ T₂ u₂) τ₂₁ =
        0 := by
  intro Dρ₁₂ Dρ₂₁ Dn₁₂ Dn₂₁ X₁₂ X₂₁ Y₁₂ Y₂₁ uHat₁₂ uHat₂₁ THat₁₂ THat₂₁
  have hX : X₂₁ = -X₁₂ := by
    dsimp [X₁₂, X₂₁]
    rw [ha, hb]
    simp only [neg_smul]
    rw [← neg_sub u₁ u₂, smul_neg, add_comm gradLogT₂ gradLogT₁]
    abel
  have hY : Y₂₁ = -Y₁₂ := by
    dsimp [Y₁₂, Y₂₁]
    rw [hc, hd, norm_sub_rev]
    ring
  exact crossEnergySource_add_eq_zero hτ₁₂ hτ₂₁ hDρ hDn hX hY

end ExchangeAndConservation

section ConstitutiveCoefficients

/-- Total species collision frequency `ν_s = τ_{ss}⁻¹ + τ_{sr}⁻¹`
(`\eqref{eq:complete_heat_coefficients}`). -/
def totalCollisionFreq (τss τsr : ℝ) : ℝ :=
  τss⁻¹ + τsr⁻¹

theorem totalCollisionFreq_def (τss τsr : ℝ) :
    totalCollisionFreq τss τsr = τss⁻¹ + τsr⁻¹ := rfl

/-- `totalCollisionFreq` is strictly positive for positive relaxation times. -/
theorem totalCollisionFreq_pos {τss τsr : ℝ} (hss : 0 < τss) (hsr : 0 < τsr) :
    0 < totalCollisionFreq τss τsr := by
  rw [totalCollisionFreq_def]
  positivity

/-- Heat-flux relaxation time `t_{q,s} = (Pr / τ_{ss} + φ_{sr} * Pr / τ_{sr})⁻¹`
(`\eqref{eq:complete_heat_coefficients}`). -/
def heatFluxRelaxTime (Pr varphi_sr τss τsr : ℝ) : ℝ :=
  (Pr / τss + varphi_sr * Pr / τsr)⁻¹

theorem heatFluxRelaxTime_def (Pr varphi_sr τss τsr : ℝ) :
    heatFluxRelaxTime Pr varphi_sr τss τsr = (Pr / τss + varphi_sr * Pr / τsr)⁻¹ := rfl

/-- `heatFluxRelaxTime` is strictly positive for positive `Pr`, `φ_{sr}`, `τ_{ss}`, and `τ_{sr}`.
-/
theorem heatFluxRelaxTime_pos {Pr varphi_sr τss τsr : ℝ}
    (hPr : 0 < Pr) (hφ : 0 < varphi_sr) (hss : 0 < τss) (hsr : 0 < τsr) :
    0 < heatFluxRelaxTime Pr varphi_sr τss τsr := by
  rw [heatFluxRelaxTime_def]
  positivity

/-- Diffusion-induced heat-flux coefficient
`Λ_{sr} = (5 * T / (2 * m_s)) * t_{q,s} * γ_{sr} * a_{sr} * \mathcal{A}_{sr}`
(`\eqref{eq:complete_heat_coefficients}`). -/
def diffusionHeatCoeff (T ms tqs γsr asr Asr : ℝ) : ℝ :=
  5 * T / (2 * ms) * tqs * γsr * asr * Asr

theorem diffusionHeatCoeff_def (T ms tqs γsr asr Asr : ℝ) :
    diffusionHeatCoeff T ms tqs γsr asr Asr = 5 * T / (2 * ms) * tqs * γsr * asr * Asr := rfl

/-- Nominal species viscosity `μ_s^0 = n_s * T_s / ν_s` (`\eqref{eq:complete_heat_coefficients}`).
-/
def nominalViscosity (ns Ts νs : ℝ) : ℝ :=
  ns * Ts / νs

theorem nominalViscosity_def (ns Ts νs : ℝ) :
    nominalViscosity ns Ts νs = ns * Ts / νs := rfl

/-- `nominalViscosity` is strictly positive for positive `n_s`, `T_s`, and `ν_s`. -/
theorem nominalViscosity_pos {ns Ts νs : ℝ} (hn : 0 < ns) (hT : 0 < Ts) (hν : 0 < νs) :
    0 < nominalViscosity ns Ts νs := by
  rw [nominalViscosity_def]
  positivity

/-- Nominal species thermal conductivity `κ_s^0 = (5 * n_s * T / (2 * m_s)) * t_{q,s}`
(`\eqref{eq:complete_heat_coefficients}`). -/
def nominalThermalConductivity (ns T ms tqs : ℝ) : ℝ :=
  5 * ns * T / (2 * ms) * tqs

theorem nominalThermalConductivity_def (ns T ms tqs : ℝ) :
    nominalThermalConductivity ns T ms tqs = 5 * ns * T / (2 * ms) * tqs := rfl

/-- `nominalThermalConductivity` is strictly positive for positive `n_s`, `T`, `m_s`, and `t_{q,s}`.
-/
theorem nominalThermalConductivity_pos {ns T ms tqs : ℝ}
    (hn : 0 < ns) (hT : 0 < T) (hm : 0 < ms) (htq : 0 < tqs) :
    0 < nominalThermalConductivity ns T ms tqs := by
  rw [nominalThermalConductivity_def]
  positivity

/-- Effective species thermal conductivity
`κ_s^{\mathrm{eff}} = κ_s^0 - 2 * b_{sr} / (a_{sr} * T) * Λ_{sr}`
(`\eqref{eq:complete_heat_coefficients}`). -/
def effectiveThermalConductivity (κ0 bsr asr T Λsr : ℝ) : ℝ :=
  κ0 - 2 * bsr / (asr * T) * Λsr

theorem effectiveThermalConductivity_def (κ0 bsr asr T Λsr : ℝ) :
    effectiveThermalConductivity κ0 bsr asr T Λsr = κ0 - 2 * bsr / (asr * T) * Λsr := rfl

/-- Expanded form of `effectiveThermalConductivity` upon substituting `Λ_{sr}` when `a_{sr} ≠ 0`
and `T ≠ 0`. -/
theorem effectiveThermalConductivity_eq_sub_diffusion {ns T ms tqs bsr asr γsr Asr : ℝ}
    (ha : asr ≠ 0) (hT : T ≠ 0) :
    effectiveThermalConductivity (nominalThermalConductivity ns T ms tqs) bsr asr T
        (diffusionHeatCoeff T ms tqs γsr asr Asr) =
      5 * ns * T / (2 * ms) * tqs - 5 * bsr / ms * tqs * γsr * Asr := by
  rw [effectiveThermalConductivity_def, nominalThermalConductivity_def, diffusionHeatCoeff_def]
  field_simp [ha, hT]

/-- Viscous Knudsen limiting factor
`β_{s,μ} = Kn_s⁻¹ * min Kn_s ((n_s * φ_{ss} + n_r * φ_{sr}) / n)`
(`\eqref{eq:nominal_NSF_constitutive}`). -/
def viscousKnudsenFactor (kn_s n ns nr ϕss ϕsr : ℝ) : ℝ :=
  kn_s⁻¹ * min kn_s ((ns * ϕss + nr * ϕsr) / n)

theorem viscousKnudsenFactor_def (kn_s n ns nr ϕss ϕsr : ℝ) :
    viscousKnudsenFactor kn_s n ns nr ϕss ϕsr =
      kn_s⁻¹ * min kn_s ((ns * ϕss + nr * ϕsr) / n) := rfl

/-- Thermal Knudsen limiting factor
`β_{s,κ} = Kn_s⁻¹ * min Kn_s ((n_s * (φ_{ss} * ϕ_{ss}) + n_r * (φ_{sr} * ϕ_{sr})) / n)`
(`\eqref{eq:nominal_NSF_constitutive}`). -/
def thermalKnudsenFactor (kn_s n ns nr ϕss varphi_ss ϕsr varphi_sr : ℝ) : ℝ :=
  kn_s⁻¹ * min kn_s ((ns * (ϕss * varphi_ss) + nr * (ϕsr * varphi_sr)) / n)

theorem thermalKnudsenFactor_def (kn_s n ns nr ϕss varphi_ss ϕsr varphi_sr : ℝ) :
    thermalKnudsenFactor kn_s n ns nr ϕss varphi_ss ϕsr varphi_sr =
      kn_s⁻¹ * min kn_s ((ns * (ϕss * varphi_ss) + nr * (ϕsr * varphi_sr)) / n) := rfl

/-- Viscous Knudsen limiting factor never exceeds `1` when `0 < Kn_s`. -/
theorem viscousKnudsenFactor_le_one {kn_s : ℝ} (hkn : 0 < kn_s) (n ns nr ϕss ϕsr : ℝ) :
    viscousKnudsenFactor kn_s n ns nr ϕss ϕsr ≤ 1 := by
  rw [viscousKnudsenFactor_def]
  calc
    kn_s⁻¹ * min kn_s ((ns * ϕss + nr * ϕsr) / n) ≤ kn_s⁻¹ * kn_s :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (inv_nonneg.mpr hkn.le)
    _ = 1 := inv_mul_cancel₀ hkn.ne'

/-- Thermal Knudsen limiting factor never exceeds `1` when `0 < Kn_s`. -/
theorem thermalKnudsenFactor_le_one {kn_s : ℝ} (hkn : 0 < kn_s)
    (n ns nr ϕss varphi_ss ϕsr varphi_sr : ℝ) :
    thermalKnudsenFactor kn_s n ns nr ϕss varphi_ss ϕsr varphi_sr ≤ 1 := by
  rw [thermalKnudsenFactor_def]
  calc
    kn_s⁻¹ * min kn_s ((ns * (ϕss * varphi_ss) + nr * (ϕsr * varphi_sr)) / n) ≤
        kn_s⁻¹ * kn_s :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (inv_nonneg.mpr hkn.le)
    _ = 1 := inv_mul_cancel₀ hkn.ne'

/-- Viscous Knudsen limiting factor is strictly positive under positive parameters. -/
theorem viscousKnudsenFactor_pos {kn_s n ns nr ϕss ϕsr : ℝ}
    (hkn : 0 < kn_s) (hn : 0 < n) (hpos : 0 < ns * ϕss + nr * ϕsr) :
    0 < viscousKnudsenFactor kn_s n ns nr ϕss ϕsr := by
  rw [viscousKnudsenFactor_def]
  exact mul_pos (inv_pos.mpr hkn) (lt_min hkn (div_pos hpos hn))

/-- Thermal Knudsen limiting factor is strictly positive under positive parameters. -/
theorem thermalKnudsenFactor_pos {kn_s n ns nr ϕss varphi_ss ϕsr varphi_sr : ℝ}
    (hkn : 0 < kn_s) (hn : 0 < n)
    (hpos : 0 < ns * (ϕss * varphi_ss) + nr * (ϕsr * varphi_sr)) :
    0 < thermalKnudsenFactor kn_s n ns nr ϕss varphi_ss ϕsr varphi_sr := by
  rw [thermalKnudsenFactor_def]
  exact mul_pos (inv_pos.mpr hkn) (lt_min hkn (div_pos hpos hn))

/-- Continuum limit: `β_{s,μ} = 1` when `0 < Kn_s ≤ (n_s * φ_{ss} + n_r * φ_{sr}) / n`. -/
theorem viscousKnudsenFactor_eq_one_of_le {kn_s n ns nr ϕss ϕsr : ℝ}
    (hkn : 0 < kn_s) (hle : kn_s ≤ (ns * ϕss + nr * ϕsr) / n) :
    viscousKnudsenFactor kn_s n ns nr ϕss ϕsr = 1 := by
  rw [viscousKnudsenFactor_def, min_eq_left hle, inv_mul_cancel₀ hkn.ne']

/-- Continuum limit: `β_{s,κ} = 1` when `0 < Kn_s` is bounded by the weighted collision ratio. -/
theorem thermalKnudsenFactor_eq_one_of_le {kn_s n ns nr ϕss varphi_ss ϕsr varphi_sr : ℝ}
    (hkn : 0 < kn_s)
    (hle : kn_s ≤ (ns * (ϕss * varphi_ss) + nr * (ϕsr * varphi_sr)) / n) :
    thermalKnudsenFactor kn_s n ns nr ϕss varphi_ss ϕsr varphi_sr = 1 := by
  rw [thermalKnudsenFactor_def, min_eq_left hle, inv_mul_cancel₀ hkn.ne']

/-- Rarefied regime: when `(n_s * φ_{ss} + n_r * φ_{sr}) / n ≤ Kn_s`, `β_{s,μ}` reduces to the
Knudsen-rescaled ratio `((n_s * φ_{ss} + n_r * φ_{sr}) / n) / Kn_s`. -/
theorem viscousKnudsenFactor_eq_div_of_le {kn_s n ns nr ϕss ϕsr : ℝ}
    (hle : (ns * ϕss + nr * ϕsr) / n ≤ kn_s) :
    viscousKnudsenFactor kn_s n ns nr ϕss ϕsr = ((ns * ϕss + nr * ϕsr) / n) / kn_s := by
  rw [viscousKnudsenFactor_def, min_eq_right hle, inv_mul_eq_div]

/-- Rarefied regime: when `(n_s * φ_{ss} + n_r * φ_{sr}) / n < Kn_s` and `0 < Kn_s`, `β_{s,μ} < 1`.
-/
theorem viscousKnudsenFactor_lt_one_of_lt {kn_s n ns nr ϕss ϕsr : ℝ}
    (hkn : 0 < kn_s) (hlt : (ns * ϕss + nr * ϕsr) / n < kn_s) :
    viscousKnudsenFactor kn_s n ns nr ϕss ϕsr < 1 := by
  rw [viscousKnudsenFactor_eq_div_of_le hlt.le]
  exact (div_lt_one hkn).mpr hlt

/-- Rarefied regime: when the weighted collision ratio is below `Kn_s` and `0 < Kn_s`,
`β_{s,κ} < 1`. -/
theorem thermalKnudsenFactor_lt_one_of_lt {kn_s n ns nr ϕss varphi_ss ϕsr varphi_sr : ℝ}
    (hkn : 0 < kn_s)
    (hlt : (ns * (ϕss * varphi_ss) + nr * (ϕsr * varphi_sr)) / n < kn_s) :
    thermalKnudsenFactor kn_s n ns nr ϕss varphi_ss ϕsr varphi_sr < 1 := by
  rw [thermalKnudsenFactor_def, min_eq_right hlt.le, inv_mul_eq_div]
  exact (div_lt_one hkn).mpr hlt

/-- Reference species viscosity `μ_s^{\ast} = β_{s,μ} * μ_s^0`
(`\eqref{eq:nominal_NSF_constitutive}`). -/
def refViscosity (βμ μ0 : ℝ) : ℝ :=
  βμ * μ0

theorem refViscosity_def (βμ μ0 : ℝ) : refViscosity βμ μ0 = βμ * μ0 := rfl

/-- `refViscosity` is positive when `β_{s,μ} > 0` and `μ_s^0 > 0`. -/
theorem refViscosity_pos {βμ μ0 : ℝ} (hβ : 0 < βμ) (hμ : 0 < μ0) :
    0 < refViscosity βμ μ0 :=
  mul_pos hβ hμ

/-- Reference species thermal conductivity `κ_s^{\ast} = β_{s,κ} * κ_s^{\mathrm{eff}}`
(`\eqref{eq:nominal_NSF_constitutive}`). -/
def refThermalConductivity (βκ κeff : ℝ) : ℝ :=
  βκ * κeff

theorem refThermalConductivity_def (βκ κeff : ℝ) :
    refThermalConductivity βκ κeff = βκ * κeff := rfl

/-- `refThermalConductivity` is positive when `β_{s,κ} > 0` and `κ_s^{\mathrm{eff}} > 0`. -/
theorem refThermalConductivity_pos {βκ κeff : ℝ} (hβ : 0 < βκ) (hκ : 0 < κeff) :
    0 < refThermalConductivity βκ κeff :=
  mul_pos hβ hκ

end ConstitutiveCoefficients

section SpatialCalculusAndConstitutive

/-- Spatial Jacobian matrix `(∇ u)(x)` with entries `(velJacobian u x) i j = ∂_j u_i(x)`. -/
def velJacobian (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.basisFun (Fin 3) ℝ j)

theorem velJacobian_def (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    velJacobian u x =
      Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.basisFun (Fin 3) ℝ j) := rfl

@[simp, grind =]
theorem velJacobian_apply (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    velJacobian u x i j = fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.basisFun (Fin 3) ℝ j) := rfl

@[simp]
theorem velJacobian_const (u₀ x : EuclideanSpace ℝ (Fin 3)) :
    velJacobian (fun _ ↦ u₀) x = 0 := by
  ext i j
  simp [velJacobian_apply]

/-- Spatial divergence `∇ · v(x) = ∑ i, ∂_i v_i(x)` of a 3D vector field. -/
def spatialDiv (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun y ↦ v y i) x (EuclideanSpace.basisFun (Fin 3) ℝ i)

theorem spatialDiv_def (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    spatialDiv v x =
      ∑ i : Fin 3, fderiv ℝ (fun y ↦ v y i) x (EuclideanSpace.basisFun (Fin 3) ℝ i) := rfl

/-- The trace of the velocity Jacobian equals the spatial divergence. -/
@[simp, grind =]
theorem trace_velJacobian (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix.trace (velJacobian u x) = spatialDiv u x := rfl

@[simp]
theorem spatialDiv_const (v₀ x : EuclideanSpace ℝ (Fin 3)) :
    spatialDiv (fun _ ↦ v₀) x = 0 := by
  simp [spatialDiv_def]

/-- Additivity of `spatialDiv` for vector fields differentiable at `x`. -/
theorem spatialDiv_add {v₁ v₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hv₁ : DifferentiableAt ℝ v₁ x)
    (hv₂ : DifferentiableAt ℝ v₂ x) :
    spatialDiv (fun y ↦ v₁ y + v₂ y) x = spatialDiv v₁ x + spatialDiv v₂ x := by
  have hcoord : ∀ (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      DifferentiableAt ℝ v x → ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ v y i) x :=
    fun v hv i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hv
  rw [spatialDiv_def, spatialDiv_def, spatialDiv_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := hcoord v₁ hv₁ i
  have h2 := hcoord v₂ hv₂ i
  change fderiv ℝ (fun y ↦ v₁ y i + v₂ y i) x (EuclideanSpace.basisFun (Fin 3) ℝ i) = _
  rw [fderiv_fun_add h1 h2, add_apply]

/-- Sum rule for `spatialDiv` over finite species/index sums. -/
theorem spatialDiv_sum {ι : Type*} (s : Finset ι)
    {v : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hv : ∀ k ∈ s, DifferentiableAt ℝ (v k) x) :
    spatialDiv (fun y ↦ ∑ k ∈ s, v k y) x = ∑ k ∈ s, spatialDiv (v k) x := by
  rw [spatialDiv_def]
  simp_rw [spatialDiv_def]
  have hswap : (∑ i : Fin 3, fderiv ℝ (fun y ↦ (∑ k ∈ s, v k y) i) x
      (EuclideanSpace.basisFun (Fin 3) ℝ i)) =
      ∑ i : Fin 3, ∑ k ∈ s,
        fderiv ℝ (fun y ↦ v k y i) x (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord : ∀ k ∈ s, DifferentiableAt ℝ (fun y ↦ v k y i) x :=
      fun k hk ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x (hv k hk)
    have hfun : (fun y ↦ (∑ k ∈ s, v k y) i) = fun y ↦ ∑ k ∈ s, v k y i := by
      funext y; simp [Finset.sum_apply]
    rw [hfun, fderiv_fun_sum hcoord, sum_apply]
  rw [hswap, Finset.sum_comm]

/-- Spatial gradient vector `∇ φ(x)` with coordinate `i` given by `∂_i φ(x)`. -/
def scalarGrad (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 3) ℝ i)

theorem scalarGrad_def (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    scalarGrad φ x =
      WithLp.toLp 2 fun i ↦ fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 3) ℝ i) := rfl

@[simp, grind =]
theorem scalarGrad_apply (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) :
    scalarGrad φ x i = fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 3) ℝ i) := rfl

@[simp]
theorem scalarGrad_const (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    scalarGrad (fun _ ↦ c) x = 0 := by
  ext i
  simp [scalarGrad_apply]

/-- `scalarGrad` agrees unconditionally with Mathlib's inner-product gradient `∇ φ x`. -/
theorem scalarGrad_eq_gradient (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    scalarGrad φ x = ∇ φ x := by
  ext i
  rw [scalarGrad_apply, ← inner_gradient_left (𝕜 := ℝ),
    EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, one_mul, conj_trivial]

/-- Row-wise divergence of a `3 × 3` matrix field `(matrixDiv M x) i = ∑ j, ∂_j (M_{i j})(x)`. -/
def matrixDiv (M : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦
    ∑ j : Fin 3, fderiv ℝ (fun y ↦ M y i j) x (EuclideanSpace.basisFun (Fin 3) ℝ j)

theorem matrixDiv_def (M : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    matrixDiv M x = WithLp.toLp 2 fun i ↦
      ∑ j : Fin 3, fderiv ℝ (fun y ↦ M y i j) x (EuclideanSpace.basisFun (Fin 3) ℝ j) := rfl

@[simp, grind =]
theorem matrixDiv_apply (M : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    matrixDiv M x i =
      ∑ j : Fin 3, fderiv ℝ (fun y ↦ M y i j) x (EuclideanSpace.basisFun (Fin 3) ℝ j) := rfl

@[simp]
theorem matrixDiv_const (M₀ : Matrix (Fin 3) (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    matrixDiv (fun _ ↦ M₀) x = 0 := by
  ext i
  simp [matrixDiv_apply]

/-- Divergence of an isotropic scalar-pressure tensor `p I` equals the scalar gradient `∇ p`. -/
theorem matrixDiv_smul_one (p : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    matrixDiv (fun y ↦ p y • (1 : Matrix (Fin 3) (Fin 3) ℝ)) x = scalarGrad p x := by
  ext i
  rw [matrixDiv_apply, scalarGrad_apply]
  have hterm : ∀ j : Fin 3,
      fderiv ℝ (fun y ↦ (p y • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j) x
          (EuclideanSpace.basisFun (Fin 3) ℝ j) =
        if j = i then fderiv ℝ p x (EuclideanSpace.basisFun (Fin 3) ℝ i) else 0 := by
    intro j
    by_cases hji : j = i
    · subst hji
      have heq : (fun y ↦ (p y • (1 : Matrix (Fin 3) (Fin 3) ℝ)) j j) = p := by
        funext y; simp
      change fderiv ℝ (fun y ↦ (p y • (1 : Matrix (Fin 3) (Fin 3) ℝ)) j j) x
        (EuclideanSpace.basisFun (Fin 3) ℝ j) = _
      rw [heq]
      simp
    · have heq : (fun y ↦ (p y • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j) = fun _ ↦ (0 : ℝ) := by
        funext y; simp [Ne.symm hji]
      change fderiv ℝ (fun y ↦ (p y • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j) x
        (EuclideanSpace.basisFun (Fin 3) ℝ j) = _
      rw [heq]
      simp [hji]
  simp only [Matrix.smul_apply, smul_eq_mul] at hterm
  change (∑ j : Fin 3, fderiv ℝ (fun y ↦ p y * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) x
    (EuclideanSpace.basisFun (Fin 3) ℝ j)) = _
  simp_rw [hterm]
  simp

/-- Sum rule for `matrixDiv` over finite species/index sums of differentiable matrix fields. -/
theorem matrixDiv_sum {ι : Type*} (s : Finset ι)
    {M : ι → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hM : ∀ k ∈ s, ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ M k y i j) x) :
    matrixDiv (fun y ↦ ∑ k ∈ s, M k y) x = ∑ k ∈ s, matrixDiv (M k) x := by
  ext i
  rw [matrixDiv_apply]
  have hsum_coord : (∑ k ∈ s, matrixDiv (M k) x) i =
      ∑ k ∈ s, matrixDiv (M k) x i := by
    simp [Finset.sum_apply]
  rw [hsum_coord]
  simp_rw [matrixDiv_apply]
  have hswap : (∑ j : Fin 3, fderiv ℝ (fun y ↦ (∑ k ∈ s, M k y) i j) x
      (EuclideanSpace.basisFun (Fin 3) ℝ j)) =
      ∑ j : Fin 3, ∑ k ∈ s,
        fderiv ℝ (fun y ↦ M k y i j) x (EuclideanSpace.basisFun (Fin 3) ℝ j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfun : (fun y ↦ (∑ k ∈ s, M k y) i j) = fun y ↦ ∑ k ∈ s, M k y i j := by
      funext y; simp [Matrix.sum_apply]
    rw [hfun, fderiv_fun_sum (fun k hk ↦ hM k hk i j), sum_apply]
  rw [hswap, Finset.sum_comm]

/-- Reference Navier–Stokes deviatoric stress tensor
`σ_s^{\mathrm{ref}} = -μ_s^{\ast} [∇ u_s + (∇ u_s)^T - (2 / 3) (∇ · u_s) I]`
(`\eqref{eq:full_constitutive}`). -/
def refStressTensor (μStar : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (-μStar) • (velJacobian u x + (velJacobian u x)ᵀ -
    (2 / 3 * spatialDiv u x) • (1 : Matrix (Fin 3) (Fin 3) ℝ))

theorem refStressTensor_def (μStar : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    refStressTensor μStar u x =
      (-μStar) • (velJacobian u x + (velJacobian u x)ᵀ -
        (2 / 3 * spatialDiv u x) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := rfl

@[simp, grind =]
theorem refStressTensor_apply (μStar : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    refStressTensor μStar u x i j =
      (-μStar) * (velJacobian u x i j + velJacobian u x j i -
        if i = j then 2 / 3 * spatialDiv u x else 0) := by
  rw [refStressTensor_def, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.add_apply,
    Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases hij : i = j <;> simp [hij]

/-- Exact tracelessness `tr(σ_s^{\mathrm{ref}}) = 0` in 3D. -/
theorem trace_refStressTensor_eq_zero (μStar : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix.trace (refStressTensor μStar u x) = 0 := by
  rw [refStressTensor_def, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_transpose, trace_velJacobian, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin]
  simp only [smul_eq_mul, Nat.cast_ofNat]
  ring

/-- Exact symmetry `(σ_s^{\mathrm{ref}})^H = σ_s^{\mathrm{ref}}` of the reference stress tensor.
-/
theorem isHermitian_refStressTensor (μStar : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    (refStressTensor μStar u x).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, refStressTensor_apply]
  by_cases hij : i = j
  · subst hij; ring
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    ring

/-- The reference stress tensor vanishes for any constant velocity field. -/
@[simp]
theorem refStressTensor_const (μStar : ℝ) (u₀ x : EuclideanSpace ℝ (Fin 3)) :
    refStressTensor μStar (fun _ ↦ u₀) x = 0 := by
  simp [refStressTensor_def]

/-- Reference species heat flux `q_s^{\mathrm{ref}} = -κ_s^{\ast} ∇ T_s + Λ_{sr} (u_s - u_r)`
(`\eqref{eq:full_constitutive}`). -/
def refHeatFlux (κStar Λsr : ℝ) (T : EuclideanSpace ℝ (Fin 3) → ℝ)
    (us ur : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (-κStar) • scalarGrad T x + Λsr • (us - ur)

theorem refHeatFlux_def (κStar Λsr : ℝ) (T : EuclideanSpace ℝ (Fin 3) → ℝ)
    (us ur : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    refHeatFlux κStar Λsr T us ur x = (-κStar) • scalarGrad T x + Λsr • (us - ur) := rfl

/-- When the two species velocities coincide (`u_s = u_r`), `refHeatFlux` reduces to Fourier's
law `-κ_s^{\ast} ∇ T_s`. -/
@[simp]
theorem refHeatFlux_eq_fourier_of_vel_eq (κStar Λsr : ℝ) (T : EuclideanSpace ℝ (Fin 3) → ℝ)
    (u x : EuclideanSpace ℝ (Fin 3)) :
    refHeatFlux κStar Λsr T u u x = (-κStar) • scalarGrad T x := by
  simp [refHeatFlux_def]

/-- Higher-order stress correction `HoT_{σ_s} = σ_s[f_s] - σ_s^{\mathrm{ref}}(W^f)`
(`\eqref{eq:getHoTs}`). -/
def hotStress (σf : Matrix (Fin 3) (Fin 3) ℝ) (μStarF : ℝ)
    (uF : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  σf - refStressTensor μStarF uF x

theorem hotStress_def (σf : Matrix (Fin 3) (Fin 3) ℝ) (μStarF : ℝ)
    (uF : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    hotStress σf μStarF uF x = σf - refStressTensor μStarF uF x := rfl

/-- `hotStress` preserves symmetry whenever the kinetic stress tensor `σ_s[f_s]` is symmetric. -/
theorem isHermitian_hotStress {σf : Matrix (Fin 3) (Fin 3) ℝ} (hσ : σf.IsHermitian)
    (μStarF : ℝ) (uF : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    (hotStress σf μStarF uF x).IsHermitian :=
  hσ.sub (isHermitian_refStressTensor μStarF uF x)

/-- `hotStress` has the same trace as the kinetic stress tensor `σ_s[f_s]`. -/
theorem trace_hotStress_eq (σf : Matrix (Fin 3) (Fin 3) ℝ) (μStarF : ℝ)
    (uF : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix.trace (hotStress σf μStarF uF x) = Matrix.trace σf := by
  rw [hotStress_def, Matrix.trace_sub, trace_refStressTensor_eq_zero, sub_zero]

/-- Higher-order heat-flux correction `HoT_{q_s} = q_s[f_s] - q_s^{\mathrm{ref}}(W^f)`
(`\eqref{eq:getHoTs}`). -/
def hotHeatFlux (qf : EuclideanSpace ℝ (Fin 3)) (κStarF ΛsrF : ℝ)
    (TF : EuclideanSpace ℝ (Fin 3) → ℝ) (usF urF x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  qf - refHeatFlux κStarF ΛsrF TF usF urF x

theorem hotHeatFlux_def (qf : EuclideanSpace ℝ (Fin 3)) (κStarF ΛsrF : ℝ)
    (TF : EuclideanSpace ℝ (Fin 3) → ℝ) (usF urF x : EuclideanSpace ℝ (Fin 3)) :
    hotHeatFlux qf κStarF ΛsrF TF usF urF x = qf - refHeatFlux κStarF ΛsrF TF usF urF x := rfl

/-- Synthetic stress closure `σ_s = σ_s^{\mathrm{ref}}(W^{\ast}) + HoT_{σ_s}`
(`\eqref{eq:full_constitutive}`). -/
def syntheticStress (μStar : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (hotσ : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  refStressTensor μStar u x + hotσ

theorem syntheticStress_def (μStar : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (hotσ : Matrix (Fin 3) (Fin 3) ℝ) :
    syntheticStress μStar u x hotσ = refStressTensor μStar u x + hotσ := rfl

/-- Synthetic heat-flux closure `q_s = q_s^{\mathrm{ref}}(W^{\ast}) + HoT_{q_s}`
(`\eqref{eq:full_constitutive}`). -/
def syntheticHeatFlux (κStar Λsr : ℝ) (T : EuclideanSpace ℝ (Fin 3) → ℝ)
    (us ur x hotq : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  refHeatFlux κStar Λsr T us ur x + hotq

theorem syntheticHeatFlux_def (κStar Λsr : ℝ) (T : EuclideanSpace ℝ (Fin 3) → ℝ)
    (us ur x hotq : EuclideanSpace ℝ (Fin 3)) :
    syntheticHeatFlux κStar Λsr T us ur x hotq =
      refHeatFlux κStar Λsr T us ur x + hotq := rfl

/-- Exact constitutive recovery at a GSIS fixed point (`\eqref{eq:full_constitutive}`,
`\eqref{eq:getHoTs}`): when the synthetic velocity and temperature fields agree with the kinetic
moment fields in a neighborhood of `x` and the reference transport coefficients coincide, the
synthetic stress and heat flux recover the kinetic moments `σ_f` and `q_f` identically. -/
theorem constitutive_recovery_of_state_eq
    {σf : Matrix (Fin 3) (Fin 3) ℝ} {qf : EuclideanSpace ℝ (Fin 3)}
    {μStar μStarF κStar κStarF Λsr ΛsrF : ℝ}
    {uStar uF : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {TStar TF : EuclideanSpace ℝ (Fin 3) → ℝ}
    {urStar urF x : EuclideanSpace ℝ (Fin 3)}
    (hμ : μStar = μStarF) (hκ : κStar = κStarF) (hΛ : Λsr = ΛsrF)
    (hu : uStar =ᶠ[nhds x] uF)
    (hT : TStar =ᶠ[nhds x] TF)
    (hur : urStar = urF) :
    syntheticStress μStar uStar x (hotStress σf μStarF uF x) = σf ∧
      syntheticHeatFlux κStar Λsr TStar (uStar x) urStar x
          (hotHeatFlux qf κStarF ΛsrF TF (uF x) urF x) = qf := by
  have hjac : velJacobian uStar x = velJacobian uF x := by
    ext i j
    have hcoord : (fun y ↦ uStar y i) =ᶠ[nhds x] (fun y ↦ uF y i) :=
      hu.mono fun y hy ↦ congrArg (fun v ↦ v i) hy
    simp only [velJacobian_apply, hcoord.fderiv_eq]
  have hdiv : spatialDiv uStar x = spatialDiv uF x := by
    rw [← trace_velJacobian, hjac, trace_velJacobian]
  have hgrad : scalarGrad TStar x = scalarGrad TF x := by
    ext i
    simp only [scalarGrad_apply, hT.fderiv_eq]
  have hu_at : uStar x = uF x := hu.eq_of_nhds
  have hσ_ref : refStressTensor μStar uStar x = refStressTensor μStarF uF x := by
    rw [refStressTensor_def, refStressTensor_def, hμ, hjac, hdiv]
  have hq_ref : refHeatFlux κStar Λsr TStar (uStar x) urStar x =
      refHeatFlux κStarF ΛsrF TF (uF x) urF x := by
    rw [refHeatFlux_def, refHeatFlux_def, hκ, hΛ, hgrad, hu_at, hur]
  refine ⟨?_, ?_⟩
  · rw [syntheticStress_def, hotStress_def, hσ_ref, add_sub_cancel]
  · rw [syntheticHeatFlux_def, hotHeatFlux_def, hq_ref, add_sub_cancel]

/-- Species conservative state vector `W_s = (ρ_s, ρ_s u_s, E_s)` (`Section 2.2`). -/
def conservativeState (m ρ T : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    ℝ × EuclideanSpace ℝ (Fin 3) × ℝ :=
  (ρ, ρ • u, crossTotalEnergy (ρ / m) ρ T u)

theorem conservativeState_def (m ρ T : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    conservativeState m ρ T u = (ρ, ρ • u, crossTotalEnergy (ρ / m) ρ T u) := rfl

/-- Velocity recovered from a conservative state `W_s = (ρ_s, ρ_s u_s, E_s)`. -/
def recoveredVelocity (W : ℝ × EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  W.1⁻¹ • W.2.1

theorem recoveredVelocity_def (W : ℝ × EuclideanSpace ℝ (Fin 3) × ℝ) :
    recoveredVelocity W = W.1⁻¹ • W.2.1 := rfl

/-- Temperature recovered from a conservative state `W_s = (ρ_s, ρ_s u_s, E_s)` for molecular
mass `m`. -/
def recoveredTemperature (m : ℝ) (W : ℝ × EuclideanSpace ℝ (Fin 3) × ℝ) : ℝ :=
  (2 * m / (3 * W.1)) * (W.2.2 - 1 / 2 * W.1⁻¹ * ‖W.2.1‖ ^ 2)

theorem recoveredTemperature_def (m : ℝ) (W : ℝ × EuclideanSpace ℝ (Fin 3) × ℝ) :
    recoveredTemperature m W =
      (2 * m / (3 * W.1)) * (W.2.2 - 1 / 2 * W.1⁻¹ * ‖W.2.1‖ ^ 2) := rfl

/-- Recovering velocity from `conservativeState` returns `u` whenever `ρ ≠ 0`. -/
theorem recoveredVelocity_conservativeState {m ρ T : ℝ} (hρ : ρ ≠ 0)
    (u : EuclideanSpace ℝ (Fin 3)) :
    recoveredVelocity (conservativeState m ρ T u) = u := by
  rw [recoveredVelocity_def, conservativeState_def, smul_smul, inv_mul_cancel₀ hρ, one_smul]

/-- Recovering temperature from `conservativeState` returns `T` whenever `m ≠ 0` and `ρ ≠ 0`. -/
theorem recoveredTemperature_conservativeState {m ρ T : ℝ} (hm : m ≠ 0) (hρ : ρ ≠ 0)
    (u : EuclideanSpace ℝ (Fin 3)) :
    recoveredTemperature m (conservativeState m ρ T u) = T := by
  rw [recoveredTemperature_def, conservativeState_def, crossTotalEnergy_def, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [hm, hρ]
  ring

/-- Injectivity of the primitive-to-conservative state map `W_s = (ρ_s, ρ_s u_s, E_s)` for
nonzero species mass `m ≠ 0` and nonzero density `ρ₁ ≠ 0`. -/
theorem conservativeState_injective {m ρ₁ ρ₂ T₁ T₂ : ℝ} (hm : m ≠ 0) (hρ : ρ₁ ≠ 0)
    {u₁ u₂ : EuclideanSpace ℝ (Fin 3)}
    (hW : conservativeState m ρ₁ T₁ u₁ = conservativeState m ρ₂ T₂ u₂) :
    ρ₁ = ρ₂ ∧ u₁ = u₂ ∧ T₁ = T₂ := by
  have hρeq : ρ₁ = ρ₂ := congrArg Prod.fst hW
  have hρ₂ : ρ₂ ≠ 0 := hρeq ▸ hρ
  have hu : u₁ = u₂ := by
    calc
      u₁ = recoveredVelocity (conservativeState m ρ₁ T₁ u₁) :=
        (recoveredVelocity_conservativeState hρ u₁).symm
      _ = recoveredVelocity (conservativeState m ρ₂ T₂ u₂) := by rw [hW]
      _ = u₂ := recoveredVelocity_conservativeState hρ₂ u₂
  have hT : T₁ = T₂ := by
    calc
      T₁ = recoveredTemperature m (conservativeState m ρ₁ T₁ u₁) :=
        (recoveredTemperature_conservativeState hm hρ u₁).symm
      _ = recoveredTemperature m (conservativeState m ρ₂ T₂ u₂) := by rw [hW]
      _ = T₂ := recoveredTemperature_conservativeState hm hρ₂ u₂
  exact ⟨hρeq, hu, hT⟩

end SpatialCalculusAndConstitutive

section MacroscopicSyntheticPDE

/-- Macroscopic species mass flux `ρ_s u_s` (`\eqref{eq:macro_equation}`). -/
def macroMassFlux (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ρ • u

theorem macroMassFlux_def (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    macroMassFlux ρ u = ρ • u := rfl

/-- Macroscopic species momentum flux `ρ_s (u_s ⊗ u_s) + p_s I + σ_s`
(`\eqref{eq:macro_equation}`). -/
def macroMomentumFlux (ρ p : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (σ : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ρ • (Matrix.of fun i j ↦ u i * u j) + p • (1 : Matrix (Fin 3) (Fin 3) ℝ) + σ

theorem macroMomentumFlux_def (ρ p : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    macroMomentumFlux ρ p u σ =
      ρ • (Matrix.of fun i j ↦ u i * u j) + p • (1 : Matrix (Fin 3) (Fin 3) ℝ) + σ := rfl

/-- Symmetry of `macroMomentumFlux` when the deviatoric stress tensor `σ` is symmetric. -/
theorem isHermitian_macroMomentumFlux (ρ p : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    {σ : Matrix (Fin 3) (Fin 3) ℝ} (hσ : σ.IsHermitian) :
    (macroMomentumFlux ρ p u σ).IsHermitian := by
  ext i j
  have hσij : σ j i = σ i j := by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hσ i) j
  simp only [Matrix.conjTranspose_apply, star_trivial, macroMomentumFlux_def, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.one_apply, hσij]
  by_cases hij : i = j
  · subst hij; ring
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    ring

/-- Macroscopic species total-energy flux `E_s u_s + (p_s I + σ_s) · u_s + q_s`
(`\eqref{eq:macro_equation}`). -/
def macroEnergyFlux (E p : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (σ : Matrix (Fin 3) (Fin 3) ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  E • u + (p • (1 : Matrix (Fin 3) (Fin 3) ℝ) + σ).toEuclideanLin u + q

theorem macroEnergyFlux_def (E p : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (σ : Matrix (Fin 3) (Fin 3) ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    macroEnergyFlux E p u σ q =
      E • u + (p • (1 : Matrix (Fin 3) (Fin 3) ℝ) + σ).toEuclideanLin u + q := rfl

/-- Enthalpy form of the total-energy flux: `(E_s + p_s) u_s + σ_s · u_s + q_s`. -/
theorem macroEnergyFlux_eq_enthalpy (E p : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (σ : Matrix (Fin 3) (Fin 3) ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    macroEnergyFlux E p u σ q = (E + p) • u + σ.toEuclideanLin u + q := by
  rw [macroEnergyFlux_def]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
  have hdiag : (∑ j : Fin 3, (p * (if i = j then (1 : ℝ) else 0) + σ i j) * u j) =
      p * u i + ∑ j : Fin 3, σ i j * u j := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases i <;> simp <;> ring
  change E * u i + (∑ j : Fin 3, (p * (if i = j then (1 : ℝ) else 0) + σ i j) * u j) + q i =
    (E + p) * u i + (∑ j : Fin 3, σ i j * u j) + q i
  rw [hdiag]
  ring

/-- Time-dependent macroscopic mass conservation residual
`∂_t ρ_s + ∇ · (ρ_s u_s)` (`\eqref{eq:macro_equation}`). -/
def macroMassResidual (ρ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  deriv (fun τ ↦ ρ τ x) t + spatialDiv (fun y ↦ macroMassFlux (ρ t y) (u t y)) x

theorem macroMassResidual_def (ρ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    macroMassResidual ρ u t x =
      deriv (fun τ ↦ ρ τ x) t + spatialDiv (fun y ↦ macroMassFlux (ρ t y) (u t y)) x := rfl

/-- Time-dependent macroscopic momentum balance residual
`∂_t (ρ_s u_s) + ∇ · (ρ_s u_s u_s + p_s I + σ_s) - Q_s^M` (`\eqref{eq:macro_equation}`). -/
def macroMomentumResidual (ρ p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (σ : ℝ → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (QM : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  deriv (fun τ ↦ ρ τ x • u τ x) t +
    matrixDiv (fun y ↦ macroMomentumFlux (ρ t y) (p t y) (u t y) (σ t y)) x - QM t x

theorem macroMomentumResidual_def (ρ p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (σ : ℝ → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (QM : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    macroMomentumResidual ρ p u σ QM t x =
      deriv (fun τ ↦ ρ τ x • u τ x) t +
        matrixDiv (fun y ↦ macroMomentumFlux (ρ t y) (p t y) (u t y) (σ t y)) x - QM t x :=
  rfl

/-- Time-dependent macroscopic total-energy balance residual
`∂_t E_s + ∇ · (E_s u_s + (p_s I + σ_s) · u_s + q_s) - Q_s^E` (`\eqref{eq:macro_equation}`). -/
def macroEnergyResidual (E p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u q : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (σ : ℝ → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (QE : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  deriv (fun τ ↦ E τ x) t +
    spatialDiv (fun y ↦ macroEnergyFlux (E t y) (p t y) (u t y) (σ t y) (q t y)) x - QE t x

theorem macroEnergyResidual_def (E p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u q : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (σ : ℝ → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (QE : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    macroEnergyResidual E p u q σ QE t x =
      deriv (fun τ ↦ E τ x) t +
        spatialDiv (fun y ↦ macroEnergyFlux (E t y) (p t y) (u t y) (σ t y) (q t y)) x - QE t x :=
  rfl

/-- Steady macroscopic momentum balance residual
`∇ · (ρ_s u_s u_s + p_s I + σ_s) - Q_s^M` (`\eqref{eq:macro_equation}`). -/
def steadyMomentumResidual (ρ p : EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (σ : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (QM : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  matrixDiv (fun y ↦ macroMomentumFlux (ρ y) (p y) (u y) (σ y)) x - QM x

theorem steadyMomentumResidual_def (ρ p : EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (σ : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (QM : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    steadyMomentumResidual ρ p u σ QM x =
      matrixDiv (fun y ↦ macroMomentumFlux (ρ y) (p y) (u y) (σ y)) x - QM x := rfl

/-- Steady macroscopic total-energy balance residual
`∇ · (E_s u_s + (p_s I + σ_s) · u_s + q_s) - Q_s^E` (`\eqref{eq:macro_equation}`). -/
def steadyEnergyResidual (E p : EuclideanSpace ℝ (Fin 3) → ℝ)
    (u q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (σ : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (QE : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  spatialDiv (fun y ↦ macroEnergyFlux (E y) (p y) (u y) (σ y) (q y)) x - QE x

theorem steadyEnergyResidual_def (E p : EuclideanSpace ℝ (Fin 3) → ℝ)
    (u q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (σ : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (QE : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    steadyEnergyResidual E p u q σ QE x =
      spatialDiv (fun y ↦ macroEnergyFlux (E y) (p y) (u y) (σ y) (q y)) x - QE x := rfl

/-- Steady conservative momentum-flux cancellation: when both species satisfy the steady synthetic
momentum equation with Li cross-collision sources and their momentum fluxes are differentiable at
`x`, the divergence of the total mixture momentum flux vanishes at `x`. -/
theorem steady_momentum_flux_cancellation
    {ρ₁ ρ₂ p₁ p₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {σ₁ σ₂ : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {τ₁₂ τ₂₁ : ℝ} (hτ₁₂ : τ₁₂ ≠ 0) (hτ₂₁ : τ₂₁ ≠ 0)
    {X₁₂ X₂₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hX : X₂₁ x = -X₁₂ x)
    (hdiff₁ : ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun y ↦ macroMomentumFlux (ρ₁ y) (p₁ y) (u₁ y) (σ₁ y) i j) x)
    (hdiff₂ : ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun y ↦ macroMomentumFlux (ρ₂ y) (p₂ y) (u₂ y) (σ₂ y) i j) x)
    (hbal₁ : steadyMomentumResidual ρ₁ p₁ u₁ σ₁ (fun y ↦
      crossMomentumSource (ρ₁ y) τ₁₂
        (u₁ y - (ρ₂ y * τ₁₂ / (ρ₁ y * τ₂₁ + ρ₂ y * τ₁₂)) • X₁₂ y) (u₁ y)) x = 0)
    (hbal₂ : steadyMomentumResidual ρ₂ p₂ u₂ σ₂ (fun y ↦
      crossMomentumSource (ρ₂ y) τ₂₁
        (u₂ y - (ρ₁ y * τ₂₁ / (ρ₂ y * τ₁₂ + ρ₁ y * τ₂₁)) • X₂₁ y) (u₂ y)) x = 0) :
    matrixDiv (fun y ↦
      macroMomentumFlux (ρ₁ y) (p₁ y) (u₁ y) (σ₁ y) +
        macroMomentumFlux (ρ₂ y) (p₂ y) (u₂ y) (σ₂ y)) x = 0 := by
  let F : Fin 2 → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ :=
    ![fun y ↦ macroMomentumFlux (ρ₁ y) (p₁ y) (u₁ y) (σ₁ y),
      fun y ↦ macroMomentumFlux (ρ₂ y) (p₂ y) (u₂ y) (σ₂ y)]
  have hsum_fun : (fun y ↦ macroMomentumFlux (ρ₁ y) (p₁ y) (u₁ y) (σ₁ y) +
        macroMomentumFlux (ρ₂ y) (p₂ y) (u₂ y) (σ₂ y)) =
      fun y ↦ ∑ s : Fin 2, F s y := by
    funext y; simp [F, Fin.sum_univ_two]
  have hdiff : ∀ s ∈ (Finset.univ : Finset (Fin 2)), ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun y ↦ F s y i j) x := by
    intro s _ i j
    fin_cases s
    · exact hdiff₁ i j
    · exact hdiff₂ i j
  rw [hsum_fun, matrixDiv_sum Finset.univ hdiff, Fin.sum_univ_two]
  have heq₁ : matrixDiv (F 0) x = crossMomentumSource (ρ₁ x) τ₁₂
      (u₁ x - (ρ₂ x * τ₁₂ / (ρ₁ x * τ₂₁ + ρ₂ x * τ₁₂)) • X₁₂ x) (u₁ x) :=
    sub_eq_zero.mp hbal₁
  have heq₂ : matrixDiv (F 1) x = crossMomentumSource (ρ₂ x) τ₂₁
      (u₂ x - (ρ₁ x * τ₂₁ / (ρ₂ x * τ₁₂ + ρ₁ x * τ₂₁)) • X₂₁ x) (u₂ x) :=
    sub_eq_zero.mp hbal₂
  rw [heq₁, heq₂]
  exact crossMomentumSource_add_eq_zero hτ₁₂ hτ₂₁ hX

/-- Steady conservative energy-flux cancellation: when both species satisfy the steady synthetic
total-energy equation with Li cross-collision sources and their energy fluxes are differentiable at
`x`, the divergence of the total mixture energy flux vanishes at `x`. -/
theorem steady_energy_flux_cancellation
    {n₁ n₂ ρ₁ ρ₂ T₁ T₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {u₁ u₂ q₁ q₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {σ₁ σ₂ : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {τ₁₂ τ₂₁ : ℝ} (hτ₁₂ : τ₁₂ ≠ 0) (hτ₂₁ : τ₂₁ ≠ 0)
    {X₁₂ X₂₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Y₁₂ Y₂₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hDρ : ρ₁ x * τ₂₁ + ρ₂ x * τ₁₂ ≠ 0) (hDn : n₁ x * τ₂₁ + n₂ x * τ₁₂ ≠ 0)
    (hX : X₂₁ x = -X₁₂ x) (hY : Y₂₁ x = -Y₁₂ x)
    (hdiff₁ : DifferentiableAt ℝ (fun y ↦
      macroEnergyFlux (crossTotalEnergy (n₁ y) (ρ₁ y) (T₁ y) (u₁ y))
        (n₁ y * T₁ y) (u₁ y) (σ₁ y) (q₁ y)) x)
    (hdiff₂ : DifferentiableAt ℝ (fun y ↦
      macroEnergyFlux (crossTotalEnergy (n₂ y) (ρ₂ y) (T₂ y) (u₂ y))
        (n₂ y * T₂ y) (u₂ y) (σ₂ y) (q₂ y)) x)
    (hbal₁ : steadyEnergyResidual
      (fun y ↦ crossTotalEnergy (n₁ y) (ρ₁ y) (T₁ y) (u₁ y))
      (fun y ↦ n₁ y * T₁ y) u₁ q₁ σ₁
      (fun y ↦
        let Dρ := ρ₁ y * τ₂₁ + ρ₂ y * τ₁₂
        let Dn := n₁ y * τ₂₁ + n₂ y * τ₁₂
        let uHat := u₁ y - (ρ₂ y * τ₁₂ / Dρ) • X₁₂ y
        let THat := T₁ y - (n₂ y * τ₁₂ / Dn) * Y₁₂ y -
          (ρ₁ y * ρ₂ y * τ₁₂ * τ₂₁ * inner ℝ (X₁₂ y) (X₁₂ y - (2 : ℝ) • (u₁ y - u₂ y))) /
            (3 * Dn * Dρ)
        crossEnergySource (crossTotalEnergy (n₁ y) (ρ₁ y) THat uHat)
          (crossTotalEnergy (n₁ y) (ρ₁ y) (T₁ y) (u₁ y)) τ₁₂) x = 0)
    (hbal₂ : steadyEnergyResidual
      (fun y ↦ crossTotalEnergy (n₂ y) (ρ₂ y) (T₂ y) (u₂ y))
      (fun y ↦ n₂ y * T₂ y) u₂ q₂ σ₂
      (fun y ↦
        let Dρ := ρ₂ y * τ₁₂ + ρ₁ y * τ₂₁
        let Dn := n₂ y * τ₁₂ + n₁ y * τ₂₁
        let uHat := u₂ y - (ρ₁ y * τ₂₁ / Dρ) • X₂₁ y
        let THat := T₂ y - (n₁ y * τ₂₁ / Dn) * Y₂₁ y -
          (ρ₂ y * ρ₁ y * τ₂₁ * τ₁₂ * inner ℝ (X₂₁ y) (X₂₁ y - (2 : ℝ) • (u₂ y - u₁ y))) /
            (3 * Dn * Dρ)
        crossEnergySource (crossTotalEnergy (n₂ y) (ρ₂ y) THat uHat)
          (crossTotalEnergy (n₂ y) (ρ₂ y) (T₂ y) (u₂ y)) τ₂₁) x = 0) :
    spatialDiv (fun y ↦
      macroEnergyFlux (crossTotalEnergy (n₁ y) (ρ₁ y) (T₁ y) (u₁ y))
          (n₁ y * T₁ y) (u₁ y) (σ₁ y) (q₁ y) +
        macroEnergyFlux (crossTotalEnergy (n₂ y) (ρ₂ y) (T₂ y) (u₂ y))
          (n₂ y * T₂ y) (u₂ y) (σ₂ y) (q₂ y)) x = 0 := by
  let F : Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    ![fun y ↦ macroEnergyFlux (crossTotalEnergy (n₁ y) (ρ₁ y) (T₁ y) (u₁ y))
        (n₁ y * T₁ y) (u₁ y) (σ₁ y) (q₁ y),
      fun y ↦ macroEnergyFlux (crossTotalEnergy (n₂ y) (ρ₂ y) (T₂ y) (u₂ y))
        (n₂ y * T₂ y) (u₂ y) (σ₂ y) (q₂ y)]
  have hsum_fun : (fun y ↦
      macroEnergyFlux (crossTotalEnergy (n₁ y) (ρ₁ y) (T₁ y) (u₁ y))
          (n₁ y * T₁ y) (u₁ y) (σ₁ y) (q₁ y) +
        macroEnergyFlux (crossTotalEnergy (n₂ y) (ρ₂ y) (T₂ y) (u₂ y))
          (n₂ y * T₂ y) (u₂ y) (σ₂ y) (q₂ y)) =
      fun y ↦ ∑ s : Fin 2, F s y := by
    funext y; simp [F, Fin.sum_univ_two]
  have hdiff : ∀ s ∈ (Finset.univ : Finset (Fin 2)), DifferentiableAt ℝ (F s) x := by
    intro s _
    fin_cases s
    · exact hdiff₁
    · exact hdiff₂
  rw [hsum_fun, spatialDiv_sum Finset.univ hdiff, Fin.sum_univ_two]
  have heq₁ : spatialDiv (F 0) x = _ := sub_eq_zero.mp hbal₁
  have heq₂ : spatialDiv (F 1) x = _ := sub_eq_zero.mp hbal₂
  rw [heq₁, heq₂]
  exact crossEnergySource_add_eq_zero hτ₁₂ hτ₂₁ hDρ hDn hX hY

end MacroscopicSyntheticPDE

section Witness

private lemma fderiv_coord_proj (k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y k) x =
      (EuclideanSpace.proj (𝕜 := ℝ) k) := by
  simpa using (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k).hasFDerivAt.fderiv

private lemma fderiv_const_mul_coord (c : ℝ) (k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ c * y k) x =
      c • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k) := by
  have hL : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y k) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k).differentiableAt
  simpa [fderiv_coord_proj] using (hL.hasFDerivAt.const_mul c).fderiv

private lemma fderiv_coord_sq (k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y k ^ 2) x =
      (2 * x k) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k) := by
  have hL : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y k) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k).differentiableAt
  simpa [fderiv_coord_proj] using
    (hL.hasFDerivAt.pow 2).fderiv

/-- Concrete non-vacuity witness on a binary Maxwell mixture (`m₁ = 1, m₂ = 10`) with a non-constant
quadratic/shear velocity field `u₁` and quadratic temperature field `T₁`: verifies positivity of all
constitutive coefficients (including `κ_1^{\mathrm{eff}} > 0`), continuum Knudsen limit `β = 1`
and rarefied limiting `β < 1`, exact symmetry and tracelessness of `refStressTensor`, nonzero
`refHeatFlux`, exact HoT recovery at fixed-point state equality, and simultaneous pairwise momentum
and energy source cancellation `Q₁^M + Q₂^M = 0` and `Q₁^E + Q₂^E = 0`. -/
theorem syntheticEquations_maxwellBinaryMixture_witness :
    let m₁ : ℝ := 1
    let m₂ : ℝ := 10
    let n₁ : ℝ := 1
    let n₂ : ℝ := 1
    let n : ℝ := n₁ + n₂
    let ρ₁ : ℝ := m₁ * n₁
    let ρ₂ : ℝ := m₂ * n₂
    let T₁_val : ℝ := 5 / 2
    let T₂_val : ℝ := 2
    let T : ℝ := 2
    let Pr : ℝ := 2 / 3
    let τ₁₁ : ℝ := 1 / 10
    let τ₁₂ : ℝ := 1 / 10
    let τ₂₁ : ℝ := 1 / 5
    let ϕ₁₁ : ℝ := 1
    let ϕ₁₂ : ℝ := 2
    let varphi₁₁ : ℝ := 1
    let varphi₁₂ : ℝ := 3 / 2
    let kn₁ : ℝ := 1 / 10
    let kn₁_rare : ℝ := 3
    let a₁₂ : ℝ := 3 / 25
    let b₁₂ : ℝ := 3 / 1250
    let c₁₂ : ℝ := 1 / 50
    let d₁₂ : ℝ := 1 / 100
    let γ₁₂ : ℝ := 1 / 10
    let A₁₂ := momentumExchangeCoeff ρ₁ ρ₂ τ₂₁ τ₁₂
    let ν₁ := totalCollisionFreq τ₁₁ τ₁₂
    let tq₁ := heatFluxRelaxTime Pr varphi₁₂ τ₁₁ τ₁₂
    let Λ₁₂ := diffusionHeatCoeff T m₁ tq₁ γ₁₂ a₁₂ A₁₂
    let μ₁0 := nominalViscosity n₁ T₁_val ν₁
    let κ₁0 := nominalThermalConductivity n₁ T m₁ tq₁
    let κ₁eff := effectiveThermalConductivity κ₁0 b₁₂ a₁₂ T Λ₁₂
    let βμ := viscousKnudsenFactor kn₁ n n₁ n₂ ϕ₁₁ ϕ₁₂
    let βκ := thermalKnudsenFactor kn₁ n n₁ n₂ ϕ₁₁ varphi₁₁ ϕ₁₂ varphi₁₂
    let μ₁Star := refViscosity βμ μ₁0
    let κ₁Star := refThermalConductivity βκ κ₁eff
    let u₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun y ↦ !₂[2 * y 0 + 3 * y 1, -y 0 + 3 * y 1, y 2 ^ 2]
    let u₂ : EuclideanSpace ℝ (Fin 3) := !₂[1, -1, 0]
    let T₁ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ 1 + y 0 + 1 / 2 * y 1 ^ 2
    let x : EuclideanSpace ℝ (Fin 3) := !₂[1, 1, 1]
    let σ₁Ref := refStressTensor μ₁Star u₁ x
    let q₁Ref := refHeatFlux κ₁Star Λ₁₂ T₁ (u₁ x) u₂ x
    let gradLogT₁ : EuclideanSpace ℝ (Fin 3) := !₂[1, 1, 0]
    let gradLogT₂ : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
    let X₁₂ := a₁₂ • (u₁ x - u₂) + b₁₂ • (gradLogT₁ + gradLogT₂)
    let X₂₁ := a₁₂ • (u₂ - u₁ x) + (-b₁₂) • (gradLogT₂ + gradLogT₁)
    let Y₁₂ := c₁₂ * (T₁_val - T₂_val) + d₁₂ * ‖u₁ x - u₂‖ ^ 2
    let Y₂₁ := c₁₂ * (T₂_val - T₁_val) + (-d₁₂) * ‖u₂ - u₁ x‖ ^ 2
    let Dρ := ρ₁ * τ₂₁ + ρ₂ * τ₁₂
    let Dn := n₁ * τ₂₁ + n₂ * τ₁₂
    let uHat₁₂ := u₁ x - (ρ₂ * τ₁₂ / Dρ) • X₁₂
    let uHat₂₁ := u₂ - (ρ₁ * τ₂₁ / (ρ₂ * τ₁₂ + ρ₁ * τ₂₁)) • X₂₁
    let THat₁₂ := T₁_val - (n₂ * τ₁₂ / Dn) * Y₁₂ -
      (ρ₁ * ρ₂ * τ₁₂ * τ₂₁ * inner ℝ X₁₂ (X₁₂ - (2 : ℝ) • (u₁ x - u₂))) / (3 * Dn * Dρ)
    let THat₂₁ := T₂_val - (n₁ * τ₂₁ / (n₂ * τ₁₂ + n₁ * τ₂₁)) * Y₂₁ -
      (ρ₂ * ρ₁ * τ₂₁ * τ₁₂ * inner ℝ X₂₁ (X₂₁ - (2 : ℝ) • (u₂ - u₁ x))) /
        (3 * (n₂ * τ₁₂ + n₁ * τ₂₁) * (ρ₂ * τ₁₂ + ρ₁ * τ₂₁))
    0 < A₁₂ ∧ 0 < ν₁ ∧ 0 < tq₁ ∧ 0 < μ₁0 ∧ 0 < κ₁0 ∧ 0 < κ₁eff ∧
      βμ = 1 ∧ βκ = 1 ∧
      viscousKnudsenFactor kn₁_rare n n₁ n₂ ϕ₁₁ ϕ₁₂ < 1 ∧
      σ₁Ref.IsHermitian ∧ Matrix.trace σ₁Ref = 0 ∧ σ₁Ref 0 1 ≠ 0 ∧ q₁Ref ≠ 0 ∧
      syntheticStress μ₁Star u₁ x (hotStress (2 • σ₁Ref) μ₁Star u₁ x) = 2 • σ₁Ref ∧
      syntheticHeatFlux κ₁Star Λ₁₂ T₁ (u₁ x) u₂ x
        (hotHeatFlux (2 • q₁Ref) κ₁Star Λ₁₂ T₁ (u₁ x) u₂ x) = 2 • q₁Ref ∧
      crossMomentumSource ρ₁ τ₁₂ uHat₁₂ (u₁ x) = -A₁₂ • X₁₂ ∧
      crossMomentumSource ρ₁ τ₁₂ uHat₁₂ (u₁ x) + crossMomentumSource ρ₂ τ₂₁ uHat₂₁ u₂ = 0 ∧
      crossEnergySource (crossTotalEnergy n₁ ρ₁ THat₁₂ uHat₁₂)
          (crossTotalEnergy n₁ ρ₁ T₁_val (u₁ x)) τ₁₂ +
        crossEnergySource (crossTotalEnergy n₂ ρ₂ THat₂₁ uHat₂₁)
          (crossTotalEnergy n₂ ρ₂ T₂_val u₂) τ₂₁ = 0 := by
  intro m₁ m₂ n₁ n₂ n ρ₁ ρ₂ T₁_val T₂_val T Pr τ₁₁ τ₁₂ τ₂₁ ϕ₁₁ ϕ₁₂ varphi₁₁ varphi₁₂
    kn₁ kn₁_rare a₁₂ b₁₂ c₁₂ d₁₂ γ₁₂ A₁₂ ν₁ tq₁ Λ₁₂ μ₁0 κ₁0 κ₁eff βμ βκ μ₁Star κ₁Star
    u₁ u₂ T₁ x σ₁Ref q₁Ref gradLogT₁ gradLogT₂ X₁₂ X₂₁ Y₁₂ Y₂₁ Dρ Dn
    uHat₁₂ uHat₂₁ THat₁₂ THat₂₁
  have hA : 0 < A₁₂ := momentumExchangeCoeff_pos (by norm_num [ρ₁]) (by norm_num [ρ₂])
    (by norm_num [τ₂₁]) (by norm_num [τ₁₂])
  have hν : 0 < ν₁ := totalCollisionFreq_pos (by norm_num [τ₁₁]) (by norm_num [τ₁₂])
  have htq : 0 < tq₁ := heatFluxRelaxTime_pos (by norm_num [Pr]) (by norm_num [varphi₁₂])
    (by norm_num [τ₁₁]) (by norm_num [τ₁₂])
  have hμ0 : 0 < μ₁0 := nominalViscosity_pos (by norm_num [n₁]) (by norm_num [T₁_val]) hν
  have hκ0 : 0 < κ₁0 := nominalThermalConductivity_pos (by norm_num [n₁]) (by norm_num [T])
    (by norm_num [m₁]) htq
  have hκeff_val : κ₁eff = 1497 / 5000 := by
    simp only [κ₁eff, effectiveThermalConductivity_def, κ₁0, nominalThermalConductivity_def,
      Λ₁₂, diffusionHeatCoeff_def, A₁₂, momentumExchangeCoeff_def, tq₁, heatFluxRelaxTime_def]
    norm_num [m₁, n₁, ρ₁, ρ₂, T, Pr, varphi₁₂, τ₁₁, τ₁₂, τ₂₁, γ₁₂, a₁₂, b₁₂]
  have hκeff : 0 < κ₁eff := by rw [hκeff_val]; norm_num
  have hβμ : βμ = 1 :=
    viscousKnudsenFactor_eq_one_of_le (by norm_num [kn₁]) (by norm_num [kn₁, n, n₁, n₂, ϕ₁₁, ϕ₁₂])
  have hβκ : βκ = 1 :=
    thermalKnudsenFactor_eq_one_of_le (by norm_num [kn₁])
      (by norm_num [kn₁, n, n₁, n₂, ϕ₁₁, varphi₁₁, ϕ₁₂, varphi₁₂])
  have hβμ_rare : viscousKnudsenFactor kn₁_rare n n₁ n₂ ϕ₁₁ ϕ₁₂ < 1 :=
    viscousKnudsenFactor_lt_one_of_lt (by norm_num [kn₁_rare])
      (by norm_num [kn₁_rare, n, n₁, n₂, ϕ₁₁, ϕ₁₂])
  have hμStar_val : μ₁Star = 1 / 8 := by
    simp only [μ₁Star, refViscosity_def, hβμ, one_mul, μ₁0, nominalViscosity_def, ν₁,
      totalCollisionFreq_def]
    norm_num [n₁, T₁_val, τ₁₁, τ₁₂]
  have hκStar_val : κ₁Star = 1497 / 5000 := by
    simp only [κ₁Star, refThermalConductivity_def, hβκ, one_mul, hκeff_val]
  have hΛ_val : Λ₁₂ = 3 / 100 := by
    simp only [Λ₁₂, diffusionHeatCoeff_def, A₁₂, momentumExchangeCoeff_def, tq₁,
      heatFluxRelaxTime_def]
    norm_num [T, m₁, Pr, varphi₁₂, τ₁₁, τ₁₂, τ₂₁, γ₁₂, a₁₂, ρ₁, ρ₂]
  have hu₁_coord0 : (fun y ↦ u₁ y 0) = fun y ↦ 2 * y 0 + 3 * y 1 := by funext y; rfl
  have hu₁_coord1 : (fun y ↦ u₁ y 1) = fun y ↦ (-1 : ℝ) * y 0 + 3 * y 1 := by
    funext y; change -y 0 + 3 * y 1 = (-1 : ℝ) * y 0 + 3 * y 1; ring
  have hJ01 : velJacobian u₁ x 0 1 = 3 := by
    rw [velJacobian_apply, hu₁_coord0]
    have hd0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ 2 * y 0) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).differentiableAt.const_mul 2
    have hd1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ 3 * y 1) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).differentiableAt.const_mul 3
    rw [fderiv_fun_add hd0 hd1, add_apply, fderiv_const_mul_coord, fderiv_const_mul_coord]
    simp [EuclideanSpace.basisFun_apply]
  have hJ10 : velJacobian u₁ x 1 0 = -1 := by
    rw [velJacobian_apply, hu₁_coord1]
    have hd0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (-1 : ℝ) * y 0) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).differentiableAt.const_mul (-1)
    have hd1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ 3 * y 1) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).differentiableAt.const_mul 3
    rw [fderiv_fun_add hd0 hd1, add_apply, fderiv_const_mul_coord, fderiv_const_mul_coord]
    simp [EuclideanSpace.basisFun_apply]
  have hσ01_ne : σ₁Ref 0 1 ≠ 0 := by
    rw [show σ₁Ref = refStressTensor μ₁Star u₁ x from rfl, refStressTensor_apply, hμStar_val,
      hJ01, hJ10]
    norm_num
  have hgradT0 : scalarGrad T₁ x 0 = 1 := by
    rw [scalarGrad_apply]
    have hT1 : T₁ = fun y ↦ (1 + y 0) + 1 / 2 * y 1 ^ 2 := rfl
    have hd_lin : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ 1 + y 0) x :=
      (differentiableAt_const _).add (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).differentiableAt
    have hd_sq : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * y 1 ^ 2) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).differentiableAt.pow 2).const_mul (1 / 2)
    have hfd_lin : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ 1 + y 0) x =
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0 := by
      change fderiv ℝ (fun y ↦ (1 : ℝ) + (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) y) x = _
      rw [fderiv_const_add, fderiv_coord_proj]
    have hfd_sq : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * y 1 ^ 2) x =
        ((1 / 2 : ℝ) * (2 * x 1)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1 := by
      have hd1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1 ^ 2) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).differentiableAt.pow 2
      have hderiv := ((hd1.hasFDerivAt.const_mul (1 / 2 : ℝ)).fderiv)
      rw [hderiv, fderiv_coord_sq, smul_smul]
    rw [hT1, fderiv_fun_add hd_lin hd_sq, add_apply, hfd_lin, hfd_sq]
    simp [EuclideanSpace.basisFun_apply]
  have hq_ne : q₁Ref ≠ 0 := by
    intro hzero
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hzero
    simp only [q₁Ref, refHeatFlux_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.sub_apply, hκStar_val, hΛ_val, hgradT0, PiLp.zero_apply] at h0
    have hu1_0 : u₁ x 0 = 5 := by simp [u₁, x]; norm_num
    have hu2_0 : u₂ 0 = 1 := by simp [u₂]
    rw [hu1_0, hu2_0] at h0
    norm_num at h0
  have hrec := constitutive_recovery_of_state_eq
    (σf := 2 • σ₁Ref) (qf := 2 • q₁Ref)
    (μStar := μ₁Star) (μStarF := μ₁Star) (κStar := κ₁Star) (κStarF := κ₁Star)
    (Λsr := Λ₁₂) (ΛsrF := Λ₁₂) (uStar := u₁) (uF := u₁) (TStar := T₁) (TF := T₁)
    (urStar := u₂) (urF := u₂) (x := x) rfl rfl rfl
    Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl rfl
  have hQM_eq : crossMomentumSource ρ₁ τ₁₂ uHat₁₂ (u₁ x) = -A₁₂ • X₁₂ :=
    crossMomentumSource_eq_neg_momentumExchangeCoeff_smul (by norm_num [τ₁₂]) (u₁ x) X₁₂
  have hQM_sum : crossMomentumSource ρ₁ τ₁₂ uHat₁₂ (u₁ x) +
      crossMomentumSource ρ₂ τ₂₁ uHat₂₁ u₂ = 0 :=
    crossMomentumSource_add_eq_zero_of_params (by norm_num [τ₁₂]) (by norm_num [τ₂₁]) rfl (by ring)
      (u₁ x) u₂ gradLogT₁ gradLogT₂
  have hQE_sum : crossEnergySource (crossTotalEnergy n₁ ρ₁ THat₁₂ uHat₁₂)
      (crossTotalEnergy n₁ ρ₁ T₁_val (u₁ x)) τ₁₂ +
      crossEnergySource (crossTotalEnergy n₂ ρ₂ THat₂₁ uHat₂₁)
      (crossTotalEnergy n₂ ρ₂ T₂_val u₂) τ₂₁ = 0 :=
    crossEnergySource_add_eq_zero_of_params (by norm_num [τ₁₂]) (by norm_num [τ₂₁])
      (by norm_num [ρ₁, ρ₂, τ₂₁, τ₁₂]) (by norm_num [n₁, n₂, τ₂₁, τ₁₂])
      rfl (by ring) rfl (by ring) (u₁ x) u₂ gradLogT₁ gradLogT₂
  exact ⟨hA, hν, htq, hμ0, hκ0, hκeff, hβμ, hβκ, hβμ_rare,
    isHermitian_refStressTensor μ₁Star u₁ x, trace_refStressTensor_eq_zero μ₁Star u₁ x,
    hσ01_ne, hq_ne, hrec.1, hrec.2, hQM_eq, hQM_sum, hQE_sum⟩

end Witness

end

end

end Papers.arxiv_2610_04880
