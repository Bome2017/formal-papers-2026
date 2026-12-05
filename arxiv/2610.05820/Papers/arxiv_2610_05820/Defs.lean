module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Kieran Ricardo, Oswald
   Knoth, Peter Spichtinger, Hendrik Ranocha, "Entropy-Stable and Well-Balanced Discontinuous
   Galerkin Methods for the Compressible Euler Equations in Vector-Invariant Form",
   arXiv:2610.05820, https://arxiv.org/abs/2610.05820. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.InverseLogMean
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Compressible Euler Equations in Vector-Invariant Form: Core Definitions and Fluxes

Core thermodynamic closures, state spaces, mathematical entropies, entropy variables, physical
conservative and nonconservative operators, two-point discrete operators, numerical fluxes, slip
wall reflections, and hydrostatic rest-state manifolds for `arXiv:2610.05820`
(`2_vector_invariant_form.tex`), proved under standard Lean
axioms.

## Main declarations

* **Thermodynamic closures**: `gasConst`, `heatRatio`, `potentialTemp`, `pressure`,
  `exnerPressure`, `temperature`, `soundSpeed`, `specificEntropy`, together with positivity
  and ideal-gas/Exner/entropy algebraic identities.
* **Admissible state sets, entropies, and entropy variables**: `admissibleSet1D`,
  `admissibleSet2D`, `admissibleAugSet2D`, `augState2D`, `progPart2D`, `kineticEnergy2D`,
  `dirVel2D`, `totalEnergy2D`, `totalEnergyFlux2D`, `totalEnergyEntropyVars4`,
  `totalEnergyEntropyVars`, `totalEnergyPotential2D`, `thermoEntropy2D`, `thermoEntropyFlux2D`,
  `thermoEntropyVars4`, `thermoEntropyVars`, `totalEnergy1D`, `thermoEntropy1D`.
* **Physical fluxes and nonconservative matrices**: `viPhysFlux4`, `viPhysFlux`,
  `viNonconsMat4From`, `viNonconsMatFrom`, `viPhysNonconsMat`, `viPhysNonconsVec`,
  `consPhysFlux`, `consGravityMatFrom`, `consPhysGravityMat`, `consPhysGravityVec`.
* **Two-point discrete operators, numerical fluxes, and hydrostatic background sets**:
  `twoPointJump`, `twoPointMean`, `invLogThetaMean`, `upwindDensityFlux`, `esThetaFluxVal`,
  `simpleEsThetaFluxVal`, `densityWeightedVel`, `tecFlux`, `tecNonconsMat`, `etecThetaFlux`,
  `etecFlux`, `etecNonconsMat`, `esWbInterfaceVel`, `esWbFlux`, `esWbConsInterfaceVel`,
  `esWbConsPressure`, `esWbConsFlux`, `vecNorm2D`, `esNormalInterfaceVel`, `esNormalFlux`,
  `mirroredWallState`, `isothermalRestSet2D`, `isentropicRestSet2D`.

## Source correspondence

* `2_vector_invariant_form.tex`:
  - Section 2: thermodynamic relations, vector-invariant
    fluxes and nonconservative products, 1D/2D entropies, entropy variables, and TEC/EC fluxes.
  - Section 3: upwind inverse-logarithmic potential-temperature
    fluxes `esThetaFluxVal` and `simpleEsThetaFluxVal`.
  - Section 4: 1D admissible state set `admissibleSet1D` and upwind
    density flux `upwindDensityFlux`.
  - Section 5: hydrostatic background sets `isothermalRestSet2D`
    and `isentropicRestSet2D`, and EC/TEC/WB flux `etecFlux` / `etecNonconsMat`.
  - Section 6: entropy-stable well-balanced fluxes `esWbFlux` and
    `esWbConsFlux`.
  - Section 7: general-normal interface flux `esNormalFlux` and slip-wall
    mirror state `mirroredWallState`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2610_05820

/-! ### 1. Thermodynamic Constants and Closures -/

/-- Specific gas constant `R = cp - cv` from specific heats at constant pressure and volume. -/
def gasConst (cp cv : ℝ) : ℝ := cp - cv

theorem gasConst_def : gasConst = fun cp cv ↦ cp - cv := by rfl
@[simp, grind =] theorem gasConst_apply (cp cv : ℝ) : gasConst cp cv = cp - cv := by rfl
theorem gasConst_pos {cp cv : ℝ} (hcp : cv < cp) : 0 < gasConst cp cv := sub_pos.mpr hcp

/-- Ratio of specific heats `γ = cp / cv`. -/
noncomputable def heatRatio (cp cv : ℝ) : ℝ := cp / cv

theorem heatRatio_def : heatRatio = fun cp cv ↦ cp / cv := by rfl
@[simp, grind =] theorem heatRatio_apply (cp cv : ℝ) : heatRatio cp cv = cp / cv := by rfl

theorem one_lt_heatRatio {cp cv : ℝ} (hcv : 0 < cv) (hcp : cv < cp) : 1 < heatRatio cp cv :=
  (one_lt_div hcv).mpr hcp

theorem heatRatio_pos {cp cv : ℝ} (hcv : 0 < cv) (hcp : cv < cp) : 0 < heatRatio cp cv :=
  div_pos (hcv.trans hcp) hcv

theorem heatRatio_sub_one_pos {cp cv : ℝ} (hcv : 0 < cv) (hcp : cv < cp) :
    0 < heatRatio cp cv - 1 := sub_pos.mpr (one_lt_heatRatio hcv hcp)

theorem heatRatio_sub_one {cp cv : ℝ} (hcv : cv ≠ 0) :
    heatRatio cp cv - 1 = gasConst cp cv / cv := by simp [sub_div, div_self hcv]

theorem heatRatio_div_sub_one_mul_gasConst {cp cv : ℝ} (hcv : 0 < cv) (hcp : cv < cp) :
    heatRatio cp cv / (heatRatio cp cv - 1) * gasConst cp cv = cp := by
  have hcv_ne : cv ≠ 0 := hcv.ne'
  have hR_ne : cp - cv ≠ 0 := (sub_pos.mpr hcp).ne'
  simp only [heatRatio_apply, gasConst_apply]; field_simp

theorem cp_mul_heatRatio_sub_one {cp cv : ℝ} (hcv : cv ≠ 0) :
    cp * (heatRatio cp cv - 1) = heatRatio cp cv * gasConst cp cv := by
  rw [heatRatio_sub_one hcv, heatRatio_apply]; ring

/-- Potential temperature `θ = mθ / ρ` from density `ρ` and conservative `mθ = ρθ`. -/
noncomputable def potentialTemp (ρ mθ : ℝ) : ℝ := mθ / ρ

theorem potentialTemp_def : potentialTemp = fun ρ mθ ↦ mθ / ρ := by rfl
@[simp, grind =] theorem potentialTemp_apply (ρ mθ : ℝ) : potentialTemp ρ mθ = mθ / ρ := by rfl

theorem potentialTemp_pos {ρ mθ : ℝ} (hρ : 0 < ρ) (hmθ : 0 < mθ) : 0 < potentialTemp ρ mθ :=
  div_pos hmθ hρ

theorem mul_potentialTemp {ρ mθ : ℝ} (hρ : ρ ≠ 0) : ρ * potentialTemp ρ mθ = mθ :=
  mul_div_cancel₀ mθ hρ

/-- Thermodynamic pressure `p = p0 * (mθ * R / p0) ^ γ`. -/
noncomputable def pressure (cp cv p0 mθ : ℝ) : ℝ :=
  p0 * (mθ * gasConst cp cv / p0) ^ heatRatio cp cv

theorem pressure_def :
    pressure = fun cp cv p0 mθ ↦ p0 * (mθ * gasConst cp cv / p0) ^ heatRatio cp cv := by rfl

@[simp, grind =] theorem pressure_apply (cp cv p0 mθ : ℝ) :
    pressure cp cv p0 mθ = p0 * (mθ * gasConst cp cv / p0) ^ heatRatio cp cv := by rfl

theorem pressure_pos {cp cv p0 mθ : ℝ} (hcp : cv < cp) (hp0 : 0 < p0) (hmθ : 0 < mθ) :
    0 < pressure cp cv p0 mθ :=
  mul_pos hp0 (Real.rpow_pos_of_pos (div_pos (mul_pos hmθ (gasConst_pos hcp)) hp0) _)

/-- Exner pressure `Π = (mθ * R / p0) ^ (R / cv)`. -/
noncomputable def exnerPressure (cp cv p0 mθ : ℝ) : ℝ :=
  (mθ * gasConst cp cv / p0) ^ (gasConst cp cv / cv)

theorem exnerPressure_def :
    exnerPressure = fun cp cv p0 mθ ↦ (mθ * gasConst cp cv / p0) ^ (gasConst cp cv / cv) := by rfl

@[simp, grind =] theorem exnerPressure_apply (cp cv p0 mθ : ℝ) :
    exnerPressure cp cv p0 mθ = (mθ * gasConst cp cv / p0) ^ (gasConst cp cv / cv) := by rfl

theorem exnerPressure_pos {cp cv p0 mθ : ℝ} (hcp : cv < cp) (hp0 : 0 < p0) (hmθ : 0 < mθ) :
    0 < exnerPressure cp cv p0 mθ :=
  Real.rpow_pos_of_pos (div_pos (mul_pos hmθ (gasConst_pos hcp)) hp0) _

theorem exnerPressure_eq_rpow_sub_one {cp cv p0 mθ : ℝ} (hcv : cv ≠ 0) :
    exnerPressure cp cv p0 mθ = (mθ * gasConst cp cv / p0) ^ (heatRatio cp cv - 1) := by
  rw [exnerPressure_apply, heatRatio_sub_one hcv]

/-- Ideal-gas temperature `T = p / (ρ * R)`. -/
noncomputable def temperature (cp cv p0 ρ mθ : ℝ) : ℝ :=
  pressure cp cv p0 mθ / (ρ * gasConst cp cv)

theorem temperature_def :
    temperature = fun cp cv p0 ρ mθ ↦ pressure cp cv p0 mθ / (ρ * gasConst cp cv) := by rfl

@[simp, grind =] theorem temperature_apply (cp cv p0 ρ mθ : ℝ) :
    temperature cp cv p0 ρ mθ = pressure cp cv p0 mθ / (ρ * gasConst cp cv) := by rfl

theorem temperature_pos {cp cv p0 ρ mθ : ℝ} (hcp : cv < cp) (hp0 : 0 < p0) (hρ : 0 < ρ)
    (hmθ : 0 < mθ) : 0 < temperature cp cv p0 ρ mθ :=
  div_pos (pressure_pos hcp hp0 hmθ) (mul_pos hρ (gasConst_pos hcp))

/-- Ideal-gas speed of sound `c = √(γ * R * T)`. -/
noncomputable def soundSpeed (cp cv p0 ρ mθ : ℝ) : ℝ :=
  Real.sqrt (heatRatio cp cv * gasConst cp cv * temperature cp cv p0 ρ mθ)

theorem soundSpeed_def : soundSpeed = fun cp cv p0 ρ mθ ↦
    Real.sqrt (heatRatio cp cv * gasConst cp cv * temperature cp cv p0 ρ mθ) := by rfl

@[simp, grind =] theorem soundSpeed_apply (cp cv p0 ρ mθ : ℝ) :
    soundSpeed cp cv p0 ρ mθ =
      Real.sqrt (heatRatio cp cv * gasConst cp cv * temperature cp cv p0 ρ mθ) := by rfl

theorem soundSpeed_pos {cp cv p0 ρ mθ : ℝ} (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0)
    (hρ : 0 < ρ) (hmθ : 0 < mθ) : 0 < soundSpeed cp cv p0 ρ mθ :=
  Real.sqrt_pos.mpr (mul_pos (mul_pos (heatRatio_pos hcv hcp) (gasConst_pos hcp))
    (temperature_pos hcp hp0 hρ hmθ))

/-- Specific entropy `s = log (p / ρ ^ γ)`. -/
noncomputable def specificEntropy (cp cv p0 ρ mθ : ℝ) : ℝ :=
  Real.log (pressure cp cv p0 mθ / ρ ^ heatRatio cp cv)

theorem specificEntropy_def : specificEntropy = fun cp cv p0 ρ mθ ↦
    Real.log (pressure cp cv p0 mθ / ρ ^ heatRatio cp cv) := by rfl

@[simp, grind =] theorem specificEntropy_apply (cp cv p0 ρ mθ : ℝ) :
    specificEntropy cp cv p0 ρ mθ =
      Real.log (pressure cp cv p0 mθ / ρ ^ heatRatio cp cv) := by rfl

theorem pressure_eq_mul_exnerPressure {cp cv p0 mθ : ℝ} (hcv : 0 < cv) (hcp : cv < cp)
    (hp0 : 0 < p0) (hmθ : 0 < mθ) :
    pressure cp cv p0 mθ = mθ * gasConst cp cv * exnerPressure cp cv p0 mθ := by
  have hbase : 0 < mθ * gasConst cp cv / p0 := div_pos (mul_pos hmθ (gasConst_pos hcp)) hp0
  have hp0_ne : p0 ≠ 0 := hp0.ne'
  rw [pressure_apply, exnerPressure_eq_rpow_sub_one hcv.ne']
  have hexp : heatRatio cp cv = 1 + (heatRatio cp cv - 1) := by ring
  conv_lhs => rw [hexp, Real.rpow_add hbase, Real.rpow_one]
  field_simp

theorem temperature_eq_potentialTemp_mul_exnerPressure {cp cv p0 ρ mθ : ℝ} (hcv : 0 < cv)
    (hcp : cv < cp) (hp0 : 0 < p0) (hρ : 0 < ρ) (hmθ : 0 < mθ) :
    temperature cp cv p0 ρ mθ = potentialTemp ρ mθ * exnerPressure cp cv p0 mθ := by
  have hR_ne : gasConst cp cv ≠ 0 := (gasConst_pos hcp).ne'
  have hρ_ne : ρ ≠ 0 := hρ.ne'
  rw [temperature_apply, pressure_eq_mul_exnerPressure hcv hcp hp0 hmθ, potentialTemp_apply]
  field_simp

theorem cp_mul_mθ_mul_exnerPressure {cp cv p0 mθ : ℝ} (hcv : 0 < cv) (hcp : cv < cp)
    (hp0 : 0 < p0) (hmθ : 0 < mθ) :
    cp * mθ * exnerPressure cp cv p0 mθ =
      heatRatio cp cv / (heatRatio cp cv - 1) * pressure cp cv p0 mθ := by
  rw [pressure_eq_mul_exnerPressure hcv hcp hp0 hmθ]
  calc
    cp * mθ * exnerPressure cp cv p0 mθ
        = (heatRatio cp cv / (heatRatio cp cv - 1) * gasConst cp cv) * mθ *
            exnerPressure cp cv p0 mθ := by rw [heatRatio_div_sub_one_mul_gasConst hcv hcp]
    _ = heatRatio cp cv / (heatRatio cp cv - 1) *
          (mθ * gasConst cp cv * exnerPressure cp cv p0 mθ) := by ring

theorem specificEntropy_eq {cp cv p0 ρ mθ : ℝ} (hcp : cv < cp) (hp0 : 0 < p0) (hρ : 0 < ρ)
    (hmθ : 0 < mθ) :
    specificEntropy cp cv p0 ρ mθ =
      Real.log p0 + heatRatio cp cv *
        (Real.log (potentialTemp ρ mθ) + Real.log (gasConst cp cv / p0)) := by
  have hR : 0 < gasConst cp cv := gasConst_pos hcp
  have hbase : 0 < mθ * gasConst cp cv / p0 := div_pos (mul_pos hmθ hR) hp0
  have hpow_pos : 0 < (mθ * gasConst cp cv / p0) ^ heatRatio cp cv :=
    Real.rpow_pos_of_pos hbase _
  have hρ_pow : 0 < ρ ^ heatRatio cp cv := Real.rpow_pos_of_pos hρ _
  rw [specificEntropy_apply, pressure_apply,
    Real.log_div (mul_pos hp0 hpow_pos).ne' hρ_pow.ne',
    Real.log_mul hp0.ne' hpow_pos.ne', Real.log_rpow hbase, Real.log_rpow hρ,
    potentialTemp_apply, Real.log_div hmθ.ne' hρ.ne',
    Real.log_div (mul_pos hmθ hR).ne' hp0.ne', Real.log_mul hmθ.ne' hR.ne',
    Real.log_div hR.ne' hp0.ne']
  ring

theorem specificEntropy_sub_eq {cp cv p0 ρ₁ mθ₁ ρ₂ mθ₂ : ℝ} (hcp : cv < cp) (hp0 : 0 < p0)
    (hρ₁ : 0 < ρ₁) (hmθ₁ : 0 < mθ₁) (hρ₂ : 0 < ρ₂) (hmθ₂ : 0 < mθ₂) :
    specificEntropy cp cv p0 ρ₂ mθ₂ - specificEntropy cp cv p0 ρ₁ mθ₁ =
      heatRatio cp cv * (Real.log (potentialTemp ρ₂ mθ₂) - Real.log (potentialTemp ρ₁ mθ₁)) := by
  rw [specificEntropy_eq hcp hp0 hρ₂ hmθ₂, specificEntropy_eq hcp hp0 hρ₁ hmθ₁]; ring

/-! ### 2. State Sets, Kinetic Energy, Entropies, Entropy Variables, and Potentials -/

/-- One-dimensional admissible state set `G = { u = (ρ, v, ρθ) | ρ > 0 ∧ ρθ > 0 }`. -/
def admissibleSet1D : Set (Fin 3 → ℝ) := { u | 0 < u 0 ∧ 0 < u 2 }

theorem admissibleSet1D_def : admissibleSet1D = { u | 0 < u 0 ∧ 0 < u 2 } := by rfl
@[simp, grind =] theorem mem_admissibleSet1D_iff {u : Fin 3 → ℝ} :
    u ∈ admissibleSet1D ↔ 0 < u 0 ∧ 0 < u 2 := Iff.rfl

/-- Two-dimensional prognostic admissible state set `{ u = (ρ, v₁, v₃, ρθ) | ρ > 0 ∧ ρθ > 0 }`. -/
def admissibleSet2D : Set (Fin 4 → ℝ) := { u | 0 < u 0 ∧ 0 < u 3 }

theorem admissibleSet2D_def : admissibleSet2D = { u | 0 < u 0 ∧ 0 < u 3 } := by rfl
@[simp, grind =] theorem mem_admissibleSet2D_iff {u : Fin 4 → ℝ} :
    u ∈ admissibleSet2D ↔ 0 < u 0 ∧ 0 < u 3 := Iff.rfl

/-- Two-dimensional geopotential-augmented admissible state set
`{ u = (ρ, v₁, v₃, ρθ, φ) | ρ > 0 ∧ ρθ > 0 }`. -/
def admissibleAugSet2D : Set (Fin 5 → ℝ) := { u | 0 < u 0 ∧ 0 < u 3 }

theorem admissibleAugSet2D_def : admissibleAugSet2D = { u | 0 < u 0 ∧ 0 < u 3 } := by rfl
@[simp, grind =] theorem mem_admissibleAugSet2D_iff {u : Fin 5 → ℝ} :
    u ∈ admissibleAugSet2D ↔ 0 < u 0 ∧ 0 < u 3 := Iff.rfl

/-- Embeds a 2D prognostic state `uProg = (ρ, v₁, v₃, ρθ)` and geopotential `φ` into `ℝ⁵`. -/
def augState2D (uProg : Fin 4 → ℝ) (φ : ℝ) : Fin 5 → ℝ :=
  ![uProg 0, uProg 1, uProg 2, uProg 3, φ]

theorem augState2D_def (uProg : Fin 4 → ℝ) (φ : ℝ) :
    augState2D uProg φ = ![uProg 0, uProg 1, uProg 2, uProg 3, φ] := by rfl

@[simp, grind =] theorem augState2D_zero (uProg : Fin 4 → ℝ) (φ : ℝ) :
    augState2D uProg φ 0 = uProg 0 := by rfl
@[simp, grind =] theorem augState2D_one (uProg : Fin 4 → ℝ) (φ : ℝ) :
    augState2D uProg φ 1 = uProg 1 := by rfl
@[simp, grind =] theorem augState2D_two (uProg : Fin 4 → ℝ) (φ : ℝ) :
    augState2D uProg φ 2 = uProg 2 := by rfl
@[simp, grind =] theorem augState2D_three (uProg : Fin 4 → ℝ) (φ : ℝ) :
    augState2D uProg φ 3 = uProg 3 := by rfl
@[simp, grind =] theorem augState2D_four (uProg : Fin 4 → ℝ) (φ : ℝ) :
    augState2D uProg φ 4 = φ := by rfl
theorem augState2D_mem_admissibleAugSet2D_iff {uProg : Fin 4 → ℝ} {φ : ℝ} :
    augState2D uProg φ ∈ admissibleAugSet2D ↔ uProg ∈ admissibleSet2D := Iff.rfl

/-- Extracts the 4-component prognostic state `(ρ, v₁, v₃, ρθ)` from an augmented state `u`. -/
def progPart2D (u : Fin 5 → ℝ) : Fin 4 → ℝ := ![u 0, u 1, u 2, u 3]

theorem progPart2D_def (u : Fin 5 → ℝ) : progPart2D u = ![u 0, u 1, u 2, u 3] := by rfl
@[simp, grind =] theorem progPart2D_zero (u : Fin 5 → ℝ) : progPart2D u 0 = u 0 := by rfl
@[simp, grind =] theorem progPart2D_one (u : Fin 5 → ℝ) : progPart2D u 1 = u 1 := by rfl
@[simp, grind =] theorem progPart2D_two (u : Fin 5 → ℝ) : progPart2D u 2 = u 2 := by rfl
@[simp, grind =] theorem progPart2D_three (u : Fin 5 → ℝ) : progPart2D u 3 = u 3 := by rfl
@[simp, grind =] theorem progPart2D_augState2D (uProg : Fin 4 → ℝ) (φ : ℝ) :
    progPart2D (augState2D uProg φ) = uProg := by ext i; fin_cases i <;> rfl
theorem progPart2D_mem_admissibleSet2D_iff {u : Fin 5 → ℝ} :
    progPart2D u ∈ admissibleSet2D ↔ u ∈ admissibleAugSet2D := Iff.rfl

/-- Specific kinetic energy `K = (v₁ ^ 2 + v₃ ^ 2) / 2` in two spatial dimensions. -/
noncomputable def kineticEnergy2D (v₁ v₃ : ℝ) : ℝ := (v₁ ^ 2 + v₃ ^ 2) / 2

theorem kineticEnergy2D_def : kineticEnergy2D = fun v₁ v₃ ↦ (v₁ ^ 2 + v₃ ^ 2) / 2 := by rfl
@[simp, grind =] theorem kineticEnergy2D_apply (v₁ v₃ : ℝ) :
    kineticEnergy2D v₁ v₃ = (v₁ ^ 2 + v₃ ^ 2) / 2 := by rfl

theorem kineticEnergy2D_nonneg (v₁ v₃ : ℝ) : 0 ≤ kineticEnergy2D v₁ v₃ := by
  rw [kineticEnergy2D_apply]; positivity

theorem kineticEnergy2D_zero : kineticEnergy2D 0 0 = 0 := by simp

/-- Directional velocity component `v_j` (`v₁` for `j = 0`, `v₃` for `j = 1`). -/
noncomputable def dirVel2D (j : Fin 2) (v₁ v₃ : ℝ) : ℝ := if j = 0 then v₁ else v₃

theorem dirVel2D_def : dirVel2D = fun j v₁ v₃ ↦ if j = 0 then v₁ else v₃ := by rfl
theorem dirVel2D_apply (j : Fin 2) (v₁ v₃ : ℝ) :
    dirVel2D j v₁ v₃ = if j = 0 then v₁ else v₃ := by rfl
@[simp, grind =] theorem dirVel2D_zero (v₁ v₃ : ℝ) : dirVel2D 0 v₁ v₃ = v₁ := by rfl
@[simp, grind =] theorem dirVel2D_one (v₁ v₃ : ℝ) : dirVel2D 1 v₁ v₃ = v₃ := by rfl
@[simp, grind =] theorem dirVel2D_zero_vel (j : Fin 2) : dirVel2D j 0 0 = 0 := by
  fin_cases j <;> rfl

/-- Total energy density `U_{ρE} = p / (γ - 1) + ρ * K + ρ * φ` on 2D augmented states. -/
noncomputable def totalEnergy2D (cp cv p0 : ℝ) (u : Fin 5 → ℝ) : ℝ :=
  pressure cp cv p0 (u 3) / (heatRatio cp cv - 1) + u 0 * kineticEnergy2D (u 1) (u 2) + u 0 * u 4

theorem totalEnergy2D_def : totalEnergy2D = fun cp cv p0 u ↦
    pressure cp cv p0 (u 3) / (heatRatio cp cv - 1) +
      u 0 * kineticEnergy2D (u 1) (u 2) + u 0 * u 4 := by rfl

@[simp, grind =] theorem totalEnergy2D_apply (cp cv p0 : ℝ) (u : Fin 5 → ℝ) :
    totalEnergy2D cp cv p0 u =
      pressure cp cv p0 (u 3) / (heatRatio cp cv - 1) +
        u 0 * kineticEnergy2D (u 1) (u 2) + u 0 * u 4 := by rfl

/-- Directional total-energy flux `F^j_{ρE} = (U_{ρE} + p) * v_j`. -/
noncomputable def totalEnergyFlux2D (cp cv p0 : ℝ) (j : Fin 2) (u : Fin 5 → ℝ) : ℝ :=
  (totalEnergy2D cp cv p0 u + pressure cp cv p0 (u 3)) * dirVel2D j (u 1) (u 2)

theorem totalEnergyFlux2D_def : totalEnergyFlux2D = fun cp cv p0 j u ↦
    (totalEnergy2D cp cv p0 u + pressure cp cv p0 (u 3)) * dirVel2D j (u 1) (u 2) := by rfl

@[simp, grind =] theorem totalEnergyFlux2D_apply (cp cv p0 : ℝ) (j : Fin 2) (u : Fin 5 → ℝ) :
    totalEnergyFlux2D cp cv p0 j u =
      (totalEnergy2D cp cv p0 u + pressure cp cv p0 (u 3)) * dirVel2D j (u 1) (u 2) := by rfl

/-- Four-component total-energy entropy variables `ω_{ρE} = (K + φ, ρv₁, ρv₃, cp * Π)`. -/
noncomputable def totalEnergyEntropyVars4 (cp cv p0 : ℝ) (uProg : Fin 4 → ℝ) (φ : ℝ) :
    Fin 4 → ℝ :=
  ![kineticEnergy2D (uProg 1) (uProg 2) + φ, uProg 0 * uProg 1, uProg 0 * uProg 2,
    cp * exnerPressure cp cv p0 (uProg 3)]

theorem totalEnergyEntropyVars4_def (cp cv p0 : ℝ) (uProg : Fin 4 → ℝ) (φ : ℝ) :
    totalEnergyEntropyVars4 cp cv p0 uProg φ =
      ![kineticEnergy2D (uProg 1) (uProg 2) + φ, uProg 0 * uProg 1, uProg 0 * uProg 2,
        cp * exnerPressure cp cv p0 (uProg 3)] := by rfl

@[simp, grind =] theorem totalEnergyEntropyVars4_zero (cp cv p0 : ℝ) (uProg : Fin 4 → ℝ) (φ : ℝ) :
    totalEnergyEntropyVars4 cp cv p0 uProg φ 0 = kineticEnergy2D (uProg 1) (uProg 2) + φ := by rfl
@[simp, grind =] theorem totalEnergyEntropyVars4_one (cp cv p0 : ℝ) (uProg : Fin 4 → ℝ) (φ : ℝ) :
    totalEnergyEntropyVars4 cp cv p0 uProg φ 1 = uProg 0 * uProg 1 := by rfl
@[simp, grind =] theorem totalEnergyEntropyVars4_two (cp cv p0 : ℝ) (uProg : Fin 4 → ℝ) (φ : ℝ) :
    totalEnergyEntropyVars4 cp cv p0 uProg φ 2 = uProg 0 * uProg 2 := by rfl
@[simp, grind =] theorem totalEnergyEntropyVars4_three (cp cv p0 : ℝ) (uProg : Fin 4 → ℝ)
    (φ : ℝ) :
    totalEnergyEntropyVars4 cp cv p0 uProg φ 3 = cp * exnerPressure cp cv p0 (uProg 3) := by rfl

/-- Five-component total-energy entropy variables `(K + φ, ρv₁, ρv₃, cp * Π, ρ)`. -/
noncomputable def totalEnergyEntropyVars (cp cv p0 : ℝ) (u : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![kineticEnergy2D (u 1) (u 2) + u 4, u 0 * u 1, u 0 * u 2,
    cp * exnerPressure cp cv p0 (u 3), u 0]

theorem totalEnergyEntropyVars_def (cp cv p0 : ℝ) (u : Fin 5 → ℝ) :
    totalEnergyEntropyVars cp cv p0 u =
      ![kineticEnergy2D (u 1) (u 2) + u 4, u 0 * u 1, u 0 * u 2,
        cp * exnerPressure cp cv p0 (u 3), u 0] := by rfl

@[simp, grind =] theorem totalEnergyEntropyVars_zero (cp cv p0 : ℝ) (u : Fin 5 → ℝ) :
    totalEnergyEntropyVars cp cv p0 u 0 = kineticEnergy2D (u 1) (u 2) + u 4 := by rfl
@[simp, grind =] theorem totalEnergyEntropyVars_one (cp cv p0 : ℝ) (u : Fin 5 → ℝ) :
    totalEnergyEntropyVars cp cv p0 u 1 = u 0 * u 1 := by rfl
@[simp, grind =] theorem totalEnergyEntropyVars_two (cp cv p0 : ℝ) (u : Fin 5 → ℝ) :
    totalEnergyEntropyVars cp cv p0 u 2 = u 0 * u 2 := by rfl
@[simp, grind =] theorem totalEnergyEntropyVars_three (cp cv p0 : ℝ) (u : Fin 5 → ℝ) :
    totalEnergyEntropyVars cp cv p0 u 3 = cp * exnerPressure cp cv p0 (u 3) := by rfl
@[simp, grind =] theorem totalEnergyEntropyVars_four (cp cv p0 : ℝ) (u : Fin 5 → ℝ) :
    totalEnergyEntropyVars cp cv p0 u 4 = u 0 := by rfl

/-- Directional total-energy entropy potential `ψ^j_{ρE} = ρ * K * v_j`. -/
noncomputable def totalEnergyPotential2D (j : Fin 2) (u : Fin 5 → ℝ) : ℝ :=
  u 0 * kineticEnergy2D (u 1) (u 2) * dirVel2D j (u 1) (u 2)

theorem totalEnergyPotential2D_def : totalEnergyPotential2D = fun j u ↦
    u 0 * kineticEnergy2D (u 1) (u 2) * dirVel2D j (u 1) (u 2) := by rfl

@[simp, grind =] theorem totalEnergyPotential2D_apply (j : Fin 2) (u : Fin 5 → ℝ) :
    totalEnergyPotential2D j u = u 0 * kineticEnergy2D (u 1) (u 2) * dirVel2D j (u 1) (u 2) := by
  rfl

/-- Mathematical thermodynamic entropy `U_{ρs} = -(ρ * s) / (γ - 1)` on 2D augmented states. -/
noncomputable def thermoEntropy2D (cp cv p0 : ℝ) (u : Fin 5 → ℝ) : ℝ :=
  -(u 0 * specificEntropy cp cv p0 (u 0) (u 3)) / (heatRatio cp cv - 1)

theorem thermoEntropy2D_def : thermoEntropy2D = fun cp cv p0 u ↦
    -(u 0 * specificEntropy cp cv p0 (u 0) (u 3)) / (heatRatio cp cv - 1) := by rfl

@[simp, grind =] theorem thermoEntropy2D_apply (cp cv p0 : ℝ) (u : Fin 5 → ℝ) :
    thermoEntropy2D cp cv p0 u =
      -(u 0 * specificEntropy cp cv p0 (u 0) (u 3)) / (heatRatio cp cv - 1) := by rfl

/-- Directional thermodynamic entropy flux `F^j_{ρs} = U_{ρs} * v_j`. -/
noncomputable def thermoEntropyFlux2D (cp cv p0 : ℝ) (j : Fin 2) (u : Fin 5 → ℝ) : ℝ :=
  thermoEntropy2D cp cv p0 u * dirVel2D j (u 1) (u 2)

theorem thermoEntropyFlux2D_def : thermoEntropyFlux2D = fun cp cv p0 j u ↦
    thermoEntropy2D cp cv p0 u * dirVel2D j (u 1) (u 2) := by rfl

@[simp, grind =] theorem thermoEntropyFlux2D_apply (cp cv p0 : ℝ) (j : Fin 2) (u : Fin 5 → ℝ) :
    thermoEntropyFlux2D cp cv p0 j u = thermoEntropy2D cp cv p0 u * dirVel2D j (u 1) (u 2) := by
  rfl

/-- Four-component thermodynamic entropy variables
`ω_{ρs} = (-(s - γ) / (γ - 1), 0, 0, -(γ / (γ - 1)) * (ρ / ρθ))`. -/
noncomputable def thermoEntropyVars4 (cp cv p0 : ℝ) (uProg : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-(specificEntropy cp cv p0 (uProg 0) (uProg 3) - heatRatio cp cv) / (heatRatio cp cv - 1),
    0, 0, -(heatRatio cp cv / (heatRatio cp cv - 1)) * (uProg 0 / uProg 3)]

theorem thermoEntropyVars4_def (cp cv p0 : ℝ) (uProg : Fin 4 → ℝ) :
    thermoEntropyVars4 cp cv p0 uProg =
      ![-(specificEntropy cp cv p0 (uProg 0) (uProg 3) - heatRatio cp cv) / (heatRatio cp cv - 1),
        0, 0, -(heatRatio cp cv / (heatRatio cp cv - 1)) * (uProg 0 / uProg 3)] := by rfl

@[simp, grind =] theorem thermoEntropyVars4_zero (cp cv p0 : ℝ) (uProg : Fin 4 → ℝ) :
    thermoEntropyVars4 cp cv p0 uProg 0 =
      -(specificEntropy cp cv p0 (uProg 0) (uProg 3) - heatRatio cp cv) /
        (heatRatio cp cv - 1) := by rfl
@[simp, grind =] theorem thermoEntropyVars4_one (cp cv p0 : ℝ) (uProg : Fin 4 → ℝ) :
    thermoEntropyVars4 cp cv p0 uProg 1 = 0 := by rfl
@[simp, grind =] theorem thermoEntropyVars4_two (cp cv p0 : ℝ) (uProg : Fin 4 → ℝ) :
    thermoEntropyVars4 cp cv p0 uProg 2 = 0 := by rfl
@[simp, grind =] theorem thermoEntropyVars4_three (cp cv p0 : ℝ) (uProg : Fin 4 → ℝ) :
    thermoEntropyVars4 cp cv p0 uProg 3 =
      -(heatRatio cp cv / (heatRatio cp cv - 1)) * (uProg 0 / uProg 3) := by rfl

/-- Five-component thermodynamic entropy variables
`(-(s - γ) / (γ - 1), 0, 0, -(γ / (γ - 1)) * (ρ / ρθ), 0)`. -/
noncomputable def thermoEntropyVars (cp cv p0 : ℝ) (u : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![-(specificEntropy cp cv p0 (u 0) (u 3) - heatRatio cp cv) / (heatRatio cp cv - 1),
    0, 0, -(heatRatio cp cv / (heatRatio cp cv - 1)) * (u 0 / u 3), 0]

theorem thermoEntropyVars_def (cp cv p0 : ℝ) (u : Fin 5 → ℝ) :
    thermoEntropyVars cp cv p0 u =
      ![-(specificEntropy cp cv p0 (u 0) (u 3) - heatRatio cp cv) / (heatRatio cp cv - 1),
        0, 0, -(heatRatio cp cv / (heatRatio cp cv - 1)) * (u 0 / u 3), 0] := by rfl

@[simp, grind =] theorem thermoEntropyVars_zero (cp cv p0 : ℝ) (u : Fin 5 → ℝ) :
    thermoEntropyVars cp cv p0 u 0 =
      -(specificEntropy cp cv p0 (u 0) (u 3) - heatRatio cp cv) / (heatRatio cp cv - 1) := by rfl
@[simp, grind =] theorem thermoEntropyVars_one (cp cv p0 : ℝ) (u : Fin 5 → ℝ) :
    thermoEntropyVars cp cv p0 u 1 = 0 := by rfl
@[simp, grind =] theorem thermoEntropyVars_two (cp cv p0 : ℝ) (u : Fin 5 → ℝ) :
    thermoEntropyVars cp cv p0 u 2 = 0 := by rfl
@[simp, grind =] theorem thermoEntropyVars_three (cp cv p0 : ℝ) (u : Fin 5 → ℝ) :
    thermoEntropyVars cp cv p0 u 3 =
      -(heatRatio cp cv / (heatRatio cp cv - 1)) * (u 0 / u 3) := by rfl
@[simp, grind =] theorem thermoEntropyVars_four (cp cv p0 : ℝ) (u : Fin 5 → ℝ) :
    thermoEntropyVars cp cv p0 u 4 = 0 := by rfl

/-- One-dimensional total energy density `U_{ρE} = p / (γ - 1) + ρ * (v ^ 2 / 2) + ρ * φ` on
`u = (ρ, v, ρθ)`. -/
noncomputable def totalEnergy1D (cp cv p0 φ : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  pressure cp cv p0 (u 2) / (heatRatio cp cv - 1) + u 0 * (u 1 ^ 2 / 2) + u 0 * φ

theorem totalEnergy1D_def : totalEnergy1D = fun cp cv p0 φ u ↦
    pressure cp cv p0 (u 2) / (heatRatio cp cv - 1) + u 0 * (u 1 ^ 2 / 2) + u 0 * φ := by rfl

@[simp, grind =] theorem totalEnergy1D_apply (cp cv p0 φ : ℝ) (u : Fin 3 → ℝ) :
    totalEnergy1D cp cv p0 φ u =
      pressure cp cv p0 (u 2) / (heatRatio cp cv - 1) + u 0 * (u 1 ^ 2 / 2) + u 0 * φ := by rfl

/-- One-dimensional mathematical thermodynamic entropy `U_{ρs} = -(ρ * s) / (γ - 1)` on
`u = (ρ, v, ρθ)`. -/
noncomputable def thermoEntropy1D (cp cv p0 : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  -(u 0 * specificEntropy cp cv p0 (u 0) (u 2)) / (heatRatio cp cv - 1)

theorem thermoEntropy1D_def : thermoEntropy1D = fun cp cv p0 u ↦
    -(u 0 * specificEntropy cp cv p0 (u 0) (u 2)) / (heatRatio cp cv - 1) := by rfl

@[simp, grind =] theorem thermoEntropy1D_apply (cp cv p0 : ℝ) (u : Fin 3 → ℝ) :
    thermoEntropy1D cp cv p0 u =
      -(u 0 * specificEntropy cp cv p0 (u 0) (u 2)) / (heatRatio cp cv - 1) := by rfl

/-! ### 3. Physical Fluxes and Nonconservative Operators -/

/-- Four-component conservative flux part `f^j(u)` of the 2D vector-invariant Euler system. -/
noncomputable def viPhysFlux4 (j : Fin 2) (uProg : Fin 4 → ℝ) : Fin 4 → ℝ :=
  if j = 0 then ![uProg 0 * uProg 1, kineticEnergy2D (uProg 1) (uProg 2), 0, uProg 3 * uProg 1]
  else ![uProg 0 * uProg 2, 0, kineticEnergy2D (uProg 1) (uProg 2), uProg 3 * uProg 2]

theorem viPhysFlux4_def (j : Fin 2) (uProg : Fin 4 → ℝ) : viPhysFlux4 j uProg =
    if j = 0 then ![uProg 0 * uProg 1, kineticEnergy2D (uProg 1) (uProg 2), 0, uProg 3 * uProg 1]
    else ![uProg 0 * uProg 2, 0, kineticEnergy2D (uProg 1) (uProg 2), uProg 3 * uProg 2] := by rfl

@[simp, grind =] theorem viPhysFlux4_zero (j : Fin 2) (uProg : Fin 4 → ℝ) :
    viPhysFlux4 j uProg 0 = uProg 0 * dirVel2D j (uProg 1) (uProg 2) := by fin_cases j <;> rfl
@[simp, grind =] theorem viPhysFlux4_one (j : Fin 2) (uProg : Fin 4 → ℝ) :
    viPhysFlux4 j uProg 1 = if j = 0 then kineticEnergy2D (uProg 1) (uProg 2) else 0 := by
  fin_cases j <;> rfl
@[simp, grind =] theorem viPhysFlux4_two (j : Fin 2) (uProg : Fin 4 → ℝ) :
    viPhysFlux4 j uProg 2 = if j = 0 then 0 else kineticEnergy2D (uProg 1) (uProg 2) := by
  fin_cases j <;> rfl
@[simp, grind =] theorem viPhysFlux4_three (j : Fin 2) (uProg : Fin 4 → ℝ) :
    viPhysFlux4 j uProg 3 = uProg 3 * dirVel2D j (uProg 1) (uProg 2) := by fin_cases j <;> rfl

/-- Five-component conservative flux part `f^j(u)` on geopotential-augmented 2D states. -/
noncomputable def viPhysFlux (j : Fin 2) (u : Fin 5 → ℝ) : Fin 5 → ℝ :=
  if j = 0 then ![u 0 * u 1, kineticEnergy2D (u 1) (u 2), 0, u 3 * u 1, 0]
  else ![u 0 * u 2, 0, kineticEnergy2D (u 1) (u 2), u 3 * u 2, 0]

theorem viPhysFlux_def (j : Fin 2) (u : Fin 5 → ℝ) : viPhysFlux j u =
    if j = 0 then ![u 0 * u 1, kineticEnergy2D (u 1) (u 2), 0, u 3 * u 1, 0]
    else ![u 0 * u 2, 0, kineticEnergy2D (u 1) (u 2), u 3 * u 2, 0] := by rfl

@[simp, grind =] theorem viPhysFlux_zero (j : Fin 2) (u : Fin 5 → ℝ) :
    viPhysFlux j u 0 = u 0 * dirVel2D j (u 1) (u 2) := by fin_cases j <;> rfl
@[simp, grind =] theorem viPhysFlux_one (j : Fin 2) (u : Fin 5 → ℝ) :
    viPhysFlux j u 1 = if j = 0 then kineticEnergy2D (u 1) (u 2) else 0 := by fin_cases j <;> rfl
@[simp, grind =] theorem viPhysFlux_two (j : Fin 2) (u : Fin 5 → ℝ) :
    viPhysFlux j u 2 = if j = 0 then 0 else kineticEnergy2D (u 1) (u 2) := by fin_cases j <;> rfl
@[simp, grind =] theorem viPhysFlux_three (j : Fin 2) (u : Fin 5 → ℝ) :
    viPhysFlux j u 3 = u 3 * dirVel2D j (u 1) (u 2) := by fin_cases j <;> rfl
@[simp, grind =] theorem viPhysFlux_four (j : Fin 2) (u : Fin 5 → ℝ) :
    viPhysFlux j u 4 = 0 := by fin_cases j <;> rfl

/-- Four-row nonconservative coefficient matrix `H^j(v₁, v₃, θ)` for the prognostic variables. -/
noncomputable def viNonconsMat4From (cp : ℝ) (j : Fin 2) (v₁ v₃ θ : ℝ) :
    Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun row col ↦
    if j = 0 then
      if row = 1 then ![-v₃, cp * θ, 1] col else if row = 2 then ![v₁, 0, 0] col else 0
    else
      if row = 1 then ![v₃, 0, 0] col else if row = 2 then ![-v₁, cp * θ, 1] col else 0

theorem viNonconsMat4From_def (cp : ℝ) (j : Fin 2) (v₁ v₃ θ : ℝ) :
    viNonconsMat4From cp j v₁ v₃ θ = Matrix.of fun row col ↦
      if j = 0 then
        if row = 1 then ![-v₃, cp * θ, 1] col else if row = 2 then ![v₁, 0, 0] col else 0
      else
        if row = 1 then ![v₃, 0, 0] col else if row = 2 then ![-v₁, cp * θ, 1] col else 0 := by
  rfl

@[simp, grind =] theorem viNonconsMat4From_row_zero (cp : ℝ) (j : Fin 2) (v₁ v₃ θ : ℝ)
    (col : Fin 3) : viNonconsMat4From cp j v₁ v₃ θ 0 col = 0 := by fin_cases j <;> rfl
@[simp, grind =] theorem viNonconsMat4From_row_one (cp : ℝ) (j : Fin 2) (v₁ v₃ θ : ℝ)
    (col : Fin 3) : viNonconsMat4From cp j v₁ v₃ θ 1 col =
      if j = 0 then ![-v₃, cp * θ, 1] col else ![v₃, 0, 0] col := by fin_cases j <;> rfl
@[simp, grind =] theorem viNonconsMat4From_row_two (cp : ℝ) (j : Fin 2) (v₁ v₃ θ : ℝ)
    (col : Fin 3) : viNonconsMat4From cp j v₁ v₃ θ 2 col =
      if j = 0 then ![v₁, 0, 0] col else ![-v₁, cp * θ, 1] col := by fin_cases j <;> rfl
@[simp, grind =] theorem viNonconsMat4From_row_three (cp : ℝ) (j : Fin 2) (v₁ v₃ θ : ℝ)
    (col : Fin 3) : viNonconsMat4From cp j v₁ v₃ θ 3 col = 0 := by fin_cases j <;> rfl

@[simp, grind =] theorem viNonconsMat4From_mulVec_zero (cp : ℝ) (j : Fin 2) (v₁ v₃ θ : ℝ)
    (g : Fin 3 → ℝ) : (viNonconsMat4From cp j v₁ v₃ θ *ᵥ g) 0 = 0 := by
  simp [Matrix.mulVec, dotProduct]
@[simp, grind =] theorem viNonconsMat4From_mulVec_one (cp : ℝ) (j : Fin 2) (v₁ v₃ θ : ℝ)
    (g : Fin 3 → ℝ) : (viNonconsMat4From cp j v₁ v₃ θ *ᵥ g) 1 =
      if j = 0 then -v₃ * g 0 + cp * θ * g 1 + g 2 else v₃ * g 0 := by
  fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
@[simp, grind =] theorem viNonconsMat4From_mulVec_two (cp : ℝ) (j : Fin 2) (v₁ v₃ θ : ℝ)
    (g : Fin 3 → ℝ) : (viNonconsMat4From cp j v₁ v₃ θ *ᵥ g) 2 =
      if j = 0 then v₁ * g 0 else -v₁ * g 0 + cp * θ * g 1 + g 2 := by
  fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
@[simp, grind =] theorem viNonconsMat4From_mulVec_three (cp : ℝ) (j : Fin 2) (v₁ v₃ θ : ℝ)
    (g : Fin 3 → ℝ) : (viNonconsMat4From cp j v₁ v₃ θ *ᵥ g) 3 = 0 := by
  simp [Matrix.mulVec, dotProduct]

/-- Five-row nonconservative coefficient matrix `H^j(v₁, v₃, θ)` on augmented 2D states. -/
noncomputable def viNonconsMatFrom (cp : ℝ) (j : Fin 2) (v₁ v₃ θ : ℝ) :
    Matrix (Fin 5) (Fin 3) ℝ :=
  Matrix.of fun row col ↦
    if j = 0 then
      if row = 1 then ![-v₃, cp * θ, 1] col else if row = 2 then ![v₁, 0, 0] col else 0
    else
      if row = 1 then ![v₃, 0, 0] col else if row = 2 then ![-v₁, cp * θ, 1] col else 0

theorem viNonconsMatFrom_def (cp : ℝ) (j : Fin 2) (v₁ v₃ θ : ℝ) :
    viNonconsMatFrom cp j v₁ v₃ θ = Matrix.of fun row col ↦
      if j = 0 then
        if row = 1 then ![-v₃, cp * θ, 1] col else if row = 2 then ![v₁, 0, 0] col else 0
      else
        if row = 1 then ![v₃, 0, 0] col else if row = 2 then ![-v₁, cp * θ, 1] col else 0 := by
  rfl

@[simp, grind =] theorem viNonconsMatFrom_row_zero (cp : ℝ) (j : Fin 2) (v₁ v₃ θ : ℝ)
    (col : Fin 3) : viNonconsMatFrom cp j v₁ v₃ θ 0 col = 0 := by fin_cases j <;> rfl
@[simp, grind =] theorem viNonconsMatFrom_row_one (cp : ℝ) (j : Fin 2) (v₁ v₃ θ : ℝ)
    (col : Fin 3) : viNonconsMatFrom cp j v₁ v₃ θ 1 col =
      if j = 0 then ![-v₃, cp * θ, 1] col else ![v₃, 0, 0] col := by fin_cases j <;> rfl
@[simp, grind =] theorem viNonconsMatFrom_row_two (cp : ℝ) (j : Fin 2) (v₁ v₃ θ : ℝ)
    (col : Fin 3) : viNonconsMatFrom cp j v₁ v₃ θ 2 col =
      if j = 0 then ![v₁, 0, 0] col else ![-v₁, cp * θ, 1] col := by fin_cases j <;> rfl
@[simp, grind =] theorem viNonconsMatFrom_row_three (cp : ℝ) (j : Fin 2) (v₁ v₃ θ : ℝ)
    (col : Fin 3) : viNonconsMatFrom cp j v₁ v₃ θ 3 col = 0 := by fin_cases j <;> rfl
@[simp, grind =] theorem viNonconsMatFrom_row_four (cp : ℝ) (j : Fin 2) (v₁ v₃ θ : ℝ)
    (col : Fin 3) : viNonconsMatFrom cp j v₁ v₃ θ 4 col = 0 := by fin_cases j <;> rfl

@[simp, grind =] theorem viNonconsMatFrom_mulVec_zero (cp : ℝ) (j : Fin 2) (v₁ v₃ θ : ℝ)
    (g : Fin 3 → ℝ) : (viNonconsMatFrom cp j v₁ v₃ θ *ᵥ g) 0 = 0 := by
  simp [Matrix.mulVec, dotProduct]
@[simp, grind =] theorem viNonconsMatFrom_mulVec_one (cp : ℝ) (j : Fin 2) (v₁ v₃ θ : ℝ)
    (g : Fin 3 → ℝ) : (viNonconsMatFrom cp j v₁ v₃ θ *ᵥ g) 1 =
      if j = 0 then -v₃ * g 0 + cp * θ * g 1 + g 2 else v₃ * g 0 := by
  fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
@[simp, grind =] theorem viNonconsMatFrom_mulVec_two (cp : ℝ) (j : Fin 2) (v₁ v₃ θ : ℝ)
    (g : Fin 3 → ℝ) : (viNonconsMatFrom cp j v₁ v₃ θ *ᵥ g) 2 =
      if j = 0 then v₁ * g 0 else -v₁ * g 0 + cp * θ * g 1 + g 2 := by
  fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
@[simp, grind =] theorem viNonconsMatFrom_mulVec_three (cp : ℝ) (j : Fin 2) (v₁ v₃ θ : ℝ)
    (g : Fin 3 → ℝ) : (viNonconsMatFrom cp j v₁ v₃ θ *ᵥ g) 3 = 0 := by
  simp [Matrix.mulVec, dotProduct]
@[simp, grind =] theorem viNonconsMatFrom_mulVec_four (cp : ℝ) (j : Fin 2) (v₁ v₃ θ : ℝ)
    (g : Fin 3 → ℝ) : (viNonconsMatFrom cp j v₁ v₃ θ *ᵥ g) 4 = 0 := by
  simp [Matrix.mulVec, dotProduct]

/-- Pointwise physical nonconservative matrix `H^j(u)` evaluated at `u = (ρ, v₁, v₃, ρθ, φ)`. -/
noncomputable def viPhysNonconsMat (cp : ℝ) (j : Fin 2) (u : Fin 5 → ℝ) :
    Matrix (Fin 5) (Fin 3) ℝ :=
  viNonconsMatFrom cp j (u 1) (u 2) (potentialTemp (u 0) (u 3))

theorem viPhysNonconsMat_def : viPhysNonconsMat = fun cp j u ↦
    viNonconsMatFrom cp j (u 1) (u 2) (potentialTemp (u 0) (u 3)) := by rfl

@[simp, grind =] theorem viPhysNonconsMat_apply (cp : ℝ) (j : Fin 2) (u : Fin 5 → ℝ) :
    viPhysNonconsMat cp j u = viNonconsMatFrom cp j (u 1) (u 2) (potentialTemp (u 0) (u 3)) := by
  rfl

/-- Physical nonconservative state map `g^j(u)` (`(v₃, Π, φ)` for `j = 0`, `(v₁, Π, φ)` for
`j = 1`). -/
noncomputable def viPhysNonconsVec (cp cv p0 : ℝ) (j : Fin 2) (u : Fin 5 → ℝ) : Fin 3 → ℝ :=
  ![if j = 0 then u 2 else u 1, exnerPressure cp cv p0 (u 3), u 4]

theorem viPhysNonconsVec_def (cp cv p0 : ℝ) (j : Fin 2) (u : Fin 5 → ℝ) :
    viPhysNonconsVec cp cv p0 j u =
      ![if j = 0 then u 2 else u 1, exnerPressure cp cv p0 (u 3), u 4] := by rfl

@[simp, grind =] theorem viPhysNonconsVec_zero (cp cv p0 : ℝ) (j : Fin 2) (u : Fin 5 → ℝ) :
    viPhysNonconsVec cp cv p0 j u 0 = if j = 0 then u 2 else u 1 := by rfl
@[simp, grind =] theorem viPhysNonconsVec_one (cp cv p0 : ℝ) (j : Fin 2) (u : Fin 5 → ℝ) :
    viPhysNonconsVec cp cv p0 j u 1 = exnerPressure cp cv p0 (u 3) := by rfl
@[simp, grind =] theorem viPhysNonconsVec_two (cp cv p0 : ℝ) (j : Fin 2) (u : Fin 5 → ℝ) :
    viPhysNonconsVec cp cv p0 j u 2 = u 4 := by rfl

/-- Physical conservative-form Euler flux on conservative augmented state
`q = (ρ, ρv₁, ρv₃, ρθ, φ)`. -/
noncomputable def consPhysFlux (cp cv p0 : ℝ) (j : Fin 2) (q : Fin 5 → ℝ) : Fin 5 → ℝ :=
  if j = 0 then
    ![q 1, q 1 ^ 2 / q 0 + pressure cp cv p0 (q 3), q 1 * q 2 / q 0, q 3 * (q 1 / q 0), 0]
  else
    ![q 2, q 2 * q 1 / q 0, q 2 ^ 2 / q 0 + pressure cp cv p0 (q 3), q 3 * (q 2 / q 0), 0]

theorem consPhysFlux_def (cp cv p0 : ℝ) (j : Fin 2) (q : Fin 5 → ℝ) : consPhysFlux cp cv p0 j q =
    if j = 0 then
      ![q 1, q 1 ^ 2 / q 0 + pressure cp cv p0 (q 3), q 1 * q 2 / q 0, q 3 * (q 1 / q 0), 0]
    else
      ![q 2, q 2 * q 1 / q 0, q 2 ^ 2 / q 0 + pressure cp cv p0 (q 3), q 3 * (q 2 / q 0), 0] := by
  rfl

@[simp, grind =] theorem consPhysFlux_zero (cp cv p0 : ℝ) (j : Fin 2) (q : Fin 5 → ℝ) :
    consPhysFlux cp cv p0 j q 0 = if j = 0 then q 1 else q 2 := by fin_cases j <;> rfl
@[simp, grind =] theorem consPhysFlux_one (cp cv p0 : ℝ) (j : Fin 2) (q : Fin 5 → ℝ) :
    consPhysFlux cp cv p0 j q 1 =
      if j = 0 then q 1 ^ 2 / q 0 + pressure cp cv p0 (q 3) else q 2 * q 1 / q 0 := by
  fin_cases j <;> rfl
@[simp, grind =] theorem consPhysFlux_two (cp cv p0 : ℝ) (j : Fin 2) (q : Fin 5 → ℝ) :
    consPhysFlux cp cv p0 j q 2 =
      if j = 0 then q 1 * q 2 / q 0 else q 2 ^ 2 / q 0 + pressure cp cv p0 (q 3) := by
  fin_cases j <;> rfl
@[simp, grind =] theorem consPhysFlux_three (cp cv p0 : ℝ) (j : Fin 2) (q : Fin 5 → ℝ) :
    consPhysFlux cp cv p0 j q 3 = q 3 * dirVel2D j (q 1 / q 0) (q 2 / q 0) := by
  fin_cases j <;> rfl
@[simp, grind =] theorem consPhysFlux_four (cp cv p0 : ℝ) (j : Fin 2) (q : Fin 5 → ℝ) :
    consPhysFlux cp cv p0 j q 4 = 0 := by fin_cases j <;> rfl

/-- Nonconservative geopotential coupling matrix `5 × 1` for conservative Euler equations. -/
noncomputable def consGravityMatFrom (j : Fin 2) (ρNum : ℝ) : Matrix (Fin 5) (Fin 1) ℝ :=
  Matrix.of fun row _ ↦
    if j = 0 then (if row = 1 then ρNum else 0) else (if row = 2 then ρNum else 0)

theorem consGravityMatFrom_def (j : Fin 2) (ρNum : ℝ) : consGravityMatFrom j ρNum =
    Matrix.of fun row _ ↦
      if j = 0 then (if row = 1 then ρNum else 0) else (if row = 2 then ρNum else 0) := by rfl

@[simp, grind =] theorem consGravityMatFrom_row_zero (j : Fin 2) (ρNum : ℝ) (col : Fin 1) :
    consGravityMatFrom j ρNum 0 col = 0 := by fin_cases j <;> rfl
@[simp, grind =] theorem consGravityMatFrom_row_one (j : Fin 2) (ρNum : ℝ) (col : Fin 1) :
    consGravityMatFrom j ρNum 1 col = if j = 0 then ρNum else 0 := by fin_cases j <;> rfl
@[simp, grind =] theorem consGravityMatFrom_row_two (j : Fin 2) (ρNum : ℝ) (col : Fin 1) :
    consGravityMatFrom j ρNum 2 col = if j = 0 then 0 else ρNum := by fin_cases j <;> rfl
@[simp, grind =] theorem consGravityMatFrom_row_three (j : Fin 2) (ρNum : ℝ) (col : Fin 1) :
    consGravityMatFrom j ρNum 3 col = 0 := by fin_cases j <;> rfl
@[simp, grind =] theorem consGravityMatFrom_row_four (j : Fin 2) (ρNum : ℝ) (col : Fin 1) :
    consGravityMatFrom j ρNum 4 col = 0 := by fin_cases j <;> rfl

@[simp, grind =] theorem consGravityMatFrom_mulVec_zero (j : Fin 2) (ρNum : ℝ) (g : Fin 1 → ℝ) :
    (consGravityMatFrom j ρNum *ᵥ g) 0 = 0 := by simp [Matrix.mulVec, dotProduct]
@[simp, grind =] theorem consGravityMatFrom_mulVec_one (j : Fin 2) (ρNum : ℝ) (g : Fin 1 → ℝ) :
    (consGravityMatFrom j ρNum *ᵥ g) 1 = if j = 0 then ρNum * g 0 else 0 := by
  fin_cases j <;> simp [Matrix.mulVec, dotProduct]
@[simp, grind =] theorem consGravityMatFrom_mulVec_two (j : Fin 2) (ρNum : ℝ) (g : Fin 1 → ℝ) :
    (consGravityMatFrom j ρNum *ᵥ g) 2 = if j = 0 then 0 else ρNum * g 0 := by
  fin_cases j <;> simp [Matrix.mulVec, dotProduct]
@[simp, grind =] theorem consGravityMatFrom_mulVec_three (j : Fin 2) (ρNum : ℝ) (g : Fin 1 → ℝ) :
    (consGravityMatFrom j ρNum *ᵥ g) 3 = 0 := by simp [Matrix.mulVec, dotProduct]
@[simp, grind =] theorem consGravityMatFrom_mulVec_four (j : Fin 2) (ρNum : ℝ) (g : Fin 1 → ℝ) :
    (consGravityMatFrom j ρNum *ᵥ g) 4 = 0 := by simp [Matrix.mulVec, dotProduct]

/-- Physical gravity coupling matrix `consGravityMatFrom j (q 0)` for conservative Euler. -/
noncomputable def consPhysGravityMat (j : Fin 2) (q : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 1) ℝ :=
  consGravityMatFrom j (q 0)

theorem consPhysGravityMat_def : consPhysGravityMat = fun j q ↦ consGravityMatFrom j (q 0) := by
  rfl
@[simp, grind =] theorem consPhysGravityMat_apply (j : Fin 2) (q : Fin 5 → ℝ) :
    consPhysGravityMat j q = consGravityMatFrom j (q 0) := by rfl

/-- Single-component geopotential map `![q 4]` for conservative Euler gravity source `ρ ∇φ`. -/
def consPhysGravityVec (q : Fin 5 → ℝ) : Fin 1 → ℝ := ![q 4]

theorem consPhysGravityVec_def (q : Fin 5 → ℝ) : consPhysGravityVec q = ![q 4] := by rfl
@[simp, grind =] theorem consPhysGravityVec_zero (q : Fin 5 → ℝ) :
    consPhysGravityVec q 0 = q 4 := by rfl

/-! ### 4. Two-Point Discrete Operators, Numerical Fluxes, and Hydrostatic Rest Sets -/

/-- Two-point jump `⟦a⟧ = aR - aL`. -/
def twoPointJump (aL aR : ℝ) : ℝ := aR - aL

theorem twoPointJump_def : twoPointJump = fun aL aR ↦ aR - aL := by rfl
@[simp, grind =] theorem twoPointJump_apply (aL aR : ℝ) : twoPointJump aL aR = aR - aL := by rfl
theorem twoPointJump_self (a : ℝ) : twoPointJump a a = 0 := sub_self a
theorem twoPointJump_swap (aL aR : ℝ) : twoPointJump aR aL = -twoPointJump aL aR := by
  simp only [twoPointJump_apply]; ring

/-- Two-point arithmetic mean `{{a}} = (aL + aR) / 2`. -/
noncomputable def twoPointMean (aL aR : ℝ) : ℝ := (aL + aR) / 2

theorem twoPointMean_def : twoPointMean = fun aL aR ↦ (aL + aR) / 2 := by rfl
@[simp, grind =] theorem twoPointMean_apply (aL aR : ℝ) :
    twoPointMean aL aR = (aL + aR) / 2 := by rfl
theorem twoPointMean_self (a : ℝ) : twoPointMean a a = a := by
  simp only [twoPointMean_apply]; ring
theorem twoPointMean_comm (aL aR : ℝ) : twoPointMean aL aR = twoPointMean aR aL := by
  simp only [twoPointMean_apply]; ring

theorem twoPointJump_mul (aL aR bL bR : ℝ) :
    twoPointJump (aL * bL) (aR * bR) =
      twoPointMean aL aR * twoPointJump bL bR + twoPointMean bL bR * twoPointJump aL aR := by
  simp only [twoPointJump_apply, twoPointMean_apply]; ring

theorem twoPointJump_sq (aL aR : ℝ) :
    twoPointJump (aL ^ 2) (aR ^ 2) = 2 * twoPointJump aL aR * twoPointMean aL aR := by
  simp only [twoPointJump_apply, twoPointMean_apply]; ring

/-- Inverse logarithmic mean `1 / {{1 / θ}}_log = (Real.logMean θL⁻¹ θR⁻¹)⁻¹`. -/
noncomputable def invLogThetaMean (θL θR : ℝ) : ℝ := (Real.logMean θL⁻¹ θR⁻¹)⁻¹

theorem invLogThetaMean_def : invLogThetaMean = fun θL θR ↦ (Real.logMean θL⁻¹ θR⁻¹)⁻¹ := by rfl
@[simp, grind =] theorem invLogThetaMean_apply (θL θR : ℝ) :
    invLogThetaMean θL θR = (Real.logMean θL⁻¹ θR⁻¹)⁻¹ := by rfl

theorem invLogThetaMean_self (θ : ℝ) : invLogThetaMean θ θ = θ := by
  rw [invLogThetaMean_apply, Real.logMean_self, inv_inv]

theorem invLogThetaMean_comm (θL θR : ℝ) : invLogThetaMean θL θR = invLogThetaMean θR θL := by
  rw [invLogThetaMean_apply, invLogThetaMean_apply, Real.logMean_comm]

theorem invLogThetaMean_pos {θL θR : ℝ} (hL : 0 < θL) (hR : 0 < θR) :
    0 < invLogThetaMean θL θR :=
  inv_pos.mpr (Real.logMean_pos (inv_pos.mpr hL) (inv_pos.mpr hR))

theorem invLogThetaMean_mul_twoPointJump_inv {θL θR : ℝ} (hL : 0 < θL) (hR : 0 < θR) :
    invLogThetaMean θL θR * twoPointJump θL⁻¹ θR⁻¹ =
      -twoPointJump (Real.log θL) (Real.log θR) := by
  rw [invLogThetaMean_apply, Real.logMean_comm, twoPointJump_apply, twoPointJump_apply,
    Real.inv_logMean_inv_mul_sub_inv hR hL]

/-- Upwind scalar density flux `({{ρ}} - (⟦ρ⟧ / 2) * sign(vNum)) * vNum`. -/
noncomputable def upwindDensityFlux (ρL ρR vNum : ℝ) : ℝ :=
  (twoPointMean ρL ρR - (twoPointJump ρL ρR / 2) * Real.sign vNum) * vNum

theorem upwindDensityFlux_def : upwindDensityFlux = fun ρL ρR vNum ↦
    (twoPointMean ρL ρR - (twoPointJump ρL ρR / 2) * Real.sign vNum) * vNum := by rfl
@[simp, grind =] theorem upwindDensityFlux_apply (ρL ρR vNum : ℝ) :
    upwindDensityFlux ρL ρR vNum =
      (twoPointMean ρL ρR - (twoPointJump ρL ρR / 2) * Real.sign vNum) * vNum := by rfl

theorem upwindDensityFlux_self (ρ vNum : ℝ) : upwindDensityFlux ρ ρ vNum = ρ * vNum := by
  simp only [upwindDensityFlux_apply, twoPointMean_apply, twoPointJump_apply]; ring

theorem upwindDensityFlux_zero (ρL ρR : ℝ) : upwindDensityFlux ρL ρR 0 = 0 := by simp

theorem upwindDensityFlux_eq_max_min (ρL ρR vNum : ℝ) :
    upwindDensityFlux ρL ρR vNum = max vNum 0 * ρL + min vNum 0 * ρR := by
  rw [upwindDensityFlux_apply, twoPointMean_apply, twoPointJump_apply]
  rcases lt_trichotomy vNum 0 with hneg | rfl | hpos
  · rw [Real.sign_of_neg hneg, max_eq_right hneg.le, min_eq_left hneg.le]; ring
  · simp
  · rw [Real.sign_of_pos hpos, max_eq_left hpos.le, min_eq_right hpos.le]; ring

theorem upwindDensityFlux_sign {ρL ρR : ℝ} (hL : 0 < ρL) (hR : 0 < ρR) (vNum : ℝ) :
    Real.sign (upwindDensityFlux ρL ρR vNum) = Real.sign vNum := by
  rw [upwindDensityFlux_eq_max_min]
  rcases lt_trichotomy vNum 0 with hneg | rfl | hpos
  · rw [max_eq_right hneg.le, min_eq_left hneg.le, zero_mul, zero_add,
      Real.sign_of_neg (mul_neg_of_neg_of_pos hneg hR), Real.sign_of_neg hneg]
  · simp
  · rw [max_eq_left hpos.le, min_eq_right hpos.le, zero_mul, add_zero,
      Real.sign_of_pos (mul_pos hpos hL), Real.sign_of_pos hpos]

theorem upwindDensityFlux_swap (ρL ρR vNum : ℝ) :
    upwindDensityFlux ρR ρL (-vNum) = -upwindDensityFlux ρL ρR vNum := by
  simp only [upwindDensityFlux_apply, twoPointMean_apply, twoPointJump_apply, Real.sign_neg]; ring

/-- Bounded entropy-stable interface potential-temperature value
`1 / {{1 / θ}}_log - (min(θL, θR) / (2 * {{θ}})) * ⟦θ⟧ * sign(fRho)`. -/
noncomputable def esThetaFluxVal (θL θR fRho : ℝ) : ℝ :=
  invLogThetaMean θL θR - (min θL θR / (2 * twoPointMean θL θR)) * twoPointJump θL θR *
    Real.sign fRho

theorem esThetaFluxVal_def : esThetaFluxVal = fun θL θR fRho ↦
    invLogThetaMean θL θR - (min θL θR / (2 * twoPointMean θL θR)) * twoPointJump θL θR *
      Real.sign fRho := by rfl
@[simp, grind =] theorem esThetaFluxVal_apply (θL θR fRho : ℝ) :
    esThetaFluxVal θL θR fRho =
      invLogThetaMean θL θR - (min θL θR / (2 * twoPointMean θL θR)) * twoPointJump θL θR *
        Real.sign fRho := by rfl

theorem esThetaFluxVal_self (θ fRho : ℝ) : esThetaFluxVal θ θ fRho = θ := by
  rw [esThetaFluxVal_apply, invLogThetaMean_self, twoPointJump_apply, sub_self]; ring

theorem esThetaFluxVal_swap (θL θR fRho : ℝ) :
    esThetaFluxVal θR θL (-fRho) = esThetaFluxVal θL θR fRho := by
  rw [esThetaFluxVal_apply, esThetaFluxVal_apply, invLogThetaMean_comm θR θL, min_comm θR θL,
    twoPointMean_comm θR θL, twoPointJump_swap θL θR, Real.sign_neg]
  ring

theorem esThetaFluxVal_upwindDensityFlux {ρL ρR : ℝ} (hL : 0 < ρL) (hR : 0 < ρR)
    (θL θR vNum : ℝ) :
    esThetaFluxVal θL θR (upwindDensityFlux ρL ρR vNum) = esThetaFluxVal θL θR vNum := by
  simp only [esThetaFluxVal_apply, upwindDensityFlux_sign hL hR]

/-- Unweighted entropy-stable potential-temperature value
`1 / {{1 / θ}}_log - (⟦θ⟧ / 2) * sign(fRho)`. -/
noncomputable def simpleEsThetaFluxVal (θL θR fRho : ℝ) : ℝ :=
  invLogThetaMean θL θR - (twoPointJump θL θR / 2) * Real.sign fRho

theorem simpleEsThetaFluxVal_def : simpleEsThetaFluxVal = fun θL θR fRho ↦
    invLogThetaMean θL θR - (twoPointJump θL θR / 2) * Real.sign fRho := by rfl
@[simp, grind =] theorem simpleEsThetaFluxVal_apply (θL θR fRho : ℝ) :
    simpleEsThetaFluxVal θL θR fRho =
      invLogThetaMean θL θR - (twoPointJump θL θR / 2) * Real.sign fRho := by rfl

theorem simpleEsThetaFluxVal_self (θ fRho : ℝ) : simpleEsThetaFluxVal θ θ fRho = θ := by
  rw [simpleEsThetaFluxVal_apply, invLogThetaMean_self, twoPointJump_apply, sub_self]; ring

/-- Density-weighted interface velocity `v_i^{num} = {{ρ * v_i}} / {{ρ}}`. -/
noncomputable def densityWeightedVel (i : Fin 2) (uL uR : Fin 5 → ℝ) : ℝ :=
  twoPointMean (uL 0 * dirVel2D i (uL 1) (uL 2)) (uR 0 * dirVel2D i (uR 1) (uR 2)) /
    twoPointMean (uL 0) (uR 0)

theorem densityWeightedVel_def : densityWeightedVel = fun i uL uR ↦
    twoPointMean (uL 0 * dirVel2D i (uL 1) (uL 2)) (uR 0 * dirVel2D i (uR 1) (uR 2)) /
      twoPointMean (uL 0) (uR 0) := by rfl
@[simp, grind =] theorem densityWeightedVel_apply (i : Fin 2) (uL uR : Fin 5 → ℝ) :
    densityWeightedVel i uL uR =
      twoPointMean (uL 0 * dirVel2D i (uL 1) (uL 2)) (uR 0 * dirVel2D i (uR 1) (uR 2)) /
        twoPointMean (uL 0) (uR 0) := by rfl

theorem densityWeightedVel_comm (i : Fin 2) (uL uR : Fin 5 → ℝ) :
    densityWeightedVel i uL uR = densityWeightedVel i uR uL := by
  rw [densityWeightedVel_apply, densityWeightedVel_apply, twoPointMean_comm (uL 0),
    twoPointMean_comm (uL 0 * _)]

theorem densityWeightedVel_self (i : Fin 2) {u : Fin 5 → ℝ} (hρ : u 0 ≠ 0) :
    densityWeightedVel i u u = dirVel2D i (u 1) (u 2) := by
  rw [densityWeightedVel_apply, twoPointMean_self, twoPointMean_self, mul_div_cancel_left₀ _ hρ]

/-- Total-energy-conservative (TEC) conservative flux family parameterized by `θNum`. -/
noncomputable def tecFlux (θNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (j : Fin 2)
    (uL uR : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let fRho := twoPointMean (uL 0 * dirVel2D j (uL 1) (uL 2)) (uR 0 * dirVel2D j (uR 1) (uR 2))
  let fK := twoPointMean (kineticEnergy2D (uL 1) (uL 2)) (kineticEnergy2D (uR 1) (uR 2))
  if j = 0 then ![fRho, fK, 0, fRho * θNum uL uR, 0] else ![fRho, 0, fK, fRho * θNum uL uR, 0]

theorem tecFlux_def (θNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (j : Fin 2) (uL uR : Fin 5 → ℝ) :
    tecFlux θNum j uL uR =
      let fRho := twoPointMean (uL 0 * dirVel2D j (uL 1) (uL 2)) (uR 0 * dirVel2D j (uR 1) (uR 2))
      let fK := twoPointMean (kineticEnergy2D (uL 1) (uL 2)) (kineticEnergy2D (uR 1) (uR 2))
      if j = 0 then ![fRho, fK, 0, fRho * θNum uL uR, 0]
      else ![fRho, 0, fK, fRho * θNum uL uR, 0] := by rfl

@[simp, grind =] theorem tecFlux_zero (θNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (j : Fin 2)
    (uL uR : Fin 5 → ℝ) : tecFlux θNum j uL uR 0 =
      twoPointMean (uL 0 * dirVel2D j (uL 1) (uL 2)) (uR 0 * dirVel2D j (uR 1) (uR 2)) := by
  fin_cases j <;> rfl
@[simp, grind =] theorem tecFlux_one (θNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (j : Fin 2)
    (uL uR : Fin 5 → ℝ) : tecFlux θNum j uL uR 1 =
      if j = 0 then twoPointMean (kineticEnergy2D (uL 1) (uL 2)) (kineticEnergy2D (uR 1) (uR 2))
      else 0 := by fin_cases j <;> rfl
@[simp, grind =] theorem tecFlux_two (θNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (j : Fin 2)
    (uL uR : Fin 5 → ℝ) : tecFlux θNum j uL uR 2 =
      if j = 0 then 0
      else twoPointMean (kineticEnergy2D (uL 1) (uL 2)) (kineticEnergy2D (uR 1) (uR 2)) := by
  fin_cases j <;> rfl
@[simp, grind =] theorem tecFlux_three (θNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (j : Fin 2)
    (uL uR : Fin 5 → ℝ) : tecFlux θNum j uL uR 3 =
      twoPointMean (uL 0 * dirVel2D j (uL 1) (uL 2)) (uR 0 * dirVel2D j (uR 1) (uR 2)) *
        θNum uL uR := by fin_cases j <;> rfl
@[simp, grind =] theorem tecFlux_four (θNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (j : Fin 2)
    (uL uR : Fin 5 → ℝ) : tecFlux θNum j uL uR 4 = 0 := by fin_cases j <;> rfl

/-- Total-energy-conservative (TEC) nonconservative matrix family parameterized by `θNum`. -/
noncomputable def tecNonconsMat (cp : ℝ) (θNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (j : Fin 2)
    (uL uR : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 3) ℝ :=
  viNonconsMatFrom cp j (densityWeightedVel 0 uL uR) (densityWeightedVel 1 uL uR) (θNum uL uR)

theorem tecNonconsMat_def : tecNonconsMat = fun cp θNum j uL uR ↦
    viNonconsMatFrom cp j (densityWeightedVel 0 uL uR) (densityWeightedVel 1 uL uR)
      (θNum uL uR) := by rfl
@[simp, grind =] theorem tecNonconsMat_apply (cp : ℝ) (θNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (j : Fin 2) (uL uR : Fin 5 → ℝ) : tecNonconsMat cp θNum j uL uR =
      viNonconsMatFrom cp j (densityWeightedVel 0 uL uR) (densityWeightedVel 1 uL uR)
        (θNum uL uR) := by rfl

/-- Entropy-conservative potential-temperature interface mean `1 / {{1 / θ}}_log` on states. -/
noncomputable def etecThetaFlux (uL uR : Fin 5 → ℝ) : ℝ :=
  invLogThetaMean (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3))

theorem etecThetaFlux_def : etecThetaFlux = fun uL uR ↦
    invLogThetaMean (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3)) := by rfl
@[simp, grind =] theorem etecThetaFlux_apply (uL uR : Fin 5 → ℝ) : etecThetaFlux uL uR =
    invLogThetaMean (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3)) := by rfl
theorem etecThetaFlux_comm (uL uR : Fin 5 → ℝ) : etecThetaFlux uL uR = etecThetaFlux uR uL :=
  invLogThetaMean_comm _ _
theorem etecThetaFlux_self (u : Fin 5 → ℝ) : etecThetaFlux u u = potentialTemp (u 0) (u 3) :=
  invLogThetaMean_self _

/-- Volume numerical flux that is simultaneously TEC, EC, and well-balanced. -/
noncomputable def etecFlux (j : Fin 2) (uL uR : Fin 5 → ℝ) : Fin 5 → ℝ :=
  tecFlux etecThetaFlux j uL uR

theorem etecFlux_def : etecFlux = fun j uL uR ↦ tecFlux etecThetaFlux j uL uR := by rfl
@[simp, grind =] theorem etecFlux_apply (j : Fin 2) (uL uR : Fin 5 → ℝ) :
    etecFlux j uL uR = tecFlux etecThetaFlux j uL uR := by rfl

/-- Nonconservative matrix paired with `etecFlux` and `esWbFlux`. -/
noncomputable def etecNonconsMat (cp : ℝ) (j : Fin 2) (uL uR : Fin 5 → ℝ) :
    Matrix (Fin 5) (Fin 3) ℝ := tecNonconsMat cp etecThetaFlux j uL uR

theorem etecNonconsMat_def :
    etecNonconsMat = fun cp j uL uR ↦ tecNonconsMat cp etecThetaFlux j uL uR := by rfl
@[simp, grind =] theorem etecNonconsMat_apply (cp : ℝ) (j : Fin 2) (uL uR : Fin 5 → ℝ) :
    etecNonconsMat cp j uL uR = tecNonconsMat cp etecThetaFlux j uL uR := by rfl

/-- Acoustic-hydrostatic interface velocity `V^{num,j}` for the vector-invariant ES+WB flux. -/
noncomputable def esWbInterfaceVel (cp cv p0 : ℝ) (j : Fin 2) (uL uR : Fin 5 → ℝ) : ℝ :=
  let cMean := twoPointMean (soundSpeed cp cv p0 (uL 0) (uL 3))
    (soundSpeed cp cv p0 (uR 0) (uR 3))
  twoPointMean (dirVel2D j (uL 1) (uL 2)) (dirVel2D j (uR 1) (uR 2)) -
    cp * etecThetaFlux uL uR *
      (twoPointJump (exnerPressure cp cv p0 (uL 3)) (exnerPressure cp cv p0 (uR 3)) /
        (2 * cMean)) -
    twoPointJump (uL 4) (uR 4) / (2 * cMean)

theorem esWbInterfaceVel_def : esWbInterfaceVel = fun cp cv p0 j uL uR ↦
    let cMean := twoPointMean (soundSpeed cp cv p0 (uL 0) (uL 3))
      (soundSpeed cp cv p0 (uR 0) (uR 3))
    twoPointMean (dirVel2D j (uL 1) (uL 2)) (dirVel2D j (uR 1) (uR 2)) -
      cp * etecThetaFlux uL uR *
        (twoPointJump (exnerPressure cp cv p0 (uL 3)) (exnerPressure cp cv p0 (uR 3)) /
          (2 * cMean)) -
      twoPointJump (uL 4) (uR 4) / (2 * cMean) := by rfl

@[simp, grind =] theorem esWbInterfaceVel_apply (cp cv p0 : ℝ) (j : Fin 2) (uL uR : Fin 5 → ℝ) :
    esWbInterfaceVel cp cv p0 j uL uR =
      let cMean := twoPointMean (soundSpeed cp cv p0 (uL 0) (uL 3))
        (soundSpeed cp cv p0 (uR 0) (uR 3))
      twoPointMean (dirVel2D j (uL 1) (uL 2)) (dirVel2D j (uR 1) (uR 2)) -
        cp * etecThetaFlux uL uR *
          (twoPointJump (exnerPressure cp cv p0 (uL 3)) (exnerPressure cp cv p0 (uR 3)) /
            (2 * cMean)) -
        twoPointJump (uL 4) (uR 4) / (2 * cMean) := by rfl

theorem esWbInterfaceVel_self (cp cv p0 : ℝ) (j : Fin 2) (u : Fin 5 → ℝ) :
    esWbInterfaceVel cp cv p0 j u u = dirVel2D j (u 1) (u 2) := by
  simp only [esWbInterfaceVel_apply, twoPointJump_apply, sub_self, zero_div, mul_zero, sub_zero,
    twoPointMean_self]

/-- Entropy-stable and well-balanced Cartesian surface flux for the vector-invariant system. -/
noncomputable def esWbFlux (cp cv p0 : ℝ) (j : Fin 2) (uL uR : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let vInt := esWbInterfaceVel cp cv p0 j uL uR
  let fRho := upwindDensityFlux (uL 0) (uR 0) vInt
  let cMean := twoPointMean (soundSpeed cp cv p0 (uL 0) (uL 3))
    (soundSpeed cp cv p0 (uR 0) (uR 3))
  let ρMean := twoPointMean (uL 0) (uR 0)
  let KMean := twoPointMean (kineticEnergy2D (uL 1) (uL 2)) (kineticEnergy2D (uR 1) (uR 2))
  let vjMean := twoPointMean (dirVel2D j (uL 1) (uL 2)) (dirVel2D j (uR 1) (uR 2))
  let jumpMom1 := twoPointJump (uL 0 * uL 1) (uR 0 * uR 1)
  let jumpMom3 := twoPointJump (uL 0 * uL 2) (uR 0 * uR 2)
  let fTheta := fRho *
    esThetaFluxVal (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3)) vInt
  if j = 0 then
    ![fRho, KMean - cMean / (2 * ρMean) * jumpMom1 - |vjMean| / (2 * ρMean) * jumpMom1,
      -(|vjMean| / (2 * ρMean) * jumpMom3), fTheta, 0]
  else
    ![fRho, -(|vjMean| / (2 * ρMean) * jumpMom1),
      KMean - cMean / (2 * ρMean) * jumpMom3 - |vjMean| / (2 * ρMean) * jumpMom3, fTheta, 0]

theorem esWbFlux_def (cp cv p0 : ℝ) (j : Fin 2) (uL uR : Fin 5 → ℝ) :
    esWbFlux cp cv p0 j uL uR =
      let vInt := esWbInterfaceVel cp cv p0 j uL uR
      let fRho := upwindDensityFlux (uL 0) (uR 0) vInt
      let cMean := twoPointMean (soundSpeed cp cv p0 (uL 0) (uL 3))
        (soundSpeed cp cv p0 (uR 0) (uR 3))
      let ρMean := twoPointMean (uL 0) (uR 0)
      let KMean := twoPointMean (kineticEnergy2D (uL 1) (uL 2)) (kineticEnergy2D (uR 1) (uR 2))
      let vjMean := twoPointMean (dirVel2D j (uL 1) (uL 2)) (dirVel2D j (uR 1) (uR 2))
      let jumpMom1 := twoPointJump (uL 0 * uL 1) (uR 0 * uR 1)
      let jumpMom3 := twoPointJump (uL 0 * uL 2) (uR 0 * uR 2)
      let fTheta := fRho *
        esThetaFluxVal (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3)) vInt
      if j = 0 then
        ![fRho, KMean - cMean / (2 * ρMean) * jumpMom1 - |vjMean| / (2 * ρMean) * jumpMom1,
          -(|vjMean| / (2 * ρMean) * jumpMom3), fTheta, 0]
      else
        ![fRho, -(|vjMean| / (2 * ρMean) * jumpMom1),
          KMean - cMean / (2 * ρMean) * jumpMom3 - |vjMean| / (2 * ρMean) * jumpMom3,
          fTheta, 0] := by rfl

@[simp, grind =] theorem esWbFlux_zero (cp cv p0 : ℝ) (j : Fin 2) (uL uR : Fin 5 → ℝ) :
    esWbFlux cp cv p0 j uL uR 0 =
      upwindDensityFlux (uL 0) (uR 0) (esWbInterfaceVel cp cv p0 j uL uR) := by
  fin_cases j <;> rfl
@[simp, grind =] theorem esWbFlux_one (cp cv p0 : ℝ) (j : Fin 2) (uL uR : Fin 5 → ℝ) :
    esWbFlux cp cv p0 j uL uR 1 =
      let cMean := twoPointMean (soundSpeed cp cv p0 (uL 0) (uL 3))
        (soundSpeed cp cv p0 (uR 0) (uR 3))
      let ρMean := twoPointMean (uL 0) (uR 0)
      let vjMean := twoPointMean (dirVel2D j (uL 1) (uL 2)) (dirVel2D j (uR 1) (uR 2))
      let jumpMom1 := twoPointJump (uL 0 * uL 1) (uR 0 * uR 1)
      if j = 0 then
        twoPointMean (kineticEnergy2D (uL 1) (uL 2)) (kineticEnergy2D (uR 1) (uR 2)) -
          cMean / (2 * ρMean) * jumpMom1 - |vjMean| / (2 * ρMean) * jumpMom1
      else -(|vjMean| / (2 * ρMean) * jumpMom1) := by fin_cases j <;> rfl
@[simp, grind =] theorem esWbFlux_two (cp cv p0 : ℝ) (j : Fin 2) (uL uR : Fin 5 → ℝ) :
    esWbFlux cp cv p0 j uL uR 2 =
      let cMean := twoPointMean (soundSpeed cp cv p0 (uL 0) (uL 3))
        (soundSpeed cp cv p0 (uR 0) (uR 3))
      let ρMean := twoPointMean (uL 0) (uR 0)
      let vjMean := twoPointMean (dirVel2D j (uL 1) (uL 2)) (dirVel2D j (uR 1) (uR 2))
      let jumpMom3 := twoPointJump (uL 0 * uL 2) (uR 0 * uR 2)
      if j = 0 then -(|vjMean| / (2 * ρMean) * jumpMom3)
      else
        twoPointMean (kineticEnergy2D (uL 1) (uL 2)) (kineticEnergy2D (uR 1) (uR 2)) -
          cMean / (2 * ρMean) * jumpMom3 - |vjMean| / (2 * ρMean) * jumpMom3 := by
  fin_cases j <;> rfl
@[simp, grind =] theorem esWbFlux_three (cp cv p0 : ℝ) (j : Fin 2) (uL uR : Fin 5 → ℝ) :
    esWbFlux cp cv p0 j uL uR 3 =
      let vInt := esWbInterfaceVel cp cv p0 j uL uR
      upwindDensityFlux (uL 0) (uR 0) vInt *
        esThetaFluxVal (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3)) vInt := by
  fin_cases j <;> rfl
@[simp, grind =] theorem esWbFlux_four (cp cv p0 : ℝ) (j : Fin 2) (uL uR : Fin 5 → ℝ) :
    esWbFlux cp cv p0 j uL uR 4 = 0 := by fin_cases j <;> rfl

/-- Interface velocity `V^{num,j}` for the conservative-form Euler ES+WB Riemann solver. -/
noncomputable def esWbConsInterfaceVel (cp cv p0 : ℝ) (ρMean : ℝ → ℝ → ℝ) (j : Fin 2)
    (qL qR : Fin 5 → ℝ) : ℝ :=
  let cMean := twoPointMean (soundSpeed cp cv p0 (qL 0) (qL 3))
    (soundSpeed cp cv p0 (qR 0) (qR 3))
  twoPointMean (dirVel2D j (qL 1 / qL 0) (qL 2 / qL 0))
      (dirVel2D j (qR 1 / qR 0) (qR 2 / qR 0)) -
    (twoPointJump (pressure cp cv p0 (qL 3)) (pressure cp cv p0 (qR 3)) / (2 * cMean)) *
      (ρMean (qL 0) (qR 0))⁻¹ -
    twoPointJump (qL 4) (qR 4) / (2 * cMean)

theorem esWbConsInterfaceVel_def : esWbConsInterfaceVel = fun cp cv p0 ρMean j qL qR ↦
    let cMean := twoPointMean (soundSpeed cp cv p0 (qL 0) (qL 3))
      (soundSpeed cp cv p0 (qR 0) (qR 3))
    twoPointMean (dirVel2D j (qL 1 / qL 0) (qL 2 / qL 0))
        (dirVel2D j (qR 1 / qR 0) (qR 2 / qR 0)) -
      (twoPointJump (pressure cp cv p0 (qL 3)) (pressure cp cv p0 (qR 3)) / (2 * cMean)) *
        (ρMean (qL 0) (qR 0))⁻¹ -
      twoPointJump (qL 4) (qR 4) / (2 * cMean) := by rfl

@[simp, grind =] theorem esWbConsInterfaceVel_apply (cp cv p0 : ℝ) (ρMean : ℝ → ℝ → ℝ) (j : Fin 2)
    (qL qR : Fin 5 → ℝ) : esWbConsInterfaceVel cp cv p0 ρMean j qL qR =
      let cMean := twoPointMean (soundSpeed cp cv p0 (qL 0) (qL 3))
        (soundSpeed cp cv p0 (qR 0) (qR 3))
      twoPointMean (dirVel2D j (qL 1 / qL 0) (qL 2 / qL 0))
          (dirVel2D j (qR 1 / qR 0) (qR 2 / qR 0)) -
        (twoPointJump (pressure cp cv p0 (qL 3)) (pressure cp cv p0 (qR 3)) / (2 * cMean)) *
          (ρMean (qL 0) (qR 0))⁻¹ -
        twoPointJump (qL 4) (qR 4) / (2 * cMean) := by rfl

/-- Interface pressure `P^{num,j} = {{p}} - (1 / 2) * {{c}} * {{ρ}} * ⟦v_j⟧` for conservative
Euler. -/
noncomputable def esWbConsPressure (cp cv p0 : ℝ) (j : Fin 2) (qL qR : Fin 5 → ℝ) : ℝ :=
  twoPointMean (pressure cp cv p0 (qL 3)) (pressure cp cv p0 (qR 3)) -
    (1 / 2 : ℝ) *
      twoPointMean (soundSpeed cp cv p0 (qL 0) (qL 3)) (soundSpeed cp cv p0 (qR 0) (qR 3)) *
      twoPointMean (qL 0) (qR 0) *
      twoPointJump (dirVel2D j (qL 1 / qL 0) (qL 2 / qL 0))
        (dirVel2D j (qR 1 / qR 0) (qR 2 / qR 0))

theorem esWbConsPressure_def : esWbConsPressure = fun cp cv p0 j qL qR ↦
    twoPointMean (pressure cp cv p0 (qL 3)) (pressure cp cv p0 (qR 3)) -
      (1 / 2 : ℝ) *
        twoPointMean (soundSpeed cp cv p0 (qL 0) (qL 3)) (soundSpeed cp cv p0 (qR 0) (qR 3)) *
        twoPointMean (qL 0) (qR 0) *
        twoPointJump (dirVel2D j (qL 1 / qL 0) (qL 2 / qL 0))
          (dirVel2D j (qR 1 / qR 0) (qR 2 / qR 0)) := by rfl

@[simp, grind =] theorem esWbConsPressure_apply (cp cv p0 : ℝ) (j : Fin 2) (qL qR : Fin 5 → ℝ) :
    esWbConsPressure cp cv p0 j qL qR =
      twoPointMean (pressure cp cv p0 (qL 3)) (pressure cp cv p0 (qR 3)) -
        (1 / 2 : ℝ) *
          twoPointMean (soundSpeed cp cv p0 (qL 0) (qL 3)) (soundSpeed cp cv p0 (qR 0) (qR 3)) *
          twoPointMean (qL 0) (qR 0) *
          twoPointJump (dirVel2D j (qL 1 / qL 0) (qL 2 / qL 0))
            (dirVel2D j (qR 1 / qR 0) (qR 2 / qR 0)) := by rfl

/-- Entropy-stable and well-balanced numerical flux for conservative Euler equations. -/
noncomputable def esWbConsFlux (cp cv p0 : ℝ) (ρMean : ℝ → ℝ → ℝ) (j : Fin 2)
    (qL qR : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let vInt := esWbConsInterfaceVel cp cv p0 ρMean j qL qR
  let fRho := upwindDensityFlux (qL 0) (qR 0) vInt
  let pNum := esWbConsPressure cp cv p0 j qL qR
  let fMom1 := upwindDensityFlux (qL 1) (qR 1) vInt
  let fMom3 := upwindDensityFlux (qL 2) (qR 2) vInt
  let fTheta := fRho *
    esThetaFluxVal (potentialTemp (qL 0) (qL 3)) (potentialTemp (qR 0) (qR 3)) vInt
  if j = 0 then ![fRho, fMom1 + pNum, fMom3, fTheta, 0]
  else ![fRho, fMom1, fMom3 + pNum, fTheta, 0]

theorem esWbConsFlux_def (cp cv p0 : ℝ) (ρMean : ℝ → ℝ → ℝ) (j : Fin 2) (qL qR : Fin 5 → ℝ) :
    esWbConsFlux cp cv p0 ρMean j qL qR =
      let vInt := esWbConsInterfaceVel cp cv p0 ρMean j qL qR
      let fRho := upwindDensityFlux (qL 0) (qR 0) vInt
      let pNum := esWbConsPressure cp cv p0 j qL qR
      let fMom1 := upwindDensityFlux (qL 1) (qR 1) vInt
      let fMom3 := upwindDensityFlux (qL 2) (qR 2) vInt
      let fTheta := fRho *
        esThetaFluxVal (potentialTemp (qL 0) (qL 3)) (potentialTemp (qR 0) (qR 3)) vInt
      if j = 0 then ![fRho, fMom1 + pNum, fMom3, fTheta, 0]
      else ![fRho, fMom1, fMom3 + pNum, fTheta, 0] := by rfl

@[simp, grind =] theorem esWbConsFlux_zero (cp cv p0 : ℝ) (ρMean : ℝ → ℝ → ℝ) (j : Fin 2)
    (qL qR : Fin 5 → ℝ) : esWbConsFlux cp cv p0 ρMean j qL qR 0 =
      upwindDensityFlux (qL 0) (qR 0) (esWbConsInterfaceVel cp cv p0 ρMean j qL qR) := by
  fin_cases j <;> rfl
@[simp, grind =] theorem esWbConsFlux_one (cp cv p0 : ℝ) (ρMean : ℝ → ℝ → ℝ) (j : Fin 2)
    (qL qR : Fin 5 → ℝ) : esWbConsFlux cp cv p0 ρMean j qL qR 1 =
      let vInt := esWbConsInterfaceVel cp cv p0 ρMean j qL qR
      if j = 0 then upwindDensityFlux (qL 1) (qR 1) vInt + esWbConsPressure cp cv p0 j qL qR
      else upwindDensityFlux (qL 1) (qR 1) vInt := by fin_cases j <;> rfl
@[simp, grind =] theorem esWbConsFlux_two (cp cv p0 : ℝ) (ρMean : ℝ → ℝ → ℝ) (j : Fin 2)
    (qL qR : Fin 5 → ℝ) : esWbConsFlux cp cv p0 ρMean j qL qR 2 =
      let vInt := esWbConsInterfaceVel cp cv p0 ρMean j qL qR
      if j = 0 then upwindDensityFlux (qL 2) (qR 2) vInt
      else upwindDensityFlux (qL 2) (qR 2) vInt + esWbConsPressure cp cv p0 j qL qR := by
  fin_cases j <;> rfl
@[simp, grind =] theorem esWbConsFlux_three (cp cv p0 : ℝ) (ρMean : ℝ → ℝ → ℝ) (j : Fin 2)
    (qL qR : Fin 5 → ℝ) : esWbConsFlux cp cv p0 ρMean j qL qR 3 =
      let vInt := esWbConsInterfaceVel cp cv p0 ρMean j qL qR
      upwindDensityFlux (qL 0) (qR 0) vInt *
        esThetaFluxVal (potentialTemp (qL 0) (qL 3)) (potentialTemp (qR 0) (qR 3)) vInt := by
  fin_cases j <;> rfl
@[simp, grind =] theorem esWbConsFlux_four (cp cv p0 : ℝ) (ρMean : ℝ → ℝ → ℝ) (j : Fin 2)
    (qL qR : Fin 5 → ℝ) : esWbConsFlux cp cv p0 ρMean j qL qR 4 = 0 := by fin_cases j <;> rfl

/-- Euclidean norm `‖n‖ = √(n₀² + n₁²)` of a 2D normal vector `n : Fin 2 → ℝ`. -/
noncomputable def vecNorm2D (n : Fin 2 → ℝ) : ℝ := Real.sqrt (n 0 ^ 2 + n 1 ^ 2)

theorem vecNorm2D_def : vecNorm2D = fun n ↦ Real.sqrt (n 0 ^ 2 + n 1 ^ 2) := by rfl
@[simp, grind =] theorem vecNorm2D_apply (n : Fin 2 → ℝ) :
    vecNorm2D n = Real.sqrt (n 0 ^ 2 + n 1 ^ 2) := by rfl
theorem vecNorm2D_nonneg (n : Fin 2 → ℝ) : 0 ≤ vecNorm2D n := by
  rw [vecNorm2D_apply]; exact Real.sqrt_nonneg _
theorem vecNorm2D_neg (n : Fin 2 → ℝ) : vecNorm2D (-n) = vecNorm2D n := by simp [vecNorm2D_apply]

theorem vecNorm2D_pos_of_ne_zero {n : Fin 2 → ℝ} (hn : n ≠ 0) : 0 < vecNorm2D n := by
  rw [vecNorm2D_apply, Real.sqrt_pos]
  by_contra hle
  have h0 : n 0 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
  have h1 : n 1 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
  apply hn
  ext i
  fin_cases i <;> simp [h0, h1]

/-- General-normal interface velocity `V^{num}` in direction `n : Fin 2 → ℝ`. -/
noncomputable def esNormalInterfaceVel (cp cv p0 : ℝ) (uL uR : Fin 5 → ℝ) (n : Fin 2 → ℝ) : ℝ :=
  let cMean := twoPointMean (soundSpeed cp cv p0 (uL 0) (uL 3))
    (soundSpeed cp cv p0 (uR 0) (uR 3))
  (twoPointMean (uL 1) (uR 1) * n 0 + twoPointMean (uL 2) (uR 2) * n 1) -
    vecNorm2D n *
      (cp * etecThetaFlux uL uR *
        (twoPointJump (exnerPressure cp cv p0 (uL 3)) (exnerPressure cp cv p0 (uR 3)) /
          (2 * cMean)) +
        twoPointJump (uL 4) (uR 4) / (2 * cMean))

theorem esNormalInterfaceVel_def : esNormalInterfaceVel = fun cp cv p0 uL uR n ↦
    let cMean := twoPointMean (soundSpeed cp cv p0 (uL 0) (uL 3))
      (soundSpeed cp cv p0 (uR 0) (uR 3))
    (twoPointMean (uL 1) (uR 1) * n 0 + twoPointMean (uL 2) (uR 2) * n 1) -
      vecNorm2D n *
        (cp * etecThetaFlux uL uR *
          (twoPointJump (exnerPressure cp cv p0 (uL 3)) (exnerPressure cp cv p0 (uR 3)) /
            (2 * cMean)) +
          twoPointJump (uL 4) (uR 4) / (2 * cMean)) := by rfl

@[simp, grind =] theorem esNormalInterfaceVel_apply (cp cv p0 : ℝ) (uL uR : Fin 5 → ℝ)
    (n : Fin 2 → ℝ) : esNormalInterfaceVel cp cv p0 uL uR n =
      let cMean := twoPointMean (soundSpeed cp cv p0 (uL 0) (uL 3))
        (soundSpeed cp cv p0 (uR 0) (uR 3))
      (twoPointMean (uL 1) (uR 1) * n 0 + twoPointMean (uL 2) (uR 2) * n 1) -
        vecNorm2D n *
          (cp * etecThetaFlux uL uR *
            (twoPointJump (exnerPressure cp cv p0 (uL 3)) (exnerPressure cp cv p0 (uR 3)) /
              (2 * cMean)) +
            twoPointJump (uL 4) (uR 4) / (2 * cMean)) := by rfl

theorem esNormalInterfaceVel_swap_neg (cp cv p0 : ℝ) (uL uR : Fin 5 → ℝ) (n : Fin 2 → ℝ) :
    esNormalInterfaceVel cp cv p0 uR uL (-n) = -esNormalInterfaceVel cp cv p0 uL uR n := by
  have hc : twoPointMean (soundSpeed cp cv p0 (uR 0) (uR 3))
      (soundSpeed cp cv p0 (uL 0) (uL 3)) =
    twoPointMean (soundSpeed cp cv p0 (uL 0) (uL 3))
      (soundSpeed cp cv p0 (uR 0) (uR 3)) := twoPointMean_comm _ _
  have hθ : etecThetaFlux uR uL = etecThetaFlux uL uR := etecThetaFlux_comm _ _
  simp only [esNormalInterfaceVel_apply, vecNorm2D_neg, hc, hθ, Pi.neg_apply,
    twoPointMean_comm (uR 1), twoPointMean_comm (uR 2),
    twoPointJump_swap (exnerPressure cp cv p0 (uL 3)), twoPointJump_swap (uL 4)]
  ring

/-- General-normal entropy-stable surface flux `f^{num}(uL, uR, n)` for curvilinear meshes. -/
noncomputable def esNormalFlux (cp cv p0 : ℝ) (uL uR : Fin 5 → ℝ) (n : Fin 2 → ℝ) : Fin 5 → ℝ :=
  let vInt := esNormalInterfaceVel cp cv p0 uL uR n
  let fRho := upwindDensityFlux (uL 0) (uR 0) vInt
  let KMean := twoPointMean (kineticEnergy2D (uL 1) (uL 2)) (kineticEnergy2D (uR 1) (uR 2))
  let cMean := twoPointMean (soundSpeed cp cv p0 (uL 0) (uL 3))
    (soundSpeed cp cv p0 (uR 0) (uR 3))
  let ρMean := twoPointMean (uL 0) (uR 0)
  let jumpMom1 := twoPointJump (uL 0 * uL 1) (uR 0 * uR 1)
  let jumpMom3 := twoPointJump (uL 0 * uL 2) (uR 0 * uR 2)
  let jumpMomDotN := jumpMom1 * n 0 + jumpMom3 * n 1
  let meanVDotN := twoPointMean (uL 1) (uR 1) * n 0 + twoPointMean (uL 2) (uR 2) * n 1
  ![fRho,
    KMean * n 0 - (cMean / (2 * ρMean)) * jumpMomDotN * (n 0 / vecNorm2D n) -
      (|meanVDotN| / (2 * ρMean)) * jumpMom1,
    KMean * n 1 - (cMean / (2 * ρMean)) * jumpMomDotN * (n 1 / vecNorm2D n) -
      (|meanVDotN| / (2 * ρMean)) * jumpMom3,
    fRho * esThetaFluxVal (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3)) vInt,
    0]

theorem esNormalFlux_def (cp cv p0 : ℝ) (uL uR : Fin 5 → ℝ) (n : Fin 2 → ℝ) :
    esNormalFlux cp cv p0 uL uR n =
      let vInt := esNormalInterfaceVel cp cv p0 uL uR n
      let fRho := upwindDensityFlux (uL 0) (uR 0) vInt
      let KMean := twoPointMean (kineticEnergy2D (uL 1) (uL 2)) (kineticEnergy2D (uR 1) (uR 2))
      let cMean := twoPointMean (soundSpeed cp cv p0 (uL 0) (uL 3))
        (soundSpeed cp cv p0 (uR 0) (uR 3))
      let ρMean := twoPointMean (uL 0) (uR 0)
      let jumpMom1 := twoPointJump (uL 0 * uL 1) (uR 0 * uR 1)
      let jumpMom3 := twoPointJump (uL 0 * uL 2) (uR 0 * uR 2)
      let jumpMomDotN := jumpMom1 * n 0 + jumpMom3 * n 1
      let meanVDotN := twoPointMean (uL 1) (uR 1) * n 0 + twoPointMean (uL 2) (uR 2) * n 1
      ![fRho,
        KMean * n 0 - (cMean / (2 * ρMean)) * jumpMomDotN * (n 0 / vecNorm2D n) -
          (|meanVDotN| / (2 * ρMean)) * jumpMom1,
        KMean * n 1 - (cMean / (2 * ρMean)) * jumpMomDotN * (n 1 / vecNorm2D n) -
          (|meanVDotN| / (2 * ρMean)) * jumpMom3,
        fRho * esThetaFluxVal (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3)) vInt,
        0] := by rfl

@[simp, grind =] theorem esNormalFlux_zero (cp cv p0 : ℝ) (uL uR : Fin 5 → ℝ) (n : Fin 2 → ℝ) :
    esNormalFlux cp cv p0 uL uR n 0 =
      upwindDensityFlux (uL 0) (uR 0) (esNormalInterfaceVel cp cv p0 uL uR n) := by rfl
@[simp, grind =] theorem esNormalFlux_one (cp cv p0 : ℝ) (uL uR : Fin 5 → ℝ) (n : Fin 2 → ℝ) :
    esNormalFlux cp cv p0 uL uR n 1 =
      let KMean := twoPointMean (kineticEnergy2D (uL 1) (uL 2)) (kineticEnergy2D (uR 1) (uR 2))
      let cMean := twoPointMean (soundSpeed cp cv p0 (uL 0) (uL 3))
        (soundSpeed cp cv p0 (uR 0) (uR 3))
      let ρMean := twoPointMean (uL 0) (uR 0)
      let jumpMom1 := twoPointJump (uL 0 * uL 1) (uR 0 * uR 1)
      let jumpMomDotN := jumpMom1 * n 0 + twoPointJump (uL 0 * uL 2) (uR 0 * uR 2) * n 1
      let meanVDotN := twoPointMean (uL 1) (uR 1) * n 0 + twoPointMean (uL 2) (uR 2) * n 1
      KMean * n 0 - (cMean / (2 * ρMean)) * jumpMomDotN * (n 0 / vecNorm2D n) -
        (|meanVDotN| / (2 * ρMean)) * jumpMom1 := by rfl
@[simp, grind =] theorem esNormalFlux_two (cp cv p0 : ℝ) (uL uR : Fin 5 → ℝ) (n : Fin 2 → ℝ) :
    esNormalFlux cp cv p0 uL uR n 2 =
      let KMean := twoPointMean (kineticEnergy2D (uL 1) (uL 2)) (kineticEnergy2D (uR 1) (uR 2))
      let cMean := twoPointMean (soundSpeed cp cv p0 (uL 0) (uL 3))
        (soundSpeed cp cv p0 (uR 0) (uR 3))
      let ρMean := twoPointMean (uL 0) (uR 0)
      let jumpMom3 := twoPointJump (uL 0 * uL 2) (uR 0 * uR 2)
      let jumpMomDotN := twoPointJump (uL 0 * uL 1) (uR 0 * uR 1) * n 0 + jumpMom3 * n 1
      let meanVDotN := twoPointMean (uL 1) (uR 1) * n 0 + twoPointMean (uL 2) (uR 2) * n 1
      KMean * n 1 - (cMean / (2 * ρMean)) * jumpMomDotN * (n 1 / vecNorm2D n) -
        (|meanVDotN| / (2 * ρMean)) * jumpMom3 := by rfl
@[simp, grind =] theorem esNormalFlux_three (cp cv p0 : ℝ) (uL uR : Fin 5 → ℝ) (n : Fin 2 → ℝ) :
    esNormalFlux cp cv p0 uL uR n 3 =
      let vInt := esNormalInterfaceVel cp cv p0 uL uR n
      upwindDensityFlux (uL 0) (uR 0) vInt *
        esThetaFluxVal (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3)) vInt := by rfl
@[simp, grind =] theorem esNormalFlux_four (cp cv p0 : ℝ) (uL uR : Fin 5 → ℝ) (n : Fin 2 → ℝ) :
    esNormalFlux cp cv p0 uL uR n 4 = 0 := by rfl

/-- Slip-wall reflected exterior state `(ρ, V - 2 * (V · ν̂) * ν̂, ρθ, φ)` with `ν̂ = n / ‖n‖`. -/
noncomputable def mirroredWallState (u : Fin 5 → ℝ) (n : Fin 2 → ℝ) : Fin 5 → ℝ :=
  let ν0 := n 0 / vecNorm2D n
  let ν1 := n 1 / vecNorm2D n
  let vDotNu := u 1 * ν0 + u 2 * ν1
  ![u 0, u 1 - 2 * vDotNu * ν0, u 2 - 2 * vDotNu * ν1, u 3, u 4]

theorem mirroredWallState_def (u : Fin 5 → ℝ) (n : Fin 2 → ℝ) :
    mirroredWallState u n =
      let ν0 := n 0 / vecNorm2D n
      let ν1 := n 1 / vecNorm2D n
      let vDotNu := u 1 * ν0 + u 2 * ν1
      ![u 0, u 1 - 2 * vDotNu * ν0, u 2 - 2 * vDotNu * ν1, u 3, u 4] := by rfl

@[simp, grind =] theorem mirroredWallState_zero (u : Fin 5 → ℝ) (n : Fin 2 → ℝ) :
    mirroredWallState u n 0 = u 0 := by rfl
@[simp, grind =] theorem mirroredWallState_one (u : Fin 5 → ℝ) (n : Fin 2 → ℝ) :
    mirroredWallState u n 1 =
      u 1 - 2 * (u 1 * (n 0 / vecNorm2D n) + u 2 * (n 1 / vecNorm2D n)) *
        (n 0 / vecNorm2D n) := by rfl
@[simp, grind =] theorem mirroredWallState_two (u : Fin 5 → ℝ) (n : Fin 2 → ℝ) :
    mirroredWallState u n 2 =
      u 2 - 2 * (u 1 * (n 0 / vecNorm2D n) + u 2 * (n 1 / vecNorm2D n)) *
        (n 1 / vecNorm2D n) := by rfl
@[simp, grind =] theorem mirroredWallState_three (u : Fin 5 → ℝ) (n : Fin 2 → ℝ) :
    mirroredWallState u n 3 = u 3 := by rfl
@[simp, grind =] theorem mirroredWallState_four (u : Fin 5 → ℝ) (n : Fin 2 → ℝ) :
    mirroredWallState u n 4 = u 4 := by rfl
theorem mirroredWallState_mem_admissibleAugSet2D_iff {u : Fin 5 → ℝ}
    {n : Fin 2 → ℝ} : mirroredWallState u n ∈ admissibleAugSet2D ↔ u ∈ admissibleAugSet2D :=
  Iff.rfl

/-- Isothermal hydrostatic atmosphere at rest with background temperature `T0` and integration
constant `C0` satisfying `cp * T0 * log θ - φ = C0`. -/
def isothermalRestSet2D (cp cv p0 T0 C0 : ℝ) : Set (Fin 5 → ℝ) :=
  { u | u ∈ admissibleAugSet2D ∧ u 1 = 0 ∧ u 2 = 0 ∧
      temperature cp cv p0 (u 0) (u 3) = T0 ∧
      cp * T0 * Real.log (potentialTemp (u 0) (u 3)) - u 4 = C0 }

theorem isothermalRestSet2D_def (cp cv p0 T0 C0 : ℝ) :
    isothermalRestSet2D cp cv p0 T0 C0 =
      { u | u ∈ admissibleAugSet2D ∧ u 1 = 0 ∧ u 2 = 0 ∧
          temperature cp cv p0 (u 0) (u 3) = T0 ∧
          cp * T0 * Real.log (potentialTemp (u 0) (u 3)) - u 4 = C0 } := by rfl

@[simp, grind =] theorem mem_isothermalRestSet2D_iff {cp cv p0 T0 C0 : ℝ} {u : Fin 5 → ℝ} :
    u ∈ isothermalRestSet2D cp cv p0 T0 C0 ↔
      u ∈ admissibleAugSet2D ∧ u 1 = 0 ∧ u 2 = 0 ∧
        temperature cp cv p0 (u 0) (u 3) = T0 ∧
        cp * T0 * Real.log (potentialTemp (u 0) (u 3)) - u 4 = C0 := Iff.rfl

/-- Isentropic hydrostatic atmosphere at rest with background potential temperature `θ0` and
reference Exner pressure `Pi0` satisfying `Π = Pi0 - φ / (cp * θ0)`. -/
def isentropicRestSet2D (cp cv p0 θ0 Pi0 : ℝ) : Set (Fin 5 → ℝ) :=
  { u | u ∈ admissibleAugSet2D ∧ u 1 = 0 ∧ u 2 = 0 ∧
      potentialTemp (u 0) (u 3) = θ0 ∧
      exnerPressure cp cv p0 (u 3) = Pi0 - u 4 / (cp * θ0) }

theorem isentropicRestSet2D_def (cp cv p0 θ0 Pi0 : ℝ) :
    isentropicRestSet2D cp cv p0 θ0 Pi0 =
      { u | u ∈ admissibleAugSet2D ∧ u 1 = 0 ∧ u 2 = 0 ∧
          potentialTemp (u 0) (u 3) = θ0 ∧
          exnerPressure cp cv p0 (u 3) = Pi0 - u 4 / (cp * θ0) } := by rfl

@[simp, grind =] theorem mem_isentropicRestSet2D_iff {cp cv p0 θ0 Pi0 : ℝ} {u : Fin 5 → ℝ} :
    u ∈ isentropicRestSet2D cp cv p0 θ0 Pi0 ↔
      u ∈ admissibleAugSet2D ∧ u 1 = 0 ∧ u 2 = 0 ∧
        potentialTemp (u 0) (u 3) = θ0 ∧
        exnerPressure cp cv p0 (u 3) = Pi0 - u 4 / (cp * θ0) := Iff.rfl

end Papers.arxiv_2610_05820
