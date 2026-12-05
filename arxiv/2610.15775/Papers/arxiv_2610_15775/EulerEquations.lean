module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marco Artiano, Andrés M. Rueda-Ramírez, Oswald Knoth, Hendrik Ranocha, and Gregor Gassner,
"GPU-Accelerated Nested Schur-Complement Solvers for Atmospheric Flow Simulations Using
Horizontally-Explicit, Vertically-Implicit Schemes and Discontinuous Galerkin Methods",
arXiv:2610.15775 (2026-10-11), https://arxiv.org/abs/2610.15775. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compressible Euler Equations with Gravity and Coriolis Forces (Potential-Temperature Form)

Formalization of the governing compressible Euler system with gravity and Coriolis forces written
with the potential-temperature density $\varrho \theta$ as the thermodynamic prognostic variable,
following Section 2 of Artiano, Rueda-Ramírez, Knoth, Ranocha, and
Gassner, *GPU-Accelerated Nested Schur-Complement Solvers for Atmospheric Flow Simulations Using
Horizontally-Explicit, Vertically-Implicit Schemes and Discontinuous Galerkin Methods*
(`arXiv:2610.15775`, `main.tex`).

## Main declarations

- **Dry-air physical and thermodynamic parameters**:
  `Papers.arxiv_2610_15775.earthAngularVel`, `Papers.arxiv_2610_15775.refPressure`,
  `Papers.arxiv_2610_15775.gasConstR`, `Papers.arxiv_2610_15775.specificHeatCp`,
  `Papers.arxiv_2610_15775.specificHeatCv`, `Papers.arxiv_2610_15775.heatCapacityRatio`,
  `Papers.arxiv_2610_15775.coriolisVec`, `dryAir_gasConstR_eq`,
  `heatCapacityRatio_gt_one`, `dryAir_heatCapacityRatio_gt_one`.
- **Conservative state vector `u : Fin 5 → ℝ` and primitive variables**:
  `Papers.arxiv_2610_15775.mkEulerState`, `Papers.arxiv_2610_15775.stateDensity`,
  `Papers.arxiv_2610_15775.stateMomentum`, `Papers.arxiv_2610_15775.statePotTempDensity`,
  `Papers.arxiv_2610_15775.stateVelocity`, `Papers.arxiv_2610_15775.statePotTemp`,
  `Papers.arxiv_2610_15775.IsAdmissibleState`, `mkEulerState_eta`, `statePotTemp_pos`.
- **Equation of state, thermodynamic equivalence, and pressure sensitivity**:
  `Papers.arxiv_2610_15775.eosPressure`, `Papers.arxiv_2610_15775.statePressure`,
  `Papers.arxiv_2610_15775.exnerPotentialTemp`, `eosPressure_iff_idealGas_exner`,
  `statePressure_mkEulerState`, `eosPressure_pos`, `hasDerivAt_eosPressure`,
  `Papers.arxiv_2610_15775.eosSoundSpeed`, `eosSoundSpeed_pos`, `eosSoundSpeedSq_eq`.
- **Physical flux tensor and gravity/Coriolis source term**:
  `Papers.arxiv_2610_15775.eulerFlux`, `Papers.arxiv_2610_15775.eulerSource`,
  `eulerSource_density_eq_zero`, `eulerSource_potTempDensity_eq_zero`,
  `eulerGravityNoncons_eq_source`.
- **Non-vacuity atmospheric state witness**: `standardAtmosphereState_witness`.

## Source correspondence

- `main.tex`:
  - Section 2 (, lines 394–438):
    - : `stateDensity`, `stateMomentum`,
      `statePotTempDensity`, `stateVelocity`, `statePotTemp`, `coriolisVec`,
      `earthAngularVel`, `refPressure`, `gasConstR`, `specificHeatCp`, `specificHeatCv`,
      `heatCapacityRatio`, `dryAir_gasConstR_eq`, `heatCapacityRatio_gt_one`,
      `dryAir_heatCapacityRatio_gt_one`.
    - : `exnerPotentialTemp`, `eosPressure`, `statePressure`,
      `eosPressure_iff_idealGas_exner`, `statePressure_mkEulerState`, `eosPressure_pos`,
      `hasDerivAt_eosPressure`, `eosSoundSpeed`, `eosSoundSpeed_pos`, `eosSoundSpeedSq_eq`.
    - : `mkEulerState`, `eulerFlux`, `eulerSource`,
      `eulerSource_density_eq_zero`, `eulerSource_potTempDensity_eq_zero`,
      `eulerGravityNoncons_eq_source`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2610_15775

/-! ### 1. Dry-Air Physical and Thermodynamic Parameters -/

section Parameters

/-- Angular velocity of the Earth `Ω = 7.292e-5` (in `rad / s`). -/
def earthAngularVel : ℝ := 7.292e-5

/-- Reference surface pressure `p₀ = 100000` (in `Pa`). -/
def refPressure : ℝ := 100000

/-- Specific gas constant of dry air `R = 287` (in `J kg⁻¹ K⁻¹`). -/
def gasConstR : ℝ := 287

/-- Specific heat capacity of dry air at constant pressure `c_p = 1004` (in `J kg⁻¹ K⁻¹`). -/
def specificHeatCp : ℝ := 1004

/-- Specific heat capacity of dry air at constant volume `c_v = 717` (in `J kg⁻¹ K⁻¹`). -/
def specificHeatCv : ℝ := 717

/-- Heat capacity ratio `γ = c_p / c_v`. -/
noncomputable def heatCapacityRatio (cp cv : ℝ) : ℝ := cp / cv

/-- Earth rotation vector `Ω⃗ = (0, 0, Ω)ᵀ` aligned with the vertical $z$-axis. -/
def coriolisVec (Ω : ℝ) : Fin 3 → ℝ := ![0, 0, Ω]

lemma earthAngularVel_def : earthAngularVel = 7.292e-5 := by rfl
lemma refPressure_def : refPressure = 100000 := by rfl
lemma gasConstR_def : gasConstR = 287 := by rfl
lemma specificHeatCp_def : specificHeatCp = 1004 := by rfl
lemma specificHeatCv_def : specificHeatCv = 717 := by rfl
lemma heatCapacityRatio_def (cp cv : ℝ) : heatCapacityRatio cp cv = cp / cv := by rfl
lemma coriolisVec_def (Ω : ℝ) : coriolisVec Ω = ![0, 0, Ω] := by rfl

@[simp, grind =] lemma coriolisVec_zero (Ω : ℝ) : coriolisVec Ω 0 = 0 := by rfl
@[simp, grind =] lemma coriolisVec_one (Ω : ℝ) : coriolisVec Ω 1 = 0 := by rfl
@[simp, grind =] lemma coriolisVec_two (Ω : ℝ) : coriolisVec Ω 2 = Ω := by rfl

/-- Positivity of the Earth angular velocity `earthAngularVel`. -/
theorem earthAngularVel_pos : 0 < earthAngularVel := by
  rw [earthAngularVel_def]
  norm_num

/-- Positivity of the reference pressure `refPressure`. -/
theorem refPressure_pos : 0 < refPressure := by
  rw [refPressure_def]
  norm_num

/-- Positivity of the dry-air gas constant `gasConstR`. -/
theorem gasConstR_pos : 0 < gasConstR := by
  rw [gasConstR_def]
  norm_num

/-- Positivity of `specificHeatCp`. -/
theorem specificHeatCp_pos : 0 < specificHeatCp := by
  rw [specificHeatCp_def]
  norm_num

/-- Positivity of `specificHeatCv`. -/
theorem specificHeatCv_pos : 0 < specificHeatCv := by
  rw [specificHeatCv_def]
  norm_num

/-- Dry-air Mayer relation `c_p - c_v = R` (`1004 - 717 = 287`). -/
theorem dryAir_gasConstR_eq : specificHeatCp - specificHeatCv = gasConstR := by
  rw [specificHeatCp_def, specificHeatCv_def, gasConstR_def]
  norm_num

/-- Strict inequality `1 < c_p / c_v` whenever `0 < c_v < c_p`. -/
theorem heatCapacityRatio_gt_one {cp cv : ℝ} (hcv : 0 < cv) (hlt : cv < cp) :
    1 < heatCapacityRatio cp cv := by
  rw [heatCapacityRatio_def, one_lt_div hcv]
  exact hlt

/-- For dry air (`c_p = 1004`, `c_v = 717`), the heat capacity ratio satisfies `γ > 1`. -/
theorem dryAir_heatCapacityRatio_gt_one :
    1 < heatCapacityRatio specificHeatCp specificHeatCv :=
  heatCapacityRatio_gt_one specificHeatCv_pos (by
    rw [specificHeatCv_def, specificHeatCp_def]
    norm_num)

end Parameters

/-! ### 2. Conservative State Vector and Derived Primitive Variables -/

section StateVector

/-- Construct the 5-component conservative state vector `u = (ϱ, ϱ v⃗, ϱ θ)ᵀ : Fin 5 → ℝ`
from density `ρ`, momentum `m : Fin 3 → ℝ`, and potential-temperature density `ρθ`. -/
def mkEulerState (ρ : ℝ) (m : Fin 3 → ℝ) (ρθ : ℝ) : Fin 5 → ℝ :=
  ![ρ, m 0, m 1, m 2, ρθ]

/-- Density component `ϱ = u 0` of a conservative state `u : Fin 5 → ℝ`. -/
def stateDensity (u : Fin 5 → ℝ) : ℝ := u 0

/-- Cartesian momentum vector `ϱ v⃗ = (u 1, u 2, u 3)ᵀ` of a conservative state `u : Fin 5 → ℝ`. -/
def stateMomentum (u : Fin 5 → ℝ) : Fin 3 → ℝ := ![u 1, u 2, u 3]

/-- Potential-temperature density `ϱ θ = u 4` of a conservative state `u : Fin 5 → ℝ`. -/
def statePotTempDensity (u : Fin 5 → ℝ) : ℝ := u 4

/-- Derived fluid velocity `v⃗ = ϱ⁻¹ • (ϱ v⃗)` of a conservative state `u : Fin 5 → ℝ`. -/
noncomputable def stateVelocity (u : Fin 5 → ℝ) : Fin 3 → ℝ :=
  (stateDensity u)⁻¹ • stateMomentum u

/-- Derived potential temperature `θ = (ϱ θ) / ϱ` of a conservative state `u : Fin 5 → ℝ`. -/
noncomputable def statePotTemp (u : Fin 5 → ℝ) : ℝ :=
  statePotTempDensity u / stateDensity u

/-- Physical admissibility predicate for a conservative state `u : Fin 5 → ℝ` in
potential-temperature density formulation: `0 < ϱ` and `0 < ϱ θ`. -/
def IsAdmissibleState (u : Fin 5 → ℝ) : Prop :=
  0 < stateDensity u ∧ 0 < statePotTempDensity u

lemma mkEulerState_def (ρ : ℝ) (m : Fin 3 → ℝ) (ρθ : ℝ) :
    mkEulerState ρ m ρθ = ![ρ, m 0, m 1, m 2, ρθ] := by rfl
lemma stateDensity_def (u : Fin 5 → ℝ) : stateDensity u = u 0 := by rfl
lemma stateMomentum_def (u : Fin 5 → ℝ) : stateMomentum u = ![u 1, u 2, u 3] := by rfl
lemma statePotTempDensity_def (u : Fin 5 → ℝ) : statePotTempDensity u = u 4 := by rfl
lemma stateVelocity_def (u : Fin 5 → ℝ) :
    stateVelocity u = (stateDensity u)⁻¹ • stateMomentum u := by rfl
lemma statePotTemp_def (u : Fin 5 → ℝ) :
    statePotTemp u = statePotTempDensity u / stateDensity u := by rfl
lemma isAdmissibleState_def (u : Fin 5 → ℝ) :
    IsAdmissibleState u ↔ 0 < stateDensity u ∧ 0 < statePotTempDensity u := by rfl

@[simp, grind =] lemma isAdmissibleState_iff (u : Fin 5 → ℝ) :
    IsAdmissibleState u ↔ 0 < stateDensity u ∧ 0 < statePotTempDensity u := by rfl

@[simp, grind =] lemma mkEulerState_zero (ρ : ℝ) (m : Fin 3 → ℝ) (ρθ : ℝ) :
    mkEulerState ρ m ρθ 0 = ρ := by rfl
@[simp, grind =] lemma mkEulerState_one (ρ : ℝ) (m : Fin 3 → ℝ) (ρθ : ℝ) :
    mkEulerState ρ m ρθ 1 = m 0 := by rfl
@[simp, grind =] lemma mkEulerState_two (ρ : ℝ) (m : Fin 3 → ℝ) (ρθ : ℝ) :
    mkEulerState ρ m ρθ 2 = m 1 := by rfl
@[simp, grind =] lemma mkEulerState_three (ρ : ℝ) (m : Fin 3 → ℝ) (ρθ : ℝ) :
    mkEulerState ρ m ρθ 3 = m 2 := by rfl
@[simp, grind =] lemma mkEulerState_four (ρ : ℝ) (m : Fin 3 → ℝ) (ρθ : ℝ) :
    mkEulerState ρ m ρθ 4 = ρθ := by rfl

@[simp, grind =] lemma stateDensity_mkEulerState (ρ : ℝ) (m : Fin 3 → ℝ) (ρθ : ℝ) :
    stateDensity (mkEulerState ρ m ρθ) = ρ := by rfl

@[simp, grind =] lemma stateMomentum_mkEulerState (ρ : ℝ) (m : Fin 3 → ℝ) (ρθ : ℝ) :
    stateMomentum (mkEulerState ρ m ρθ) = m := by
  ext i
  fin_cases i <;> rfl

@[simp, grind =] lemma statePotTempDensity_mkEulerState (ρ : ℝ) (m : Fin 3 → ℝ) (ρθ : ℝ) :
    statePotTempDensity (mkEulerState ρ m ρθ) = ρθ := by rfl

@[simp, grind =] lemma stateMomentum_zero (u : Fin 5 → ℝ) : stateMomentum u 0 = u 1 := by rfl
@[simp, grind =] lemma stateMomentum_one (u : Fin 5 → ℝ) : stateMomentum u 1 = u 2 := by rfl
@[simp, grind =] lemma stateMomentum_two (u : Fin 5 → ℝ) : stateMomentum u 2 = u 3 := by rfl

@[simp, grind =] lemma stateVelocity_apply (u : Fin 5 → ℝ) (l : Fin 3) :
    stateVelocity u l = stateMomentum u l / stateDensity u := by
  rw [stateVelocity_def, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]

@[simp, grind =] lemma stateVelocity_mkEulerState {ρ : ℝ} (hρ : ρ ≠ 0) (v : Fin 3 → ℝ)
    (ρθ : ℝ) :
    stateVelocity (mkEulerState ρ (ρ • v) ρθ) = v := by
  ext l
  simp [stateVelocity_apply, stateMomentum_mkEulerState, hρ]

@[simp, grind =] lemma statePotTemp_mkEulerState {ρ : ℝ} (hρ : ρ ≠ 0) (m : Fin 3 → ℝ)
    (θ : ℝ) :
    statePotTemp (mkEulerState ρ m (ρ * θ)) = θ := by
  rw [statePotTemp_def, statePotTempDensity_mkEulerState, stateDensity_mkEulerState,
    mul_div_cancel_left₀ _ hρ]

/-- Eta-expansion identity recovering any conservative state `u : Fin 5 → ℝ` from its
density, momentum, and potential-temperature density components. -/
@[simp, grind =]
theorem mkEulerState_eta (u : Fin 5 → ℝ) :
    mkEulerState (stateDensity u) (stateMomentum u) (statePotTempDensity u) = u := by
  ext i
  fin_cases i <;> rfl

/-- On an admissible state, the density is strictly positive. -/
theorem IsAdmissibleState.density_pos {u : Fin 5 → ℝ} (hu : IsAdmissibleState u) :
    0 < stateDensity u := hu.1

/-- On an admissible state, the potential-temperature density is strictly positive. -/
theorem IsAdmissibleState.potTempDensity_pos {u : Fin 5 → ℝ} (hu : IsAdmissibleState u) :
    0 < statePotTempDensity u := hu.2

/-- On an admissible state, the derived potential temperature `θ = (ϱ θ) / ϱ` is strictly
positive. -/
theorem statePotTemp_pos {u : Fin 5 → ℝ} (hu : IsAdmissibleState u) :
    0 < statePotTemp u := by
  rw [statePotTemp_def]
  exact div_pos hu.2 hu.1

end StateVector

/-! ### 3. Equation of State, Thermodynamic Equivalence, and Pressure Sensitivity -/

section Thermodynamics

/-- Equation of state `p(ϱθ) = p₀ (R · ϱθ / p₀) ^ γ` expressing pressure solely in terms
of the potential-temperature density `ϱθ`. -/
noncomputable def eosPressure (p₀ R γ ρθ : ℝ) : ℝ :=
  p₀ * (R * ρθ / p₀) ^ γ

/-- Pressure `p(u)` of a conservative state `u : Fin 5 → ℝ`, depending only on
`statePotTempDensity u = u 4`. -/
noncomputable def statePressure (p₀ R γ : ℝ) (u : Fin 5 → ℝ) : ℝ :=
  eosPressure p₀ R γ (statePotTempDensity u)

/-- Potential temperature defined via Exner pressure scaling `θ = T (p₀ / p) ^ (R / c_p)`. -/
noncomputable def exnerPotentialTemp (T p p₀ R cp : ℝ) : ℝ :=
  T * (p₀ / p) ^ (R / cp)

/-- Local acoustic speed `c = √(γ p / ϱ)` from heat capacity ratio `γ`, density `ϱ`,
and pressure `p`. -/
noncomputable def eosSoundSpeed (γ ρ p : ℝ) : ℝ :=
  Real.sqrt (γ * p / ρ)

lemma eosPressure_def (p₀ R γ ρθ : ℝ) :
    eosPressure p₀ R γ ρθ = p₀ * (R * ρθ / p₀) ^ γ := by rfl
lemma statePressure_def (p₀ R γ : ℝ) (u : Fin 5 → ℝ) :
    statePressure p₀ R γ u = eosPressure p₀ R γ (statePotTempDensity u) := by rfl
lemma exnerPotentialTemp_def (T p p₀ R cp : ℝ) :
    exnerPotentialTemp T p p₀ R cp = T * (p₀ / p) ^ (R / cp) := by rfl
lemma eosSoundSpeed_def (γ ρ p : ℝ) :
    eosSoundSpeed γ ρ p = Real.sqrt (γ * p / ρ) := by rfl

/-- `statePressure` depends only on the potential-temperature density `ρθ`, remaining invariant
when density `ρ` or momentum `m` are varied. -/
@[simp, grind =]
theorem statePressure_mkEulerState (p₀ R γ ρ : ℝ) (m : Fin 3 → ℝ) (ρθ : ℝ) :
    statePressure p₀ R γ (mkEulerState ρ m ρθ) = eosPressure p₀ R γ ρθ := by rfl

/-- Strict positivity of `eosPressure p₀ R γ ρθ` for `0 < p₀`, `0 < R`, and `0 < ρθ`. -/
theorem eosPressure_pos {p₀ R γ ρθ : ℝ} (hp₀ : 0 < p₀) (hR : 0 < R) (hρθ : 0 < ρθ) :
    0 < eosPressure p₀ R γ ρθ := by
  rw [eosPressure_def]
  exact mul_pos hp₀ (Real.rpow_pos_of_pos (div_pos (mul_pos hR hρθ) hp₀) γ)

/-- Strict positivity of `statePressure p₀ R γ u` for admissible states with `0 < p₀, 0 < R`. -/
theorem statePressure_pos {p₀ R γ : ℝ} (hp₀ : 0 < p₀) (hR : 0 < R)
    {u : Fin 5 → ℝ} (hu : IsAdmissibleState u) :
    0 < statePressure p₀ R γ u :=
  eosPressure_pos hp₀ hR hu.2

/-- **Thermodynamic equivalence of potential-temperature EOS and ideal-gas / Exner laws**:
for `0 < p₀`, `0 < c_v < c_p`, `R = c_p - c_v`, `γ = c_p / c_v`, and positive `ρ, p, θ`:
`p = eosPressure p₀ R γ (ρ * θ)` holds iff there exists `T > 0` satisfying both the ideal-gas
law `p = ρ * R * T` and the Exner relation `θ = exnerPotentialTemp T p p₀ R c_p`. -/
theorem eosPressure_iff_idealGas_exner {p₀ cp cv R γ ρ p θ : ℝ}
    (hp₀ : 0 < p₀) (hcv : 0 < cv) (hcvp : cv < cp)
    (hR : R = cp - cv) (hγ : γ = heatCapacityRatio cp cv)
    (hρ : 0 < ρ) (hp : 0 < p) (hθ : 0 < θ) :
    p = eosPressure p₀ R γ (ρ * θ) ↔
      ∃ T : ℝ, 0 < T ∧ p = ρ * R * T ∧ θ = exnerPotentialTemp T p p₀ R cp := by
  have hcp : 0 < cp := hcv.trans hcvp
  have hR_pos : 0 < R := by linarith
  have hγ_inv : (1 - R / cp) * γ = 1 := by
    rw [hR, hγ, heatCapacityRatio_def]
    field_simp [hcp.ne', hcv.ne']
    ring
  constructor
  · intro heos
    refine ⟨p / (ρ * R), div_pos hp (mul_pos hρ hR_pos), ?_, ?_⟩
    · field_simp [hρ.ne', hR_pos.ne']
    · rw [exnerPotentialTemp_def]
      have hbase_pos : 0 < R * (ρ * θ) / p₀ :=
        div_pos (mul_pos hR_pos (mul_pos hρ hθ)) hp₀
      have hp_ratio : p / p₀ = (R * (ρ * θ) / p₀) ^ γ := by
        rw [heos, eosPressure_def, mul_div_cancel_left₀ _ hp₀.ne']
      have hp_inv : p₀ / p = (R * (ρ * θ) / p₀) ^ (-γ) := by
        rw [← inv_div p p₀, hp_ratio, ← Real.rpow_neg hbase_pos.le]
      have hexp_mul : -γ * (R / cp) = 1 - γ := by
        rw [hR, hγ, heatCapacityRatio_def]
        field_simp [hcp.ne', hcv.ne']
        ring
      have hsub : (R * (ρ * θ) / p₀) ^ (1 - γ) =
          (R * (ρ * θ) / p₀) / p * p₀ := by
        rw [Real.rpow_sub hbase_pos, Real.rpow_one, ← hp_ratio]
        field_simp [hp₀.ne', hp.ne']
      calc
        θ = (p / (ρ * R)) * ((R * (ρ * θ) / p₀) / p * p₀) := by
            field_simp [hρ.ne', hR_pos.ne', hp.ne', hp₀.ne']
        _ = (p / (ρ * R)) * (R * (ρ * θ) / p₀) ^ (1 - γ) := by
            rw [hsub]
        _ = (p / (ρ * R)) * (R * (ρ * θ) / p₀) ^ (-γ * (R / cp)) := by
            rw [hexp_mul]
        _ = (p / (ρ * R)) * ((R * (ρ * θ) / p₀) ^ (-γ)) ^ (R / cp) := by
            rw [Real.rpow_mul hbase_pos.le]
        _ = (p / (ρ * R)) * (p₀ / p) ^ (R / cp) := by
            rw [hp_inv]
  · rintro ⟨T, _, hid, hexn⟩
    rw [exnerPotentialTemp_def] at hexn
    have hdiv_pos : 0 < p / p₀ := div_pos hp hp₀
    have hid_sub : R * (ρ * θ) / p₀ = (p / p₀) * (p₀ / p) ^ (R / cp) := by
      calc
        R * (ρ * θ) / p₀ = ((ρ * R * T) / p₀) * (p₀ / p) ^ (R / cp) := by
            rw [hexn]; ring
        _ = (p / p₀) * (p₀ / p) ^ (R / cp) := by
            rw [← hid]
    have hpow_eq : R * (ρ * θ) / p₀ = (p / p₀) ^ (1 - R / cp) := by
      rw [hid_sub, Real.rpow_sub hdiv_pos, Real.rpow_one,
        ← inv_div p p₀, Real.inv_rpow hdiv_pos.le, ← div_eq_mul_inv]
    have hp_ratio : (R * (ρ * θ) / p₀) ^ γ = p / p₀ := by
      rw [hpow_eq, ← Real.rpow_mul hdiv_pos.le, hγ_inv, Real.rpow_one]
    rw [eosPressure_def, hp_ratio]
    field_simp [hp₀.ne']

/-- Exact derivative of the pressure equation of state `p(ϱθ)` with respect to `ϱθ`:
`∂p / ∂(ϱθ) = γ * p(ϱθ) / (ϱθ)` whenever `0 < p₀`, `0 < R`, and `0 < ρθ`. -/
theorem hasDerivAt_eosPressure {p₀ R γ ρθ : ℝ}
    (hp₀ : 0 < p₀) (hR : 0 < R) (hρθ : 0 < ρθ) :
    HasDerivAt (eosPressure p₀ R γ) (γ * eosPressure p₀ R γ ρθ / ρθ) ρθ := by
  have hbase_pos : 0 < R * ρθ / p₀ := div_pos (mul_pos hR hρθ) hp₀
  have hlin : HasDerivAt (fun x : ℝ ↦ R * x / p₀) (R / p₀) ρθ := by
    have hmul : HasDerivAt (fun x : ℝ ↦ R * x) (0 * ρθ + R * 1) ρθ :=
      (hasDerivAt_const ρθ R).mul (hasDerivAt_id ρθ)
    rw [zero_mul, zero_add, mul_one] at hmul
    exact hmul.div_const p₀
  have hpow : HasDerivAt (fun x : ℝ ↦ (R * x / p₀) ^ γ)
      ((R / p₀) * γ * (R * ρθ / p₀) ^ (γ - 1)) ρθ :=
    hlin.rpow_const (Or.inl hbase_pos.ne')
  have heos : HasDerivAt (fun x : ℝ ↦ p₀ * (R * x / p₀) ^ γ)
      (0 * (R * ρθ / p₀) ^ γ + p₀ * ((R / p₀) * γ * (R * ρθ / p₀) ^ (γ - 1))) ρθ :=
    (hasDerivAt_const ρθ p₀).mul hpow
  refine heos.congr_deriv ?_
  rw [eosPressure_def, Real.rpow_sub hbase_pos, Real.rpow_one]
  field_simp [hp₀.ne', hR.ne', hρθ.ne']
  ring

/-- Strict positivity of the acoustic speed `c = √(γ p / ϱ)` for `0 < γ`, `0 < ρ`, and `0 < p`. -/
theorem eosSoundSpeed_pos {γ ρ p : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ) (hp : 0 < p) :
    0 < eosSoundSpeed γ ρ p :=
  Real.sqrt_pos.mpr (div_pos (mul_pos hγ hp) hρ)

/-- Squared acoustic speed identity `c² = (∂p/∂(ϱθ)) · θ` relating the acoustic wave speed to
the pressure sensitivity `α = γ p / (ϱθ)` and potential temperature `θ = (ϱθ) / ϱ`. -/
theorem eosSoundSpeedSq_eq {p₀ R γ ρ ρθ : ℝ}
    (hγ : 0 < γ) (hp₀ : 0 < p₀) (hR : 0 < R) (hρ : 0 < ρ) (hρθ : 0 < ρθ) :
    (eosSoundSpeed γ ρ (eosPressure p₀ R γ ρθ)) ^ 2 =
      (γ * eosPressure p₀ R γ ρθ / ρθ) * (ρθ / ρ) := by
  have hp : 0 < eosPressure p₀ R γ ρθ := eosPressure_pos hp₀ hR hρθ
  have harg : 0 ≤ γ * eosPressure p₀ R γ ρθ / ρ := (div_pos (mul_pos hγ hp) hρ).le
  rw [eosSoundSpeed_def, Real.sq_sqrt harg]
  field_simp [hρ.ne', hρθ.ne']

end Thermodynamics

/-! ### 4. Physical Flux Tensor and Gravity / Coriolis Source Term -/

section FluxAndSource

/-- Physical 3D flux vector `f_l(u) : Fin 5 → ℝ` in coordinate direction `l : Fin 3` for the
compressible Euler equations in potential-temperature density formulation:
- mass flux: `(ϱ v⃗)_l`,
- momentum flux: `(ϱ v⃗)_l v⃗ + p e_l`,
- potential-temperature density flux: `(ϱ θ) v_l`. -/
noncomputable def eulerFlux (p₀ R γ : ℝ) (u : Fin 5 → ℝ) (l : Fin 3) : Fin 5 → ℝ :=
  let v := stateVelocity u
  let p := statePressure p₀ R γ u
  let e : Fin 3 → ℝ := Pi.single (M := fun _ : Fin 3 ↦ ℝ) l 1
  mkEulerState (stateMomentum u l)
    (fun i ↦ stateMomentum u l * v i + p * e i)
    (statePotTempDensity u * v l)

/-- Gravity and Coriolis source term `s(u) = (0, -ϱ ∇ϕ - 2 Ω⃗ × (ϱ v⃗), 0)ᵀ : Fin 5 → ℝ`. -/
def eulerSource (gradPhi coriolisOmega : Fin 3 → ℝ) (u : Fin 5 → ℝ) : Fin 5 → ℝ :=
  mkEulerState 0
    (fun i ↦ -stateDensity u * gradPhi i - 2 * crossProduct coriolisOmega (stateMomentum u) i)
    0

lemma eulerFlux_def (p₀ R γ : ℝ) (u : Fin 5 → ℝ) (l : Fin 3) :
    eulerFlux p₀ R γ u l =
      mkEulerState (stateMomentum u l)
        (fun i ↦ stateMomentum u l * stateVelocity u i +
          statePressure p₀ R γ u * Pi.single (M := fun _ : Fin 3 ↦ ℝ) l 1 i)
        (statePotTempDensity u * stateVelocity u l) := by rfl

lemma eulerSource_def (gradPhi coriolisOmega : Fin 3 → ℝ) (u : Fin 5 → ℝ) :
    eulerSource gradPhi coriolisOmega u =
      mkEulerState 0
        (fun i ↦ -stateDensity u * gradPhi i -
          2 * crossProduct coriolisOmega (stateMomentum u) i)
        0 := by rfl

@[simp, grind =] lemma eulerFlux_density (p₀ R γ : ℝ) (u : Fin 5 → ℝ) (l : Fin 3) :
    stateDensity (eulerFlux p₀ R γ u l) = stateMomentum u l := by rfl

@[simp, grind =] lemma eulerFlux_momentum (p₀ R γ : ℝ) (u : Fin 5 → ℝ) (l i : Fin 3) :
    stateMomentum (eulerFlux p₀ R γ u l) i =
      stateMomentum u l * stateVelocity u i +
        statePressure p₀ R γ u * Pi.single (M := fun _ : Fin 3 ↦ ℝ) l 1 i := by
  fin_cases i <;> rfl

@[simp, grind =] lemma eulerFlux_potTempDensity (p₀ R γ : ℝ) (u : Fin 5 → ℝ) (l : Fin 3) :
    statePotTempDensity (eulerFlux p₀ R γ u l) =
      statePotTempDensity u * stateVelocity u l := by rfl

/-- Mass component of `eulerFlux` evaluated on a primitive state `(ρ, ρ • v, ρ * θ)`. -/
theorem eulerFlux_mkEulerState_density (p₀ R γ ρ : ℝ) (v : Fin 3 → ℝ) (θ : ℝ) (l : Fin 3) :
    stateDensity (eulerFlux p₀ R γ (mkEulerState ρ (ρ • v) (ρ * θ)) l) = ρ * v l := by
  simp [eulerFlux_density]

/-- Momentum component of `eulerFlux` evaluated on a primitive state `(ρ, ρ • v, ρ * θ)`
with `ρ ≠ 0`. -/
theorem eulerFlux_mkEulerState_momentum (p₀ R γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (v : Fin 3 → ℝ) (θ : ℝ) (l i : Fin 3) :
    stateMomentum (eulerFlux p₀ R γ (mkEulerState ρ (ρ • v) (ρ * θ)) l) i =
      ρ * v l * v i +
        eosPressure p₀ R γ (ρ * θ) * Pi.single (M := fun _ : Fin 3 ↦ ℝ) l 1 i := by
  rw [eulerFlux_momentum, stateVelocity_mkEulerState hρ, statePressure_mkEulerState,
    stateMomentum_mkEulerState]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Potential-temperature density component of `eulerFlux` evaluated on `(ρ, ρ • v, ρ * θ)`
with `ρ ≠ 0`. -/
theorem eulerFlux_mkEulerState_potTempDensity (p₀ R γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (v : Fin 3 → ℝ) (θ : ℝ) (l : Fin 3) :
    statePotTempDensity (eulerFlux p₀ R γ (mkEulerState ρ (ρ • v) (ρ * θ)) l) =
      ρ * θ * v l := by
  rw [eulerFlux_potTempDensity, stateVelocity_mkEulerState hρ, statePotTempDensity_mkEulerState]

/-- The density component of the gravity/Coriolis source term vanishes identically. -/
@[simp, grind =]
theorem eulerSource_density_eq_zero (gradPhi coriolisOmega : Fin 3 → ℝ) (u : Fin 5 → ℝ) :
    stateDensity (eulerSource gradPhi coriolisOmega u) = 0 := by rfl

/-- The potential-temperature density component of the gravity/Coriolis source term vanishes
identically. -/
@[simp, grind =]
theorem eulerSource_potTempDensity_eq_zero (gradPhi coriolisOmega : Fin 3 → ℝ) (u : Fin 5 → ℝ) :
    statePotTempDensity (eulerSource gradPhi coriolisOmega u) = 0 := by rfl

/-- Exact algebraic decomposition of the momentum source `eulerSource` into the gravity forcing
`mkEulerState 0 (-(stateDensity u • gradPhi)) 0` and the Coriolis forcing
`mkEulerState 0 (-((2 : ℝ) • crossProduct coriolisOmega (stateMomentum u))) 0`. -/
theorem eulerGravityNoncons_eq_source (gradPhi coriolisOmega : Fin 3 → ℝ) (u : Fin 5 → ℝ) :
    eulerSource gradPhi coriolisOmega u =
      mkEulerState 0 (-(stateDensity u • gradPhi)) 0 +
        mkEulerState 0 (-((2 : ℝ) • crossProduct coriolisOmega (stateMomentum u))) 0 := by
  ext i
  fin_cases i <;>
    simp [eulerSource_def, mkEulerState_def, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, sub_eq_add_neg, neg_mul]

/-- Explicit Cartesian coordinates of the Coriolis term `2 * (coriolisVec Ω × (ϱ v⃗))` for
Earth rotation vector `coriolisVec Ω = (0, 0, Ω)ᵀ`: `(-2 Ω (ϱ v), 2 Ω (ϱ u), 0)ᵀ`. -/
theorem coriolisVec_cross_momentum (Ω : ℝ) (u : Fin 5 → ℝ) :
    (2 : ℝ) • crossProduct (coriolisVec Ω) (stateMomentum u) =
      ![-2 * Ω * u 2, 2 * Ω * u 1, 0] := by
  ext i
  fin_cases i <;>
    simp [cross_apply, coriolisVec_def] <;> ring

end FluxAndSource

/-! ### 5. Non-Vacuity Atmospheric State Witness -/

section Witness

/-- Concrete dry-air standard-atmosphere witness (`ρ = 1.2 kg/m³`, `v = (20, 0, 0) m/s`,
`θ = 300 K`) verifying admissibility, positive pressure and sound speed, exact pressure
derivative `α = γ p / (ϱθ) > 0`, and non-vanishing sound speed squared identity `c² = α θ`. -/
theorem standardAtmosphereState_witness :
    let γ : ℝ := heatCapacityRatio specificHeatCp specificHeatCv
    let u : Fin 5 → ℝ := mkEulerState (1.2 : ℝ) ((1.2 : ℝ) • ![20, 0, 0]) ((1.2 : ℝ) * 300)
    IsAdmissibleState u ∧
    0 < statePotTemp u ∧
    0 < statePressure refPressure gasConstR γ u ∧
    0 < eosSoundSpeed γ (stateDensity u) (statePressure refPressure gasConstR γ u) ∧
    HasDerivAt (eosPressure refPressure gasConstR γ)
      (γ * statePressure refPressure gasConstR γ u / statePotTempDensity u)
      (statePotTempDensity u) ∧
    0 < γ * statePressure refPressure gasConstR γ u / statePotTempDensity u ∧
    (eosSoundSpeed γ (stateDensity u) (statePressure refPressure gasConstR γ u)) ^ 2 =
      (γ * statePressure refPressure gasConstR γ u / statePotTempDensity u) *
        statePotTemp u := by
  intro γ u
  have hρ_pos : (0 : ℝ) < 1.2 := by norm_num
  have hθ_pos : (0 : ℝ) < 300 := by norm_num
  have hρθ_pos : (0 : ℝ) < 1.2 * 300 := mul_pos hρ_pos hθ_pos
  have hadm : IsAdmissibleState u := ⟨hρ_pos, hρθ_pos⟩
  have hγ_pos : 0 < γ := lt_trans zero_lt_one dryAir_heatCapacityRatio_gt_one
  have hp_pos : 0 < statePressure refPressure gasConstR γ u :=
    statePressure_pos refPressure_pos gasConstR_pos hadm
  have hc_pos :
      0 < eosSoundSpeed γ (stateDensity u) (statePressure refPressure gasConstR γ u) :=
    eosSoundSpeed_pos hγ_pos hadm.density_pos hp_pos
  have hderiv :=
    hasDerivAt_eosPressure (γ := γ) refPressure_pos gasConstR_pos hadm.potTempDensity_pos
  have hα_pos : 0 < γ * statePressure refPressure gasConstR γ u / statePotTempDensity u :=
    div_pos (mul_pos hγ_pos hp_pos) hadm.potTempDensity_pos
  have hc_sq :
      (eosSoundSpeed γ (stateDensity u) (statePressure refPressure gasConstR γ u)) ^ 2 =
        (γ * statePressure refPressure gasConstR γ u / statePotTempDensity u) *
          statePotTemp u := by
    simpa [statePressure_def, statePotTemp_def] using
      eosSoundSpeedSq_eq hγ_pos refPressure_pos gasConstR_pos hadm.density_pos
        hadm.potTempDensity_pos
  exact ⟨hadm, statePotTemp_pos hadm, hp_pos, hc_pos, hderiv, hα_pos, hc_sq⟩

end Witness

end Papers.arxiv_2610_15775
