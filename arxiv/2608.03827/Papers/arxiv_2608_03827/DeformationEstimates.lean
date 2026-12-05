module

/- Source paper attribution (adapted work):
Title: Mechanical Implications of the Teleportation of Rigid Extended Bodies from the Perspective
of Classical Mechanics and Mathematics
Authors: Robledo Maks Miranda Sette (Roblêdo Mak's Miranda Sette)
Source: arXiv:2608.03827, https://arxiv.org/abs/2608.03827
Copyright: Copyright (c) 2026 Robledo Maks Miranda Sette
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2608_03827.EarthTrajectory

/-!
# Deformation Estimates, Material Strengths, and Linear-Elasticity Breakdown

This module formalizes Section 6 of Roblêdo Mak's Miranda Sette's
paper *Mechanical Implications of the Teleportation of Rigid Extended Bodies from the Perspective of
Classical Mechanics and Mathematics* (`arXiv:2608.03827`).

## Main declarations

- `Papers.arxiv_2608_03827.normalStress`, `Papers.arxiv_2608_03827.axialStrain`,
  `Papers.arxiv_2608_03827.hookeStress`, `Papers.arxiv_2608_03827.barElongation_of_hooke`,
  `Papers.arxiv_2608_03827.hookeStress_le_yieldStrength_iff`: axial normal stress `σ = F / A`,
  axial strain `ε = ΔL / L₀`, linear-elastic Hooke's law `σ = E ε`, prismatic bar elongation, and
  yield-strain equivalence.
- `Papers.arxiv_2608_03827.ElasticMaterial`, `Papers.arxiv_2608_03827.mildStructuralSteel`,
  `Papers.arxiv_2608_03827.stainlessSteel304`, `Papers.arxiv_2608_03827.aluminium6061T6`,
  `Papers.arxiv_2608_03827.titanium6Al4V`, `Papers.arxiv_2608_03827.table2Materials`,
  `Papers.arxiv_2608_03827.steelDensity`: representative elastic materials of Table 2 (Young's
  modulus `E`, yield stress `σ_Y`, ultimate tensile strength `σ_U`) and structural steel density.
- `Papers.arxiv_2608_03827.barWaveSpeed`, `Papers.arxiv_2608_03827.acousticImpedance`,
  `Papers.arxiv_2608_03827.acousticStress`, `Papers.arxiv_2608_03827.impliedStrain`,
  `Papers.arxiv_2608_03827.barWaveSpeed_sq`, `Papers.arxiv_2608_03827.mul_barWaveSpeed_sq`,
  `Papers.arxiv_2608_03827.mul_barWaveSpeed_eq_sqrt`,
  `Papers.arxiv_2608_03827.acousticStress_eq_impedance_mul`,
  `Papers.arxiv_2608_03827.acousticStress_div_youngsModulus`,
  `Papers.arxiv_2608_03827.hookeStress_impliedStrain_eq_acousticStress`,
  `Papers.arxiv_2608_03827.impliedStrain_lt_one_iff`: longitudinal elastic wave speed
  `c = √(E/ρ)`, acoustic impedance `ρ c = √(ρ E)`, acoustic impulse stress `σ_imp = √(ρ E) Δv`,
  implied strain `ε = Δv / c`, exact algebraic identities, and the small-strain self-consistency
  threshold `Δv < c`.
- `Papers.arxiv_2608_03827.steelBarWaveSpeed_bounds`,
  `Papers.arxiv_2608_03827.steelAcousticImpedance_bounds`: steel wave speed `5.04 × 10³ < c <
  5.05 × 10³ m s⁻¹` and impedance bounds.
- `Papers.arxiv_2608_03827.sameEarth_tab_acousticStress_bounds`,
  `Papers.arxiv_2608_03827.sameEarth_tab_mildSteel_ratio_bounds`,
  `Papers.arxiv_2608_03827.sameEarth_tab_mildSteel_log10_bounds`,
  `Papers.arxiv_2608_03827.sameEarth_tab_titanium_ratio_bounds`,
  `Papers.arxiv_2608_03827.sameEarth_tab_exceeds_table2Materials`,
  `Papers.arxiv_2608_03827.sameEarth_tab_impliedStrain_bounds`,
  `Papers.arxiv_2608_03827.sameEarth_tab_velJump_lt_barWaveSpeed`,
  `Papers.arxiv_2608_03827.sameEarth_rotational_acousticStress_bounds`,
  `Papers.arxiv_2608_03827.sameEarth_rotational_impliedStrain_bounds`,
  `Papers.arxiv_2608_03827.sameEarth_traj_attainment_estimates`: same-Earth rotational estimates
  (`3.68 × 10¹⁰ < σ_imp < 3.69 × 10¹⁰ Pa`, `90 < σ_imp / σ_U < 95` and `1.9 < log₁₀ < 2.0` for
  mild steel, `38 < σ_imp / σ_U < 40` for Ti-6Al-4V, failure across all Table 2 materials, implied
  strain `0.18 < ε < 0.19` with `Δv < c`), together with antipodal trajectory attainment.
- `Papers.arxiv_2608_03827.interFrame_tab_acousticStress_bounds`,
  `Papers.arxiv_2608_03827.interFrame_tab_mildSteel_ratio_bounds`,
  `Papers.arxiv_2608_03827.interFrame_tab_mildSteel_log10_bounds`,
  `Papers.arxiv_2608_03827.logb_ten_6000_bounds`,
  `Papers.arxiv_2608_03827.interFrame_tab_exceeds_table2Materials`,
  `Papers.arxiv_2608_03827.interFrame_tab_impliedStrain_bounds`,
  `Papers.arxiv_2608_03827.interFrame_tab_velJump_gt_barWaveSpeed`,
  `Papers.arxiv_2608_03827.interFrame_computed_acousticStress_bounds`,
  `Papers.arxiv_2608_03827.interFrame_computed_mildSteel_log10_bounds`,
  `Papers.arxiv_2608_03827.interFrame_computed_impliedStrain_bounds`,
  `Papers.arxiv_2608_03827.interFrame_traj_attainment_estimates`: inter-frame estimates
  (`2.39 × 10¹² < σ_imp < 2.40 × 10¹² Pa`, `5990 < σ_imp / σ_U < 6000` for mild steel,
  `3.7 < log₁₀(σ_imp / σ_U) < 3.8`, implied strain `11.9 < ε < 12.0` with `c < Δv`, well beyond
  linear elasticity), together with antiparallel trajectory attainment.

## Source correspondence

Anchored to `Teleportation_RBEF.tex` (Section 6):
- `\label{eq:stressstrain}`, `\label{eq:hooke}` (Subsection 6.1):
  `normalStress`, `axialStrain`, `hookeStress`, `normalStress_mul_area`, `axialStrain_mul_length`,
  `hookeStress_div_youngsModulus`, `barElongation_of_hooke`, `hookeStress_le_yieldStrength_iff`,
  `yieldStrength_lt_hookeStress_iff`.
- `\label{tab:materials}` (Table 2):
  `ElasticMaterial`, `mildStructuralSteel`, `stainlessSteel304`, `aluminium6061T6`,
  `titanium6Al4V`, `table2Materials`, `table2Materials_props`, `table2Materials_yieldStrain_lt`.
- `\label{eq:acoustic}`, `\label{eq:strain}` (Subsection 6.2):
  `barWaveSpeed`, `acousticImpedance`, `acousticStress`, `impliedStrain`, `barWaveSpeed_sq`,
  `mul_barWaveSpeed_sq`, `mul_barWaveSpeed_eq_sqrt`, `acousticImpedance_eq_sqrt`,
  `acousticStress_eq_impedance_mul`, `acousticStress_eq_acousticImpedance_mul`,
  `acousticStress_div_youngsModulus_eq_ratio`, `acousticStress_div_youngsModulus`,
  `hookeStress_impliedStrain_eq_acousticStress`, `impliedStrain_lt_one_iff`,
  `one_le_impliedStrain_iff`.
- Same-Earth rotational estimate (Subsection 6.2, lines 861–881):
  `steelDensity`, `steelBarWaveSpeed_bounds`, `steelAcousticImpedance_bounds`,
  `sameEarth_tab_acousticStress_bounds`, `sameEarth_tab_mildSteel_ratio_bounds`,
  `sameEarth_tab_mildSteel_log10_bounds`, `sameEarth_tab_titanium_ratio_bounds`,
  `sameEarth_tab_exceeds_table2Materials`, `sameEarth_tab_impliedStrain_bounds`,
  `sameEarth_tab_impliedStrain_exceeds_yieldStrain`, `sameEarth_tab_velJump_lt_barWaveSpeed`,
  `sameEarth_rotational_acousticStress_bounds`, `sameEarth_rotational_mildSteel_ratio_bounds`,
  `sameEarth_rotational_titanium_ratio_bounds`, `sameEarth_rotational_exceeds_table2Materials`,
  `sameEarth_rotational_impliedStrain_bounds`, `sameEarth_traj_attainment_estimates`,
  `sameEarth_traj_acousticStress_le`.
- Inter-frame estimate and breakdown of linear elasticity (Subsection 6.2, lines 883–899;
  Subsection 6.3, lines 900–917):
  `interFrame_tab_acousticStress_bounds`, `interFrame_tab_mildSteel_ratio_bounds`,
  `interFrame_tab_mildSteel_log10_bounds`, `logb_ten_6000_bounds`,
  `interFrame_tab_exceeds_table2Materials`, `interFrame_tab_impliedStrain_bounds`,
  `interFrame_tab_velJump_gt_barWaveSpeed`, `interFrame_computed_acousticStress_bounds`,
  `interFrame_computed_mildSteel_ratio_bounds`, `interFrame_computed_mildSteel_log10_bounds`,
  `interFrame_computed_exceeds_table2Materials`, `interFrame_computed_impliedStrain_bounds`,
  `interFrame_traj_attainment_estimates`, `interFrame_traj_acousticStress_le`,
  `acousticStress_zero`, `impliedStrain_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_03827

noncomputable section

/-! ### Subsection 6.1: Stress, Strain, Hooke's Law, and Table 2 Materials -/

/-- Normal axial stress `σ = F / A` for axial force `F` and cross-sectional area `A`. -/
def normalStress (F A : ℝ) : ℝ := F / A

/-- Definitional unfolding of `normalStress`. -/
theorem normalStress_def (F A : ℝ) : normalStress F A = F / A := rfl

@[simp, grind =]
theorem normalStress_zero_force (A : ℝ) : normalStress 0 A = 0 := by
  rw [normalStress_def, zero_div]

/-- Force recovery from normal stress on a nonzero cross-section: `normalStress F A * A = F`. -/
theorem normalStress_mul_area {F A : ℝ} (hA : A ≠ 0) : normalStress F A * A = F := by
  rw [normalStress_def, div_mul_cancel₀ _ hA]

/-- Axial strain `ε = ΔL / L₀` for elongation `ΔL` and reference length `L₀`. -/
def axialStrain (ΔL L₀ : ℝ) : ℝ := ΔL / L₀

/-- Definitional unfolding of `axialStrain`. -/
theorem axialStrain_def (ΔL L₀ : ℝ) : axialStrain ΔL L₀ = ΔL / L₀ := rfl

@[simp, grind =]
theorem axialStrain_zero_elongation (L₀ : ℝ) : axialStrain 0 L₀ = 0 := by
  rw [axialStrain_def, zero_div]

/-- Elongation recovery from axial strain on nonzero length: `axialStrain ΔL L₀ * L₀ = ΔL`. -/
theorem axialStrain_mul_length {ΔL L₀ : ℝ} (hL : L₀ ≠ 0) : axialStrain ΔL L₀ * L₀ = ΔL := by
  rw [axialStrain_def, div_mul_cancel₀ _ hL]

/-- Hooke's linear-elastic stress–strain law `σ = E * ε`. -/
def hookeStress (E ε : ℝ) : ℝ := E * ε

/-- Definitional unfolding of `hookeStress`. -/
theorem hookeStress_def (E ε : ℝ) : hookeStress E ε = E * ε := rfl

@[simp, grind =]
theorem hookeStress_zero_strain (E : ℝ) : hookeStress E 0 = 0 := by
  rw [hookeStress_def, mul_zero]

/-- Strain recovery from Hooke's law for `E ≠ 0`: `hookeStress E ε / E = ε`. -/
theorem hookeStress_div_youngsModulus {E ε : ℝ} (hE : E ≠ 0) :
    hookeStress E ε / E = ε := by
  rw [hookeStress_def, mul_div_cancel_left₀ _ hE]

/-- Prismatic bar elongation implied by Hooke's law:
for nonzero `A`, `L₀`, and `E`, `F / A = E * (ΔL / L₀)` implies `ΔL = F * L₀ / (E * A)`. -/
theorem barElongation_of_hooke {F A ΔL L₀ E : ℝ} (hA : A ≠ 0) (hL : L₀ ≠ 0) (hE : E ≠ 0)
    (hhooke : normalStress F A = hookeStress E (axialStrain ΔL L₀)) :
    ΔL = F * L₀ / (E * A) := by
  rw [normalStress_def, hookeStress_def, axialStrain_def] at hhooke
  have h1 : F * L₀ = ΔL * (E * A) := by
    calc
      F * L₀ = (F / A) * A * L₀ := by rw [div_mul_cancel₀ _ hA]
      _ = (E * (ΔL / L₀)) * A * L₀ := by rw [hhooke]
      _ = ΔL * (E * A) := by field_simp
  rw [h1, mul_div_cancel_right₀ _ (mul_ne_zero hE hA)]

/-- Representative room-temperature, quasi-static elastic and strength properties of a structural
material, all expressed in SI pascals (`Pa`). -/
@[ext]
structure ElasticMaterial where
  /-- Young's modulus `E` (`Pa`). -/
  youngsModulus : ℝ
  /-- Yield stress `σ_Y` (`Pa`), upper limit of linear elasticity. -/
  yieldStrength : ℝ
  /-- Ultimate tensile strength `σ_U` (`Pa`), fracture threshold. -/
  ultimateStrength : ℝ

/-- Linear-elastic yield limit: for
`0 < m.youngsModulus`, Hooke's law stress does not exceed yield stress `σ_Y` iff strain does not
exceed yield strain `σ_Y / E`. -/
theorem hookeStress_le_yieldStrength_iff (m : ElasticMaterial) {ε : ℝ}
    (hE : 0 < m.youngsModulus) :
    hookeStress m.youngsModulus ε ≤ m.yieldStrength ↔
      ε ≤ m.yieldStrength / m.youngsModulus := by
  rw [hookeStress_def, mul_comm, le_div_iff₀ hE]

/-- Yield-threshold exceedance: for
`0 < m.youngsModulus`, Hooke's law stress exceeds `σ_Y` iff strain exceeds `σ_Y / E`. -/
theorem yieldStrength_lt_hookeStress_iff (m : ElasticMaterial) {ε : ℝ}
    (hE : 0 < m.youngsModulus) :
    m.yieldStrength < hookeStress m.youngsModulus ε ↔
      m.yieldStrength / m.youngsModulus < ε := by
  rw [hookeStress_def, mul_comm, div_lt_iff₀ hE]

/-- Structural steel (mild) from Table 2: `E = 200 GPa`, `σ_Y = 250 MPa`,
`σ_U = 400 MPa`. -/
def mildStructuralSteel : ElasticMaterial := ⟨200e9, 250e6, 400e6⟩

/-- Definitional unfolding of `mildStructuralSteel`. -/
theorem mildStructuralSteel_def :
    mildStructuralSteel = ⟨200e9, 250e6, 400e6⟩ := rfl

@[simp]
theorem mildStructuralSteel_youngsModulus : mildStructuralSteel.youngsModulus = 200e9 := rfl

@[simp]
theorem mildStructuralSteel_yieldStrength : mildStructuralSteel.yieldStrength = 250e6 := rfl

@[simp]
theorem mildStructuralSteel_ultimateStrength : mildStructuralSteel.ultimateStrength = 400e6 := rfl

/-- Stainless steel 304 from Table 2: `E = 193 GPa`, `σ_Y = 215 MPa`,
`σ_U = 505 MPa`. -/
def stainlessSteel304 : ElasticMaterial := ⟨193e9, 215e6, 505e6⟩

/-- Definitional unfolding of `stainlessSteel304`. -/
theorem stainlessSteel304_def :
    stainlessSteel304 = ⟨193e9, 215e6, 505e6⟩ := rfl

@[simp]
theorem stainlessSteel304_youngsModulus : stainlessSteel304.youngsModulus = 193e9 := rfl

@[simp]
theorem stainlessSteel304_yieldStrength : stainlessSteel304.yieldStrength = 215e6 := rfl

@[simp]
theorem stainlessSteel304_ultimateStrength : stainlessSteel304.ultimateStrength = 505e6 := rfl

/-- Aluminium alloy (6061-T6) from Table 2: `E = 69 GPa`,
`σ_Y = 276 MPa`, `σ_U = 310 MPa`. -/
def aluminium6061T6 : ElasticMaterial := ⟨69e9, 276e6, 310e6⟩

/-- Definitional unfolding of `aluminium6061T6`. -/
theorem aluminium6061T6_def :
    aluminium6061T6 = ⟨69e9, 276e6, 310e6⟩ := rfl

@[simp]
theorem aluminium6061T6_youngsModulus : aluminium6061T6.youngsModulus = 69e9 := rfl

@[simp]
theorem aluminium6061T6_yieldStrength : aluminium6061T6.yieldStrength = 276e6 := rfl

@[simp]
theorem aluminium6061T6_ultimateStrength : aluminium6061T6.ultimateStrength = 310e6 := rfl

/-- Titanium alloy (Ti-6Al-4V) from Table 2: `E = 114 GPa`,
`σ_Y = 880 MPa`, `σ_U = 950 MPa`. -/
def titanium6Al4V : ElasticMaterial := ⟨114e9, 880e6, 950e6⟩

/-- Definitional unfolding of `titanium6Al4V`. -/
theorem titanium6Al4V_def :
    titanium6Al4V = ⟨114e9, 880e6, 950e6⟩ := rfl

@[simp]
theorem titanium6Al4V_youngsModulus : titanium6Al4V.youngsModulus = 114e9 := rfl

@[simp]
theorem titanium6Al4V_yieldStrength : titanium6Al4V.yieldStrength = 880e6 := rfl

@[simp]
theorem titanium6Al4V_ultimateStrength : titanium6Al4V.ultimateStrength = 950e6 := rfl

/-- Complete list of the four representative structural materials in Table 2. -/
def table2Materials : List ElasticMaterial :=
  [mildStructuralSteel, stainlessSteel304, aluminium6061T6, titanium6Al4V]

/-- Definitional unfolding of `table2Materials`. -/
theorem table2Materials_def :
    table2Materials =
      [mildStructuralSteel, stainlessSteel304, aluminium6061T6, titanium6Al4V] := rfl

/-- Every material in Table 2 has strictly positive modulus and
strengths, satisfies `σ_Y < σ_U`, and has ultimate strength at most that of Ti-6Al-4V
(`950 MPa`). -/
theorem table2Materials_props :
    ∀ m ∈ table2Materials,
      0 < m.youngsModulus ∧ 0 < m.yieldStrength ∧ m.yieldStrength < m.ultimateStrength ∧
        m.ultimateStrength ≤ titanium6Al4V.ultimateStrength := by
  rw [table2Materials_def]
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> simp <;> norm_num

/-- Every material in Table 2 has linear-elastic yield strain
`σ_Y / E < 0.01`. -/
theorem table2Materials_yieldStrain_lt :
    ∀ m ∈ table2Materials, m.yieldStrength / m.youngsModulus < 0.01 := by
  rw [table2Materials_def]
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> simp <;> norm_num

/-- Reference density of structural steel `ρ = 7.85 × 10³ kg m⁻³` (Section 6.2). -/
def steelDensity : ℝ := 7.85e3

/-- Definitional unfolding of `steelDensity`. -/
theorem steelDensity_def : steelDensity = 7.85e3 := rfl

/-! ### Subsection 6.2: Acoustic Stress Estimate and Implied Strain -/

/-- Elastic longitudinal bar wave speed `c = √(E / ρ)`. -/
def barWaveSpeed (E ρ : ℝ) : ℝ := Real.sqrt (E / ρ)

/-- Definitional unfolding of `barWaveSpeed`. -/
theorem barWaveSpeed_def (E ρ : ℝ) : barWaveSpeed E ρ = Real.sqrt (E / ρ) := rfl

/-- Nonnegativity of `barWaveSpeed`. -/
theorem barWaveSpeed_nonneg (E ρ : ℝ) : 0 ≤ barWaveSpeed E ρ :=
  Real.sqrt_nonneg _

/-- Positivity of `barWaveSpeed` for positive Young's modulus `E > 0` and density `ρ > 0`. -/
theorem barWaveSpeed_pos {E ρ : ℝ} (hE : 0 < E) (hρ : 0 < ρ) : 0 < barWaveSpeed E ρ :=
  Real.sqrt_pos.mpr (div_pos hE hρ)

/-- Squared bar wave speed `c² = E / ρ` for `0 ≤ E` and `0 < ρ`. -/
theorem barWaveSpeed_sq {E ρ : ℝ} (hE : 0 ≤ E) (hρ : 0 < ρ) :
    (barWaveSpeed E ρ) ^ 2 = E / ρ := by
  rw [barWaveSpeed_def, Real.sq_sqrt (div_nonneg hE hρ.le)]

/-- Exact elastic modulus relation `ρ c² = E` for `0 ≤ E` and `0 < ρ`. -/
theorem mul_barWaveSpeed_sq {E ρ : ℝ} (hE : 0 ≤ E) (hρ : 0 < ρ) :
    ρ * (barWaveSpeed E ρ) ^ 2 = E := by
  rw [barWaveSpeed_sq hE hρ, mul_div_cancel₀ _ hρ.ne']

/-- Acoustic impedance `ρ c = ρ √(E / ρ)`. -/
def acousticImpedance (ρ E : ℝ) : ℝ := ρ * barWaveSpeed E ρ

/-- Definitional unfolding of `acousticImpedance`. -/
theorem acousticImpedance_def (ρ E : ℝ) : acousticImpedance ρ E = ρ * barWaveSpeed E ρ := rfl

/-- Exact identity `ρ c = √(ρ E)` for `0 ≤ E` and `0 ≤ ρ`. -/
theorem mul_barWaveSpeed_eq_sqrt {E ρ : ℝ} (hE : 0 ≤ E) (hρ : 0 ≤ ρ) :
    ρ * barWaveSpeed E ρ = Real.sqrt (ρ * E) := by
  rcases hρ.eq_or_lt with rfl | hρ_pos
  · simp
  · have hsqrt : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.mpr hρ_pos).ne'
    rw [barWaveSpeed_def, Real.sqrt_div hE ρ]
    calc
      ρ * (Real.sqrt E / Real.sqrt ρ)
        = (Real.sqrt ρ * Real.sqrt ρ) * (Real.sqrt E / Real.sqrt ρ) := by
            rw [Real.mul_self_sqrt hρ]
      _ = Real.sqrt ρ * Real.sqrt E := by
            rw [mul_assoc, mul_div_cancel₀ _ hsqrt]
      _ = Real.sqrt (ρ * E) := (Real.sqrt_mul hρ E).symm

/-- Acoustic impedance equals `√(ρ E)` for `0 ≤ ρ` and `0 ≤ E`. -/
theorem acousticImpedance_eq_sqrt {ρ E : ℝ} (hρ : 0 ≤ ρ) (hE : 0 ≤ E) :
    acousticImpedance ρ E = Real.sqrt (ρ * E) := by
  rw [acousticImpedance_def, mul_barWaveSpeed_eq_sqrt hE hρ]

/-- One-dimensional acoustic (Hugoniot) stress `σ_imp = √(ρ E) Δv`. -/
def acousticStress (ρ E Δv : ℝ) : ℝ := Real.sqrt (ρ * E) * Δv

/-- Definitional unfolding of `acousticStress`. -/
theorem acousticStress_def (ρ E Δv : ℝ) : acousticStress ρ E Δv = Real.sqrt (ρ * E) * Δv := rfl

@[simp, grind =]
theorem acousticStress_zero (ρ E : ℝ) : acousticStress ρ E 0 = 0 := by
  rw [acousticStress_def, mul_zero]

/-- Nonnegativity of `acousticStress` for `0 ≤ Δv`. -/
theorem acousticStress_nonneg {ρ E Δv : ℝ} (hΔv : 0 ≤ Δv) : 0 ≤ acousticStress ρ E Δv :=
  mul_nonneg (Real.sqrt_nonneg _) hΔv

/-- Monotonicity of `acousticStress` in the velocity jump `Δv`. -/
theorem acousticStress_mono {ρ E Δv₁ Δv₂ : ℝ} (h : Δv₁ ≤ Δv₂) :
    acousticStress ρ E Δv₁ ≤ acousticStress ρ E Δv₂ := by
  rw [acousticStress_def, acousticStress_def]
  exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

/-- Impedance form `σ_imp = ρ c Δv` of `\label{eq:acoustic}` for `0 ≤ ρ` and `0 ≤ E`. -/
theorem acousticStress_eq_impedance_mul {ρ E : ℝ} (hρ : 0 ≤ ρ) (hE : 0 ≤ E) (Δv : ℝ) :
    acousticStress ρ E Δv = ρ * barWaveSpeed E ρ * Δv := by
  rw [acousticStress_def, mul_barWaveSpeed_eq_sqrt hE hρ]

/-- Equivalent `acousticImpedance` product form `σ_imp = acousticImpedance ρ E * Δv` for
`0 ≤ ρ` and `0 ≤ E`. -/
theorem acousticStress_eq_acousticImpedance_mul {ρ E : ℝ} (hρ : 0 ≤ ρ) (hE : 0 ≤ E) (Δv : ℝ) :
    acousticStress ρ E Δv = acousticImpedance ρ E * Δv := by
  rw [acousticStress_eq_impedance_mul hρ hE, acousticImpedance_def]

/-- Implied strain `ε = Δv / c` corresponding to the acoustic stress estimate. -/
def impliedStrain (Δv E ρ : ℝ) : ℝ := Δv / barWaveSpeed E ρ

/-- Definitional unfolding of `impliedStrain`. -/
theorem impliedStrain_def (Δv E ρ : ℝ) : impliedStrain Δv E ρ = Δv / barWaveSpeed E ρ := rfl

@[simp, grind =]
theorem impliedStrain_zero (E ρ : ℝ) : impliedStrain 0 E ρ = 0 := by
  rw [impliedStrain_def, zero_div]

/-- Nonnegativity of `impliedStrain` for `0 ≤ Δv`. -/
theorem impliedStrain_nonneg {Δv E ρ : ℝ} (hΔv : 0 ≤ Δv) : 0 ≤ impliedStrain Δv E ρ :=
  div_nonneg hΔv (barWaveSpeed_nonneg E ρ)

/-- Monotonicity of `impliedStrain` in `Δv` for `0 < E` and `0 < ρ`. -/
theorem impliedStrain_mono {Δv₁ Δv₂ E ρ : ℝ} (hE : 0 < E) (hρ : 0 < ρ) (h : Δv₁ ≤ Δv₂) :
    impliedStrain Δv₁ E ρ ≤ impliedStrain Δv₂ E ρ := by
  rw [impliedStrain_def, impliedStrain_def]
  exact div_le_div_of_nonneg_right h (barWaveSpeed_pos hE hρ).le

/-- Middle algebraic cancellation in `\label{eq:strain}`:
`(ρ c Δv) / (ρ c²) = Δv / c` for `0 < E` and `0 < ρ`. -/
theorem acousticStress_div_youngsModulus_eq_ratio {ρ E : ℝ} (hρ : 0 < ρ) (hE : 0 < E) (Δv : ℝ) :
    (ρ * barWaveSpeed E ρ * Δv) / (ρ * (barWaveSpeed E ρ) ^ 2) = impliedStrain Δv E ρ := by
  have hc : barWaveSpeed E ρ ≠ 0 := (barWaveSpeed_pos hE hρ).ne'
  have hρne : ρ ≠ 0 := hρ.ne'
  rw [impliedStrain_def]
  field_simp

/-- Exact implied strain identity: for `0 < ρ` and `0 < E`,
`σ_imp / E = Δv / c`. -/
theorem acousticStress_div_youngsModulus {ρ E : ℝ} (hρ : 0 < ρ) (hE : 0 < E) (Δv : ℝ) :
    acousticStress ρ E Δv / E = impliedStrain Δv E ρ := by
  calc
    acousticStress ρ E Δv / E = (ρ * barWaveSpeed E ρ * Δv) / E := by
      rw [acousticStress_eq_impedance_mul hρ.le hE.le]
    _ = (ρ * barWaveSpeed E ρ * Δv) / (ρ * (barWaveSpeed E ρ) ^ 2) := by
      rw [mul_barWaveSpeed_sq hE.le hρ]
    _ = impliedStrain Δv E ρ := acousticStress_div_youngsModulus_eq_ratio hρ hE Δv

/-- Consistency of `\label{eq:hooke}`, and `\label{eq:strain}`:
`E * (Δv / c) = σ_imp` for `0 < ρ` and `0 < E`. -/
theorem hookeStress_impliedStrain_eq_acousticStress {ρ E : ℝ} (hρ : 0 < ρ) (hE : 0 < E)
    (Δv : ℝ) : hookeStress E (impliedStrain Δv E ρ) = acousticStress ρ E Δv := by
  rw [hookeStress_def, ← acousticStress_div_youngsModulus hρ hE, mul_div_cancel₀ _ hE.ne']

/-- Threshold characterization for implied strain: `ε ≤ ε₀ ↔ Δv ≤ ε₀ c` when `0 < E`, `0 < ρ`. -/
theorem impliedStrain_le_iff {Δv E ρ ε₀ : ℝ} (hE : 0 < E) (hρ : 0 < ρ) :
    impliedStrain Δv E ρ ≤ ε₀ ↔ Δv ≤ ε₀ * barWaveSpeed E ρ := by
  rw [impliedStrain_def, div_le_iff₀ (barWaveSpeed_pos hE hρ)]

/-- Small-strain self-consistency threshold: `ε < 1 ↔ Δv < c` for `0 < E`
and `0 < ρ`. -/
theorem impliedStrain_lt_one_iff {Δv E ρ : ℝ} (hE : 0 < E) (hρ : 0 < ρ) :
    impliedStrain Δv E ρ < 1 ↔ Δv < barWaveSpeed E ρ := by
  rw [impliedStrain_def, div_lt_one (barWaveSpeed_pos hE hρ)]

/-- Breakdown characterization `1 ≤ ε ↔ c ≤ Δv` for `0 < E` and `0 < ρ`. -/
theorem one_le_impliedStrain_iff {Δv E ρ : ℝ} (hE : 0 < E) (hρ : 0 < ρ) :
    1 ≤ impliedStrain Δv E ρ ↔ barWaveSpeed E ρ ≤ Δv := by
  rw [impliedStrain_def, one_le_div (barWaveSpeed_pos hE hρ)]

/-! ### Numerical Estimates and Linear-Elasticity Breakdown (Section 6.2) -/

private lemma mul_lt_mul_of_mem {a Z c b Δv d : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hZlo : a < Z) (hZhi : Z < c) (hlo : b ≤ Δv) (hhi : Δv ≤ d) :
    a * b < Z * Δv ∧ Z * Δv < c * d := by
  have hZpos : 0 < Z := ha.trans_lt hZlo
  have hΔvpos : 0 < Δv := hb.trans_le hlo
  have hcpos : 0 < c := hZpos.trans hZhi
  refine ⟨?_, ?_⟩
  · exact (mul_lt_mul_of_pos_right hZlo hb).trans_le (mul_le_mul_of_nonneg_left hlo hZpos.le)
  · exact (mul_lt_mul_of_pos_right hZhi hΔvpos).trans_le (mul_le_mul_of_nonneg_left hhi hcpos.le)

/-- Tight two-sided numerical bracket for the longitudinal bar wave speed in mild steel:
`5.047 × 10³ < c < 5.048 × 10³ m s⁻¹`. -/
theorem steelBarWaveSpeed_tight_bounds :
    5.047e3 < barWaveSpeed mildStructuralSteel.youngsModulus steelDensity ∧
      barWaveSpeed mildStructuralSteel.youngsModulus steelDensity < 5.048e3 := by
  rw [barWaveSpeed_def, mildStructuralSteel_youngsModulus, steelDensity_def]
  refine ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

/-- Steel longitudinal bar wave speed `c ≈ 5.05 × 10³ m s⁻¹` (`5.04 × 10³ < c < 5.05 × 10³`). -/
theorem steelBarWaveSpeed_bounds :
    5.04e3 < barWaveSpeed mildStructuralSteel.youngsModulus steelDensity ∧
      barWaveSpeed mildStructuralSteel.youngsModulus steelDensity < 5.05e3 := by
  have h := steelBarWaveSpeed_tight_bounds
  exact ⟨by linarith, by linarith⟩

/-- Two-sided bracket `3.962 × 10⁷ < √(ρ E) < 3.963 × 10⁷` for steel acoustic impedance. -/
theorem steelAcousticImpedance_sqrt_bounds :
    3.962e7 < Real.sqrt (steelDensity * mildStructuralSteel.youngsModulus) ∧
      Real.sqrt (steelDensity * mildStructuralSteel.youngsModulus) < 3.963e7 := by
  rw [steelDensity_def, mildStructuralSteel_youngsModulus]
  refine ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

/-- Two-sided bracket `3.962 × 10⁷ < ρ c < 3.963 × 10⁷ kg m⁻² s⁻¹` for steel acoustic
impedance. -/
theorem steelAcousticImpedance_bounds :
    3.962e7 < acousticImpedance steelDensity mildStructuralSteel.youngsModulus ∧
      acousticImpedance steelDensity mildStructuralSteel.youngsModulus < 3.963e7 := by
  rw [acousticImpedance_eq_sqrt (by rw [steelDensity_def]; norm_num)
    (by rw [mildStructuralSteel_youngsModulus]; norm_num)]
  exact steelAcousticImpedance_sqrt_bounds

/-- Parametric same-Earth acoustic stress bracket: for any `9.30 × 10² ≤ Δv ≤ 9.31 × 10² m s⁻¹`,
`3.68 × 10¹⁰ < σ_imp < 3.69 × 10¹⁰ Pa`. -/
theorem sameEarth_acousticStress_bounds_of_velJump_mem {Δv : ℝ}
    (hlo : 9.30e2 ≤ Δv) (hhi : Δv ≤ 9.31e2) :
    3.68e10 < acousticStress steelDensity mildStructuralSteel.youngsModulus Δv ∧
      acousticStress steelDensity mildStructuralSteel.youngsModulus Δv < 3.69e10 := by
  have hZ := steelAcousticImpedance_sqrt_bounds
  have hm := mul_lt_mul_of_mem (by norm_num) (by norm_num) hZ.1 hZ.2 hlo hhi
  rw [acousticStress_def]
  exact ⟨by linarith, by linarith⟩

/-- Parametric mild-steel strength ratio in the same-Earth regime (`90 < σ_imp / σ_U < 95`). -/
theorem sameEarth_mildSteel_ratio_bounds_of_velJump_mem {Δv : ℝ}
    (hlo : 9.30e2 ≤ Δv) (hhi : Δv ≤ 9.31e2) :
    90 < acousticStress steelDensity mildStructuralSteel.youngsModulus Δv /
        mildStructuralSteel.ultimateStrength ∧
      acousticStress steelDensity mildStructuralSteel.youngsModulus Δv /
        mildStructuralSteel.ultimateStrength < 95 := by
  have hσ := sameEarth_acousticStress_bounds_of_velJump_mem hlo hhi
  rw [mildStructuralSteel_ultimateStrength]
  exact ⟨by linarith, by linarith⟩

/-- Parametric titanium-alloy strength ratio in the same-Earth regime (`38 < σ_imp / σ_U < 40`). -/
theorem sameEarth_titanium_ratio_bounds_of_velJump_mem {Δv : ℝ}
    (hlo : 9.30e2 ≤ Δv) (hhi : Δv ≤ 9.31e2) :
    38 < acousticStress steelDensity mildStructuralSteel.youngsModulus Δv /
        titanium6Al4V.ultimateStrength ∧
      acousticStress steelDensity mildStructuralSteel.youngsModulus Δv /
        titanium6Al4V.ultimateStrength < 40 := by
  have hσ := sameEarth_acousticStress_bounds_of_velJump_mem hlo hhi
  rw [titanium6Al4V_ultimateStrength]
  exact ⟨by linarith, by linarith⟩

/-- Parametric same-Earth implied strain bracket (`0.18 < ε < 0.19`). -/
theorem sameEarth_impliedStrain_bounds_of_velJump_mem {Δv : ℝ}
    (hlo : 9.30e2 ≤ Δv) (hhi : Δv ≤ 9.31e2) :
    0.18 < impliedStrain Δv mildStructuralSteel.youngsModulus steelDensity ∧
      impliedStrain Δv mildStructuralSteel.youngsModulus steelDensity < 0.19 := by
  have hc := steelBarWaveSpeed_tight_bounds
  have hc_pos : 0 < barWaveSpeed mildStructuralSteel.youngsModulus steelDensity := by linarith
  rw [impliedStrain_def, lt_div_iff₀ hc_pos, div_lt_iff₀ hc_pos]
  exact ⟨by linarith, by linarith⟩

/-- Tight parametric inter-frame acoustic stress bracket: for any
`6.049 × 10⁴ ≤ Δv ≤ 6.050 × 10⁴ m s⁻¹`, `2.3966 × 10¹² < σ_imp < 2.3977 × 10¹² Pa`. -/
theorem interFrame_acousticStress_tight_bounds_of_velJump_mem {Δv : ℝ}
    (hlo : 6.049e4 ≤ Δv) (hhi : Δv ≤ 6.050e4) :
    2.3966e12 < acousticStress steelDensity mildStructuralSteel.youngsModulus Δv ∧
      acousticStress steelDensity mildStructuralSteel.youngsModulus Δv < 2.3977e12 := by
  have hZ := steelAcousticImpedance_sqrt_bounds
  have hm := mul_lt_mul_of_mem (by norm_num) (by norm_num) hZ.1 hZ.2 hlo hhi
  rw [acousticStress_def]
  exact ⟨by linarith, by linarith⟩

/-- Parametric inter-frame acoustic stress bracket: `2.39 × 10¹² < σ_imp < 2.40 × 10¹² Pa`. -/
theorem interFrame_acousticStress_bounds_of_velJump_mem {Δv : ℝ}
    (hlo : 6.049e4 ≤ Δv) (hhi : Δv ≤ 6.050e4) :
    2.39e12 < acousticStress steelDensity mildStructuralSteel.youngsModulus Δv ∧
      acousticStress steelDensity mildStructuralSteel.youngsModulus Δv < 2.40e12 := by
  have hσ := interFrame_acousticStress_tight_bounds_of_velJump_mem hlo hhi
  exact ⟨by linarith, by linarith⟩

/-- Parametric mild-steel strength ratio in the inter-frame regime (`5990 < σ_imp / σ_U < 6000`). -/
theorem interFrame_mildSteel_ratio_bounds_of_velJump_mem {Δv : ℝ}
    (hlo : 6.049e4 ≤ Δv) (hhi : Δv ≤ 6.050e4) :
    5990 < acousticStress steelDensity mildStructuralSteel.youngsModulus Δv /
        mildStructuralSteel.ultimateStrength ∧
      acousticStress steelDensity mildStructuralSteel.youngsModulus Δv /
        mildStructuralSteel.ultimateStrength < 6000 := by
  have hσ := interFrame_acousticStress_tight_bounds_of_velJump_mem hlo hhi
  rw [mildStructuralSteel_ultimateStrength]
  exact ⟨by linarith, by linarith⟩

private lemma logb_ten_bounds_of_pow {r a b : ℝ} {k m n : ℕ}
    (hlo : a ≤ r) (hhi : r ≤ b) (hapos : 0 ≤ a) (hrpos : 0 < r) (hk : k ≠ 0)
    (h10lo : (10 : ℝ) ^ m < a ^ k) (h10hi : b ^ k < (10 : ℝ) ^ n) :
    (m : ℝ) / (k : ℝ) < Real.logb 10 r ∧ Real.logb 10 r < (n : ℝ) / (k : ℝ) := by
  have h10m : (10 : ℝ) ^ m < r ^ k := h10lo.trans_le (pow_le_pow_left₀ hapos hlo k)
  have h10n : r ^ k < (10 : ℝ) ^ n := (pow_le_pow_left₀ hrpos.le hhi k).trans_lt h10hi
  have hlogm : Real.logb 10 ((10 : ℝ) ^ m) = m := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hlogn : Real.logb 10 ((10 : ℝ) ^ n) = n := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hlt1 : (m : ℝ) < (k : ℝ) * Real.logb 10 r := by
    have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 10) (by positivity) h10m
    rwa [hlogm, Real.logb_pow] at h
  have hlt2 : (k : ℝ) * Real.logb 10 r < (n : ℝ) := by
    have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 10) (pow_pos hrpos k) h10n
    rwa [hlogn, Real.logb_pow] at h
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  exact ⟨(div_lt_iff₀ hkpos).mpr (by linarith), (lt_div_iff₀ hkpos).mpr (by linarith)⟩

/-- Base-10 logarithm bracket `3.7 < log₁₀ r < 3.8` for any `5990 ≤ r ≤ 6000`. -/
theorem logb_ten_bounds_of_mem {r : ℝ} (hlo : 5990 ≤ r) (hhi : r ≤ 6000) :
    3.7 < Real.logb 10 r ∧ Real.logb 10 r < 3.8 := by
  have h := logb_ten_bounds_of_pow hlo hhi (by norm_num) (by linarith) (by omega : 10 ≠ 0)
    (by norm_num : (10 : ℝ) ^ 37 < (5990 : ℝ) ^ 10)
    (by norm_num : (6000 : ℝ) ^ 10 < (10 : ℝ) ^ 38)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Parametric inter-frame implied strain bracket (`11.9 < ε < 12.0`). -/
theorem interFrame_impliedStrain_bounds_of_velJump_mem {Δv : ℝ}
    (hlo : 6.049e4 ≤ Δv) (hhi : Δv ≤ 6.050e4) :
    11.9 < impliedStrain Δv mildStructuralSteel.youngsModulus steelDensity ∧
      impliedStrain Δv mildStructuralSteel.youngsModulus steelDensity < 12.0 := by
  have hc := steelBarWaveSpeed_tight_bounds
  have hc_pos : 0 < barWaveSpeed mildStructuralSteel.youngsModulus steelDensity := by linarith
  rw [impliedStrain_def, lt_div_iff₀ hc_pos, div_lt_iff₀ hc_pos]
  exact ⟨by linarith, by linarith⟩

private lemma two_mul_earthEquatorialSpeedTab_mem :
    9.30e2 ≤ 2 * earthEquatorialSpeedTab ∧ 2 * earthEquatorialSpeedTab ≤ 9.31e2 := by
  rw [two_mul_earthEquatorialSpeedTab_eq]
  norm_num

private lemma two_mul_earthSiderealOmega_mul_radius_mem :
    9.30e2 ≤ 2 * (earthSiderealOmega * earthEquatorialRadius) ∧
      2 * (earthSiderealOmega * earthEquatorialRadius) ≤ 9.31e2 := by
  rw [earthSiderealOmega_def, earthEquatorialRadius_def]
  norm_num

private lemma two_mul_earthTotalSpeedTab_mem :
    6.049e4 ≤ 2 * (earthOrbitalSpeedTab + earthEquatorialSpeedTab) ∧
      2 * (earthOrbitalSpeedTab + earthEquatorialSpeedTab) ≤ 6.050e4 := by
  rw [two_mul_earthTotalSpeedTab_eq]
  norm_num

private lemma two_mul_earthTotalSpeed_mem :
    6.049e4 ≤ 2 * (earthOrbitalOmega * earthOrbitRadius +
        earthSiderealOmega * earthEquatorialRadius) ∧
      2 * (earthOrbitalOmega * earthOrbitRadius +
        earthSiderealOmega * earthEquatorialRadius) ≤ 6.050e4 := by
  rw [earthOrbitalOmega_def, earthOrbitRadius_def, earthSiderealOmega_def,
    earthEquatorialRadius_def]
  norm_num

private lemma exceeds_table2Materials_of_gt {σ : ℝ} (hσ : 950e6 < σ) :
    ∀ m ∈ table2Materials, m.yieldStrength < σ ∧ m.ultimateStrength < σ := by
  intro m hm
  have hprop := table2Materials_props m hm
  rw [titanium6Al4V_ultimateStrength] at hprop
  exact ⟨hprop.2.2.1.trans (hprop.2.2.2.trans_lt hσ), hprop.2.2.2.trans_lt hσ⟩

/-! #### Same-Earth (Rotational) Numerical Case -/

/-- Same-Earth rotational acoustic stress using Table 1 equatorial speed `2 v_r`:
`3.68 × 10¹⁰ < σ_imp < 3.69 × 10¹⁰ Pa` (`3.68 × 10⁴ < σ_imp (MPa) < 3.69 × 10⁴`). -/
theorem sameEarth_tab_acousticStress_bounds :
    let σ := acousticStress steelDensity mildStructuralSteel.youngsModulus
      (2 * earthEquatorialSpeedTab)
    (3.68e10 < σ ∧ σ < 3.69e10) ∧ (3.68e4 < σ / 1e6 ∧ σ / 1e6 < 3.69e4) := by
  have h := sameEarth_acousticStress_bounds_of_velJump_mem
    two_mul_earthEquatorialSpeedTab_mem.1 two_mul_earthEquatorialSpeedTab_mem.2
  exact ⟨h, ⟨by linarith, by linarith⟩⟩

/-- Same-Earth rotational stress exceeds mild steel ultimate strength by `~90×`
(`90 < σ_imp / σ_U < 95`). -/
theorem sameEarth_tab_mildSteel_ratio_bounds :
    90 < acousticStress steelDensity mildStructuralSteel.youngsModulus
        (2 * earthEquatorialSpeedTab) / mildStructuralSteel.ultimateStrength ∧
      acousticStress steelDensity mildStructuralSteel.youngsModulus
        (2 * earthEquatorialSpeedTab) / mildStructuralSteel.ultimateStrength < 95 :=
  sameEarth_mildSteel_ratio_bounds_of_velJump_mem
    two_mul_earthEquatorialSpeedTab_mem.1 two_mul_earthEquatorialSpeedTab_mem.2

/-- Same-Earth rotational mild-steel stress ratio spans roughly two orders of magnitude
(`1.9 < log₁₀(σ_imp / σ_U) < 2.0`). -/
theorem sameEarth_tab_mildSteel_log10_bounds :
    1.9 < Real.logb 10 (acousticStress steelDensity mildStructuralSteel.youngsModulus
        (2 * earthEquatorialSpeedTab) / mildStructuralSteel.ultimateStrength) ∧
      Real.logb 10 (acousticStress steelDensity mildStructuralSteel.youngsModulus
        (2 * earthEquatorialSpeedTab) / mildStructuralSteel.ultimateStrength) < 2.0 := by
  have hr := sameEarth_tab_mildSteel_ratio_bounds
  have h := logb_ten_bounds_of_pow hr.1.le hr.2.le (by norm_num) (by linarith) (by omega : 10 ≠ 0)
    (by norm_num : (10 : ℝ) ^ 19 < (90 : ℝ) ^ 10)
    (by norm_num : (95 : ℝ) ^ 10 < (10 : ℝ) ^ 20)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Same-Earth rotational stress exceeds Ti-6Al-4V ultimate strength by a factor of order tens
(`38 < σ_imp / σ_U < 40`). -/
theorem sameEarth_tab_titanium_ratio_bounds :
    38 < acousticStress steelDensity mildStructuralSteel.youngsModulus
        (2 * earthEquatorialSpeedTab) / titanium6Al4V.ultimateStrength ∧
      acousticStress steelDensity mildStructuralSteel.youngsModulus
        (2 * earthEquatorialSpeedTab) / titanium6Al4V.ultimateStrength < 40 :=
  sameEarth_titanium_ratio_bounds_of_velJump_mem
    two_mul_earthEquatorialSpeedTab_mem.1 two_mul_earthEquatorialSpeedTab_mem.2

/-- Same-Earth rotational acoustic stress exceeds both yield strength and ultimate tensile strength
of every representative material in Table 2. -/
theorem sameEarth_tab_exceeds_table2Materials :
    ∀ m ∈ table2Materials,
      m.yieldStrength < acousticStress steelDensity mildStructuralSteel.youngsModulus
        (2 * earthEquatorialSpeedTab) ∧
      m.ultimateStrength < acousticStress steelDensity mildStructuralSteel.youngsModulus
        (2 * earthEquatorialSpeedTab) :=
  exceeds_table2Materials_of_gt (by linarith [sameEarth_tab_acousticStress_bounds.1.1])

/-- Same-Earth rotational implied strain `0.18 < ε < 0.19` (`≈ 0.18`), well beyond small-strain
linear elasticity yet below `ε = 1`. -/
theorem sameEarth_tab_impliedStrain_bounds :
    0.18 < impliedStrain (2 * earthEquatorialSpeedTab)
        mildStructuralSteel.youngsModulus steelDensity ∧
      impliedStrain (2 * earthEquatorialSpeedTab)
        mildStructuralSteel.youngsModulus steelDensity < 0.19 :=
  sameEarth_impliedStrain_bounds_of_velJump_mem
    two_mul_earthEquatorialSpeedTab_mem.1 two_mul_earthEquatorialSpeedTab_mem.2

/-- Same-Earth rotational implied strain exceeds the yield strain `σ_Y / E` of every material in
Table 2. -/
theorem sameEarth_tab_impliedStrain_exceeds_yieldStrain :
    ∀ m ∈ table2Materials,
      m.yieldStrength / m.youngsModulus <
        impliedStrain (2 * earthEquatorialSpeedTab)
          mildStructuralSteel.youngsModulus steelDensity := by
  intro m hm
  exact (table2Materials_yieldStrain_lt m hm).trans
    (by linarith [sameEarth_tab_impliedStrain_bounds.1])

/-- In the same-Earth rotational case, `Δv < c` (`ε < 1`) holds, showing the acoustic regime is
physically subsonic relative to the elastic bar speed even though metals yield and fracture. -/
theorem sameEarth_tab_velJump_lt_barWaveSpeed :
    2 * earthEquatorialSpeedTab <
      barWaveSpeed mildStructuralSteel.youngsModulus steelDensity := by
  rw [← impliedStrain_lt_one_iff (by rw [mildStructuralSteel_youngsModulus]; norm_num)
    (by rw [steelDensity_def]; norm_num)]
  linarith [sameEarth_tab_impliedStrain_bounds.2]

/-- Same-Earth rotational acoustic stress using Table 1 angular speed `2 ω R_⊕`:
`3.68 × 10¹⁰ < σ_imp < 3.69 × 10¹⁰ Pa`. -/
theorem sameEarth_rotational_acousticStress_bounds :
    3.68e10 < acousticStress steelDensity mildStructuralSteel.youngsModulus
        (2 * (earthSiderealOmega * earthEquatorialRadius)) ∧
      acousticStress steelDensity mildStructuralSteel.youngsModulus
        (2 * (earthSiderealOmega * earthEquatorialRadius)) < 3.69e10 :=
  sameEarth_acousticStress_bounds_of_velJump_mem
    two_mul_earthSiderealOmega_mul_radius_mem.1 two_mul_earthSiderealOmega_mul_radius_mem.2

/-- Same-Earth rotational stress ratio to mild steel ultimate strength using `2 ω R_⊕`:
`90 < σ_imp / σ_U < 95`. -/
theorem sameEarth_rotational_mildSteel_ratio_bounds :
    90 < acousticStress steelDensity mildStructuralSteel.youngsModulus
        (2 * (earthSiderealOmega * earthEquatorialRadius)) /
        mildStructuralSteel.ultimateStrength ∧
      acousticStress steelDensity mildStructuralSteel.youngsModulus
        (2 * (earthSiderealOmega * earthEquatorialRadius)) /
        mildStructuralSteel.ultimateStrength < 95 :=
  sameEarth_mildSteel_ratio_bounds_of_velJump_mem
    two_mul_earthSiderealOmega_mul_radius_mem.1 two_mul_earthSiderealOmega_mul_radius_mem.2

/-- Same-Earth rotational stress ratio to Ti-6Al-4V ultimate strength using `2 ω R_⊕`:
`38 < σ_imp / σ_U < 40`. -/
theorem sameEarth_rotational_titanium_ratio_bounds :
    38 < acousticStress steelDensity mildStructuralSteel.youngsModulus
        (2 * (earthSiderealOmega * earthEquatorialRadius)) /
        titanium6Al4V.ultimateStrength ∧
      acousticStress steelDensity mildStructuralSteel.youngsModulus
        (2 * (earthSiderealOmega * earthEquatorialRadius)) /
        titanium6Al4V.ultimateStrength < 40 :=
  sameEarth_titanium_ratio_bounds_of_velJump_mem
    two_mul_earthSiderealOmega_mul_radius_mem.1 two_mul_earthSiderealOmega_mul_radius_mem.2

/-- Same-Earth rotational stress using `2 ω R_⊕` exceeds yield and ultimate strengths of every
Table 2 material. -/
theorem sameEarth_rotational_exceeds_table2Materials :
    ∀ m ∈ table2Materials,
      m.yieldStrength < acousticStress steelDensity mildStructuralSteel.youngsModulus
        (2 * (earthSiderealOmega * earthEquatorialRadius)) ∧
      m.ultimateStrength < acousticStress steelDensity mildStructuralSteel.youngsModulus
        (2 * (earthSiderealOmega * earthEquatorialRadius)) :=
  exceeds_table2Materials_of_gt (by linarith [sameEarth_rotational_acousticStress_bounds.1])

/-- Same-Earth rotational implied strain using `2 ω R_⊕`: `0.18 < ε < 0.19`. -/
theorem sameEarth_rotational_impliedStrain_bounds :
    0.18 < impliedStrain (2 * (earthSiderealOmega * earthEquatorialRadius))
        mildStructuralSteel.youngsModulus steelDensity ∧
      impliedStrain (2 * (earthSiderealOmega * earthEquatorialRadius))
        mildStructuralSteel.youngsModulus steelDensity < 0.19 :=
  sameEarth_impliedStrain_bounds_of_velJump_mem
    two_mul_earthSiderealOmega_mul_radius_mem.1 two_mul_earthSiderealOmega_mul_radius_mem.2

/-- Trajectory-level same-Earth acoustic stress upper bound (`\label{eq:samebound}`, Section 6.2):
any two-branch Table 1 same-Earth trajectory satisfies `σ_imp < 3.69 × 10¹⁰ Pa` and
`ε < 0.19`. -/
theorem sameEarth_traj_acousticStress_le (t₀ φL φR : ℝ) :
    let γ := twoBranchEarthTraj t₀ earthOrbitRadius earthOrbitalOmega
      earthEquatorialRadius earthSiderealOmega φL earthOrbitRadius earthOrbitalOmega
      earthEquatorialRadius earthSiderealOmega φR
    acousticStress steelDensity mildStructuralSteel.youngsModulus ‖velJump γ t₀‖ < 3.69e10 ∧
      impliedStrain ‖velJump γ t₀‖ mildStructuralSteel.youngsModulus steelDensity < 0.19 := by
  intro γ
  have hbd := norm_velJump_sameEarth_twoBranchEarthTraj_le t₀ earthOrbitRadius earthOrbitalOmega
    earthEquatorialRadius earthSiderealOmega φL φR
  have hω : |earthSiderealOmega| = earthSiderealOmega := by
    rw [earthSiderealOmega_def]
    norm_num
  have hR : |earthEquatorialRadius| = earthEquatorialRadius := by
    rw [earthEquatorialRadius_def]
    norm_num
  rw [hω, hR, mul_assoc] at hbd
  refine ⟨?_, ?_⟩
  · exact (acousticStress_mono hbd).trans_lt sameEarth_rotational_acousticStress_bounds.2
  · exact (impliedStrain_mono (by rw [mildStructuralSteel_youngsModulus]; norm_num)
      (by rw [steelDensity_def]; norm_num) hbd).trans_lt sameEarth_rotational_impliedStrain_bounds.2

/-- Trajectory-level antipodal same-Earth attainment of the Section 6.2 deformation estimates: the
antipodal equatorial jump from `EarthTrajectory` is a genuine teleportation event attaining
`3.68 × 10¹⁰ < σ_imp < 3.69 × 10¹⁰ Pa`, `0.18 < ε < 0.19`, and failure of all Table 2
materials. -/
theorem sameEarth_traj_attainment_estimates :
    let γ := twoBranchEarthTraj 0 earthOrbitRadius earthOrbitalOmega
      earthEquatorialRadius earthSiderealOmega Real.pi earthOrbitRadius earthOrbitalOmega
      earthEquatorialRadius earthSiderealOmega 0
    let σ := acousticStress steelDensity mildStructuralSteel.youngsModulus ‖velJump γ 0‖
    let ε := impliedStrain ‖velJump γ 0‖ mildStructuralSteel.youngsModulus steelDensity
    TeleportsAt Set.univ 0 γ ∧
      (3.68e10 < σ ∧ σ < 3.69e10) ∧
      (0.18 < ε ∧ ε < 0.19) ∧
      (∀ m ∈ table2Materials, m.ultimateStrength < σ) := by
  intro γ σ ε
  have hω : 0 ≤ earthSiderealOmega := by rw [earthSiderealOmega_def]; norm_num
  have hR : 0 < earthEquatorialRadius := by rw [earthEquatorialRadius_def]; norm_num
  obtain ⟨hT, hvel⟩ := sameEarth_antipodal_traj_attainment earthOrbitRadius earthOrbitalOmega hω hR
  have hσ : σ = acousticStress steelDensity mildStructuralSteel.youngsModulus
      (2 * (earthSiderealOmega * earthEquatorialRadius)) := by
    dsimp [σ]
    rw [hvel, mul_assoc]
  have hε : ε = impliedStrain (2 * (earthSiderealOmega * earthEquatorialRadius))
      mildStructuralSteel.youngsModulus steelDensity := by
    dsimp [ε]
    rw [hvel, mul_assoc]
  refine ⟨hT, hσ ▸ sameEarth_rotational_acousticStress_bounds,
    hε ▸ sameEarth_rotational_impliedStrain_bounds, ?_⟩
  intro m hm
  rw [hσ]
  exact (sameEarth_rotational_exceeds_table2Materials m hm).2

/-! #### Inter-Frame Numerical Case and Linear-Elasticity Breakdown -/

/-- Inter-frame acoustic stress using Table 1 speeds `2 (v_o + v_r)`:
`2.39 × 10¹² < σ_imp < 2.40 × 10¹² Pa` (`2.39 × 10⁶ < σ_imp (MPa) < 2.40 × 10⁶`). -/
theorem interFrame_tab_acousticStress_bounds :
    let σ := acousticStress steelDensity mildStructuralSteel.youngsModulus
      (2 * (earthOrbitalSpeedTab + earthEquatorialSpeedTab))
    (2.39e12 < σ ∧ σ < 2.40e12) ∧ (2.39e6 < σ / 1e6 ∧ σ / 1e6 < 2.40e6) := by
  have h := interFrame_acousticStress_bounds_of_velJump_mem
    two_mul_earthTotalSpeedTab_mem.1 two_mul_earthTotalSpeedTab_mem.2
  exact ⟨h, ⟨by linarith, by linarith⟩⟩

/-- Inter-frame stress ratio to mild steel ultimate strength (`5990 < σ_imp / σ_U < 6000`). -/
theorem interFrame_tab_mildSteel_ratio_bounds :
    5990 < acousticStress steelDensity mildStructuralSteel.youngsModulus
        (2 * (earthOrbitalSpeedTab + earthEquatorialSpeedTab)) /
        mildStructuralSteel.ultimateStrength ∧
      acousticStress steelDensity mildStructuralSteel.youngsModulus
        (2 * (earthOrbitalSpeedTab + earthEquatorialSpeedTab)) /
        mildStructuralSteel.ultimateStrength < 6000 :=
  interFrame_mildSteel_ratio_bounds_of_velJump_mem
    two_mul_earthTotalSpeedTab_mem.1 two_mul_earthTotalSpeedTab_mem.2

/-- Order-of-magnitude logarithm (`\log_{10}`) for the inter-frame mild-steel stress ratio:
`3.7 < log₁₀(σ_imp / σ_U) < 3.8`. -/
theorem interFrame_tab_mildSteel_log10_bounds :
    3.7 < Real.logb 10 (acousticStress steelDensity mildStructuralSteel.youngsModulus
        (2 * (earthOrbitalSpeedTab + earthEquatorialSpeedTab)) /
        mildStructuralSteel.ultimateStrength) ∧
      Real.logb 10 (acousticStress steelDensity mildStructuralSteel.youngsModulus
        (2 * (earthOrbitalSpeedTab + earthEquatorialSpeedTab)) /
        mildStructuralSteel.ultimateStrength) < 3.8 :=
  logb_ten_bounds_of_mem interFrame_tab_mildSteel_ratio_bounds.1.le
    interFrame_tab_mildSteel_ratio_bounds.2.le

/-- Paper benchmark logarithm `3.7 < log₁₀(6000) < 3.8` (`\log_{10}(6000) \approx 3.8`). -/
theorem logb_ten_6000_bounds :
    3.7 < Real.logb 10 6000 ∧ Real.logb 10 6000 < 3.8 :=
  logb_ten_bounds_of_mem (by norm_num) (by norm_num)

/-- Inter-frame acoustic stress exceeds yield and ultimate strengths of every material in Table
2. -/
theorem interFrame_tab_exceeds_table2Materials :
    ∀ m ∈ table2Materials,
      m.yieldStrength < acousticStress steelDensity mildStructuralSteel.youngsModulus
        (2 * (earthOrbitalSpeedTab + earthEquatorialSpeedTab)) ∧
      m.ultimateStrength < acousticStress steelDensity mildStructuralSteel.youngsModulus
        (2 * (earthOrbitalSpeedTab + earthEquatorialSpeedTab)) :=
  exceeds_table2Materials_of_gt (by linarith [interFrame_tab_acousticStress_bounds.1.1])

/-- Inter-frame implied strain `11.9 < ε < 12.0` (`≈ 12`, about `1200%`), completely outside
small-strain linear elasticity (`1 < ε`). -/
theorem interFrame_tab_impliedStrain_bounds :
    11.9 < impliedStrain (2 * (earthOrbitalSpeedTab + earthEquatorialSpeedTab))
        mildStructuralSteel.youngsModulus steelDensity ∧
      impliedStrain (2 * (earthOrbitalSpeedTab + earthEquatorialSpeedTab))
        mildStructuralSteel.youngsModulus steelDensity < 12.0 :=
  interFrame_impliedStrain_bounds_of_velJump_mem
    two_mul_earthTotalSpeedTab_mem.1 two_mul_earthTotalSpeedTab_mem.2

/-- In the inter-frame case, `c < Δv` (and `1 < ε`), showing complete breakdown of the
small-strain condition `Δv ≪ c`. -/
theorem interFrame_tab_velJump_gt_barWaveSpeed :
    barWaveSpeed mildStructuralSteel.youngsModulus steelDensity <
      2 * (earthOrbitalSpeedTab + earthEquatorialSpeedTab) := by
  have hnot : ¬ impliedStrain (2 * (earthOrbitalSpeedTab + earthEquatorialSpeedTab))
      mildStructuralSteel.youngsModulus steelDensity ≤ 1 := by
    linarith [interFrame_tab_impliedStrain_bounds.1]
  rw [impliedStrain_le_iff (by rw [mildStructuralSteel_youngsModulus]; norm_num)
    (by rw [steelDensity_def]; norm_num), one_mul] at hnot
  exact lt_of_not_ge hnot

/-- Inter-frame acoustic stress using Table 1 angular speeds `2 (Ω R_o + ω R_⊕)`:
`2.39 × 10¹² < σ_imp < 2.40 × 10¹² Pa`. -/
theorem interFrame_computed_acousticStress_bounds :
    2.39e12 < acousticStress steelDensity mildStructuralSteel.youngsModulus
        (2 * (earthOrbitalOmega * earthOrbitRadius +
          earthSiderealOmega * earthEquatorialRadius)) ∧
      acousticStress steelDensity mildStructuralSteel.youngsModulus
        (2 * (earthOrbitalOmega * earthOrbitRadius +
          earthSiderealOmega * earthEquatorialRadius)) < 2.40e12 :=
  interFrame_acousticStress_bounds_of_velJump_mem
    two_mul_earthTotalSpeed_mem.1 two_mul_earthTotalSpeed_mem.2

/-- Inter-frame stress ratio to mild steel ultimate strength using `2 (Ω R_o + ω R_⊕)`:
`5990 < σ_imp / σ_U < 6000`. -/
theorem interFrame_computed_mildSteel_ratio_bounds :
    5990 < acousticStress steelDensity mildStructuralSteel.youngsModulus
        (2 * (earthOrbitalOmega * earthOrbitRadius +
          earthSiderealOmega * earthEquatorialRadius)) /
        mildStructuralSteel.ultimateStrength ∧
      acousticStress steelDensity mildStructuralSteel.youngsModulus
        (2 * (earthOrbitalOmega * earthOrbitRadius +
          earthSiderealOmega * earthEquatorialRadius)) /
        mildStructuralSteel.ultimateStrength < 6000 :=
  interFrame_mildSteel_ratio_bounds_of_velJump_mem
    two_mul_earthTotalSpeed_mem.1 two_mul_earthTotalSpeed_mem.2

/-- Order-of-magnitude logarithm (`\log_{10}`) using `2 (Ω R_o + ω R_⊕)`:
`3.7 < log₁₀(σ_imp / σ_U) < 3.8`. -/
theorem interFrame_computed_mildSteel_log10_bounds :
    3.7 < Real.logb 10 (acousticStress steelDensity mildStructuralSteel.youngsModulus
        (2 * (earthOrbitalOmega * earthOrbitRadius +
          earthSiderealOmega * earthEquatorialRadius)) /
        mildStructuralSteel.ultimateStrength) ∧
      Real.logb 10 (acousticStress steelDensity mildStructuralSteel.youngsModulus
        (2 * (earthOrbitalOmega * earthOrbitRadius +
          earthSiderealOmega * earthEquatorialRadius)) /
        mildStructuralSteel.ultimateStrength) < 3.8 :=
  logb_ten_bounds_of_mem interFrame_computed_mildSteel_ratio_bounds.1.le
    interFrame_computed_mildSteel_ratio_bounds.2.le

/-- Inter-frame stress using `2 (Ω R_o + ω R_⊕)` exceeds yield and ultimate strengths of every
Table 2 material. -/
theorem interFrame_computed_exceeds_table2Materials :
    ∀ m ∈ table2Materials,
      m.yieldStrength < acousticStress steelDensity mildStructuralSteel.youngsModulus
        (2 * (earthOrbitalOmega * earthOrbitRadius +
          earthSiderealOmega * earthEquatorialRadius)) ∧
      m.ultimateStrength < acousticStress steelDensity mildStructuralSteel.youngsModulus
        (2 * (earthOrbitalOmega * earthOrbitRadius +
          earthSiderealOmega * earthEquatorialRadius)) :=
  exceeds_table2Materials_of_gt (by linarith [interFrame_computed_acousticStress_bounds.1])

/-- Inter-frame implied strain using `2 (Ω R_o + ω R_⊕)`: `11.9 < ε < 12.0`. -/
theorem interFrame_computed_impliedStrain_bounds :
    11.9 < impliedStrain (2 * (earthOrbitalOmega * earthOrbitRadius +
        earthSiderealOmega * earthEquatorialRadius))
        mildStructuralSteel.youngsModulus steelDensity ∧
      impliedStrain (2 * (earthOrbitalOmega * earthOrbitRadius +
        earthSiderealOmega * earthEquatorialRadius))
        mildStructuralSteel.youngsModulus steelDensity < 12.0 :=
  interFrame_impliedStrain_bounds_of_velJump_mem
    two_mul_earthTotalSpeed_mem.1 two_mul_earthTotalSpeed_mem.2

/-- Trajectory-level inter-frame upper bound (`\label{eq:interbound}`, Section 6.2): any
two-branch Earth trajectory with branch orbital and rotational speeds bounded by the Table 1
values satisfies `σ_imp < 2.40 × 10¹² Pa` and `ε < 12.0`. -/
theorem interFrame_traj_acousticStress_le
    (t₀ R_oL ΩL R_eL ωL φL R_oR ΩR R_eR ωR φR : ℝ)
    (hoL : |R_oL * ΩL| ≤ earthOrbitalOmega * earthOrbitRadius)
    (hoR : |R_oR * ΩR| ≤ earthOrbitalOmega * earthOrbitRadius)
    (hrL : |R_eL * ωL| ≤ earthSiderealOmega * earthEquatorialRadius)
    (hrR : |R_eR * ωR| ≤ earthSiderealOmega * earthEquatorialRadius) :
    let γ := twoBranchEarthTraj t₀ R_oL ΩL R_eL ωL φL R_oR ΩR R_eR ωR φR
    acousticStress steelDensity mildStructuralSteel.youngsModulus ‖velJump γ t₀‖ < 2.40e12 ∧
      impliedStrain ‖velJump γ t₀‖ mildStructuralSteel.youngsModulus steelDensity < 12.0 := by
  intro γ
  have hbd := norm_velJump_twoBranchEarthTraj_le t₀ R_oL ΩL R_eL ωL φL R_oR ΩR R_eR ωR φR
    (earthOrbitalOmega * earthOrbitRadius) (earthSiderealOmega * earthEquatorialRadius)
    hoL hoR hrL hrR
  refine ⟨?_, ?_⟩
  · exact (acousticStress_mono hbd).trans_lt interFrame_computed_acousticStress_bounds.2
  · exact (impliedStrain_mono (by rw [mildStructuralSteel_youngsModulus]; norm_num)
      (by rw [steelDensity_def]; norm_num) hbd).trans_lt
      interFrame_computed_impliedStrain_bounds.2

/-- Trajectory-level antiparallel inter-frame attainment of the Section 6.2 deformation estimates
and linear-elasticity breakdown: the antiparallel jump from `EarthTrajectory` is a genuine
teleportation event attaining `2.39 × 10¹² < σ_imp < 2.40 × 10¹² Pa`, `11.9 < ε < 12.0`, and
`3.7 < log₁₀(σ_imp / σ_U) < 3.8`. -/
theorem interFrame_traj_attainment_estimates :
    let γ := twoBranchEarthTraj 0 earthOrbitRadius (-earthOrbitalOmega)
      earthEquatorialRadius earthSiderealOmega Real.pi earthOrbitRadius earthOrbitalOmega
      earthEquatorialRadius earthSiderealOmega 0
    let σ := acousticStress steelDensity mildStructuralSteel.youngsModulus ‖velJump γ 0‖
    let ε := impliedStrain ‖velJump γ 0‖ mildStructuralSteel.youngsModulus steelDensity
    TeleportsAt Set.univ 0 γ ∧
      (2.39e12 < σ ∧ σ < 2.40e12) ∧
      (11.9 < ε ∧ ε < 12.0) ∧
      (3.7 < Real.logb 10 (σ / mildStructuralSteel.ultimateStrength) ∧
        Real.logb 10 (σ / mildStructuralSteel.ultimateStrength) < 3.8) ∧
      (∀ m ∈ table2Materials, m.ultimateStrength < σ) := by
  intro γ σ ε
  have hRo : 0 ≤ earthOrbitRadius := by rw [earthOrbitRadius_def]; norm_num
  have hΩ : 0 ≤ earthOrbitalOmega := by rw [earthOrbitalOmega_def]; norm_num
  have hRe : 0 < earthEquatorialRadius := by rw [earthEquatorialRadius_def]; norm_num
  have hω : 0 ≤ earthSiderealOmega := by rw [earthSiderealOmega_def]; norm_num
  obtain ⟨hT, hvel⟩ := interFrame_antiparallel_traj_attainment hRo hΩ hRe hω
  have hσ : σ = acousticStress steelDensity mildStructuralSteel.youngsModulus
      (2 * (earthOrbitalOmega * earthOrbitRadius +
        earthSiderealOmega * earthEquatorialRadius)) := by
    dsimp [σ]
    rw [hvel, mul_comm earthOrbitRadius, mul_comm earthEquatorialRadius]
  have hε : ε = impliedStrain (2 * (earthOrbitalOmega * earthOrbitRadius +
      earthSiderealOmega * earthEquatorialRadius))
      mildStructuralSteel.youngsModulus steelDensity := by
    dsimp [ε]
    rw [hvel, mul_comm earthOrbitRadius, mul_comm earthEquatorialRadius]
  refine ⟨hT, hσ ▸ interFrame_computed_acousticStress_bounds,
    hε ▸ interFrame_computed_impliedStrain_bounds,
    hσ ▸ interFrame_computed_mildSteel_log10_bounds, ?_⟩
  intro m hm
  rw [hσ]
  exact (interFrame_computed_exceeds_table2Materials m hm).2

end

end Papers.arxiv_2608_03827
