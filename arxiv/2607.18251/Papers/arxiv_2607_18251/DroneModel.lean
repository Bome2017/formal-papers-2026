module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Domoshnitsky, Oleg Kupervasser,
   Anatoly Polonsky, "Integro-differential equations in angular stabilization of drone motion by
   distributed feedback control", arXiv:2607.18251 (v1), https://arxiv.org/abs/2607.18251.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_18251/README.md.
-/

public import Papers.arxiv_2607_18251.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Linearized Longitudinal Drone Flight Model and Angular Reduction

Formalization of Section 2 (*"Construction of model of drone's flight"*) of Domoshnitsky,
Kupervasser, and Polonsky, *"Integro-differential equations in angular stabilization of drone
motion by distributed feedback control"* (`arXiv:2607.18251v1`).

## Main declarations

- `Papers.arxiv_2607_18251.normalizedVelocity`, `Papers.arxiv_2607_18251.normalizedHeight`,
  `Papers.arxiv_2607_18251.normalizedAttackAngle`,
  `Papers.arxiv_2607_18251.normalizedPitchAngle`,
  `Papers.arxiv_2607_18251.normalizedVerticalWind`, `Papers.arxiv_2607_18251.flightPathAngle`:
  dimensionless perturbation variables (2.1) and velocity tilt angle `θ(t) = ϑ(t) - α(t)`.
- `Papers.arxiv_2607_18251.aerodynamicTimeConst`, `Papers.arxiv_2607_18251.machNumber`,
  `Papers.arxiv_2607_18251.massRatio`, `Papers.arxiv_2607_18251.dampingCoeffN0`,
  `Papers.arxiv_2607_18251.dampingCoeffN33`, `Papers.arxiv_2607_18251.momentCoeffN32`,
  `Papers.arxiv_2607_18251.liftDragCoeffN22`, `Papers.arxiv_2607_18251.reducedDampingCoeff`,
  `Papers.arxiv_2607_18251.reducedStiffnessCoeff`: atmospheric and aerodynamic stability
  parameters and reduced characteristic coefficients `γ₁`, `γ₂`.
- `Papers.arxiv_2607_18251.IsFullDroneLongitudinalSol`,
  `Papers.arxiv_2607_18251.IsAngularSubsystemSol`,
  `Papers.arxiv_2607_18251.IsReducedAngularSol`: solution predicates for the 4-equation
  linearized longitudinal drone model (2.2), its decoupled angular subsystem, and the reduced
  2-equation angular system (2.3).
- `Papers.arxiv_2607_18251.isAngularSubsystemSol_iff_isReducedAngularSol` and
  `Papers.arxiv_2607_18251.isFullDroneLongitudinalSol_iff_isReducedAngularSol_of_horizontal`:
  exact `HasDerivAt` equivalence between systems (2.2) and (2.3) under horizontal flight
  decoupling (`n₁₂ = n₁₃ = n₁₄ = n₂₃ = n₂₄ = n₃₄ = 0`, `v = 0`).
- `Papers.arxiv_2607_18251.aerodynamic_damping_coeffs_pos`,
  `Papers.arxiv_2607_18251.reducedStiffnessCoeff_pos_of_subsonic`,
  `Papers.arxiv_2607_18251.reducedStiffnessCoeff_neg_of_supersonic`,
  `Papers.arxiv_2607_18251.machNumber_regime_classification`: sign classification of `n₀`, `n₃₃`,
  `n₂₂`, `n₃₂`, `γ₁`, and `γ₂` across subsonic (`M < 1.5`) and supersonic (`M ≥ 1.5`) regimes.

## Source correspondence

- Equation (2.1) and atmospheric formulas: `drone_stability.tex`,
  lines 295–351.
- Full 4-equation linearized longitudinal model (2.2): lines 358–373.
- Horizontal decoupling and reduction to the 2-equation angular system (2.3): lines 387–434.
- Aerodynamic moment/force coefficients and Mach-number sign classification: lines 436–505.

## Formalization Notes

None in Section 2; see `README.md#formalization-notes` for discrepancies in Sections 4.2
and 4.3.
-/

@[expose] public section

namespace Papers.arxiv_2607_18251

open Matrix

noncomputable section

/-! ### 1. Normalized Perturbation Variables (Equation 2.1) -/

/-- Normalized airspeed perturbation `v(t) = ΔV(τ_a t) / V₀` (equation 2.1). -/
def normalizedVelocity (V₀ τ_a : ℝ) (ΔV : ℝ → ℝ) (t : ℝ) : ℝ := ΔV (τ_a * t) / V₀

/-- Pointwise evaluation of `normalizedVelocity`. -/
@[simp] theorem normalizedVelocity_apply (V₀ τ_a : ℝ) (ΔV : ℝ → ℝ) (t : ℝ) :
    normalizedVelocity V₀ τ_a ΔV t = ΔV (τ_a * t) / V₀ := rfl

/-- Normalized altitude perturbation `h(t) = ΔH(τ_a t) / (V₀ τ_a)` (equation 2.1). -/
def normalizedHeight (V₀ τ_a : ℝ) (ΔH : ℝ → ℝ) (t : ℝ) : ℝ := ΔH (τ_a * t) / (V₀ * τ_a)

/-- Pointwise evaluation of `normalizedHeight`. -/
@[simp] theorem normalizedHeight_apply (V₀ τ_a : ℝ) (ΔH : ℝ → ℝ) (t : ℝ) :
    normalizedHeight V₀ τ_a ΔH t = ΔH (τ_a * t) / (V₀ * τ_a) := rfl

/-- Normalized angle-of-attack perturbation `α(t) = Δα(τ_a t)` (equation 2.1). -/
def normalizedAttackAngle (τ_a : ℝ) (Δα : ℝ → ℝ) (t : ℝ) : ℝ := Δα (τ_a * t)

/-- Pointwise evaluation of `normalizedAttackAngle`. -/
@[simp] theorem normalizedAttackAngle_apply (τ_a : ℝ) (Δα : ℝ → ℝ) (t : ℝ) :
    normalizedAttackAngle τ_a Δα t = Δα (τ_a * t) := rfl

/-- Normalized pitch-angle perturbation `ϑ(t) = Δϑ(τ_a t)` (equation 2.1). -/
def normalizedPitchAngle (τ_a : ℝ) (Δϑ : ℝ → ℝ) (t : ℝ) : ℝ := Δϑ (τ_a * t)

/-- Pointwise evaluation of `normalizedPitchAngle`. -/
@[simp] theorem normalizedPitchAngle_apply (τ_a : ℝ) (Δϑ : ℝ → ℝ) (t : ℝ) :
    normalizedPitchAngle τ_a Δϑ t = Δϑ (τ_a * t) := rfl

/-- Normalized vertical wind velocity perturbation `ν_y(t) = ΔU_y(τ_a t) / V₀` (equation 2.1). -/
def normalizedVerticalWind (V₀ τ_a : ℝ) (ΔU_y : ℝ → ℝ) (t : ℝ) : ℝ := ΔU_y (τ_a * t) / V₀

/-- Pointwise evaluation of `normalizedVerticalWind`. -/
@[simp] theorem normalizedVerticalWind_apply (V₀ τ_a : ℝ) (ΔU_y : ℝ → ℝ) (t : ℝ) :
    normalizedVerticalWind V₀ τ_a ΔU_y t = ΔU_y (τ_a * t) / V₀ := rfl

/-- Velocity tilt angle `θ(t) = ϑ(t) - α(t)` with respect to the horizontal plane. -/
def flightPathAngle (ϑ α : ℝ → ℝ) (t : ℝ) : ℝ := ϑ t - α t

/-- Pointwise evaluation of `flightPathAngle`. -/
@[simp] theorem flightPathAngle_apply (ϑ α : ℝ → ℝ) (t : ℝ) :
    flightPathAngle ϑ α t = ϑ t - α t := rfl

/-- Dimensional flight speed `V(t̄) = V₀ + ΔV(t̄)` recovered from `normalizedVelocity` when
`0 < V₀` and `0 < τ_a`. -/
theorem velocity_of_normalizedVelocity {V₀ τ_a : ℝ} (hV₀ : 0 < V₀) (hτ : 0 < τ_a)
    (ΔV : ℝ → ℝ) (t_bar : ℝ) :
    V₀ + V₀ * normalizedVelocity V₀ τ_a ΔV (t_bar / τ_a) = V₀ + ΔV t_bar := by
  simp only [normalizedVelocity_apply]
  rw [mul_div_cancel₀ _ hτ.ne', mul_div_cancel₀ _ hV₀.ne']

/-- Dimensional altitude `H(t̄) = H₀ + ΔH(t̄)` recovered from `normalizedHeight` when `0 < V₀` and
`0 < τ_a`. -/
theorem height_of_normalizedHeight {V₀ τ_a : ℝ} (hV₀ : 0 < V₀) (hτ : 0 < τ_a)
    (H₀ : ℝ) (ΔH : ℝ → ℝ) (t_bar : ℝ) :
    H₀ + (V₀ * τ_a) * normalizedHeight V₀ τ_a ΔH (t_bar / τ_a) = H₀ + ΔH t_bar := by
  have hprod : V₀ * τ_a ≠ 0 := (mul_pos hV₀ hτ).ne'
  simp only [normalizedHeight_apply]
  rw [mul_div_cancel₀ _ hτ.ne', mul_div_cancel₀ _ hprod]

/-- Chain rule for `normalizedVelocity`: `v'(t) = (dΔV * τ_a) / V₀`. -/
theorem hasDerivAt_normalizedVelocity {V₀ τ_a : ℝ} {ΔV : ℝ → ℝ} {dΔV t : ℝ}
    (hΔV : HasDerivAt ΔV dΔV (τ_a * t)) :
    HasDerivAt (normalizedVelocity V₀ τ_a ΔV) ((dΔV * τ_a) / V₀) t := by
  change HasDerivAt (fun s ↦ ΔV (τ_a * s) / V₀) ((dΔV * τ_a) / V₀) t
  have hcomp : HasDerivAt (fun s ↦ ΔV (τ_a * s)) (dΔV * τ_a) t := by
    simpa [Function.comp_def, mul_one] using hΔV.comp t ((hasDerivAt_id t).const_mul τ_a)
  simpa [div_eq_mul_inv] using hcomp.mul_const V₀⁻¹

/-- Chain rule for `normalizedHeight`: `h'(t) = (dΔH * τ_a) / (V₀ * τ_a)`. -/
theorem hasDerivAt_normalizedHeight {V₀ τ_a : ℝ} {ΔH : ℝ → ℝ} {dΔH t : ℝ}
    (hΔH : HasDerivAt ΔH dΔH (τ_a * t)) :
    HasDerivAt (normalizedHeight V₀ τ_a ΔH) ((dΔH * τ_a) / (V₀ * τ_a)) t := by
  change HasDerivAt (fun s ↦ ΔH (τ_a * s) / (V₀ * τ_a)) ((dΔH * τ_a) / (V₀ * τ_a)) t
  have hcomp : HasDerivAt (fun s ↦ ΔH (τ_a * s)) (dΔH * τ_a) t := by
    simpa [Function.comp_def, mul_one] using hΔH.comp t ((hasDerivAt_id t).const_mul τ_a)
  simpa [div_eq_mul_inv] using hcomp.mul_const (V₀ * τ_a)⁻¹

/-- Chain rule for `normalizedAttackAngle`: `α'(t) = dΔα * τ_a`. -/
theorem hasDerivAt_normalizedAttackAngle {τ_a : ℝ} {Δα : ℝ → ℝ} {dΔα t : ℝ}
    (hΔα : HasDerivAt Δα dΔα (τ_a * t)) :
    HasDerivAt (normalizedAttackAngle τ_a Δα) (dΔα * τ_a) t := by
  change HasDerivAt (fun s ↦ Δα (τ_a * s)) (dΔα * τ_a) t
  simpa [Function.comp_def, mul_one] using hΔα.comp t ((hasDerivAt_id t).const_mul τ_a)

/-- Chain rule for `normalizedPitchAngle`: `ϑ'(t) = dΔϑ * τ_a`. -/
theorem hasDerivAt_normalizedPitchAngle {τ_a : ℝ} {Δϑ : ℝ → ℝ} {dΔϑ t : ℝ}
    (hΔϑ : HasDerivAt Δϑ dΔϑ (τ_a * t)) :
    HasDerivAt (normalizedPitchAngle τ_a Δϑ) (dΔϑ * τ_a) t := by
  change HasDerivAt (fun s ↦ Δϑ (τ_a * s)) (dΔϑ * τ_a) t
  simpa [Function.comp_def, mul_one] using hΔϑ.comp t ((hasDerivAt_id t).const_mul τ_a)

/-- Derivative of the velocity tilt angle `θ(t) = ϑ(t) - α(t)`. -/
theorem hasDerivAt_flightPathAngle {ϑ α : ℝ → ℝ} {ϑ' α' t : ℝ}
    (hϑ : HasDerivAt ϑ ϑ' t) (hα : HasDerivAt α α' t) :
    HasDerivAt (flightPathAngle ϑ α) (ϑ' - α') t :=
  hϑ.sub hα

/-! ### 2. Atmospheric and Aerodynamic Parameters -/

/-- Atmospheric temperature `T_H(H) = T(0) - β H` at altitude `H`. -/
def altitudeTemperature (T₀ β H : ℝ) : ℝ := T₀ - β * H

/-- Pointwise evaluation of `altitudeTemperature`. -/
@[simp] theorem altitudeTemperature_apply (T₀ β H : ℝ) :
    altitudeTemperature T₀ β H = T₀ - β * H := rfl

/-- Barometric air density `ρ(H) = ρ(0) (T_H(H) / T(0))^(1 / (γ - 1))` at altitude `H`. -/
def airDensity (ρ₀ T₀ β γ H : ℝ) : ℝ :=
  ρ₀ * (altitudeTemperature T₀ β H / T₀) ^ (1 / (γ - 1))

/-- Pointwise evaluation of `airDensity`. -/
@[simp] theorem airDensity_apply (ρ₀ T₀ β γ H : ℝ) :
    airDensity ρ₀ T₀ β γ H = ρ₀ * (altitudeTemperature T₀ β H / T₀) ^ (1 / (γ - 1)) := rfl

/-- Speed of sound `a(H) = √(γ R T_H(H))` at altitude `H`. -/
def soundSpeed (γ R T₀ β H : ℝ) : ℝ :=
  Real.sqrt (γ * R * altitudeTemperature T₀ β H)

/-- Pointwise evaluation of `soundSpeed`. -/
@[simp] theorem soundSpeed_apply (γ R T₀ β H : ℝ) :
    soundSpeed γ R T₀ β H = Real.sqrt (γ * R * altitudeTemperature T₀ β H) := rfl

/-- Positivity of the speed of sound `a(H)` when `γ > 0`, `R > 0`, and `T_H(H) > 0`. -/
theorem soundSpeed_pos {γ R T₀ β H : ℝ} (hγ : 0 < γ) (hR : 0 < R)
    (hT : 0 < altitudeTemperature T₀ β H) :
    0 < soundSpeed γ R T₀ β H :=
  Real.sqrt_pos.2 (mul_pos (mul_pos hγ hR) hT)

/-- Mach number `M = V / a`. -/
def machNumber (V a : ℝ) : ℝ := V / a

/-- Pointwise evaluation of `machNumber`. -/
@[simp] theorem machNumber_apply (V a : ℝ) : machNumber V a = V / a := rfl

/-- Positivity of Mach number `M = V / a` when `V > 0` and `a > 0`. -/
theorem machNumber_pos {V a : ℝ} (hV : 0 < V) (ha : 0 < a) : 0 < machNumber V a :=
  div_pos hV ha

/-- Aerodynamic time constant `τ_a = m / (ρ₀ V₀ S)`. -/
def aerodynamicTimeConst (m ρ₀ V₀ S : ℝ) : ℝ := m / (ρ₀ * V₀ * S)

/-- Pointwise evaluation of `aerodynamicTimeConst`. -/
@[simp] theorem aerodynamicTimeConst_apply (m ρ₀ V₀ S : ℝ) :
    aerodynamicTimeConst m ρ₀ V₀ S = m / (ρ₀ * V₀ * S) := rfl

/-- Positivity of `τ_a = m / (ρ₀ V₀ S)` for positive physical parameters. -/
theorem aerodynamicTimeConst_pos {m ρ₀ V₀ S : ℝ}
    (hm : 0 < m) (hρ : 0 < ρ₀) (hV : 0 < V₀) (hS : 0 < S) :
    0 < aerodynamicTimeConst m ρ₀ V₀ S :=
  div_pos hm (mul_pos (mul_pos hρ hV) hS)

/-- Square of the pitch radius of gyration `r_z² = J_z / m`. -/
def inertialRadiusSq (J_z m : ℝ) : ℝ := J_z / m

/-- Pointwise evaluation of `inertialRadiusSq`. -/
@[simp] theorem inertialRadiusSq_apply (J_z m : ℝ) : inertialRadiusSq J_z m = J_z / m := rfl

/-- Relative mass parameter `μ = (b_a m) / (2 r_z² ρ₀ S)`. -/
def massRatio (b_a m r_z_sq ρ₀ S : ℝ) : ℝ := (b_a * m) / (2 * r_z_sq * ρ₀ * S)

/-- Pointwise evaluation of `massRatio`. -/
@[simp] theorem massRatio_apply (b_a m r_z_sq ρ₀ S : ℝ) :
    massRatio b_a m r_z_sq ρ₀ S = (b_a * m) / (2 * r_z_sq * ρ₀ * S) := rfl

/-- Positivity of `μ = (b_a m) / (2 r_z² ρ₀ S)` for positive physical parameters. -/
theorem massRatio_pos {b_a m r_z_sq ρ₀ S : ℝ}
    (hb : 0 < b_a) (hm : 0 < m) (hr : 0 < r_z_sq) (hρ : 0 < ρ₀) (hS : 0 < S) :
    0 < massRatio b_a m r_z_sq ρ₀ S :=
  div_pos (mul_pos hb hm) (mul_pos (mul_pos (mul_pos two_pos hr) hρ) hS)

/-- Expressing `μ` in terms of the moment of inertia `J_z` via `r_z² = J_z / m`. -/
theorem massRatio_of_inertialRadiusSq {b_a m J_z ρ₀ S : ℝ} (hm : m ≠ 0) :
    massRatio b_a m (inertialRadiusSq J_z m) ρ₀ S = (b_a * m ^ 2) / (2 * J_z * ρ₀ * S) := by
  simp only [massRatio_apply, inertialRadiusSq_apply]
  field_simp [hm]

/-- Pitching moment coefficient `m_z = M_z / (b_a S ρ V² / 2)`. -/
def pitchingMomentCoeff (M_z b_a S ρ V : ℝ) : ℝ := M_z / (b_a * S * ρ * V ^ 2 / 2)

/-- Pointwise evaluation of `pitchingMomentCoeff`. -/
@[simp] theorem pitchingMomentCoeff_apply (M_z b_a S ρ V : ℝ) :
    pitchingMomentCoeff M_z b_a S ρ V = M_z / (b_a * S * ρ * V ^ 2 / 2) := rfl

/-- Aerodynamic damping moment coefficient `m_{2z} = k ((L₁ / M) ϑ̇ + k' α̇)`. -/
def dampingMomentCoeff (k k' L₁ M α_dot ϑ_dot : ℝ) : ℝ :=
  k * ((L₁ / M) * ϑ_dot + k' * α_dot)

/-- Pointwise evaluation of `dampingMomentCoeff`. -/
@[simp] theorem dampingMomentCoeff_apply (k k' L₁ M α_dot ϑ_dot : ℝ) :
    dampingMomentCoeff k k' L₁ M α_dot ϑ_dot = k * ((L₁ / M) * ϑ_dot + k' * α_dot) := rfl

/-- Drag coefficient `c_x = X / (S ρ V² / 2)`. -/
def dragCoeff (X S ρ V : ℝ) : ℝ := X / (S * ρ * V ^ 2 / 2)

/-- Pointwise evaluation of `dragCoeff`. -/
@[simp] theorem dragCoeff_apply (X S ρ V : ℝ) :
    dragCoeff X S ρ V = X / (S * ρ * V ^ 2 / 2) := rfl

/-- Lift coefficient `c_y = Y / (S ρ V² / 2)`. -/
def liftCoeff (Y S ρ V : ℝ) : ℝ := Y / (S * ρ * V ^ 2 / 2)

/-- Pointwise evaluation of `liftCoeff`. -/
@[simp] theorem liftCoeff_apply (Y S ρ V : ℝ) :
    liftCoeff Y S ρ V = Y / (S * ρ * V ^ 2 / 2) := rfl

/-- Dimensionless damping derivative `n₀ = -(μ / τ_a) k' k`. -/
def dampingCoeffN0 (μ τ_a k k' : ℝ) : ℝ := -(μ / τ_a) * k' * k

/-- Pointwise evaluation of `dampingCoeffN0`. -/
@[simp] theorem dampingCoeffN0_apply (μ τ_a k k' : ℝ) :
    dampingCoeffN0 μ τ_a k k' = -(μ / τ_a) * k' * k := rfl

/-- Dimensionless pitch-rate damping derivative `n₃₃ = -(μ / τ_a) (L₁ / M₀) k`. -/
def dampingCoeffN33 (μ τ_a L₁ M₀ k : ℝ) : ℝ := -(μ / τ_a) * (L₁ / M₀) * k

/-- Pointwise evaluation of `dampingCoeffN33`. -/
@[simp] theorem dampingCoeffN33_apply (μ τ_a L₁ M₀ k : ℝ) :
    dampingCoeffN33 μ τ_a L₁ M₀ k = -(μ / τ_a) * (L₁ / M₀) * k := rfl

/-- Dimensionless static pitching-moment derivative `n₃₂ = -μ (∂m_{1z} / ∂α)₀`. -/
def momentCoeffN32 (μ dm₁z_dα : ℝ) : ℝ := -μ * dm₁z_dα

/-- Pointwise evaluation of `momentCoeffN32`. -/
@[simp] theorem momentCoeffN32_apply (μ dm₁z_dα : ℝ) :
    momentCoeffN32 μ dm₁z_dα = -μ * dm₁z_dα := rfl

/-- Dimensionless normal-force damping coefficient `n₂₂ = (1 / 2) ((∂c_y / ∂α)₀ + (c_x)₀)`. -/
def liftDragCoeffN22 (dc_y_dα c_x₀ : ℝ) : ℝ := (1 / 2) * (dc_y_dα + c_x₀)

/-- Pointwise evaluation of `liftDragCoeffN22`. -/
@[simp] theorem liftDragCoeffN22_apply (dc_y_dα c_x₀ : ℝ) :
    liftDragCoeffN22 dc_y_dα c_x₀ = (1 / 2) * (dc_y_dα + c_x₀) := rfl

/-- First characteristic coefficient `γ₁ = n₀ + n₃₃ + n₂₂` of the reduced angular equation (2.3). -/
def reducedDampingCoeff (n₀ n₃₃ n₂₂ : ℝ) : ℝ := n₀ + n₃₃ + n₂₂

/-- Pointwise evaluation of `reducedDampingCoeff`. -/
@[simp] theorem reducedDampingCoeff_apply (n₀ n₃₃ n₂₂ : ℝ) :
    reducedDampingCoeff n₀ n₃₃ n₂₂ = n₀ + n₃₃ + n₂₂ := rfl

/-- Second characteristic coefficient `γ₂ = n₃₂ + n₃₃ n₂₂` of the reduced angular equation (2.3). -/
def reducedStiffnessCoeff (n₃₂ n₃₃ n₂₂ : ℝ) : ℝ := n₃₂ + n₃₃ * n₂₂

/-- Pointwise evaluation of `reducedStiffnessCoeff`. -/
@[simp] theorem reducedStiffnessCoeff_apply (n₃₂ n₃₃ n₂₂ : ℝ) :
    reducedStiffnessCoeff n₃₂ n₃₃ n₂₂ = n₃₂ + n₃₃ * n₂₂ := rfl

/-! ### 3. Full Linearized Longitudinal System (2.2) and Reduced Angular System (2.3) -/

/-- Solution predicate for the full 4-equation linearized longitudinal drone motion system (2.2),
with derivatives certified pointwise via `HasDerivAt`. -/
def IsFullDroneLongitudinalSol
    (n₁₁ n₁₂ n₁₃ n₁₄ n_p n₂₁ n₂₂ n₂₃ n₂₄ n₃₁ n₀ n₃₂ n₃₃ n₃₄ n_B n₄₁ n₄₂ : ℝ)
    (δ_p δ_B f₁ f₂ f₃ ν_y v v' α α' ϑ ϑ' ϑ'' h h' : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt v (v' t) t ∧ HasDerivAt α (α' t) t ∧ HasDerivAt ϑ (ϑ' t) t ∧
    HasDerivAt ϑ' (ϑ'' t) t ∧ HasDerivAt h (h' t) t ∧
    v' t + n₁₁ * v t + n₁₂ * α t + n₁₃ * ϑ t + n₁₄ * h t = n_p * δ_p t + f₁ t ∧
    α' t - n₂₁ * v t + n₂₂ * α t - ϑ' t - n₂₃ * ϑ t + n₂₄ * h t = f₂ t ∧
    n₃₁ * v t + n₀ * α' t + n₃₂ * α t + ϑ'' t + n₃₃ * ϑ' t + n₃₄ * h t =
      -n_B * δ_B t + f₃ t ∧
    h' t - n₄₁ * v t + n₄₂ * α t - n₄₂ * ϑ t = ν_y t

/-- Unfolding lemma for `IsFullDroneLongitudinalSol`. -/
@[simp] theorem isFullDroneLongitudinalSol_iff
    {n₁₁ n₁₂ n₁₃ n₁₄ n_p n₂₁ n₂₂ n₂₃ n₂₄ n₃₁ n₀ n₃₂ n₃₃ n₃₄ n_B n₄₁ n₄₂ : ℝ}
    {δ_p δ_B f₁ f₂ f₃ ν_y v v' α α' ϑ ϑ' ϑ'' h h' : ℝ → ℝ} :
    IsFullDroneLongitudinalSol
      n₁₁ n₁₂ n₁₃ n₁₄ n_p n₂₁ n₂₂ n₂₃ n₂₄ n₃₁ n₀ n₃₂ n₃₃ n₃₄ n_B n₄₁ n₄₂
      δ_p δ_B f₁ f₂ f₃ ν_y v v' α α' ϑ ϑ' ϑ'' h h' ↔
    ∀ t : ℝ,
      HasDerivAt v (v' t) t ∧ HasDerivAt α (α' t) t ∧ HasDerivAt ϑ (ϑ' t) t ∧
      HasDerivAt ϑ' (ϑ'' t) t ∧ HasDerivAt h (h' t) t ∧
      v' t + n₁₁ * v t + n₁₂ * α t + n₁₃ * ϑ t + n₁₄ * h t = n_p * δ_p t + f₁ t ∧
      α' t - n₂₁ * v t + n₂₂ * α t - ϑ' t - n₂₃ * ϑ t + n₂₄ * h t = f₂ t ∧
      n₃₁ * v t + n₀ * α' t + n₃₂ * α t + ϑ'' t + n₃₃ * ϑ' t + n₃₄ * h t =
        -n_B * δ_B t + f₃ t ∧
      h' t - n₄₁ * v t + n₄₂ * α t - n₄₂ * ϑ t = ν_y t :=
  Iff.rfl

/-- Solution predicate for the decoupled 2-equation angular subsystem of (2.2) (`v = 0`,
`n₂₃ = n₂₄ = n₃₄ = 0`). -/
def IsAngularSubsystemSol (n₀ n₂₂ n₃₂ n₃₃ n_B : ℝ)
    (δ_B f₂ f₃ α α' ϑ ϑ' ϑ'' : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt α (α' t) t ∧ HasDerivAt ϑ (ϑ' t) t ∧ HasDerivAt ϑ' (ϑ'' t) t ∧
    α' t + n₂₂ * α t - ϑ' t = f₂ t ∧
    n₀ * α' t + n₃₂ * α t + ϑ'' t + n₃₃ * ϑ' t = -n_B * δ_B t + f₃ t

/-- Unfolding lemma for `IsAngularSubsystemSol`. -/
@[simp] theorem isAngularSubsystemSol_iff {n₀ n₂₂ n₃₂ n₃₃ n_B : ℝ}
    {δ_B f₂ f₃ α α' ϑ ϑ' ϑ'' : ℝ → ℝ} :
    IsAngularSubsystemSol n₀ n₂₂ n₃₂ n₃₃ n_B δ_B f₂ f₃ α α' ϑ ϑ' ϑ'' ↔
    ∀ t : ℝ,
      HasDerivAt α (α' t) t ∧ HasDerivAt ϑ (ϑ' t) t ∧ HasDerivAt ϑ' (ϑ'' t) t ∧
      α' t + n₂₂ * α t - ϑ' t = f₂ t ∧
      n₀ * α' t + n₃₂ * α t + ϑ'' t + n₃₃ * ϑ' t = -n_B * δ_B t + f₃ t :=
  Iff.rfl

/-- Solution predicate for the simplified 2-equation angular motion system (2.3) in
`θ(t) = ϑ(t) - α(t)`. -/
def IsReducedAngularSol (n₂₂ n₃₃ n_B γ₁ γ₂ : ℝ)
    (δ_B f₂ f₂' f₃ α α' α'' θ θ' : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt α (α' t) t ∧ HasDerivAt α' (α'' t) t ∧
    HasDerivAt θ (θ' t) t ∧ HasDerivAt f₂ (f₂' t) t ∧
    θ' t = n₂₂ * α t - f₂ t ∧
    α'' t + γ₁ * α' t + γ₂ * α t = -n_B * δ_B t + f₃ t + f₂' t + n₃₃ * f₂ t

/-- Unfolding lemma for `IsReducedAngularSol`. -/
@[simp] theorem isReducedAngularSol_iff {n₂₂ n₃₃ n_B γ₁ γ₂ : ℝ}
    {δ_B f₂ f₂' f₃ α α' α'' θ θ' : ℝ → ℝ} :
    IsReducedAngularSol n₂₂ n₃₃ n_B γ₁ γ₂ δ_B f₂ f₂' f₃ α α' α'' θ θ' ↔
    ∀ t : ℝ,
      HasDerivAt α (α' t) t ∧ HasDerivAt α' (α'' t) t ∧
      HasDerivAt θ (θ' t) t ∧ HasDerivAt f₂ (f₂' t) t ∧
      θ' t = n₂₂ * α t - f₂ t ∧
      α'' t + γ₁ * α' t + γ₂ * α t = -n_B * δ_B t + f₃ t + f₂' t + n₃₃ * f₂ t :=
  Iff.rfl

/-- Eliminating `ϑ'` from `α' + n₂₂ α - ϑ' = f₂` expresses `ϑ'(t)` and `θ'(t)` via `HasDerivAt`. -/
theorem pitch_deriv_eq_of_angular_eq {n₂₂ : ℝ} {f₂ α α' ϑ ϑ' θ' : ℝ → ℝ}
    (hα : ∀ t : ℝ, HasDerivAt α (α' t) t)
    (hϑ : ∀ t : ℝ, HasDerivAt ϑ (ϑ' t) t)
    (hθ : ∀ t : ℝ, HasDerivAt (flightPathAngle ϑ α) (θ' t) t)
    (heq : ∀ t : ℝ, α' t + n₂₂ * α t - ϑ' t = f₂ t) (t : ℝ) :
    ϑ' t = α' t + n₂₂ * α t - f₂ t ∧ θ' t = n₂₂ * α t - f₂ t := by
  have hϑ' : ϑ' t = α' t + n₂₂ * α t - f₂ t := by linarith [heq t]
  have hu := (hθ t).unique (hasDerivAt_flightPathAngle (hϑ t) (hα t))
  exact ⟨hϑ', by linarith⟩

/-- Differentiating `ϑ'(t) = α'(t) + n₂₂ α(t) - f₂(t)` yields `ϑ''(t) = α''(t) + n₂₂ α'(t) - f₂'(t)`
via `HasDerivAt` uniqueness. -/
theorem pitch_second_deriv_eq_of_angular_eq {n₂₂ : ℝ}
    {f₂ f₂' α α' α'' ϑ' ϑ'' : ℝ → ℝ}
    (hα : ∀ t : ℝ, HasDerivAt α (α' t) t)
    (hα' : ∀ t : ℝ, HasDerivAt α' (α'' t) t)
    (hϑ' : ∀ t : ℝ, HasDerivAt ϑ' (ϑ'' t) t)
    (hf₂ : ∀ t : ℝ, HasDerivAt f₂ (f₂' t) t)
    (heq : ∀ t : ℝ, α' t + n₂₂ * α t - ϑ' t = f₂ t) (t : ℝ) :
    ϑ'' t = α'' t + n₂₂ * α' t - f₂' t := by
  have hfn : ϑ' = fun s ↦ α' s + n₂₂ * α s - f₂ s := funext fun s ↦ by linarith [heq s]
  have hd : HasDerivAt (fun s ↦ α' s + n₂₂ * α s - f₂ s)
      (α'' t + n₂₂ * α' t - f₂' t) t :=
    ((hα' t).add ((hα t).const_mul n₂₂)).sub (hf₂ t)
  rw [← hfn] at hd
  exact (hϑ' t).unique hd

/-- **Angular subsystem equivalence**: for differentiable `α`, `α'`, `ϑ`, `ϑ'`, and `f₂`, the
decoupled 2-equation angular system is equivalent to the reduced 2-equation angular system (2.3)
in `θ(t) = ϑ(t) - α(t)` with `γ₁ = n₀ + n₃₃ + n₂₂` and `γ₂ = n₃₂ + n₃₃ n₂₂`. -/
theorem isAngularSubsystemSol_iff_isReducedAngularSol
    {n₀ n₂₂ n₃₂ n₃₃ n_B : ℝ} {δ_B f₂ f₂' f₃ α α' α'' ϑ ϑ' ϑ'' θ' : ℝ → ℝ}
    (hα : ∀ t : ℝ, HasDerivAt α (α' t) t)
    (hα' : ∀ t : ℝ, HasDerivAt α' (α'' t) t)
    (hϑ : ∀ t : ℝ, HasDerivAt ϑ (ϑ' t) t)
    (hϑ' : ∀ t : ℝ, HasDerivAt ϑ' (ϑ'' t) t)
    (hθ : ∀ t : ℝ, HasDerivAt (flightPathAngle ϑ α) (θ' t) t)
    (hf₂ : ∀ t : ℝ, HasDerivAt f₂ (f₂' t) t) :
    IsAngularSubsystemSol n₀ n₂₂ n₃₂ n₃₃ n_B δ_B f₂ f₃ α α' ϑ ϑ' ϑ'' ↔
      IsReducedAngularSol n₂₂ n₃₃ n_B
        (reducedDampingCoeff n₀ n₃₃ n₂₂) (reducedStiffnessCoeff n₃₂ n₃₃ n₂₂)
        δ_B f₂ f₂' f₃ α α' α'' (flightPathAngle ϑ α) θ' := by
  constructor
  · intro hsub
    have heq1 : ∀ t : ℝ, α' t + n₂₂ * α t - ϑ' t = f₂ t := fun t ↦ (hsub t).2.2.2.1
    intro t
    obtain ⟨_, _, _, _, heq2⟩ := hsub t
    obtain ⟨hϑ'_eq, hθ'_eq⟩ := pitch_deriv_eq_of_angular_eq hα hϑ hθ heq1 t
    have hϑ''_eq := pitch_second_deriv_eq_of_angular_eq hα hα' hϑ' hf₂ heq1 t
    refine ⟨hα t, hα' t, hθ t, hf₂ t, hθ'_eq, ?_⟩
    simp only [reducedDampingCoeff_apply, reducedStiffnessCoeff_apply]
    linear_combination heq2 - hϑ''_eq - n₃₃ * hϑ'_eq
  · intro hred
    have hθ_eq : ∀ t : ℝ, θ' t = n₂₂ * α t - f₂ t := fun t ↦ (hred t).2.2.2.2.1
    have heq1 : ∀ t : ℝ, α' t + n₂₂ * α t - ϑ' t = f₂ t := by
      intro t
      have hsum : flightPathAngle ϑ α + α = ϑ := funext fun s ↦ sub_add_cancel (ϑ s) (α s)
      have hϑ_sum : HasDerivAt ϑ (θ' t + α' t) t := hsum ▸ (hθ t).add (hα t)
      have hϑ'_eq : ϑ' t = θ' t + α' t := (hϑ t).unique hϑ_sum
      linarith [hθ_eq t]
    intro t
    obtain ⟨_, _, _, _, _, heq2⟩ := hred t
    obtain ⟨hϑ'_eq, _⟩ := pitch_deriv_eq_of_angular_eq hα hϑ hθ heq1 t
    have hϑ''_eq := pitch_second_deriv_eq_of_angular_eq hα hα' hϑ' hf₂ heq1 t
    refine ⟨hα t, hϑ t, hϑ' t, heq1 t, ?_⟩
    simp only [reducedDampingCoeff_apply, reducedStiffnessCoeff_apply] at heq2
    linear_combination heq2 + hϑ''_eq + n₃₃ * hϑ'_eq

/-- **Model Reduction Equivalence Theorem (2.2 ↔ 2.3)**: under horizontal flight decoupling
(`n₁₂ = n₁₃ = n₁₄ = n₂₃ = n₂₄ = n₃₄ = 0`, `v = 0`), with longitudinal force balance
`0 = n_p δ_p(t) + f₁(t)` and vertical kinematic equation `h'(t) = n₄₂ (ϑ(t) - α(t)) + ν_y(t)`,
the full 4-equation linearized longitudinal drone motion system (2.2) is equivalent to the
simplified 2-equation angular system (2.3) in `θ(t) = ϑ(t) - α(t)`. -/
theorem isFullDroneLongitudinalSol_iff_isReducedAngularSol_of_horizontal
    {n₁₁ n₁₂ n₁₃ n₁₄ n_p n₂₁ n₂₂ n₂₃ n₂₄ n₃₁ n₀ n₃₂ n₃₃ n₃₄ n_B n₄₁ n₄₂ : ℝ}
    {δ_p δ_B f₁ f₂ f₂' f₃ ν_y α α' α'' ϑ ϑ' ϑ'' θ' h h' : ℝ → ℝ}
    (hn₁₂ : n₁₂ = 0) (hn₁₃ : n₁₃ = 0) (hn₁₄ : n₁₄ = 0)
    (hn₂₄ : n₂₄ = 0) (hn₃₄ : n₃₄ = 0) (hn₂₃ : n₂₃ = 0)
    (h_eq1 : ∀ t : ℝ, 0 = n_p * δ_p t + f₁ t)
    (hh : ∀ t : ℝ, HasDerivAt h (h' t) t)
    (h_eq4 : ∀ t : ℝ, h' t = n₄₂ * (ϑ t - α t) + ν_y t)
    (hα : ∀ t : ℝ, HasDerivAt α (α' t) t)
    (hα' : ∀ t : ℝ, HasDerivAt α' (α'' t) t)
    (hϑ : ∀ t : ℝ, HasDerivAt ϑ (ϑ' t) t)
    (hϑ' : ∀ t : ℝ, HasDerivAt ϑ' (ϑ'' t) t)
    (hθ : ∀ t : ℝ, HasDerivAt (flightPathAngle ϑ α) (θ' t) t)
    (hf₂ : ∀ t : ℝ, HasDerivAt f₂ (f₂' t) t) :
    IsFullDroneLongitudinalSol
      n₁₁ n₁₂ n₁₃ n₁₄ n_p n₂₁ n₂₂ n₂₃ n₂₄ n₃₁ n₀ n₃₂ n₃₃ n₃₄ n_B n₄₁ n₄₂
      δ_p δ_B f₁ f₂ f₃ ν_y 0 0 α α' ϑ ϑ' ϑ'' h h' ↔
    IsReducedAngularSol n₂₂ n₃₃ n_B
      (reducedDampingCoeff n₀ n₃₃ n₂₂) (reducedStiffnessCoeff n₃₂ n₃₃ n₂₂)
      δ_B f₂ f₂' f₃ α α' α'' (flightPathAngle ϑ α) θ' := by
  have hfull_iff_sub :
      IsFullDroneLongitudinalSol
        n₁₁ n₁₂ n₁₃ n₁₄ n_p n₂₁ n₂₂ n₂₃ n₂₄ n₃₁ n₀ n₃₂ n₃₃ n₃₄ n_B n₄₁ n₄₂
        δ_p δ_B f₁ f₂ f₃ ν_y 0 0 α α' ϑ ϑ' ϑ'' h h' ↔
      IsAngularSubsystemSol n₀ n₂₂ n₃₂ n₃₃ n_B δ_B f₂ f₃ α α' ϑ ϑ' ϑ'' := by
    constructor
    · intro hfull t
      obtain ⟨_, hαt, hϑt, hϑ't, _, _, heq2, heq3, _⟩ := hfull t
      refine ⟨hαt, hϑt, hϑ't, ?_, ?_⟩
      · simpa [hn₂₃, hn₂₄] using heq2
      · simpa [hn₃₄] using heq3
    · intro hsub t
      obtain ⟨hαt, hϑt, hϑ't, heq2, heq3⟩ := hsub t
      refine ⟨hasDerivAt_const t (0 : ℝ), hαt, hϑt, hϑ't, hh t, ?_, ?_, ?_, ?_⟩
      · simpa [hn₁₂, hn₁₃, hn₁₄] using h_eq1 t
      · simpa [hn₂₃, hn₂₄] using heq2
      · simpa [hn₃₄] using heq3
      · simp only [Pi.zero_apply, mul_zero, sub_zero]
        linarith [h_eq4 t]
  exact hfull_iff_sub.trans
    (isAngularSubsystemSol_iff_isReducedAngularSol hα hα' hϑ hϑ' hθ hf₂)

/-! ### 4. Aerodynamic Sign Classification and Open-Loop Angular Stability -/

/-- Positivity of `n₀ = -(μ / τ_a) k' k` when `μ > 0`, `τ_a > 0`, `k' > 0`, and `k < 0`. -/
theorem dampingCoeffN0_pos {μ τ_a k k' : ℝ}
    (hμ : 0 < μ) (hτ : 0 < τ_a) (hk' : 0 < k') (hk : k < 0) :
    0 < dampingCoeffN0 μ τ_a k k' := by
  have h1 : 0 < (μ / τ_a) * k' * (-k) := mul_pos (mul_pos (div_pos hμ hτ) hk') (neg_pos.2 hk)
  simpa [dampingCoeffN0_apply] using h1

/-- Positivity of `n₃₃ = -(μ / τ_a) (L₁ / M₀) k` when `μ > 0`, `τ_a > 0`, `L₁ > 0`, `M₀ > 0`,
and `k < 0`. -/
theorem dampingCoeffN33_pos {μ τ_a L₁ M₀ k : ℝ}
    (hμ : 0 < μ) (hτ : 0 < τ_a) (hL₁ : 0 < L₁) (hM₀ : 0 < M₀) (hk : k < 0) :
    0 < dampingCoeffN33 μ τ_a L₁ M₀ k := by
  have h1 : 0 < (μ / τ_a) * (L₁ / M₀) * (-k) :=
    mul_pos (mul_pos (div_pos hμ hτ) (div_pos hL₁ hM₀)) (neg_pos.2 hk)
  simpa [dampingCoeffN33_apply] using h1

/-- Positivity of `n₂₂ = (1 / 2) ((∂c_y / ∂α)₀ + (c_x)₀)` when `(∂c_y / ∂α)₀ > 0` and
`(c_x)₀ > 0`. -/
theorem liftDragCoeffN22_pos {dc_y_dα c_x₀ : ℝ} (hcy : 0 < dc_y_dα) (hcx : 0 < c_x₀) :
    0 < liftDragCoeffN22 dc_y_dα c_x₀ := by
  simp only [liftDragCoeffN22_apply]
  linarith

/-- Positivity of `γ₁ = n₀ + n₃₃ + n₂₂` when `n₀ > 0`, `n₃₃ > 0`, and `n₂₂ > 0`. -/
theorem reducedDampingCoeff_pos {n₀ n₃₃ n₂₂ : ℝ} (hn₀ : 0 < n₀) (hn₃₃ : 0 < n₃₃) (hn₂₂ : 0 < n₂₂) :
    0 < reducedDampingCoeff n₀ n₃₃ n₂₂ := by
  simp only [reducedDampingCoeff_apply]
  linarith

/-- Combined positivity of `n₀`, `n₃₃`, `n₂₂`, and `γ₁ = n₀ + n₃₃ + n₂₂` for a stable airframe
(`L₁ > 0`, `k < 0`, `k' > 0`, `μ > 0`, `τ_a > 0`, `M₀ > 0`, `(c_x)₀ > 0`, `(∂c_y / ∂α)₀ > 0`). -/
theorem aerodynamic_damping_coeffs_pos {μ τ_a L₁ M₀ k k' dc_y_dα c_x₀ : ℝ}
    (hL₁ : 0 < L₁) (hk : k < 0) (hk' : 0 < k') (hμ : 0 < μ) (hτ : 0 < τ_a) (hM₀ : 0 < M₀)
    (hcx : 0 < c_x₀) (hcy : 0 < dc_y_dα) :
    0 < dampingCoeffN0 μ τ_a k k' ∧
    0 < dampingCoeffN33 μ τ_a L₁ M₀ k ∧
    0 < liftDragCoeffN22 dc_y_dα c_x₀ ∧
    0 < reducedDampingCoeff
      (dampingCoeffN0 μ τ_a k k')
      (dampingCoeffN33 μ τ_a L₁ M₀ k)
      (liftDragCoeffN22 dc_y_dα c_x₀) := by
  have hn₀ := dampingCoeffN0_pos hμ hτ hk' hk
  have hn₃₃ := dampingCoeffN33_pos hμ hτ hL₁ hM₀ hk
  have hn₂₂ := liftDragCoeffN22_pos hcy hcx
  exact ⟨hn₀, hn₃₃, hn₂₂, reducedDampingCoeff_pos hn₀ hn₃₃ hn₂₂⟩

/-- Subsonic / low-supersonic regime (`(∂m_{1z} / ∂α)₀ < 0`): `n₃₂ = -μ (∂m_{1z} / ∂α)₀ > 0`. -/
theorem momentCoeffN32_pos_of_subsonic {μ dm₁z_dα : ℝ} (hμ : 0 < μ) (hdm : dm₁z_dα < 0) :
    0 < momentCoeffN32 μ dm₁z_dα := by
  have h1 : 0 < μ * (-dm₁z_dα) := mul_pos hμ (neg_pos.2 hdm)
  simpa [momentCoeffN32_apply] using h1

/-- Subsonic / low-supersonic regime (`(∂m_{1z} / ∂α)₀ < 0`): `γ₂ = n₃₂ + n₃₃ n₂₂ > 0`. -/
theorem reducedStiffnessCoeff_pos_of_subsonic {μ dm₁z_dα n₃₃ n₂₂ : ℝ}
    (hμ : 0 < μ) (hdm : dm₁z_dα < 0) (hn₃₃ : 0 < n₃₃) (hn₂₂ : 0 < n₂₂) :
    0 < reducedStiffnessCoeff (momentCoeffN32 μ dm₁z_dα) n₃₃ n₂₂ := by
  have hn₃₂ := momentCoeffN32_pos_of_subsonic hμ hdm
  have hprod : 0 < n₃₃ * n₂₂ := mul_pos hn₃₃ hn₂₂
  simp only [reducedStiffnessCoeff_apply]
  linarith

/-- Supersonic regime (`(∂m_{1z} / ∂α)₀ ≥ 0`): `n₃₂ = -μ (∂m_{1z} / ∂α)₀ ≤ 0`. -/
theorem momentCoeffN32_nonpos_of_supersonic {μ dm₁z_dα : ℝ} (hμ : 0 < μ) (hdm : 0 ≤ dm₁z_dα) :
    momentCoeffN32 μ dm₁z_dα ≤ 0 := by
  have h1 : 0 ≤ μ * dm₁z_dα := mul_nonneg hμ.le hdm
  simp only [momentCoeffN32_apply]
  linarith

/-- Supersonic regime (`(∂m_{1z} / ∂α)₀ ≥ 0` and `n₃₃ n₂₂ < |n₃₂|`): the static term `n₃₂ ≤ 0`
dominates `n₃₃ n₂₂`, yielding `γ₂ = n₃₂ + n₃₃ n₂₂ < 0` (Case I: `γ₁ > 0, γ₂ < 0`). -/
theorem reducedStiffnessCoeff_neg_of_supersonic {μ dm₁z_dα n₃₃ n₂₂ : ℝ}
    (hμ : 0 < μ) (hdm : 0 ≤ dm₁z_dα)
    (hdom : n₃₃ * n₂₂ < |momentCoeffN32 μ dm₁z_dα|) :
    reducedStiffnessCoeff (momentCoeffN32 μ dm₁z_dα) n₃₃ n₂₂ < 0 := by
  have hn₃₂ : momentCoeffN32 μ dm₁z_dα ≤ 0 := momentCoeffN32_nonpos_of_supersonic hμ hdm
  have habs : |momentCoeffN32 μ dm₁z_dα| = -momentCoeffN32 μ dm₁z_dα := abs_of_nonpos hn₃₂
  simp only [reducedStiffnessCoeff_apply]
  linarith

/-- Mach-number sign classification across `M < 1.5` (subsonic / low-supersonic, `γ₁ > 0, γ₂ > 0`)
and `M ≥ 1.5` (supersonic, `γ₁ > 0, γ₂ < 0` when `n₃₃ n₂₂ < |n₃₂|`). -/
theorem machNumber_regime_classification
    {M μ τ_a L₁ M₀ k k' dc_y_dα c_x₀ dm₁z_dα : ℝ}
    (hL₁ : 0 < L₁) (hk : k < 0) (hk' : 0 < k') (hμ : 0 < μ) (hτ : 0 < τ_a) (hM₀ : 0 < M₀)
    (hcx : 0 < c_x₀) (hcy : 0 < dc_y_dα)
    (h_sub : M < 1.5 → dm₁z_dα < 0)
    (h_sup : 1.5 ≤ M → 0 ≤ dm₁z_dα ∧
      dampingCoeffN33 μ τ_a L₁ M₀ k * liftDragCoeffN22 dc_y_dα c_x₀ < |momentCoeffN32 μ dm₁z_dα|) :
    let n₀ := dampingCoeffN0 μ τ_a k k'
    let n₃₃ := dampingCoeffN33 μ τ_a L₁ M₀ k
    let n₂₂ := liftDragCoeffN22 dc_y_dα c_x₀
    let n₃₂ := momentCoeffN32 μ dm₁z_dα
    let γ₁ := reducedDampingCoeff n₀ n₃₃ n₂₂
    let γ₂ := reducedStiffnessCoeff n₃₂ n₃₃ n₂₂
    0 < γ₁ ∧ (M < 1.5 → 0 < n₃₂ ∧ 0 < γ₂) ∧ (1.5 ≤ M → n₃₂ ≤ 0 ∧ γ₂ < 0) := by
  obtain ⟨_, hn₃₃, hn₂₂, hγ₁⟩ :=
    aerodynamic_damping_coeffs_pos hL₁ hk hk' hμ hτ hM₀ hcx hcy
  refine ⟨hγ₁, fun hM ↦ ?_, fun hM ↦ ?_⟩
  · have hdm := h_sub hM
    exact ⟨momentCoeffN32_pos_of_subsonic hμ hdm,
      reducedStiffnessCoeff_pos_of_subsonic hμ hdm hn₃₃ hn₂₂⟩
  · obtain ⟨hdm, hdom⟩ := h_sup hM
    exact ⟨momentCoeffN32_nonpos_of_supersonic hμ hdm,
      reducedStiffnessCoeff_neg_of_supersonic hμ hdm hdom⟩

/-- `2 × 2` state-space companion matrix for the unforced open-loop angular equation
`α''(t) + γ₁ α'(t) + γ₂ α(t) = 0` in state `(α, α')`. -/
def openLoopAngularMatrix (γ₁ γ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1
    | 1, 0 => -γ₂
    | 1, 1 => -γ₁
    | _, _ => 0

/-- Entrywise evaluation of `openLoopAngularMatrix`. -/
@[simp] theorem openLoopAngularMatrix_apply (γ₁ γ₂ : ℝ) (i j : Fin 2) :
    openLoopAngularMatrix γ₁ γ₂ i j =
      match i, j with
      | 0, 1 => 1
      | 1, 0 => -γ₂
      | 1, 1 => -γ₁
      | _, _ => 0 := rfl

/-- Hurwitz stability criterion for the unforced open-loop angular system:
`openLoopAngularMatrix γ₁ γ₂` is Hurwitz stable if and only if `γ₁ > 0` and `γ₂ > 0`. -/
theorem isHurwitzStable_openLoopAngularMatrix_iff (γ₁ γ₂ : ℝ) :
    (openLoopAngularMatrix γ₁ γ₂).IsHurwitzStable ↔ 0 < γ₁ ∧ 0 < γ₂ := by
  rw [Matrix.isHurwitzStable_fin_two_iff]
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, openLoopAngularMatrix_apply]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- In the supersonic regime (`γ₁ > 0` and `γ₂ < 0`), the unforced open-loop angular system is not
globally exponentially stable, motivating active feedback control. -/
theorem not_isGloballyExpStable_openLoopAngularMatrix_of_supersonic {γ₁ γ₂ : ℝ} (hγ₂ : γ₂ < 0) :
    ¬ IsGloballyExpStable (openLoopAngularMatrix γ₁ γ₂) := by
  rw [isGloballyExpStable_iff_isHurwitzStable, isHurwitzStable_openLoopAngularMatrix_iff]
  intro ⟨_, hpos⟩
  linarith

end

end Papers.arxiv_2607_18251
