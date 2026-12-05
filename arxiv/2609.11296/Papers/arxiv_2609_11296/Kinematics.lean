module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Caravaca Gallego, Pini Gurfil,
   Hector Rotstein, "Geometric Analysis of Doppler-Based Navigation with Low Earth Orbit
   Satellites", arXiv:2609.11296 (v1), https://arxiv.org/abs/2609.11296. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11296.DopplerModel

import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic

/-!
# 3D Euclidean Circular-Orbit Kinematics and Clock-Bias Projection Derivation

Formalization of Section 3.1 (orbit-aligned orthonormal triad derivation of the two projections
forming the clock-bias sensitivity `c(z; β, χ)` and the 3D Euclidean Earth--receiver--satellite
Law of Cosines) and the `eq:term1_restate` projection decomposition of Section 4.2 of Carlos
Caravaca Gallego, Pini Gurfil, and Hector Rotstein, *Geometric Analysis of Doppler-Based
Navigation with Low Earth Orbit Satellites* (`arXiv:2609.11296v1`).

## Main declarations

* `Papers.arxiv_2609_11296.CircularOrbitKinematics`: 3D Euclidean circular-orbit kinematics
  configuration encoding gravitational parameter, circular orbital radius, Earth radius, unit LOS
  vector, unit satellite velocity, and unit orbit normal.
* `Papers.arxiv_2609_11296.CircularOrbitKinematics.satPos`,
  `Papers.arxiv_2609_11296.CircularOrbitKinematics.satPos_eq`,
  `Papers.arxiv_2609_11296.CircularOrbitKinematics.law_of_cosines`.
* `Papers.arxiv_2609_11296.CircularOrbitKinematics.losRate_dot_losUnit`,
  `Papers.arxiv_2609_11296.CircularOrbitKinematics.losRate_dot_self_eq_normLosRate_sq`,
  `Papers.arxiv_2609_11296.CircularOrbitKinematics.relAccelProj_eq`,
  `Papers.arxiv_2609_11296.CircularOrbitKinematics.relVelProj_eq`,
  `Papers.arxiv_2609_11296.CircularOrbitKinematics.relVelProj_eq_normLosRate_sq`,
  `CircularOrbitKinematics.relAccelProj_add_relVelProj_eq_clockBiasSensitivity`.
* `Papers.arxiv_2609_11296.CircularOrbitKinematics.ofParams`,
  `Papers.arxiv_2609_11296.sampleCircularOrbitKinematics`,
  `Papers.arxiv_2609_11296.sampleCircularOrbitKinematics_spec`.

## Source correspondence

All references are to `main.tex` (`arXiv:2609.11296v1`):
* Section 3.1 (`\label{eq:law_of_cosines}`, `\label{eq:rho_dot_fundamental}`,
  `\label{eq:rho_dot_rsat}`--`\label{eq:coupling_analytical}`):
  `CircularOrbitKinematics`, `CircularOrbitKinematics.satPos_eq`,
  `CircularOrbitKinematics.law_of_cosines`, `CircularOrbitKinematics.losRate_dot_losUnit`,
  `CircularOrbitKinematics.losRate_dot_self_eq_normLosRate_sq`,
  `CircularOrbitKinematics.relAccelProj_eq`, `CircularOrbitKinematics.relVelProj_eq`,
  `CircularOrbitKinematics.relAccelProj_add_relVelProj_eq_clockBiasSensitivity`.
* Section 4.2 (`\label{eq:term1_restate}`):
  `CircularOrbitKinematics.relAccelProj_eq`,
  `CircularOrbitKinematics.relVelProj_eq_normLosRate_sq`.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2609_11296

private theorem dotProduct_sq_le_mul_self (u v : Fin 3 → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  have hnonneg :
      0 ≤ ((v ⬝ᵥ v) • u - (u ⬝ᵥ v) • v) ⬝ᵥ ((v ⬝ᵥ v) • u - (u ⬝ᵥ v) • v) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hexp :
      ((v ⬝ᵥ v) • u - (u ⬝ᵥ v) • v) ⬝ᵥ ((v ⬝ᵥ v) • u - (u ⬝ᵥ v) • v) =
        (v ⬝ᵥ v) * ((u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm v u]
    ring
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)) with hv0 | hvpos
  · have hv0' : (∑ i : Fin 3, v i * v i) = 0 := hv0.symm
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg (v i))] at hv0'
    have hvz : v = 0 := by
      ext i
      exact mul_self_eq_zero.mp (hv0' i (Finset.mem_univ i))
    simp [hvz]
  · change 0 < v ⬝ᵥ v at hvpos
    nlinarith

private theorem linComb_orthonormal_dot_self {u v : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1)
    (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0) (a b : ℝ) :
    (a • u + b • v) ⬝ᵥ (a • u + b • v) = a ^ 2 + b ^ 2 := by
  rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, hu, hv, dotProduct_comm v u, huv]
  ring

private theorem linComb_orthonormal_dot_linComb {u v : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1)
    (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0) (a1 b1 a2 b2 : ℝ) :
    (a1 • u + b1 • v) ⬝ᵥ (a2 • u + b2 • v) = a1 * a2 + b1 * b2 := by
  rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, hu, hv, dotProduct_comm v u, huv]
  ring

/-- Parseval identity for an orthonormal triad `(e₁, e₂, e₃)` in `ℝ³`:
`(x ⬝ᵥ e₁) ^ 2 + (x ⬝ᵥ e₂) ^ 2 + (x ⬝ᵥ e₃) ^ 2 = x ⬝ᵥ x`. -/
theorem dotProduct_sq_sum_orthonormalTriad (e1 e2 e3 x : Fin 3 → ℝ)
    (h11 : e1 ⬝ᵥ e1 = 1) (h22 : e2 ⬝ᵥ e2 = 1) (h33 : e3 ⬝ᵥ e3 = 1)
    (h12 : e1 ⬝ᵥ e2 = 0) (h13 : e1 ⬝ᵥ e3 = 0) (h23 : e2 ⬝ᵥ e3 = 0) :
    (x ⬝ᵥ e1) ^ 2 + (x ⬝ᵥ e2) ^ 2 + (x ⬝ᵥ e3) ^ 2 = x ⬝ᵥ x := by
  set y : Fin 3 → ℝ := x - (x ⬝ᵥ e1) • e1 - (x ⬝ᵥ e2) • e2 - (x ⬝ᵥ e3) • e3
  have hy1 : y ⬝ᵥ e1 = 0 := by
    simp only [y, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [h11, dotProduct_comm e2 e1, h12, dotProduct_comm e3 e1, h13]
    ring
  have hy2 : y ⬝ᵥ e2 = 0 := by
    simp only [y, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [h12, h22, dotProduct_comm e3 e2, h23]
    ring
  have hy3 : y ⬝ᵥ e3 = 0 := by
    simp only [y, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [h13, h23, h33]
    ring
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![e1, e2, e3]
  have hmul : Q * Qᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_three]
    · simpa [dotProduct, Fin.sum_univ_three] using h11
    · simpa [dotProduct, Fin.sum_univ_three] using h12
    · simpa [dotProduct, Fin.sum_univ_three] using h13
    · simpa [dotProduct, Fin.sum_univ_three, mul_comm] using h12
    · simpa [dotProduct, Fin.sum_univ_three] using h22
    · simpa [dotProduct, Fin.sum_univ_three] using h23
    · simpa [dotProduct, Fin.sum_univ_three, mul_comm] using h13
    · simpa [dotProduct, Fin.sum_univ_three, mul_comm] using h23
    · simpa [dotProduct, Fin.sum_univ_three] using h33
  have hdet_mul : Q.det * Qᵀ.det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  have hunit : IsUnit Q.det :=
    ⟨⟨Q.det, Qᵀ.det, hdet_mul, mul_comm Q.det Qᵀ.det ▸ hdet_mul⟩, rfl⟩
  have hinv : Qᵀ = Q⁻¹ := (Matrix.inv_eq_right_inv hmul).symm
  have hmul' : Qᵀ * Q = 1 := by
    rw [hinv]
    exact Matrix.nonsing_inv_mul Q hunit
  have hyQ : y ᵥ* Qᵀ = 0 := by
    ext j
    fin_cases j
    · simpa [Q, Matrix.vecMul, dotProduct, Fin.sum_univ_three] using hy1
    · simpa [Q, Matrix.vecMul, dotProduct, Fin.sum_univ_three] using hy2
    · simpa [Q, Matrix.vecMul, dotProduct, Fin.sum_univ_three] using hy3
  have hy0 : y = 0 := by
    calc
      y = y ᵥ* (1 : Matrix (Fin 3) (Fin 3) ℝ) := (Matrix.vecMul_one y).symm
      _ = y ᵥ* (Qᵀ * Q) := by rw [hmul']
      _ = (y ᵥ* Qᵀ) ᵥ* Q := (Matrix.vecMul_vecMul y Qᵀ Q).symm
      _ = 0 ᵥ* Q := by rw [hyQ]
      _ = 0 := Matrix.zero_vecMul Q
  have hx_decomp : x = (x ⬝ᵥ e1) • e1 + (x ⬝ᵥ e2) • e2 + (x ⬝ᵥ e3) • e3 := by
    have := sub_eq_zero.mp hy0
    linear_combination this
  have hx_sq : x ⬝ᵥ x =
      ((x ⬝ᵥ e1) • e1 + (x ⬝ᵥ e2) • e2 + (x ⬝ᵥ e3) • e3) ⬝ᵥ x := by
    nth_rw 1 [hx_decomp]
  rw [hx_sq]
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul,
    dotProduct_comm e1 x, dotProduct_comm e2 x, dotProduct_comm e3 x]
  ring

/-- Complete 3D Euclidean circular-orbit configuration for a single satellite and stationary
receiver, encoding the gravitational parameter `μ > 0`, circular orbital radius `a_orb > R_E > 0`,
unit line-of-sight vector `ρ̂`, unit along-track satellite velocity vector `v̂_sat`, and unit
orbit-normal vector `ĥ` forming an orthonormal triad `(r̂_sat, v̂_sat, ĥ)` with the Earth-center
radial unit vector `r̂_sat = β • ẑ_ENU + κ • ρ̂`. -/
@[ext]
structure CircularOrbitKinematics where
  /-- Gravitational parameter `μ > 0`. -/
  gravParam : ℝ
  /-- Circular orbital radius `a_orb > R_E`. -/
  orbitalRadius : ℝ
  /-- Spherical Earth radius `R_E > 0`. -/
  earthRadius : ℝ
  /-- Unit line-of-sight vector `ρ̂` from receiver to satellite. -/
  losUnit : Fin 3 → ℝ
  /-- Unit along-track satellite velocity vector `v̂_sat`. -/
  satVelUnit : Fin 3 → ℝ
  /-- Unit orbit-normal vector `ĥ`. -/
  orbitNormalUnit : Fin 3 → ℝ
  /-- Strict positivity of gravitational parameter `μ`. -/
  gravParam_pos : 0 < gravParam
  /-- Strict positivity of Earth radius `R_E`. -/
  earthRadius_pos : 0 < earthRadius
  /-- Circular LEO radius strictly exceeds Earth radius `R_E < a_orb`. -/
  earthRadius_lt_orbitalRadius : earthRadius < orbitalRadius
  /-- `losUnit` has unit norm. -/
  losUnit_dot_self : losUnit ⬝ᵥ losUnit = 1
  /-- `satVelUnit` has unit norm. -/
  satVelUnit_dot_self : satVelUnit ⬝ᵥ satVelUnit = 1
  /-- `orbitNormalUnit` has unit norm. -/
  orbitNormalUnit_dot_self : orbitNormalUnit ⬝ᵥ orbitNormalUnit = 1
  /-- Circular-orbit orthogonality between radial vector and velocity vector. -/
  radialUnit_dot_satVelUnit :
    ((earthRadius / orbitalRadius) • zenithUnitVec +
        normSlantRange (losUnit ⬝ᵥ zenithUnitVec) (earthRadius / orbitalRadius) • losUnit) ⬝ᵥ
      satVelUnit = 0
  /-- Orthogonality between radial vector and orbit normal. -/
  radialUnit_dot_orbitNormalUnit :
    ((earthRadius / orbitalRadius) • zenithUnitVec +
        normSlantRange (losUnit ⬝ᵥ zenithUnitVec) (earthRadius / orbitalRadius) • losUnit) ⬝ᵥ
      orbitNormalUnit = 0
  /-- Orthogonality between velocity vector and orbit normal. -/
  satVelUnit_dot_orbitNormalUnit : satVelUnit ⬝ᵥ orbitNormalUnit = 0

namespace CircularOrbitKinematics

/-- Sine of the satellite elevation angle `z = sin ε = ρ̂ ⬝ᵥ ẑ_ENU` derived from `losUnit`. -/
def elevSin (k : CircularOrbitKinematics) : ℝ :=
  k.losUnit ⬝ᵥ zenithUnitVec

/-- Definitional equation for `CircularOrbitKinematics.elevSin`. -/
theorem elevSin_def (k : CircularOrbitKinematics) :
    k.elevSin = k.losUnit ⬝ᵥ zenithUnitVec := by rfl

/-- Velocity--LOS aspect angle `χ = atan2(|ρ̂ ⬝ᵥ ĥ|, |ρ̂ ⬝ᵥ v̂_sat|) ∈ [0, π / 2]` derived from the
orbit-normal and along-track projections of `losUnit`. -/
def aspectAngle (k : CircularOrbitKinematics) : ℝ :=
  atan2Nonneg |k.losUnit ⬝ᵥ k.orbitNormalUnit| |k.losUnit ⬝ᵥ k.satVelUnit|

/-- Definitional equation for `CircularOrbitKinematics.aspectAngle`. -/
theorem aspectAngle_def (k : CircularOrbitKinematics) :
    k.aspectAngle = atan2Nonneg |k.losUnit ⬝ᵥ k.orbitNormalUnit| |k.losUnit ⬝ᵥ k.satVelUnit| := by
  rfl

/-- Altitude ratio `β = R_E / a_orb` of a `CircularOrbitKinematics`. -/
def beta (k : CircularOrbitKinematics) : ℝ :=
  k.earthRadius / k.orbitalRadius

/-- Definitional equation for `CircularOrbitKinematics.beta`. -/
theorem beta_def (k : CircularOrbitKinematics) :
    k.beta = k.earthRadius / k.orbitalRadius := by rfl

/-- Normalized slant range `κ = normSlantRange k.elevSin k.beta`. -/
def kappa (k : CircularOrbitKinematics) : ℝ :=
  normSlantRange k.elevSin k.beta

/-- Definitional equation for `CircularOrbitKinematics.kappa`. -/
theorem kappa_def (k : CircularOrbitKinematics) :
    k.kappa = normSlantRange k.elevSin k.beta := by rfl

/-- Earth-center-to-satellite unit radial vector `r̂_sat = β • zenithUnitVec + κ • losUnit`. -/
def radialUnit (k : CircularOrbitKinematics) : Fin 3 → ℝ :=
  k.beta • zenithUnitVec + k.kappa • k.losUnit

/-- Definitional equation for `CircularOrbitKinematics.radialUnit`. -/
theorem radialUnit_def (k : CircularOrbitKinematics) :
    k.radialUnit = k.beta • zenithUnitVec + k.kappa • k.losUnit := by rfl

/-- Slant range `ρ = a_orb * κ`. -/
def slantRange (k : CircularOrbitKinematics) : ℝ :=
  k.orbitalRadius * k.kappa

/-- Definitional equation for `CircularOrbitKinematics.slantRange`. -/
theorem slantRange_def (k : CircularOrbitKinematics) :
    k.slantRange = k.orbitalRadius * k.kappa := by rfl

/-- Satellite position vector `r_sat = R_E • zenithUnitVec + ρ • losUnit` relative to Earth's
center in ENU coordinates. -/
def satPos (k : CircularOrbitKinematics) : Fin 3 → ℝ :=
  k.earthRadius • zenithUnitVec + k.slantRange • k.losUnit

/-- Definitional equation for `CircularOrbitKinematics.satPos`. -/
theorem satPos_def (k : CircularOrbitKinematics) :
    k.satPos = k.earthRadius • zenithUnitVec + k.slantRange • k.losUnit := by rfl

/-- Circular orbital speed `v_sat = √(μ / a_orb)`. -/
def satSpeed (k : CircularOrbitKinematics) : ℝ :=
  Real.sqrt (k.gravParam / k.orbitalRadius)

/-- Definitional equation for `CircularOrbitKinematics.satSpeed`. -/
theorem satSpeed_def (k : CircularOrbitKinematics) :
    k.satSpeed = Real.sqrt (k.gravParam / k.orbitalRadius) := by rfl

/-- Stationary-receiver relative velocity vector `v̄ = -v_sat • satVelUnit`. -/
def relVel (k : CircularOrbitKinematics) : Fin 3 → ℝ :=
  -k.satSpeed • k.satVelUnit

/-- Definitional equation for `CircularOrbitKinematics.relVel`. -/
theorem relVel_def (k : CircularOrbitKinematics) :
    k.relVel = -k.satSpeed • k.satVelUnit := by rfl

/-- Stationary-receiver relative acceleration vector `v̄̇ = (μ / a_orb ^ 2) • radialUnit`. -/
def relAccel (k : CircularOrbitKinematics) : Fin 3 → ℝ :=
  (k.gravParam / k.orbitalRadius ^ 2) • k.radialUnit

/-- Definitional equation for `CircularOrbitKinematics.relAccel`. -/
theorem relAccel_def (k : CircularOrbitKinematics) :
    k.relAccel = (k.gravParam / k.orbitalRadius ^ 2) • k.radialUnit := by rfl

/-- Line-of-sight rate vector `ρ̂̇ = v_rel,⊥ / ρ` for a stationary receiver. -/
def losRate (k : CircularOrbitKinematics) : Fin 3 → ℝ :=
  (1 / k.slantRange) • (-k.relVel - ((k.losUnit ⬝ᵥ (-k.relVel)) • k.losUnit))

/-- Definitional equation for `CircularOrbitKinematics.losRate`. -/
theorem losRate_def (k : CircularOrbitKinematics) :
    k.losRate = (1 / k.slantRange) • (-k.relVel - ((k.losUnit ⬝ᵥ (-k.relVel)) • k.losUnit)) := by
  rfl

/-- Positivity of orbital radius in `CircularOrbitKinematics`. -/
theorem orbitalRadius_pos (k : CircularOrbitKinematics) :
    0 < k.orbitalRadius :=
  k.earthRadius_pos.trans k.earthRadius_lt_orbitalRadius

/-- `k.beta ∈ (0, 1)`. -/
theorem beta_mem_Ioo (k : CircularOrbitKinematics) :
    0 < k.beta ∧ k.beta < 1 :=
  ⟨div_pos k.earthRadius_pos k.orbitalRadius_pos,
    (div_lt_one k.orbitalRadius_pos).mpr k.earthRadius_lt_orbitalRadius⟩

/-- Physical elevation bound `|k.elevSin| ≤ 1` derived from unit norm of `losUnit`. -/
theorem abs_elevSin_le_one (k : CircularOrbitKinematics) :
    |k.elevSin| ≤ 1 := by
  have hcs := dotProduct_sq_le_mul_self k.losUnit zenithUnitVec
  rw [k.losUnit_dot_self, zenithUnitVec_dot_self, mul_one, ← k.elevSin_def, ← sq_abs] at hcs
  nlinarith [abs_nonneg k.elevSin]

/-- Range bound `k.aspectAngle ∈ [0, π / 2]`. -/
theorem aspectAngle_mem_Icc (k : CircularOrbitKinematics) :
    0 ≤ k.aspectAngle ∧ k.aspectAngle ≤ Real.pi / 2 :=
  atan2Nonneg_mem_Icc (abs_nonneg _) (abs_nonneg _)

/-- Unit Euclidean norm `k.radialUnit ⬝ᵥ k.radialUnit = 1` of the radial vector. -/
theorem radialUnit_dot_self (k : CircularOrbitKinematics) :
    k.radialUnit ⬝ᵥ k.radialUnit = 1 := by
  obtain ⟨hβ0, hβ1⟩ := k.beta_mem_Ioo
  have hid := normSlantRange_sq_identity k.elevSin (by nlinarith)
  rw [k.radialUnit_def, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, zenithUnitVec_dot_self, k.losUnit_dot_self,
    dotProduct_comm zenithUnitVec k.losUnit, ← k.elevSin_def]
  rw [← k.kappa_def] at hid
  linarith

/-- Identification `k.satPos = k.orbitalRadius • k.radialUnit`. -/
theorem satPos_eq (k : CircularOrbitKinematics) :
    k.satPos = k.orbitalRadius • k.radialUnit := by
  have hR : k.orbitalRadius ≠ 0 := k.orbitalRadius_pos.ne'
  rw [k.satPos_def, k.radialUnit_def, smul_add, smul_smul, smul_smul, k.beta_def,
    mul_div_cancel₀ _ hR, ← k.slantRange_def]

/-- Circular-orbit squared-radius identity `k.satPos ⬝ᵥ k.satPos = k.orbitalRadius ^ 2`. -/
theorem satPos_dot_self (k : CircularOrbitKinematics) :
    k.satPos ⬝ᵥ k.satPos = k.orbitalRadius ^ 2 := by
  rw [k.satPos_eq, smul_dotProduct, dotProduct_smul, k.radialUnit_dot_self, smul_eq_mul,
    smul_eq_mul, mul_one, sq]

/-- 3D Euclidean Earth--receiver--satellite triangle Law of Cosines on `CircularOrbitKinematics`:
`a_orb ^ 2 = R_E ^ 2 + ρ ^ 2 + 2 * R_E * ρ * z`. -/
theorem law_of_cosines (k : CircularOrbitKinematics) :
    k.orbitalRadius ^ 2 = k.earthRadius ^ 2 + k.slantRange ^ 2 +
      2 * k.earthRadius * k.slantRange * k.elevSin := by
  have hsq := k.satPos_dot_self
  rw [k.satPos_def, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, zenithUnitVec_dot_self, k.losUnit_dot_self,
    dotProduct_comm zenithUnitVec k.losUnit, ← k.elevSin_def] at hsq
  linarith

/-- Radial inner product identity `losUnit ⬝ᵥ radialUnit = β * z + κ`. -/
theorem losUnit_dot_radialUnit (k : CircularOrbitKinematics) :
    k.losUnit ⬝ᵥ k.radialUnit = k.beta * k.elevSin + k.kappa := by
  rw [k.radialUnit_def, dotProduct_add, dotProduct_smul, dotProduct_smul, k.losUnit_dot_self,
    ← k.elevSin_def, smul_eq_mul, smul_eq_mul, mul_one]

/-- Along-track squared projection identity
`(losUnit ⬝ᵥ satVelUnit) ^ 2 = β ^ 2 * (1 - z ^ 2) * cos χ ^ 2` derived from Parseval's identity
on the orthonormal triad `(r̂_sat, v̂_sat, ĥ)`. -/
theorem losUnit_dot_satVelUnit_sq (k : CircularOrbitKinematics) :
    (k.losUnit ⬝ᵥ k.satVelUnit) ^ 2 =
      k.beta ^ 2 * (1 - k.elevSin ^ 2) * Real.cos k.aspectAngle ^ 2 := by
  obtain ⟨hβ0, hβ1⟩ := k.beta_mem_Ioo
  have hβsq : k.beta ^ 2 ≤ 1 := by nlinarith
  have hparseval := dotProduct_sq_sum_orthonormalTriad k.radialUnit k.satVelUnit
    k.orbitNormalUnit k.losUnit k.radialUnit_dot_self k.satVelUnit_dot_self
    k.orbitNormalUnit_dot_self k.radialUnit_dot_satVelUnit
    k.radialUnit_dot_orbitNormalUnit k.satVelUnit_dot_orbitNormalUnit
  have hadd := add_normSlantRange_sq k.elevSin hβsq
  rw [← k.kappa_def] at hadd
  rw [k.losUnit_dot_self, k.losUnit_dot_radialUnit, hadd] at hparseval
  have hsum_sq :
      (k.losUnit ⬝ᵥ k.satVelUnit) ^ 2 + (k.losUnit ⬝ᵥ k.orbitNormalUnit) ^ 2 =
        k.beta ^ 2 * (1 - k.elevSin ^ 2) := by
    linarith
  have hatan := mul_cos_sq_atan2Nonneg
    |k.losUnit ⬝ᵥ k.orbitNormalUnit| |k.losUnit ⬝ᵥ k.satVelUnit|
  rw [sq_abs, sq_abs, hsum_sq, ← k.aspectAngle_def] at hatan
  exact hatan.symm

/-- First projection identity:
`(losUnit ⬝ᵥ relAccel) / clockScale = ((1 - β) / β) * (β * z + κ)`. -/
theorem relAccelProj_eq (k : CircularOrbitKinematics) :
    (k.losUnit ⬝ᵥ k.relAccel) / clockScale k.gravParam k.orbitalRadius k.earthRadius =
      ((1 - k.beta) / k.beta) * (k.beta * k.elevSin + k.kappa) := by
  obtain ⟨hβ0, hβ1⟩ := k.beta_mem_Ioo
  rw [k.relAccel_def, dotProduct_smul, smul_eq_mul, k.losUnit_dot_radialUnit, clockScale_def,
    ← k.beta_def]
  field_simp [k.gravParam_pos.ne', k.orbitalRadius_pos.ne', hβ0.ne', (sub_pos.mpr hβ1).ne']

/-- Second projection identity:
`(losRate ⬝ᵥ relVel) / clockScale = -((1 - β) / (β * κ)) * (1 - (losUnit ⬝ᵥ satVelUnit) ^ 2)`. -/
theorem relVelProj_eq (k : CircularOrbitKinematics) :
    (k.losRate ⬝ᵥ k.relVel) / clockScale k.gravParam k.orbitalRadius k.earthRadius =
      -((1 - k.beta) / (k.beta * k.kappa)) * (1 - (k.losUnit ⬝ᵥ k.satVelUnit) ^ 2) := by
  obtain ⟨hβ0, hβ1⟩ := k.beta_mem_Ioo
  have hκpos : 0 < k.kappa := normSlantRange_pos k.elevSin hβ0 hβ1
  have hv2 : k.satSpeed ^ 2 = k.gravParam / k.orbitalRadius := by
    rw [k.satSpeed_def]
    exact Real.sq_sqrt (div_pos k.gravParam_pos k.orbitalRadius_pos).le
  have hnegvel : -k.relVel = k.satSpeed • k.satVelUnit := by
    rw [k.relVel_def, neg_smul, neg_neg]
  have hdot_raw :
      k.losRate ⬝ᵥ k.relVel =
        -(k.satSpeed ^ 2 / k.slantRange) * (1 - (k.losUnit ⬝ᵥ k.satVelUnit) ^ 2) := by
    rw [k.losRate_def, hnegvel, k.relVel_def, smul_dotProduct, dotProduct_smul, sub_dotProduct,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, k.satVelUnit_dot_self,
      dotProduct_comm k.losUnit k.satVelUnit, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    ring
  rw [hdot_raw, hv2, k.slantRange_def, clockScale_def, ← k.beta_def]
  have hμne : k.gravParam ≠ 0 := k.gravParam_pos.ne'
  have hRne : k.orbitalRadius ≠ 0 := k.orbitalRadius_pos.ne'
  field_simp [hμne, hRne, hκpos.ne', hβ0.ne', (sub_pos.mpr hβ1).ne']

/-- Exact equivalence of the two forms of `sin ^ 2 α_v = 1 - (losUnit ⬝ᵥ satVelUnit) ^ 2`:
`1 - β ^ 2 * (1 - z ^ 2) * cos χ ^ 2 = (β * z + κ) ^ 2 + β ^ 2 * (1 - z ^ 2) * sin χ ^ 2`. -/
theorem one_sub_losUnit_dot_satVelUnit_sq (k : CircularOrbitKinematics) :
    1 - (k.losUnit ⬝ᵥ k.satVelUnit) ^ 2 =
      (k.beta * k.elevSin + k.kappa) ^ 2 +
        k.beta ^ 2 * (1 - k.elevSin ^ 2) * Real.sin k.aspectAngle ^ 2 := by
  obtain ⟨hβ0, hβ1⟩ := k.beta_mem_Ioo
  have hβsq : k.beta ^ 2 ≤ 1 := by nlinarith
  have hadd : (k.beta * k.elevSin + k.kappa) ^ 2 = 1 - k.beta ^ 2 * (1 - k.elevSin ^ 2) := by
    rw [k.kappa_def]
    exact add_normSlantRange_sq k.elevSin hβsq
  have hsc : Real.sin k.aspectAngle ^ 2 + Real.cos k.aspectAngle ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq k.aspectAngle
  rw [k.losUnit_dot_satVelUnit_sq, hadd]
  linear_combination -k.beta ^ 2 * (1 - k.elevSin ^ 2) * hsc

/-- Exact derivation of the closed-form clock-bias sensitivity `clockBiasSensitivity z β χ` from the
sum of the relative-acceleration projection and relative-velocity projection in
`CircularOrbitKinematics`. -/
theorem relAccelProj_add_relVelProj_eq_clockBiasSensitivity (k : CircularOrbitKinematics) :
    (k.losUnit ⬝ᵥ k.relAccel + k.losRate ⬝ᵥ k.relVel) /
        clockScale k.gravParam k.orbitalRadius k.earthRadius =
      clockBiasSensitivity k.elevSin k.beta k.aspectAngle := by
  obtain ⟨hβ0, hβ1⟩ := k.beta_mem_Ioo
  have hκpos : 0 < k.kappa := normSlantRange_pos k.elevSin hβ0 hβ1
  rw [add_div, k.relAccelProj_eq, k.relVelProj_eq, k.one_sub_losUnit_dot_satVelUnit_sq,
    clockBiasSensitivity_def, ← k.kappa_def]
  field_simp [hβ0.ne', hκpos.ne']
  ring

/-- Transversality of the line-of-sight rate: `losRate ⬝ᵥ losUnit = 0`. -/
theorem losRate_dot_losUnit (k : CircularOrbitKinematics) :
    k.losRate ⬝ᵥ k.losUnit = 0 := by
  rw [k.losRate_def, smul_dotProduct, sub_dotProduct, smul_dotProduct, k.losUnit_dot_self,
    smul_eq_mul, smul_eq_mul, mul_one, dotProduct_comm (-k.relVel) k.losUnit, sub_self, mul_zero]

private theorem sqrt_one_sub_beta_sq_mul_cos_sq (k : CircularOrbitKinematics) :
    Real.sqrt (1 - k.beta ^ 2 * (1 - k.elevSin ^ 2) * Real.cos k.aspectAngle ^ 2) ^ 2 =
      1 - (k.losUnit ⬝ᵥ k.satVelUnit) ^ 2 := by
  have hrad_nonneg :
      0 ≤ 1 - k.beta ^ 2 * (1 - k.elevSin ^ 2) * Real.cos k.aspectAngle ^ 2 := by
    have h1z : 0 ≤ 1 - k.elevSin ^ 2 := by nlinarith [abs_le.mp k.abs_elevSin_le_one]
    rw [← k.losUnit_dot_satVelUnit_sq, k.one_sub_losUnit_dot_satVelUnit_sq]
    positivity
  rw [Real.sq_sqrt hrad_nonneg, k.losUnit_dot_satVelUnit_sq]

/-- Squared normalized LOS-rate magnitude identity:
`(losRate ⬝ᵥ losRate) / posScale ^ 2 = normLosRate z β χ ^ 2`. -/
theorem losRate_dot_self_eq_normLosRate_sq (k : CircularOrbitKinematics) :
    (k.losRate ⬝ᵥ k.losRate) / posScale k.gravParam k.orbitalRadius k.earthRadius ^ 2 =
      normLosRate k.elevSin k.beta k.aspectAngle ^ 2 := by
  obtain ⟨hβ0, hβ1⟩ := k.beta_mem_Ioo
  have hκpos : 0 < k.kappa := normSlantRange_pos k.elevSin hβ0 hβ1
  have hv2 : k.satSpeed ^ 2 = k.gravParam / k.orbitalRadius := by
    rw [k.satSpeed_def]
    exact Real.sq_sqrt (div_pos k.gravParam_pos k.orbitalRadius_pos).le
  have hnegvel : -k.relVel = k.satSpeed • k.satVelUnit := by
    rw [k.relVel_def, neg_smul, neg_neg]
  have hdot_self :
      k.losRate ⬝ᵥ k.losRate =
        (k.satSpeed ^ 2 / k.slantRange ^ 2) * (1 - (k.losUnit ⬝ᵥ k.satVelUnit) ^ 2) := by
    rw [k.losRate_def, hnegvel, smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub,
      dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
      smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, k.satVelUnit_dot_self,
      k.losUnit_dot_self, dotProduct_comm k.satVelUnit k.losUnit, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have hsqrt_posScale :
      Real.sqrt (k.gravParam / k.orbitalRadius ^ 3) ^ 2 = k.gravParam / k.orbitalRadius ^ 3 :=
    Real.sq_sqrt (div_pos k.gravParam_pos (pow_pos k.orbitalRadius_pos 3)).le
  rw [hdot_self, hv2, k.slantRange_def, posScale_def, normLosRate_def, ← k.beta_def,
    ← k.kappa_def, div_pow, mul_pow, mul_pow, div_pow, mul_pow, one_pow,
    k.sqrt_one_sub_beta_sq_mul_cos_sq, hsqrt_posScale]
  have hμne : k.gravParam ≠ 0 := k.gravParam_pos.ne'
  have hRne : k.orbitalRadius ≠ 0 := k.orbitalRadius_pos.ne'
  field_simp [hμne, hRne, hκpos.ne', (sub_pos.mpr hβ1).ne']

/-- Second projection expressed via the squared normalized LOS-rate magnitude:
`(losRate ⬝ᵥ relVel) / clockScale = -(κ / (β * (1 - β))) * normLosRate z β χ ^ 2`. -/
theorem relVelProj_eq_normLosRate_sq (k : CircularOrbitKinematics) :
    (k.losRate ⬝ᵥ k.relVel) / clockScale k.gravParam k.orbitalRadius k.earthRadius =
      -(k.kappa / (k.beta * (1 - k.beta))) * normLosRate k.elevSin k.beta k.aspectAngle ^ 2 := by
  obtain ⟨hβ0, hβ1⟩ := k.beta_mem_Ioo
  have hκpos : 0 < k.kappa := normSlantRange_pos k.elevSin hβ0 hβ1
  rw [k.relVelProj_eq, normLosRate_def, ← k.kappa_def, div_pow, mul_pow,
    k.sqrt_one_sub_beta_sq_mul_cos_sq]
  field_simp [hβ0.ne', (sub_pos.mpr hβ1).ne', hκpos.ne']

end CircularOrbitKinematics

/-- Auxiliary unit vector in the North--Up meridian plane orthogonal to the Earth-center radial
vector `beta • zenithUnitVec + normSlantRange (Real.sin elev) beta • losUnitVec elev 0`. -/
private def meridianPerpUnit (beta elev : ℝ) : Fin 3 → ℝ :=
  ![0, -(beta + normSlantRange (Real.sin elev) beta * Real.sin elev),
    normSlantRange (Real.sin elev) beta * Real.cos elev]

private theorem meridianPerpUnit_dot_self {β : ℝ} (elev : ℝ) (hβ : β ^ 2 ≤ 1) :
    meridianPerpUnit β elev ⬝ᵥ meridianPerpUnit β elev = 1 := by
  set κ : ℝ := normSlantRange (Real.sin elev) β
  have hid := normSlantRange_sq_identity (Real.sin elev) hβ
  have hsc1 : Real.cos elev ^ 2 + Real.sin elev ^ 2 = 1 := Real.cos_sq_add_sin_sq elev
  rw [dotProduct, Fin.sum_univ_three]
  simp only [meridianPerpUnit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc
    0 * 0 + -(β + κ * Real.sin elev) * -(β + κ * Real.sin elev) +
        κ * Real.cos elev * (κ * Real.cos elev)
      = β ^ 2 + κ ^ 2 * (Real.cos elev ^ 2 + Real.sin elev ^ 2) +
          2 * β * Real.sin elev * κ := by ring
    _ = β ^ 2 + κ ^ 2 * 1 + 2 * β * Real.sin elev * κ := by rw [hsc1]
    _ = 1 := by linear_combination -hid

private theorem radialUnit_dot_meridianPerpUnit (β elev : ℝ) :
    (β • zenithUnitVec + normSlantRange (Real.sin elev) β • losUnitVec elev 0) ⬝ᵥ
      meridianPerpUnit β elev = 0 := by
  rw [dotProduct, Fin.sum_univ_three]
  simp [zenithUnitVec_def, losUnitVec_zero, losUnitVec_one, losUnitVec_two, meridianPerpUnit]
  ring

private theorem meridianPerpUnit_dot_east (β elev : ℝ) :
    meridianPerpUnit β elev ⬝ᵥ (![1, 0, 0] : Fin 3 → ℝ) = 0 := by
  rw [dotProduct, Fin.sum_univ_three]
  simp [meridianPerpUnit]

private theorem radialUnit_dot_east (β elev : ℝ) :
    (β • zenithUnitVec + normSlantRange (Real.sin elev) β • losUnitVec elev 0) ⬝ᵥ
      (![1, 0, 0] : Fin 3 → ℝ) = 0 := by
  rw [dotProduct, Fin.sum_univ_three]
  simp [zenithUnitVec_def, losUnitVec_zero, losUnitVec_one, losUnitVec_two]

private theorem east_dot_self :
    (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ (![1, 0, 0] : Fin 3 → ℝ) = 1 := by
  rw [dotProduct, Fin.sum_univ_three]
  norm_num

namespace CircularOrbitKinematics

/-- Constructive 3D Euclidean realization of `CircularOrbitKinematics` for any gravitational
parameter `μ > 0`, circular orbital radius `a_orb > R_E > 0`, elevation angle `ε`, and
velocity--LOS aspect angle `χ`. -/
def ofParams (gravParam orbitalRadius earthRadius elev aspectAngle : ℝ)
    (hμ : 0 < gravParam) (hRE : 0 < earthRadius) (hAlt : earthRadius < orbitalRadius) :
    CircularOrbitKinematics where
  gravParam := gravParam
  orbitalRadius := orbitalRadius
  earthRadius := earthRadius
  losUnit := losUnitVec elev 0
  satVelUnit :=
    (-Real.cos aspectAngle) • meridianPerpUnit (earthRadius / orbitalRadius) elev +
      Real.sin aspectAngle • ![1, 0, 0]
  orbitNormalUnit :=
    Real.sin aspectAngle • meridianPerpUnit (earthRadius / orbitalRadius) elev +
      Real.cos aspectAngle • ![1, 0, 0]
  gravParam_pos := hμ
  earthRadius_pos := hRE
  earthRadius_lt_orbitalRadius := hAlt
  losUnit_dot_self := losUnitVec_dot_self elev 0
  satVelUnit_dot_self := by
    set β : ℝ := earthRadius / orbitalRadius
    have hR : 0 < orbitalRadius := hRE.trans hAlt
    have hβ0 : 0 ≤ β := div_nonneg hRE.le hR.le
    have hβ1 : β ≤ 1 := (div_le_one hR).mpr hAlt.le
    rw [linComb_orthonormal_dot_self (meridianPerpUnit_dot_self elev (by nlinarith))
      east_dot_self (meridianPerpUnit_dot_east β elev)]
    have hsc2 : Real.sin aspectAngle ^ 2 + Real.cos aspectAngle ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq aspectAngle
    linear_combination hsc2
  orbitNormalUnit_dot_self := by
    set β : ℝ := earthRadius / orbitalRadius
    have hR : 0 < orbitalRadius := hRE.trans hAlt
    have hβ0 : 0 ≤ β := div_nonneg hRE.le hR.le
    have hβ1 : β ≤ 1 := (div_le_one hR).mpr hAlt.le
    rw [linComb_orthonormal_dot_self (meridianPerpUnit_dot_self elev (by nlinarith))
      east_dot_self (meridianPerpUnit_dot_east β elev)]
    exact Real.sin_sq_add_cos_sq aspectAngle
  radialUnit_dot_satVelUnit := by
    rw [losUnitVec_dot_zenith, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, radialUnit_dot_meridianPerpUnit, radialUnit_dot_east]
    ring
  radialUnit_dot_orbitNormalUnit := by
    rw [losUnitVec_dot_zenith, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, radialUnit_dot_meridianPerpUnit, radialUnit_dot_east]
    ring
  satVelUnit_dot_orbitNormalUnit := by
    set β : ℝ := earthRadius / orbitalRadius
    have hR : 0 < orbitalRadius := hRE.trans hAlt
    have hβ0 : 0 ≤ β := div_nonneg hRE.le hR.le
    have hβ1 : β ≤ 1 := (div_le_one hR).mpr hAlt.le
    rw [linComb_orthonormal_dot_linComb (meridianPerpUnit_dot_self elev (by nlinarith))
      east_dot_self (meridianPerpUnit_dot_east β elev)]
    ring

/-- Elevation sine of `CircularOrbitKinematics.ofParams` equals `Real.sin elev`. -/
@[simp, grind =]
theorem ofParams_elevSin (gravParam orbitalRadius earthRadius elev aspectAngle : ℝ)
    (hμ : 0 < gravParam) (hRE : 0 < earthRadius) (hAlt : earthRadius < orbitalRadius) :
    (ofParams gravParam orbitalRadius earthRadius elev aspectAngle hμ hRE hAlt).elevSin =
      Real.sin elev := by
  rw [elevSin_def]
  exact losUnitVec_dot_zenith elev 0

/-- Aspect angle of `CircularOrbitKinematics.ofParams` recovers `aspectAngle` whenever
`aspectAngle ∈ [0, π / 2]` and `Real.cos elev ≠ 0`. -/
theorem ofParams_aspectAngle (gravParam orbitalRadius earthRadius elev aspectAngle : ℝ)
    (hμ : 0 < gravParam) (hRE : 0 < earthRadius) (hAlt : earthRadius < orbitalRadius)
    (hcos_elev : Real.cos elev ≠ 0) (hχ0 : 0 ≤ aspectAngle)
    (hχ1 : aspectAngle ≤ Real.pi / 2) :
    (ofParams gravParam orbitalRadius earthRadius elev aspectAngle hμ hRE hAlt).aspectAngle =
      aspectAngle := by
  set β : ℝ := earthRadius / orbitalRadius
  have hR : 0 < orbitalRadius := hRE.trans hAlt
  have hβpos : 0 < β := div_pos hRE hR
  have hlP : losUnitVec elev 0 ⬝ᵥ meridianPerpUnit β elev = -(β * Real.cos elev) := by
    rw [dotProduct, Fin.sum_univ_three]
    simp [losUnitVec_zero, losUnitVec_one, losUnitVec_two, meridianPerpUnit]
    ring
  have hlX : losUnitVec elev 0 ⬝ᵥ (![1, 0, 0] : Fin 3 → ℝ) = 0 := by
    rw [dotProduct, Fin.sum_univ_three]
    simp [losUnitVec_zero, losUnitVec_one, losUnitVec_two]
  have hv :
      (ofParams gravParam orbitalRadius earthRadius elev aspectAngle hμ hRE hAlt).losUnit ⬝ᵥ
        (ofParams gravParam orbitalRadius earthRadius elev aspectAngle hμ hRE hAlt).satVelUnit =
      β * Real.cos elev * Real.cos aspectAngle := by
    dsimp [ofParams]
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hlP, hlX]
    ring
  have hh :
      (ofParams gravParam orbitalRadius earthRadius elev aspectAngle hμ hRE hAlt).losUnit ⬝ᵥ
        (ofParams gravParam orbitalRadius earthRadius elev aspectAngle
          hμ hRE hAlt).orbitNormalUnit =
      -(β * Real.cos elev * Real.sin aspectAngle) := by
    dsimp [ofParams]
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hlP, hlX]
    ring
  rw [aspectAngle_def, hv, hh, abs_neg, atan2Nonneg_def]
  rcases eq_or_lt_of_le hχ1 with rfl | hχlt
  · simp [Real.cos_pi_div_two, Real.sin_pi_div_two, hβpos.ne', hcos_elev]
  · have hcos_pos : 0 < Real.cos aspectAngle :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hχlt⟩
    have hsin_nonneg : 0 ≤ Real.sin aspectAngle :=
      Real.sin_nonneg_of_nonneg_of_le_pi hχ0 (by linarith [Real.pi_pos])
    have hx_ne : |β * Real.cos elev * Real.cos aspectAngle| ≠ 0 :=
      (abs_pos.mpr (mul_ne_zero (mul_ne_zero hβpos.ne' hcos_elev) hcos_pos.ne')).ne'
    simp only [hx_ne, ↓reduceIte]
    have hdiv :
        |β * Real.cos elev * Real.sin aspectAngle| /
            |β * Real.cos elev * Real.cos aspectAngle| = Real.tan aspectAngle := by
      simp_rw [abs_mul]
      rw [abs_of_nonneg hsin_nonneg, abs_of_pos hcos_pos,
        mul_div_mul_left _ _
          (mul_ne_zero (abs_pos.mpr hβpos.ne').ne' (abs_pos.mpr hcos_elev).ne'),
        Real.tan_eq_sin_div_cos]
    rw [hdiv]
    exact Real.arctan_tan (by linarith [Real.pi_pos]) hχlt

end CircularOrbitKinematics

/-- Concrete non-degenerate off-zenith, off-horizon, off-plane circular LEO kinematics witness
(`sin ε = 3 / 5`, `β = 12 / 13`, `χ = π / 4`). -/
def sampleCircularOrbitKinematics : CircularOrbitKinematics :=
  CircularOrbitKinematics.ofParams 398600 ((13 / 12 : ℝ) * 6378) 6378 (Real.arcsin (3 / 5))
    (Real.pi / 4) (by norm_num) (by norm_num) (by norm_num)

/-- Definitional equation for `sampleCircularOrbitKinematics`. -/
theorem sampleCircularOrbitKinematics_def :
    sampleCircularOrbitKinematics =
      CircularOrbitKinematics.ofParams 398600 ((13 / 12 : ℝ) * 6378) 6378 (Real.arcsin (3 / 5))
        (Real.pi / 4) (by norm_num) (by norm_num) (by norm_num) := by rfl

/-- Exact verification of elevation sine `z = 3 / 5` and aspect angle `χ = π / 4` on
`sampleCircularOrbitKinematics`. -/
theorem sampleCircularOrbitKinematics_spec :
    sampleCircularOrbitKinematics.elevSin = 3 / 5 ∧
      sampleCircularOrbitKinematics.aspectAngle = Real.pi / 4 := by
  refine ⟨?_, ?_⟩
  · rw [sampleCircularOrbitKinematics_def, CircularOrbitKinematics.ofParams_elevSin]
    rw [Real.sin_arcsin (by norm_num) (by norm_num)]
  · rw [sampleCircularOrbitKinematics_def]
    refine CircularOrbitKinematics.ofParams_aspectAngle _ _ _ _ _ _ _ _ ?_
      (by positivity) (by linarith [Real.pi_pos])
    rw [Real.cos_arcsin]
    norm_num

end Papers.arxiv_2609_11296
