module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iulia-Maria Daia, "Complex-Time
   Parametrization of Evanescent Tunneling and Transmission Delay in non-Hermitian Scattering",
   arXiv:2608.21435 (v1), https://arxiv.org/abs/2608.21435v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2608_21435.Metric

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Five-Component Parametric Vectors and Classical Limit (`arXiv:2608.21435v1`)

This module formalizes Sections 4.4 and 4.5 of Iulia-Maria Daia,
*Complex-Time Parametrization of Evanescent Tunneling and Transmission Delay in non-Hermitian
Scattering* (`arXiv:2608.21435v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `extendedCoordVec`, `extendedCoordVecC`, `extendedScalarProduct`,
  `extendedScalarProduct_restFrame`, `extendedScalarProduct_self_restFrame`: five-component
  position vector `X^μ = (c t, x, y, z, c κ)` and bilinear pairing `A · B = g_{μν} A^μ B^ν`.
* `properTimeIntervalSq`, `complexTimeMagnitude`, `extendedProperIntervalSq`, `polarProperTime`,
  `polarKappa`, `hasDerivAt_polarProperTime`, `hasDerivAt_polarKappa`: invariant intervals,
  affine magnitude `|τ|`, polar rest-frame parametrization, and product-rule derivatives.
* `effectiveVelocity0`, `effectiveVelocity4`, `effectiveVelocityVec`,
  `hasDerivAt_extendedCoordVec_restFrame`, `effectiveVelocity_complex_comb`,
  `effectiveVelocityNormSq`, `effectiveVelocityNormSq_eq`, `effectiveVelocityNormSq_norm`:
  five-component effective velocity `U^μ = dX^μ / d|τ|` and complex squared norm `U^2`.
* `fourMomentum`, `minkowskiMetric4_fourMomentum_norm`, `effectiveMomentum0`,
  `effectiveMomentum4`, `effectiveMomentumVec`, `covariantMomentumVec`,
  `effectiveMomentumNormSq`, `effectiveMomentumNormSq_eq`: four-momentum mass-shell relation,
  five-component effective momentum `P^μ = m U^μ`, lowered momentum `P_μ`, and `P^2 = m^2 U^2`.
* `standardLorentzFactor`, `extendedEnergy`, `generalizedLorentzFactor`,
  `generalizedLorentzFactor_eq_energy_div`, `generalizedLorentzFactor_eq_velocity0_div`,
  `hasDerivAt_polarProperTime_generalizedLorentzFactor`: standard Lorentz factor `γ` and
  equivalence of the energy and affine-time derivations of `γ_5`.
* `polarKappa_classical` through `effectiveMomentumNormSq_classical_eq_fourMomentum`:
  Correspondence Principle reduction at `θ = 0`, `dθ / d|τ| = 0` to 4D Minkowski kinematics.

## Source correspondence

* Section 4.4.1: `extendedCoordVec` through `extendedCoordVecC_eq`.
* Section 4.4.2 (`\label{Sec:scalarproduct}`, Eq. `\eqref{U_squared}`): `extendedScalarProduct`
  through `extendedScalarProduct_self_restFrame`.
* Section 4.4.3 (`\label{Sec:velocity}`, Eqs. `\eqref{proper_time_normal}`,
  `\eqref{extended_proper}`, `\eqref{realtimeproper}`, `\eqref{kappa}`, `\eqref{U_0}`,
  `\eqref{U_4}`, `\eqref{U_squared}`, `\eqref{finalUsquared}`): `properTimeIntervalSq` through
  `effectiveVelocityNormSq_norm`.
* Section 4.4.4 (`\label{Sec:5-momentum}`, Eqs. `\eqref{5momentum}`, `\eqref{standardmomentum}`,
  `\eqref{P_0}`, `\eqref{Psquared}`): `fourMomentum` through `effectiveMomentumNormSq_norm`.
* Section 4.4.5 (`\label{Sec:lorentz}`, Methods 1–2, Eq. `\eqref{gammafive}`):
  `standardLorentzFactor` through `generalizedLorentzFactor_methods_agree`.
* Section 4.5: `polarKappa_classical` through
  `effectiveMomentumNormSq_classical_eq_fourMomentum`.
-/

public section

namespace Papers.arxiv_2608_21435

open Complex Matrix

/-! ### Extended Coordinate Vector and Scalar Product -/

/-- Contravariant five-component extended coordinate vector `X^μ = (c t, x, y, z, c κ)`. -/
def extendedCoordVec (c t x y z κ : ℝ) : Fin 5 → ℝ := ![c * t, x, y, z, c * κ]

theorem extendedCoordVec_def (c t x y z κ : ℝ) :
    extendedCoordVec c t x y z κ = ![c * t, x, y, z, c * κ] := by rfl
@[simp] theorem extendedCoordVec_zero (c t x y z κ : ℝ) :
    extendedCoordVec c t x y z κ 0 = c * t := by rfl
@[simp] theorem extendedCoordVec_one (c t x y z κ : ℝ) :
    extendedCoordVec c t x y z κ 1 = x := by rfl
@[simp] theorem extendedCoordVec_two (c t x y z κ : ℝ) :
    extendedCoordVec c t x y z κ 2 = y := by rfl
@[simp] theorem extendedCoordVec_three (c t x y z κ : ℝ) :
    extendedCoordVec c t x y z κ 3 = z := by rfl
@[simp] theorem extendedCoordVec_four (c t x y z κ : ℝ) :
    extendedCoordVec c t x y z κ 4 = c * κ := by rfl

/-- Complexified contravariant five-component extended coordinate vector. -/
noncomputable def extendedCoordVecC (c t x y z κ : ℝ) : Fin 5 → ℂ :=
  fun i ↦ (extendedCoordVec c t x y z κ i : ℂ)

theorem extendedCoordVecC_def (c t x y z κ : ℝ) :
    extendedCoordVecC c t x y z κ = fun i ↦ (extendedCoordVec c t x y z κ i : ℂ) := by rfl
@[simp] theorem extendedCoordVecC_apply (c t x y z κ : ℝ) (i : Fin 5) :
    extendedCoordVecC c t x y z κ i = (extendedCoordVec c t x y z κ i : ℂ) := by rfl

/-- Explicit tuple form of the complexified extended coordinate vector. -/
theorem extendedCoordVecC_eq (c t x y z κ : ℝ) :
    extendedCoordVecC c t x y z κ = ![(c * t : ℂ), x, y, z, c * κ] := by
  ext i; fin_cases i <;> simp

/-- Extended scalar product `A · B = g_{μν} A^μ B^ν` induced by `extendedMetric5`. -/
def extendedScalarProduct (A B : Fin 5 → ℂ) : ℂ := Matrix.toBilin' extendedMetric5 A B

theorem extendedScalarProduct_def (A B : Fin 5 → ℂ) :
    extendedScalarProduct A B = Matrix.toBilin' extendedMetric5 A B := by rfl

/-- Symmetry of the extended five-component scalar product (`A · B = B · A`). -/
theorem extendedScalarProduct_comm (A B : Fin 5 → ℂ) :
    extendedScalarProduct A B = extendedScalarProduct B A := extendedMetric5_isSymm.eq A B

/-- Bilinear homogeneity of the extended scalar product under complex scalar multiplication. -/
theorem extendedScalarProduct_smul (s t : ℂ) (A B : Fin 5 → ℂ) :
    extendedScalarProduct (s • A) (t • B) = s * t * extendedScalarProduct A B := by
  simp only [extendedScalarProduct_def, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

/-- Component expansion of the extended scalar product including the `-i` temporal cross-terms. -/
theorem extendedScalarProduct_eq (A B : Fin 5 → ℂ) :
    extendedScalarProduct A B = -A 0 * B 0 + A 1 * B 1 + A 2 * B 2 + A 3 * B 3 + A 4 * B 4 +
        (-I) * A 0 * B 4 + (-I) * A 4 * B 0 := by
  rw [extendedScalarProduct_def]; simp [Matrix.toBilin'_apply, Fin.sum_univ_five]; ring

/-- Projection of the extended scalar product onto `(x^0, x^4)` when the 3D pairing vanishes. -/
theorem extendedScalarProduct_restFrame {A B : Fin 5 → ℂ}
    (h3D : A 1 * B 1 + A 2 * B 2 + A 3 * B 3 = 0) :
    extendedScalarProduct A B = -A 0 * B 0 + A 4 * B 4 + (-I) * A 0 * B 4 + (-I) * A 4 * B 0 := by
  rw [extendedScalarProduct_eq]; linear_combination h3D

/-- Equivalence between the rest-frame scalar product and the `extendedTimeBlock` pairing. -/
theorem extendedScalarProduct_restFrame_timeBlock {A B : Fin 5 → ℂ}
    (h3D : A 1 * B 1 + A 2 * B 2 + A 3 * B 3 = 0) :
    extendedScalarProduct A B = Matrix.toBilin' extendedTimeBlock ![A 0, A 4] ![B 0, B 4] := by
  rw [extendedScalarProduct_restFrame h3D]; simp [Matrix.toBilin'_apply, Fin.sum_univ_two]; ring

/-- Quadratic factorization `A · A = -(A^0 + i A^4)^2` for any spatial rest-frame vector. -/
theorem extendedScalarProduct_self_restFrame {A : Fin 5 → ℂ}
    (h1 : A 1 = 0) (h2 : A 2 = 0) (h3 : A 3 = 0) :
    extendedScalarProduct A A = -(A 0 + I * A 4) ^ 2 := by
  rw [extendedScalarProduct_restFrame (by simp [h1, h2, h3])]
  linear_combination A 4 ^ 2 * I_sq

/-! ### Proper-Time Magnitude and Effective Complex-Time Velocity -/

/-- Standard squared proper-time interval `Δτ_proper^2 = Δt^2 - (Δx^2 + Δy^2 + Δz^2) / c^2`. -/
noncomputable def properTimeIntervalSq (c dt dx dy dz : ℝ) : ℝ :=
  dt ^ 2 - (dx ^ 2 + dy ^ 2 + dz ^ 2) / c ^ 2

theorem properTimeIntervalSq_def (c dt dx dy dz : ℝ) :
    properTimeIntervalSq c dt dx dy dz = dt ^ 2 - (dx ^ 2 + dy ^ 2 + dz ^ 2) / c ^ 2 := by rfl

/-- Relation `ds^2 = -c^2 Δτ_proper^2` between the 4D Minkowski line element and proper time. -/
theorem minkowskiMetric4_interval_eq_neg_mul_properTimeIntervalSq {c : ℝ} (hc : c ≠ 0)
    (dt dx dy dz : ℝ) :
    Matrix.toBilin' minkowskiMetric4 ![c * dt, dx, dy, dz] ![c * dt, dx, dy, dz] =
      -c ^ 2 * properTimeIntervalSq c dt dx dy dz := by
  rw [minkowskiMetric4_interval, properTimeIntervalSq_def]
  field_simp [pow_ne_zero 2 hc]; ring

/-- In the spatial rest frame `dx = dy = dz = 0`, proper time satisfies `Δτ_proper^2 = Δt^2`. -/
@[simp] theorem properTimeIntervalSq_restFrame (c dt : ℝ) :
    properTimeIntervalSq c dt 0 0 0 = dt ^ 2 := by simp [properTimeIntervalSq_def]

/-- Invariant complex-time affine magnitude `|τ| = √(τ_proper^2 + κ^2)`. -/
noncomputable def complexTimeMagnitude (τ_proper κ : ℝ) : ℝ := Real.sqrt (τ_proper ^ 2 + κ ^ 2)

theorem complexTimeMagnitude_def (τ_proper κ : ℝ) :
    complexTimeMagnitude τ_proper κ = Real.sqrt (τ_proper ^ 2 + κ ^ 2) := by rfl

/-- Identification of `complexTimeMagnitude` with the modulus `‖complexTime τ_proper κ‖`. -/
theorem complexTimeMagnitude_eq_norm (τ_proper κ : ℝ) :
    complexTimeMagnitude τ_proper κ = ‖complexTime τ_proper κ‖ :=
  (complexTime_norm τ_proper κ).symm

/-- Nonnegativity of the complex-time affine magnitude. -/
theorem complexTimeMagnitude_nonneg (τ_proper κ : ℝ) : 0 ≤ complexTimeMagnitude τ_proper κ :=
  Real.sqrt_nonneg _

@[simp] theorem complexTimeMagnitude_sq (τ_proper κ : ℝ) :
    complexTimeMagnitude τ_proper κ ^ 2 = τ_proper ^ 2 + κ ^ 2 := Real.sq_sqrt (by positivity)

/-- When `τ_proper = 0` and `κ ≠ 0`, the affine parameter `|τ|` remains strictly positive. -/
theorem complexTimeMagnitude_pos_of_kappa_ne_zero {κ : ℝ} (hκ : κ ≠ 0) :
    0 < complexTimeMagnitude 0 κ :=
  complexTimeMagnitude_def 0 κ ▸ Real.sqrt_pos.mpr (by positivity)

/-- Extended squared affine interval `d|τ|^2 = dt^2 + dκ^2 - (dx^2 + dy^2 + dz^2) / c^2`. -/
noncomputable def extendedProperIntervalSq (c dt dx dy dz dκ : ℝ) : ℝ :=
  dt ^ 2 + dκ ^ 2 - (dx ^ 2 + dy ^ 2 + dz ^ 2) / c ^ 2

theorem extendedProperIntervalSq_def (c dt dx dy dz dκ : ℝ) :
    extendedProperIntervalSq c dt dx dy dz dκ =
      dt ^ 2 + dκ ^ 2 - (dx ^ 2 + dy ^ 2 + dz ^ 2) / c ^ 2 := by rfl

/-- Outside the barrier (`dκ = 0`), `extendedProperIntervalSq` equals `properTimeIntervalSq`. -/
@[simp] theorem extendedProperIntervalSq_zero_dκ (c dt dx dy dz : ℝ) :
    extendedProperIntervalSq c dt dx dy dz 0 = properTimeIntervalSq c dt dx dy dz := by
  rw [extendedProperIntervalSq_def, properTimeIntervalSq_def]; ring

/-- Spatial rest-frame evaluation `d|τ|^2 = dt^2 + dκ^2` of the extended proper interval. -/
@[simp] theorem extendedProperIntervalSq_restFrame (c dt dκ : ℝ) :
    extendedProperIntervalSq c dt 0 0 0 dκ = dt ^ 2 + dκ ^ 2 := by
  simp [extendedProperIntervalSq_def]

/-- Polar parametrization `τ_proper(|τ|) = |τ| cos(θ(|τ|))` of real proper time. -/
noncomputable def polarProperTime (r : ℝ) (θ : ℝ → ℝ) : ℝ := r * Real.cos (θ r)

theorem polarProperTime_def (r : ℝ) (θ : ℝ → ℝ) :
    polarProperTime r θ = r * Real.cos (θ r) := by rfl

/-- Polar parametrization `κ(|τ|) = |τ| sin(θ(|τ|))` of the auxiliary evanescence parameter. -/
noncomputable def polarKappa (r : ℝ) (θ : ℝ → ℝ) : ℝ := r * Real.sin (θ r)

theorem polarKappa_def (r : ℝ) (θ : ℝ → ℝ) : polarKappa r θ = r * Real.sin (θ r) := by rfl

/-- Consistency of the polar rest-frame parametrization with the affine radius `|τ| = r ≥ 0`. -/
theorem polar_complexTimeMagnitude {r : ℝ} (hr : 0 ≤ r) (θ : ℝ → ℝ) :
    complexTimeMagnitude (polarProperTime r θ) (polarKappa r θ) = r := by
  rw [complexTimeMagnitude_eq_norm, polarProperTime_def, polarKappa_def]
  exact complexTime_polar_norm hr (θ r)

/-- Product-rule derivative `dτ_proper / d|τ| = cos θ - |τ| sin θ (dθ / d|τ|)`. -/
theorem hasDerivAt_polarProperTime {θ : ℝ → ℝ} {r θ' : ℝ} (hθ : HasDerivAt θ θ' r) :
    HasDerivAt (fun s ↦ polarProperTime s θ) (Real.cos (θ r) - r * Real.sin (θ r) * θ') r := by
  change HasDerivAt (fun s ↦ s * Real.cos (θ s)) _ r
  exact ((hasDerivAt_id' r).mul hθ.cos).congr_deriv (by ring)

/-- Product-rule derivative `dκ / d|τ| = sin θ + |τ| cos θ (dθ / d|τ|)`. -/
theorem hasDerivAt_polarKappa {θ : ℝ → ℝ} {r θ' : ℝ} (hθ : HasDerivAt θ θ' r) :
    HasDerivAt (fun s ↦ polarKappa s θ) (Real.sin (θ r) + r * Real.cos (θ r) * θ') r := by
  change HasDerivAt (fun s ↦ s * Real.sin (θ s)) _ r
  exact ((hasDerivAt_id' r).mul hθ.sin).congr_deriv (by ring)

/-- Real-time component `U^0 = c (cos θ - |τ| sin θ (dθ / d|τ|))` of the effective velocity. -/
noncomputable def effectiveVelocity0 (c r θ θ' : ℝ) : ℝ := c * (Real.cos θ - r * Real.sin θ * θ')

theorem effectiveVelocity0_def (c r θ θ' : ℝ) :
    effectiveVelocity0 c r θ θ' = c * (Real.cos θ - r * Real.sin θ * θ') := by rfl

/-- Auxiliary component `U^4 = c (sin θ + |τ| cos θ (dθ / d|τ|))` of the effective velocity. -/
noncomputable def effectiveVelocity4 (c r θ θ' : ℝ) : ℝ := c * (Real.sin θ + r * Real.cos θ * θ')

theorem effectiveVelocity4_def (c r θ θ' : ℝ) :
    effectiveVelocity4 c r θ θ' = c * (Real.sin θ + r * Real.cos θ * θ') := by rfl

/-- Contravariant five-component rest-frame effective velocity `U^μ = (U^0, 0, 0, 0, U^4)`. -/
noncomputable def effectiveVelocityVec (c r θ θ' : ℝ) : Fin 5 → ℂ :=
  ![(effectiveVelocity0 c r θ θ' : ℂ), 0, 0, 0, (effectiveVelocity4 c r θ θ' : ℂ)]

theorem effectiveVelocityVec_def (c r θ θ' : ℝ) :
    effectiveVelocityVec c r θ θ' =
      ![(effectiveVelocity0 c r θ θ' : ℂ), 0, 0, 0, (effectiveVelocity4 c r θ θ' : ℂ)] := by rfl
@[simp] theorem effectiveVelocityVec_zero (c r θ θ' : ℝ) :
    effectiveVelocityVec c r θ θ' 0 = (effectiveVelocity0 c r θ θ' : ℂ) := by rfl
@[simp] theorem effectiveVelocityVec_one (c r θ θ' : ℝ) :
    effectiveVelocityVec c r θ θ' 1 = 0 := by rfl
@[simp] theorem effectiveVelocityVec_two (c r θ θ' : ℝ) :
    effectiveVelocityVec c r θ θ' 2 = 0 := by rfl
@[simp] theorem effectiveVelocityVec_three (c r θ θ' : ℝ) :
    effectiveVelocityVec c r θ θ' 3 = 0 := by rfl
@[simp] theorem effectiveVelocityVec_four (c r θ θ' : ℝ) :
    effectiveVelocityVec c r θ θ' 4 = (effectiveVelocity4 c r θ θ' : ℂ) := by rfl

/-- Worldline derivative `dX^μ / d|τ| = U^μ` along a spatial rest-frame polar trajectory. -/
theorem hasDerivAt_extendedCoordVec_restFrame {θ : ℝ → ℝ} {r θ' : ℝ}
    (c x₀ y₀ z₀ : ℝ) (hθ : HasDerivAt θ θ' r) (i : Fin 5) :
    HasDerivAt
      (fun s ↦ (extendedCoordVec c (polarProperTime s θ) x₀ y₀ z₀ (polarKappa s θ) i : ℂ))
      (effectiveVelocityVec c r (θ r) θ' i) r := by
  fin_cases i
  · simpa [effectiveVelocity0_def] using ((hasDerivAt_polarProperTime hθ).const_mul c).ofReal_comp
  · simpa using (hasDerivAt_const r (x₀ : ℂ))
  · simpa using (hasDerivAt_const r (y₀ : ℂ))
  · simpa using (hasDerivAt_const r (z₀ : ℂ))
  · simpa [effectiveVelocity4_def] using ((hasDerivAt_polarKappa hθ).const_mul c).ofReal_comp

/-- Euler factorization `U^0 + i U^4 = c e^{i θ} (1 + i |τ| (dθ / d|τ|))`. -/
theorem effectiveVelocity_complex_comb (c r θ θ' : ℝ) :
    (effectiveVelocity0 c r θ θ' : ℂ) + I * (effectiveVelocity4 c r θ θ' : ℂ) =
      (c : ℂ) * Complex.exp ((θ : ℂ) * I) * (1 + I * (r : ℂ) * (θ' : ℂ)) := by
  rw [effectiveVelocity0_def, effectiveVelocity4_def, Complex.exp_mul_I]; push_cast
  linear_combination -(c : ℂ) * Complex.sin θ * (r : ℂ) * (θ' : ℂ) * I_sq

/-- Squared norm `U^2 = g_{μν} U^μ U^ν` of the five-component effective velocity vector. -/
noncomputable def effectiveVelocityNormSq (c r θ θ' : ℝ) : ℂ :=
  extendedScalarProduct (effectiveVelocityVec c r θ θ') (effectiveVelocityVec c r θ θ')

theorem effectiveVelocityNormSq_def (c r θ θ' : ℝ) :
    effectiveVelocityNormSq c r θ θ' =
      extendedScalarProduct (effectiveVelocityVec c r θ θ')
        (effectiveVelocityVec c r θ θ') := by rfl

/-- Temporal reduction `U^2 = -(U^0 + i U^4)^2` of the effective velocity squared norm. -/
theorem effectiveVelocityNormSq_eq_neg_sq (c r θ θ' : ℝ) :
    effectiveVelocityNormSq c r θ θ' =
      -((effectiveVelocity0 c r θ θ' : ℂ) + I * (effectiveVelocity4 c r θ θ' : ℂ)) ^ 2 := by
  rw [effectiveVelocityNormSq_def]
  simpa using extendedScalarProduct_self_restFrame (effectiveVelocityVec_one c r θ θ')
    (effectiveVelocityVec_two c r θ θ') (effectiveVelocityVec_three c r θ θ')

/-- Polar closed form `U^2 = -c^2 e^{2 i θ} (1 - |τ|^2 (dθ/d|τ|)^2 + 2 i |τ| (dθ/d|τ|))`. -/
theorem effectiveVelocityNormSq_eq (c r θ θ' : ℝ) :
    effectiveVelocityNormSq c r θ θ' = -(c : ℂ) ^ 2 * Complex.exp (2 * I * (θ : ℂ)) *
        (1 - (r : ℂ) ^ 2 * (θ' : ℂ) ^ 2 + 2 * I * (r : ℂ) * (θ' : ℂ)) := by
  rw [effectiveVelocityNormSq_eq_neg_sq, effectiveVelocity_complex_comb]
  have hexp : Complex.exp ((θ : ℂ) * I) ^ 2 = Complex.exp (2 * I * (θ : ℂ)) := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have hbr : (1 + I * (r : ℂ) * (θ' : ℂ)) ^ 2 =
      1 - (r : ℂ) ^ 2 * (θ' : ℂ) ^ 2 + 2 * I * (r : ℂ) * (θ' : ℂ) := by
    linear_combination (r : ℂ) ^ 2 * (θ' : ℂ) ^ 2 * I_sq
  linear_combination -(c : ℂ) ^ 2 * (1 + I * (r : ℂ) * (θ' : ℂ)) ^ 2 * hexp -
    (c : ℂ) ^ 2 * Complex.exp (2 * I * (θ : ℂ)) * hbr

private theorem effectiveVelocityNormSq_eq_complexTime (c r θ θ' : ℝ) :
    effectiveVelocityNormSq c r θ θ' =
      complexTime (-(effectiveVelocity0 c r θ θ') ^ 2 + (effectiveVelocity4 c r θ θ') ^ 2)
        (-2 * effectiveVelocity0 c r θ θ' * effectiveVelocity4 c r θ θ') := by
  rw [effectiveVelocityNormSq_eq_neg_sq, complexTime_eq_add_mul_I]; push_cast
  linear_combination -(effectiveVelocity4 c r θ θ' : ℂ) ^ 2 * I_sq

/-- Real part `Re(U^2) = -(U^0)^2 + (U^4)^2` of the effective velocity squared norm. -/
theorem effectiveVelocityNormSq_re (c r θ θ' : ℝ) :
    (effectiveVelocityNormSq c r θ θ').re =
      -(effectiveVelocity0 c r θ θ') ^ 2 + (effectiveVelocity4 c r θ θ') ^ 2 := by
  rw [effectiveVelocityNormSq_eq_complexTime, complexTime_re]

/-- Imaginary part `Im(U^2) = -2 U^0 U^4` of the effective velocity squared norm. -/
theorem effectiveVelocityNormSq_im (c r θ θ' : ℝ) :
    (effectiveVelocityNormSq c r θ θ').im =
      -2 * effectiveVelocity0 c r θ θ' * effectiveVelocity4 c r θ θ' := by
  rw [effectiveVelocityNormSq_eq_complexTime, complexTime_im]

/-- Modulus `‖U^2‖ = c^2 (1 + |τ|^2 (dθ / d|τ|)^2)` of the effective velocity squared norm. -/
theorem effectiveVelocityNormSq_norm (c r θ θ' : ℝ) :
    ‖effectiveVelocityNormSq c r θ θ'‖ = c ^ 2 * (1 + r ^ 2 * θ' ^ 2) := by
  rw [effectiveVelocityNormSq_eq_neg_sq, effectiveVelocity_complex_comb, norm_neg, norm_pow,
    norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hc : ‖(c : ℂ)‖ ^ 2 = c ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have heq : (1 : ℂ) + I * (r : ℂ) * (θ' : ℂ) = complexTime 1 (r * θ') := by
    rw [complexTime_eq_add_mul_I]; push_cast; ring
  rw [mul_pow, hc, heq, complexTime_norm_sq]; ring

/-! ### Effective Complex-Time Momentum -/

/-- Standard relativistic four-momentum vector `P^μ = (E / c, p_x, p_y, p_z)`. -/
noncomputable def fourMomentum (E c px py pz : ℝ) : Fin 4 → ℝ := ![E / c, px, py, pz]

theorem fourMomentum_def (E c px py pz : ℝ) :
    fourMomentum E c px py pz = ![E / c, px, py, pz] := by rfl
@[simp] theorem fourMomentum_zero (E c px py pz : ℝ) :
    fourMomentum E c px py pz 0 = E / c := by rfl
@[simp] theorem fourMomentum_one (E c px py pz : ℝ) : fourMomentum E c px py pz 1 = px := by rfl
@[simp] theorem fourMomentum_two (E c px py pz : ℝ) : fourMomentum E c px py pz 2 = py := by rfl
@[simp] theorem fourMomentum_three (E c px py pz : ℝ) : fourMomentum E c px py pz 3 = pz := by rfl

/-- Evaluation of the 4D Minkowski bilinear form on `fourMomentum` gives `-E^2 / c^2 + |p|^2`. -/
theorem minkowskiMetric4_fourMomentum_interval (E c px py pz : ℝ) :
    Matrix.toBilin' minkowskiMetric4 (fourMomentum E c px py pz) (fourMomentum E c px py pz) =
      -(E ^ 2 / c ^ 2) + px ^ 2 + py ^ 2 + pz ^ 2 := by
  rw [fourMomentum_def]; simp [Matrix.toBilin'_apply, Fin.sum_univ_four]; ring

/-- Standard four-momentum mass-shell identity `P^μ P_μ = -m^2 c^2` when
`E^2 = |p|^2 c^2 + m^2 c^4` and `c ≠ 0`. -/
theorem minkowskiMetric4_fourMomentum_norm {E c px py pz m : ℝ} (hc : c ≠ 0)
    (hE : E ^ 2 = (px ^ 2 + py ^ 2 + pz ^ 2) * c ^ 2 + m ^ 2 * c ^ 4) :
    Matrix.toBilin' minkowskiMetric4 (fourMomentum E c px py pz) (fourMomentum E c px py pz) =
      -m ^ 2 * c ^ 2 := by
  rw [minkowskiMetric4_fourMomentum_interval, hE]; field_simp [pow_ne_zero 2 hc]; ring

/-- Real-time component `P^0 = m U^0` of the five-component effective momentum vector. -/
noncomputable def effectiveMomentum0 (m c r θ θ' : ℝ) : ℝ := m * effectiveVelocity0 c r θ θ'

theorem effectiveMomentum0_def (m c r θ θ' : ℝ) :
    effectiveMomentum0 m c r θ θ' = m * effectiveVelocity0 c r θ θ' := by rfl

/-- Explicit polar formula `P^0 = m c (cos θ - |τ| sin θ (dθ / d|τ|))`. -/
theorem effectiveMomentum0_eq (m c r θ θ' : ℝ) :
    effectiveMomentum0 m c r θ θ' = m * c * (Real.cos θ - r * Real.sin θ * θ') := by
  rw [effectiveMomentum0_def, effectiveVelocity0_def]; ring

/-- Auxiliary-time component `P^4 = m U^4` of the five-component effective momentum vector. -/
noncomputable def effectiveMomentum4 (m c r θ θ' : ℝ) : ℝ := m * effectiveVelocity4 c r θ θ'

theorem effectiveMomentum4_def (m c r θ θ' : ℝ) :
    effectiveMomentum4 m c r θ θ' = m * effectiveVelocity4 c r θ θ' := by rfl

/-- Explicit polar formula `P^4 = m c (sin θ + |τ| cos θ (dθ / d|τ|))`. -/
theorem effectiveMomentum4_eq (m c r θ θ' : ℝ) :
    effectiveMomentum4 m c r θ θ' = m * c * (Real.sin θ + r * Real.cos θ * θ') := by
  rw [effectiveMomentum4_def, effectiveVelocity4_def]; ring

/-- Contravariant five-component effective momentum vector `P^μ = m U^μ`. -/
noncomputable def effectiveMomentumVec (m c r θ θ' : ℝ) : Fin 5 → ℂ :=
  (m : ℂ) • effectiveVelocityVec c r θ θ'

theorem effectiveMomentumVec_def (m c r θ θ' : ℝ) :
    effectiveMomentumVec m c r θ θ' = (m : ℂ) • effectiveVelocityVec c r θ θ' := by rfl
@[simp] theorem effectiveMomentumVec_zero (m c r θ θ' : ℝ) :
    effectiveMomentumVec m c r θ θ' 0 = (effectiveMomentum0 m c r θ θ' : ℂ) := by
  simp [effectiveMomentumVec_def, effectiveMomentum0_def]
@[simp] theorem effectiveMomentumVec_one (m c r θ θ' : ℝ) :
    effectiveMomentumVec m c r θ θ' 1 = 0 := by simp [effectiveMomentumVec_def]
@[simp] theorem effectiveMomentumVec_two (m c r θ θ' : ℝ) :
    effectiveMomentumVec m c r θ θ' 2 = 0 := by simp [effectiveMomentumVec_def]
@[simp] theorem effectiveMomentumVec_three (m c r θ θ' : ℝ) :
    effectiveMomentumVec m c r θ θ' 3 = 0 := by simp [effectiveMomentumVec_def]
@[simp] theorem effectiveMomentumVec_four (m c r θ θ' : ℝ) :
    effectiveMomentumVec m c r θ θ' 4 = (effectiveMomentum4 m c r θ θ' : ℂ) := by
  simp [effectiveMomentumVec_def, effectiveMomentum4_def]

/-- Lowered covariant five-momentum `P_μ = g_{μν} P^ν` obtained by applying `extendedMetric5`. -/
def covariantMomentumVec (P : Fin 5 → ℂ) : Fin 5 → ℂ := extendedMetric5 *ᵥ P

theorem covariantMomentumVec_def (P : Fin 5 → ℂ) :
    covariantMomentumVec P = extendedMetric5 *ᵥ P := by rfl

/-- Covariant zeroth momentum component `P_0 = -P^0 - i P^4` coupled via `g_{04} = -i`. -/
@[simp] theorem covariantMomentumVec_zero (P : Fin 5 → ℂ) :
    covariantMomentumVec P 0 = -P 0 - I * P 4 := by
  rw [covariantMomentumVec_def]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]; ring
@[simp] theorem covariantMomentumVec_one (P : Fin 5 → ℂ) : covariantMomentumVec P 1 = P 1 := by
  rw [covariantMomentumVec_def]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
@[simp] theorem covariantMomentumVec_two (P : Fin 5 → ℂ) : covariantMomentumVec P 2 = P 2 := by
  rw [covariantMomentumVec_def]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
@[simp] theorem covariantMomentumVec_three (P : Fin 5 → ℂ) : covariantMomentumVec P 3 = P 3 := by
  rw [covariantMomentumVec_def]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]

/-- Covariant fourth momentum component `P_4 = -i P^0 + P^4` coupled via `g_{40} = -i`. -/
@[simp] theorem covariantMomentumVec_four (P : Fin 5 → ℂ) :
    covariantMomentumVec P 4 = -I * P 0 + P 4 := by
  rw [covariantMomentumVec_def]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]

/-- Squared norm `P^2 = g_{μν} P^μ P^ν` of the five-component effective momentum vector. -/
noncomputable def effectiveMomentumNormSq (m c r θ θ' : ℝ) : ℂ :=
  extendedScalarProduct (effectiveMomentumVec m c r θ θ') (effectiveMomentumVec m c r θ θ')

theorem effectiveMomentumNormSq_def (m c r θ θ' : ℝ) :
    effectiveMomentumNormSq m c r θ θ' =
      extendedScalarProduct (effectiveMomentumVec m c r θ θ')
        (effectiveMomentumVec m c r θ θ') := by rfl

/-- Contraction identity `P^2 = P_μ P^μ` via the lowered covariant momentum vector. -/
theorem effectiveMomentumNormSq_eq_covariant_dotProduct (m c r θ θ' : ℝ) :
    effectiveMomentumNormSq m c r θ θ' =
      dotProduct (covariantMomentumVec (effectiveMomentumVec m c r θ θ'))
        (effectiveMomentumVec m c r θ θ') := by
  rw [effectiveMomentumNormSq_def, extendedScalarProduct_def, covariantMomentumVec_def]
  simp [Matrix.toBilin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five]; ring

/-- Mass-velocity scaling `P^2 = m^2 U^2` of the effective complex-time momentum norm. -/
theorem effectiveMomentumNormSq_eq_mul_velocityNormSq (m c r θ θ' : ℝ) :
    effectiveMomentumNormSq m c r θ θ' = (m : ℂ) ^ 2 * effectiveVelocityNormSq c r θ θ' := by
  rw [effectiveMomentumNormSq_def, effectiveMomentumVec_def, extendedScalarProduct_smul,
    ← sq, effectiveVelocityNormSq_def]

/-- Polar closed form `P^2 = -m^2 c^2 e^{2 i θ} (1 - |τ|^2 (dθ/d|τ|)^2 + 2 i |τ| (dθ/d|τ|))`. -/
theorem effectiveMomentumNormSq_eq (m c r θ θ' : ℝ) :
    effectiveMomentumNormSq m c r θ θ' =
      -(m : ℂ) ^ 2 * (c : ℂ) ^ 2 * Complex.exp (2 * I * (θ : ℂ)) *
        (1 - (r : ℂ) ^ 2 * (θ' : ℂ) ^ 2 + 2 * I * (r : ℂ) * (θ' : ℂ)) := by
  rw [effectiveMomentumNormSq_eq_mul_velocityNormSq, effectiveVelocityNormSq_eq]; ring

/-- Real part `Re(P^2) = -(P^0)^2 + (P^4)^2` of the effective momentum squared norm. -/
theorem effectiveMomentumNormSq_re (m c r θ θ' : ℝ) :
    (effectiveMomentumNormSq m c r θ θ').re =
      -(effectiveMomentum0 m c r θ θ') ^ 2 + (effectiveMomentum4 m c r θ θ') ^ 2 := by
  have hm2 : (m : ℂ) ^ 2 = ((m ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [effectiveMomentumNormSq_eq_mul_velocityNormSq, hm2, Complex.re_ofReal_mul,
    effectiveVelocityNormSq_re, effectiveMomentum0_def, effectiveMomentum4_def]; ring

/-- Imaginary part `Im(P^2) = -2 P^0 P^4` of the effective momentum squared norm. -/
theorem effectiveMomentumNormSq_im (m c r θ θ' : ℝ) :
    (effectiveMomentumNormSq m c r θ θ').im =
      -2 * effectiveMomentum0 m c r θ θ' * effectiveMomentum4 m c r θ θ' := by
  have hm2 : (m : ℂ) ^ 2 = ((m ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [effectiveMomentumNormSq_eq_mul_velocityNormSq, hm2, Complex.im_ofReal_mul,
    effectiveVelocityNormSq_im, effectiveMomentum0_def, effectiveMomentum4_def]; ring

/-- Modulus `‖P^2‖ = m^2 c^2 (1 + |τ|^2 (dθ / d|τ|)^2)` of the effective momentum squared norm. -/
theorem effectiveMomentumNormSq_norm (m c r θ θ' : ℝ) :
    ‖effectiveMomentumNormSq m c r θ θ'‖ = m ^ 2 * c ^ 2 * (1 + r ^ 2 * θ' ^ 2) := by
  rw [effectiveMomentumNormSq_eq_mul_velocityNormSq, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, effectiveVelocityNormSq_norm, mul_assoc]

/-! ### Generalized Complex-Time Lorentz Factor -/

/-- Standard relativistic Lorentz factor `γ = 1 / √(1 - v^2 / c^2)`. -/
noncomputable def standardLorentzFactor (v c : ℝ) : ℝ := 1 / Real.sqrt (1 - v ^ 2 / c ^ 2)

theorem standardLorentzFactor_def (v c : ℝ) :
    standardLorentzFactor v c = 1 / Real.sqrt (1 - v ^ 2 / c ^ 2) := by rfl

/-- At zero spatial velocity (`v = 0`), the standard Lorentz factor equals `1`. -/
@[simp] theorem standardLorentzFactor_zero_vel (c : ℝ) :
    standardLorentzFactor 0 c = 1 := by simp [standardLorentzFactor_def]

/-- Mass-energy isolation `γ = E / (m c^2)` from `E = γ m c^2` (`m ≠ 0`, `c ≠ 0`). -/
theorem standardLorentzFactor_eq_energy_div {v c m E : ℝ} (hm : m ≠ 0) (hc : c ≠ 0)
    (hE : E = standardLorentzFactor v c * m * c ^ 2) :
    E / (m * c ^ 2) = standardLorentzFactor v c := by
  rw [hE, mul_assoc]; exact mul_div_cancel_right₀ _ (mul_ne_zero hm (pow_ne_zero 2 hc))

/-- Standard 1D proper-time dilation ratio `dt / dτ_proper = γ` for subluminal motion `v^2 < c^2`
with `0 < c` and `0 < dt`, together with positivity of the squared proper-time interval. -/
theorem standardLorentzFactor_eq_dt_div_properTime {v c dt : ℝ}
    (hc : 0 < c) (hv : v ^ 2 < c ^ 2) (hdt : 0 < dt) :
    0 < properTimeIntervalSq c dt (v * dt) 0 0 ∧
      dt / Real.sqrt (properTimeIntervalSq c dt (v * dt) 0 0) = standardLorentzFactor v c := by
  have hfac : properTimeIntervalSq c dt (v * dt) 0 0 = dt ^ 2 * (1 - v ^ 2 / c ^ 2) := by
    rw [properTimeIntervalSq_def]; ring
  have hsub : 0 < 1 - v ^ 2 / c ^ 2 := by rw [sub_pos, div_lt_one (pow_pos hc 2)]; exact hv
  refine ⟨hfac ▸ mul_pos (pow_pos hdt 2) hsub, ?_⟩
  rw [hfac, Real.sqrt_mul (sq_nonneg dt), Real.sqrt_sq hdt.le, standardLorentzFactor_def,
    ← div_div, div_self hdt.ne']

/-- Relativistic energy `E_5 = c P^0` in the extended complex-time framework. -/
noncomputable def extendedEnergy (m c r θ θ' : ℝ) : ℝ := c * effectiveMomentum0 m c r θ θ'

theorem extendedEnergy_def (m c r θ θ' : ℝ) :
    extendedEnergy m c r θ θ' = c * effectiveMomentum0 m c r θ θ' := by rfl

/-- Explicit polar formula `E_5 = m c^2 (cos θ - |τ| sin θ (dθ / d|τ|))` for extended energy. -/
theorem extendedEnergy_eq (m c r θ θ' : ℝ) :
    extendedEnergy m c r θ θ' = m * c ^ 2 * (Real.cos θ - r * Real.sin θ * θ') := by
  rw [extendedEnergy_def, effectiveMomentum0_eq]; ring

/-- Generalized complex-time Lorentz factor `γ_5 = cos θ - |τ| sin θ (dθ / d|τ|)`. -/
noncomputable def generalizedLorentzFactor (r θ θ' : ℝ) : ℝ := Real.cos θ - r * Real.sin θ * θ'

theorem generalizedLorentzFactor_def (r θ θ' : ℝ) :
    generalizedLorentzFactor r θ θ' = Real.cos θ - r * Real.sin θ * θ' := by rfl

/-- Energy derivation of the generalized Lorentz factor: `E_5 / (m c^2) = γ_5` (`m, c ≠ 0`). -/
theorem generalizedLorentzFactor_eq_energy_div {m c : ℝ} (hm : m ≠ 0) (hc : c ≠ 0)
    (r θ θ' : ℝ) :
    extendedEnergy m c r θ θ' / (m * c ^ 2) = generalizedLorentzFactor r θ θ' := by
  have heq : extendedEnergy m c r θ θ' = generalizedLorentzFactor r θ θ' * (m * c ^ 2) := by
    rw [extendedEnergy_eq, generalizedLorentzFactor_def]; ring
  rw [heq]; exact mul_div_cancel_right₀ _ (mul_ne_zero hm (pow_ne_zero 2 hc))

/-- Affine-velocity derivation of the generalized Lorentz factor: `U^0 / c = γ_5` (`c ≠ 0`). -/
theorem generalizedLorentzFactor_eq_velocity0_div {c : ℝ} (hc : c ≠ 0) (r θ θ' : ℝ) :
    effectiveVelocity0 c r θ θ' / c = generalizedLorentzFactor r θ θ' := by
  rw [effectiveVelocity0_def, generalizedLorentzFactor_def]; exact mul_div_cancel_left₀ _ hc

/-- Affine proper-time derivative characterization `dt / d|τ| = γ_5` along a polar trajectory. -/
theorem hasDerivAt_polarProperTime_generalizedLorentzFactor {θ : ℝ → ℝ} {r θ' : ℝ}
    (hθ : HasDerivAt θ θ' r) :
    HasDerivAt (fun s ↦ polarProperTime s θ) (generalizedLorentzFactor r (θ r) θ') r := by
  rw [generalizedLorentzFactor_def]; exact hasDerivAt_polarProperTime hθ

/-- Equivalence of the energy and affine-time derivations of `generalizedLorentzFactor`. -/
theorem generalizedLorentzFactor_methods_agree {θ : ℝ → ℝ} {r θ' m c : ℝ}
    (hθ : HasDerivAt θ θ' r) (hm : m ≠ 0) (hc : c ≠ 0) :
    deriv (fun s ↦ polarProperTime s θ) r = effectiveVelocity0 c r (θ r) θ' / c ∧
      effectiveVelocity0 c r (θ r) θ' / c = extendedEnergy m c r (θ r) θ' / (m * c ^ 2) ∧
      extendedEnergy m c r (θ r) θ' / (m * c ^ 2) = generalizedLorentzFactor r (θ r) θ' := by
  have hd := (hasDerivAt_polarProperTime_generalizedLorentzFactor hθ).deriv
  have hv := generalizedLorentzFactor_eq_velocity0_div hc r (θ r) θ'
  have he := generalizedLorentzFactor_eq_energy_div hm hc r (θ r) θ'
  exact ⟨hd.trans hv.symm, hv.trans he.symm, he⟩

/-! ### Classical Macroscopic Limit -/

/-- In the classical macroscopic limit (`θ = 0`), the auxiliary coordinate `κ` vanishes. -/
@[simp] theorem polarKappa_classical (r : ℝ) :
    polarKappa r (fun _ ↦ 0) = 0 := by simp [polarKappa_def]

/-- In the classical macroscopic limit (`θ = 0`), real proper time equals `|τ|`. -/
@[simp] theorem polarProperTime_classical (r : ℝ) :
    polarProperTime r (fun _ ↦ 0) = r := by simp [polarProperTime_def]

/-- In the classical macroscopic limit (`θ = 0`, `dθ / d|τ| = 0`), `U^0 = c`. -/
@[simp] theorem effectiveVelocity0_classical (c r : ℝ) :
    effectiveVelocity0 c r 0 0 = c := by simp [effectiveVelocity0_def]

/-- In the classical macroscopic limit (`θ = 0`, `dθ / d|τ| = 0`), `U^4 = 0`. -/
@[simp] theorem effectiveVelocity4_classical (c r : ℝ) :
    effectiveVelocity4 c r 0 0 = 0 := by simp [effectiveVelocity4_def]

/-- Classical macroscopic reduction of `effectiveVelocityVec` to `(c, 0, 0, 0, 0)`. -/
theorem effectiveVelocityVec_classical (c r : ℝ) :
    effectiveVelocityVec c r 0 0 = ![(c : ℂ), 0, 0, 0, 0] := by ext i; fin_cases i <;> simp

/-- In the classical macroscopic limit (`θ = 0`, `dθ / d|τ| = 0`), `U^2 = -c^2`. -/
@[simp] theorem effectiveVelocityNormSq_classical (c r : ℝ) :
    effectiveVelocityNormSq c r 0 0 = -(c : ℂ) ^ 2 := by rw [effectiveVelocityNormSq_eq]; simp

/-- Classical macroscopic reduction of `P^0` to rest-frame momentum `m c`. -/
@[simp] theorem effectiveMomentum0_classical (m c r : ℝ) :
    effectiveMomentum0 m c r 0 0 = m * c := by simp [effectiveMomentum0_def]

/-- Classical macroscopic vanishing of the auxiliary momentum component `P^4 = 0`. -/
@[simp] theorem effectiveMomentum4_classical (m c r : ℝ) :
    effectiveMomentum4 m c r 0 0 = 0 := by simp [effectiveMomentum4_def]

/-- Classical macroscopic reduction of `effectiveMomentumVec` to `(m c, 0, 0, 0, 0)`. -/
theorem effectiveMomentumVec_classical (m c r : ℝ) :
    effectiveMomentumVec m c r 0 0 = ![(m : ℂ) * (c : ℂ), 0, 0, 0, 0] := by
  ext i; fin_cases i <;> simp

/-- In the classical macroscopic limit (`θ = 0`, `dθ / d|τ| = 0`), `P^2 = -m^2 c^2`. -/
theorem effectiveMomentumNormSq_classical (m c r : ℝ) :
    effectiveMomentumNormSq m c r 0 0 = -(m : ℂ) ^ 2 * (c : ℂ) ^ 2 := by
  rw [effectiveMomentumNormSq_eq]; simp

/-- In the classical macroscopic limit (`θ = 0`, `dθ / d|τ| = 0`), `E_5 = m c^2`. -/
@[simp] theorem extendedEnergy_classical (m c r : ℝ) :
    extendedEnergy m c r 0 0 = m * c ^ 2 := by rw [extendedEnergy_eq]; simp

/-- In the classical macroscopic limit (`θ = 0`, `dθ / d|τ| = 0`), `γ_5 = 1`. -/
@[simp] theorem generalizedLorentzFactor_classical (r : ℝ) :
    generalizedLorentzFactor r 0 0 = 1 := by simp [generalizedLorentzFactor_def]

/-- Coincidence of `γ_5` in the macroscopic limit with the rest-frame standard Lorentz factor. -/
theorem generalizedLorentzFactor_classical_eq_standard (r c : ℝ) :
    generalizedLorentzFactor r 0 0 = standardLorentzFactor 0 c := by simp

/-- Correspondence between the classical macroscopic 5D momentum squared norm and the standard 4D
Minkowski squared norm of the rest-frame four-momentum `(E_5 / c, 0, 0, 0)` when `c ≠ 0`. -/
theorem effectiveMomentumNormSq_classical_eq_fourMomentum {m c r : ℝ} (hc : c ≠ 0) :
    effectiveMomentumNormSq m c r 0 0 =
      (Matrix.toBilin' minkowskiMetric4
        (fourMomentum (extendedEnergy m c r 0 0) c 0 0 0)
        (fourMomentum (extendedEnergy m c r 0 0) c 0 0 0) : ℂ) := by
  have hdisp : (extendedEnergy m c r 0 0) ^ 2 =
      ((0 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2) * c ^ 2 + m ^ 2 * c ^ 4 := by
    rw [extendedEnergy_classical]; ring
  rw [effectiveMomentumNormSq_classical, minkowskiMetric4_fourMomentum_norm hc hdisp]
  push_cast; ring

end Papers.arxiv_2608_21435
