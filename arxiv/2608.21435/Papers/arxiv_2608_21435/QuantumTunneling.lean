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

public import Papers.arxiv_2608_21435.Kinematics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Quantum Tunneling via Complex-Time Phase Rotation (`arXiv:2608.21435v1`)

This module formalizes Section 6 (including the inline TikZ rectangular-barrier tunneling figure)
of Iulia-Maria Daia, *Complex-Time Parametrization of Evanescent Tunneling and Transmission Delay
in non-Hermitian Scattering* (`arXiv:2608.21435v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `rectangularBarrier`, `SatisfiesTimeIndepSchrodinger1D`,
  `oscillatory_satisfies_schrodinger_zero`, `oscillatory_satisfies_schrodinger_outside`,
  `classicalBarrierMomentum`, `evanescent_satisfies_schrodinger_barrier`, `piecewiseBarrierWave`,
  `piecewiseBarrierWave_satisfies_schrodinger`: 1D rectangular barrier, Schrödinger equation,
  classical imaginary momentum `p = i √(2 m (V₀ - E))`, and oscillatory/evanescent eigenstates.
* `spatialDecayKappa`, `exp_mul_spatialDecayKappa`, `cexp_mul_spatialDecayKappa`: auxiliary time
  parameter `κ(x) = -(χ / ω) x` and attenuation identity `e^{ω κ(x)} = e^{-χ x}`.
* `complexTimeWave`, `regionI_kinematics`, `regionI_wave`, `regionII_time_kappa_signs`,
  `regionII_velocity4_neg`, `regionII_velocityNormSq_im_ne_zero_iff`, `regionII_wave_decay`,
  `regionIII_velocityNormSq`, `regionIII_momentumNormSq`, `regionIII_spacelike_signature`,
  `hasDerivAt_imag_time_axis`, `imag_time_schrodinger_equiv`, `regionIII_evanescent_kappa_eq`,
  `regionIV_velocity0_pos`, `regionIV_velocityNormSq_im_ne_zero_iff`, `regionIV_wave`,
  `transmittedAmplitude`, `regionV_wave_eq_regionIV`, `transmittedAmplitude_norm_lt_incident`,
  `transmittedAmplitude_barrier_width`: kinematics and wavefunctions across Regions I–V.
* `continuous_signature_flip_path`, `continuous_signature_return_path`: non-vanishing modulus
  bound `‖P^2‖ ≥ m^2 c^2 > 0` and necessary `Im(P^2) ≠ 0` excursion along continuous paths.
* `regionIII_exp_two_pi_slip_counterexample`, `regionII_IV_pointwise_real_counterexample`:
  verification of the Section 6 display/prose discrepancies noted in
  `README.md#formalization-notes`.

## Source correspondence

* Section 6 baseline (lines 961–1009, inline TikZ figure at lines 973–993):
  `rectangularBarrier` through `piecewiseBarrierWave_satisfies_schrodinger`.
* Section 6 auxiliary decay time `κ(x)` (lines 1012–1019): `spatialDecayKappa` through
  `cexp_mul_spatialDecayKappa`.
* Section 6 five-region rotation (lines 1020–1193, Eq. `\eqref{reg1}`): `complexTimeWave` through
  `transmittedAmplitude_barrier_width`.
* Abstract and Section 6 conclusion (lines 63, 80, 596, 1117, 1195):
  `continuous_signature_flip_path` and `continuous_signature_return_path`.

## Formalization Notes

* Line 1108 writes `-c^2 e^{2 i π}` when substituting `θ = -π / 2` into `U^2 = -c^2 e^{2 i θ}
  [...]`; since `e^{2 i π} = 1` whereas `e^{2 i (-π / 2)} = e^{-i π} = -1` (line 1114), see
  `regionIII_exp_two_pi_slip_counterexample` and repaired `regionIII_velocityNormSq`.
* Lines 1091 and 1145 infer pointwise non-real `U^2` and `P^2` in Regions II and IV solely from
  `2 i |τ| (dθ / d|τ|) ≠ 0`; `Im(U^2) = -2 U^0 U^4` vanishes at the isolated angle where
  `U^0 = 0` (Region II) or `U^4 = 0` (Region IV). See `regionII_IV_pointwise_real_counterexample`,
  `regionII_velocityNormSq_im_ne_zero_iff`, `regionIV_velocityNormSq_im_ne_zero_iff`, and
  `continuous_signature_flip_path`.
-/

public section

namespace Papers.arxiv_2608_21435

open Complex

/-! ### Rectangular Potential Barrier and Standard 1D Schrödinger Baseline -/

/-- Rectangular one-dimensional potential barrier of height `V₀` supported on `[0, a]`. -/
noncomputable def rectangularBarrier (V₀ a x : ℝ) : ℝ :=
  if x < 0 then 0 else if x ≤ a then V₀ else 0

theorem rectangularBarrier_def (V₀ a x : ℝ) :
    rectangularBarrier V₀ a x = if x < 0 then 0 else if x ≤ a then V₀ else 0 := by rfl

/-- Left of the barrier (`x < 0`), `rectangularBarrier` vanishes. -/
@[simp] theorem rectangularBarrier_of_lt_zero (V₀ a : ℝ) {x : ℝ} (hx : x < 0) :
    rectangularBarrier V₀ a x = 0 := by
  rw [rectangularBarrier_def, ite_eq_left_iff.mpr fun h ↦ (h hx).elim]

/-- Inside the barrier (`0 ≤ x ≤ a`), `rectangularBarrier` equals `V₀`. -/
@[simp] theorem rectangularBarrier_of_mem_Icc (V₀ a : ℝ) {x : ℝ} (hx₀ : 0 ≤ x) (hxa : x ≤ a) :
    rectangularBarrier V₀ a x = V₀ := by
  rw [rectangularBarrier_def, ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hx₀ h).elim,
    ite_eq_left_iff.mpr fun h ↦ (h hxa).elim]

/-- Right of the barrier (`a < x`), `rectangularBarrier` vanishes. -/
@[simp] theorem rectangularBarrier_of_gt (V₀ a : ℝ) {x : ℝ} (hx : a < x) :
    rectangularBarrier V₀ a x = 0 := by
  rw [rectangularBarrier_def]; split_ifs <;> [rfl; linarith; rfl]

/-- Sub-barrier energy `0 < E < V₀` exceeds `rectangularBarrier` outside `[0, a]` and lies
strictly below `V₀` on `[0, a]`. -/
theorem rectangularBarrier_three_region_energy {V₀ a E : ℝ} (hE : 0 < E) (hEV : E < V₀) :
    (∀ x < 0, rectangularBarrier V₀ a x < E) ∧
      (∀ x ∈ Set.Icc 0 a, E < rectangularBarrier V₀ a x) ∧
      (∀ x, a < x → rectangularBarrier V₀ a x < E) :=
  ⟨fun _ hx ↦ by simp [hx, hE], fun _ hx ↦ by simp [hx.1, hx.2, hEV], fun _ hx ↦ by simp [hx, hE]⟩

/-- Pointwise 1D time-independent Schrödinger equation
`-(ħ^2 / (2 m)) ψ''(x) + V(x) ψ(x) = E ψ(x)`. -/
def SatisfiesTimeIndepSchrodinger1D (ħ m E : ℝ) (V : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) : Prop :=
  -(((ħ : ℂ) ^ 2) / (2 * (m : ℂ))) * deriv (deriv ψ) x + (V x : ℂ) * ψ x = (E : ℂ) * ψ x

theorem satisfiesTimeIndepSchrodinger1D_def (ħ m E : ℝ) (V : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    SatisfiesTimeIndepSchrodinger1D ħ m E V ψ x =
      (-(((ħ : ℂ) ^ 2) / (2 * (m : ℂ))) * deriv (deriv ψ) x +
        (V x : ℂ) * ψ x = (E : ℂ) * ψ x) := by rfl

@[simp] theorem satisfiesTimeIndepSchrodinger1D_iff (ħ m E : ℝ) (V : ℝ → ℝ) (ψ : ℝ → ℂ)
    (x : ℝ) :
    SatisfiesTimeIndepSchrodinger1D ħ m E V ψ x ↔
      -(((ħ : ℂ) ^ 2) / (2 * (m : ℂ))) * deriv (deriv ψ) x +
        (V x : ℂ) * ψ x = (E : ℂ) * ψ x := by rfl

/-- Local invariance of `SatisfiesTimeIndepSchrodinger1D` under neighborhood agreement of `ψ`. -/
theorem SatisfiesTimeIndepSchrodinger1D.congr_nhds {ħ m E : ℝ} {V₁ V₂ : ℝ → ℝ} {ψ₁ ψ₂ : ℝ → ℂ}
    {x : ℝ} (hV : V₁ x = V₂ x) (hψ : ψ₁ =ᶠ[nhds x] ψ₂)
    (h : SatisfiesTimeIndepSchrodinger1D ħ m E V₁ ψ₁ x) :
    SatisfiesTimeIndepSchrodinger1D ħ m E V₂ ψ₂ x := by
  rw [satisfiesTimeIndepSchrodinger1D_iff] at h ⊢
  rwa [← hV, ← hψ.eq_of_nhds, ← hψ.deriv.deriv_eq]

private theorem hasDerivAt_cexp_mul (C α : ℂ) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ C * Complex.exp (α * (u : ℂ)))
      (α * C * Complex.exp (α * (x : ℂ))) x :=
  (((Complex.hasDerivAt_exp (α * (x : ℂ))).scomp x
    ((((hasDerivAt_id x).ofReal_comp).const_mul α).congr_deriv (mul_one α))).const_mul
    C).congr_deriv (by ring)

private theorem hasDerivAt_cexp_linear (A B α : ℂ) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ A * Complex.exp (α * (u : ℂ)) + B * Complex.exp (-α * (u : ℂ)))
      (α * A * Complex.exp (α * (x : ℂ)) + (-α) * B * Complex.exp (-α * (x : ℂ))) x :=
  (hasDerivAt_cexp_mul A α x).add (hasDerivAt_cexp_mul B (-α) x)

private theorem deriv_deriv_cexp_linear (A B α : ℂ) (x : ℝ) :
    deriv (deriv (fun u : ℝ ↦ A * Complex.exp (α * (u : ℂ)) + B * Complex.exp (-α * (u : ℂ)))) x =
      α ^ 2 * (A * Complex.exp (α * (x : ℂ)) + B * Complex.exp (-α * (x : ℂ))) := by
  have hd1 : deriv (fun u : ℝ ↦ A * Complex.exp (α * (u : ℂ)) + B * Complex.exp (-α * (u : ℂ))) =
      fun y : ℝ ↦ (α * A) * Complex.exp (α * (y : ℂ)) + ((-α) * B) * Complex.exp (-α * (y : ℂ)) :=
    funext fun y ↦ (hasDerivAt_cexp_linear A B α y).deriv
  rw [hd1, (hasDerivAt_cexp_linear (α * A) ((-α) * B) α x).deriv]; ring

/-- Counter-propagating plane waves `A e^{i k x} + B e^{-i k x}` with `k = √(2 m E) / ħ` solve
the free (`V = 0`) one-dimensional Schrödinger equation. -/
theorem oscillatory_satisfies_schrodinger_zero {ħ m E : ℝ} (hħ : ħ ≠ 0) (hm : 0 < m) (hE : 0 ≤ E)
    (A B : ℂ) (x : ℝ) :
    let k := Real.sqrt (2 * m * E) / ħ
    SatisfiesTimeIndepSchrodinger1D ħ m E (fun _ ↦ 0)
      (fun u ↦ A * Complex.exp (I * (k : ℂ) * (u : ℂ)) +
        B * Complex.exp (-I * (k : ℂ) * (u : ℂ))) x := by
  intro k; rw [satisfiesTimeIndepSchrodinger1D_iff]
  have hfn : (fun u : ℝ ↦ A * Complex.exp (I * (k : ℂ) * (u : ℂ)) +
      B * Complex.exp (-I * (k : ℂ) * (u : ℂ))) =
      (fun u : ℝ ↦ A * Complex.exp ((I * (k : ℂ)) * (u : ℂ)) +
        B * Complex.exp (-(I * (k : ℂ)) * (u : ℂ))) := by ext u; simp only [neg_mul]
  have hkC : (k : ℂ) ^ 2 = (2 * (m : ℂ) * (E : ℂ)) / (ħ : ℂ) ^ 2 := by
    exact_mod_cast (show k ^ 2 = 2 * m * E / ħ ^ 2 by rw [div_pow, Real.sq_sqrt (by positivity)])
  have hcksq : (I * (k : ℂ)) ^ 2 = -((2 * (m : ℂ) * (E : ℂ)) / (ħ : ℂ) ^ 2) := by
    rw [mul_pow, I_sq, hkC]; ring
  rw [hfn, deriv_deriv_cexp_linear, hcksq]; simp only [Complex.ofReal_zero, zero_mul, add_zero,
    neg_mul]
  field_simp [Complex.ofReal_ne_zero.mpr hm.ne', Complex.ofReal_ne_zero.mpr hħ]

/-- Outside `[0, a]` (`x < 0` or `a < x`), the oscillatory superposition solves the Schrödinger
equation with potential `rectangularBarrier V₀ a`. -/
theorem oscillatory_satisfies_schrodinger_outside (V₀ a : ℝ) {ħ m E : ℝ} (hħ : ħ ≠ 0) (hm : 0 < m)
    (hE : 0 ≤ E) (A B : ℂ) :
    let k := Real.sqrt (2 * m * E) / ħ
    (∀ x < 0, SatisfiesTimeIndepSchrodinger1D ħ m E (rectangularBarrier V₀ a)
        (fun u ↦ A * Complex.exp (I * (k : ℂ) * (u : ℂ)) +
          B * Complex.exp (-I * (k : ℂ) * (u : ℂ))) x) ∧
      (∀ x, a < x → SatisfiesTimeIndepSchrodinger1D ħ m E (rectangularBarrier V₀ a)
        (fun u ↦ A * Complex.exp (I * (k : ℂ) * (u : ℂ)) +
          B * Complex.exp (-I * (k : ℂ) * (u : ℂ))) x) :=
  ⟨fun x hx ↦ (oscillatory_satisfies_schrodinger_zero hħ hm hE A B x).congr_nhds
      (rectangularBarrier_of_lt_zero V₀ a hx).symm Filter.EventuallyEq.rfl,
   fun x hx ↦ (oscillatory_satisfies_schrodinger_zero hħ hm hE A B x).congr_nhds
      (rectangularBarrier_of_gt V₀ a hx).symm Filter.EventuallyEq.rfl⟩

/-- Classical imaginary momentum `p = i √(2 m (V₀ - E))` inside a barrier where `E < V₀`. -/
noncomputable def classicalBarrierMomentum (m V₀ E : ℝ) : ℂ :=
  I * (Real.sqrt (2 * m * (V₀ - E)) : ℂ)

theorem classicalBarrierMomentum_def (m V₀ E : ℝ) :
    classicalBarrierMomentum m V₀ E = I * (Real.sqrt (2 * m * (V₀ - E)) : ℂ) := by rfl

/-- For `0 < m` and `E < V₀`, classical kinetic energy `E - V₀` is negative and
`classicalBarrierMomentum` is purely imaginary with positive imaginary part and square
`2 m (E - V₀)`. -/
theorem classicalBarrierMomentum_properties {m V₀ E : ℝ} (hm : 0 < m) (hEV : E < V₀) :
    E - V₀ < 0 ∧ (classicalBarrierMomentum m V₀ E).re = 0 ∧
      0 < (classicalBarrierMomentum m V₀ E).im ∧
      classicalBarrierMomentum m V₀ E ^ 2 = ((2 * m * (E - V₀) : ℝ) : ℂ) := by
  have hsub : 0 < V₀ - E := sub_pos.mpr hEV
  have hrad : 0 < 2 * m * (V₀ - E) := by positivity
  have hsq : ((Real.sqrt (2 * m * (V₀ - E)) : ℂ)) ^ 2 = ((2 * m * (V₀ - E) : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt hrad.le
  refine ⟨sub_neg.mpr hEV, by simp [classicalBarrierMomentum_def],
    by simp [classicalBarrierMomentum_def, Real.sqrt_pos.mpr hrad], ?_⟩
  rw [classicalBarrierMomentum_def, mul_pow, I_sq, hsq]; push_cast; ring

/-- Substituting `k = i χ` turns the oscillating wave `e^{i k x}` into `e^{-χ x}`. -/
theorem planeWave_imag_wavenumber_eq_evanescent (χ x : ℝ) :
    Complex.exp (I * (I * (χ : ℂ)) * (x : ℂ)) = Complex.exp (-(χ : ℂ) * (x : ℂ)) := by
  congr 1; linear_combination (χ : ℂ) * (x : ℂ) * I_sq

/-- Evanescent combinations `C₁ e^{-χ x} + C₂ e^{χ x}` with `χ = √(2 m (V₀ - E)) / ħ` solve the
Schrödinger equation inside `(0, a)` for `E < V₀`. -/
theorem evanescent_satisfies_schrodinger_barrier (a : ℝ) {ħ m V₀ E : ℝ} (hħ : ħ ≠ 0) (hm : 0 < m)
    (hEV : E < V₀) (C₁ C₂ : ℂ) {x : ℝ} (hx : x ∈ Set.Ioo 0 a) :
    let χ := Real.sqrt (2 * m * (V₀ - E)) / ħ
    SatisfiesTimeIndepSchrodinger1D ħ m E (rectangularBarrier V₀ a)
      (fun u ↦ C₁ * Complex.exp (-(χ : ℂ) * (u : ℂ)) +
        C₂ * Complex.exp ((χ : ℂ) * (u : ℂ))) x := by
  intro χ; rw [satisfiesTimeIndepSchrodinger1D_iff,
    rectangularBarrier_of_mem_Icc V₀ a hx.1.le hx.2.le]
  have hfn : (fun u : ℝ ↦ C₁ * Complex.exp (-(χ : ℂ) * (u : ℂ)) +
      C₂ * Complex.exp ((χ : ℂ) * (u : ℂ))) =
      (fun u : ℝ ↦ C₁ * Complex.exp (-(χ : ℂ) * (u : ℂ)) +
        C₂ * Complex.exp (-(-(χ : ℂ)) * (u : ℂ))) := by ext u; simp only [neg_neg]
  have hsub : 0 ≤ 2 * m * (V₀ - E) := mul_nonneg (by positivity) (sub_nonneg.mpr hEV.le)
  have hcχsq : (-(χ : ℂ)) ^ 2 = (2 * (m : ℂ) * ((V₀ : ℂ) - (E : ℂ))) / (ħ : ℂ) ^ 2 := by
    rw [neg_sq]
    exact_mod_cast (show χ ^ 2 = 2 * m * (V₀ - E) / ħ ^ 2 by rw [div_pow, Real.sq_sqrt hsub])
  rw [hfn, deriv_deriv_cexp_linear, hcχsq]; simp only [neg_neg, neg_mul]
  field_simp [Complex.ofReal_ne_zero.mpr hm.ne', Complex.ofReal_ne_zero.mpr hħ]; ring

/-- Three-region stationary scattering state across `[0, a]`: oscillatory outside and evanescent
inside `[0, a]`. -/
noncomputable def piecewiseBarrierWave (A B C₁ C₂ F G : ℂ) (k χ a x : ℝ) : ℂ :=
  if x < 0 then A * Complex.exp (I * (k : ℂ) * (x : ℂ)) + B * Complex.exp (-I * (k : ℂ) * (x : ℂ))
  else if x ≤ a then C₁ * Complex.exp (-(χ : ℂ) * (x : ℂ)) + C₂ * Complex.exp ((χ : ℂ) * (x : ℂ))
  else F * Complex.exp (I * (k : ℂ) * (x : ℂ)) + G * Complex.exp (-I * (k : ℂ) * (x : ℂ))

theorem piecewiseBarrierWave_def (A B C₁ C₂ F G : ℂ) (k χ a x : ℝ) :
    piecewiseBarrierWave A B C₁ C₂ F G k χ a x =
      if x < 0 then
        A * Complex.exp (I * (k : ℂ) * (x : ℂ)) + B * Complex.exp (-I * (k : ℂ) * (x : ℂ))
      else if x ≤ a then
        C₁ * Complex.exp (-(χ : ℂ) * (x : ℂ)) + C₂ * Complex.exp ((χ : ℂ) * (x : ℂ))
      else
        F * Complex.exp (I * (k : ℂ) * (x : ℂ)) +
          G * Complex.exp (-I * (k : ℂ) * (x : ℂ)) := by rfl

/-- For barrier width `0 ≤ a`, `piecewiseBarrierWave` solves the Schrödinger equation with
potential `rectangularBarrier V₀ a` on `(-∞, 0)`, `(0, a)`, and `(a, ∞)`. -/
theorem piecewiseBarrierWave_satisfies_schrodinger {a : ℝ} (ha : 0 ≤ a) {ħ m V₀ E : ℝ}
    (hħ : ħ ≠ 0) (hm : 0 < m) (hE : 0 ≤ E) (hEV : E < V₀) (A B C₁ C₂ F G : ℂ) :
    let k := Real.sqrt (2 * m * E) / ħ
    let χ := Real.sqrt (2 * m * (V₀ - E)) / ħ
    (∀ x < 0, SatisfiesTimeIndepSchrodinger1D ħ m E (rectangularBarrier V₀ a)
        (piecewiseBarrierWave A B C₁ C₂ F G k χ a) x) ∧
      (∀ x ∈ Set.Ioo 0 a, SatisfiesTimeIndepSchrodinger1D ħ m E (rectangularBarrier V₀ a)
        (piecewiseBarrierWave A B C₁ C₂ F G k χ a) x) ∧
      (∀ x, a < x → SatisfiesTimeIndepSchrodinger1D ħ m E (rectangularBarrier V₀ a)
        (piecewiseBarrierWave A B C₁ C₂ F G k χ a) x) := by
  intro k χ; refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · refine ((oscillatory_satisfies_schrodinger_outside V₀ a hħ hm hE A B).1 x hx).congr_nhds
      rfl ?_
    filter_upwards [isOpen_Iio.mem_nhds hx] with u (hu : u < 0)
    rw [piecewiseBarrierWave_def, ite_eq_left_iff.mpr fun h ↦ (h hu).elim]
  · refine (evanescent_satisfies_schrodinger_barrier a hħ hm hEV C₁ C₂ hx).congr_nhds rfl ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu
    rw [piecewiseBarrierWave_def, ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hu.1.le h).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hu.2.le).elim]
  · refine ((oscillatory_satisfies_schrodinger_outside V₀ a hħ hm hE F G).2 x hx).congr_nhds
      rfl ?_
    filter_upwards [isOpen_Ioi.mem_nhds hx] with u (hu : a < u)
    rw [piecewiseBarrierWave_def,
      ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr (ha.trans hu.le) h).elim,
      ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hu h).elim]

/-! ### Auxiliary Spatial-Decay Time Parameter -/

/-- Auxiliary imaginary-time parameter `κ(x) = -(χ / ω) x` mapping penetration depth `x` with
decay constant `χ` and angular frequency `ω` to temporal units. -/
noncomputable def spatialDecayKappa (χ ω x : ℝ) : ℝ := -(χ / ω) * x

theorem spatialDecayKappa_def (χ ω x : ℝ) : spatialDecayKappa χ ω x = -(χ / ω) * x := by rfl

@[simp] theorem spatialDecayKappa_zero_right (χ ω : ℝ) : spatialDecayKappa χ ω 0 = 0 := by
  simp [spatialDecayKappa_def]

/-- Nonpositivity of `spatialDecayKappa` for `0 ≤ χ`, `0 < ω`, and `0 ≤ x`. -/
theorem spatialDecayKappa_nonpos {χ ω x : ℝ} (hχ : 0 ≤ χ) (hω : 0 < ω) (hx : 0 ≤ x) :
    spatialDecayKappa χ ω x ≤ 0 := by
  rw [spatialDecayKappa_def, neg_mul, Left.neg_nonpos_iff]
  exact mul_nonneg (div_nonneg hχ hω.le) hx

/-- Strict negativity `κ(x) < 0` inside the barrier (`0 < χ`, `0 < ω`, `0 < x`). -/
theorem spatialDecayKappa_neg {χ ω x : ℝ} (hχ : 0 < χ) (hω : 0 < ω) (hx : 0 < x) :
    spatialDecayKappa χ ω x < 0 := by
  rw [spatialDecayKappa_def, neg_mul, Left.neg_neg_iff]; exact mul_pos (div_pos hχ hω) hx

private theorem mul_spatialDecayKappa (χ : ℝ) {ω : ℝ} (hω : ω ≠ 0) (x : ℝ) :
    ω * spatialDecayKappa χ ω x = -(χ * x) := by rw [spatialDecayKappa_def]; field_simp [hω]

/-- Real exponential equivalence `e^{ω κ(x)} = e^{-χ x}` (`ω ≠ 0`). -/
theorem exp_mul_spatialDecayKappa (χ : ℝ) {ω : ℝ} (hω : ω ≠ 0) (x : ℝ) :
    Real.exp (ω * spatialDecayKappa χ ω x) = Real.exp (-(χ * x)) := by
  rw [mul_spatialDecayKappa χ hω x]

/-- Complex exponential equivalence `e^{ω κ(x)} = e^{-χ x}` (`ω ≠ 0`). -/
theorem cexp_mul_spatialDecayKappa (χ : ℝ) {ω : ℝ} (hω : ω ≠ 0) (x : ℝ) :
    Complex.exp ((ω : ℂ) * (spatialDecayKappa χ ω x : ℂ)) = Complex.exp (-(χ : ℂ) * (x : ℂ)) := by
  have hmul : (ω : ℂ) * (spatialDecayKappa χ ω x : ℂ) = -(χ : ℂ) * (x : ℂ) := by
    exact_mod_cast (mul_spatialDecayKappa χ hω x).trans (neg_mul χ x).symm
  rw [hmul]

/-! ### Five-Region Phase-Rotation Kinematics and Wavefunctions -/

/-- Complex-time plane-wave superposition `(A e^{i k x} + B e^{-i k x}) e^{-i ω t} e^{ω κ}`. -/
noncomputable def complexTimeWave (A B : ℂ) (k ω t κ x : ℝ) : ℂ :=
  (A * Complex.exp (I * (k : ℂ) * (x : ℂ)) + B * Complex.exp (-I * (k : ℂ) * (x : ℂ))) *
    Complex.exp (-I * (ω : ℂ) * (t : ℂ)) * Complex.exp ((ω : ℂ) * (κ : ℂ))

theorem complexTimeWave_def (A B : ℂ) (k ω t κ x : ℝ) :
    complexTimeWave A B k ω t κ x =
      (A * Complex.exp (I * (k : ℂ) * (x : ℂ)) + B * Complex.exp (-I * (k : ℂ) * (x : ℂ))) *
        Complex.exp (-I * (ω : ℂ) * (t : ℂ)) * Complex.exp ((ω : ℂ) * (κ : ℂ)) := by rfl

/-- Unified complex-time phase form `(A e^{i k x} + B e^{-i k x}) e^{-i ω τ}` (`τ = t + i κ`). -/
theorem complexTimeWave_eq_exp_complexTime (A B : ℂ) (k ω t κ x : ℝ) :
    complexTimeWave A B k ω t κ x =
      (A * Complex.exp (I * (k : ℂ) * (x : ℂ)) + B * Complex.exp (-I * (k : ℂ) * (x : ℂ))) *
        Complex.exp (-I * (ω : ℂ) * complexTime t κ) := by
  rw [complexTimeWave_def, mul_assoc, ← Complex.exp_add, complexTime_eq_add_mul_I]
  congr 2; linear_combination (ω : ℂ) * (κ : ℂ) * I_sq

/-- Modulus factorization `‖ψ(x, t, κ)‖ = ‖A e^{i k x} + B e^{-i k x}‖ e^{ω κ}`. -/
theorem complexTimeWave_norm (A B : ℂ) (k ω t κ x : ℝ) :
    ‖complexTimeWave A B k ω t κ x‖ =
      ‖A * Complex.exp (I * (k : ℂ) * (x : ℂ)) + B * Complex.exp (-I * (k : ℂ) * (x : ℂ))‖ *
        Real.exp (ω * κ) := by
  rw [complexTimeWave_def, norm_mul, norm_mul,
    show -I * (ω : ℂ) * (t : ℂ) = ((-(ω * t) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one,
    show (ω : ℂ) * (κ : ℂ) = ((ω * κ : ℝ) : ℂ) by push_cast; rfl, Complex.norm_exp_ofReal]

/-- Region I (`θ = 0`, `θ' = 0`): real positive time `t > 0`, `κ = 0`, and timelike squared norms
`-c^2 < 0` and `-m^2 c^2 < 0`. -/
theorem regionI_kinematics {m c r : ℝ} (hm : m ≠ 0) (hc : c ≠ 0) (hr : 0 < r) :
    complexTime (r * Real.cos 0) (r * Real.sin 0) = (r : ℂ) ∧
      0 < r * Real.cos 0 ∧ r * Real.sin 0 = 0 ∧
      effectiveVelocityNormSq c r 0 0 = -(c : ℂ) ^ 2 ∧ (effectiveVelocityNormSq c r 0 0).re < 0 ∧
      effectiveMomentumNormSq m c r 0 0 = -(m : ℂ) ^ 2 * (c : ℂ) ^ 2 ∧
      (effectiveMomentumNormSq m c r 0 0).re < 0 := by
  have hv := effectiveVelocityNormSq_classical c r
  have hp := effectiveMomentumNormSq_classical m c r
  refine ⟨by simp [complexTime_eq_add_mul_I], by simpa using hr, by simp, hv, ?_, hp, ?_⟩
  · rw [hv, show -(c : ℂ) ^ 2 = ((-(c ^ 2) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    exact neg_neg_of_pos (sq_pos_of_ne_zero hc)
  · rw [hp, show -(m : ℂ) ^ 2 * (c : ℂ) ^ 2 = ((-(m ^ 2 * c ^ 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
    exact neg_neg_of_pos (mul_pos (sq_pos_of_ne_zero hm) (sq_pos_of_ne_zero hc))

/-- Region I (`κ = 0`) oscillatory wavefunction `(A e^{i k x} + B e^{-i k x}) e^{-i ω t}` with
constant modulus and real-time Schrödinger oscillation `i ħ ∂ψ/∂t = (ħ ω) ψ`. -/
theorem regionI_wave (A B : ℂ) (ħ k ω t x : ℝ) :
    complexTimeWave A B k ω t 0 x =
      (A * Complex.exp (I * (k : ℂ) * (x : ℂ)) + B * Complex.exp (-I * (k : ℂ) * (x : ℂ))) *
        Complex.exp (-I * (ω : ℂ) * (t : ℂ)) ∧
    ‖complexTimeWave A B k ω t 0 x‖ =
      ‖A * Complex.exp (I * (k : ℂ) * (x : ℂ)) + B * Complex.exp (-I * (k : ℂ) * (x : ℂ))‖ ∧
    I * (ħ : ℂ) * deriv (fun s : ℝ ↦ complexTimeWave A B k ω s 0 x) t =
      ((ħ * ω : ℝ) : ℂ) * complexTimeWave A B k ω t 0 x := by
  have heq : ∀ s : ℝ, complexTimeWave A B k ω s 0 x =
      (A * Complex.exp (I * (k : ℂ) * (x : ℂ)) + B * Complex.exp (-I * (k : ℂ) * (x : ℂ))) *
        Complex.exp ((-I * (ω : ℂ)) * (s : ℂ)) := fun s ↦ by simp [complexTimeWave_def]
  refine ⟨heq t, by simp [complexTimeWave_norm], ?_⟩
  have hd : HasDerivAt (fun s : ℝ ↦ complexTimeWave A B k ω s 0 x)
      ((-I * (ω : ℂ)) * complexTimeWave A B k ω t 0 x) t := by
    simp_rw [heq]; exact (hasDerivAt_cexp_mul _ (-I * (ω : ℂ)) t).congr_deriv (by ring)
  rw [hd.deriv]; push_cast
  linear_combination -((ħ : ℂ) * (ω : ℂ) * complexTimeWave A B k ω t 0 x) * I_sq

/-- Region II (`-π / 2 < θ < 0`): `t = r cos θ > 0` and `κ = r sin θ < 0` co-exist (`r > 0`). -/
theorem regionII_time_kappa_signs {r θ : ℝ} (hr : 0 < r) (hθ₁ : -(Real.pi / 2) < θ)
    (hθ₂ : θ < 0) : 0 < r * Real.cos θ ∧ r * Real.sin θ < 0 :=
  ⟨fourthQuadrant_time_pos hr hθ₁ hθ₂, fourthQuadrant_kappa_neg hr hθ₁ hθ₂⟩

/-- General characterization: `Im(U^2) ≠ 0` iff both `U^0 ≠ 0` and `U^4 ≠ 0`. -/
theorem effectiveVelocityNormSq_im_ne_zero_iff (c r θ θ' : ℝ) :
    (effectiveVelocityNormSq c r θ θ').im ≠ 0 ↔
      effectiveVelocity0 c r θ θ' ≠ 0 ∧ effectiveVelocity4 c r θ θ' ≠ 0 := by
  rw [effectiveVelocityNormSq_im, mul_assoc, mul_ne_zero_iff, mul_ne_zero_iff]; simp

private theorem momentumNormSq_im_eq_mul (m c r θ θ' : ℝ) :
    (effectiveMomentumNormSq m c r θ θ').im = m ^ 2 * (effectiveVelocityNormSq c r θ θ').im := by
  rw [effectiveMomentumNormSq_im, effectiveMomentum0_def, effectiveMomentum4_def,
    effectiveVelocityNormSq_im]; ring

/-- In Region II (`0 < c`, `0 < r`, `-π / 2 < θ < 0`, `θ' < 0`), `2 r θ' < 0`, `U^4 < 0`, and
`‖U^2‖ > c^2`. -/
theorem regionII_velocity4_neg {c r θ θ' : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hθ₁ : -(Real.pi / 2) < θ) (hθ₂ : θ < 0) (hθ' : θ' < 0) :
    2 * r * θ' < 0 ∧ effectiveVelocity4 c r θ θ' < 0 ∧
      c ^ 2 < ‖effectiveVelocityNormSq c r θ θ'‖ := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨hθ₁, hθ₂.trans (by positivity)⟩
  have hsin : Real.sin θ < 0 := by nlinarith [fourthQuadrant_kappa_neg hr hθ₁ hθ₂]
  have hnorm : c ^ 2 < ‖effectiveVelocityNormSq c r θ θ'‖ := by
    rw [effectiveVelocityNormSq_norm]
    linarith [mul_pos (pow_pos hc 2) (mul_pos (pow_pos hr 2) (sq_pos_of_ne_zero hθ'.ne))]
  exact ⟨mul_neg_of_pos_of_neg (by positivity) hθ', effectiveVelocity4_def c r θ θ' ▸
    mul_neg_of_pos_of_neg hc (add_neg hsin (mul_neg_of_pos_of_neg (mul_pos hr hcos) hθ')), hnorm⟩

/-- Sharp Region II criterion (`0 < c`, `0 < r`, `-π / 2 < θ < 0`, `θ' < 0`, `m ≠ 0`):
`Im(U^2) ≠ 0` and `Im(P^2) ≠ 0` iff `U^0 ≠ 0`. -/
theorem regionII_velocityNormSq_im_ne_zero_iff {m c r θ θ' : ℝ} (hm : m ≠ 0) (hc : 0 < c)
    (hr : 0 < r) (hθ₁ : -(Real.pi / 2) < θ) (hθ₂ : θ < 0) (hθ' : θ' < 0) :
    ((effectiveVelocityNormSq c r θ θ').im ≠ 0 ↔ effectiveVelocity0 c r θ θ' ≠ 0) ∧
      ((effectiveMomentumNormSq m c r θ θ').im ≠ 0 ↔ effectiveVelocity0 c r θ θ' ≠ 0) := by
  have hv := (effectiveVelocityNormSq_im_ne_zero_iff c r θ θ').trans
    (and_iff_left (regionII_velocity4_neg hc hr hθ₁ hθ₂ hθ').2.1.ne)
  exact ⟨hv, by rw [momentumNormSq_im_eq_mul, mul_ne_zero_iff, and_iff_right (pow_ne_zero 2 hm),
    hv]⟩

/-- In Region II (`0 < ω`, `κ < 0`), `e^{ω κ} < 1` strictly attenuates any nonzero spatial
superposition relative to Region I (`κ = 0`). -/
theorem regionII_wave_decay {A B : ℂ} {k ω t κ x : ℝ} (hω : 0 < ω) (hκ : κ < 0)
    (hAB : A * Complex.exp (I * (k : ℂ) * (x : ℂ)) +
      B * Complex.exp (-I * (k : ℂ) * (x : ℂ)) ≠ 0) :
    ‖complexTimeWave A B k ω t κ x‖ < ‖complexTimeWave A B k ω t 0 x‖ := by
  rw [complexTimeWave_norm, (regionI_wave A B 0 k ω t x).2.1]
  exact mul_lt_of_lt_one_right (norm_pos_iff.mpr hAB)
    (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hω hκ))

/-- Region III (`θ = -π / 2`, `θ' = 0`) velocity squared norm flips sign to `+c^2`. -/
@[simp] theorem regionIII_velocityNormSq (c r : ℝ) :
    effectiveVelocityNormSq c r (-(Real.pi / 2)) 0 = (c : ℂ) ^ 2 := by
  rw [effectiveVelocityNormSq_eq_neg_sq, effectiveVelocity0_def, effectiveVelocity4_def,
    Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
  push_cast; linear_combination -(c : ℂ) ^ 2 * I_sq

/-- Region III (`θ = -π / 2`, `θ' = 0`) momentum squared norm flips sign to `+m^2 c^2`. -/
@[simp] theorem regionIII_momentumNormSq (m c r : ℝ) :
    effectiveMomentumNormSq m c r (-(Real.pi / 2)) 0 = (m : ℂ) ^ 2 * (c : ℂ) ^ 2 := by
  rw [effectiveMomentumNormSq_eq_mul_velocityNormSq, regionIII_velocityNormSq]

/-- Region III spacelike signature (`+c^2 > 0`, `+m^2 c^2 > 0`) and imaginary time `τ = -i r`. -/
theorem regionIII_spacelike_signature {m c : ℝ} (hm : m ≠ 0) (hc : c ≠ 0) (r : ℝ) :
    Complex.exp (2 * I * ((-(Real.pi / 2) : ℝ) : ℂ)) = -1 ∧
      0 < (effectiveVelocityNormSq c r (-(Real.pi / 2)) 0).re ∧
      (effectiveVelocityNormSq c r (-(Real.pi / 2)) 0).im = 0 ∧
      0 < (effectiveMomentumNormSq m c r (-(Real.pi / 2)) 0).re ∧
      (effectiveMomentumNormSq m c r (-(Real.pi / 2)) 0).im = 0 ∧
      r * Real.cos (-(Real.pi / 2)) = 0 ∧
      complexTime (r * Real.cos (-(Real.pi / 2))) (r * Real.sin (-(Real.pi / 2))) =
        -((r : ℂ) * I) := by
  have hexp : Complex.exp (2 * I * ((-(Real.pi / 2) : ℝ) : ℂ)) = -1 := by
    rw [show 2 * I * ((-(Real.pi / 2) : ℝ) : ℂ) = -((Real.pi : ℂ) * I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hvc : (c : ℂ) ^ 2 = ((c ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have hpc : (m : ℂ) ^ 2 * (c : ℂ) ^ 2 = ((m ^ 2 * c ^ 2 : ℝ) : ℂ) := by push_cast; ring
  refine ⟨hexp, ?_, by rw [regionIII_velocityNormSq, hvc, Complex.ofReal_im], ?_,
    by rw [regionIII_momentumNormSq, hpc, Complex.ofReal_im], by simp, ?_⟩
  · rw [regionIII_velocityNormSq, hvc, Complex.ofReal_re]; exact sq_pos_of_ne_zero hc
  · rw [regionIII_momentumNormSq, hpc, Complex.ofReal_re]
    exact mul_pos (sq_pos_of_ne_zero hm) (sq_pos_of_ne_zero hc)
  · rw [complexTime_eq_add_mul_I, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg,
      Real.sin_pi_div_two]; push_cast; ring

/-- Complex-time chain rule along `τ(κ) = i κ`: `s ↦ Ψ (i s)` has real derivative `i dΨ` at `κ`,
so `∂Ψ/∂τ = (-i) ∂Ψ/∂κ`. -/
theorem hasDerivAt_imag_time_axis {Ψ : ℂ → ℂ} {dΨ : ℂ} {κ : ℝ}
    (hΨ : HasDerivAt Ψ dΨ ((κ : ℂ) * I)) :
    HasDerivAt (fun s : ℝ ↦ Ψ ((s : ℂ) * I)) (I * dΨ) κ ∧
      dΨ = (-I) * deriv (fun s : ℝ ↦ Ψ ((s : ℂ) * I)) κ := by
  have hτ : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * I) I κ :=
    (((hasDerivAt_id κ).ofReal_comp).mul_const I).congr_deriv (one_mul I)
  have hcomp : HasDerivAt (fun s : ℝ ↦ Ψ ((s : ℂ) * I)) (I * dΨ) κ :=
    (hΨ.scomp κ hτ).congr_deriv (smul_eq_mul I dΨ)
  refine ⟨hcomp, ?_⟩; rw [hcomp.deriv]; linear_combination dΨ * I_sq

/-- Equivalence between `i ħ ∂Ψ/∂τ = HΨ` at `τ = i κ` and `ħ ∂Ψ/∂κ = HΨ`. -/
theorem imag_time_schrodinger_equiv {Ψ : ℂ → ℂ} {dΨ HΨ : ℂ} {ħ κ : ℝ}
    (hΨ : HasDerivAt Ψ dΨ ((κ : ℂ) * I)) :
    I * (ħ : ℂ) * dΨ = HΨ ↔ (ħ : ℂ) * deriv (fun s : ℝ ↦ Ψ ((s : ℂ) * I)) κ = HΨ := by
  rw [(hasDerivAt_imag_time_axis hΨ).2,
    show I * (ħ : ℂ) * ((-I) * deriv (fun s : ℝ ↦ Ψ ((s : ℂ) * I)) κ) =
      (ħ : ℂ) * deriv (fun s : ℝ ↦ Ψ ((s : ℂ) * I)) κ by
      linear_combination -(ħ : ℂ) * deriv (fun s : ℝ ↦ Ψ ((s : ℂ) * I)) κ * I_sq]

/-- In Region III (`t = 0`), `complexTimeWave` reduces to `(C e^{i k x} + D e^{-i k x}) e^{ω κ}`
and satisfies `ħ ∂ψ/∂κ = (ħ ω) ψ`. -/
theorem regionIII_evanescent_kappa_eq (C D : ℂ) (ħ k ω κ x : ℝ) :
    complexTimeWave C D k ω 0 κ x =
      (C * Complex.exp (I * (k : ℂ) * (x : ℂ)) + D * Complex.exp (-I * (k : ℂ) * (x : ℂ))) *
        Complex.exp ((ω : ℂ) * (κ : ℂ)) ∧
    (ħ : ℂ) * deriv (fun s : ℝ ↦ complexTimeWave C D k ω 0 s x) κ =
      ((ħ * ω : ℝ) : ℂ) * complexTimeWave C D k ω 0 κ x := by
  have heq : ∀ s : ℝ, complexTimeWave C D k ω 0 s x =
      (C * Complex.exp (I * (k : ℂ) * (x : ℂ)) + D * Complex.exp (-I * (k : ℂ) * (x : ℂ))) *
        Complex.exp ((ω : ℂ) * (s : ℂ)) := fun s ↦ by simp [complexTimeWave_def]
  refine ⟨heq κ, ?_⟩
  have hwave : HasDerivAt (fun s : ℝ ↦ complexTimeWave C D k ω 0 s x)
      ((ω : ℂ) * complexTimeWave C D k ω 0 κ x) κ := by
    simp_rw [heq]; exact (hasDerivAt_cexp_mul _ (ω : ℂ) κ).congr_deriv (by ring)
  rw [hwave.deriv]; push_cast; ring

/-- In Region IV (`0 < c`, `0 < r`, `-π / 2 < θ < 0`, `0 < θ'`), `0 < 2 r θ'`, `0 < U^0`, and
`‖U^2‖ > c^2`. -/
theorem regionIV_velocity0_pos {c r θ θ' : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hθ₁ : -(Real.pi / 2) < θ) (hθ₂ : θ < 0) (hθ' : 0 < θ') :
    0 < 2 * r * θ' ∧ 0 < effectiveVelocity0 c r θ θ' ∧
      c ^ 2 < ‖effectiveVelocityNormSq c r θ θ'‖ := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨hθ₁, hθ₂.trans (by positivity)⟩
  have hprod : r * Real.sin θ * θ' < 0 :=
    mul_neg_of_neg_of_pos (fourthQuadrant_kappa_neg hr hθ₁ hθ₂) hθ'
  have hnorm : c ^ 2 < ‖effectiveVelocityNormSq c r θ θ'‖ := by
    rw [effectiveVelocityNormSq_norm]
    linarith [mul_pos (pow_pos hc 2) (mul_pos (pow_pos hr 2) (pow_pos hθ' 2))]
  exact ⟨by positivity, effectiveVelocity0_def c r θ θ' ▸ mul_pos hc (by linarith), hnorm⟩

/-- Sharp Region IV criterion (`0 < c`, `0 < r`, `-π / 2 < θ < 0`, `0 < θ'`, `m ≠ 0`):
`Im(U^2) ≠ 0` and `Im(P^2) ≠ 0` iff `U^4 ≠ 0`. -/
theorem regionIV_velocityNormSq_im_ne_zero_iff {m c r θ θ' : ℝ} (hm : m ≠ 0) (hc : 0 < c)
    (hr : 0 < r) (hθ₁ : -(Real.pi / 2) < θ) (hθ₂ : θ < 0) (hθ' : 0 < θ') :
    ((effectiveVelocityNormSq c r θ θ').im ≠ 0 ↔ effectiveVelocity4 c r θ θ' ≠ 0) ∧
      ((effectiveMomentumNormSq m c r θ θ').im ≠ 0 ↔ effectiveVelocity4 c r θ θ' ≠ 0) := by
  have hv := (effectiveVelocityNormSq_im_ne_zero_iff c r θ θ').trans
    (and_iff_right (regionIV_velocity0_pos hc hr hθ₁ hθ₂ hθ').2.1.ne')
  exact ⟨hv, by rw [momentumNormSq_im_eq_mul, mul_ne_zero_iff, and_iff_right (pow_ne_zero 2 hm),
    hv]⟩

/-- Region IV exit hybrid wavefunction `F e^{i k x} e^{-i ω t} e^{ω κ_total}`. -/
theorem regionIV_wave (F : ℂ) (k ω t κ_total x : ℝ) :
    complexTimeWave F 0 k ω t κ_total x =
      F * Complex.exp (I * (k : ℂ) * (x : ℂ)) * Complex.exp (-I * (ω : ℂ) * (t : ℂ)) *
        Complex.exp ((ω : ℂ) * (κ_total : ℂ)) := by simp [complexTimeWave_def]

/-- Effective macroscopic transmitted amplitude `F̄ = F e^{ω κ_total}` after barrier exit. -/
noncomputable def transmittedAmplitude (F : ℂ) (ω κ_total : ℝ) : ℂ :=
  F * Complex.exp ((ω : ℂ) * (κ_total : ℂ))

theorem transmittedAmplitude_def (F : ℂ) (ω κ_total : ℝ) :
    transmittedAmplitude F ω κ_total = F * Complex.exp ((ω : ℂ) * (κ_total : ℂ)) := by rfl

/-- Region V (`θ = 0`, `θ' = 0`) returns to `-c^2` and `-m^2 c^2`, while the Region V wave with
amplitude `transmittedAmplitude F ω κ_total` equals the Region IV exit wave. -/
theorem regionV_wave_eq_regionIV (m c r : ℝ) (F : ℂ) (k ω t κ_total x : ℝ) :
    effectiveVelocityNormSq c r 0 0 = -(c : ℂ) ^ 2 ∧
      effectiveMomentumNormSq m c r 0 0 = -(m : ℂ) ^ 2 * (c : ℂ) ^ 2 ∧
      complexTimeWave (transmittedAmplitude F ω κ_total) 0 k ω t 0 x =
        transmittedAmplitude F ω κ_total * Complex.exp (I * (k : ℂ) * (x : ℂ)) *
          Complex.exp (-I * (ω : ℂ) * (t : ℂ)) ∧
      complexTimeWave (transmittedAmplitude F ω κ_total) 0 k ω t 0 x =
        complexTimeWave F 0 k ω t κ_total x := by
  refine ⟨effectiveVelocityNormSq_classical c r, effectiveMomentumNormSq_classical m c r,
    by simp [complexTimeWave_def], ?_⟩
  rw [regionIV_wave, complexTimeWave_def, transmittedAmplitude_def]
  simp only [zero_mul, add_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]; ring

/-- Strict attenuation of the transmitted amplitude: for `0 < ω`, `κ_total < 0`, `‖F‖ ≤ ‖A‖`,
and `A ≠ 0`, `‖transmittedAmplitude F ω κ_total‖ < ‖A‖`. -/
theorem transmittedAmplitude_norm_lt_incident {F A : ℂ} {ω κ_total : ℝ} (hω : 0 < ω)
    (hκ : κ_total < 0) (hFA : ‖F‖ ≤ ‖A‖) (hA : A ≠ 0) :
    ‖transmittedAmplitude F ω κ_total‖ < ‖A‖ := by
  rw [transmittedAmplitude_def, norm_mul,
    show (ω : ℂ) * (κ_total : ℂ) = ((ω * κ_total : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_exp_ofReal]
  exact (mul_le_mul_of_nonneg_right hFA (Real.exp_pos _).le).trans_lt
    (mul_lt_of_lt_one_right (norm_pos_iff.mpr hA)
      (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hω hκ)))

/-- At accumulated depth `κ_total = spatialDecayKappa χ ω a` (`0 < χ`, `0 < ω`, `0 < a`),
`transmittedAmplitude` equals `F e^{-χ a}` and has modulus strictly below `‖A‖`. -/
theorem transmittedAmplitude_barrier_width {F A : ℂ} {χ ω a : ℝ} (hχ : 0 < χ) (hω : 0 < ω)
    (ha : 0 < a) (hFA : ‖F‖ ≤ ‖A‖) (hA : A ≠ 0) :
    transmittedAmplitude F ω (spatialDecayKappa χ ω a) = F * Complex.exp (-(χ : ℂ) * (a : ℂ)) ∧
      ‖transmittedAmplitude F ω (spatialDecayKappa χ ω a)‖ < ‖A‖ :=
  ⟨by rw [transmittedAmplitude_def, cexp_mul_spatialDecayKappa χ hω.ne' a],
   transmittedAmplitude_norm_lt_incident hω (spatialDecayKappa_neg hχ hω ha) hFA hA⟩

/-! ### Global Continuous Signature-Flip Theorems -/

private theorem continuousOn_momentumNormSq_re (m c : ℝ) {s : Set ℝ} {r θ θ' : ℝ → ℝ}
    (hr : ContinuousOn r s) (hθ : ContinuousOn θ s) (hθ' : ContinuousOn θ' s) :
    ContinuousOn (fun u ↦ (effectiveMomentumNormSq m c (r u) (θ u) (θ' u)).re) s := by
  have hcos := Real.continuous_cos.comp_continuousOn hθ
  have hsin := Real.continuous_sin.comp_continuousOn hθ
  have hp0 : ContinuousOn (fun u ↦ effectiveMomentum0 m c (r u) (θ u) (θ' u)) s := by
    simp_rw [effectiveMomentum0_eq]
    exact continuousOn_const.mul (hcos.sub ((hr.mul hsin).mul hθ'))
  have hp4 : ContinuousOn (fun u ↦ effectiveMomentum4 m c (r u) (θ u) (θ' u)) s := by
    simp_rw [effectiveMomentum4_eq]
    exact continuousOn_const.mul (hsin.add ((hr.mul hcos).mul hθ'))
  exact (funext fun u ↦ effectiveMomentumNormSq_re m c (r u) (θ u) (θ' u)) ▸
    ((hp0.pow 2).neg.add (hp4.pow 2))

/-- Along any continuous phase-rotation path `(r, θ, θ')` on `[a, b]` from Region I
(`θ a = 0`, `θ' a = 0`) to Region III (`θ b = -π / 2`, `θ' b = 0`) with `m ≠ 0` and `c ≠ 0`,
`P^2` flips from `-m^2 c^2` to `+m^2 c^2`, satisfies `‖P^2(s)‖ ≥ m^2 c^2 > 0` on `[a, b]`, and
necessarily attains `Im(P^2(s)) ≠ 0` at some `s ∈ (a, b)`. -/
theorem continuous_signature_flip_path {a b m c : ℝ} (hab : a ≤ b) (hm : m ≠ 0) (hc : c ≠ 0)
    {r θ θ' : ℝ → ℝ} (hr : ContinuousOn r (Set.Icc a b)) (hθ : ContinuousOn θ (Set.Icc a b))
    (hθ' : ContinuousOn θ' (Set.Icc a b)) (hIa : θ a = 0) (hIa' : θ' a = 0)
    (hIIIb : θ b = -(Real.pi / 2)) (hIIIb' : θ' b = 0) :
    effectiveMomentumNormSq m c (r a) (θ a) (θ' a) = -(m : ℂ) ^ 2 * (c : ℂ) ^ 2 ∧
      effectiveMomentumNormSq m c (r b) (θ b) (θ' b) = (m : ℂ) ^ 2 * (c : ℂ) ^ 2 ∧
      (∀ s ∈ Set.Icc a b,
        m ^ 2 * c ^ 2 ≤ ‖effectiveMomentumNormSq m c (r s) (θ s) (θ' s)‖ ∧
          effectiveMomentumNormSq m c (r s) (θ s) (θ' s) ≠ 0) ∧
      ∃ s ∈ Set.Ioo a b, (effectiveMomentumNormSq m c (r s) (θ s) (θ' s)).im ≠ 0 := by
  have hmc_pos : 0 < m ^ 2 * c ^ 2 := mul_pos (sq_pos_of_ne_zero hm) (sq_pos_of_ne_zero hc)
  have ha_eq : effectiveMomentumNormSq m c (r a) (θ a) (θ' a) = -(m : ℂ) ^ 2 * (c : ℂ) ^ 2 := by
    rw [hIa, hIa', effectiveMomentumNormSq_classical]
  have hb_eq : effectiveMomentumNormSq m c (r b) (θ b) (θ' b) = (m : ℂ) ^ 2 * (c : ℂ) ^ 2 := by
    rw [hIIIb, hIIIb', regionIII_momentumNormSq]
  have hbound : ∀ s ∈ Set.Icc a b,
      m ^ 2 * c ^ 2 ≤ ‖effectiveMomentumNormSq m c (r s) (θ s) (θ' s)‖ ∧
        effectiveMomentumNormSq m c (r s) (θ s) (θ' s) ≠ 0 := fun s _ ↦ by
    have hge : m ^ 2 * c ^ 2 ≤ ‖effectiveMomentumNormSq m c (r s) (θ s) (θ' s)‖ := by
      rw [effectiveMomentumNormSq_norm]
      linarith [show 0 ≤ m ^ 2 * c ^ 2 * (r s ^ 2 * θ' s ^ 2) by positivity]
    exact ⟨hge, norm_pos_iff.mp (hmc_pos.trans_le hge)⟩
  refine ⟨ha_eq, hb_eq, hbound, ?_⟩
  have hre_a : (effectiveMomentumNormSq m c (r a) (θ a) (θ' a)).re = -(m ^ 2 * c ^ 2) := by
    rw [ha_eq, show -(m : ℂ) ^ 2 * (c : ℂ) ^ 2 = ((-(m ^ 2 * c ^ 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  have hre_b : (effectiveMomentumNormSq m c (r b) (θ b) (θ' b)).re = m ^ 2 * c ^ 2 := by
    rw [hb_eq, show (m : ℂ) ^ 2 * (c : ℂ) ^ 2 = ((m ^ 2 * c ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  obtain ⟨s₀, hs₀, hs₀_re⟩ := intermediate_value_Icc hab
    (continuousOn_momentumNormSq_re m c hr hθ hθ')
    (show (0 : ℝ) ∈ Set.Icc (effectiveMomentumNormSq m c (r a) (θ a) (θ' a)).re
      (effectiveMomentumNormSq m c (r b) (θ b) (θ' b)).re by
      rw [hre_a, hre_b]; exact ⟨by linarith, by linarith⟩)
  have hsa : s₀ ≠ a := fun h ↦ by subst h; linarith
  have hsb : s₀ ≠ b := fun h ↦ by subst h; linarith
  exact ⟨s₀, ⟨lt_of_le_of_ne hs₀.1 hsa.symm, lt_of_le_of_ne hs₀.2 hsb⟩,
    fun him ↦ (hbound s₀ hs₀).2 (Complex.ext hs₀_re him)⟩

/-- Along any continuous exit path `(r, θ, θ')` on `[a, b]` from Region III
(`θ a = -π / 2`, `θ' a = 0`) back to Region V (`θ b = 0`, `θ' b = 0`) with `m ≠ 0` and `c ≠ 0`,
`P^2` returns from `+m^2 c^2` to `-m^2 c^2` without vanishing and attains `Im(P^2(s)) ≠ 0` on
`(a, b)`. -/
theorem continuous_signature_return_path {a b m c : ℝ} (hab : a ≤ b) (hm : m ≠ 0) (hc : c ≠ 0)
    {r θ θ' : ℝ → ℝ} (hr : ContinuousOn r (Set.Icc a b)) (hθ : ContinuousOn θ (Set.Icc a b))
    (hθ' : ContinuousOn θ' (Set.Icc a b)) (hIIIa : θ a = -(Real.pi / 2)) (hIIIa' : θ' a = 0)
    (hVb : θ b = 0) (hVb' : θ' b = 0) :
    (∀ s ∈ Set.Icc a b,
      m ^ 2 * c ^ 2 ≤ ‖effectiveMomentumNormSq m c (r s) (θ s) (θ' s)‖ ∧
        effectiveMomentumNormSq m c (r s) (θ s) (θ' s) ≠ 0) ∧
      ∃ s ∈ Set.Ioo a b, (effectiveMomentumNormSq m c (r s) (θ s) (θ' s)).im ≠ 0 := by
  have hmaps : Set.MapsTo Neg.neg (Set.Icc (-b) (-a)) (Set.Icc a b) :=
    fun _ hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hneg : ContinuousOn (fun u : ℝ ↦ -u) (Set.Icc (-b) (-a)) := continuous_neg.continuousOn
  have hflip := continuous_signature_flip_path (neg_le_neg hab) hm hc (hr.comp hneg hmaps)
    (hθ.comp hneg hmaps) (hθ'.comp hneg hmaps) (by simpa using hVb) (by simpa using hVb')
    (by simpa using hIIIa) (by simpa using hIIIa')
  refine ⟨fun s hs ↦ by simpa using hflip.2.2.1 (-s) ⟨neg_le_neg hs.2, neg_le_neg hs.1⟩, ?_⟩
  obtain ⟨u, hu, him⟩ := hflip.2.2.2
  exact ⟨-u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, him⟩

/-! ### Section 6 Statement-Discrepancy Counterexamples -/

/-- Counterexample for `-c^2 e^{2 i π}` vs `-c^2 e^{-i π}`: for `c ≠ 0`,
`-c^2 e^{2 i π} = -c^2 ≠ +c^2`. -/
theorem regionIII_exp_two_pi_slip_counterexample {c : ℝ} (hc : c ≠ 0) :
    -(c : ℂ) ^ 2 * Complex.exp (2 * I * (Real.pi : ℂ)) = -(c : ℂ) ^ 2 ∧
      -(c : ℂ) ^ 2 * Complex.exp (2 * I * (Real.pi : ℂ)) ≠ (c : ℂ) ^ 2 := by
  rw [show 2 * I * (Real.pi : ℂ) = 2 * (Real.pi : ℂ) * I by ring, Complex.exp_two_pi_mul_I,
    mul_one]
  refine ⟨rfl, fun h ↦ hc ?_⟩
  have hre := congrArg Complex.re h
  rw [Complex.neg_re, show (c : ℂ) ^ 2 = ((c ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re] at hre
  nlinarith

/-- Pointwise counterexample in Region II (`θ = -π / 4`, `θ' = -1`) and Region IV
(`θ = -π / 4`, `θ' = 1`) with `m = c = r = 1`: at `U^0 = 0` or `U^4 = 0`, `U^2` and `P^2` are
purely real (`Im = 0`) even though `2 |τ| (dθ / d|τ|) ≠ 0`. -/
theorem regionII_IV_pointwise_real_counterexample :
    (effectiveVelocityNormSq 1 1 (-(Real.pi / 4)) (-1)).im = 0 ∧
      (effectiveMomentumNormSq 1 1 1 (-(Real.pi / 4)) (-1)).im = 0 ∧
      (effectiveVelocityNormSq 1 1 (-(Real.pi / 4)) 1).im = 0 ∧
      (effectiveMomentumNormSq 1 1 1 (-(Real.pi / 4)) 1).im = 0 := by
  have hu0 : effectiveVelocity0 1 1 (-(Real.pi / 4)) (-1) = 0 := by
    rw [effectiveVelocity0_def, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
      Real.sin_pi_div_four]; ring
  have hu4 : effectiveVelocity4 1 1 (-(Real.pi / 4)) 1 = 0 := by
    rw [effectiveVelocity4_def, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
      Real.sin_pi_div_four]; ring
  exact ⟨by rw [effectiveVelocityNormSq_im, hu0]; ring,
    by rw [effectiveMomentumNormSq_im, effectiveMomentum0_def, hu0]; ring,
    by rw [effectiveVelocityNormSq_im, hu4]; ring,
    by rw [effectiveMomentumNormSq_im, effectiveMomentum4_def, hu4]; ring⟩

end Papers.arxiv_2608_21435
