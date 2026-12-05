module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E Aydiner, "Equation of Motion for
   Thermodynamic Systems and Their Dynamical Equivalence with Mechanical and Electrical
   Systems", arXiv:2609.07810 (v1), https://arxiv.org/abs/2609.07810. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2609_07810.ThermodynamicEoM
public import Papers.arxiv_2609_07810.LagrangeHamiltonian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dimensionless Reduction and Dynamical Equivalence Across Mechanical, Electrical, and
# Thermodynamic Systems

This module formalizes Appendix C and the end-to-end dynamical
equivalence theorems of E Aydiner, *Equation of Motion for Thermodynamic Systems and Their
Dynamical Equivalence with Mechanical and Electrical Systems* (`arXiv:2609.07810v1`), under
standard Lean axioms.

Rescaling time by the natural angular frequency `\omega_0 = \sqrt{C_0 / A}` and amplitude by a
characteristic scale `y_0 \ne 0` transforms any forced damped second-order linear equation
`A \ddot{y} + B \dot{y} + C_0 y = G(t)` (`A > 0`, `C_0 > 0`) into the canonical dimensionless
oscillator equation `Y''(\tau) + 2 \zeta Y'(\tau) + Y(\tau) = s(\tau)` with damping ratio
`\zeta = B / (2 \sqrt{A C_0})`. Specializing to a damped harmonic oscillator `(m, b, k)`, a
series LRC circuit `(L, R_e, C)`, and an open thermodynamic transfer system `(M, R, K)` yields a
rigorous solution-space bijection whenever their dimensionless damping parameters and rescaled
forcing functions agree.

## Main declarations

- **General second-order linear oscillator & dimensionless reduction**:
  `IsSecondOrderLinearSol`, `IsDimensionlessOscillatorSol`,
  `isDimensionlessOscillatorSol_iff_isSecondOrderLinearSol`, `naturalFreq`, `dampingRatio`,
  `rescaleTraj`, `unscaleTraj`, `rescaleForcing`, `naturalFreq_pos`, `naturalFreq_ne_zero`,
  `mul_naturalFreq_sq`, `damping_coeff_relation`, `unscaleTraj_rescaleTraj`,
  `rescaleTraj_unscaleTraj`, `isSecondOrderLinearSol_iff_dimensionless`.
- **Mechanical, electrical LRC, and thermodynamic specializations**:
  `mechFreq`, `mechDampingRatio`, `mechDimlessForcing`, `mech_dimensionless_iff`, `elecFreq`,
  `elecDampingRatio`, `elecDimlessForcing`, `elecFreq_eq_naturalFreq`,
  `elecDampingRatio_eq_dampingRatio`, `elecDimlessForcing_eq_rescaleForcing`,
  `elec_dimensionless_iff`, `thermoFreq`, `thermoDampingRatio`, `thermoDimlessAffinity`,
  `thermo_dimensionless_iff`.
- **Universal dynamical equivalence & end-to-end first-law bridge**:
  `three_systems_common_dimensionless_form`, `isSecondOrderLinearSol_rescale_iff`,
  `thermo_mech_elec_solution_equivalence`, `conservative_lagrangian_scaling`,
  `first_law_thermodynamic_dynamical_equivalence`.
- **Non-vacuity & source erratum witness**:
  `intended_domain_nonvacuity_witness`, `erratum_entropy_dynamic_power_sign_counterexample`.

## Source correspondence

All references are to `ata.tex` (`arXiv:2609.07810v1`,
Appendix C , lines 2294–2683, and Sections 2.4 & 3):

- Subsection C.1 (`\ref{eq:app-clas-mot}`–`\ref{undim_mec}`, lines 2305–2397):
  `mechFreq`, `mechDampingRatio`, `mechDimlessForcing`, `mech_dimensionless_iff`.
- Subsection C.2 (`\ref{undim_elec}`, lines 2401–2486):
  `elecFreq`, `elecDampingRatio`, `elecDimlessForcing`, `elecFreq_eq_naturalFreq`,
  `elecDampingRatio_eq_dampingRatio`, `elecDimlessForcing_eq_rescaleForcing`,
  `elec_dimensionless_iff`.
- Subsection C.3 (`\ref{undim_ther}`, lines 2490–2596):
  `thermoFreq`, `thermoDampingRatio`, `thermoDimlessAffinity`, `thermo_dimensionless_iff`.
- Subsection C.4 (`\ref{undim_com}`, lines 2601–2683) and Sections 2.4 & 3:
  `three_systems_common_dimensionless_form`, `isSecondOrderLinearSol_rescale_iff`,
  `thermo_mech_elec_solution_equivalence`, `conservative_lagrangian_scaling`,
  `first_law_thermodynamic_dynamical_equivalence`.

## Formalization Notes

- In `ata.tex`, equation `eq:entropy_dynamic_power` (line 461)
  writes `\dot{U}_S^{\mathrm{dyn}} = T \dot{S} = M \dot{\phi} \ddot{\phi}`, omitting the
  equilibrium reference rate and sign from `T \frac{d}{dt}(S_{\mathrm{eq}} - S) =
  M \dot{\phi} \ddot{\phi}` in `eq:M_power_final` (line 454) and `eq:three_mapping_M`
  (line 1028). `erratum_entropy_dynamic_power_sign_counterexample` exhibits an explicit smooth
  trajectory verifying `T \dot{S}(1) = -1 \ne 1 = M \ddot{\phi}(1) \dot{\phi}(1)` while
  `T (\dot{S}_{\mathrm{eq}}(1) - \dot{S}(1)) = 1`.
-/

@[expose] public section

namespace Papers.arxiv_2609_07810

/-! ### General Second-Order Linear Oscillator & Dimensionless Reduction -/

/-- Global twice-differentiable solution predicate for the forced damped second-order linear
differential equation `A * y''(t) + B * y'(t) + C₀ * y(t) = G(t)` on `ℝ`. -/
def IsSecondOrderLinearSol (A B C₀ : ℝ) (G y : ℝ → ℝ) : Prop :=
  ∃ y' y'' : ℝ → ℝ, (∀ t, HasDerivAt y (y' t) t) ∧ (∀ t, HasDerivAt y' (y'' t) t) ∧
    ∀ t, A * y'' t + B * y' t + C₀ * y t = G t

theorem isSecondOrderLinearSol_def (A B C₀ : ℝ) (G y : ℝ → ℝ) :
    IsSecondOrderLinearSol A B C₀ G y ↔
      ∃ y' y'' : ℝ → ℝ, (∀ t, HasDerivAt y (y' t) t) ∧ (∀ t, HasDerivAt y' (y'' t) t) ∧
        ∀ t, A * y'' t + B * y' t + C₀ * y t = G t :=
  Iff.rfl

@[simp, grind =]
theorem isSecondOrderLinearSol_iff (A B C₀ : ℝ) (G y : ℝ → ℝ) :
    IsSecondOrderLinearSol A B C₀ G y ↔
      ∃ y' y'' : ℝ → ℝ, (∀ t, HasDerivAt y (y' t) t) ∧ (∀ t, HasDerivAt y' (y'' t) t) ∧
        ∀ t, A * y'' t + B * y' t + C₀ * y t = G t :=
  Iff.rfl

/-- Global twice-differentiable solution predicate for the canonical dimensionless oscillator
equation `Y''(τ) + 2 * ζ * Y'(τ) + Y(τ) = s(τ)` on `ℝ`. -/
def IsDimensionlessOscillatorSol (ζ : ℝ) (s Y : ℝ → ℝ) : Prop :=
  ∃ Y' Y'' : ℝ → ℝ, (∀ τ, HasDerivAt Y (Y' τ) τ) ∧ (∀ τ, HasDerivAt Y' (Y'' τ) τ) ∧
    ∀ τ, Y'' τ + 2 * ζ * Y' τ + Y τ = s τ

theorem isDimensionlessOscillatorSol_def (ζ : ℝ) (s Y : ℝ → ℝ) :
    IsDimensionlessOscillatorSol ζ s Y ↔
      ∃ Y' Y'' : ℝ → ℝ, (∀ τ, HasDerivAt Y (Y' τ) τ) ∧ (∀ τ, HasDerivAt Y' (Y'' τ) τ) ∧
        ∀ τ, Y'' τ + 2 * ζ * Y' τ + Y τ = s τ :=
  Iff.rfl

@[simp, grind =]
theorem isDimensionlessOscillatorSol_iff (ζ : ℝ) (s Y : ℝ → ℝ) :
    IsDimensionlessOscillatorSol ζ s Y ↔
      ∃ Y' Y'' : ℝ → ℝ, (∀ τ, HasDerivAt Y (Y' τ) τ) ∧ (∀ τ, HasDerivAt Y' (Y'' τ) τ) ∧
        ∀ τ, Y'' τ + 2 * ζ * Y' τ + Y τ = s τ :=
  Iff.rfl

/-- `IsDimensionlessOscillatorSol ζ s Y` coincides with `IsSecondOrderLinearSol 1 (2 * ζ) 1 s Y`. -/
theorem isDimensionlessOscillatorSol_iff_isSecondOrderLinearSol (ζ : ℝ) (s Y : ℝ → ℝ) :
    IsDimensionlessOscillatorSol ζ s Y ↔ IsSecondOrderLinearSol 1 (2 * ζ) 1 s Y := by
  simp only [isDimensionlessOscillatorSol_iff, isSecondOrderLinearSol_iff, one_mul]

/-- Natural angular frequency `\omega_0 = \sqrt{C_0 / A}` of a second-order system with inertial
coefficient `A` and restoring coefficient `C₀`. -/
noncomputable def naturalFreq (A C₀ : ℝ) : ℝ :=
  Real.sqrt (C₀ / A)

theorem naturalFreq_def (A C₀ : ℝ) :
    naturalFreq A C₀ = Real.sqrt (C₀ / A) :=
  rfl

@[simp, grind =]
theorem naturalFreq_apply (A C₀ : ℝ) :
    naturalFreq A C₀ = Real.sqrt (C₀ / A) :=
  rfl

/-- Dimensionless damping ratio `\zeta = B / (2 \sqrt{A C_0})` of a damped second-order system
with inertial coefficient `A`, damping coefficient `B`, and restoring coefficient `C₀`. -/
noncomputable def dampingRatio (A B C₀ : ℝ) : ℝ :=
  B / (2 * Real.sqrt (A * C₀))

theorem dampingRatio_def (A B C₀ : ℝ) :
    dampingRatio A B C₀ = B / (2 * Real.sqrt (A * C₀)) :=
  rfl

@[simp, grind =]
theorem dampingRatio_apply (A B C₀ : ℝ) :
    dampingRatio A B C₀ = B / (2 * Real.sqrt (A * C₀)) :=
  rfl

/-- Dimensionless rescaled trajectory `Y(\tau) = y(\tau / \omega_0) / y_0`. -/
noncomputable def rescaleTraj (ω₀ y₀ : ℝ) (y : ℝ → ℝ) (τ : ℝ) : ℝ :=
  y (τ / ω₀) / y₀

theorem rescaleTraj_def (ω₀ y₀ : ℝ) (y : ℝ → ℝ) (τ : ℝ) :
    rescaleTraj ω₀ y₀ y τ = y (τ / ω₀) / y₀ :=
  rfl

@[simp, grind =]
theorem rescaleTraj_apply (ω₀ y₀ : ℝ) (y : ℝ → ℝ) (τ : ℝ) :
    rescaleTraj ω₀ y₀ y τ = y (τ / ω₀) / y₀ :=
  rfl

/-- Dimensional trajectory `y(t) = y_0 Y(\omega_0 t)` reconstructed from a dimensionless
trajectory `Y`. -/
def unscaleTraj (ω₀ y₀ : ℝ) (Y : ℝ → ℝ) (t : ℝ) : ℝ :=
  y₀ * Y (ω₀ * t)

theorem unscaleTraj_def (ω₀ y₀ : ℝ) (Y : ℝ → ℝ) (t : ℝ) :
    unscaleTraj ω₀ y₀ Y t = y₀ * Y (ω₀ * t) :=
  rfl

@[simp, grind =]
theorem unscaleTraj_apply (ω₀ y₀ : ℝ) (Y : ℝ → ℝ) (t : ℝ) :
    unscaleTraj ω₀ y₀ Y t = y₀ * Y (ω₀ * t) :=
  rfl

/-- Dimensionless rescaled forcing function `s(\tau) = G(\tau / \omega_0) / (C_0 y_0)`. -/
noncomputable def rescaleForcing (C₀ ω₀ y₀ : ℝ) (G : ℝ → ℝ) (τ : ℝ) : ℝ :=
  G (τ / ω₀) / (C₀ * y₀)

theorem rescaleForcing_def (C₀ ω₀ y₀ : ℝ) (G : ℝ → ℝ) (τ : ℝ) :
    rescaleForcing C₀ ω₀ y₀ G τ = G (τ / ω₀) / (C₀ * y₀) :=
  rfl

@[simp, grind =]
theorem rescaleForcing_apply (C₀ ω₀ y₀ : ℝ) (G : ℝ → ℝ) (τ : ℝ) :
    rescaleForcing C₀ ω₀ y₀ G τ = G (τ / ω₀) / (C₀ * y₀) :=
  rfl

/-- Strict positivity of the natural angular frequency `\omega_0 = \sqrt{C_0 / A}` for `A > 0`
and `C_0 > 0`. -/
theorem naturalFreq_pos {A C₀ : ℝ} (hA : 0 < A) (hC : 0 < C₀) :
    0 < naturalFreq A C₀ :=
  Real.sqrt_pos.mpr (div_pos hC hA)

/-- Nonvanishing of the natural angular frequency `\omega_0 = \sqrt{C_0 / A}` for `A > 0`
and `C_0 > 0`. -/
theorem naturalFreq_ne_zero {A C₀ : ℝ} (hA : 0 < A) (hC : 0 < C₀) :
    naturalFreq A C₀ ≠ 0 :=
  (naturalFreq_pos hA hC).ne'

/-- Fundamental frequency identity `A \omega_0^2 = C_0` for `A > 0` and `C_0 > 0`. -/
theorem mul_naturalFreq_sq {A C₀ : ℝ} (hA : 0 < A) (hC : 0 < C₀) :
    A * naturalFreq A C₀ ^ 2 = C₀ := by
  rw [naturalFreq_apply, Real.sq_sqrt (div_nonneg hC.le hA.le), mul_div_cancel₀ _ hA.ne']

/-- Dimensionless damping identity `B \omega_0 / C_0 = 2 \zeta` for `A > 0` and `C_0 > 0`. -/
theorem damping_coeff_relation {A B C₀ : ℝ} (hA : 0 < A) (hC : 0 < C₀) :
    B * naturalFreq A C₀ / C₀ = 2 * dampingRatio A B C₀ := by
  rw [naturalFreq_apply, dampingRatio_apply, Real.sqrt_div hC.le, Real.sqrt_mul hA.le]
  have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  have hsC : Real.sqrt C₀ ≠ 0 := (Real.sqrt_pos.mpr hC).ne'
  have hsq : Real.sqrt C₀ ^ 2 = C₀ := Real.sq_sqrt hC.le
  field_simp [hsA, hsC]
  rw [hsq]

/-- `unscaleTraj` is left-inverse to `rescaleTraj` whenever `\omega_0 \ne 0` and `y_0 \ne 0`. -/
theorem unscaleTraj_rescaleTraj {ω₀ y₀ : ℝ} (hω : ω₀ ≠ 0) (hy₀ : y₀ ≠ 0) (y : ℝ → ℝ) :
    unscaleTraj ω₀ y₀ (rescaleTraj ω₀ y₀ y) = y := by
  ext t
  simp only [unscaleTraj_apply, rescaleTraj_apply, mul_div_cancel_left₀ t hω,
    mul_div_cancel₀ _ hy₀]

/-- `rescaleTraj` is left-inverse to `unscaleTraj` whenever `\omega_0 \ne 0` and `y_0 \ne 0`. -/
theorem rescaleTraj_unscaleTraj {ω₀ y₀ : ℝ} (hω : ω₀ ≠ 0) (hy₀ : y₀ ≠ 0) (Y : ℝ → ℝ) :
    rescaleTraj ω₀ y₀ (unscaleTraj ω₀ y₀ Y) = Y := by
  ext τ
  simp only [rescaleTraj_apply, unscaleTraj_apply, mul_div_cancel₀ τ hω,
    mul_div_cancel_left₀ _ hy₀]

/-- Chain-rule first derivative of `rescaleTraj ω₀ y₀ y` with respect to dimensionless time `τ`. -/
theorem hasDerivAt_rescaleTraj {ω₀ y₀ τ : ℝ} {y y' : ℝ → ℝ}
    (hy : HasDerivAt y (y' (τ / ω₀)) (τ / ω₀)) :
    HasDerivAt (rescaleTraj ω₀ y₀ y) (y' (τ / ω₀) / (y₀ * ω₀)) τ := by
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / ω₀) (1 / ω₀) τ := by
    simpa using (hasDerivAt_id τ).div_const ω₀
  have hcomp := (hy.comp τ hdiv).div_const y₀
  refine hcomp.congr_deriv ?_
  ring

/-- Chain-rule second derivative of `rescaleTraj ω₀ y₀ y` with respect to dimensionless time `τ`. -/
theorem hasDerivAt_rescaleTraj_deriv {ω₀ y₀ τ : ℝ} {y' y'' : ℝ → ℝ}
    (hy' : HasDerivAt y' (y'' (τ / ω₀)) (τ / ω₀)) :
    HasDerivAt (fun s ↦ y' (s / ω₀) / (y₀ * ω₀)) (y'' (τ / ω₀) / (y₀ * ω₀ ^ 2)) τ := by
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / ω₀) (1 / ω₀) τ := by
    simpa using (hasDerivAt_id τ).div_const ω₀
  have hcomp := ((hy'.comp τ hdiv).div_const (y₀ * ω₀))
  refine hcomp.congr_deriv ?_
  ring

/-- Chain-rule first derivative of `unscaleTraj ω₀ y₀ Y` with respect to physical time `t`. -/
theorem hasDerivAt_unscaleTraj {ω₀ y₀ t : ℝ} {Y Y' : ℝ → ℝ}
    (hY : HasDerivAt Y (Y' (ω₀ * t)) (ω₀ * t)) :
    HasDerivAt (unscaleTraj ω₀ y₀ Y) (y₀ * ω₀ * Y' (ω₀ * t)) t := by
  have hmul : HasDerivAt (fun s : ℝ ↦ ω₀ * s) ω₀ t := by
    simpa using (hasDerivAt_id t).const_mul ω₀
  have hcomp := (hY.comp t hmul).const_mul y₀
  refine hcomp.congr_deriv ?_
  ring

/-- Chain-rule second derivative of `unscaleTraj ω₀ y₀ Y` with respect to physical time `t`. -/
theorem hasDerivAt_unscaleTraj_deriv {ω₀ y₀ t : ℝ} {Y' Y'' : ℝ → ℝ}
    (hY' : HasDerivAt Y' (Y'' (ω₀ * t)) (ω₀ * t)) :
    HasDerivAt (fun s ↦ y₀ * ω₀ * Y' (ω₀ * s)) (y₀ * ω₀ ^ 2 * Y'' (ω₀ * t)) t := by
  have hmul : HasDerivAt (fun s : ℝ ↦ ω₀ * s) ω₀ t := by
    simpa using (hasDerivAt_id t).const_mul ω₀
  have hcomp := ((hY'.comp t hmul).const_mul (y₀ * ω₀))
  refine hcomp.congr_deriv ?_
  ring

/-- Dimensionless reduction equivalence theorem: for `A > 0`, `C_0 > 0`, and `y_0 \ne 0`, a
function `y : ℝ → ℝ` solves `A \ddot{y} + B \dot{y} + C_0 y = G(t)` if and only if its
rescaled trajectory `Y(\tau) = y(\tau / \omega_0) / y_0` solves
`Y''(\tau) + 2 \zeta Y'(\tau) + Y(\tau) = s(\tau)`. -/
theorem isSecondOrderLinearSol_iff_dimensionless {A B C₀ y₀ : ℝ}
    (hA : 0 < A) (hC : 0 < C₀) (hy₀ : y₀ ≠ 0) (G y : ℝ → ℝ) :
    IsSecondOrderLinearSol A B C₀ G y ↔
      IsDimensionlessOscillatorSol (dampingRatio A B C₀)
        (rescaleForcing C₀ (naturalFreq A C₀) y₀ G)
        (rescaleTraj (naturalFreq A C₀) y₀ y) := by
  set ω₀ := naturalFreq A C₀
  have hω : ω₀ ≠ 0 := naturalFreq_ne_zero hA hC
  have hωsq : A * ω₀ ^ 2 = C₀ := mul_naturalFreq_sq hA hC
  have hζ : B * ω₀ / C₀ = 2 * dampingRatio A B C₀ := damping_coeff_relation hA hC
  constructor
  · rintro ⟨y', y'', hy, hy', heq⟩
    refine ⟨fun τ ↦ y' (τ / ω₀) / (y₀ * ω₀), fun τ ↦ y'' (τ / ω₀) / (y₀ * ω₀ ^ 2),
      fun τ ↦ hasDerivAt_rescaleTraj (hy (τ / ω₀)),
      fun τ ↦ hasDerivAt_rescaleTraj_deriv (hy' (τ / ω₀)), fun τ ↦ ?_⟩
    simp only [rescaleTraj_apply, rescaleForcing_apply]
    have ht := heq (τ / ω₀)
    rw [← hζ, ← ht]
    have hCne : C₀ ≠ 0 := hC.ne'
    have h1 : y'' (τ / ω₀) / (y₀ * ω₀ ^ 2) = A * y'' (τ / ω₀) / (C₀ * y₀) := by
      rw [← hωsq]
      field_simp [hA.ne', hω, hy₀]
    have h2 : B * ω₀ / C₀ * (y' (τ / ω₀) / (y₀ * ω₀)) = B * y' (τ / ω₀) / (C₀ * y₀) := by
      field_simp [hCne, hω, hy₀]
    have h3 : y (τ / ω₀) / y₀ = C₀ * y (τ / ω₀) / (C₀ * y₀) := by
      field_simp [hCne, hy₀]
    rw [h1, h2, h3]
    ring
  · rintro ⟨Y', Y'', hY, hY', hdim⟩
    have hy_unscale : y = unscaleTraj ω₀ y₀ (rescaleTraj ω₀ y₀ y) :=
      (unscaleTraj_rescaleTraj hω hy₀ y).symm
    refine ⟨fun t ↦ y₀ * ω₀ * Y' (ω₀ * t), fun t ↦ y₀ * ω₀ ^ 2 * Y'' (ω₀ * t),
      fun t ↦ ?_, fun t ↦ hasDerivAt_unscaleTraj_deriv (hY' (ω₀ * t)), fun t ↦ ?_⟩
    · rw [hy_unscale]
      exact hasDerivAt_unscaleTraj (hY (ω₀ * t))
    · have hτ := hdim (ω₀ * t)
      simp only [rescaleTraj_apply, rescaleForcing_apply, mul_div_cancel_left₀ t hω] at hτ
      have hCne : C₀ ≠ 0 := hC.ne'
      have hmul := congrArg (fun z ↦ (C₀ * y₀) * z) hτ
      rw [mul_div_cancel₀ _ (mul_ne_zero hCne hy₀)] at hmul
      rw [← hmul, ← hζ]
      have h1 : A * (y₀ * ω₀ ^ 2 * Y'' (ω₀ * t)) = (C₀ * y₀) * Y'' (ω₀ * t) := by
        calc
          A * (y₀ * ω₀ ^ 2 * Y'' (ω₀ * t)) = (A * ω₀ ^ 2) * y₀ * Y'' (ω₀ * t) := by ring
          _ = (C₀ * y₀) * Y'' (ω₀ * t) := by rw [hωsq]
      have h2 : B * (y₀ * ω₀ * Y' (ω₀ * t)) =
          (C₀ * y₀) * (B * ω₀ / C₀ * Y' (ω₀ * t)) := by
        field_simp [hCne]
      have h3 : C₀ * y t = (C₀ * y₀) * (y t / y₀) := by
        field_simp [hy₀]
      rw [h1, h2, h3]
      ring

/-! ### Specializations to Mechanical, Electrical LRC, and Thermodynamic Systems -/

/-- Natural angular frequency `\omega_m = \sqrt{k / m}` of a mechanical harmonic oscillator. -/
noncomputable def mechFreq (m k : ℝ) : ℝ :=
  naturalFreq m k

theorem mechFreq_def (m k : ℝ) :
    mechFreq m k = naturalFreq m k :=
  rfl

@[simp, grind =]
theorem mechFreq_apply (m k : ℝ) :
    mechFreq m k = Real.sqrt (k / m) :=
  rfl

/-- Dimensionless mechanical damping parameter `\zeta_m = b / (2 \sqrt{m k})`. -/
noncomputable def mechDampingRatio (m b k : ℝ) : ℝ :=
  dampingRatio m b k

theorem mechDampingRatio_def (m b k : ℝ) :
    mechDampingRatio m b k = dampingRatio m b k :=
  rfl

@[simp, grind =]
theorem mechDampingRatio_apply (m b k : ℝ) :
    mechDampingRatio m b k = b / (2 * Real.sqrt (m * k)) :=
  rfl

/-- Dimensionless mechanical driving force `f(\tau) = F(\tau / \omega_m) / (k x_0)`. -/
noncomputable def mechDimlessForcing (m k x₀ : ℝ) (F : ℝ → ℝ) : ℝ → ℝ :=
  rescaleForcing k (mechFreq m k) x₀ F

theorem mechDimlessForcing_def (m k x₀ : ℝ) (F : ℝ → ℝ) :
    mechDimlessForcing m k x₀ F = rescaleForcing k (mechFreq m k) x₀ F :=
  rfl

@[simp, grind =]
theorem mechDimlessForcing_apply (m k x₀ : ℝ) (F : ℝ → ℝ) (τ : ℝ) :
    mechDimlessForcing m k x₀ F τ = F (τ / mechFreq m k) / (k * x₀) :=
  rfl

/-- Dimensionless reduction of the driven damped mechanical oscillator
`m \ddot{x} + b \dot{x} + k x = F(t)` to the normalized form
`X'' + 2 \zeta_m X' + X = f(\tau)`. -/
theorem mech_dimensionless_iff {m b k x₀ : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hx₀ : x₀ ≠ 0) (F x : ℝ → ℝ) :
    IsSecondOrderLinearSol m b k F x ↔
      IsDimensionlessOscillatorSol (mechDampingRatio m b k)
        (mechDimlessForcing m k x₀ F)
        (rescaleTraj (mechFreq m k) x₀ x) :=
  isSecondOrderLinearSol_iff_dimensionless hm hk hx₀ F x

/-- Natural angular frequency `\omega_e = 1 / \sqrt{L C}` of a series LRC circuit. -/
noncomputable def elecFreq (L C : ℝ) : ℝ :=
  1 / Real.sqrt (L * C)

theorem elecFreq_def (L C : ℝ) :
    elecFreq L C = 1 / Real.sqrt (L * C) :=
  rfl

@[simp, grind =]
theorem elecFreq_apply (L C : ℝ) :
    elecFreq L C = 1 / Real.sqrt (L * C) :=
  rfl

/-- Dimensionless electrical damping parameter `\zeta_e = (R_e / 2) \sqrt{C / L}`. -/
noncomputable def elecDampingRatio (L Rₑ C : ℝ) : ℝ :=
  (Rₑ / 2) * Real.sqrt (C / L)

theorem elecDampingRatio_def (L Rₑ C : ℝ) :
    elecDampingRatio L Rₑ C = (Rₑ / 2) * Real.sqrt (C / L) :=
  rfl

@[simp, grind =]
theorem elecDampingRatio_apply (L Rₑ C : ℝ) :
    elecDampingRatio L Rₑ C = (Rₑ / 2) * Real.sqrt (C / L) :=
  rfl

/-- Dimensionless electrical driving voltage `v(\tau) = C V(\tau / \omega_e) / q_0`. -/
noncomputable def elecDimlessForcing (L C q₀ : ℝ) (V : ℝ → ℝ) (τ : ℝ) : ℝ :=
  C * V (τ / elecFreq L C) / q₀

theorem elecDimlessForcing_def (L C q₀ : ℝ) (V : ℝ → ℝ) (τ : ℝ) :
    elecDimlessForcing L C q₀ V τ = C * V (τ / elecFreq L C) / q₀ :=
  rfl

@[simp, grind =]
theorem elecDimlessForcing_apply (L C q₀ : ℝ) (V : ℝ → ℝ) (τ : ℝ) :
    elecDimlessForcing L C q₀ V τ = C * V (τ / elecFreq L C) / q₀ :=
  rfl

/-- Identification `\omega_e = 1 / \sqrt{L C} = \sqrt{(1 / C) / L}` for `L > 0` and `C > 0`. -/
theorem elecFreq_eq_naturalFreq {L C : ℝ} (hL : 0 < L) (hC : 0 < C) :
    elecFreq L C = naturalFreq L (1 / C) := by
  rw [elecFreq_apply, naturalFreq_apply, Real.sqrt_mul hL.le,
    Real.sqrt_div (one_div_nonneg.mpr hC.le), Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hsL : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have hsC : Real.sqrt C ≠ 0 := (Real.sqrt_pos.mpr hC).ne'
  field_simp [hsL, hsC]

/-- Identification `\zeta_e = (R_e / 2) \sqrt{C / L} = R_e / (2 \sqrt{L (1 / C)})` for
`L > 0` and `C > 0`. -/
theorem elecDampingRatio_eq_dampingRatio {L Rₑ C : ℝ} (hL : 0 < L) (hC : 0 < C) :
    elecDampingRatio L Rₑ C = dampingRatio L Rₑ (1 / C) := by
  rw [elecDampingRatio_apply, dampingRatio_apply, Real.sqrt_div hC.le,
    Real.sqrt_mul hL.le, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hsL : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have hsC : Real.sqrt C ≠ 0 := (Real.sqrt_pos.mpr hC).ne'
  field_simp [hsL, hsC]

/-- Identification `v(\tau) = C V(\tau / \omega_e) / q_0 = V(\tau / \omega_e) / ((1 / C) q_0)`
for `C > 0` and `q_0 \ne 0`. -/
theorem elecDimlessForcing_eq_rescaleForcing {L C q₀ : ℝ}
    (hC : 0 < C) (hq₀ : q₀ ≠ 0) (V : ℝ → ℝ) :
    elecDimlessForcing L C q₀ V = rescaleForcing (1 / C) (elecFreq L C) q₀ V := by
  ext τ
  simp only [elecDimlessForcing_apply, rescaleForcing_apply]
  field_simp [hC.ne', hq₀]

/-- Dimensionless reduction of the driven series LRC circuit
`L \ddot{q} + R_e \dot{q} + (1 / C) q = V(t)` to the normalized form
`Q'' + 2 \zeta_e Q' + Q = v(\tau)`. -/
theorem elec_dimensionless_iff {L Rₑ C q₀ : ℝ}
    (hL : 0 < L) (hC : 0 < C) (hq₀ : q₀ ≠ 0) (V q : ℝ → ℝ) :
    IsSecondOrderLinearSol L Rₑ (1 / C) V q ↔
      IsDimensionlessOscillatorSol (elecDampingRatio L Rₑ C)
        (elecDimlessForcing L C q₀ V)
        (rescaleTraj (elecFreq L C) q₀ q) := by
  rw [elecFreq_eq_naturalFreq hL hC, elecDampingRatio_eq_dampingRatio hL hC,
    elecDimlessForcing_eq_rescaleForcing hC hq₀ V, elecFreq_eq_naturalFreq hL hC]
  exact isSecondOrderLinearSol_iff_dimensionless hL (one_div_pos.mpr hC) hq₀ V q

/-- Characteristic angular frequency `\omega_\phi = \sqrt{K / M}` of the open thermodynamic
transfer system. -/
noncomputable def thermoFreq (M K : ℝ) : ℝ :=
  naturalFreq M K

theorem thermoFreq_def (M K : ℝ) :
    thermoFreq M K = naturalFreq M K :=
  rfl

@[simp, grind =]
theorem thermoFreq_apply (M K : ℝ) :
    thermoFreq M K = Real.sqrt (K / M) :=
  rfl

/-- Dimensionless thermodynamic damping parameter `\zeta_\phi = R / (2 \sqrt{M K})`. -/
noncomputable def thermoDampingRatio (M R K : ℝ) : ℝ :=
  dampingRatio M R K

theorem thermoDampingRatio_def (M R K : ℝ) :
    thermoDampingRatio M R K = dampingRatio M R K :=
  rfl

@[simp, grind =]
theorem thermoDampingRatio_apply (M R K : ℝ) :
    thermoDampingRatio M R K = R / (2 * Real.sqrt (M * K)) :=
  rfl

/-- Dimensionless thermodynamic driving affinity
`\mathcal{A}_d(\tau_\phi) = \mathcal{A}(\tau_\phi / \omega_\phi) / (K \phi_c)`. -/
noncomputable def thermoDimlessAffinity (M K φc : ℝ) (A : ℝ → ℝ) : ℝ → ℝ :=
  rescaleForcing K (thermoFreq M K) φc A

theorem thermoDimlessAffinity_def (M K φc : ℝ) (A : ℝ → ℝ) :
    thermoDimlessAffinity M K φc A = rescaleForcing K (thermoFreq M K) φc A :=
  rfl

@[simp, grind =]
theorem thermoDimlessAffinity_apply (M K φc : ℝ) (A : ℝ → ℝ) (τ : ℝ) :
    thermoDimlessAffinity M K φc A τ = A (τ / thermoFreq M K) / (K * φc) :=
  rfl

/-- Dimensionless reduction of the generalized thermodynamic equation of motion
`M \ddot{\phi} + R \dot{\phi} + K \phi = \mathcal{A}(t)` to the normalized form
`\Phi'' + 2 \zeta_\phi \Phi' + \Phi = \mathcal{A}_d(\tau_\phi)`. -/
theorem thermo_dimensionless_iff {M R K φc : ℝ}
    (hM : 0 < M) (hK : 0 < K) (hφc : φc ≠ 0) (A φ : ℝ → ℝ) :
    IsSecondOrderLinearSol M R K A φ ↔
      IsDimensionlessOscillatorSol (thermoDampingRatio M R K)
        (thermoDimlessAffinity M K φc A)
        (rescaleTraj (thermoFreq M K) φc φ) :=
  isSecondOrderLinearSol_iff_dimensionless hM hK hφc A φ

/-! ### Universal Dynamical Equivalence & Solution-Space Isomorphism -/

/-- Common dimensionless dynamics of the mechanical, electrical LRC, and thermodynamic systems:
when `\zeta_m = \zeta_e = \zeta_\phi = \zeta` and
`f(\tau) = v(\tau) = \mathcal{A}_d(\tau) = s(\tau)`, all three systems reduce to the same
dimensionless oscillator equation `Y'' + 2 \zeta Y' + Y = s(\tau)`. -/
theorem three_systems_common_dimensionless_form
    {m b k x₀ L Rₑ C q₀ M R K φc ζ : ℝ} {F V A s x q φ : ℝ → ℝ}
    (hm : 0 < m) (hk : 0 < k) (hx₀ : x₀ ≠ 0)
    (hL : 0 < L) (hC : 0 < C) (hq₀ : q₀ ≠ 0)
    (hM : 0 < M) (hK : 0 < K) (hφc : φc ≠ 0)
    (hζm : mechDampingRatio m b k = ζ)
    (hζe : elecDampingRatio L Rₑ C = ζ)
    (hζt : thermoDampingRatio M R K = ζ)
    (hsm : mechDimlessForcing m k x₀ F = s)
    (hse : elecDimlessForcing L C q₀ V = s)
    (hst : thermoDimlessAffinity M K φc A = s) :
    (IsSecondOrderLinearSol m b k F x ↔
        IsDimensionlessOscillatorSol ζ s (rescaleTraj (mechFreq m k) x₀ x)) ∧
      (IsSecondOrderLinearSol L Rₑ (1 / C) V q ↔
        IsDimensionlessOscillatorSol ζ s (rescaleTraj (elecFreq L C) q₀ q)) ∧
      (IsSecondOrderLinearSol M R K A φ ↔
        IsDimensionlessOscillatorSol ζ s (rescaleTraj (thermoFreq M K) φc φ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← hζm, ← hsm]
    exact mech_dimensionless_iff hm hk hx₀ F x
  · rw [← hζe, ← hse]
    exact elec_dimensionless_iff hL hC hq₀ V q
  · rw [← hζt, ← hst]
    exact thermo_dimensionless_iff hM hK hφc A φ

/-- Direct solution-space bijection between any two positive-mass, positive-stiffness second-order
linear oscillators sharing the same damping ratio and dimensionless forcing function. -/
theorem isSecondOrderLinearSol_rescale_iff
    {A₁ B₁ C₁ y₁ A₂ B₂ C₂ y₂ : ℝ} {G₁ G₂ y : ℝ → ℝ}
    (hA₁ : 0 < A₁) (hC₁ : 0 < C₁) (hy₁ : y₁ ≠ 0)
    (hA₂ : 0 < A₂) (hC₂ : 0 < C₂) (hy₂ : y₂ ≠ 0)
    (hζ : dampingRatio A₁ B₁ C₁ = dampingRatio A₂ B₂ C₂)
    (hG : rescaleForcing C₁ (naturalFreq A₁ C₁) y₁ G₁ =
      rescaleForcing C₂ (naturalFreq A₂ C₂) y₂ G₂) :
    IsSecondOrderLinearSol A₁ B₁ C₁ G₁ y ↔
      IsSecondOrderLinearSol A₂ B₂ C₂ G₂
        (fun t ↦ (y₂ / y₁) * y ((naturalFreq A₂ C₂ / naturalFreq A₁ C₁) * t)) := by
  set ω₁ := naturalFreq A₁ C₁
  set ω₂ := naturalFreq A₂ C₂
  have hω₂ : ω₂ ≠ 0 := naturalFreq_ne_zero hA₂ hC₂
  have hfun : (fun t ↦ (y₂ / y₁) * y ((ω₂ / ω₁) * t)) =
      unscaleTraj ω₂ y₂ (rescaleTraj ω₁ y₁ y) := by
    ext t
    simp only [unscaleTraj_apply, rescaleTraj_apply, div_mul_eq_mul_div]
    ring
  rw [hfun, isSecondOrderLinearSol_iff_dimensionless hA₁ hC₁ hy₁ G₁ y,
    isSecondOrderLinearSol_iff_dimensionless hA₂ hC₂ hy₂ G₂,
    rescaleTraj_unscaleTraj hω₂ hy₂, hζ, hG]

/-- Direct cross-system trajectory scaling bijections among mechanical, electrical LRC, and
thermodynamic realizations of the same dimensionless oscillator: `x(t)` solves the mechanical
equation if and only if `q(t) = (q_0 / x_0) x((\omega_e / \omega_m) t)` solves the LRC circuit
equation, and if and only if `\phi(t) = (\phi_c / x_0) x((\omega_\phi / \omega_m) t)` solves
the thermodynamic equation. -/
theorem thermo_mech_elec_solution_equivalence
    {m b k x₀ L Rₑ C q₀ M R K φc ζ : ℝ} {F V A s x : ℝ → ℝ}
    (hm : 0 < m) (hk : 0 < k) (hx₀ : x₀ ≠ 0)
    (hL : 0 < L) (hC : 0 < C) (hq₀ : q₀ ≠ 0)
    (hM : 0 < M) (hK : 0 < K) (hφc : φc ≠ 0)
    (hζm : mechDampingRatio m b k = ζ)
    (hζe : elecDampingRatio L Rₑ C = ζ)
    (hζt : thermoDampingRatio M R K = ζ)
    (hsm : mechDimlessForcing m k x₀ F = s)
    (hse : elecDimlessForcing L C q₀ V = s)
    (hst : thermoDimlessAffinity M K φc A = s) :
    (IsSecondOrderLinearSol m b k F x ↔
        IsSecondOrderLinearSol L Rₑ (1 / C) V
          (fun t ↦ (q₀ / x₀) * x ((elecFreq L C / mechFreq m k) * t))) ∧
      (IsSecondOrderLinearSol m b k F x ↔
        IsSecondOrderLinearSol M R K A
          (fun t ↦ (φc / x₀) * x ((thermoFreq M K / mechFreq m k) * t))) := by
  refine ⟨?_, ?_⟩
  · have hωe := elecFreq_eq_naturalFreq hL hC
    rw [hωe]
    refine isSecondOrderLinearSol_rescale_iff hm hk hx₀ hL (one_div_pos.mpr hC) hq₀ ?_ ?_
    · rw [← elecDampingRatio_eq_dampingRatio hL hC, ← mechDampingRatio_def, hζm, hζe]
    · rw [← hωe, ← elecDimlessForcing_eq_rescaleForcing hC hq₀ V, ← mechFreq_def,
        ← mechDimlessForcing_def, hsm, hse]
  · refine isSecondOrderLinearSol_rescale_iff hm hk hx₀ hM hK hφc ?_ ?_
    · rw [← mechDampingRatio_def, ← thermoDampingRatio_def, hζm, hζt]
    · rw [← mechFreq_def, ← thermoFreq_def, ← mechDimlessForcing_def,
        ← thermoDimlessAffinity_def, hsm, hst]

/-- Scaling of the conservative Lagrangian and total energy in the nondissipative limit (`B = 0`):
under `Y = rescaleTraj \omega_0 y_0 y`, both `quadraticLagrangian A C_0 (y t) (y' t)` and
`conservativeEnergy A C_0 (y t) (y' t)` equal `(C_0 y_0^2)` times the unit-parameter
dimensionless Lagrangian and energy at `\tau = \omega_0 t`. -/
theorem conservative_lagrangian_scaling {A C₀ y₀ : ℝ}
    (hA : 0 < A) (hC : 0 < C₀) (hy₀ : y₀ ≠ 0)
    {y y' Y Y' : ℝ → ℝ}
    (hy : ∀ s, HasDerivAt y (y' s) s)
    (hY : ∀ s, HasDerivAt Y (Y' s) s)
    (hscale : Y = rescaleTraj (naturalFreq A C₀) y₀ y) (t : ℝ) :
    quadraticLagrangian A C₀ (y t) (y' t) =
        (C₀ * y₀ ^ 2) *
          quadraticLagrangian 1 1 (Y (naturalFreq A C₀ * t)) (Y' (naturalFreq A C₀ * t)) ∧
      conservativeEnergy A C₀ (y t) (y' t) =
        (C₀ * y₀ ^ 2) *
          conservativeEnergy 1 1 (Y (naturalFreq A C₀ * t)) (Y' (naturalFreq A C₀ * t)) := by
  set ω₀ := naturalFreq A C₀
  have hω : ω₀ ≠ 0 := naturalFreq_ne_zero hA hC
  have hωsq : A * ω₀ ^ 2 = C₀ := mul_naturalFreq_sq hA hC
  have hy_unscale : y = unscaleTraj ω₀ y₀ Y := by
    rw [hscale]
    exact (unscaleTraj_rescaleTraj hω hy₀ y).symm
  have hy_t : y t = y₀ * Y (ω₀ * t) := by
    rw [hy_unscale]
    rfl
  have hy'_t : y' t = y₀ * ω₀ * Y' (ω₀ * t) := by
    have hd1 := hy t
    have hd2 : HasDerivAt y (y₀ * ω₀ * Y' (ω₀ * t)) t := by
      rw [hy_unscale]
      exact hasDerivAt_unscaleTraj (hY (ω₀ * t))
    exact hd1.unique hd2
  simp only [quadraticLagrangian_apply, conservativeEnergy_apply, hy_t, hy'_t]
  refine ⟨?_, ?_⟩
  · calc
      (1 / 2 : ℝ) * A * (y₀ * ω₀ * Y' (ω₀ * t)) ^ 2 - (1 / 2 : ℝ) * C₀ * (y₀ * Y (ω₀ * t)) ^ 2
        = (1 / 2 : ℝ) * (A * ω₀ ^ 2) * y₀ ^ 2 * Y' (ω₀ * t) ^ 2 -
            (1 / 2 : ℝ) * C₀ * y₀ ^ 2 * Y (ω₀ * t) ^ 2 := by ring
      _ = (C₀ * y₀ ^ 2) *
            ((1 / 2 : ℝ) * 1 * Y' (ω₀ * t) ^ 2 - (1 / 2 : ℝ) * 1 * Y (ω₀ * t) ^ 2) := by
        rw [hωsq]
        ring
  · calc
      (1 / 2 : ℝ) * A * (y₀ * ω₀ * Y' (ω₀ * t)) ^ 2 + (1 / 2 : ℝ) * C₀ * (y₀ * Y (ω₀ * t)) ^ 2
        = (1 / 2 : ℝ) * (A * ω₀ ^ 2) * y₀ ^ 2 * Y' (ω₀ * t) ^ 2 +
            (1 / 2 : ℝ) * C₀ * y₀ ^ 2 * Y (ω₀ * t) ^ 2 := by ring
      _ = (C₀ * y₀ ^ 2) *
            ((1 / 2 : ℝ) * 1 * Y' (ω₀ * t) ^ 2 + (1 / 2 : ℝ) * 1 * Y (ω₀ * t) ^ 2) := by
        rw [hωsq]
        ring

/-- End-to-end derivation from the differential first law of thermodynamics to the dimensionless
oscillator equation: whenever a global trajectory `(φ, S, Seq, V, p, μ₁, μ₂)` with `φ'(t) ≠ 0`
satisfies the extended irreversible thermodynamics entropy expansion, linear pressure-volume
response, and Onsager particle-transfer relation with `α > 0`, `T > 0`, `Γ_V > 0`, `λ_V ≠ 0`,
`L_N > 0`, and `φ_c ≠ 0`, the rescaled transfer coordinate
`\Phi(\tau) = \phi(\tau / \omega_\phi) / \phi_c` solves the canonical dimensionless oscillator
equation `\Phi''(\tau) + 2 \zeta_\phi \Phi'(\tau) + \Phi(\tau) = \mathcal{A}_d(\tau)`. -/
theorem first_law_thermodynamic_dynamical_equivalence
    {α T ΓV lamV LN V₀ p₀ φc : ℝ}
    {φ φ' φ'' S Seq V V' p μ₁ μ₂ Udyn' dΔS' : ℝ → ℝ}
    (hα : 0 < α) (hT : 0 < T) (hΓ : 0 < ΓV) (hlam : lamV ≠ 0) (hLN : 0 < LN) (hφc : φc ≠ 0)
    (hφ'_ne : ∀ t, φ' t ≠ 0)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ' : ∀ t, HasDerivAt φ' (φ'' t) t)
    (hS_eit : ∀ τ, S τ = Seq τ - (α / 2) * (φ' τ) ^ 2)
    (hdΔS : ∀ t, HasDerivAt (fun τ ↦ Seq τ - S τ) (dΔS' t) t)
    (hV_mode : ∀ τ, V τ - V₀ = lamV * φ τ)
    (hV : ∀ t, HasDerivAt V (V' t) t)
    (hp_resp : ∀ t, p t - p₀ = -ΓV * (V t - V₀))
    (hN_ons : ∀ t, φ' t = LN * ((μ₁ t - μ₂ t) / T))
    (hUdyn : ∀ t, Udyn' t = T * dΔS' t + pvDynamicPower (p t - p₀) (V' t) +
      (μ₁ t - μ₂ t) * φ' t) :
    IsDimensionlessOscillatorSol
      (thermoDampingRatio (thermoInertia α T) (thermoResistance T LN) (thermoRestoring ΓV lamV))
      (thermoDimlessAffinity (thermoInertia α T) (thermoRestoring ΓV lamV) φc
        (fun t ↦ thermoAffinity (Udyn' t) (φ' t)))
      (rescaleTraj (thermoFreq (thermoInertia α T) (thermoRestoring ΓV lamV)) φc φ) := by
  have heom : IsSecondOrderLinearSol (thermoInertia α T) (thermoResistance T LN)
      (thermoRestoring ΓV lamV) (fun t ↦ thermoAffinity (Udyn' t) (φ' t)) φ :=
    ⟨φ', φ'', hφ, hφ', fun t ↦
      thermodynamic_equation_of_motion_from_first_law hT.ne' hLN.ne' (hφ'_ne t)
        (hφ t) (hφ' t) hS_eit (hdΔS t) hV_mode (hV t) (hp_resp t) (hN_ons t) (hUdyn t)⟩
  exact (thermo_dimensionless_iff (thermoInertia_pos hα hT) (thermoRestoring_pos hΓ hlam)
    hφc (fun t ↦ thermoAffinity (Udyn' t) (φ' t)) φ).mp heom

/-! ### Concrete Intended-Domain Non-Vacuity Witness & Source Erratum Counterexample -/

/-- Explicit intended-domain non-vacuity witness: taking `α = 2`, `T = 3`, `Γ_V = 4`, `λ_V = 1 / 2`,
and `L_N = 3 / 2` yields `M = 6 > 0`, `R = 2 > 0`, and `K = 1 > 0`. Along the damped oscillatory
trajectory `φ(t) = e^{-t} sin t` driven by `A(t) = -e^{-t} sin t - 10 e^{-t} cos t`, the
thermodynamic, mechanical `(m = 6, b = 2, k = 1)`, and electrical `(L = 6, R_e = 2, C = 1)`
equations of motion are simultaneously satisfied and reduce to the same dimensionless oscillator
with `\zeta = 1 / \sqrt{6}`. -/
theorem intended_domain_nonvacuity_witness :
    let α : ℝ := 2
    let T : ℝ := 3
    let ΓV : ℝ := 4
    let lamV : ℝ := 1 / 2
    let LN : ℝ := 3 / 2
    let M := thermoInertia α T
    let R := thermoResistance T LN
    let K := thermoRestoring ΓV lamV
    let φ : ℝ → ℝ := fun t ↦ Real.exp (-t) * Real.sin t
    let A : ℝ → ℝ := fun t ↦ -Real.exp (-t) * Real.sin t - 10 * Real.exp (-t) * Real.cos t
    let ζ : ℝ := 1 / Real.sqrt 6
    M = 6 ∧ R = 2 ∧ K = 1 ∧
      thermoDampingRatio M R K = ζ ∧
      mechDampingRatio 6 2 1 = ζ ∧
      elecDampingRatio 6 2 1 = ζ ∧
      IsSecondOrderLinearSol M R K A φ ∧
      IsSecondOrderLinearSol 6 2 1 A φ ∧
      IsSecondOrderLinearSol 6 2 (1 / 1) A φ ∧
      IsDimensionlessOscillatorSol ζ (thermoDimlessAffinity M K 1 A)
        (rescaleTraj (thermoFreq M K) 1 φ) := by
  dsimp only
  have hM : thermoInertia 2 3 = 6 := by
    simp only [thermoInertia_apply]
    norm_num
  have hR : thermoResistance 3 (3 / 2) = 2 := by
    simp only [thermoResistance_apply]
    norm_num
  have hK : thermoRestoring 4 (1 / 2) = 1 := by
    simp only [thermoRestoring_apply]
    norm_num
  have hζ : dampingRatio 6 2 1 = 1 / Real.sqrt 6 := by
    simp only [dampingRatio_apply]
    have h6 : (6 : ℝ) * 1 = 6 := mul_one 6
    rw [h6]
    field_simp
  have hζ_elec : elecDampingRatio 6 2 1 = 1 / Real.sqrt 6 := by
    rw [elecDampingRatio_eq_dampingRatio (by norm_num) (by norm_num), one_div_one, hζ]
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-t) * Real.sin t
  let φ' : ℝ → ℝ := fun t ↦ Real.exp (-t) * (Real.cos t - Real.sin t)
  let φ'' : ℝ → ℝ := fun t ↦ -2 * Real.exp (-t) * Real.cos t
  have hφ : ∀ t, HasDerivAt φ (φ' t) t := by
    intro t
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have hmul := hexp.mul (Real.hasDerivAt_sin t)
    refine hmul.congr_deriv ?_
    dsimp only [φ']
    ring
  have hφ' : ∀ t, HasDerivAt φ' (φ'' t) t := by
    intro t
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have hdiff : HasDerivAt (fun s : ℝ ↦ Real.cos s - Real.sin s) (-Real.sin t - Real.cos t) t :=
      (Real.hasDerivAt_cos t).sub (Real.hasDerivAt_sin t)
    have hmul := hexp.mul hdiff
    refine hmul.congr_deriv ?_
    dsimp only [φ'']
    ring
  have hsol : IsSecondOrderLinearSol 6 2 1
      (fun t ↦ -Real.exp (-t) * Real.sin t - 10 * Real.exp (-t) * Real.cos t) φ := by
    refine ⟨φ', φ'', hφ, hφ', fun t ↦ ?_⟩
    dsimp only [φ, φ', φ'']
    ring
  have hsol_mrk : IsSecondOrderLinearSol (thermoInertia 2 3) (thermoResistance 3 (3 / 2))
      (thermoRestoring 4 (1 / 2))
      (fun t ↦ -Real.exp (-t) * Real.sin t - 10 * Real.exp (-t) * Real.cos t) φ := by
    rw [hM, hR, hK]
    exact hsol
  have hsol_elec : IsSecondOrderLinearSol 6 2 (1 / 1)
      (fun t ↦ -Real.exp (-t) * Real.sin t - 10 * Real.exp (-t) * Real.cos t) φ := by
    rw [one_div_one]
    exact hsol
  have hdim : IsDimensionlessOscillatorSol (1 / Real.sqrt 6)
      (thermoDimlessAffinity (thermoInertia 2 3) (thermoRestoring 4 (1 / 2)) 1
        (fun t ↦ -Real.exp (-t) * Real.sin t - 10 * Real.exp (-t) * Real.cos t))
      (rescaleTraj (thermoFreq (thermoInertia 2 3) (thermoRestoring 4 (1 / 2))) 1 φ) := by
    have h1 := (thermo_dimensionless_iff (by rw [hM]; norm_num) (by rw [hK]; norm_num) one_ne_zero
      (fun t ↦ -Real.exp (-t) * Real.sin t - 10 * Real.exp (-t) * Real.cos t) φ).mp hsol_mrk
    have hζt : thermoDampingRatio (thermoInertia 2 3) (thermoResistance 3 (3 / 2))
        (thermoRestoring 4 (1 / 2)) = 1 / Real.sqrt 6 := by
      rw [thermoDampingRatio_def, hM, hR, hK, hζ]
    rwa [hζt] at h1
  exact ⟨hM, hR, hK, by rw [thermoDampingRatio_def, hM, hR, hK, hζ],
    by rw [mechDampingRatio_def, hζ], hζ_elec, hsol_mrk, hsol, hsol_elec, hdim⟩

/-- Concrete counterexample showing that for `S_{\mathrm{eq}}(t) = 0`, `\phi(t) = t^2 / 2`, and
`S(t) = S_{\mathrm{eq}}(t) - (\alpha / 2) \dot{\phi}(t)^2` with `\alpha = 1 > 0` and `T = 1 > 0`,
at `t = 1` we have `T \dot{S}(1) = -1` whereas `M \ddot{\phi}(1) \dot{\phi}(1) = 1`, while the
entropy-deficit power relation `T (\dot{S}_{\mathrm{eq}}(1) - \dot{S}(1)) = 1` holds. -/
theorem erratum_entropy_dynamic_power_sign_counterexample :
    let α : ℝ := 1
    let T : ℝ := 1
    let Seq : ℝ → ℝ := fun _ ↦ 0
    let φ : ℝ → ℝ := fun t ↦ t ^ 2 / 2
    let S : ℝ → ℝ := fun t ↦ Seq t - (α / 2) * (deriv φ t) ^ 2
    0 < α ∧ 0 < T ∧
      T * deriv S 1 = -1 ∧
      thermoInertia α T * deriv φ 1 * deriv (deriv φ) 1 = 1 ∧
      T * deriv S 1 ≠ thermoInertia α T * deriv (deriv φ) 1 * deriv φ 1 ∧
      T * (deriv Seq 1 - deriv S 1) = 1 := by
  dsimp only
  let Seq : ℝ → ℝ := fun _ ↦ 0
  let φ : ℝ → ℝ := fun t ↦ t ^ 2 / 2
  let S : ℝ → ℝ := fun t ↦ Seq t - ((1 : ℝ) / 2) * (deriv φ t) ^ 2
  have hφ : ∀ t, HasDerivAt φ t t := by
    intro t
    have hmul : HasDerivAt (fun s : ℝ ↦ s * s / 2) ((1 * t + t * 1) / 2) t :=
      ((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2
    have hfun : (fun s : ℝ ↦ s * s / 2) = φ := by
      ext s
      dsimp only [φ]
      ring
    rw [hfun] at hmul
    refine hmul.congr_deriv ?_
    ring
  have hderiv_φ : deriv φ = fun t : ℝ ↦ t :=
    funext fun t ↦ (hφ t).deriv
  have hderiv2_φ : deriv (deriv φ) 1 = 1 := by
    rw [hderiv_φ]
    exact (hasDerivAt_id (1 : ℝ)).deriv
  have hS_eq : S = fun t : ℝ ↦ -((1 : ℝ) / 2) * (t * t) := by
    ext t
    dsimp only [S, Seq]
    rw [hderiv_φ]
    ring
  have hS_deriv : HasDerivAt S (-1) 1 := by
    rw [hS_eq]
    have hmul : HasDerivAt (fun s : ℝ ↦ -((1 : ℝ) / 2) * (s * s))
        (-((1 : ℝ) / 2) * ((1 : ℝ) * 1 + 1 * 1)) 1 :=
      ((hasDerivAt_id (1 : ℝ)).mul (hasDerivAt_id (1 : ℝ))).const_mul (-((1 : ℝ) / 2))
    refine hmul.congr_deriv ?_
    norm_num
  have hSeq_deriv : deriv Seq 1 = 0 :=
    (hasDerivAt_const (1 : ℝ) (0 : ℝ)).deriv
  have hS1 : deriv S 1 = -1 := hS_deriv.deriv
  have hφ1 : deriv φ 1 = 1 := by rw [hderiv_φ]
  have hM1 : thermoInertia 1 1 = 1 := by
    simp only [thermoInertia_apply]
    norm_num
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [hS1]
    norm_num
  · rw [hM1, hφ1, hderiv2_φ]
    norm_num
  · rw [hS1, hM1, hφ1, hderiv2_φ]
    norm_num
  · rw [hSeq_deriv, hS1]
    norm_num

end Papers.arxiv_2609_07810
