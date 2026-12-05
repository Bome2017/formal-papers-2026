module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaobo Jing, Leiyi Dong, Jia Zhao,
   "High-Order Variable-Scaled Energetic Variational Neural Networks for Phase-Field Gradient
   Flows", arXiv:2609.25489, https://arxiv.org/abs/2609.25489. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2609_25489.MinimizingMovements

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Adaptive Time Stepping and Numerical Test-Problem Specifications

This module formalizes Section 3.3 (*Adaptive time stepping*, ,
) and Section 4.1 (*Test problems*, ,
) of `arXiv:2609.25489` (*High-Order Variable-Scaled Energetic
Variational Neural Networks for Phase-Field Gradient Flows* by Xiaobo Jing, Leiyi Dong, and
Jia Zhao).

Specifically, it formalizes:
- The relative-change activity indicator $e_{n+1} = \|\phi^{n+1} - \phi^n\| / \|\phi^{n+1}\|$
  (`relativeChangeIndicator`), acceptance predicate `acceptAdaptiveStep`, adaptive time-step
  update $\tau_{\mathrm{ada}} = \rho \sqrt{\mathrm{tol} / \max(e_{n+1}, \delta_e)} \, \tau_n$
  (`adaptiveNextStep`), and clamped update `clampedAdaptiveNextStep`.
- Positivity, equilibrium invariance at $e_{n+1} = \rho^2 \mathrm{tol}$, strict step-size growth
  below equilibrium, strict shrinkage above equilibrium, interval invariance of the clamped step,
  and energy dissipation along adaptive steps (`adaptiveStep_energy_monotone`).
- Complete mathematical specifications of the 1D and 2D Allen–Cahn and Cahn–Hilliard test
  problems (energies, chemical potentials, strong-form PDE residuals, initial conditions,
  Dirichlet boundary compatibility, zero-mass property, and geometric bounds for star-shaped and
  multi-circle interfaces).

## Main declarations

- **Adaptive time-stepping controller**:
  `relativeChangeIndicator`, `acceptAdaptiveStep`, `adaptiveNextStep`, `clampedAdaptiveNextStep`,
  `adaptiveNextStep_pos`, `adaptiveNextStep_eq_self_of_equilibrium`,
  `adaptiveNextStep_gt_of_lt_equilibrium`, `adaptiveNextStep_lt_of_gt_equilibrium`,
  `clampedAdaptiveNextStep_mem_Icc`, `adaptiveStep_energy_monotone`.
- **1D and 2D Allen–Cahn & Cahn–Hilliard test-problem specifications**:
  `ac1dEnergy`, `ac1dInit`, `IsAc1dSolution`, `ac1dInit_neg_one`, `ac1dInit_one`,
  `ac2dEnergyDensity`, `ac2dEnergy`, `ac2dPdeResidual`, `starRadius`, `centerRadius2D`,
  `centerAngle2D`, `starInit2D`, `starRadius_periodic`, `starInit2D_abs_lt_one`,
  `circlePhaseField`, `multiCircleMaxInit`, `multiCircleMaxInit_abs_lt_one`,
  `circle_boundary_margin`, `ch1dChemPot`, `ch1dPdeResidual`, `ch1dInit`,
  `ch1dInit_integral_zero`, `ch2dChemPot`, `ch2dPdeResidual`.

## Source correspondence

From `arXiv:2609.25489`:

- , :
  `relativeChangeIndicator`, `acceptAdaptiveStep`, `adaptiveNextStep`, `clampedAdaptiveNextStep`,
  `adaptiveNextStep_pos`, `adaptiveNextStep_eq_self_of_equilibrium`,
  `adaptiveNextStep_gt_of_lt_equilibrium`, `adaptiveNextStep_lt_of_gt_equilibrium`,
  `clampedAdaptiveNextStep_mem_Icc`, `adaptiveStep_energy_monotone`.
- , :
  `ac1dEnergy`, `ac1dInit`, `IsAc1dSolution`, `ac1dInit_neg_one`, `ac1dInit_one`,
  `ac2dEnergyDensity`, `ac2dEnergy`, `ac2dPdeResidual`, `starRadius`, `centerRadius2D`,
  `centerAngle2D`, `starInit2D`, `starRadius_periodic`, `starInit2D_abs_lt_one`,
  `circlePhaseField`, `multiCircleMaxInit`, `multiCircleMaxInit_abs_lt_one`,
  `circle_boundary_margin`, `ch1dChemPot`, `ch1dPdeResidual`, `ch1dInit`,
  `ch1dInit_integral_zero`, `ch2dChemPot`, `ch2dPdeResidual`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25489

open MeasureTheory Set

/-! ### Adaptive Time-Stepping Controller -/

section AdaptiveTimeStepping

/-- Relative-change activity indicator `e_{n+1} = ‖φ_next - φ_prev‖ / ‖φ_next‖`. -/
noncomputable def relativeChangeIndicator {X : Type*} [SeminormedAddCommGroup X]
    (φ_prev φ_next : X) : ℝ :=
  ‖φ_next - φ_prev‖ / ‖φ_next‖

/-- The relative-change indicator is always nonnegative. -/
lemma relativeChangeIndicator_nonneg {X : Type*} [SeminormedAddCommGroup X] (φ_prev φ_next : X) :
    0 ≤ relativeChangeIndicator φ_prev φ_next := by
  unfold relativeChangeIndicator
  positivity

/-- The relative-change indicator vanishes when `φ_next = φ_prev`. -/
@[simp]
lemma relativeChangeIndicator_self {X : Type*} [SeminormedAddCommGroup X] (φ : X) :
    relativeChangeIndicator φ φ = 0 := by
  simp [relativeChangeIndicator]

/-- Acceptance predicate for an adaptive step: accepted when `e < tol` or when the step size has
already reached the prescribed floor `τ_n ≤ τ_min`. -/
def acceptAdaptiveStep (e tol τ_n τ_min : ℝ) : Prop :=
  e < tol ∨ τ_n ≤ τ_min

/-- Characterization of adaptive step rejection: rejected iff `tol ≤ e` and `τ_min < τ_n`. -/
lemma not_acceptAdaptiveStep_iff (e tol τ_n τ_min : ℝ) :
    ¬ acceptAdaptiveStep e tol τ_n τ_min ↔ tol ≤ e ∧ τ_min < τ_n := by
  unfold acceptAdaptiveStep
  push Not
  rfl

/-- Adaptive time-step update formula `τ_ada = ρ * √(tol / max e δ_e) * τ_n`. -/
noncomputable def adaptiveNextStep (ρ tol δ_e e τ_n : ℝ) : ℝ :=
  ρ * Real.sqrt (tol / max e δ_e) * τ_n

/-- Adaptive time-step update clamped to the admissible step interval `[τ_min, τ_max]`. -/
noncomputable def clampedAdaptiveNextStep (ρ tol δ_e e τ_n τ_min τ_max : ℝ) : ℝ :=
  min τ_max (max τ_min (adaptiveNextStep ρ tol δ_e e τ_n))

/-- Positivity of `adaptiveNextStep` when `ρ`, `tol`, `δ_e`, and `τ_n` are positive. -/
theorem adaptiveNextStep_pos {ρ tol δ_e e τ_n : ℝ}
    (hρ : 0 < ρ) (htol : 0 < tol) (hδ : 0 < δ_e) (hτ : 0 < τ_n) :
    0 < adaptiveNextStep ρ tol δ_e e τ_n := by
  unfold adaptiveNextStep
  have hmax : 0 < max e δ_e := lt_of_lt_of_le hδ (le_max_right e δ_e)
  have hsqrt : 0 < Real.sqrt (tol / max e δ_e) := Real.sqrt_pos.mpr (div_pos htol hmax)
  positivity

/-- Equilibrium of the adaptive controller: at `e = ρ^2 * tol` (with `δ_e ≤ ρ^2 * tol`), the step
size is unchanged (`adaptiveNextStep ρ tol δ_e e τ_n = τ_n`). -/
theorem adaptiveNextStep_eq_self_of_equilibrium {ρ tol δ_e e τ_n : ℝ}
    (hρ : 0 < ρ) (htol : 0 < tol) (hδ : δ_e ≤ ρ ^ 2 * tol) (he : e = ρ ^ 2 * tol) :
    adaptiveNextStep ρ tol δ_e e τ_n = τ_n := by
  unfold adaptiveNextStep
  have hmax : max e δ_e = ρ ^ 2 * tol := by
    rw [he]
    exact max_eq_left hδ
  rw [hmax]
  have hdiv : tol / (ρ ^ 2 * tol) = (1 / ρ) ^ 2 := by
    field_simp [htol.ne', hρ.ne']
  rw [hdiv, Real.sqrt_sq (one_div_nonneg.mpr hρ.le)]
  field_simp [hρ.ne']

/-- Step-size growth below equilibrium: if `δ_e ≤ e < ρ^2 * tol` with `0 < ρ`, `0 < δ_e`, and
`0 < τ_n`, then `τ_n < adaptiveNextStep ρ tol δ_e e τ_n`. -/
theorem adaptiveNextStep_gt_of_lt_equilibrium {ρ tol δ_e e τ_n : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ_e) (hτ : 0 < τ_n)
    (hδe : δ_e ≤ e) (he : e < ρ ^ 2 * tol) :
    τ_n < adaptiveNextStep ρ tol δ_e e τ_n := by
  unfold adaptiveNextStep
  have he_pos : 0 < e := lt_of_lt_of_le hδ hδe
  have hmax : max e δ_e = e := max_eq_left hδe
  rw [hmax]
  have h1 : (1 / ρ) ^ 2 < tol / e := by
    rw [div_pow, one_pow, div_lt_div_iff₀ (sq_pos_of_pos hρ) he_pos]
    simpa [mul_comm] using he
  have hsqrt : 1 / ρ < Real.sqrt (tol / e) := by
    rw [← Real.sqrt_sq (one_div_nonneg.mpr hρ.le)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
  have hfac : 1 < ρ * Real.sqrt (tol / e) := by
    have := mul_lt_mul_of_pos_left hsqrt hρ
    rwa [mul_one_div_cancel hρ.ne'] at this
  nlinarith

/-- Step-size shrinkage above equilibrium: if `ρ^2 * tol < e` with `0 < ρ`, `0 < tol`, and
`0 < τ_n`, then `adaptiveNextStep ρ tol δ_e e τ_n < τ_n`. -/
theorem adaptiveNextStep_lt_of_gt_equilibrium {ρ tol δ_e e τ_n : ℝ}
    (hρ : 0 < ρ) (htol : 0 < tol) (hτ : 0 < τ_n) (he : ρ ^ 2 * tol < e) :
    adaptiveNextStep ρ tol δ_e e τ_n < τ_n := by
  unfold adaptiveNextStep
  have he_pos : 0 < e := lt_trans (mul_pos (sq_pos_of_pos hρ) htol) he
  have hmax_ge : e ≤ max e δ_e := le_max_left e δ_e
  have hmax_pos : 0 < max e δ_e := lt_of_lt_of_le he_pos hmax_ge
  have hdiv : tol / max e δ_e < (1 / ρ) ^ 2 := by
    calc
      tol / max e δ_e ≤ tol / e := div_le_div_of_nonneg_left htol.le he_pos hmax_ge
      _ < (1 / ρ) ^ 2 := by
        rw [div_pow, one_pow, div_lt_div_iff₀ he_pos (sq_pos_of_pos hρ)]
        simpa [mul_comm] using he
  have hsqrt : Real.sqrt (tol / max e δ_e) < 1 / ρ := by
    rw [← Real.sqrt_sq (one_div_nonneg.mpr hρ.le)]
    exact Real.sqrt_lt_sqrt (div_nonneg htol.le hmax_pos.le) hdiv
  have hfac : ρ * Real.sqrt (tol / max e δ_e) < 1 := by
    have := mul_lt_mul_of_pos_left hsqrt hρ
    rwa [mul_one_div_cancel hρ.ne'] at this
  nlinarith

/-- Clamped adaptive step lies in `[τ_min, τ_max]` whenever `τ_min ≤ τ_max`. -/
theorem clampedAdaptiveNextStep_mem_Icc {ρ tol δ_e e τ_n τ_min τ_max : ℝ}
    (hbounds : τ_min ≤ τ_max) :
    clampedAdaptiveNextStep ρ tol δ_e e τ_n τ_min τ_max ∈ Icc τ_min τ_max := by
  unfold clampedAdaptiveNextStep
  exact ⟨le_min hbounds (le_max_left _ _), min_le_left _ _⟩

/-- Any minimizing-movements step taken with the clamped adaptive step size `τ_next` preserves
energy monotonicity `E(φ_next) ≤ E(φ_prev)` whenever `0 < τ_min ≤ τ_max`. -/
theorem adaptiveStep_energy_monotone {X : Type*} [SeminormedAddCommGroup X] {E : X → ℝ}
    {ρ tol δ_e e τ_n τ_min τ_max : ℝ} (hτ_min : 0 < τ_min) (hbounds : τ_min ≤ τ_max)
    {φ_prev φ_next : X}
    (hmin : IsMinMoveStep E (clampedAdaptiveNextStep ρ tol δ_e e τ_n τ_min τ_max) φ_prev φ_next) :
    E φ_next ≤ E φ_prev := by
  have hmem := clampedAdaptiveNextStep_mem_Icc (ρ := ρ) (tol := tol) (δ_e := δ_e) (e := e)
    (τ_n := τ_n) hbounds
  exact energy_monotone (lt_of_lt_of_le hτ_min hmem.1) hmin

end AdaptiveTimeStepping

/-! ### Test Problems and Initial-Condition Specifications -/

section TestProblems

/-- Free energy functional `E(φ) = ∫_{-1}^1 ((0.001 / 2) (∂_x φ)^2 + (5 / 4) (φ^2 - 1)^2) dx` for
the 1D Allen–Cahn test problem. -/
noncomputable def ac1dEnergy (φ : ℝ → ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, ((0.001 : ℝ) / 2 * (deriv φ x) ^ 2 + (5 / 4 : ℝ) * (φ x ^ 2 - 1) ^ 2)

/-- Initial condition `φ(x, 0) = x^2 cos(π x)` for the 1D Allen–Cahn test problem on `[-1, 1]`. -/
noncomputable def ac1dInit (x : ℝ) : ℝ :=
  x ^ 2 * Real.cos (Real.pi * x)

/-- Strong-form PDE, Dirichlet boundary conditions `φ(±1, t) = -1`, and initial condition on
`[-1, 1] × [0, 1]` for the 1D Allen–Cahn test problem. -/
noncomputable def IsAc1dSolution (φ : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    deriv (fun s ↦ φ x s) t - 0.001 * iteratedDeriv 2 (fun y ↦ φ y t) x +
      5 * (φ x t) ^ 3 - 5 * φ x t = 0) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, φ (-1) t = -1 ∧ φ 1 t = -1) ∧
  (∀ x ∈ Icc (-1 : ℝ) 1, φ x 0 = ac1dInit x)

/-- Compatibility of `ac1dInit` with the left Dirichlet boundary condition `φ(-1, 0) = -1`. -/
theorem ac1dInit_neg_one : ac1dInit (-1) = -1 := by
  simp [ac1dInit]

/-- Compatibility of `ac1dInit` with the right Dirichlet boundary condition `φ(1, 0) = -1`. -/
theorem ac1dInit_one : ac1dInit 1 = -1 := by
  simp [ac1dInit]

/-- Ginzburg–Landau free energy density `(ε^2 / 2) |∇φ|^2 + (1 / 4) (φ^2 - 1)^2` in 2D. -/
noncomputable def ac2dEnergyDensity (ε : ℝ) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (ε ^ 2 / 2) *
    (deriv (fun x ↦ φ (x, p.2)) p.1 ^ 2 + deriv (fun y ↦ φ (p.1, y)) p.2 ^ 2) +
    (1 / 4 : ℝ) * (φ p ^ 2 - 1) ^ 2

/-- Ginzburg–Landau free energy on `[0, 2π)^2` for the 2D Allen–Cahn and Cahn–Hilliard problems. -/
noncomputable def ac2dEnergy (ε : ℝ) (φ : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), ac2dEnergyDensity ε φ (x, y)

/-- Strong-form PDE residual `∂_t φ - λ (ε^2 Δφ - φ^3 + φ)` for the 2D Allen–Cahn equation. -/
noncomputable def ac2dPdeResidual (ε lam : ℝ) (φ : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun s ↦ φ s p) t -
    lam * (ε ^ 2 *
      (iteratedDeriv 2 (fun x ↦ φ t (x, p.2)) p.1 +
        iteratedDeriv 2 (fun y ↦ φ t (p.1, y)) p.2) -
      (φ t p) ^ 3 + φ t p)

/-- Six-pointed star radius profile `R(ϑ) = R₀ + A cos(6 ϑ)`. -/
noncomputable def starRadius (R₀ A ϑ : ℝ) : ℝ :=
  R₀ + A * Real.cos (6 * ϑ)

/-- Euclidean distance `r = √((x - π)^2 + (y - π)^2)` from the domain center `(π, π)`. -/
noncomputable def centerRadius2D (x y : ℝ) : ℝ :=
  Real.sqrt ((x - Real.pi) ^ 2 + (y - Real.pi) ^ 2)

/-- Polar angle `ϑ` of `(x, y)` relative to the domain center `(π, π)`. -/
noncomputable def centerAngle2D (x y : ℝ) : ℝ :=
  Complex.arg ((x - Real.pi : ℝ) + (y - Real.pi : ℝ) * Complex.I)

/-- Star-shaped phase-field initial condition `φ₀(x, y) = tanh((R(ϑ) - r) / (ε √2))`. -/
noncomputable def starInit2D (R₀ A ε x y : ℝ) : ℝ :=
  Real.tanh ((starRadius R₀ A (centerAngle2D x y) - centerRadius2D x y) / (ε * Real.sqrt 2))

/-- Six-fold rotational periodicity `R(ϑ + π / 3) = R(ϑ)` of the star radius profile. -/
theorem starRadius_periodic (R₀ A ϑ : ℝ) :
    starRadius R₀ A (ϑ + Real.pi / 3) = starRadius R₀ A ϑ := by
  unfold starRadius
  have harg : 6 * (ϑ + Real.pi / 3) = 6 * ϑ + 2 * Real.pi := by ring
  rw [harg, Real.cos_add_two_pi]

/-- Boundedness `|starInit2D R₀ A ε x y| < 1` of the star-shaped phase-field profile. -/
theorem starInit2D_abs_lt_one (R₀ A ε x y : ℝ) :
    |starInit2D R₀ A ε x y| < 1 := by
  unfold starInit2D
  exact abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩

/-- Single-circle phase-field profile `q_i(x, y) = tanh((R_i - r_i(x, y)) / (ε √2))`. -/
noncomputable def circlePhaseField (x_i y_i R_i ε x y : ℝ) : ℝ :=
  Real.tanh ((R_i - Real.sqrt ((x - x_i) ^ 2 + (y - y_i) ^ 2)) / (ε * Real.sqrt 2))

/-- Boundedness `|circlePhaseField x_i y_i R_i ε x y| < 1`. -/
lemma circlePhaseField_abs_lt_one (x_i y_i R_i ε x y : ℝ) :
    |circlePhaseField x_i y_i R_i ε x y| < 1 := by
  unfold circlePhaseField
  exact abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩

/-- Pointwise maximum `φ₀(x, y) = max_{1 ≤ i ≤ N_c} q_i(x, y)` of `N_c` circular phase fields. -/
noncomputable def multiCircleMaxInit {N_c : ℕ} (hN : 0 < N_c)
    (centers : Fin N_c → ℝ × ℝ) (radii : Fin N_c → ℝ) (ε x y : ℝ) : ℝ :=
  Finset.sup' Finset.univ ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    (fun i ↦ circlePhaseField (centers i).1 (centers i).2 (radii i) ε x y)

/-- Boundedness `|multiCircleMaxInit ...| < 1` of the multi-circle maximum initial profile. -/
theorem multiCircleMaxInit_abs_lt_one {N_c : ℕ} (hN : 0 < N_c)
    (centers : Fin N_c → ℝ × ℝ) (radii : Fin N_c → ℝ) (ε x y : ℝ) :
    |multiCircleMaxInit hN centers radii ε x y| < 1 := by
  unfold multiCircleMaxInit
  set f : Fin N_c → ℝ := fun i ↦ circlePhaseField (centers i).1 (centers i).2 (radii i) ε x y
  have hne : (Finset.univ : Finset (Fin N_c)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  refine abs_lt.mpr ⟨?_, ?_⟩
  · exact lt_of_lt_of_le (abs_lt.mp (circlePhaseField_abs_lt_one _ _ _ _ _ _)).1
      (Finset.le_sup' f (Finset.mem_univ ⟨0, hN⟩))
  · exact (Finset.sup'_lt_iff hne).mpr fun i _ ↦
      (abs_lt.mp (circlePhaseField_abs_lt_one _ _ _ _ _ _)).2

/-- Boundary clearance guarantee on `[0, 2π]`: if `c ∈ [π/2, 3π/2]` and `R ≤ 0.8`, then the disk
interval `[c - R, c + R]` maintains at least margin `π/2 - 0.8` from both endpoints `0` and `2π`. -/
theorem circle_boundary_margin {c R : ℝ}
    (hc : c ∈ Icc (Real.pi / 2) (3 * Real.pi / 2)) (hR : R ≤ 0.8) :
    Real.pi / 2 - 0.8 ≤ c - R ∧ c + R ≤ 2 * Real.pi - (Real.pi / 2 - 0.8) := by
  constructor <;> linarith [hc.1, hc.2]

/-- Chemical potential `μ = -ε^2 ∂_{xx} φ + φ^3 - φ` for the 1D Cahn–Hilliard equation. -/
noncomputable def ch1dChemPot (ε : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(ε ^ 2) * iteratedDeriv 2 φ x + (φ x) ^ 3 - φ x

/-- Strong-form PDE residual `∂_t φ - M ∂_{xx} μ` for the 1D Cahn–Hilliard equation. -/
noncomputable def ch1dPdeResidual (M ε : ℝ) (φ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s ↦ φ s x) t - M * iteratedDeriv 2 (ch1dChemPot ε (φ t)) x

/-- Initial condition `φ(x, 0) = cos(π x)` for the 1D Cahn–Hilliard test problem on `[-1, 1]`. -/
noncomputable def ch1dInit (x : ℝ) : ℝ :=
  Real.cos (Real.pi * x)

/-- Zero total mass `∫_{-1}^1 cos(π x) dx = 0` of the 1D Cahn–Hilliard initial profile. -/
theorem ch1dInit_integral_zero :
    ∫ x in (-1 : ℝ)..1, ch1dInit x = 0 := by
  unfold ch1dInit
  have hderiv : ∀ x ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t) / Real.pi) (Real.cos (Real.pi * x)) x := by
    intro x _
    have hmul : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t))
        (Real.cos (Real.pi * x) * Real.pi) x := hmul.sin
    have hdiv := hsin.div_const Real.pi
    refine hdiv.congr_deriv ?_
    field_simp [Real.pi_ne_zero]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  simp [Real.sin_neg, Real.sin_pi]

/-- Chemical potential `μ = -ε^2 Δφ + φ^3 - φ` for the 2D Cahn–Hilliard equation. -/
noncomputable def ch2dChemPot (ε : ℝ) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(ε ^ 2) *
    (iteratedDeriv 2 (fun x ↦ φ (x, p.2)) p.1 +
      iteratedDeriv 2 (fun y ↦ φ (p.1, y)) p.2) +
    (φ p) ^ 3 - φ p

/-- Strong-form PDE residual `∂_t φ - M Δμ` for the 2D Cahn–Hilliard equation. -/
noncomputable def ch2dPdeResidual (M ε : ℝ) (φ : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun s ↦ φ s p) t -
    M *
      (iteratedDeriv 2 (fun x ↦ ch2dChemPot ε (φ t) (x, p.2)) p.1 +
        iteratedDeriv 2 (fun y ↦ ch2dChemPot ε (φ t) (p.1, y)) p.2)

end TestProblems

end Papers.arxiv_2609_25489
