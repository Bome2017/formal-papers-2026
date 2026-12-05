module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narumi Fujii, Martin Moriamé, Maxime
   Lucas, Hiroya Nakao, Timoteo Carletti, "Higher-order interactions for controlling
   time-delayed Kuramoto model", arXiv:2607.10759 (v1), https://arxiv.org/abs/2607.10759v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2607_10759.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Second-Order Averaging of the Polar Ott–Antonsen Equations

This module formalizes the second-order method of averaging applied to the slow-fast polar
Ott–Antonsen order-parameter system, deriving the first- and second-order averaged drift terms,
the first-order near-identity coordinate transformations, the homological equations, and the
resulting higher-order and pairwise reduced one-dimensional amplitude equations.

## Main declarations

- `avgAmpFirst`, `avgPhaseFirst`: first-order phase-averaged amplitude and phase drifts
  `h^{(1)}(\bar R)` and `q^{(1)}(\bar R)`.
- `nearIdAmpFirst`, `nearIdPhaseFirst`: first-order near-identity coordinate transformation
  correctors `g^{(1)}(\bar R, \bar\Psi)` and `l^{(1)}(\bar R, \bar\Psi)`.
- `avgAmpSecond`, `avgPhaseSecond`: second-order averaged amplitude and phase drifts
  `h^{(2)}(\bar R)` and `q^{(2)}(\bar R)`.
- `avgAmpFirst_eq`, `avgPhaseFirst_eq`, `nearIdAmpFirst_eq`, `nearIdPhaseFirst_eq`: exact
  closed-form evaluations of the first-order averages and near-identity correctors.
- `hasDerivAt_nearIdAmpFirst_phase`, `hasDerivAt_nearIdPhaseFirst_phase`: fast-phase
  differentiability and homological identities for the first-order near-identity correctors.
- `avgAmpSecond_eq`: evaluation of the second-order averaged amplitude drift showing
  `h^{(2)}(\bar R) = F^{(2)}(\bar R)` for differentiable feedback profiles `D` and `Rbar ≠ 0`.
- `higherOrderReducedRHS`, `pairwiseReducedRHS`, `secondOrderAveragedAmp_eq_higherOrderReducedRHS`,
  `higherOrderReducedRHS_sub_pairwiseReducedRHS`: the higher-order and pairwise reduced
  one-dimensional amplitude vector fields and their exact relationship.

## Source correspondence

- `sec:Avedyn` (`eq:averaging_R`, `eq:averaging_Psi`, `eq:averaging_Rh`): `avgAmpFirst`,
  `avgPhaseFirst`, `avgAmpSecond`, `avgPhaseSecond`, `higherOrderReducedRHS`,
  `secondOrderAveragedAmp_eq_higherOrderReducedRHS`.
- `sec:feedbck` (`eq:averaging_Rp`): `pairwiseReducedRHS`,
  `higherOrderReducedRHS_sub_pairwiseReducedRHS`.
- `app:derive_one` (`eq:order1_R`, `eq:order1_Psi`, `eq:first_order_gl`, `eq:first_order_hq`,
  `eq:sacond_order_hq`): `nearIdAmpFirst`, `nearIdPhaseFirst`, `avgAmpFirst_eq`,
  `avgPhaseFirst_eq`, `nearIdAmpFirst_eq`, `nearIdPhaseFirst_eq`,
  `hasDerivAt_nearIdAmpFirst_phase`, `hasDerivAt_nearIdPhaseFirst_phase`, `avgAmpSecond_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_10759

open Complex Finset Real MeasureTheory Dynamics

/-- First-order averaged radial drift `h^{(1)}(\bar R)` obtained by phase-averaging `F^{(1)}`. -/
noncomputable def avgAmpFirst (p : KuramotoParams) (D : ℝ → ℝ) (Rbar : ℝ) : ℝ :=
  phaseAverage (slowAmpFirst p D Rbar)

theorem avgAmpFirst_def (p : KuramotoParams) (D : ℝ → ℝ) (Rbar : ℝ) :
    avgAmpFirst p D Rbar = phaseAverage (slowAmpFirst p D Rbar) :=
  rfl

/-- First-order averaged phase drift `q^{(1)}(\bar R)` obtained by phase-averaging `G^{(1)}`. -/
noncomputable def avgPhaseFirst (p : KuramotoParams) (D : ℝ → ℝ) (Rbar : ℝ) : ℝ :=
  phaseAverage (fastPhaseFirst p D Rbar)

theorem avgPhaseFirst_def (p : KuramotoParams) (D : ℝ → ℝ) (Rbar : ℝ) :
    avgPhaseFirst p D Rbar = phaseAverage (fastPhaseFirst p D Rbar) :=
  rfl

/-- First-order near-identity amplitude transformation `g^{(1)}(\bar R, \bar\Psi)`. -/
noncomputable def nearIdAmpFirst (p : KuramotoParams) (D : ℝ → ℝ) (Rbar Psibar : ℝ) : ℝ :=
  p.ω₀⁻¹ * ∫ ψ in (0 : ℝ)..Psibar, (slowAmpFirst p D Rbar ψ - avgAmpFirst p D Rbar)

theorem nearIdAmpFirst_def (p : KuramotoParams) (D : ℝ → ℝ) (Rbar Psibar : ℝ) :
    nearIdAmpFirst p D Rbar Psibar =
      p.ω₀⁻¹ * ∫ ψ in (0 : ℝ)..Psibar, (slowAmpFirst p D Rbar ψ - avgAmpFirst p D Rbar) :=
  rfl

/-- First-order near-identity phase transformation `l^{(1)}(\bar R, \bar\Psi)`. -/
noncomputable def nearIdPhaseFirst (p : KuramotoParams) (D : ℝ → ℝ) (Rbar Psibar : ℝ) : ℝ :=
  p.ω₀⁻¹ * ∫ ψ in (0 : ℝ)..Psibar, (fastPhaseFirst p D Rbar ψ - avgPhaseFirst p D Rbar)

theorem nearIdPhaseFirst_def (p : KuramotoParams) (D : ℝ → ℝ) (Rbar Psibar : ℝ) :
    nearIdPhaseFirst p D Rbar Psibar =
      p.ω₀⁻¹ * ∫ ψ in (0 : ℝ)..Psibar, (fastPhaseFirst p D Rbar ψ - avgPhaseFirst p D Rbar) :=
  rfl

/-- Second-order averaged radial drift `h^{(2)}(\bar R)` defined by the second-order
solvability condition over one fast-phase period. -/
noncomputable def avgAmpSecond (p : KuramotoParams) (D : ℝ → ℝ) (Rbar : ℝ) : ℝ :=
  phaseAverage fun ψ ↦
    deriv (fun r ↦ slowAmpFirst p D r ψ) Rbar * nearIdAmpFirst p D Rbar ψ +
      deriv (fun ϕ ↦ slowAmpFirst p D Rbar ϕ) ψ * nearIdPhaseFirst p D Rbar ψ +
      slowAmpSecond p Rbar -
      deriv (fun r ↦ nearIdAmpFirst p D r ψ) Rbar * avgAmpFirst p D Rbar -
      deriv (fun ϕ ↦ nearIdAmpFirst p D Rbar ϕ) ψ * avgPhaseFirst p D Rbar

theorem avgAmpSecond_def (p : KuramotoParams) (D : ℝ → ℝ) (Rbar : ℝ) :
    avgAmpSecond p D Rbar =
      phaseAverage fun ψ ↦
        deriv (fun r ↦ slowAmpFirst p D r ψ) Rbar * nearIdAmpFirst p D Rbar ψ +
          deriv (fun ϕ ↦ slowAmpFirst p D Rbar ϕ) ψ * nearIdPhaseFirst p D Rbar ψ +
          slowAmpSecond p Rbar -
          deriv (fun r ↦ nearIdAmpFirst p D r ψ) Rbar * avgAmpFirst p D Rbar -
          deriv (fun ϕ ↦ nearIdAmpFirst p D Rbar ϕ) ψ * avgPhaseFirst p D Rbar :=
  rfl

/-- Second-order averaged phase drift `q^{(2)}(\bar R)` defined by the second-order phase
solvability condition over one fast-phase period. -/
noncomputable def avgPhaseSecond (p : KuramotoParams) (D : ℝ → ℝ) (Rbar : ℝ) : ℝ :=
  phaseAverage fun ψ ↦
    deriv (fun r ↦ fastPhaseFirst p D r ψ) Rbar * nearIdAmpFirst p D Rbar ψ +
      deriv (fun ϕ ↦ fastPhaseFirst p D Rbar ϕ) ψ * nearIdPhaseFirst p D Rbar ψ +
      fastPhaseSecond p Rbar -
      deriv (fun r ↦ nearIdPhaseFirst p D r ψ) Rbar * avgAmpFirst p D Rbar -
      deriv (fun ϕ ↦ nearIdPhaseFirst p D Rbar ϕ) ψ * avgPhaseFirst p D Rbar

theorem avgPhaseSecond_def (p : KuramotoParams) (D : ℝ → ℝ) (Rbar : ℝ) :
    avgPhaseSecond p D Rbar =
      phaseAverage fun ψ ↦
        deriv (fun r ↦ fastPhaseFirst p D r ψ) Rbar * nearIdAmpFirst p D Rbar ψ +
          deriv (fun ϕ ↦ fastPhaseFirst p D Rbar ϕ) ψ * nearIdPhaseFirst p D Rbar ψ +
          fastPhaseSecond p Rbar -
          deriv (fun r ↦ nearIdPhaseFirst p D r ψ) Rbar * avgAmpFirst p D Rbar -
          deriv (fun ϕ ↦ nearIdPhaseFirst p D Rbar ϕ) ψ * avgPhaseFirst p D Rbar :=
  rfl

private lemma phaseAverage_sin_nat_mul (n : ℕ) (hn : n ≠ 0) :
    phaseAverage (fun ψ ↦ Real.sin ((n : ℝ) * ψ)) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have harg : (n : ℝ) * (2 * Real.pi) = ((2 * n : ℕ) : ℝ) * Real.pi := by
    push_cast
    ring
  rw [phaseAverage_def, intervalIntegral.integral_comp_mul_left Real.sin hn', mul_zero,
    integral_sin, Real.cos_zero, harg, Real.cos_nat_mul_pi]
  simp [pow_mul]

private lemma phaseAverage_cos_nat_mul (n : ℕ) (hn : n ≠ 0) :
    phaseAverage (fun ψ ↦ Real.cos ((n : ℝ) * ψ)) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have harg : (n : ℝ) * (2 * Real.pi) = ((2 * n : ℕ) : ℝ) * Real.pi := by
    push_cast
    ring
  rw [phaseAverage_def, intervalIntegral.integral_comp_mul_left Real.cos hn', mul_zero,
    integral_cos, Real.sin_zero, harg, Real.sin_nat_mul_pi]
  simp

private lemma phaseAverage_sin_two_mul :
    phaseAverage (fun ψ ↦ Real.sin (2 * ψ)) = 0 := by
  simpa using phaseAverage_sin_nat_mul 2 (by decide)

private lemma phaseAverage_cos_two_mul :
    phaseAverage (fun ψ ↦ Real.cos (2 * ψ)) = 0 := by
  simpa using phaseAverage_cos_nat_mul 2 (by decide)

private lemma phaseAverage_sin_four_mul :
    phaseAverage (fun ψ ↦ Real.sin (4 * ψ)) = 0 := by
  simpa using phaseAverage_sin_nat_mul 4 (by decide)

/-- Closed-form evaluation of the first-order averaged radial drift `h^{(1)}(\bar R)`. -/
theorem avgAmpFirst_eq (p : KuramotoParams) (D : ℝ → ℝ) (Rbar : ℝ) :
    avgAmpFirst p D Rbar =
      ((1 - Rbar ^ 2) / 2) * (Real.cos (p.ω₀ * p.τ) * Rbar - D Rbar / 2) := by
  rw [avgAmpFirst_def]
  have hfun : slowAmpFirst p D Rbar = fun ψ ↦
      ((1 - Rbar ^ 2) / 2) * Real.cos (p.ω₀ * p.τ) * Rbar -
        ((1 - Rbar ^ 2) / 2) * D Rbar * Real.cos ψ ^ 2 := by
    ext ψ
    rw [slowAmpFirst_def]
    ring
  have hint1 : IntervalIntegrable
      (fun _ : ℝ ↦ ((1 - Rbar ^ 2) / 2) * Real.cos (p.ω₀ * p.τ) * Rbar) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have hint2 : IntervalIntegrable
      (fun ψ ↦ ((1 - Rbar ^ 2) / 2) * D Rbar * Real.cos ψ ^ 2) volume 0 (2 * Real.pi) :=
    ((Real.continuous_cos.pow 2).const_mul _).intervalIntegrable _ _
  rw [hfun, phaseAverage_sub hint1 hint2, phaseAverage_const, phaseAverage_smul,
    phaseAverage_sq_cos]
  ring

/-- Closed-form evaluation of the first-order averaged phase drift `q^{(1)}(\bar R)`. -/
theorem avgPhaseFirst_eq (p : KuramotoParams) (D : ℝ → ℝ) (Rbar : ℝ) :
    avgPhaseFirst p D Rbar = -((1 + Rbar ^ 2) / 2) * Real.sin (p.ω₀ * p.τ) := by
  rw [avgPhaseFirst_def]
  have hfun : fastPhaseFirst p D Rbar = fun ψ ↦
      -((1 + Rbar ^ 2) / 2) * Real.sin (p.ω₀ * p.τ) +
        ((1 + Rbar ^ 2) / 2) * (D Rbar / (2 * Rbar)) * Real.sin (2 * ψ) := by
    ext ψ
    rw [fastPhaseFirst_def]
    ring
  have hint1 : IntervalIntegrable
      (fun _ : ℝ ↦ -((1 + Rbar ^ 2) / 2) * Real.sin (p.ω₀ * p.τ)) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have hint2 : IntervalIntegrable
      (fun ψ ↦ ((1 + Rbar ^ 2) / 2) * (D Rbar / (2 * Rbar)) * Real.sin (2 * ψ))
      volume 0 (2 * Real.pi) :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).const_mul _).intervalIntegrable
      _ _
  rw [hfun, phaseAverage_add hint1 hint2, phaseAverage_const, phaseAverage_smul,
    phaseAverage_sin_two_mul, mul_zero, add_zero]

/-- Closed-form evaluation of the first-order near-identity radial corrector
`g^{(1)}(\bar R, \bar\Psi)`. -/
theorem nearIdAmpFirst_eq (p : KuramotoParams) (D : ℝ → ℝ) (Rbar Psibar : ℝ) :
    nearIdAmpFirst p D Rbar Psibar =
      -((1 - Rbar ^ 2) / (8 * p.ω₀)) * D Rbar * Real.sin (2 * Psibar) := by
  rw [nearIdAmpFirst_def]
  have hsub : ∀ ψ : ℝ, slowAmpFirst p D Rbar ψ - avgAmpFirst p D Rbar =
      -((1 - Rbar ^ 2) / 4) * D Rbar * Real.cos (2 * ψ) := by
    intro ψ
    rw [slowAmpFirst_def, avgAmpFirst_eq, Real.cos_two_mul]
    ring
  simp_rw [hsub]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left Real.cos (by norm_num : (2 : ℝ) ≠ 0),
    mul_zero, integral_cos, Real.sin_zero, sub_zero]
  field_simp [p.hω₀]
  ring

/-- Closed-form evaluation of the first-order near-identity phase corrector
`l^{(1)}(\bar R, \bar\Psi)` for `Rbar ≠ 0`. -/
theorem nearIdPhaseFirst_eq (p : KuramotoParams) (D : ℝ → ℝ) {Rbar : ℝ} (hR : Rbar ≠ 0)
    (Psibar : ℝ) :
    nearIdPhaseFirst p D Rbar Psibar =
      ((1 + Rbar ^ 2) / (8 * Rbar * p.ω₀)) * D Rbar * (1 - Real.cos (2 * Psibar)) := by
  rw [nearIdPhaseFirst_def]
  have hsub : ∀ ψ : ℝ, fastPhaseFirst p D Rbar ψ - avgPhaseFirst p D Rbar =
      ((1 + Rbar ^ 2) / (4 * Rbar)) * D Rbar * Real.sin (2 * ψ) := by
    intro ψ
    rw [fastPhaseFirst_def, avgPhaseFirst_eq]
    field_simp [hR]
    ring
  simp_rw [hsub]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left Real.sin (by norm_num : (2 : ℝ) ≠ 0),
    mul_zero, integral_sin, Real.cos_zero]
  field_simp [hR, p.hω₀]
  ring

/-- Fast-phase derivative and homological identity for the first-order near-identity radial
corrector `g^{(1)}(\bar R, \bar\Psi)`. -/
theorem hasDerivAt_nearIdAmpFirst_phase (p : KuramotoParams) (D : ℝ → ℝ) (Rbar Psibar : ℝ) :
    HasDerivAt (fun ϕ ↦ nearIdAmpFirst p D Rbar ϕ)
      (p.ω₀⁻¹ * (slowAmpFirst p D Rbar Psibar - avgAmpFirst p D Rbar)) Psibar := by
  have hfun : (fun ϕ ↦ nearIdAmpFirst p D Rbar ϕ) = fun ϕ ↦
      -((1 - Rbar ^ 2) / (8 * p.ω₀)) * D Rbar * Real.sin (2 * ϕ) := by
    ext ϕ
    exact nearIdAmpFirst_eq p D Rbar ϕ
  rw [hfun]
  have h2 : HasDerivAt (fun ϕ : ℝ ↦ 2 * ϕ) 2 Psibar := by
    convert (hasDerivAt_id' Psibar).const_mul (2 : ℝ) using 1
    ring
  have hsin : HasDerivAt (fun ϕ ↦ Real.sin (2 * ϕ)) (Real.cos (2 * Psibar) * 2) Psibar :=
    (Real.hasDerivAt_sin (2 * Psibar)).comp Psibar h2
  convert hsin.const_mul (-((1 - Rbar ^ 2) / (8 * p.ω₀)) * D Rbar) using 1
  rw [slowAmpFirst_def, avgAmpFirst_eq, Real.cos_two_mul]
  field_simp [p.hω₀]
  ring

/-- Fast-phase derivative and homological identity for the first-order near-identity phase
corrector `l^{(1)}(\bar R, \bar\Psi)` for `Rbar ≠ 0`. -/
theorem hasDerivAt_nearIdPhaseFirst_phase (p : KuramotoParams) (D : ℝ → ℝ) {Rbar : ℝ}
    (hR : Rbar ≠ 0) (Psibar : ℝ) :
    HasDerivAt (fun ϕ ↦ nearIdPhaseFirst p D Rbar ϕ)
      (p.ω₀⁻¹ * (fastPhaseFirst p D Rbar Psibar - avgPhaseFirst p D Rbar)) Psibar := by
  have hfun : (fun ϕ ↦ nearIdPhaseFirst p D Rbar ϕ) = fun ϕ ↦
      ((1 + Rbar ^ 2) / (8 * Rbar * p.ω₀)) * D Rbar * (1 - Real.cos (2 * ϕ)) := by
    ext ϕ
    exact nearIdPhaseFirst_eq p D hR ϕ
  rw [hfun]
  have h2 : HasDerivAt (fun ϕ : ℝ ↦ 2 * ϕ) 2 Psibar := by
    convert (hasDerivAt_id' Psibar).const_mul (2 : ℝ) using 1
    ring
  have hcos : HasDerivAt (fun ϕ ↦ Real.cos (2 * ϕ)) (-Real.sin (2 * Psibar) * 2) Psibar :=
    (Real.hasDerivAt_cos (2 * Psibar)).comp Psibar h2
  have hsub : HasDerivAt (fun ϕ ↦ 1 - Real.cos (2 * ϕ)) (Real.sin (2 * Psibar) * 2) Psibar := by
    convert (hasDerivAt_const Psibar (1 : ℝ)).sub hcos using 1
    ring
  convert hsub.const_mul (((1 + Rbar ^ 2) / (8 * Rbar * p.ω₀)) * D Rbar) using 1
  rw [fastPhaseFirst_def, avgPhaseFirst_eq]
  field_simp [hR, p.hω₀]
  ring

private lemma deriv_slowAmpFirst_radius (p : KuramotoParams) {D : ℝ → ℝ} {Rbar : ℝ}
    (hD : DifferentiableAt ℝ D Rbar) (ψ : ℝ) :
    deriv (fun r ↦ slowAmpFirst p D r ψ) Rbar =
      -Rbar * (Real.cos (p.ω₀ * p.τ) * Rbar - D Rbar * Real.cos ψ ^ 2) +
        ((1 - Rbar ^ 2) / 2) * (Real.cos (p.ω₀ * p.τ) - deriv D Rbar * Real.cos ψ ^ 2) := by
  have h1 : HasDerivAt (fun r : ℝ ↦ (1 - r ^ 2) / 2) (-Rbar) Rbar := by
    have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * Rbar) Rbar := by
      convert (hasDerivAt_id' Rbar).pow 2 using 1
      ring
    convert ((hasDerivAt_const Rbar (1 : ℝ)).sub hsq).div_const (2 : ℝ) using 1
    ring
  have h2 : HasDerivAt (fun r : ℝ ↦ Real.cos (p.ω₀ * p.τ) * r - D r * Real.cos ψ ^ 2)
      (Real.cos (p.ω₀ * p.τ) - deriv D Rbar * Real.cos ψ ^ 2) Rbar := by
    have ha : HasDerivAt (fun r : ℝ ↦ Real.cos (p.ω₀ * p.τ) * r) (Real.cos (p.ω₀ * p.τ)) Rbar := by
      convert (hasDerivAt_id' Rbar).const_mul (Real.cos (p.ω₀ * p.τ)) using 1
      ring
    have hb : HasDerivAt (fun r : ℝ ↦ D r * Real.cos ψ ^ 2) (deriv D Rbar * Real.cos ψ ^ 2) Rbar :=
      hD.hasDerivAt.mul_const (Real.cos ψ ^ 2)
    exact ha.sub hb
  have hmul : HasDerivAt (fun r ↦ slowAmpFirst p D r ψ)
      (-Rbar * (Real.cos (p.ω₀ * p.τ) * Rbar - D Rbar * Real.cos ψ ^ 2) +
        ((1 - Rbar ^ 2) / 2) * (Real.cos (p.ω₀ * p.τ) - deriv D Rbar * Real.cos ψ ^ 2)) Rbar := by
    convert h1.mul h2 using 1
    ext r
    exact slowAmpFirst_def p D r ψ
  exact hmul.deriv

private lemma deriv_slowAmpFirst_phase (p : KuramotoParams) (D : ℝ → ℝ) (Rbar ψ : ℝ) :
    deriv (fun ϕ ↦ slowAmpFirst p D Rbar ϕ) ψ =
      ((1 - Rbar ^ 2) / 2) * D Rbar * Real.sin (2 * ψ) := by
  have hcos2 : HasDerivAt (fun ϕ : ℝ ↦ Real.cos ϕ ^ 2) (2 * Real.cos ψ * (-Real.sin ψ)) ψ := by
    convert (Real.hasDerivAt_cos ψ).pow 2 using 1
    ring
  have hinner : HasDerivAt (fun ϕ : ℝ ↦ Real.cos (p.ω₀ * p.τ) * Rbar - D Rbar * Real.cos ϕ ^ 2)
      (-(D Rbar * (2 * Real.cos ψ * (-Real.sin ψ)))) ψ := by
    convert (hasDerivAt_const ψ (Real.cos (p.ω₀ * p.τ) * Rbar)).sub (hcos2.const_mul (D Rbar))
      using 1
    ring
  have hmul : HasDerivAt (fun ϕ ↦ slowAmpFirst p D Rbar ϕ)
      (((1 - Rbar ^ 2) / 2) * (-(D Rbar * (2 * Real.cos ψ * (-Real.sin ψ))))) ψ := by
    convert hinner.const_mul ((1 - Rbar ^ 2) / 2) using 1
    ext ϕ
    exact slowAmpFirst_def p D Rbar ϕ
  rw [hmul.deriv, Real.sin_two_mul]
  ring

private lemma deriv_nearIdAmpFirst_radius (p : KuramotoParams) {D : ℝ → ℝ} {Rbar : ℝ}
    (hD : DifferentiableAt ℝ D Rbar) (ψ : ℝ) :
    deriv (fun r ↦ nearIdAmpFirst p D r ψ) Rbar =
      (Rbar / (4 * p.ω₀) * D Rbar - (1 - Rbar ^ 2) / (8 * p.ω₀) * deriv D Rbar) *
        Real.sin (2 * ψ) := by
  have hfun : (fun r ↦ nearIdAmpFirst p D r ψ) = fun r ↦
      (-((1 - r ^ 2) / (8 * p.ω₀)) * D r) * Real.sin (2 * ψ) := by
    ext r
    exact nearIdAmpFirst_eq p D r ψ
  rw [hfun]
  have hcoeff : HasDerivAt (fun r : ℝ ↦ -((1 - r ^ 2) / (8 * p.ω₀)))
      (Rbar / (4 * p.ω₀)) Rbar := by
    have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * Rbar) Rbar := by
      convert (hasDerivAt_id' Rbar).pow 2 using 1
      ring
    convert (((hasDerivAt_const Rbar (1 : ℝ)).sub hsq).div_const (8 * p.ω₀)).neg using 1
    ring
  have hprod : HasDerivAt (fun r : ℝ ↦ (-((1 - r ^ 2) / (8 * p.ω₀)) * D r) * Real.sin (2 * ψ))
      ((Rbar / (4 * p.ω₀) * D Rbar +
        -((1 - Rbar ^ 2) / (8 * p.ω₀)) * deriv D Rbar) * Real.sin (2 * ψ)) Rbar :=
    (hcoeff.mul hD.hasDerivAt).mul_const (Real.sin (2 * ψ))
  rw [hprod.deriv]
  ring

/-- Second-order averaged radial drift `h^{(2)}(\bar R)` equals the second-order slow radial
vector field `F^{(2)}(\bar R)` for every differentiable feedback function `D` and `Rbar ≠ 0`. -/
theorem avgAmpSecond_eq (p : KuramotoParams) {D : ℝ → ℝ} {Rbar : ℝ}
    (hD : DifferentiableAt ℝ D Rbar) (hR : Rbar ≠ 0) :
    avgAmpSecond p D Rbar = slowAmpSecond p Rbar := by
  rw [avgAmpSecond_def]
  set c2 : ℝ :=
    -((1 - Rbar ^ 2) / (8 * p.ω₀)) * D Rbar *
        (-Rbar * (Real.cos (p.ω₀ * p.τ) * Rbar) + ((1 - Rbar ^ 2) / 2) * Real.cos (p.ω₀ * p.τ) +
          (1 / 2) * (Rbar * D Rbar - ((1 - Rbar ^ 2) / 2) * deriv D Rbar)) +
      ((1 - Rbar ^ 2) / 2) * D Rbar * (((1 + Rbar ^ 2) / (8 * Rbar * p.ω₀)) * D Rbar) -
      (Rbar / (4 * p.ω₀) * D Rbar - (1 - Rbar ^ 2) / (8 * p.ω₀) * deriv D Rbar) *
        (((1 - Rbar ^ 2) / 2) * (Real.cos (p.ω₀ * p.τ) * Rbar - D Rbar / 2))
  set c4 : ℝ :=
    -((1 - Rbar ^ 2) / (8 * p.ω₀)) * D Rbar *
        ((1 / 4) * (Rbar * D Rbar - ((1 - Rbar ^ 2) / 2) * deriv D Rbar)) -
      (1 / 2) * (((1 - Rbar ^ 2) / 2) * D Rbar *
        (((1 + Rbar ^ 2) / (8 * Rbar * p.ω₀)) * D Rbar))
  set k2 : ℝ :=
    -(p.ω₀⁻¹ * (-((1 - Rbar ^ 2) / 4) * D Rbar) * avgPhaseFirst p D Rbar)
  have hintegrand :
      (fun ψ ↦
        deriv (fun r ↦ slowAmpFirst p D r ψ) Rbar * nearIdAmpFirst p D Rbar ψ +
          deriv (fun ϕ ↦ slowAmpFirst p D Rbar ϕ) ψ * nearIdPhaseFirst p D Rbar ψ +
          slowAmpSecond p Rbar -
          deriv (fun r ↦ nearIdAmpFirst p D r ψ) Rbar * avgAmpFirst p D Rbar -
          deriv (fun ϕ ↦ nearIdAmpFirst p D Rbar ϕ) ψ * avgPhaseFirst p D Rbar) =
      fun ψ ↦ slowAmpSecond p Rbar + (c2 * Real.sin (2 * ψ) +
        (c4 * Real.sin (4 * ψ) + k2 * Real.cos (2 * ψ))) := by
    ext ψ
    rw [deriv_slowAmpFirst_radius p hD ψ, deriv_slowAmpFirst_phase p D Rbar ψ,
      deriv_nearIdAmpFirst_radius p hD ψ, nearIdAmpFirst_eq p D Rbar ψ,
      nearIdPhaseFirst_eq p D hR ψ, (hasDerivAt_nearIdAmpFirst_phase p D Rbar ψ).deriv,
      slowAmpFirst_def, avgAmpFirst_eq]
    have hcos_sq : Real.cos ψ ^ 2 = (1 + Real.cos (2 * ψ)) / 2 := by
      rw [Real.cos_two_mul]
      ring
    have hsin4 : Real.sin (4 * ψ) = 2 * Real.sin (2 * ψ) * Real.cos (2 * ψ) := by
      have h4 : (4 : ℝ) * ψ = 2 * (2 * ψ) := by ring
      rw [h4, Real.sin_two_mul]
    rw [hcos_sq, hsin4]
    dsimp only [c2, c4, k2]
    ring
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ slowAmpSecond p Rbar) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have hi_s2 : IntervalIntegrable (fun ψ ↦ c2 * Real.sin (2 * ψ)) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).const_mul c2) 0 (2 * Real.pi)
  have hi_s4 : IntervalIntegrable (fun ψ ↦ c4 * Real.sin (4 * ψ)) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).const_mul c4) 0 (2 * Real.pi)
  have hi_c2 : IntervalIntegrable (fun ψ ↦ k2 * Real.cos (2 * ψ)) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).const_mul k2) 0 (2 * Real.pi)
  rw [hintegrand, phaseAverage_add hi0 (hi_s2.add (hi_s4.add hi_c2)),
    phaseAverage_add hi_s2 (hi_s4.add hi_c2), phaseAverage_add hi_s4 hi_c2,
    phaseAverage_const, phaseAverage_smul, phaseAverage_smul, phaseAverage_smul,
    phaseAverage_sin_two_mul, phaseAverage_sin_four_mul, phaseAverage_cos_two_mul]
  ring

/-- Right-hand side of the higher-order reduced one-dimensional amplitude equation for `\bar R`
retaining both `O(\varepsilon)` and `O(\tau \varepsilon^2)` contributions. -/
noncomputable def higherOrderReducedRHS (p : KuramotoParams) (D : ℝ → ℝ) (Rbar : ℝ) : ℝ :=
  (1 - Rbar ^ 2) *
    (Rbar * ((p.ε / 2) * Real.cos (p.ω₀ * p.τ) -
        (p.τ * p.ε ^ 2 / 4) * Real.cos (2 * p.ω₀ * p.τ) +
        (p.τ * p.ε ^ 2 / 4) * Rbar ^ 2) -
      p.ε * D Rbar / 4)

theorem higherOrderReducedRHS_def (p : KuramotoParams) (D : ℝ → ℝ) (Rbar : ℝ) :
    higherOrderReducedRHS p D Rbar =
      (1 - Rbar ^ 2) *
        (Rbar * ((p.ε / 2) * Real.cos (p.ω₀ * p.τ) -
            (p.τ * p.ε ^ 2 / 4) * Real.cos (2 * p.ω₀ * p.τ) +
            (p.τ * p.ε ^ 2 / 4) * Rbar ^ 2) -
          p.ε * D Rbar / 4) :=
  rfl

/-- Right-hand side of the conventional pairwise reduced one-dimensional amplitude equation for
`\bar R` obtained by neglecting `O(\tau \varepsilon^2)` three-body terms. -/
noncomputable def pairwiseReducedRHS (p : KuramotoParams) (D : ℝ → ℝ) (Rbar : ℝ) : ℝ :=
  (1 - Rbar ^ 2) * ((p.ε / 2) * Real.cos (p.ω₀ * p.τ) * Rbar - p.ε * D Rbar / 4)

theorem pairwiseReducedRHS_def (p : KuramotoParams) (D : ℝ → ℝ) (Rbar : ℝ) :
    pairwiseReducedRHS p D Rbar =
      (1 - Rbar ^ 2) * ((p.ε / 2) * Real.cos (p.ω₀ * p.τ) * Rbar - p.ε * D Rbar / 4) :=
  rfl

/-- The pairwise reduced amplitude drift equals the `O(\varepsilon)` first-order averaged
amplitude drift `p.ε * avgAmpFirst p D Rbar`. -/
theorem pairwiseReducedRHS_eq_firstOrder (p : KuramotoParams) (D : ℝ → ℝ) (Rbar : ℝ) :
    pairwiseReducedRHS p D Rbar = p.ε * avgAmpFirst p D Rbar := by
  rw [pairwiseReducedRHS_def, avgAmpFirst_eq]
  ring

/-- The second-order averaged radial dynamics `p.ε * h^{(1)}(\bar R) + p.ε^2 * h^{(2)}(\bar R)`
coincide identically with `higherOrderReducedRHS` for differentiable feedback `D` and
`Rbar ≠ 0`. -/
theorem secondOrderAveragedAmp_eq_higherOrderReducedRHS (p : KuramotoParams) {D : ℝ → ℝ}
    {Rbar : ℝ} (hD : DifferentiableAt ℝ D Rbar) (hR : Rbar ≠ 0) :
    p.ε * avgAmpFirst p D Rbar + p.ε ^ 2 * avgAmpSecond p D Rbar =
      higherOrderReducedRHS p D Rbar := by
  rw [avgAmpFirst_eq, avgAmpSecond_eq p hD hR, slowAmpSecond_def, higherOrderReducedRHS_def]
  ring

/-- Difference between the higher-order and pairwise reduced amplitude vector fields isolates
the `O(\tau \varepsilon^2)` second-order slow radial contribution. -/
theorem higherOrderReducedRHS_sub_pairwiseReducedRHS (p : KuramotoParams) (D : ℝ → ℝ) (Rbar : ℝ) :
    higherOrderReducedRHS p D Rbar - pairwiseReducedRHS p D Rbar =
      p.ε ^ 2 * slowAmpSecond p Rbar := by
  rw [higherOrderReducedRHS_def, pairwiseReducedRHS_def, slowAmpSecond_def]
  ring

end Papers.arxiv_2607_10759
