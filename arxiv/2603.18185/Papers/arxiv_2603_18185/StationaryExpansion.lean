/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedetta Bertoli, Benjamin D. Goddard,
   Grigorios A. Pavliotis, "Critical coupling thresholds for tilted Kuramoto-Vicsek models with
   a confining potential", arXiv:2603.18185 (v1), https://arxiv.org/abs/2603.18185. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2603_18185.CircleHarmonics
public import Papers.arxiv_2603_18185.ComplexMoments
public import Papers.arxiv_2603_18185.Model
public import Papers.arxiv_2603_18185.MomentJacobian
public import Papers.arxiv_2603_18185.StationaryBranch

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2603_18185.HomogeneousBessel
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Perturbative Expansion of the Stationary Branch `ρ_h`

Formalization of the `O(h)` perturbative stationary-state expansion of Bertoli, Goddard, and
Pavliotis (`arXiv:2603.18185v1`, Section 4.1, equations `eq:rho-h-expansion`–`eq:c-pm1` and
Remark `rem:general-kappa`), together with the first `h`-derivative of the moment branch
`branchMomentsℂ`:

* `Papers.«arxiv-2603.18185».branchAlpha`, `branchAlphaGen`: unperturbed growth parameters
  `α = γ/2 - Γ` and `α₀ = γ κ / 2 - Γ`.
* `Papers.«arxiv-2603.18185».branchA`, `branchB`, `branchAGen`, `branchBGen`, `branchC1`,
  `branchCNeg1`, `branchRho1`: explicit first-order stationary density `ρ₁(θ) = A cos θ + B sin θ`
  and complex Fourier coefficients `c_{±1} = -1 / (4π(α ∓ i F))`.
* `Papers.«arxiv-2603.18185».branchRho1_ode_moments`, `branchRho1_ode`, `eq_branchRho1_of_ode`:
  existence and uniqueness of the `2π`-periodic mean-zero `C²` solution to `eq:rho1-ODE-moments`.
* `Papers.«arxiv-2603.18185».branchMoments1ℂ`, `hasDerivAt_branchMomentsℂ_h`,
  `hasDerivAt_branchCosMoment_h`, `hasDerivAt_branchSinMoment_h`,
  `branchCosMoment_sub_linear_isBigO`, `branchSinMoment_sub_linear_isBigO`: first `h`-derivatives
  of `r_{c,h}, r_{s,h}` at `h = 0` matching `r_{c,1}, r_{s,1}`, and the explicit `O(h²)` asymptotic
  remainder bounds `r_{c,h} = h r_{c,1} + O(h²)`, `r_{s,h} = h r_{s,1} + O(h²)`.

## Source correspondence

* `main_draft.tex` (lines 582–629), `arXiv:2603.18185v1`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology

namespace Papers.arxiv_2603_18185

local instance instFactTwoPiPosStatExp : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Explicit `O(h)` stationary profile `ρ₁`, `c_{±1}`, and ODE uniqueness -/

/-- Unperturbed critical growth parameter `α = γ / 2 - Γ` for `κ = 1` (`subsec:rho-h`). -/
def branchAlpha (Γ γ : ℝ) : ℝ := γ / 2 - Γ

theorem branchAlpha_def (Γ γ : ℝ) : branchAlpha Γ γ = γ / 2 - Γ := rfl

/-- General-normalisation critical growth parameter `α₀ = γ κ / 2 - Γ` (`rem:general-kappa`). -/
def branchAlphaGen (Γ κ γ : ℝ) : ℝ := γ * κ / 2 - Γ

theorem branchAlphaGen_def (Γ κ γ : ℝ) : branchAlphaGen Γ κ γ = γ * κ / 2 - Γ := rfl

@[simp]
theorem branchAlphaGen_one (Γ γ : ℝ) : branchAlphaGen Γ 1 γ = branchAlpha Γ γ := by
  simp [branchAlphaGen, branchAlpha]

/-- First-order cosine amplitude `A = -(2π)⁻¹ α₀ / (α₀² + F²)` for general `κ`. -/
def branchAGen (F Γ κ γ : ℝ) : ℝ :=
  -(2 * π)⁻¹ * (branchAlphaGen Γ κ γ / (branchAlphaGen Γ κ γ ^ 2 + F ^ 2))

theorem branchAGen_def (F Γ κ γ : ℝ) :
    branchAGen F Γ κ γ =
      -(2 * π)⁻¹ * (branchAlphaGen Γ κ γ / (branchAlphaGen Γ κ γ ^ 2 + F ^ 2)) := rfl

/-- First-order sine amplitude `B = (2π)⁻¹ F / (α₀² + F²)` for general `κ`. -/
def branchBGen (F Γ κ γ : ℝ) : ℝ :=
  (2 * π)⁻¹ * (F / (branchAlphaGen Γ κ γ ^ 2 + F ^ 2))

theorem branchBGen_def (F Γ κ γ : ℝ) :
    branchBGen F Γ κ γ = (2 * π)⁻¹ * (F / (branchAlphaGen Γ κ γ ^ 2 + F ^ 2)) := rfl

/-- First-order cosine amplitude `A = -(2π)⁻¹ α / (α² + F²)` (`eq:AB-coeffs`). -/
def branchA (F Γ γ : ℝ) : ℝ := branchAGen F Γ 1 γ

theorem branchA_def (F Γ γ : ℝ) :
    branchA F Γ γ = -(2 * π)⁻¹ * (branchAlpha Γ γ / (branchAlpha Γ γ ^ 2 + F ^ 2)) := by
  rw [branchA, branchAGen_def, branchAlphaGen_one]

/-- First-order sine amplitude `B = (2π)⁻¹ F / (α² + F²)` (`eq:AB-coeffs`). -/
def branchB (F Γ γ : ℝ) : ℝ := branchBGen F Γ 1 γ

theorem branchB_def (F Γ γ : ℝ) :
    branchB F Γ γ = (2 * π)⁻¹ * (F / (branchAlpha Γ γ ^ 2 + F ^ 2)) := by
  rw [branchB, branchBGen_def, branchAlphaGen_one]

/-- Complex Fourier coefficient `c₁ = (A - i B) / 2` of `ρ₁` (`eq:c-pm1`). -/
def branchC1 (F Γ κ γ : ℝ) : ℂ :=
  ((branchAGen F Γ κ γ : ℂ) - Complex.I * (branchBGen F Γ κ γ : ℂ)) / 2

/-- Complex Fourier coefficient `c_{-1} = (A + i B) / 2` of `ρ₁` (`eq:c-pm1`). -/
def branchCNeg1 (F Γ κ γ : ℝ) : ℂ :=
  ((branchAGen F Γ κ γ : ℂ) + Complex.I * (branchBGen F Γ κ γ : ℂ)) / 2

theorem branchC1_def (F Γ κ γ : ℝ) :
    branchC1 F Γ κ γ =
      ((branchAGen F Γ κ γ : ℂ) - Complex.I * (branchBGen F Γ κ γ : ℂ)) / 2 := rfl

theorem branchCNeg1_def (F Γ κ γ : ℝ) :
    branchCNeg1 F Γ κ γ =
      ((branchAGen F Γ κ γ : ℂ) + Complex.I * (branchBGen F Γ κ γ : ℂ)) / 2 := rfl

theorem branchC1_eq {F : ℝ} (hF : F ≠ 0) (Γ κ γ : ℝ) :
    branchC1 F Γ κ γ =
      -((4 * (π : ℂ)) * ((branchAlphaGen Γ κ γ : ℂ) - Complex.I * F))⁻¹ := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hden2 : (branchAlphaGen Γ κ γ : ℂ) - Complex.I * F ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add, zero_sub, Complex.zero_im] at him
    exact hF (neg_eq_zero.mp him)
  have hfact : (branchAlphaGen Γ κ γ : ℂ) ^ 2 + (F : ℂ) ^ 2 =
      ((branchAlphaGen Γ κ γ : ℂ) - Complex.I * F) *
        ((branchAlphaGen Γ κ γ : ℂ) + Complex.I * F) := by
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [branchC1_def, branchAGen_def, branchBGen_def]
  push_cast
  rw [hfact]
  have hden3 : (branchAlphaGen Γ κ γ : ℂ) + Complex.I * F ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add, Complex.zero_im] at him
    exact hF him
  field_simp [hpi, hden2, hden3]
  ring

theorem branchCNeg1_eq {F : ℝ} (hF : F ≠ 0) (Γ κ γ : ℝ) :
    branchCNeg1 F Γ κ γ =
      -((4 * (π : ℂ)) * ((branchAlphaGen Γ κ γ : ℂ) + Complex.I * F))⁻¹ := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hden2 : (branchAlphaGen Γ κ γ : ℂ) + Complex.I * F ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add, Complex.zero_im] at him
    exact hF him
  have hden3 : (branchAlphaGen Γ κ γ : ℂ) - Complex.I * F ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add, zero_sub, Complex.zero_im] at him
    exact hF (neg_eq_zero.mp him)
  have hfact : (branchAlphaGen Γ κ γ : ℂ) ^ 2 + (F : ℂ) ^ 2 =
      ((branchAlphaGen Γ κ γ : ℂ) - Complex.I * F) *
        ((branchAlphaGen Γ κ γ : ℂ) + Complex.I * F) := by
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [branchCNeg1_def, branchAGen_def, branchBGen_def]
  push_cast
  rw [hfact]
  field_simp [hpi, hden2, hden3]
  ring

theorem branchCNeg1_eq_star (F Γ κ γ : ℝ) :
    branchCNeg1 F Γ κ γ = starRingEnd ℂ (branchC1 F Γ κ γ) := by
  rw [branchC1_def, branchCNeg1_def]
  simp only [map_div₀, map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  ring

/-- Explicit first-order stationary density correction `ρ₁(θ) = A cos θ + B sin θ`
(`eq:rho1-explicit`). -/
def branchRho1 (F Γ κ γ : ℝ) : C(AddCircle (2 * π), ℝ) :=
  branchAGen F Γ κ γ • circleCos 1 + branchBGen F Γ κ γ • circleSin 1

@[simp]
theorem branchRho1_coe (F Γ κ γ θ : ℝ) :
    branchRho1 F Γ κ γ (θ : AddCircle (2 * π)) =
      branchAGen F Γ κ γ * Real.cos θ + branchBGen F Γ κ γ * Real.sin θ := by
  simp [branchRho1]

theorem branchRho1_add_pi (F Γ κ γ : ℝ) (θ : AddCircle (2 * π)) :
    branchRho1 F Γ κ γ (θ + (π : AddCircle (2 * π))) = -branchRho1 F Γ κ γ θ := by
  induction θ using QuotientAddGroup.induction_on with | H x =>
  rw [← QuotientAddGroup.mk_add, branchRho1_coe, branchRho1_coe, Real.cos_add_pi,
    Real.sin_add_pi]
  ring

theorem branchRho1_complex_fourier (F Γ κ γ : ℝ) (θ : AddCircle (2 * π)) :
    (branchRho1 F Γ κ γ θ : ℂ) =
      branchC1 F Γ κ γ * fourier (T := 2 * π) 1 θ +
        branchCNeg1 F Γ κ γ * fourier (T := 2 * π) (-1) θ := by
  rw [fourier_two_pi_eq 1, fourier_two_pi_eq (-1)]
  induction θ using QuotientAddGroup.induction_on with | H x =>
  simp only [branchRho1_coe, branchC1_def, branchCNeg1_def, circleCos_coe, circleSin_coe,
    Int.cast_one, Int.cast_neg, one_mul, neg_mul, Real.cos_neg, Real.sin_neg, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_neg]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem integral_branchRho1 (F Γ κ γ : ℝ) :
    ∫ θ : AddCircle (2 * π), branchRho1 F Γ κ γ θ = 0 := by
  have hadd := integral_add (μ := volume)
    (f := fun θ : AddCircle (2 * π) ↦ branchAGen F Γ κ γ * circleCos 1 θ)
    (g := fun θ : AddCircle (2 * π) ↦ branchBGen F Γ κ γ * circleSin 1 θ)
    (((circleCos 1).continuous.const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (((circleSin 1).continuous.const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hfun : ∀ θ : AddCircle (2 * π), branchRho1 F Γ κ γ θ =
      branchAGen F Γ κ γ * circleCos 1 θ + branchBGen F Γ κ γ * circleSin 1 θ := fun θ ↦ by
    simp [branchRho1]
  simp_rw [hfun]
  rw [hadd, integral_const_mul, integral_const_mul, integral_circleCos_int one_ne_zero,
    integral_circleSin_int 1]
  ring

theorem cosMoment_branchRho1 (F Γ κ γ : ℝ) :
    cosMoment 1 (branchRho1 F Γ κ γ) = π * branchAGen F Γ κ γ := by
  rw [cosMoment_def]
  have hcon : ∀ θ : AddCircle (2 * π), circleCos 1 θ * branchRho1 F Γ κ γ θ =
      branchAGen F Γ κ γ * (circleCos 1 θ * circleCos 1 θ) +
        branchBGen F Γ κ γ * (circleCos 1 θ * circleSin 1 θ) := fun θ ↦ by
    simp [branchRho1]; ring
  have hadd := integral_add (μ := volume)
    (f := fun θ : AddCircle (2 * π) ↦ branchAGen F Γ κ γ * (circleCos 1 θ * circleCos 1 θ))
    (g := fun θ : AddCircle (2 * π) ↦ branchBGen F Γ κ γ * (circleCos 1 θ * circleSin 1 θ))
    (((circleCos 1).continuous.mul (circleCos 1).continuous).const_mul _
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (((circleCos 1).continuous.mul (circleSin 1).continuous).const_mul _
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  simp_rw [hcon]
  rw [hadd, integral_const_mul, integral_const_mul]
  have hc := integral_circleCos_mul_circleCos (m := 1) (n := 1) Nat.one_pos Nat.one_pos
  have hcs := integral_circleCos_mul_circleSin 1 1
  simp only [Nat.cast_one, ↓reduceIte] at hc
  rw [hc, hcs, mul_zero, add_zero, mul_comm]

theorem sinMoment_branchRho1 (F Γ κ γ : ℝ) :
    sinMoment 1 (branchRho1 F Γ κ γ) = π * branchBGen F Γ κ γ := by
  rw [sinMoment_def]
  have hcon : ∀ θ : AddCircle (2 * π), circleSin 1 θ * branchRho1 F Γ κ γ θ =
      branchAGen F Γ κ γ * (circleCos 1 θ * circleSin 1 θ) +
        branchBGen F Γ κ γ * (circleSin 1 θ * circleSin 1 θ) := fun θ ↦ by
    simp [branchRho1]; ring
  have hadd := integral_add (μ := volume)
    (f := fun θ : AddCircle (2 * π) ↦ branchAGen F Γ κ γ * (circleCos 1 θ * circleSin 1 θ))
    (g := fun θ : AddCircle (2 * π) ↦ branchBGen F Γ κ γ * (circleSin 1 θ * circleSin 1 θ))
    (((circleCos 1).continuous.mul (circleSin 1).continuous).const_mul _
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (((circleSin 1).continuous.mul (circleSin 1).continuous).const_mul _
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  simp_rw [hcon]
  rw [hadd, integral_const_mul, integral_const_mul]
  have hs := integral_circleSin_mul_circleSin (m := 1) (n := 1) Nat.one_pos Nat.one_pos
  have hcs := integral_circleCos_mul_circleSin 1 1
  simp only [Nat.cast_one, ↓reduceIte] at hs
  rw [hs, hcs, mul_zero, zero_add, mul_comm]

/-- `branchRho1` solves the `O(h)` moment ODE `eq:rho1-ODE-moments` (with general `κ`). -/
theorem branchRho1_ode_moments {F : ℝ} (hF : F ≠ 0) (Γ κ γ θ : ℝ) :
    let ρ₁ : ℝ → ℝ := fun φ ↦ branchRho1 F Γ κ γ (φ : AddCircle (2 * π))
    let ρ₁' := deriv ρ₁
    let ρ₁'' := deriv ρ₁'
    let rc₁ := cosMoment 1 (branchRho1 F Γ κ γ)
    let rs₁ := sinMoment 1 (branchRho1 F Γ κ γ)
    Γ * ρ₁'' θ - F * ρ₁' θ + (γ * κ / (2 * π)) * (rc₁ * Real.cos θ + rs₁ * Real.sin θ) +
      (2 * π)⁻¹ * Real.cos θ = 0 := by
  let A := branchAGen F Γ κ γ
  let B := branchBGen F Γ κ γ
  have hfun : (fun φ : ℝ ↦ branchRho1 F Γ κ γ (φ : AddCircle (2 * π))) =
      fun φ ↦ A * Real.cos φ + B * Real.sin φ := funext fun φ ↦ branchRho1_coe F Γ κ γ φ
  have hd1 : ∀ φ : ℝ, HasDerivAt (fun x : ℝ ↦ A * Real.cos x + B * Real.sin x)
      (-A * Real.sin φ + B * Real.cos φ) φ := fun φ ↦
    (((Real.hasDerivAt_cos φ).const_mul A).add ((Real.hasDerivAt_sin φ).const_mul B)).congr_deriv
      (by ring)
  have hd2 : ∀ φ : ℝ, HasDerivAt (fun x : ℝ ↦ -A * Real.sin x + B * Real.cos x)
      (-A * Real.cos φ - B * Real.sin φ) φ := fun φ ↦
    (((Real.hasDerivAt_sin φ).const_mul (-A)).add ((Real.hasDerivAt_cos φ).const_mul B)).congr_deriv
      (by ring)
  have hder1 : deriv (fun φ : ℝ ↦ branchRho1 F Γ κ γ (φ : AddCircle (2 * π))) =
      fun φ ↦ -A * Real.sin φ + B * Real.cos φ := by
    rw [hfun]; exact funext fun φ ↦ (hd1 φ).deriv
  have hder2 : deriv (deriv (fun φ : ℝ ↦ branchRho1 F Γ κ γ (φ : AddCircle (2 * π)))) θ =
      -A * Real.cos θ - B * Real.sin θ := by
    rw [hder1]; exact (hd2 θ).deriv
  dsimp only
  rw [hder2, hder1, cosMoment_branchRho1, sinMoment_branchRho1]
  have hden : branchAlphaGen Γ κ γ ^ 2 + F ^ 2 ≠ 0 := by positivity
  dsimp only [A, B]
  rw [branchAGen_def, branchBGen_def, branchAlphaGen_def]
  field_simp [Real.pi_ne_zero, hden]
  ring

/-- `branchRho1` solves the simplified `O(h)` ODE `eq:rho1-ODE` (with general `κ`). -/
theorem branchRho1_ode {F : ℝ} (hF : F ≠ 0) (Γ κ γ θ : ℝ) :
    let ρ₁ : ℝ → ℝ := fun φ ↦ branchRho1 F Γ κ γ (φ : AddCircle (2 * π))
    let ρ₁' := deriv ρ₁
    let ρ₁'' := deriv ρ₁'
    Γ * ρ₁'' θ - F * ρ₁' θ + (γ * κ / 2) * ρ₁ θ + (2 * π)⁻¹ * Real.cos θ = 0 := by
  have h := branchRho1_ode_moments hF Γ κ γ θ
  dsimp only at h ⊢
  rw [cosMoment_branchRho1, sinMoment_branchRho1] at h
  rw [branchRho1_coe]
  convert h using 1
  field_simp [Real.pi_ne_zero]

private theorem fourierCoeff_of_hasDerivAt_real {u u' : ℝ → ℝ}
    (hu_per : Function.Periodic u (2 * π)) (hu'_per : Function.Periodic u' (2 * π))
    (hu_der : ∀ θ, HasDerivAt u (u' θ) θ) (hu'_cont : Continuous u') (n : ℤ) :
    fourierCoeff (fun θ : AddCircle (2 * π) ↦ (hu_per.lift θ : ℂ)) n =
      if n = 0 then (2 * π : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), (u θ : ℂ)
      else (Complex.I * (n : ℂ))⁻¹ *
        fourierCoeff (fun θ : AddCircle (2 * π) ↦ (hu'_per.lift θ : ℂ)) n := by
  let U : C(AddCircle (2 * π), ℂ) :=
    { toFun := fun θ ↦ (hu_per.lift θ : ℂ)
      continuous_toFun := Complex.continuous_ofReal.comp (continuous_coinduced_dom.mpr <| by
        change Continuous fun θ : ℝ ↦ hu_per.lift (θ : AddCircle (2 * π))
        simpa only [Function.Periodic.lift_coe] using
          continuous_iff_continuousAt.mpr fun θ ↦ (hu_der θ).continuousAt) }
  let U' : C(AddCircle (2 * π), ℂ) :=
    { toFun := fun θ ↦ (hu'_per.lift θ : ℂ)
      continuous_toFun := Complex.continuous_ofReal.comp (continuous_coinduced_dom.mpr <| by
        change Continuous fun θ : ℝ ↦ hu'_per.lift (θ : AddCircle (2 * π))
        simpa only [Function.Periodic.lift_coe] using hu'_cont) }
  have hder : ∀ θ : ℝ, HasDerivAt (fun x : ℝ ↦ U (x : AddCircle (2 * π)))
      (U' (θ : AddCircle (2 * π))) θ := fun θ ↦ by
    have heq : (fun x : ℝ ↦ U (x : AddCircle (2 * π))) = fun x ↦ (u x : ℂ) := funext fun x ↦ by
      simp [U]
    simpa only [U', ContinuousMap.coe_mk, Function.Periodic.lift_coe, heq] using
      (hu_der θ).ofReal_comp
  have hf := TauCeti.fourierCoeff_of_hasDerivAt (T := 2 * π) hder U'.continuous n
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [↓reduceIte]
    change fourierCoeff U 0 = _
    rw [fourierCoeff_eq_intervalIntegral U 0 0, zero_add]
    simp only [U, ContinuousMap.coe_mk, Function.Periodic.lift_coe, neg_zero, fourier_zero,
      one_smul, Complex.real_smul, one_div]
  · simp only [hn, ↓reduceIte]
    have hfac : (2 * (π : ℂ) * Complex.I * (n : ℂ) / ((2 * π : ℝ) : ℂ)) = Complex.I * n := by
      push_cast; field_simp [hpi]
    have hic : Complex.I * (n : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
    rw [hfac] at hf
    change fourierCoeff U' n = (Complex.I * (n : ℂ)) * fourierCoeff U n at hf
    change fourierCoeff U n = (Complex.I * (n : ℂ))⁻¹ * fourierCoeff U' n
    rw [hf, inv_mul_cancel_left₀ hic]

/-- Uniqueness of the `2π`-periodic mean-zero `C²` solution to `eq:rho1-ODE-moments` for
`F ≠ 0` and `0 < Γ`. -/
theorem eq_branchRho1_of_ode {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : 0 < Γ) (κ γ : ℝ)
    {ρ ρ' ρ'' : ℝ → ℝ} (hper : Function.Periodic ρ (2 * π))
    (hder : ∀ θ, HasDerivAt ρ (ρ' θ) θ) (hder' : ∀ θ, HasDerivAt ρ' (ρ'' θ) θ)
    (hcont'' : Continuous ρ'') (hmean : ∫ θ in (0 : ℝ)..(2 * π), ρ θ = 0)
    (hode : ∀ θ : ℝ,
      let rc₁ := ∫ φ in (0 : ℝ)..(2 * π), Real.cos φ * ρ φ
      let rs₁ := ∫ φ in (0 : ℝ)..(2 * π), Real.sin φ * ρ φ;
      Γ * ρ'' θ - F * ρ' θ + (γ * κ / (2 * π)) * (rc₁ * Real.cos θ + rs₁ * Real.sin θ) +
        (2 * π)⁻¹ * Real.cos θ = 0) :
    ∀ θ : ℝ, ρ θ = branchRho1 F Γ κ γ (θ : AddCircle (2 * π)) := by
  let u : ℝ → ℝ := fun θ ↦ ρ θ - branchRho1 F Γ κ γ (θ : AddCircle (2 * π))
  let A := branchAGen F Γ κ γ
  let B := branchBGen F Γ κ γ
  let u' : ℝ → ℝ := fun θ ↦ ρ' θ - (-A * Real.sin θ + B * Real.cos θ)
  let u'' : ℝ → ℝ := fun θ ↦ ρ'' θ - (-A * Real.cos θ - B * Real.sin θ)
  have hu_per : Function.Periodic u (2 * π) := fun θ ↦ by
    simp [u, hper θ]
  have hρ'_per : Function.Periodic ρ' (2 * π) := fun x ↦ by
    have h1 : deriv ρ (x + 2 * π) = ρ' (x + 2 * π) := (hder (x + 2 * π)).deriv
    have h2 : deriv ρ x = ρ' x := (hder x).deriv
    have hshift : deriv (fun t ↦ ρ (t + 2 * π)) x = deriv ρ (x + 2 * π) :=
      deriv_comp_add_const ρ (2 * π) x
    have hfun : (fun t ↦ ρ (t + 2 * π)) = ρ := funext hper
    rw [hfun, h2] at hshift
    linarith
  have hu'_per : Function.Periodic u' (2 * π) := fun θ ↦ by
    simp [u', hρ'_per θ, Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hρ''_per : Function.Periodic ρ'' (2 * π) := fun x ↦ by
    have h1 : deriv ρ' (x + 2 * π) = ρ'' (x + 2 * π) := (hder' (x + 2 * π)).deriv
    have h2 : deriv ρ' x = ρ'' x := (hder' x).deriv
    have hshift : deriv (fun t ↦ ρ' (t + 2 * π)) x = deriv ρ' (x + 2 * π) :=
      deriv_comp_add_const ρ' (2 * π) x
    have hfun : (fun t ↦ ρ' (t + 2 * π)) = ρ' := funext hρ'_per
    rw [hfun, h2] at hshift
    linarith
  have hu''_per : Function.Periodic u'' (2 * π) := fun θ ↦ by
    simp [u'', hρ''_per θ, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hu_der : ∀ θ, HasDerivAt u (u' θ) θ := fun θ ↦ by
    have hb : HasDerivAt (fun x : ℝ ↦ branchRho1 F Γ κ γ (x : AddCircle (2 * π)))
        (-A * Real.sin θ + B * Real.cos θ) θ := by
      have hcon : (fun x : ℝ ↦ branchRho1 F Γ κ γ (x : AddCircle (2 * π))) =
          fun x ↦ A * Real.cos x + B * Real.sin x := funext (branchRho1_coe F Γ κ γ)
      rw [hcon]
      exact (((Real.hasDerivAt_cos θ).const_mul A).add
        ((Real.hasDerivAt_sin θ).const_mul B)).congr_deriv (by ring)
    exact (hder θ).sub hb
  have hu'_der : ∀ θ, HasDerivAt u' (u'' θ) θ := fun θ ↦
    (hder' θ).sub ((((Real.hasDerivAt_sin θ).const_mul (-A)).add
      ((Real.hasDerivAt_cos θ).const_mul B)).congr_deriv (by ring))
  have hu'_cont : Continuous u' :=
    continuous_iff_continuousAt.mpr fun θ ↦ (hu'_der θ).continuousAt
  have hu''_cont : Continuous u'' :=
    hcont''.sub (((Real.continuous_cos.const_mul (-A)).sub (Real.continuous_sin.const_mul B)))
  have hrc1 : ∫ φ in (0 : ℝ)..(2 * π), Real.cos φ *
      branchRho1 F Γ κ γ (φ : AddCircle (2 * π)) = π * A := by
    have h := cosMoment_branchRho1 F Γ κ γ
    rw [cosMoment_eq_intervalIntegral] at h
    simpa only [Int.cast_one, one_mul] using h
  have hrs1 : ∫ φ in (0 : ℝ)..(2 * π), Real.sin φ *
      branchRho1 F Γ κ γ (φ : AddCircle (2 * π)) = π * B := by
    have h := sinMoment_branchRho1 F Γ κ γ
    rw [sinMoment_eq_intervalIntegral] at h
    simpa only [Int.cast_one, one_mul] using h
  have hrc_u : ∫ φ in (0 : ℝ)..(2 * π), Real.cos φ * u φ =
      (∫ φ in (0 : ℝ)..(2 * π), Real.cos φ * ρ φ) - π * A := by
    have hcon : ∀ φ : ℝ, Real.cos φ * u φ =
        Real.cos φ * ρ φ - Real.cos φ * branchRho1 F Γ κ γ (φ : AddCircle (2 * π)) := fun φ ↦ by
      simp [u, mul_sub]
    have hsub := intervalIntegral.integral_sub (μ := volume) (a := 0) (b := 2 * π)
      (f := fun φ : ℝ ↦ Real.cos φ * ρ φ)
      (g := fun φ : ℝ ↦ Real.cos φ * branchRho1 F Γ κ γ (φ : AddCircle (2 * π)))
      ((Real.continuous_cos.mul (continuous_iff_continuousAt.mpr fun θ ↦
        (hder θ).continuousAt)).intervalIntegrable 0 (2 * π))
      ((Real.continuous_cos.mul ((branchRho1 F Γ κ γ).continuous.comp
        (AddCircle.continuous_mk' (2 * π)))).intervalIntegrable 0 (2 * π))
    simp_rw [hcon]
    exact hsub.trans (by rw [hrc1])
  have hrs_u : ∫ φ in (0 : ℝ)..(2 * π), Real.sin φ * u φ =
      (∫ φ in (0 : ℝ)..(2 * π), Real.sin φ * ρ φ) - π * B := by
    have hcon : ∀ φ : ℝ, Real.sin φ * u φ =
        Real.sin φ * ρ φ - Real.sin φ * branchRho1 F Γ κ γ (φ : AddCircle (2 * π)) := fun φ ↦ by
      simp [u, mul_sub]
    have hsub := intervalIntegral.integral_sub (μ := volume) (a := 0) (b := 2 * π)
      (f := fun φ : ℝ ↦ Real.sin φ * ρ φ)
      (g := fun φ : ℝ ↦ Real.sin φ * branchRho1 F Γ κ γ (φ : AddCircle (2 * π)))
      ((Real.continuous_sin.mul (continuous_iff_continuousAt.mpr fun θ ↦
        (hder θ).continuousAt)).intervalIntegrable 0 (2 * π))
      ((Real.continuous_sin.mul ((branchRho1 F Γ κ γ).continuous.comp
        (AddCircle.continuous_mk' (2 * π)))).intervalIntegrable 0 (2 * π))
    simp_rw [hcon]
    exact hsub.trans (by rw [hrs1])
  let rcU := ∫ φ in (0 : ℝ)..(2 * π), Real.cos φ * u φ
  let rsU := ∫ φ in (0 : ℝ)..(2 * π), Real.sin φ * u φ
  have hode_u : ∀ θ : ℝ, Γ * u'' θ - F * u' θ +
      (γ * κ / (2 * π)) * (rcU * Real.cos θ + rsU * Real.sin θ) = 0 := fun θ ↦ by
    have h1 := hode θ
    have h2 := branchRho1_ode_moments hF Γ κ γ θ
    have hder_b : deriv (fun φ : ℝ ↦ branchRho1 F Γ κ γ (φ : AddCircle (2 * π))) =
        fun φ ↦ -A * Real.sin φ + B * Real.cos φ := by
      have hcon : (fun x : ℝ ↦ branchRho1 F Γ κ γ (x : AddCircle (2 * π))) =
          fun x ↦ A * Real.cos x + B * Real.sin x := funext (branchRho1_coe F Γ κ γ)
      rw [hcon]
      exact funext fun φ ↦ (((Real.hasDerivAt_cos φ).const_mul A).add
        ((Real.hasDerivAt_sin φ).const_mul B)).congr_deriv (by ring) |>.deriv
    have hder2_b : deriv (deriv (fun φ : ℝ ↦ branchRho1 F Γ κ γ (φ : AddCircle (2 * π)))) θ =
        -A * Real.cos θ - B * Real.sin θ := by
      rw [hder_b]
      exact ((((Real.hasDerivAt_sin θ).const_mul (-A)).add
        ((Real.hasDerivAt_cos θ).const_mul B)).congr_deriv (by ring)).deriv
    dsimp only at h1 h2
    rw [hder2_b, hder_b, cosMoment_branchRho1, sinMoment_branchRho1] at h2
    dsimp only [u'', u', rcU, rsU]
    rw [hrc_u, hrs_u]
    linear_combination h1 - h2
  let Uc : AddCircle (2 * π) → ℂ := fun θ ↦ (hu_per.lift θ : ℂ)
  let Uc' : AddCircle (2 * π) → ℂ := fun θ ↦ (hu'_per.lift θ : ℂ)
  let Uc'' : AddCircle (2 * π) → ℂ := fun θ ↦ (hu''_per.lift θ : ℂ)
  have hUc_cont : Continuous Uc :=
    Complex.continuous_ofReal.comp (continuous_coinduced_dom.mpr <| by
      change Continuous fun θ : ℝ ↦ hu_per.lift (θ : AddCircle (2 * π))
      simpa only [Function.Periodic.lift_coe] using
        continuous_iff_continuousAt.mpr fun θ ↦ (hu_der θ).continuousAt)
  have hUc'_cont : Continuous Uc' :=
    Complex.continuous_ofReal.comp (continuous_coinduced_dom.mpr <| by
      change Continuous fun θ : ℝ ↦ hu'_per.lift (θ : AddCircle (2 * π))
      simpa only [Function.Periodic.lift_coe] using hu'_cont)
  have hUc''_cont : Continuous Uc'' :=
    Complex.continuous_ofReal.comp (continuous_coinduced_dom.mpr <| by
      change Continuous fun θ : ℝ ↦ hu''_per.lift (θ : AddCircle (2 * π))
      simpa only [Function.Periodic.lift_coe] using hu''_cont)
  have hfc_zero : fourierCoeff Uc 0 = 0 := by
    change fourierCoeff (fun θ : AddCircle (2 * π) ↦ (hu_per.lift θ : ℂ)) 0 = 0
    rw [fourierCoeff_of_hasDerivAt_real hu_per hu'_per hu_der hu'_cont 0]
    simp only [↓reduceIte]
    have hm_u : ∫ θ in (0 : ℝ)..(2 * π), u θ = 0 := by
      have hmb : ∫ θ in (0 : ℝ)..(2 * π), branchRho1 F Γ κ γ (θ : AddCircle (2 * π)) = 0 := by
        have h := integral_branchRho1 F Γ κ γ
        rwa [← AddCircle.intervalIntegral_preimage (2 * π) 0, zero_add] at h
      have hsub := intervalIntegral.integral_sub (μ := volume) (a := 0) (b := 2 * π)
        (f := ρ) (g := fun θ : ℝ ↦ branchRho1 F Γ κ γ (θ : AddCircle (2 * π)))
        ((continuous_iff_continuousAt.mpr fun θ ↦ (hder θ).continuousAt).intervalIntegrable
          0 (2 * π))
        (((branchRho1 F Γ κ γ).continuous.comp (AddCircle.continuous_mk' (2 * π)))
          |>.intervalIntegrable 0 (2 * π))
      exact hsub.trans (by rw [hmean, hmb, sub_zero])
    rw [intervalIntegral.integral_ofReal, hm_u, Complex.ofReal_zero, mul_zero]
  have hfc_other : ∀ n : ℤ, n ≠ 1 → n ≠ -1 → fourierCoeff Uc n = 0 := by
    intro n hn1 hnn1
    rcases eq_or_ne n 0 with rfl | hn0
    · exact hfc_zero
    · have hder_u' : ∀ θ : ℝ, HasDerivAt (fun x : ℝ ↦ Uc' (x : AddCircle (2 * π)))
          (Uc'' (θ : AddCircle (2 * π))) θ := fun θ ↦ by
        have heq : (fun x : ℝ ↦ Uc' (x : AddCircle (2 * π))) = fun x ↦ (u' x : ℂ) :=
          funext fun x ↦ by simp [Uc']
        simpa only [Uc'', Function.Periodic.lift_coe, heq] using (hu'_der θ).ofReal_comp
      have hder_u : ∀ θ : ℝ, HasDerivAt (fun x : ℝ ↦ Uc (x : AddCircle (2 * π)))
          (Uc' (θ : AddCircle (2 * π))) θ := fun θ ↦ by
        have heq : (fun x : ℝ ↦ Uc (x : AddCircle (2 * π))) = fun x ↦ (u x : ℂ) :=
          funext fun x ↦ by simp [Uc]
        simpa only [Uc', Function.Periodic.lift_coe, heq] using (hu_der θ).ofReal_comp
      have hfc_u' := TauCeti.fourierCoeff_of_hasDerivAt (T := 2 * π) hder_u hUc'_cont n
      have hfc_u'' := TauCeti.fourierCoeff_of_hasDerivAt (T := 2 * π) hder_u' hUc''_cont n
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hfac : (2 * (π : ℂ) * Complex.I * (n : ℂ) / ((2 * π : ℝ) : ℂ)) = Complex.I * n := by
        push_cast; field_simp [hpi]
      rw [hfac] at hfc_u' hfc_u''
      have hode_c : (fun θ : AddCircle (2 * π) ↦ (Γ : ℂ) * Uc'' θ - (F : ℂ) * Uc' θ) =
          fun θ ↦ -(((γ * κ / (2 * π) : ℝ) : ℂ) *
            ((rcU : ℂ) * (circleCos 1 θ : ℂ) + (rsU : ℂ) * (circleSin 1 θ : ℂ))) := by
        ext θ
        induction θ using QuotientAddGroup.induction_on with | H x =>
        simp only [Uc'', Uc', Function.Periodic.lift_coe, circleCos_coe, circleSin_coe,
          Int.cast_one, one_mul]
        have h0 := congrArg (fun r : ℝ ↦ (r : ℂ)) (hode_u x)
        push_cast at h0 ⊢
        linear_combination h0
      have hfc_rhs : fourierCoeff (fun θ : AddCircle (2 * π) ↦ -(((γ * κ / (2 * π) : ℝ) : ℂ) *
          ((rcU : ℂ) * (circleCos 1 θ : ℂ) + (rsU : ℂ) * (circleSin 1 θ : ℂ)))) n = 0 := by
        have hcos_f : ∀ θ : AddCircle (2 * π), (circleCos 1 θ : ℂ) =
            (fourier (T := 2 * π) 1 θ + fourier (T := 2 * π) (-1) θ) / 2 := fun θ ↦ by
          rw [fourier_two_pi_eq 1, fourier_two_pi_eq (-1)]
          induction θ using QuotientAddGroup.induction_on with | H x =>
          simp only [circleCos_coe, circleSin_coe, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
            Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
          ring
        have hsin_f : ∀ θ : AddCircle (2 * π), (circleSin 1 θ : ℂ) =
            (fourier (T := 2 * π) 1 θ - fourier (T := 2 * π) (-1) θ) / (2 * Complex.I) :=
          circleSin_one_eq_fourier
        let d1 : ℂ :=
          -(((γ * κ / (2 * π) : ℝ) : ℂ) * ((rcU : ℂ) / 2 + (rsU : ℂ) / (2 * Complex.I)))
        let dNeg1 : ℂ :=
          -(((γ * κ / (2 * π) : ℝ) : ℂ) * ((rcU : ℂ) / 2 - (rsU : ℂ) / (2 * Complex.I)))
        have hcomb : (fun θ : AddCircle (2 * π) ↦ -(((γ * κ / (2 * π) : ℝ) : ℂ) *
              ((rcU : ℂ) * (circleCos 1 θ : ℂ) + (rsU : ℂ) * (circleSin 1 θ : ℂ)))) =
            d1 • (fourier (T := 2 * π) 1 : AddCircle (2 * π) → ℂ) +
              dNeg1 • (fourier (T := 2 * π) (-1) : AddCircle (2 * π) → ℂ) := by
          ext θ
          rw [hcos_f θ, hsin_f θ]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, d1, dNeg1]
          ring
        have hadd_f := congrFun (fourierCoeff.add (T := 2 * π)
          (((fourier (T := 2 * π) 1).continuous.const_smul d1).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (((fourier (T := 2 * π) (-1)).continuous.const_smul dNeg1).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))) n
        rw [hcomb, hadd_f, Pi.add_apply, fourierCoeff.const_smul, fourierCoeff.const_smul,
          fourierCoeff_fourier, fourierCoeff_fourier, Pi.single_eq_of_ne hn1,
          Pi.single_eq_of_ne hnn1, smul_zero, smul_zero, add_zero]
      have hfc_lhs :
          fourierCoeff (fun θ : AddCircle (2 * π) ↦ (Γ : ℂ) * Uc'' θ - (F : ℂ) * Uc' θ) n =
            (-((Γ : ℂ) * (n : ℂ) ^ 2 + Complex.I * (n : ℂ) * (F : ℂ))) * fourierCoeff Uc n := by
        have hfun : (fun θ ↦ (Γ : ℂ) * Uc'' θ - (F : ℂ) * Uc' θ) =
            (Γ : ℂ) • Uc'' + (-F : ℂ) • Uc' := by
          ext θ; simp; ring
        have hadd := congrFun (fourierCoeff.add (T := 2 * π)
          ((hUc''_cont.const_smul (Γ : ℂ)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((hUc'_cont.const_smul (-F : ℂ)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))) n
        rw [hfun, hadd, Pi.add_apply, fourierCoeff.const_smul, fourierCoeff.const_smul,
          hfc_u'', hfc_u']
        simp only [smul_eq_mul]
        ring_nf
        rw [Complex.I_sq]
        ring
      have hprod :
          (-((Γ : ℂ) * (n : ℂ) ^ 2 + Complex.I * (n : ℂ) * (F : ℂ))) * fourierCoeff Uc n = 0 := by
        rw [← hfc_lhs, hode_c, hfc_rhs]
      have hne : -((Γ : ℂ) * (n : ℂ) ^ 2 + Complex.I * (n : ℂ) * (F : ℂ)) ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        rw [show -((Γ : ℂ) * (n : ℂ) ^ 2 + Complex.I * (n : ℂ) * (F : ℂ)) =
            ((-(Γ * (n : ℝ) ^ 2) : ℝ) : ℂ) + Complex.I * ((-((n : ℝ) * F) : ℝ) : ℂ) by
              push_cast; ring] at hre
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero, Complex.zero_re] at hre
        have hn0' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn0
        linarith [mul_pos hΓ (sq_pos_of_ne_zero hn0')]
      exact (mul_eq_zero.mp hprod).resolve_left hne
  let Au : ℝ := (fourierCoeff Uc 1 + fourierCoeff Uc (-1)).re
  let Bu : ℝ := (Complex.I * (fourierCoeff Uc 1 - fourierCoeff Uc (-1))).re
  let Vc : AddCircle (2 * π) → ℂ := fun θ ↦
    ((Au * circleCos 1 θ + Bu * circleSin 1 θ : ℝ) : ℂ)
  have hVc_eq : Vc = fourierCoeff Uc 1 • (fourier (T := 2 * π) 1 : AddCircle (2 * π) → ℂ) +
      fourierCoeff Uc (-1) • (fourier (T := 2 * π) (-1) : AddCircle (2 * π) → ℂ) := by
    have hconj : fourierCoeff Uc (-1) = starRingEnd ℂ (fourierCoeff Uc 1) := by
      rw [fourierCoeff_eq_intervalIntegral Uc 1 0, fourierCoeff_eq_intervalIntegral Uc (-1) 0]
      simp only [zero_add, neg_neg, Complex.real_smul, map_mul, Complex.conj_ofReal,
        ← intervalIntegral.intervalIntegral_conj]
      congr 1
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hfu : fourier (T := 2 * π) (1 : ℤ) (t : AddCircle (2 * π)) =
          starRingEnd ℂ (fourier (T := 2 * π) (-1 : ℤ) (t : AddCircle (2 * π))) := by
        rw [fourier_two_pi_eq 1, fourier_two_pi_eq (-1)]
        simp only [circleCos_coe, circleSin_coe, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
          Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, map_add, map_neg, map_mul,
          Complex.conj_ofReal, Complex.conj_I]
        ring
      simp only [smul_eq_mul, hfu, Uc, Function.Periodic.lift_coe, map_mul, Complex.conj_ofReal]
    ext θ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [fourier_two_pi_eq 1, fourier_two_pi_eq (-1)]
    induction θ using QuotientAddGroup.induction_on with | H x =>
    simp only [Vc, Au, Bu, circleCos_coe, circleSin_coe, Int.cast_one, Int.cast_neg, one_mul,
      neg_mul, Real.cos_neg, Real.sin_neg, hconj]
    set z := fourierCoeff Uc 1
    apply Complex.ext <;> simp <;> ring
  have hVc_cont : Continuous Vc := by
    rw [hVc_eq]
    exact ((fourier (T := 2 * π) 1).continuous.const_smul _).add
      ((fourier (T := 2 * π) (-1)).continuous.const_smul _)
  have hae : Uc =ᵐ[AddCircle.haarAddCircle (T := 2 * π)] Vc := by
    have hUc_int : Integrable Uc (AddCircle.haarAddCircle (T := 2 * π)) :=
      hUc_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hVc_int : Integrable Vc (AddCircle.haarAddCircle (T := 2 * π)) :=
      hVc_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine Integrable.ae_eq_of_forall_fourierCoeff_eq hUc_int hVc_int fun n ↦ ?_
    have hadd_v := congrFun (fourierCoeff.add (T := 2 * π)
      (((fourier (T := 2 * π) 1).continuous.const_smul (fourierCoeff Uc 1))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (((fourier (T := 2 * π) (-1)).continuous.const_smul (fourierCoeff Uc (-1)))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))) n
    rw [hVc_eq, hadd_v, Pi.add_apply, fourierCoeff.const_smul, fourierCoeff.const_smul,
      fourierCoeff_fourier, fourierCoeff_fourier]
    rcases eq_or_ne n 1 with rfl | hn1
    · simp
    · rcases eq_or_ne n (-1) with rfl | hnn1
      · simp
      · rw [Pi.single_eq_of_ne hn1, Pi.single_eq_of_ne hnn1, smul_zero, smul_zero,
          add_zero, hfc_other n hn1 hnn1]
  have hu_eq : ∀ θ : ℝ, u θ = Au * Real.cos θ + Bu * Real.sin θ := fun θ ↦ by
    have heq := (hUc_cont.ae_eq_iff_eq AddCircle.haarAddCircle hVc_cont).mp hae
    have hpt := congrFun heq (θ : AddCircle (2 * π))
    simp only [Uc, Vc, Function.Periodic.lift_coe, circleCos_coe, circleSin_coe, Int.cast_one,
      one_mul, Complex.ofReal_inj] at hpt
    exact hpt
  have hrcU_val : rcU = π * Au := by
    dsimp only [rcU]
    simp_rw [hu_eq]
    have hcos_sq : ∫ φ in (0 : ℝ)..(2 * π), Real.cos φ * Real.cos φ = π := by
      have h := integral_circleCos_mul_circleCos (m := 1) (n := 1) Nat.one_pos Nat.one_pos
      rw [← AddCircle.intervalIntegral_preimage (2 * π) 0] at h
      simpa using h
    have hcos_sin : ∫ φ in (0 : ℝ)..(2 * π), Real.cos φ * Real.sin φ = 0 := by
      have h := integral_circleCos_mul_circleSin 1 1
      rw [← AddCircle.intervalIntegral_preimage (2 * π) 0] at h
      simpa using h
    have hcon : ∀ φ : ℝ, Real.cos φ * (Au * Real.cos φ + Bu * Real.sin φ) =
        Au * (Real.cos φ * Real.cos φ) + Bu * (Real.cos φ * Real.sin φ) := fun φ ↦ by ring
    have hadd := intervalIntegral.integral_add (μ := volume) (a := 0) (b := 2 * π)
      (f := fun φ : ℝ ↦ Au * (Real.cos φ * Real.cos φ))
      (g := fun φ : ℝ ↦ Bu * (Real.cos φ * Real.sin φ))
      ((Real.continuous_cos.mul Real.continuous_cos).const_mul Au |>.intervalIntegrable 0 (2 * π))
      ((Real.continuous_cos.mul Real.continuous_sin).const_mul Bu |>.intervalIntegrable 0 (2 * π))
    simp_rw [hcon]
    exact hadd.trans (by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hcos_sq, hcos_sin, mul_zero, add_zero, mul_comm])
  have hrsU_val : rsU = π * Bu := by
    dsimp only [rsU]
    simp_rw [hu_eq]
    have hsin_sq : ∫ φ in (0 : ℝ)..(2 * π), Real.sin φ * Real.sin φ = π := by
      have h := integral_circleSin_mul_circleSin (m := 1) (n := 1) Nat.one_pos Nat.one_pos
      rw [← AddCircle.intervalIntegral_preimage (2 * π) 0] at h
      simpa using h
    have hcos_sin : ∫ φ in (0 : ℝ)..(2 * π), Real.cos φ * Real.sin φ = 0 := by
      have h := integral_circleCos_mul_circleSin 1 1
      rw [← AddCircle.intervalIntegral_preimage (2 * π) 0] at h
      simpa using h
    have hcon : ∀ φ : ℝ, Real.sin φ * (Au * Real.cos φ + Bu * Real.sin φ) =
        Au * (Real.cos φ * Real.sin φ) + Bu * (Real.sin φ * Real.sin φ) := fun φ ↦ by ring
    have hadd := intervalIntegral.integral_add (μ := volume) (a := 0) (b := 2 * π)
      (f := fun φ : ℝ ↦ Au * (Real.cos φ * Real.sin φ))
      (g := fun φ : ℝ ↦ Bu * (Real.sin φ * Real.sin φ))
      ((Real.continuous_cos.mul Real.continuous_sin).const_mul Au |>.intervalIntegrable 0 (2 * π))
      ((Real.continuous_sin.mul Real.continuous_sin).const_mul Bu |>.intervalIntegrable 0 (2 * π))
    simp_rw [hcon]
    exact hadd.trans (by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hcos_sin, hsin_sq, mul_zero, zero_add, mul_comm])
  have hu'_eq : ∀ θ : ℝ, u' θ = -Au * Real.sin θ + Bu * Real.cos θ := fun θ ↦ by
    have hfun : u = fun x ↦ Au * Real.cos x + Bu * Real.sin x := funext hu_eq
    have hd : HasDerivAt u (-Au * Real.sin θ + Bu * Real.cos θ) θ := by
      rw [hfun]
      exact (((Real.hasDerivAt_cos θ).const_mul Au).add
        ((Real.hasDerivAt_sin θ).const_mul Bu)).congr_deriv (by ring)
    exact (hu_der θ).unique hd
  have hu''_eq : ∀ θ : ℝ, u'' θ = -Au * Real.cos θ - Bu * Real.sin θ := fun θ ↦ by
    have hfun : u' = fun x ↦ -Au * Real.sin x + Bu * Real.cos x := funext hu'_eq
    have hd : HasDerivAt u' (-Au * Real.cos θ - Bu * Real.sin θ) θ := by
      rw [hfun]
      exact (((Real.hasDerivAt_sin θ).const_mul (-Au)).add
        ((Real.hasDerivAt_cos θ).const_mul Bu)).congr_deriv (by ring)
    exact (hu'_der θ).unique hd
  have hsys : ∀ θ : ℝ, (branchAlphaGen Γ κ γ * Au - F * Bu) * Real.cos θ +
      (F * Au + branchAlphaGen Γ κ γ * Bu) * Real.sin θ = 0 := fun θ ↦ by
    have h0 := hode_u θ
    rw [hu''_eq θ, hu'_eq θ, hrcU_val, hrsU_val] at h0
    rw [branchAlphaGen_def]
    field_simp [Real.pi_ne_zero] at h0 ⊢
    linear_combination h0
  have heq1 : branchAlphaGen Γ κ γ * Au - F * Bu = 0 := by
    have h0 := hsys 0
    simp only [Real.cos_zero, mul_one, Real.sin_zero, mul_zero, add_zero] at h0
    exact h0
  have heq2 : F * Au + branchAlphaGen Γ κ γ * Bu = 0 := by
    have h0 := hsys (π / 2)
    simp only [Real.cos_pi_div_two, mul_zero, Real.sin_pi_div_two, mul_one, zero_add] at h0
    exact h0
  have hsq_sum : (branchAlphaGen Γ κ γ ^ 2 + F ^ 2) * (Au ^ 2 + Bu ^ 2) = 0 := by
    have hcalc : (branchAlphaGen Γ κ γ ^ 2 + F ^ 2) * (Au ^ 2 + Bu ^ 2) =
        (branchAlphaGen Γ κ γ * Au - F * Bu) ^ 2 +
          (F * Au + branchAlphaGen Γ κ γ * Bu) ^ 2 := by ring
    rw [hcalc, heq1, heq2]; ring
  have hden : branchAlphaGen Γ κ γ ^ 2 + F ^ 2 ≠ 0 := by positivity
  have hAB0 : Au ^ 2 + Bu ^ 2 = 0 := (mul_eq_zero.mp hsq_sum).resolve_left hden
  have hAu : Au = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg Au, sq_nonneg Bu])
  have hBu : Bu = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg Au, sq_nonneg Bu])
  intro θ
  have h1 := hu_eq θ
  rw [hAu, hBu, zero_mul, zero_mul, add_zero] at h1
  exact sub_eq_zero.mp h1

/-! ### First and second `h`-derivatives of `branchMomentsℂ` at `h = 0` -/

/-- Exact `O(h)` moment coefficient vector `(r_{c,1}, r_{s,1})` as a function of `γ : ℂ`. -/
def branchMoments1ℂ (F Γ κ : ℝ) (γ : ℂ) : ℂ × ℂ :=
  let α₀ : ℂ := γ * (κ : ℂ) / 2 - (Γ : ℂ)
  (-α₀ / (2 * (α₀ ^ 2 + (F : ℂ) ^ 2)), (F : ℂ) / (2 * (α₀ ^ 2 + (F : ℂ) ^ 2)))

theorem branchMoments1ℂ_ofReal (F Γ κ γ : ℝ) :
    branchMoments1ℂ F Γ κ (γ : ℂ) =
      (((cosMoment 1 (branchRho1 F Γ κ γ) : ℝ) : ℂ),
       ((sinMoment 1 (branchRho1 F Γ κ γ) : ℝ) : ℂ)) := by
  rw [branchMoments1ℂ, cosMoment_branchRho1, sinMoment_branchRho1, branchAGen_def,
    branchBGen_def, branchAlphaGen_def]
  ext
  · simp
    field_simp [Real.pi_ne_zero]
    ring
  · simp
    field_simp [Real.pi_ne_zero]

theorem hasDerivAt_branchMomentsℂ_h {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∀ᶠ γ : ℝ in 𝓝 γ₀,
      HasDerivAt (fun h : ℂ ↦ branchMomentsℂ F hF hΓ κ γ₀ (h, (γ : ℂ)))
        (branchMoments1ℂ F Γ κ (γ : ℂ)) 0 := by
  have hev_sol := branchMomentsℂ_eventually_zero hF hΓ κ γ₀
  have h0h := branchMomentsℂ_zero_h hF hΓ κ γ₀
  have han := branchMomentsℂ_analyticAt hF hΓ κ γ₀
  have hev_an : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, (γ₀ : ℂ)),
      AnalyticAt ℂ (branchMomentsℂ F hF hΓ κ γ₀) p := han.eventually_analyticAt
  have hmap : Tendsto (fun γ : ℝ ↦ ((0 : ℂ), (γ : ℂ))) (𝓝 γ₀) (𝓝 ((0 : ℂ), (γ₀ : ℂ))) :=
    (Continuous.prodMk continuous_const Complex.continuous_ofReal).continuousAt.tendsto
  have hmap_c : Tendsto (fun γ : ℝ ↦ (γ : ℂ)) (𝓝 γ₀) (𝓝 (γ₀ : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto
  filter_upwards [hmap.eventually hev_sol.eventually_nhds, hmap_c.eventually h0h,
    hmap.eventually hev_an] with γ hsol h0 hanγ
  have hsol_slice : ∀ᶠ h : ℂ in 𝓝 0,
      momResidualℂ F Γ κ ((h, (γ : ℂ)), branchMomentsℂ F hF hΓ κ γ₀ (h, (γ : ℂ))) = (0, 0) :=
    ((continuousAt_id.prodMk continuousAt_const).tendsto).eventually hsol
  have hg_diff : DifferentiableAt ℂ (fun h : ℂ ↦ branchMomentsℂ F hF hΓ κ γ₀ (h, (γ : ℂ))) 0 :=
    hanγ.differentiableAt.comp (0 : ℂ) (differentiableAt_id.prodMk (differentiableAt_const (γ : ℂ)))
  let v : ℂ × ℂ := deriv (fun h : ℂ ↦ branchMomentsℂ F hF hΓ κ γ₀ (h, (γ : ℂ))) 0
  have hv : HasDerivAt (fun h : ℂ ↦ branchMomentsℂ F hF hΓ κ γ₀ (h, (γ : ℂ))) v 0 :=
    hg_diff.hasDerivAt
  have hZ_ne := normZℂ_zero_ne_zero F Γ κ γ
  have hres_an : AnalyticAt ℂ (momResidualℂ F Γ κ) (((0 : ℂ), (γ : ℂ)), (0, 0)) :=
    analyticAt_momResidualℂ F Γ κ hZ_ne
  have hpath : HasDerivAt (fun h : ℂ ↦ ((h, (γ : ℂ)), branchMomentsℂ F hF hΓ κ γ₀ (h, (γ : ℂ))))
      ((1, 0), v) 0 := by
    have h1 : HasDerivAt (fun h : ℂ ↦ (h, (γ : ℂ))) (1, 0) 0 :=
      (HasFDerivAt.hasDerivAt ((hasDerivAt_id' (0 : ℂ)).hasFDerivAt.prodMk
        (hasDerivAt_const (0 : ℂ) (γ : ℂ)).hasFDerivAt)).congr_deriv (by ext <;> simp)
    exact (HasFDerivAt.hasDerivAt (h1.hasFDerivAt.prodMk hv.hasFDerivAt)).congr_deriv (by
      ext <;> simp)
  have hcomp : HasDerivAt
      (fun h : ℂ ↦ momResidualℂ F Γ κ ((h, (γ : ℂ)), branchMomentsℂ F hF hΓ κ γ₀ (h, (γ : ℂ))))
      (fderiv ℂ (momResidualℂ F Γ κ) (((0 : ℂ), (γ : ℂ)), (0, 0)) ((1, 0), v)) 0 := by
    have hpt : (((0 : ℂ), (γ : ℂ)), branchMomentsℂ F hF hΓ κ γ₀ ((0 : ℂ), (γ : ℂ))) =
        (((0 : ℂ), (γ : ℂ)), (0, 0)) := by rw [h0]
    have hfd : HasFDerivAt (momResidualℂ F Γ κ)
        (fderiv ℂ (momResidualℂ F Γ κ) (((0 : ℂ), (γ : ℂ)), (0, 0)))
        (((0 : ℂ), (γ : ℂ)), branchMomentsℂ F hF hΓ κ γ₀ ((0 : ℂ), (γ : ℂ))) := by
      rw [hpt]; exact hres_an.differentiableAt.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hpath
  have hcomp0 : HasDerivAt
      (fun h : ℂ ↦ momResidualℂ F Γ κ ((h, (γ : ℂ)), branchMomentsℂ F hF hΓ κ γ₀ (h, (γ : ℂ))))
      ((0 : ℂ), (0 : ℂ)) 0 :=
    (hasDerivAt_const (0 : ℂ) ((0 : ℂ), (0 : ℂ))).congr_of_eventuallyEq hsol_slice
  have hderiv_zero :
      fderiv ℂ (momResidualℂ F Γ κ) (((0 : ℂ), (γ : ℂ)), (0, 0)) ((1, 0), v) = (0, 0) :=
    hcomp.unique hcomp0
  have hsplit : ((1, 0), v) =
      (((1, 0), (0, 0)) : (ℂ × ℂ) × (ℂ × ℂ)) + ContinuousLinearMap.inr ℂ (ℂ × ℂ) (ℂ × ℂ) v := by
    ext <;> simp
  rw [hsplit, map_add] at hderiv_zero
  have hinr_eq :
      (fderiv ℂ (momResidualℂ F Γ κ) (((0 : ℂ), (γ : ℂ)), (0, 0)) ∘L
        ContinuousLinearMap.inr ℂ (ℂ × ℂ) (ℂ × ℂ)) v =
        momResidualJacR F Γ κ γ v := by
    rw [fderiv_momResidualℂ_inr F hΓ κ γ]
  have h_h : fderiv ℂ (momResidualℂ F Γ κ) (((0 : ℂ), (γ : ℂ)), (0, 0)) ((1, 0), (0, 0)) =
      (((Γ / (2 * (Γ ^ 2 + F ^ 2)) : ℝ) : ℂ), ((F / (2 * (Γ ^ 2 + F ^ 2)) : ℝ) : ℂ)) := by
    let sliceH : ℂ → (ℂ × ℂ) × (ℂ × ℂ) := fun s ↦ ((s, (γ : ℂ)), (0, 0))
    have hsl : HasDerivAt sliceH ((1, 0), (0, 0)) 0 :=
      (HasFDerivAt.hasDerivAt (((hasDerivAt_id' (0 : ℂ)).hasFDerivAt.prodMk
        (hasDerivAt_const (0 : ℂ) (γ : ℂ)).hasFDerivAt).prodMk
        (hasDerivAt_const (0 : ℂ) ((0 : ℂ), (0 : ℂ))).hasFDerivAt)).congr_deriv (by
          ext <;> simp)
    have hcomp_h := hres_an.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hsl
    have hZ0 := normZℂ_zero F Γ κ γ
    have hZ_diff : DifferentiableAt ℂ (fun s : ℂ ↦ normZℂ F Γ κ s γ 0 0) 0 := by
      change DifferentiableAt ℂ
        ((fun w : (ℂ × ℂ) × (ℂ × ℂ) ↦ normZℂ F Γ κ w.1.1 w.1.2 w.2.1 w.2.2) ∘ sliceH) 0
      exact (analyticAt_normZℂ F Γ κ _).differentiableAt.comp (x := (0 : ℂ)) hsl.differentiableAt
    have hZ_nz : ((2 * π * baseExpIntegral F Γ : ℝ) : ℂ) ≠ 0 := by rw [← hZ0]; exact hZ_ne
    have hI_nz : (baseExpIntegral F Γ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (baseExpIntegral_pos F Γ).ne'
    have hpi_nz : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hmc := hasDerivAt_momCosℂ_h F hΓ κ γ
    have hms := hasDerivAt_momSinℂ_h F hΓ κ γ
    have h1 : HasDerivAt (fun s : ℂ ↦ momCosℂ F Γ κ s γ 0 0 / normZℂ F Γ κ s γ 0 0 - 0)
        ((Γ / (2 * (Γ ^ 2 + F ^ 2)) : ℝ) : ℂ) 0 := by
      have hd := hmc.div hZ_diff.hasDerivAt (hZ0 ▸ hZ_nz)
      rw [momCosℂ_zero, hZ0, zero_mul, sub_zero] at hd
      refine (hd.sub_const 0).congr_deriv ?_
      have hGF : ((Γ : ℂ) ^ 2 + (F : ℂ) ^ 2) ≠ 0 := by
        rw [show (Γ : ℂ) ^ 2 + (F : ℂ) ^ 2 = ((Γ ^ 2 + F ^ 2 : ℝ) : ℂ) by push_cast; ring]
        exact Complex.ofReal_ne_zero.mpr (by positivity)
      push_cast
      field_simp [hpi_nz, hI_nz, hGF]
    have h2 : HasDerivAt (fun s : ℂ ↦ momSinℂ F Γ κ s γ 0 0 / normZℂ F Γ κ s γ 0 0 - 0)
        ((F / (2 * (Γ ^ 2 + F ^ 2)) : ℝ) : ℂ) 0 := by
      have hd := hms.div hZ_diff.hasDerivAt (hZ0 ▸ hZ_nz)
      rw [momSinℂ_zero, hZ0, zero_mul, sub_zero] at hd
      refine (hd.sub_const 0).congr_deriv ?_
      have hGF : ((Γ : ℂ) ^ 2 + (F : ℂ) ^ 2) ≠ 0 := by
        rw [show (Γ : ℂ) ^ 2 + (F : ℂ) ^ 2 = ((Γ ^ 2 + F ^ 2 : ℝ) : ℂ) by push_cast; ring]
        exact Complex.ofReal_ne_zero.mpr (by positivity)
      push_cast
      field_simp [hpi_nz, hI_nz, hGF]
    have hpair : HasDerivAt (fun s : ℂ ↦ momResidualℂ F Γ κ (sliceH s))
        (((Γ / (2 * (Γ ^ 2 + F ^ 2)) : ℝ) : ℂ), ((F / (2 * (Γ ^ 2 + F ^ 2)) : ℝ) : ℂ)) 0 :=
      ((HasFDerivAt.hasDerivAt (h1.hasFDerivAt.prodMk h2.hasFDerivAt)).congr_deriv (by
        ext <;> simp)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact hcomp_h.unique hpair
  change fderiv ℂ (momResidualℂ F Γ κ) (((0 : ℂ), (γ : ℂ)), (0, 0)) ((1, 0), (0, 0)) +
      (fderiv ℂ (momResidualℂ F Γ κ) (((0 : ℂ), (γ : ℂ)), (0, 0)) ∘L
        ContinuousLinearMap.inr ℂ (ℂ × ℂ) (ℂ × ℂ)) v = (0, 0) at hderiv_zero
  rw [h_h, hinr_eq] at hderiv_zero
  have hsol_J : momResidualJacR F Γ κ γ (branchMoments1ℂ F Γ κ (γ : ℂ)) =
      -(((Γ / (2 * (Γ ^ 2 + F ^ 2)) : ℝ) : ℂ), ((F / (2 * (Γ ^ 2 + F ^ 2)) : ℝ) : ℂ)) := by
    have hGF : (Γ : ℂ) ^ 2 + (F : ℂ) ^ 2 ≠ 0 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    set α₀ : ℂ := (γ : ℂ) * (κ : ℂ) / 2 - (Γ : ℂ) with hα₀_def
    have hden : α₀ ^ 2 + (F : ℂ) ^ 2 ≠ 0 := by
      rw [hα₀_def, show ((γ : ℂ) * (κ : ℂ) / 2 - (Γ : ℂ)) ^ 2 + (F : ℂ) ^ 2 =
          (((γ * κ / 2 - Γ) ^ 2 + F ^ 2 : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    have hγκ : (γ : ℂ) * (κ : ℂ) = 2 * (α₀ + (Γ : ℂ)) := by rw [hα₀_def]; ring
    rw [momResidualJacR_def, branchMoments1ℂ]
    simp only [Prod.neg_mk, ← hα₀_def]
    push_cast
    rw [hγκ]
    ext
    · dsimp only
      field_simp [hGF, hden]
      ring
    · dsimp only
      field_simp [hGF, hden]
      ring
  have hveq : momResidualJacR F Γ κ γ v =
      momResidualJacR F Γ κ γ (branchMoments1ℂ F Γ κ (γ : ℂ)) := by
    rw [hsol_J]
    exact add_eq_zero_iff_eq_neg'.mp hderiv_zero
  have hinj : v = branchMoments1ℂ F Γ κ (γ : ℂ) := by
    rw [← coe_momResidualLinearEquiv hF Γ κ γ] at hveq
    exact (momResidualLinearEquiv hF Γ κ γ).injective hveq
  rwa [← hinj]

theorem hasDerivAt_branchCosMoment_h {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∀ᶠ γ : ℝ in 𝓝 γ₀,
      HasDerivAt (fun h : ℝ ↦ branchCosMoment F hF hΓ κ γ₀ h γ)
        (cosMoment 1 (branchRho1 F Γ κ γ)) 0 := by
  filter_upwards [hasDerivAt_branchMomentsℂ_h hF hΓ κ γ₀] with γ hder
  have h1 : HasDerivAt (fun h : ℂ ↦ (branchMomentsℂ F hF hΓ κ γ₀ (h, (γ : ℂ))).1)
      (branchMoments1ℂ F Γ κ (γ : ℂ)).1 0 :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hder
  have hc : HasDerivAt (fun h : ℝ ↦ ((branchMomentsℂ F hF hΓ κ γ₀ ((h : ℂ), (γ : ℂ))).1).re)
      ((branchMoments1ℂ F Γ κ (γ : ℂ)).1.re) 0 := by
    have hc1 := h1.comp_ofReal
    exact (Complex.reCLM.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) hc1
  have hval : (branchMoments1ℂ F Γ κ (γ : ℂ)).1.re = cosMoment 1 (branchRho1 F Γ κ γ) := by
    rw [branchMoments1ℂ_ofReal]; simp
  rw [hval] at hc
  exact hc.congr_of_eventuallyEq (Eventually.of_forall fun h ↦ by simp [branchCosMoment_def])

theorem hasDerivAt_branchSinMoment_h {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∀ᶠ γ : ℝ in 𝓝 γ₀,
      HasDerivAt (fun h : ℝ ↦ branchSinMoment F hF hΓ κ γ₀ h γ)
        (sinMoment 1 (branchRho1 F Γ κ γ)) 0 := by
  filter_upwards [hasDerivAt_branchMomentsℂ_h hF hΓ κ γ₀] with γ hder
  have h2 : HasDerivAt (fun h : ℂ ↦ (branchMomentsℂ F hF hΓ κ γ₀ (h, (γ : ℂ))).2)
      (branchMoments1ℂ F Γ κ (γ : ℂ)).2 0 :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hder
  have hc : HasDerivAt (fun h : ℝ ↦ ((branchMomentsℂ F hF hΓ κ γ₀ ((h : ℂ), (γ : ℂ))).2).re)
      ((branchMoments1ℂ F Γ κ (γ : ℂ)).2.re) 0 := by
    have hc2 := h2.comp_ofReal
    exact (Complex.reCLM.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) hc2
  have hval : (branchMoments1ℂ F Γ κ (γ : ℂ)).2.re = sinMoment 1 (branchRho1 F Γ κ γ) := by
    rw [branchMoments1ℂ_ofReal]; simp
  rw [hval] at hc
  exact hc.congr_of_eventuallyEq (Eventually.of_forall fun h ↦ by simp [branchSinMoment_def])

/-- Vanishing of the second `h`-derivative of the complexified moment branch at `h = 0`
(`I[ρ₂] = 0`), by oddness `branchMomentsℂ (-h, γ) = -branchMomentsℂ (h, γ)`. -/
theorem hasDerivAt_deriv_branchMomentsℂ_h {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∀ᶠ γ : ℂ in 𝓝 (γ₀ : ℂ),
      HasDerivAt (deriv (fun h : ℂ ↦ branchMomentsℂ F hF hΓ κ γ₀ (h, γ))) (0, 0) 0 := by
  have han := (branchMomentsℂ_analyticAt hF hΓ κ γ₀).eventually_analyticAt
  have hneg := (branchMomentsℂ_neg_h hF hΓ κ γ₀).eventually_nhds
  have hmap : Tendsto (fun γ : ℂ ↦ ((0 : ℂ), γ)) (𝓝 (γ₀ : ℂ)) (𝓝 ((0 : ℂ), (γ₀ : ℂ))) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto
  filter_upwards [hmap.eventually han, hmap.eventually hneg] with γ hanγ hnegγ
  let g : ℂ → ℂ × ℂ := fun h ↦ branchMomentsℂ F hF hΓ κ γ₀ (h, γ)
  have hg_an : AnalyticAt ℂ g 0 :=
    hanγ.comp_of_eq (analyticAt_id.prod (analyticAt_const (v := γ))) rfl
  have hg'_an : AnalyticAt ℂ (deriv g) 0 := hg_an.deriv
  have hg_odd : ∀ᶠ h : ℂ in 𝓝 0, g (-h) = -g h :=
    ((continuousAt_id.prodMk continuousAt_const).tendsto).eventually hnegγ
  have hg'_even : ∀ᶠ h : ℂ in 𝓝 0, deriv g (-h) = deriv g h := by
    filter_upwards [hg_an.eventually_analyticAt,
      (continuous_neg.tendsto (0 : ℂ)).eventually
        (by simpa only [neg_zero] using hg_an.eventually_analyticAt),
      hg_odd.eventually_nhds] with h hh hnh hodd
    have hd1 : HasDerivAt (fun z : ℂ ↦ g (-z)) (-deriv g (-h)) h :=
      (HasDerivAt.scomp h hnh.differentiableAt.hasDerivAt
        (hasDerivAt_neg h)).congr_deriv (by simp)
    have hd2 : HasDerivAt (fun z : ℂ ↦ -g z) (-deriv g h) h :=
      hh.differentiableAt.hasDerivAt.neg
    have heq : -deriv g h = -deriv g (-h) := (hd2.congr_of_eventuallyEq hodd).unique hd1
    exact neg_inj.mp heq.symm
  have hd_pos : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 := hg'_an.differentiableAt.hasDerivAt
  have hd_neg : HasDerivAt (fun z : ℂ ↦ deriv g (-z)) (-deriv (deriv g) 0) 0 := by
    have hd0 : HasDerivAt (deriv g) (deriv (deriv g) 0) (-(0 : ℂ)) := by simpa using hd_pos
    exact (HasDerivAt.scomp (0 : ℂ) hd0 (hasDerivAt_neg (0 : ℂ))).congr_deriv (by simp)
  have h2eq : deriv (deriv g) 0 = -deriv (deriv g) 0 :=
    (hd_pos.congr_of_eventuallyEq hg'_even).unique hd_neg
  have hzero : deriv (deriv g) 0 = (0, 0) := by
    have hsmul : (2 : ℂ) • deriv (deriv g) 0 = (0, 0) := by
      rw [two_smul]
      nth_rw 1 [h2eq]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp hsmul).resolve_left two_ne_zero
  exact hzero ▸ hd_pos

private theorem contDiffAt_taylor_two_isBigO {f : ℝ → ℝ} {c : ℝ}
    (hf : ContDiffAt ℝ (2 : ℕ) f 0) (hf0 : f 0 = 0) (hfd : HasDerivAt f c 0) :
    (fun h : ℝ ↦ f h - h * c) =O[𝓝 0] fun h : ℝ ↦ h ^ 2 := by
  obtain ⟨u, huo, h0u, hfu⟩ := hf.contDiffOn' le_rfl (by simp)
  simp only [Set.mem_univ, Set.insert_eq_of_mem, Set.univ_inter] at hfu
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp huo 0 h0u
  have hfb : ContDiffOn ℝ (2 : ℕ) f (Metric.ball (0 : ℝ) δ) := hfu.mono hball
  have hlo := (taylor_isLittleO (convex_ball (0 : ℝ) δ) (Metric.mem_ball_self hδ) hfb).isBigO
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds 0 hδ)] at hlo
  simp only [sub_zero] at hlo
  have hpoly : ∀ h : ℝ, taylorWithinEval f 2 (Metric.ball (0 : ℝ) δ) 0 h =
      h * c + ((2 : ℝ)⁻¹ * iteratedDeriv 2 f 0) * h ^ 2 := fun h ↦ by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have heq : ∀ k ≤ 2, iteratedDerivWithin k f (Metric.ball (0 : ℝ) δ) 0 =
        iteratedDeriv k f 0 := fun k hk ↦
      iteratedDerivWithin_eq_iteratedDeriv Metric.isOpen_ball.uniqueDiffOn
        (hf.of_le (mod_cast hk)) (Metric.mem_ball_self hδ)
    rw [heq 0 (by decide), heq 1 (by decide), heq 2 (by decide)]
    simp only [iteratedDeriv_zero, iteratedDeriv_one, hf0, hfd.deriv, sub_zero,
      smul_eq_mul, Nat.factorial]
    norm_num
    ring
  have h2 : (fun h : ℝ ↦ ((2 : ℝ)⁻¹ * iteratedDeriv 2 f 0) * h ^ 2) =O[𝓝 0]
      fun h : ℝ ↦ h ^ 2 :=
    Asymptotics.isBigO_const_mul_self _ _ (𝓝 0)
  refine (hlo.add h2).congr' (Eventually.of_forall fun h ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [hpoly h]
  ring

/-- `O(h²)` asymptotic remainder for the cosine moment branch `r_{c,h} = h r_{c,1} + O(h²)`
(`subsec:rho-h`, lines 589–592). -/
theorem branchCosMoment_sub_linear_isBigO {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ : ℝ) :
    ∀ᶠ γ : ℝ in 𝓝 γ₀,
      (fun h : ℝ ↦ branchCosMoment F hF hΓ κ γ₀ h γ -
        h * cosMoment 1 (branchRho1 F Γ κ γ)) =O[𝓝 0] fun h : ℝ ↦ h ^ 2 := by
  have han := (branchMomentsℂ_analyticAt hF hΓ κ γ₀).eventually_analyticAt
  have hmap : Tendsto (fun γ : ℝ ↦ ((0 : ℂ), (γ : ℂ))) (𝓝 γ₀) (𝓝 ((0 : ℂ), (γ₀ : ℂ))) :=
    (Continuous.prodMk continuous_const Complex.continuous_ofReal).continuousAt.tendsto
  filter_upwards [hmap.eventually han, branchMoments_zero_h hF hΓ κ γ₀,
    hasDerivAt_branchCosMoment_h hF hΓ κ γ₀] with γ hanγ h0 hder
  have han_vec : AnalyticAt ℂ (fun h : ℂ ↦ branchMomentsℂ F hF hΓ κ γ₀ (h, (γ : ℂ))) 0 :=
    hanγ.comp_of_eq (analyticAt_id.prod (analyticAt_const (v := (γ : ℂ)))) rfl
  have han_fst :
      AnalyticAt ℂ (fun h : ℂ ↦ (branchMomentsℂ F hF hΓ κ γ₀ (h, (γ : ℂ))).1) 0 :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp han_vec
  have hcd : ContDiffAt ℝ (2 : ℕ) (fun h : ℝ ↦ branchCosMoment F hF hΓ κ γ₀ h γ) 0 := by
    simpa [branchCosMoment_def] using (han_fst.contDiffAt (n := (2 : ℕ))).real_of_complex
  exact contDiffAt_taylor_two_isBigO hcd h0.1 hder

/-- `O(h²)` asymptotic remainder for the sine moment branch `r_{s,h} = h r_{s,1} + O(h²)`
(`subsec:rho-h`, lines 589–592). -/
theorem branchSinMoment_sub_linear_isBigO {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ : ℝ) :
    ∀ᶠ γ : ℝ in 𝓝 γ₀,
      (fun h : ℝ ↦ branchSinMoment F hF hΓ κ γ₀ h γ -
        h * sinMoment 1 (branchRho1 F Γ κ γ)) =O[𝓝 0] fun h : ℝ ↦ h ^ 2 := by
  have han := (branchMomentsℂ_analyticAt hF hΓ κ γ₀).eventually_analyticAt
  have hmap : Tendsto (fun γ : ℝ ↦ ((0 : ℂ), (γ : ℂ))) (𝓝 γ₀) (𝓝 ((0 : ℂ), (γ₀ : ℂ))) :=
    (Continuous.prodMk continuous_const Complex.continuous_ofReal).continuousAt.tendsto
  filter_upwards [hmap.eventually han, branchMoments_zero_h hF hΓ κ γ₀,
    hasDerivAt_branchSinMoment_h hF hΓ κ γ₀] with γ hanγ h0 hder
  have han_vec : AnalyticAt ℂ (fun h : ℂ ↦ branchMomentsℂ F hF hΓ κ γ₀ (h, (γ : ℂ))) 0 :=
    hanγ.comp_of_eq (analyticAt_id.prod (analyticAt_const (v := (γ : ℂ)))) rfl
  have han_snd :
      AnalyticAt ℂ (fun h : ℂ ↦ (branchMomentsℂ F hF hΓ κ γ₀ (h, (γ : ℂ))).2) 0 :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp han_vec
  have hcd : ContDiffAt ℝ (2 : ℕ) (fun h : ℝ ↦ branchSinMoment F hF hΓ κ γ₀ h γ) 0 := by
    simpa [branchSinMoment_def] using (han_snd.contDiffAt (n := (2 : ℕ))).real_of_complex
  exact contDiffAt_taylor_two_isBigO hcd h0.2 hder

end Papers.arxiv_2603_18185
