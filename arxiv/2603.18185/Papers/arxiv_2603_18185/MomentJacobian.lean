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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2603_18185.ComplexMoments

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# First Derivatives and Non-Degenerate Jacobian of the Moment System

Computation of the `h`-derivatives and the `(r_c, r_s)` Jacobian of `momResidualℂ` at the
uniform branch `(h, γ, r_c, r_s) = (0, γ₀, 0, 0)` for Bertoli, Goddard, and Pavliotis
(`arXiv:2603.18185v1`, Section 4.1).

## Main declarations

* `Papers.«arxiv-2603.18185».hasDerivAt_momCosℂ_h`,
  `Papers.«arxiv-2603.18185».hasDerivAt_momSinℂ_h`: exact `h`-derivatives at `(0, γ₀, 0, 0)`.
* `Papers.«arxiv-2603.18185».momResidualJacR`: explicit `2 × 2` Jacobian `D_r Φ((0, γ₀), (0, 0))`.
* `Papers.«arxiv-2603.18185».momResidualLinearEquiv`: explicit continuous linear inverse of
  `D_r Φ((0, γ₀), (0, 0))` for all `F ≠ 0` and `Γ, γ₀ ∈ ℝ`.
* `Papers.«arxiv-2603.18185».fderiv_momResidualℂ_inr`: identification of the partial Fréchet
  derivative in `(r_c, r_s)` with `momResidualJacR`.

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

local instance instFactTwoPiPosMomJac : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Explicit trigonometric-exponential moment derivatives at `(0, γ₀, 0, 0)` -/

private theorem integral_exp_mul_cos_eq (a : ℝ) :
    ∫ t in (0 : ℝ)..(2 * π), Real.exp (a * t) * Real.cos t =
      (a ^ 2 / (a ^ 2 + 1)) * ∫ t in (0 : ℝ)..(2 * π), Real.exp (a * t) := by
  have ha1 : a ^ 2 + 1 ≠ 0 := by positivity
  have hI : a * ∫ t in (0 : ℝ)..(2 * π), Real.exp (a * t) = Real.exp (a * (2 * π)) - 1 := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * π),
        HasDerivAt (fun x : ℝ ↦ Real.exp (a * x)) (a * Real.exp (a * t)) t := fun t _ ↦
      (((hasDerivAt_id' t).const_mul a).exp).congr_deriv (by ring)
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun t : ℝ ↦ a * Real.exp (a * t)).intervalIntegrable _ _)]
    simp
  have hc : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * π),
      HasDerivAt (fun x : ℝ ↦ Real.exp (a * x) * (a * Real.cos x + Real.sin x))
        ((a ^ 2 + 1) * (Real.exp (a * t) * Real.cos t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (a * x)) (a * Real.exp (a * t)) t :=
      (((hasDerivAt_id' t).const_mul a).exp).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ a * Real.cos x + Real.sin x)
        (-a * Real.sin t + Real.cos t) t :=
      (((Real.hasDerivAt_cos t).const_mul a).add (Real.hasDerivAt_sin t)).congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hc
    ((by fun_prop : Continuous fun t : ℝ ↦
      (a ^ 2 + 1) * (Real.exp (a * t) * Real.cos t)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hftc
  have hcos2 : Real.cos (2 * π) = 1 := Real.cos_two_pi
  have hsin2 : Real.sin (2 * π) = 0 := Real.sin_two_pi
  simp only [hcos2, hsin2, Real.cos_zero, Real.sin_zero, mul_zero, mul_one, add_zero] at hftc
  rw [show Real.exp (a * (2 * π)) * a - Real.exp 0 * a =
    a * (Real.exp (a * (2 * π)) - 1) by simp; ring, ← hI] at hftc
  field_simp [ha1]
  linarith

private theorem integral_exp_mul_sin_eq (a : ℝ) :
    ∫ t in (0 : ℝ)..(2 * π), Real.exp (a * t) * Real.sin t =
      (-a / (a ^ 2 + 1)) * ∫ t in (0 : ℝ)..(2 * π), Real.exp (a * t) := by
  have ha1 : a ^ 2 + 1 ≠ 0 := by positivity
  have hI : a * ∫ t in (0 : ℝ)..(2 * π), Real.exp (a * t) = Real.exp (a * (2 * π)) - 1 := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * π),
        HasDerivAt (fun x : ℝ ↦ Real.exp (a * x)) (a * Real.exp (a * t)) t := fun t _ ↦
      (((hasDerivAt_id' t).const_mul a).exp).congr_deriv (by ring)
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun t : ℝ ↦ a * Real.exp (a * t)).intervalIntegrable _ _)]
    simp
  have hc : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * π),
      HasDerivAt (fun x : ℝ ↦ Real.exp (a * x) * (a * Real.sin x - Real.cos x))
        ((a ^ 2 + 1) * (Real.exp (a * t) * Real.sin t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (a * x)) (a * Real.exp (a * t)) t :=
      (((hasDerivAt_id' t).const_mul a).exp).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ a * Real.sin x - Real.cos x)
        (a * Real.cos t + Real.sin t) t :=
      (((Real.hasDerivAt_sin t).const_mul a).sub (Real.hasDerivAt_cos t)).congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hc
    ((by fun_prop : Continuous fun t : ℝ ↦
      (a ^ 2 + 1) * (Real.exp (a * t) * Real.sin t)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hftc
  have hcos2 : Real.cos (2 * π) = 1 := Real.cos_two_pi
  have hsin2 : Real.sin (2 * π) = 0 := Real.sin_two_pi
  simp only [hcos2, hsin2, Real.cos_zero, Real.sin_zero, mul_zero, zero_sub] at hftc
  rw [show Real.exp (a * (2 * π)) * -1 - Real.exp 0 * -1 =
    -(Real.exp (a * (2 * π)) - 1) by simp; ring, ← hI] at hftc
  field_simp [ha1]
  linarith

private theorem hasDerivAt_momAux (a c₁ c₂ u₁ u₂ : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * π), (u₁ * Real.cos θ + u₂ * Real.sin θ) *
        Real.exp (s * (c₁ * Real.cos θ + c₂ * Real.sin θ)) *
        ∫ t in (0 : ℝ)..(2 * π),
          Real.exp (a * t - s * (c₁ * Real.cos (t + θ) + c₂ * Real.sin (t + θ))))
      (π * ((u₁ * c₁ + u₂ * c₂) - a * (u₂ * c₁ - u₁ * c₂)) / (a ^ 2 + 1) *
        ∫ t in (0 : ℝ)..(2 * π), Real.exp (a * t)) 0 := by
  let w : ℝ → ℝ := fun θ ↦ u₁ * Real.cos θ + u₂ * Real.sin θ
  let v : ℝ → ℝ := fun θ ↦ c₁ * Real.cos θ + c₂ * Real.sin θ
  let innerFn : ℝ → ℝ → ℝ → ℝ := fun s θ t ↦ Real.exp (a * t - s * v (t + θ))
  let innerDeriv : ℝ → ℝ → ℝ → ℝ := fun s θ t ↦ -v (t + θ) * Real.exp (a * t - s * v (t + θ))
  let J : ℝ → ℝ → ℝ := fun s θ ↦ ∫ t in (0 : ℝ)..(2 * π), innerFn s θ t
  let J' : ℝ → ℝ → ℝ := fun s θ ↦ ∫ t in (0 : ℝ)..(2 * π), innerDeriv s θ t
  have hinner_cont : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ innerDeriv p.1.1 p.1.2 p.2) := by
    simp only [innerDeriv, v]; fun_prop
  have hK1 : IsCompact ((Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * π)) ×ˢ Icc (0 : ℝ) (2 * π)) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  obtain ⟨B₁, hB₁⟩ := hK1.exists_bound_of_continuousOn hinner_cont.continuousOn
  have hJ_deriv : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ θ : ℝ, HasDerivAt (fun r ↦ J r θ) (J' s θ) s := by
    intro s hs θ
    have hcont_t : ∀ r, Continuous (fun t ↦ innerFn r θ t) := fun r ↦ by
      simp only [innerFn, v]; fun_prop
    have hcont'_t : Continuous (fun t ↦ innerDeriv s θ t) := by
      simp only [innerDeriv, v]; fun_prop
    have hf_meas : ∀ᶠ r in 𝓝 s, AEStronglyMeasurable (fun t ↦ innerFn r θ t)
        (volume.restrict (uIoc 0 (2 * π))) := Eventually.of_forall fun r ↦
      (hcont_t r).aestronglyMeasurable
    have hKθ : IsCompact ((Icc (s - 1) (s + 1)) ×ˢ Icc (0 : ℝ) (2 * π)) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨Bθ, hBθ⟩ := hKθ.exists_bound_of_continuousOn
      (by simp only [innerDeriv, v]; fun_prop : Continuous fun p : ℝ × ℝ ↦
        innerDeriv p.1 θ p.2).continuousOn
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (a := 0) (b := 2 * π)
      (F := fun r t ↦ innerFn r θ t) (F' := fun r t ↦ innerDeriv r θ t)
      (s := Icc (s - 1) (s + 1)) (Icc_mem_nhds (by linarith) (by linarith)) hf_meas
      ((hcont_t s).intervalIntegrable 0 (2 * π))
      hcont'_t.aestronglyMeasurable (bound := fun _ ↦ Bθ) ?_ intervalIntegrable_const ?_).2
    · refine Eventually.of_forall fun t ht r hr ↦ ?_
      rw [Set.uIoc_of_le Real.two_pi_pos.le] at ht
      exact hBθ (r, t) ⟨hr, Set.Ioc_subset_Icc_self ht⟩
    · refine Eventually.of_forall fun t _ r _ ↦ ?_
      have hd : HasDerivAt (fun x : ℝ ↦ a * t - x * v (t + θ)) (-v (t + θ)) r :=
        ((hasDerivAt_const r (a * t)).sub ((hasDerivAt_id' r).mul_const _)).congr_deriv (by ring)
      exact hd.exp.congr_deriv (by simp only [innerDeriv]; ring)
  have hJ_bound : ∀ r ∈ Icc (-1 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      |J r θ| ≤ 2 * π * Real.exp (|a| * (2 * π) + (|c₁| + |c₂|)) := by
    intro r hr θ _
    have hcont : Continuous (fun t ↦ innerFn r θ t) := by simp only [innerFn, v]; fun_prop
    refine (intervalIntegral.abs_integral_le_integral_abs Real.two_pi_pos.le).trans ?_
    calc ∫ t in (0 : ℝ)..(2 * π), |innerFn r θ t|
        ≤ ∫ _ in (0 : ℝ)..(2 * π), Real.exp (|a| * (2 * π) + (|c₁| + |c₂|)) := by
          refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
            (hcont.abs.intervalIntegrable 0 (2 * π)) intervalIntegrable_const fun t ht ↦ ?_
          simp only [innerFn, abs_of_pos (Real.exp_pos _)]
          refine Real.exp_le_exp.mpr ?_
          have h1 : a * t ≤ |a| * (2 * π) :=
            (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg ht.1]; gcongr; exact ht.2)
          have hv : |v (t + θ)| ≤ |c₁| + |c₂| := by
            dsimp only [v]
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
            · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
          have h2 : -(r * v (t + θ)) ≤ |c₁| + |c₂| := by
            calc -(r * v (t + θ)) ≤ |-(r * v (t + θ))| := le_abs_self _
              _ = |r| * |v (t + θ)| := by rw [abs_neg, abs_mul]
              _ ≤ 1 * (|c₁| + |c₂|) :=
                  mul_le_mul (abs_le.mpr hr) hv (abs_nonneg _) zero_le_one
              _ = |c₁| + |c₂| := one_mul _
          linarith
      _ = 2 * π * Real.exp (|a| * (2 * π) + (|c₁| + |c₂|)) := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hJ'_bound : ∀ r ∈ Icc (-1 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      |J' r θ| ≤ 2 * π * B₁ := by
    intro r hr θ hθ
    have hcont : Continuous (fun t ↦ innerDeriv r θ t) := by simp only [innerDeriv, v]; fun_prop
    refine (intervalIntegral.abs_integral_le_integral_abs Real.two_pi_pos.le).trans ?_
    calc ∫ t in (0 : ℝ)..(2 * π), |innerDeriv r θ t|
        ≤ ∫ _ in (0 : ℝ)..(2 * π), B₁ :=
          intervalIntegral.integral_mono_on Real.two_pi_pos.le
            (hcont.abs.intervalIntegrable 0 (2 * π)) intervalIntegrable_const fun t ht ↦
              hB₁ ((r, θ), t) ⟨⟨hr, hθ⟩, ht⟩
      _ = 2 * π * B₁ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  let outerFn : ℝ → ℝ → ℝ := fun s θ ↦ w θ * Real.exp (s * v θ) * J s θ
  let outerDeriv : ℝ → ℝ → ℝ := fun s θ ↦
    w θ * (v θ * Real.exp (s * v θ) * J s θ + Real.exp (s * v θ) * J' s θ)
  have hJ_cont : ∀ r, Continuous (J r) := fun r ↦ by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 (2 * π)
    change Continuous fun p : ℝ × ℝ ↦ innerFn r p.1 p.2
    simp only [innerFn, v]; fun_prop
  have hJ'_cont : Continuous (J' 0) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 (2 * π)
    change Continuous fun p : ℝ × ℝ ↦ innerDeriv 0 p.1 p.2
    simp only [innerDeriv, v]; fun_prop
  let Mw : ℝ := |u₁| + |u₂|
  let Mv : ℝ := |c₁| + |c₂|
  let MJ : ℝ := 2 * π * Real.exp (|a| * (2 * π) + (|c₁| + |c₂|))
  let Mouter : ℝ := Mw * (Mv * Real.exp Mv * MJ + Real.exp Mv * (2 * π * B₁))
  have h_outer_meas : ∀ᶠ r in 𝓝 (0 : ℝ), AEStronglyMeasurable (outerFn r)
      (volume.restrict (uIoc 0 (2 * π))) := Eventually.of_forall fun r ↦
    ((by simp only [w, v]; fun_prop : Continuous fun θ ↦ w θ * Real.exp (r * v θ)).mul
      (hJ_cont r)).aestronglyMeasurable
  have h_outer'_cont : Continuous (outerDeriv 0) := by
    have h1 : Continuous fun θ : ℝ ↦ w θ * v θ * Real.exp (0 * v θ) := by
      simp only [w, v]; fun_prop
    have h2 : Continuous fun θ : ℝ ↦ w θ * Real.exp (0 * v θ) := by
      simp only [w, v]; fun_prop
    exact ((h1.mul (hJ_cont 0)).add (h2.mul hJ'_cont)).congr fun θ ↦ by
      simp only [Pi.add_apply, Pi.mul_apply, outerDeriv]; ring
  have h_outer'_meas : AEStronglyMeasurable (outerDeriv 0)
      (volume.restrict (uIoc 0 (2 * π))) := h_outer'_cont.aestronglyMeasurable
  have hderiv_outer := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := 0) (b := 2 * π) (F := outerFn) (F' := outerDeriv) (bound := fun _ ↦ Mouter)
    (s := Icc (-1 : ℝ) 1) (Icc_mem_nhds (by norm_num) (by norm_num)) h_outer_meas
    (((by simp only [w, v]; fun_prop : Continuous fun θ ↦ w θ * Real.exp (0 * v θ)).mul
      (hJ_cont 0)).intervalIntegrable 0 (2 * π))
    h_outer'_meas ?_ intervalIntegrable_const ?_).2
  · refine hderiv_outer.congr_deriv ?_
    let I₀ : ℝ := ∫ t in (0 : ℝ)..(2 * π), Real.exp (a * t)
    let Ic : ℝ := ∫ t in (0 : ℝ)..(2 * π), Real.exp (a * t) * Real.cos t
    let Is : ℝ := ∫ t in (0 : ℝ)..(2 * π), Real.exp (a * t) * Real.sin t
    have hJ0 : ∀ θ : ℝ, J 0 θ = I₀ := fun θ ↦ by simp [J, innerFn, I₀]
    have hJ'0 : ∀ θ : ℝ, J' 0 θ =
        -((c₁ * Real.cos θ + c₂ * Real.sin θ) * Ic +
          (-c₁ * Real.sin θ + c₂ * Real.cos θ) * Is) := fun θ ↦ by
      dsimp only [J', innerDeriv, v]
      have heq : (fun t : ℝ ↦ -(c₁ * Real.cos (t + θ) + c₂ * Real.sin (t + θ)) *
            Real.exp (a * t - 0 * (c₁ * Real.cos (t + θ) + c₂ * Real.sin (t + θ)))) =
          fun t ↦ -((c₁ * Real.cos θ + c₂ * Real.sin θ) * (Real.exp (a * t) * Real.cos t) +
            (-c₁ * Real.sin θ + c₂ * Real.cos θ) * (Real.exp (a * t) * Real.sin t)) := by
        ext t
        rw [Real.cos_add, Real.sin_add]
        simp only [zero_mul, sub_zero]
        ring
      rw [heq, intervalIntegral.integral_neg, intervalIntegral.integral_add
        ((by fun_prop : Continuous fun t : ℝ ↦
          (c₁ * Real.cos θ + c₂ * Real.sin θ) * (Real.exp (a * t) * Real.cos t)).intervalIntegrable
          0 (2 * π))
        ((by fun_prop : Continuous fun t : ℝ ↦
          (-c₁ * Real.sin θ + c₂ * Real.cos θ) * (Real.exp (a * t) * Real.sin t)).intervalIntegrable
          0 (2 * π)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have houter0 : (fun θ ↦ outerDeriv 0 θ) = fun θ ↦
        (I₀ - Ic) * (w θ * v θ) - Is * (w θ * (-c₁ * Real.sin θ + c₂ * Real.cos θ)) := by
      ext θ
      dsimp only [outerDeriv]
      rw [zero_mul, Real.exp_zero, one_mul, mul_one, hJ0 θ, hJ'0 θ]
      dsimp only [v]
      ring
    rw [houter0, intervalIntegral.integral_sub
      ((by simp only [w, v]; fun_prop : Continuous fun θ ↦
        (I₀ - Ic) * (w θ * v θ)).intervalIntegrable 0 (2 * π))
      ((by simp only [w]; fun_prop : Continuous fun θ ↦
        Is * (w θ * (-c₁ * Real.sin θ + c₂ * Real.cos θ))).intervalIntegrable 0 (2 * π)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hcos_sq : ∫ θ in (0 : ℝ)..(2 * π), Real.cos θ * Real.cos θ = π := by
      have h := integral_circleCos_mul_circleCos (m := 1) (n := 1) Nat.one_pos Nat.one_pos
      rw [← AddCircle.intervalIntegral_preimage (2 * π) 0] at h
      simpa using h
    have hsin_sq : ∫ θ in (0 : ℝ)..(2 * π), Real.sin θ * Real.sin θ = π := by
      have h := integral_circleSin_mul_circleSin (m := 1) (n := 1) Nat.one_pos Nat.one_pos
      rw [← AddCircle.intervalIntegral_preimage (2 * π) 0] at h
      simpa using h
    have hcos_sin : ∫ θ in (0 : ℝ)..(2 * π), Real.cos θ * Real.sin θ = 0 := by
      have h := integral_circleCos_mul_circleSin 1 1
      rw [← AddCircle.intervalIntegral_preimage (2 * π) 0] at h
      simpa using h
    have hwv : ∫ θ in (0 : ℝ)..(2 * π), w θ * v θ = π * (u₁ * c₁ + u₂ * c₂) := by
      have hcon : (fun θ : ℝ ↦ w θ * v θ) = fun θ ↦
          (u₁ * c₁) * (Real.cos θ * Real.cos θ) + (u₂ * c₂) * (Real.sin θ * Real.sin θ) +
          (u₁ * c₂ + u₂ * c₁) * (Real.cos θ * Real.sin θ) := by
        ext θ; dsimp only [w, v]; ring
      rw [hcon, intervalIntegral.integral_add
        ((by fun_prop : Continuous fun θ ↦
          (u₁ * c₁) * (Real.cos θ * Real.cos θ) +
            (u₂ * c₂) * (Real.sin θ * Real.sin θ)).intervalIntegrable 0 (2 * π))
        ((by fun_prop : Continuous fun θ ↦
          (u₁ * c₂ + u₂ * c₁) * (Real.cos θ * Real.sin θ)).intervalIntegrable 0 (2 * π)),
        intervalIntegral.integral_add
        ((by fun_prop : Continuous fun θ ↦
          (u₁ * c₁) * (Real.cos θ * Real.cos θ)).intervalIntegrable 0 (2 * π))
        ((by fun_prop : Continuous fun θ ↦
          (u₂ * c₂) * (Real.sin θ * Real.sin θ)).intervalIntegrable 0 (2 * π)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hcos_sq, hsin_sq, hcos_sin]
      ring
    have hwv_rot : ∫ θ in (0 : ℝ)..(2 * π), w θ * (-c₁ * Real.sin θ + c₂ * Real.cos θ) =
        π * (u₁ * c₂ - u₂ * c₁) := by
      have hcon : (fun θ : ℝ ↦ w θ * (-c₁ * Real.sin θ + c₂ * Real.cos θ)) = fun θ ↦
          (u₁ * c₂) * (Real.cos θ * Real.cos θ) - (u₂ * c₁) * (Real.sin θ * Real.sin θ) +
          (u₂ * c₂ - u₁ * c₁) * (Real.cos θ * Real.sin θ) := by
        ext θ; dsimp only [w]; ring
      rw [hcon, intervalIntegral.integral_add
        ((by fun_prop : Continuous fun θ ↦
          (u₁ * c₂) * (Real.cos θ * Real.cos θ) -
            (u₂ * c₁) * (Real.sin θ * Real.sin θ)).intervalIntegrable 0 (2 * π))
        ((by fun_prop : Continuous fun θ ↦
          (u₂ * c₂ - u₁ * c₁) * (Real.cos θ * Real.sin θ)).intervalIntegrable 0 (2 * π)),
        intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun θ ↦
          (u₁ * c₂) * (Real.cos θ * Real.cos θ)).intervalIntegrable 0 (2 * π))
        ((by fun_prop : Continuous fun θ ↦
          (u₂ * c₁) * (Real.sin θ * Real.sin θ)).intervalIntegrable 0 (2 * π)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hcos_sq, hsin_sq, hcos_sin]
      ring
    rw [hwv, hwv_rot]
    have hIc : Ic = a ^ 2 / (a ^ 2 + 1) * I₀ := integral_exp_mul_cos_eq a
    have hIs : Is = -a / (a ^ 2 + 1) * I₀ := integral_exp_mul_sin_eq a
    rw [hIc, hIs]
    have ha1 : a ^ 2 + 1 ≠ 0 := by positivity
    dsimp only [I₀]
    field_simp [ha1]
    ring
  · refine Eventually.of_forall fun θ hθ r hr ↦ ?_
    rw [Set.uIoc_of_le Real.two_pi_pos.le] at hθ
    have hθ' := Set.Ioc_subset_Icc_self hθ
    have hw_bd : |w θ| ≤ Mw := by
      dsimp only [w, Mw]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    have hv_bd : |v θ| ≤ Mv := by
      dsimp only [v, Mv]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    have hexp_bd : Real.exp (r * v θ) ≤ Real.exp Mv := by
      refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
      rw [abs_mul]
      exact (mul_le_mul (abs_le.mpr hr) hv_bd (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    change |w θ * (v θ * Real.exp (r * v θ) * J r θ + Real.exp (r * v θ) * J' r θ)| ≤ Mouter
    rw [abs_mul]
    refine mul_le_mul hw_bd ?_ (abs_nonneg _) (by dsimp only [Mw]; positivity)
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul
        (mul_le_mul hv_bd hexp_bd (Real.exp_pos _).le (by dsimp only [Mv]; positivity))
        (hJ_bound r hr θ hθ') (abs_nonneg _) (by dsimp only [Mv]; positivity)
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul hexp_bd (hJ'_bound r hr θ hθ') (abs_nonneg _) (Real.exp_pos _).le
  · refine Eventually.of_forall fun θ _ r hr ↦ ?_
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (s * v θ)) (v θ * Real.exp (r * v θ)) r :=
      (((hasDerivAt_id' r).mul_const (v θ)).exp).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ J s θ) (J' r θ) r := hJ_deriv r hr θ
    exact ((h1.const_mul (w θ)).mul h2).congr_deriv (by dsimp only [outerDeriv]; ring)

private theorem deriv_ℂ_of_real_hasDerivAt {g : ℂ → ℂ} {gR : ℝ → ℝ} {d : ℝ}
    (hg : DifferentiableAt ℂ g 0) (heq : ∀ s : ℝ, g (s : ℂ) = (gR s : ℂ))
    (hd : HasDerivAt gR d 0) :
    deriv g 0 = (d : ℂ) := by
  have hc1 : HasDerivAt (fun s : ℝ ↦ g (s : ℂ)) (deriv g 0) 0 := by
    simpa using hg.hasDerivAt.comp_ofReal
  have hc2 : HasDerivAt (fun s : ℝ ↦ g (s : ℂ)) (d : ℂ) 0 := by
    simpa only [heq] using hd.ofReal_comp
  exact hc1.unique hc2

private theorem hasDerivAt_mom_slice_scaled {F Γ : ℝ} (hΓ : Γ ≠ 0) (scale : ℝ)
    (c₁ c₂ u₁ u₂ : ℝ) (f : ℂ → ℂ) (hf : DifferentiableAt ℂ f 0)
    (hreal : ∀ s : ℝ, f (s : ℂ) =
      ((∫ θ in (0 : ℝ)..(2 * π), (u₁ * Real.cos θ + u₂ * Real.sin θ) *
        Real.exp ((Γ⁻¹ * (scale * s)) * (c₁ * Real.cos θ + c₂ * Real.sin θ)) *
        ∫ t in (0 : ℝ)..(2 * π),
          Real.exp ((-Γ⁻¹ * F) * t -
            (Γ⁻¹ * (scale * s)) * (c₁ * Real.cos (t + θ) + c₂ * Real.sin (t + θ))) : ℝ) : ℂ)) :
    deriv f 0 =
      ((2 * π * baseExpIntegral F Γ * scale *
        ((u₁ * c₁ + u₂ * c₂) * Γ + (u₂ * c₁ - u₁ * c₂) * F) /
        (2 * (Γ ^ 2 + F ^ 2)) : ℝ) : ℂ) := by
  have haux : HasDerivAt
      (fun s : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * π), (u₁ * Real.cos θ + u₂ * Real.sin θ) *
        Real.exp (s * (c₁ * Real.cos θ + c₂ * Real.sin θ)) *
        ∫ t in (0 : ℝ)..(2 * π),
          Real.exp ((-Γ⁻¹ * F) * t - s * (c₁ * Real.cos (t + θ) + c₂ * Real.sin (t + θ))))
      (π * ((u₁ * c₁ + u₂ * c₂) - (-Γ⁻¹ * F) * (u₂ * c₁ - u₁ * c₂)) / ((-Γ⁻¹ * F) ^ 2 + 1) *
        ∫ t in (0 : ℝ)..(2 * π), Real.exp ((-Γ⁻¹ * F) * t)) (Γ⁻¹ * (scale * 0)) := by
    simpa only [mul_zero] using hasDerivAt_momAux (-Γ⁻¹ * F) c₁ c₂ u₁ u₂
  have hd := haux.comp (0 : ℝ) (((hasDerivAt_id' (0 : ℝ)).const_mul scale).const_mul Γ⁻¹)
  simp only [Function.comp_def] at hd
  rw [deriv_ℂ_of_real_hasDerivAt hf hreal hd]
  congr 1
  rw [← baseExpIntegral_def, mul_one]
  have hGF : Γ ^ 2 + F ^ 2 ≠ 0 := by
    intro h0
    have h1 : Γ ^ 2 = 0 := by nlinarith [sq_nonneg Γ, sq_nonneg F]
    exact hΓ (sq_eq_zero_iff.mp h1)
  have ha1 : (-Γ⁻¹ * F) ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hΓ, hGF, ha1]
  ring

theorem hasDerivAt_momCosℂ_h (F : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    HasDerivAt (fun s : ℂ ↦ momCosℂ F Γ κ s γ₀ 0 0)
      ((2 * π * baseExpIntegral F Γ * Γ / (2 * (Γ ^ 2 + F ^ 2)) : ℝ) : ℂ) 0 := by
  have hf : DifferentiableAt ℂ (fun s : ℂ ↦ momCosℂ F Γ κ s γ₀ 0 0) 0 := by
    let g : ℂ → (ℂ × ℂ) × (ℂ × ℂ) := fun s ↦ ((s, (γ₀ : ℂ)), ((0 : ℂ), (0 : ℂ)))
    have hg : DifferentiableAt ℂ g 0 :=
      (differentiableAt_id.prodMk (differentiableAt_const (γ₀ : ℂ))).prodMk
        (differentiableAt_const ((0 : ℂ), (0 : ℂ)))
    change DifferentiableAt ℂ
      ((fun v : (ℂ × ℂ) × (ℂ × ℂ) ↦ momCosℂ F Γ κ v.1.1 v.1.2 v.2.1 v.2.2) ∘ g) 0
    exact (analyticAt_momCosℂ F Γ κ ((0, (γ₀ : ℂ)), (0, 0))).differentiableAt.comp
      (x := (0 : ℂ)) hg
  have hreal : ∀ s : ℝ, momCosℂ F Γ κ (s : ℂ) (γ₀ : ℂ) 0 0 =
      ((∫ θ in (0 : ℝ)..(2 * π), (1 * Real.cos θ + 0 * Real.sin θ) *
        Real.exp ((Γ⁻¹ * (1 * s)) * (1 * Real.cos θ + 0 * Real.sin θ)) *
        ∫ t in (0 : ℝ)..(2 * π), Real.exp ((-Γ⁻¹ * F) * t -
          (Γ⁻¹ * (1 * s)) * (1 * Real.cos (t + θ) + 0 * Real.sin (t + θ))) : ℝ) : ℂ) := by
    intro s
    rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) from rfl, momCosℂ_ofReal]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [selfConsistKernel_eq_exp_mul_calI, homogPotentialPer_def, calI_def,
      Finset.Icc_self, Finset.sum_singleton, one_mul, zero_mul, add_zero]
    rw [← mul_assoc]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (by ring) (congrArg Real.exp (by ring)))
      (intervalIntegral.integral_congr fun t _ ↦ congrArg Real.exp (by ring))
  have hd := hasDerivAt_mom_slice_scaled (F := F) hΓ 1 1 0 1 0
    (fun s : ℂ ↦ momCosℂ F Γ κ s γ₀ 0 0) hf hreal
  have hder := hf.hasDerivAt
  rw [hd] at hder
  refine hder.congr_deriv ?_
  push_cast
  ring

theorem hasDerivAt_momSinℂ_h (F : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    HasDerivAt (fun s : ℂ ↦ momSinℂ F Γ κ s γ₀ 0 0)
      ((2 * π * baseExpIntegral F Γ * F / (2 * (Γ ^ 2 + F ^ 2)) : ℝ) : ℂ) 0 := by
  have hf : DifferentiableAt ℂ (fun s : ℂ ↦ momSinℂ F Γ κ s γ₀ 0 0) 0 := by
    let g : ℂ → (ℂ × ℂ) × (ℂ × ℂ) := fun s ↦ ((s, (γ₀ : ℂ)), ((0 : ℂ), (0 : ℂ)))
    have hg : DifferentiableAt ℂ g 0 :=
      (differentiableAt_id.prodMk (differentiableAt_const (γ₀ : ℂ))).prodMk
        (differentiableAt_const ((0 : ℂ), (0 : ℂ)))
    change DifferentiableAt ℂ
      ((fun v : (ℂ × ℂ) × (ℂ × ℂ) ↦ momSinℂ F Γ κ v.1.1 v.1.2 v.2.1 v.2.2) ∘ g) 0
    exact (analyticAt_momSinℂ F Γ κ ((0, (γ₀ : ℂ)), (0, 0))).differentiableAt.comp
      (x := (0 : ℂ)) hg
  have hreal : ∀ s : ℝ, momSinℂ F Γ κ (s : ℂ) (γ₀ : ℂ) 0 0 =
      ((∫ θ in (0 : ℝ)..(2 * π), (0 * Real.cos θ + 1 * Real.sin θ) *
        Real.exp ((Γ⁻¹ * (1 * s)) * (1 * Real.cos θ + 0 * Real.sin θ)) *
        ∫ t in (0 : ℝ)..(2 * π), Real.exp ((-Γ⁻¹ * F) * t -
          (Γ⁻¹ * (1 * s)) * (1 * Real.cos (t + θ) + 0 * Real.sin (t + θ))) : ℝ) : ℂ) := by
    intro s
    rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) from rfl, momSinℂ_ofReal]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [selfConsistKernel_eq_exp_mul_calI, homogPotentialPer_def, calI_def,
      Finset.Icc_self, Finset.sum_singleton, one_mul, zero_mul, add_zero]
    rw [← mul_assoc]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (by ring) (congrArg Real.exp (by ring)))
      (intervalIntegral.integral_congr fun t _ ↦ congrArg Real.exp (by ring))
  have hd := hasDerivAt_mom_slice_scaled (F := F) hΓ 1 1 0 0 1
    (fun s : ℂ ↦ momSinℂ F Γ κ s γ₀ 0 0) hf hreal
  have hder := hf.hasDerivAt
  rw [hd] at hder
  refine hder.congr_deriv ?_
  push_cast
  ring

private lemma momCosℂ_rc_real (F Γ κ γ₀ s : ℝ) :
    momCosℂ F Γ κ 0 γ₀ s 0 =
      ((∫ θ in (0 : ℝ)..(2 * π), (1 * Real.cos θ + 0 * Real.sin θ) *
        Real.exp ((Γ⁻¹ * (γ₀ * κ * s)) * (1 * Real.cos θ + 0 * Real.sin θ)) *
        ∫ t in (0 : ℝ)..(2 * π), Real.exp ((-Γ⁻¹ * F) * t -
          (Γ⁻¹ * (γ₀ * κ * s)) * (1 * Real.cos (t + θ) + 0 * Real.sin (t + θ))) : ℝ) : ℂ) := by
  change momCosℂ F Γ κ ((0 : ℝ) : ℂ) ((γ₀ : ℝ) : ℂ) ((s : ℝ) : ℂ) ((0 : ℝ) : ℂ) = _
  rw [momCosℂ_ofReal]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [selfConsistKernel_eq_exp_mul_calI, homogPotentialPer_def, calI_def,
    Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul, zero_mul, add_zero]
  rw [← mul_assoc]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (by ring) (congrArg Real.exp (by ring)))
    (intervalIntegral.integral_congr fun t _ ↦ congrArg Real.exp (by ring))

private lemma momSinℂ_rc_real (F Γ κ γ₀ s : ℝ) :
    momSinℂ F Γ κ 0 γ₀ s 0 =
      ((∫ θ in (0 : ℝ)..(2 * π), (0 * Real.cos θ + 1 * Real.sin θ) *
        Real.exp ((Γ⁻¹ * (γ₀ * κ * s)) * (1 * Real.cos θ + 0 * Real.sin θ)) *
        ∫ t in (0 : ℝ)..(2 * π), Real.exp ((-Γ⁻¹ * F) * t -
          (Γ⁻¹ * (γ₀ * κ * s)) * (1 * Real.cos (t + θ) + 0 * Real.sin (t + θ))) : ℝ) : ℂ) := by
  change momSinℂ F Γ κ ((0 : ℝ) : ℂ) ((γ₀ : ℝ) : ℂ) ((s : ℝ) : ℂ) ((0 : ℝ) : ℂ) = _
  rw [momSinℂ_ofReal]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [selfConsistKernel_eq_exp_mul_calI, homogPotentialPer_def, calI_def,
    Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul, zero_mul, add_zero]
  rw [← mul_assoc]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (by ring) (congrArg Real.exp (by ring)))
    (intervalIntegral.integral_congr fun t _ ↦ congrArg Real.exp (by ring))

private lemma momCosℂ_rs_real (F Γ κ γ₀ s : ℝ) :
    momCosℂ F Γ κ 0 γ₀ 0 s =
      ((∫ θ in (0 : ℝ)..(2 * π), (1 * Real.cos θ + 0 * Real.sin θ) *
        Real.exp ((Γ⁻¹ * (γ₀ * κ * s)) * (0 * Real.cos θ + 1 * Real.sin θ)) *
        ∫ t in (0 : ℝ)..(2 * π), Real.exp ((-Γ⁻¹ * F) * t -
          (Γ⁻¹ * (γ₀ * κ * s)) * (0 * Real.cos (t + θ) + 1 * Real.sin (t + θ))) : ℝ) : ℂ) := by
  change momCosℂ F Γ κ ((0 : ℝ) : ℂ) ((γ₀ : ℝ) : ℂ) ((0 : ℝ) : ℂ) ((s : ℝ) : ℂ) = _
  rw [momCosℂ_ofReal]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [selfConsistKernel_eq_exp_mul_calI, homogPotentialPer_def, calI_def,
    Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul, zero_mul, add_zero, zero_add]
  rw [← mul_assoc]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (by ring) (congrArg Real.exp (by ring)))
    (intervalIntegral.integral_congr fun t _ ↦ congrArg Real.exp (by ring))

private lemma momSinℂ_rs_real (F Γ κ γ₀ s : ℝ) :
    momSinℂ F Γ κ 0 γ₀ 0 s =
      ((∫ θ in (0 : ℝ)..(2 * π), (0 * Real.cos θ + 1 * Real.sin θ) *
        Real.exp ((Γ⁻¹ * (γ₀ * κ * s)) * (0 * Real.cos θ + 1 * Real.sin θ)) *
        ∫ t in (0 : ℝ)..(2 * π), Real.exp ((-Γ⁻¹ * F) * t -
          (Γ⁻¹ * (γ₀ * κ * s)) * (0 * Real.cos (t + θ) + 1 * Real.sin (t + θ))) : ℝ) : ℂ) := by
  change momSinℂ F Γ κ ((0 : ℝ) : ℂ) ((γ₀ : ℝ) : ℂ) ((0 : ℝ) : ℂ) ((s : ℝ) : ℂ) = _
  rw [momSinℂ_ofReal]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [selfConsistKernel_eq_exp_mul_calI, homogPotentialPer_def, calI_def,
    Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul, zero_mul, add_zero, zero_add]
  rw [← mul_assoc]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (by ring) (congrArg Real.exp (by ring)))
    (intervalIntegral.integral_congr fun t _ ↦ congrArg Real.exp (by ring))

/-! ### Explicit `2 × 2` Jacobian and invertibility -/

/-- Explicit `2 × 2` Jacobian `D_r Φ((0, γ₀), (0, 0))` in `(r_c, r_s)`. -/
def momResidualJacR (F Γ κ γ₀ : ℝ) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  let c : ℂ := ((γ₀ * κ / (2 * (Γ ^ 2 + F ^ 2)) : ℝ) : ℂ)
  let p : ℂ := c * (Γ : ℂ) - 1
  let q : ℂ := -(c * (F : ℂ))
  { toFun := fun v ↦ (p * v.1 + q * v.2, -q * v.1 + p * v.2)
    map_add' := fun u v ↦ by ext <;> dsimp <;> ring
    map_smul' := fun r u ↦ by ext <;> dsimp <;> ring }

theorem momResidualJacR_def (F Γ κ γ₀ : ℝ) (v : ℂ × ℂ) :
    momResidualJacR F Γ κ γ₀ v =
      ((((γ₀ * κ / (2 * (Γ ^ 2 + F ^ 2)) : ℝ) : ℂ) * Γ - 1) * v.1 -
          (((γ₀ * κ / (2 * (Γ ^ 2 + F ^ 2)) : ℝ) : ℂ) * F) * v.2,
       (((γ₀ * κ / (2 * (Γ ^ 2 + F ^ 2)) : ℝ) : ℂ) * F) * v.1 +
          (((γ₀ * κ / (2 * (Γ ^ 2 + F ^ 2)) : ℝ) : ℂ) * Γ - 1) * v.2) := by
  ext
  · simp [momResidualJacR, sub_eq_add_neg]
  · simp [momResidualJacR]

theorem momResidualJacR_det_pos {F Γ κ γ₀ : ℝ} (hF : F ≠ 0) :
    let c := γ₀ * κ / (2 * (Γ ^ 2 + F ^ 2))
    0 < (1 - c * Γ) ^ 2 + (c * F) ^ 2 := by
  intro c
  have hGF : 0 < Γ ^ 2 + F ^ 2 := by positivity
  have hid : (1 - c * Γ) ^ 2 + (c * F) ^ 2 =
      ((Γ - γ₀ * κ / 2) ^ 2 + F ^ 2) / (Γ ^ 2 + F ^ 2) := by
    dsimp only [c]
    field_simp [hGF.ne']
    ring
  rw [hid]
  exact div_pos (by positivity) hGF

/-- Explicit continuous linear equivalence inverting `D_r Φ((0, γ₀), (0, 0))` for all `F ≠ 0`. -/
def momResidualLinearEquiv {F : ℝ} (hF : F ≠ 0) (Γ κ γ₀ : ℝ) :
    (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
  let c : ℝ := γ₀ * κ / (2 * (Γ ^ 2 + F ^ 2))
  let p : ℂ := ((c : ℝ) : ℂ) * (Γ : ℂ) - 1
  let q : ℂ := -(((c : ℝ) : ℂ) * (F : ℂ))
  let Δ : ℂ := p ^ 2 + q ^ 2
  have hΔ : Δ ≠ 0 := by
    have hΔr : (((1 - c * Γ) ^ 2 + (c * F) ^ 2 : ℝ) : ℂ) = Δ := by
      dsimp only [Δ, p, q]; push_cast; ring
    rw [← hΔr]
    exact Complex.ofReal_ne_zero.mpr (momResidualJacR_det_pos hF).ne'
  ContinuousLinearEquiv.equivOfInverse (momResidualJacR F Γ κ γ₀)
    { toFun := fun w ↦ (Δ⁻¹ * (p * w.1 - q * w.2), Δ⁻¹ * (q * w.1 + p * w.2))
      map_add' := fun u v ↦ by ext <;> dsimp <;> ring
      map_smul' := fun r u ↦ by ext <;> dsimp <;> ring }
    (fun v ↦ by
      ext <;>
      · simp only [momResidualJacR_def, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
          AddHom.coe_mk]
        field_simp [hΔ]
        dsimp only [Δ, p, q, c]
        ring)
    (fun w ↦ by
      ext <;>
      · simp only [momResidualJacR_def, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
          AddHom.coe_mk]
        field_simp [hΔ]
        dsimp only [Δ, p, q, c]
        ring)

theorem coe_momResidualLinearEquiv {F : ℝ} (hF : F ≠ 0) (Γ κ γ₀ : ℝ) :
    (momResidualLinearEquiv hF Γ κ γ₀ : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) =
      momResidualJacR F Γ κ γ₀ := rfl

private theorem hasDerivAt_div_zero_num {f g : ℂ → ℂ} {d z : ℂ}
    (hf : HasDerivAt f d 0) (hf0 : f 0 = 0)
    (hg : DifferentiableAt ℂ g 0) (hg0 : g 0 = z) (hz : z ≠ 0) :
    HasDerivAt (fun s ↦ f s / g s) (d / z) 0 := by
  have h := hf.div hg.hasDerivAt (hg0 ▸ hz)
  rw [hf0, hg0, zero_mul, sub_zero, show d * z / z ^ 2 = d / z by field_simp [hz]] at h
  exact h

theorem fderiv_momResidualℂ_inr (F : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    fderiv ℂ (momResidualℂ F Γ κ) ((0, (γ₀ : ℂ)), (0, 0)) ∘L
        ContinuousLinearMap.inr ℂ (ℂ × ℂ) (ℂ × ℂ) =
      momResidualJacR F Γ κ γ₀ := by
  let u : (ℂ × ℂ) × (ℂ × ℂ) := ((0, (γ₀ : ℂ)), (0, 0))
  have han := analyticAt_momResidualℂ F Γ κ (u := u) (normZℂ_zero_ne_zero F Γ κ γ₀)
  have hf_r : DifferentiableAt ℂ (fun r : ℂ × ℂ ↦ momResidualℂ F Γ κ ((0, (γ₀ : ℂ)), r)) (0, 0) :=
    han.differentiableAt.comp (0, 0) ((differentiableAt_const _).prodMk differentiableAt_id)
  have hinr : fderiv ℂ (fun r : ℂ × ℂ ↦ ((0, (γ₀ : ℂ)), r)) (0, 0) =
      ContinuousLinearMap.inr ℂ (ℂ × ℂ) (ℂ × ℂ) :=
    ((hasFDerivAt_const ((0, (γ₀ : ℂ)) : ℂ × ℂ) (0, 0)).prodMk (hasFDerivAt_id (0, 0))).fderiv
  have hf_eq : fderiv ℂ (momResidualℂ F Γ κ) u ∘L ContinuousLinearMap.inr ℂ (ℂ × ℂ) (ℂ × ℂ) =
      fderiv ℂ (fun r : ℂ × ℂ ↦ momResidualℂ F Γ κ ((0, (γ₀ : ℂ)), r)) (0, 0) := by
    rw [← hinr, ← fderiv_comp (0, 0) han.differentiableAt
      ((differentiableAt_const _).prodMk differentiableAt_id)]
    rfl
  rw [hf_eq]
  have hZ0 := normZℂ_zero F Γ κ γ₀
  have hZ0_ne := normZℂ_zero_ne_zero F Γ κ γ₀
  let slice1 : ℂ → (ℂ × ℂ) × (ℂ × ℂ) := fun s ↦ (((0 : ℂ), (γ₀ : ℂ)), (s, (0 : ℂ)))
  let slice2 : ℂ → (ℂ × ℂ) × (ℂ × ℂ) := fun s ↦ (((0 : ℂ), (γ₀ : ℂ)), ((0 : ℂ), s))
  have hds1 : DifferentiableAt ℂ slice1 0 :=
    (differentiableAt_const ((0 : ℂ), (γ₀ : ℂ))).prodMk
      (differentiableAt_id.prodMk (differentiableAt_const (0 : ℂ)))
  have hds2 : DifferentiableAt ℂ slice2 0 :=
    (differentiableAt_const ((0 : ℂ), (γ₀ : ℂ))).prodMk
      ((differentiableAt_const (0 : ℂ)).prodMk differentiableAt_id)
  have hZ_diff_rc : DifferentiableAt ℂ (fun s : ℂ ↦ normZℂ F Γ κ 0 γ₀ s 0) 0 := by
    change DifferentiableAt ℂ
      ((fun v : (ℂ × ℂ) × (ℂ × ℂ) ↦ normZℂ F Γ κ v.1.1 v.1.2 v.2.1 v.2.2) ∘ slice1) 0
    exact (analyticAt_normZℂ F Γ κ u).differentiableAt.comp (x := (0 : ℂ)) hds1
  have hZ_diff_rs : DifferentiableAt ℂ (fun s : ℂ ↦ normZℂ F Γ κ 0 γ₀ 0 s) 0 := by
    change DifferentiableAt ℂ
      ((fun v : (ℂ × ℂ) × (ℂ × ℂ) ↦ normZℂ F Γ κ v.1.1 v.1.2 v.2.1 v.2.2) ∘ slice2) 0
    exact (analyticAt_normZℂ F Γ κ u).differentiableAt.comp (x := (0 : ℂ)) hds2
  have hmc_rc_d : DifferentiableAt ℂ (fun s : ℂ ↦ momCosℂ F Γ κ 0 γ₀ s 0) 0 := by
    change DifferentiableAt ℂ
      ((fun v : (ℂ × ℂ) × (ℂ × ℂ) ↦ momCosℂ F Γ κ v.1.1 v.1.2 v.2.1 v.2.2) ∘ slice1) 0
    exact (analyticAt_momCosℂ F Γ κ u).differentiableAt.comp (x := (0 : ℂ)) hds1
  have hms_rc_d : DifferentiableAt ℂ (fun s : ℂ ↦ momSinℂ F Γ κ 0 γ₀ s 0) 0 := by
    change DifferentiableAt ℂ
      ((fun v : (ℂ × ℂ) × (ℂ × ℂ) ↦ momSinℂ F Γ κ v.1.1 v.1.2 v.2.1 v.2.2) ∘ slice1) 0
    exact (analyticAt_momSinℂ F Γ κ u).differentiableAt.comp (x := (0 : ℂ)) hds1
  have hmc_rs_d : DifferentiableAt ℂ (fun s : ℂ ↦ momCosℂ F Γ κ 0 γ₀ 0 s) 0 := by
    change DifferentiableAt ℂ
      ((fun v : (ℂ × ℂ) × (ℂ × ℂ) ↦ momCosℂ F Γ κ v.1.1 v.1.2 v.2.1 v.2.2) ∘ slice2) 0
    exact (analyticAt_momCosℂ F Γ κ u).differentiableAt.comp (x := (0 : ℂ)) hds2
  have hms_rs_d : DifferentiableAt ℂ (fun s : ℂ ↦ momSinℂ F Γ κ 0 γ₀ 0 s) 0 := by
    change DifferentiableAt ℂ
      ((fun v : (ℂ × ℂ) × (ℂ × ℂ) ↦ momSinℂ F Γ κ v.1.1 v.1.2 v.2.1 v.2.2) ∘ slice2) 0
    exact (analyticAt_momSinℂ F Γ κ u).differentiableAt.comp (x := (0 : ℂ)) hds2
  let c : ℂ := ((γ₀ * κ / (2 * (Γ ^ 2 + F ^ 2)) : ℝ) : ℂ)
  have hmc_rc_val : deriv (fun s : ℂ ↦ momCosℂ F Γ κ 0 γ₀ s 0) 0 =
      ((2 * π * baseExpIntegral F Γ : ℝ) : ℂ) * (c * (Γ : ℂ)) := by
    rw [hasDerivAt_mom_slice_scaled (F := F) hΓ (γ₀ * κ) 1 0 1 0 _ hmc_rc_d
      (fun s ↦ momCosℂ_rc_real F Γ κ γ₀ s)]
    dsimp only [c]; push_cast; ring
  have hms_rc_val : deriv (fun s : ℂ ↦ momSinℂ F Γ κ 0 γ₀ s 0) 0 =
      ((2 * π * baseExpIntegral F Γ : ℝ) : ℂ) * (c * (F : ℂ)) := by
    rw [hasDerivAt_mom_slice_scaled (F := F) hΓ (γ₀ * κ) 1 0 0 1 _ hms_rc_d
      (fun s ↦ momSinℂ_rc_real F Γ κ γ₀ s)]
    dsimp only [c]; push_cast; ring
  have hmc_rs_val : deriv (fun s : ℂ ↦ momCosℂ F Γ κ 0 γ₀ 0 s) 0 =
      ((2 * π * baseExpIntegral F Γ : ℝ) : ℂ) * (-(c * (F : ℂ))) := by
    rw [hasDerivAt_mom_slice_scaled (F := F) hΓ (γ₀ * κ) 0 1 1 0 _ hmc_rs_d
      (fun s ↦ momCosℂ_rs_real F Γ κ γ₀ s)]
    dsimp only [c]; push_cast; ring
  have hms_rs_val : deriv (fun s : ℂ ↦ momSinℂ F Γ κ 0 γ₀ 0 s) 0 =
      ((2 * π * baseExpIntegral F Γ : ℝ) : ℂ) * (c * (Γ : ℂ)) := by
    rw [hasDerivAt_mom_slice_scaled (F := F) hΓ (γ₀ * κ) 0 1 0 1 _ hms_rs_d
      (fun s ↦ momSinℂ_rs_real F Γ κ γ₀ s)]
    dsimp only [c]; push_cast; ring
  have hZ_nz : ((2 * π * baseExpIntegral F Γ : ℝ) : ℂ) ≠ 0 := by
    rw [← hZ0]; exact hZ0_ne
  have h_e1 : HasDerivAt (fun s : ℂ ↦ momResidualℂ F Γ κ ((0, (γ₀ : ℂ)), (s, 0)))
      (momResidualJacR F Γ κ γ₀ (1, 0)) 0 := by
    have hmc_hd : HasDerivAt (fun s : ℂ ↦ momCosℂ F Γ κ 0 γ₀ s 0)
        (((2 * π * baseExpIntegral F Γ : ℝ) : ℂ) * (c * (Γ : ℂ))) 0 := by
      have h := hmc_rc_d.hasDerivAt; rwa [hmc_rc_val] at h
    have hms_hd : HasDerivAt (fun s : ℂ ↦ momSinℂ F Γ κ 0 γ₀ s 0)
        (((2 * π * baseExpIntegral F Γ : ℝ) : ℂ) * (c * (F : ℂ))) 0 := by
      have h := hms_rc_d.hasDerivAt; rwa [hms_rc_val] at h
    have h1 : HasDerivAt (fun s : ℂ ↦ momCosℂ F Γ κ 0 γ₀ s 0 / normZℂ F Γ κ 0 γ₀ s 0 - s)
        (c * (Γ : ℂ) - 1) 0 := by
      have hdiv := hasDerivAt_div_zero_num hmc_hd (momCosℂ_zero F Γ κ γ₀) hZ_diff_rc hZ0 hZ_nz
      rw [mul_div_cancel_left₀ _ hZ_nz] at hdiv
      exact hdiv.sub (hasDerivAt_id' 0)
    have h2 : HasDerivAt (fun s : ℂ ↦ momSinℂ F Γ κ 0 γ₀ s 0 / normZℂ F Γ κ 0 γ₀ s 0 - 0)
        (c * (F : ℂ)) 0 := by
      have hdiv := hasDerivAt_div_zero_num hms_hd (momSinℂ_zero F Γ κ γ₀) hZ_diff_rc hZ0 hZ_nz
      rw [mul_div_cancel_left₀ _ hZ_nz] at hdiv
      exact (hdiv.sub (hasDerivAt_const 0 0)).congr_deriv (sub_zero _)
    refine (HasFDerivAt.hasDerivAt (h1.hasFDerivAt.prodMk h2.hasFDerivAt)).congr_deriv ?_
    ext <;> simp [momResidualJacR_def, c]
  have h_e2 : HasDerivAt (fun s : ℂ ↦ momResidualℂ F Γ κ ((0, (γ₀ : ℂ)), (0, s)))
      (momResidualJacR F Γ κ γ₀ (0, 1)) 0 := by
    have hmc_hd : HasDerivAt (fun s : ℂ ↦ momCosℂ F Γ κ 0 γ₀ 0 s)
        (((2 * π * baseExpIntegral F Γ : ℝ) : ℂ) * (-(c * (F : ℂ)))) 0 := by
      have h := hmc_rs_d.hasDerivAt; rwa [hmc_rs_val] at h
    have hms_hd : HasDerivAt (fun s : ℂ ↦ momSinℂ F Γ κ 0 γ₀ 0 s)
        (((2 * π * baseExpIntegral F Γ : ℝ) : ℂ) * (c * (Γ : ℂ))) 0 := by
      have h := hms_rs_d.hasDerivAt; rwa [hms_rs_val] at h
    have h1 : HasDerivAt (fun s : ℂ ↦ momCosℂ F Γ κ 0 γ₀ 0 s / normZℂ F Γ κ 0 γ₀ 0 s - 0)
        (-(c * (F : ℂ))) 0 := by
      have hdiv := hasDerivAt_div_zero_num hmc_hd (momCosℂ_zero F Γ κ γ₀) hZ_diff_rs hZ0 hZ_nz
      rw [mul_div_cancel_left₀ _ hZ_nz] at hdiv
      exact (hdiv.sub (hasDerivAt_const 0 0)).congr_deriv (sub_zero _)
    have h2 : HasDerivAt (fun s : ℂ ↦ momSinℂ F Γ κ 0 γ₀ 0 s / normZℂ F Γ κ 0 γ₀ 0 s - s)
        (c * (Γ : ℂ) - 1) 0 := by
      have hdiv := hasDerivAt_div_zero_num hms_hd (momSinℂ_zero F Γ κ γ₀) hZ_diff_rs hZ0 hZ_nz
      rw [mul_div_cancel_left₀ _ hZ_nz] at hdiv
      exact hdiv.sub (hasDerivAt_id' 0)
    refine (HasFDerivAt.hasDerivAt (h1.hasFDerivAt.prodMk h2.hasFDerivAt)).congr_deriv ?_
    ext <;> simp [momResidualJacR_def, c]
  have hv1 : fderiv ℂ (fun r : ℂ × ℂ ↦ momResidualℂ F Γ κ ((0, (γ₀ : ℂ)), r)) (0, 0) (1, 0) =
      momResidualJacR F Γ κ γ₀ (1, 0) := by
    have hs : HasDerivAt (fun s : ℂ ↦ (s, (0 : ℂ))) (1, 0) 0 :=
      (HasFDerivAt.hasDerivAt ((hasDerivAt_id' (0 : ℂ)).hasFDerivAt.prodMk
        (hasDerivAt_const (0 : ℂ) (0 : ℂ)).hasFDerivAt)).congr_deriv (by ext <;> simp)
    have hcomp : HasDerivAt (fun s : ℂ ↦ momResidualℂ F Γ κ ((0, (γ₀ : ℂ)), (s, 0)))
        (fderiv ℂ (fun r : ℂ × ℂ ↦ momResidualℂ F Γ κ ((0, (γ₀ : ℂ)), r)) (0, 0) (1, 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt (f := fun s : ℂ ↦ (s, (0 : ℂ)))
        (l := fun r : ℂ × ℂ ↦ momResidualℂ F Γ κ ((0, (γ₀ : ℂ)), r)) 0 hf_r.hasFDerivAt hs
    exact hcomp.unique h_e1
  have hv2 : fderiv ℂ (fun r : ℂ × ℂ ↦ momResidualℂ F Γ κ ((0, (γ₀ : ℂ)), r)) (0, 0) (0, 1) =
      momResidualJacR F Γ κ γ₀ (0, 1) := by
    have hs : HasDerivAt (fun s : ℂ ↦ ((0 : ℂ), s)) (0, 1) 0 :=
      (HasFDerivAt.hasDerivAt ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).hasFDerivAt.prodMk
        (hasDerivAt_id' (0 : ℂ)).hasFDerivAt)).congr_deriv (by ext <;> simp)
    have hcomp : HasDerivAt (fun s : ℂ ↦ momResidualℂ F Γ κ ((0, (γ₀ : ℂ)), (0, s)))
        (fderiv ℂ (fun r : ℂ × ℂ ↦ momResidualℂ F Γ κ ((0, (γ₀ : ℂ)), r)) (0, 0) (0, 1)) 0 :=
      HasFDerivAt.comp_hasDerivAt (f := fun s : ℂ ↦ ((0 : ℂ), s))
        (l := fun r : ℂ × ℂ ↦ momResidualℂ F Γ κ ((0, (γ₀ : ℂ)), r)) 0 hf_r.hasFDerivAt hs
    exact hcomp.unique h_e2
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv : v = v.1 • ((1 : ℂ), (0 : ℂ)) + v.2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
  conv_lhs => rw [hv, map_add, map_smul, map_smul, hv1, hv2]
  conv_rhs => rw [hv, map_add, map_smul, map_smul]

end Papers.arxiv_2603_18185
