/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haihua Liang, Jianfeng Huang, "Bifurcation
   of limit cycles in a class of piecewise smooth generalized Abel equations with two asymmetric
   zones", arXiv:2603.25149, https://arxiv.org/abs/2603.25149. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25149.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-Order Melnikov Formulas and Second-Order Integral Reduction

Symmetry identities and splitting formulas for the basis integrals `(equa2-1)`, the explicit
first-order Melnikov representations `(equa6)` and `prop1`, the vanishing of the quadratic
first-order perturbation integral `(equa4-2a1)`, and the reduced integral expression `(equa7-2)` for
the second-order Melnikov function of `arXiv:2603.25149`.

## Main declarations

* `integCos_symm`, `integSin_symm`, `integThetaSin_symm`, `integSin_zero_two_pi`,
  `integCos_zero_two_pi`, `integThetaSin_zero_two_pi`: `2π - θ` reflection symmetries on basis
  integrals `(equa2-1)`.
* `lemforSCD_part1`, `lemforSCD_part2`: zone-splitting identities (`lemforSCD`).
* `abelM1_eq_zoneMeanDrift_add`, `integral_trigPoly_mul_abs_rpow`, `prop1_case1`, `prop1_case2`,
  `prop1_case3_pi`, `prop1_case3_two_pi`, `prop1_case3_two_pi_of_zonesAgree`: first-order
  Melnikov expansions `(equa6)` and `prop1`.
* `IsQtildeOddShift`, `integral_qtilde_shift_pi_even`, `equa4_2a1_zero`, `abelS1_eq_integral_add`,
  `signedSecondOrderI`, `abelM2_eq_drift_add_signedI`: vanishing of `(equa4-2a1)` and the
  second-order reduction `(equa7-2)`.

## Source correspondence

* `LiangHuang-PiecewiseAbelEqu-ANS-accept.tex` (`arXiv:2603.25149`),
  and `\label{equa7-2}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter intervalIntegral MeasureTheory Real Set

namespace Papers.arxiv_2603_25149

/-! ### 1. Continuity, Integrability, and Reflection Symmetries for Basis Integrals -/

section BasisSymmetries

private lemma cos_nat_mul_two_pi_sub (k : ℕ) (θ : ℝ) :
    cos ((k : ℝ) * (2 * π - θ)) = cos ((k : ℝ) * θ) := by
  have hsin : sin ((k : ℝ) * (2 * π)) = 0 := by simpa using sin_add_nat_mul_two_pi 0 k
  rw [mul_sub, cos_sub, cos_nat_mul_two_pi, hsin]
  ring

private lemma sin_nat_mul_two_pi_sub (k : ℕ) (θ : ℝ) :
    sin ((k : ℝ) * (2 * π - θ)) = -sin ((k : ℝ) * θ) := by
  have hsin : sin ((k : ℝ) * (2 * π)) = 0 := by simpa using sin_add_nat_mul_two_pi 0 k
  rw [mul_sub, sin_sub, cos_nat_mul_two_pi, hsin]
  ring

private lemma intervalIntegrable_ite_lt {θ₁ a b : ℝ} {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    IntervalIntegrable (fun θ ↦ if θ < θ₁ then f θ else g θ) volume a b := by
  have hdom : IntervalIntegrable (fun θ ↦ ‖f θ‖ + ‖g θ‖) volume a b :=
    (hf.norm.add hg.norm).intervalIntegrable a b
  have hmeas : AEStronglyMeasurable (fun θ ↦ if θ < θ₁ then f θ else g θ)
      (volume.restrict (uIoc a b)) :=
    (hf.measurable.ite measurableSet_Iio hg.measurable).aestronglyMeasurable
  refine hdom.mono_fun' hmeas (Filter.Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  split_ifs
  · exact le_add_of_nonneg_right (norm_nonneg (g θ))
  · exact le_add_of_nonneg_left (norm_nonneg (f θ))

private lemma continuous_evalPlus (m : ℕ) (c : TwoZoneTrigCoeffs) :
    Continuous (fun θ ↦ c.evalPlus m θ) :=
  (contDiff_trigPoly m c.aP c.bP (n := 0)).continuous.congr
    fun θ ↦ (TwoZoneTrigCoeffs.evalPlus_apply m c θ).symm

private lemma continuous_evalMinus (m : ℕ) (c : TwoZoneTrigCoeffs) :
    Continuous (fun θ ↦ c.evalMinus m θ) :=
  (contDiff_trigPoly m c.aM c.bM (n := 0)).continuous.congr
    fun θ ↦ (TwoZoneTrigCoeffs.evalMinus_apply m c θ).symm

/-- Continuity of `θ ↦ |1 + ρ - cos θ| ^ β` on `ℝ` whenever `ρ ∈ (-∞, -2) ∪ (0, +∞)`. -/
theorem continuous_abs_one_add_sub_cos_rpow {ρ : ℝ}
    (hρ : ρ ∈ reducedNegComponent ∪ reducedPosComponent) (β : ℝ) :
    Continuous (fun θ : ℝ ↦ |1 + ρ - cos θ| ^ β) := by
  refine ((continuous_const.sub continuous_cos).abs).rpow continuous_const fun θ ↦ ?_
  exact Or.inl (abs_ne_zero.mpr (one_add_sub_cos_ne_zero hρ))

/-- Interval integrability of the basis cosine integrand on any `[a, b]` for
`ρ ∈ (-∞, -2) ∪ (0, +∞)`. -/
theorem intervalIntegrable_integCos (k : ℕ) (a b : ℝ) {ρ : ℝ}
    (hρ : ρ ∈ reducedNegComponent ∪ reducedPosComponent) (β : ℝ) :
    IntervalIntegrable (fun θ ↦ cos ((k : ℝ) * θ) * |1 + ρ - cos θ| ^ β) volume a b :=
  ((continuous_cos.comp (continuous_const.mul continuous_id)).mul
    (continuous_abs_one_add_sub_cos_rpow hρ β)).intervalIntegrable a b

/-- Interval integrability of the basis sine integrand on any `[a, b]` for
`ρ ∈ (-∞, -2) ∪ (0, +∞)`. -/
theorem intervalIntegrable_integSin (k : ℕ) (a b : ℝ) {ρ : ℝ}
    (hρ : ρ ∈ reducedNegComponent ∪ reducedPosComponent) (β : ℝ) :
    IntervalIntegrable (fun θ ↦ sin ((k : ℝ) * θ) * |1 + ρ - cos θ| ^ β) volume a b :=
  ((continuous_sin.comp (continuous_const.mul continuous_id)).mul
    (continuous_abs_one_add_sub_cos_rpow hρ β)).intervalIntegrable a b

/-- Interval integrability of the basis secular sine integrand on any `[a, b]` for
`ρ ∈ (-∞, -2) ∪ (0, +∞)`. -/
theorem intervalIntegrable_integThetaSin (k : ℕ) (a b : ℝ) {ρ : ℝ}
    (hρ : ρ ∈ reducedNegComponent ∪ reducedPosComponent) (β : ℝ) :
    IntervalIntegrable (fun θ ↦ θ * sin ((k : ℝ) * θ) * |1 + ρ - cos θ| ^ β) volume a b :=
  ((continuous_id.mul (continuous_sin.comp (continuous_const.mul continuous_id))).mul
    (continuous_abs_one_add_sub_cos_rpow hρ β)).intervalIntegrable a b

/-- Reflection symmetry `C_k^{[2π - b, 2π - a]}(ρ, β) = C_k^{[a, b]}(ρ, β)` around `θ = π`. -/
theorem integCos_symm (k : ℕ) (a b ρ β : ℝ) :
    integCos k (2 * π - b) (2 * π - a) ρ β = integCos k a b ρ β := by
  rw [integCos_apply, integCos_apply, ← intervalIntegral.integral_comp_sub_left _ (2 * π)]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [cos_nat_mul_two_pi_sub, cos_two_pi_sub]

/-- Reflection antisymmetry `S_k^{[2π - b, 2π - a]}(ρ, β) = -S_k^{[a, b]}(ρ, β)` around `θ = π`. -/
theorem integSin_symm (k : ℕ) (a b ρ β : ℝ) :
    integSin k (2 * π - b) (2 * π - a) ρ β = -integSin k a b ρ β := by
  rw [integSin_apply, integSin_apply, ← intervalIntegral.integral_comp_sub_left _ (2 * π),
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [sin_nat_mul_two_pi_sub, cos_two_pi_sub, neg_mul]

/-- Reflection identity
`D_k^{[2π - b, 2π - a]}(ρ, β) = D_k^{[a, b]}(ρ, β) - 2π S_k^{[a, b]}(ρ, β)` on the reduced
annulus. -/
theorem integThetaSin_symm (k : ℕ) (a b : ℝ) {ρ : ℝ}
    (hρ : ρ ∈ reducedNegComponent ∪ reducedPosComponent) (β : ℝ) :
    integThetaSin k (2 * π - b) (2 * π - a) ρ β =
      integThetaSin k a b ρ β - 2 * π * integSin k a b ρ β := by
  rw [integThetaSin_apply, integThetaSin_apply, integSin_apply,
    ← intervalIntegral.integral_comp_sub_left _ (2 * π)]
  have heq : (fun θ ↦ (2 * π - θ) * sin ((k : ℝ) * (2 * π - θ)) *
        |1 + ρ - cos (2 * π - θ)| ^ β) =
      fun θ ↦ θ * sin ((k : ℝ) * θ) * |1 + ρ - cos θ| ^ β -
        2 * π * (sin ((k : ℝ) * θ) * |1 + ρ - cos θ| ^ β) := by
    ext θ
    rw [sin_nat_mul_two_pi_sub, cos_two_pi_sub]
    ring
  rw [heq, intervalIntegral.integral_sub (intervalIntegrable_integThetaSin k a b hρ β)
    ((intervalIntegrable_integSin k a b hρ β).const_mul (2 * π)),
    intervalIntegral.integral_const_mul]

/-- Full-period vanishing `S_k^{[0, 2π]}(ρ, β) = 0`. -/
theorem integSin_zero_two_pi (k : ℕ) (ρ β : ℝ) : integSin k 0 (2 * π) ρ β = 0 := by
  have hsym := integSin_symm k 0 (2 * π) ρ β
  rw [sub_self, sub_zero] at hsym
  linarith

/-- Full-period doubling `C_k^{[0, 2π]}(ρ, β) = 2 C_k^{[0, π]}(ρ, β)`. -/
theorem integCos_zero_two_pi (k : ℕ) (ρ β : ℝ) :
    integCos k 0 (2 * π) ρ β = 2 * integCos k 0 π ρ β := by
  let f : ℝ → ℝ := fun θ ↦ cos ((k : ℝ) * θ) * |1 + ρ - cos θ| ^ β
  have hsym : (∫ θ in π..(2 * π), f θ) = ∫ θ in (0 : ℝ)..π, f θ := by
    simpa [integCos_apply, f, show (2 : ℝ) * π - π = π by ring] using integCos_symm k 0 π ρ β
  by_cases hi : IntervalIntegrable f volume 0 π
  · have hi2 : IntervalIntegrable f volume π (2 * π) := by
      have hcomp := hi.comp_sub_left (2 * π)
      have h0 : 2 * π - (0 : ℝ) = 2 * π := by ring
      have hp : 2 * π - π = π := by ring
      rw [h0, hp] at hcomp
      exact hcomp.symm.congr fun θ _ ↦ by
        dsimp only [f]
        rw [cos_nat_mul_two_pi_sub, cos_two_pi_sub]
    rw [integCos_apply, integCos_apply]
    change (∫ θ in (0 : ℝ)..(2 * π), f θ) = 2 * ∫ θ in (0 : ℝ)..π, f θ
    rw [← intervalIntegral.integral_add_adjacent_intervals hi hi2, hsym]
    ring
  · have hi2 : ¬ IntervalIntegrable f volume 0 (2 * π) := by
      intro h02
      apply hi
      refine h02.mono_set ?_
      rw [uIcc_of_le (by positivity), uIcc_of_le (by positivity)]
      exact Icc_subset_Icc_right (by linarith [pi_pos])
    rw [integCos_apply, integCos_apply]
    change (∫ θ in (0 : ℝ)..(2 * π), f θ) = 2 * ∫ θ in (0 : ℝ)..π, f θ
    rw [intervalIntegral.integral_undef hi, intervalIntegral.integral_undef hi2, mul_zero]

/-- Full-period identity `D_k^{[0, 2π]}(ρ, β) = 2 D_k^{[0, π]}(ρ, β) - 2π S_k^{[0, π]}(ρ, β)`
on the reduced annulus. -/
theorem integThetaSin_zero_two_pi (k : ℕ) {ρ : ℝ}
    (hρ : ρ ∈ reducedNegComponent ∪ reducedPosComponent) (β : ℝ) :
    integThetaSin k 0 (2 * π) ρ β =
      2 * integThetaSin k 0 π ρ β - 2 * π * integSin k 0 π ρ β := by
  have hsplit : integThetaSin k 0 (2 * π) ρ β =
      integThetaSin k 0 π ρ β + integThetaSin k π (2 * π) ρ β := by
    rw [integThetaSin_apply, integThetaSin_apply, integThetaSin_apply]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_integThetaSin k 0 π hρ β)
      (intervalIntegrable_integThetaSin k π (2 * π) hρ β)).symm
  have hsym := integThetaSin_symm k 0 π hρ β
  rw [show (2 : ℝ) * π - π = π by ring, sub_zero] at hsym
  linarith

/-- Vanishing of the `k = 0` sine basis integral `S_0^{[a, b]}(ρ, β) = 0`. -/
theorem integSin_zero (a b ρ β : ℝ) : integSin 0 a b ρ β = 0 := by
  simp [integSin_apply]

/-- First part of Lemma `lemforSCD`: expressing `[θ₁, 2π]` basis integrals in terms of `[0, θ₁]`
and `[θ₁, π]` for `ρ ∈ (-∞, -2) ∪ (0, +∞)`. -/
theorem lemforSCD_part1 (k : ℕ) (θ₁ : ℝ) {ρ : ℝ}
    (hρ : ρ ∈ reducedNegComponent ∪ reducedPosComponent) (β : ℝ) :
    integSin k θ₁ (2 * π) ρ β = -integSin k 0 θ₁ ρ β ∧
      integCos k θ₁ (2 * π) ρ β = integCos k 0 θ₁ ρ β + 2 * integCos k θ₁ π ρ β ∧
      integThetaSin k θ₁ (2 * π) ρ β =
        integThetaSin k 0 θ₁ ρ β + 2 * integThetaSin k θ₁ π ρ β -
          2 * π * (integSin k 0 θ₁ ρ β + integSin k θ₁ π ρ β) := by
  have hS02 : integSin k 0 θ₁ ρ β + integSin k θ₁ (2 * π) ρ β = integSin k 0 (2 * π) ρ β := by
    simp only [integSin_apply]
    exact intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_integSin k 0 θ₁ hρ β)
      (intervalIntegrable_integSin k θ₁ (2 * π) hρ β)
  have hS0p : integSin k 0 θ₁ ρ β + integSin k θ₁ π ρ β = integSin k 0 π ρ β := by
    simp only [integSin_apply]
    exact intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_integSin k 0 θ₁ hρ β)
      (intervalIntegrable_integSin k θ₁ π hρ β)
  have hC02 : integCos k 0 θ₁ ρ β + integCos k θ₁ (2 * π) ρ β = integCos k 0 (2 * π) ρ β := by
    simp only [integCos_apply]
    exact intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_integCos k 0 θ₁ hρ β)
      (intervalIntegrable_integCos k θ₁ (2 * π) hρ β)
  have hC0p : integCos k 0 θ₁ ρ β + integCos k θ₁ π ρ β = integCos k 0 π ρ β := by
    simp only [integCos_apply]
    exact intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_integCos k 0 θ₁ hρ β)
      (intervalIntegrable_integCos k θ₁ π hρ β)
  have hD02 : integThetaSin k 0 θ₁ ρ β + integThetaSin k θ₁ (2 * π) ρ β =
      integThetaSin k 0 (2 * π) ρ β := by
    simp only [integThetaSin_apply]
    exact intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_integThetaSin k 0 θ₁ hρ β)
      (intervalIntegrable_integThetaSin k θ₁ (2 * π) hρ β)
  have hD0p : integThetaSin k 0 θ₁ ρ β + integThetaSin k θ₁ π ρ β =
      integThetaSin k 0 π ρ β := by
    simp only [integThetaSin_apply]
    exact intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_integThetaSin k 0 θ₁ hρ β)
      (intervalIntegrable_integThetaSin k θ₁ π hρ β)
  refine ⟨?_, ?_, ?_⟩
  · linarith [integSin_zero_two_pi k ρ β]
  · linarith [integCos_zero_two_pi k ρ β]
  · have hD02' := integThetaSin_zero_two_pi k hρ β
    rw [← hS0p, mul_add] at hD02'
    rw [mul_add]
    linarith

/-- Second part of Lemma `lemforSCD`: expressing `[0, θ₁]` and `[θ₁, 2π]` basis integrals in terms
of `[0, 2π - θ₁]` and `[2π - θ₁, π]` for `ρ ∈ (-∞, -2) ∪ (0, +∞)`. -/
theorem lemforSCD_part2 (k : ℕ) (θ₁ : ℝ) {ρ : ℝ}
    (hρ : ρ ∈ reducedNegComponent ∪ reducedPosComponent) (β : ℝ) :
    integSin k 0 θ₁ ρ β = integSin k 0 (2 * π - θ₁) ρ β ∧
      integSin k 0 θ₁ ρ β = -integSin k θ₁ (2 * π) ρ β ∧
      integCos k 0 θ₁ ρ β =
        integCos k 0 (2 * π - θ₁) ρ β + 2 * integCos k (2 * π - θ₁) π ρ β ∧
      integCos k θ₁ (2 * π) ρ β = integCos k 0 (2 * π - θ₁) ρ β ∧
      integThetaSin k θ₁ (2 * π) ρ β =
        integThetaSin k 0 (2 * π - θ₁) ρ β - 2 * π * integSin k 0 (2 * π - θ₁) ρ β ∧
      integThetaSin k 0 θ₁ ρ β =
        integThetaSin k 0 (2 * π - θ₁) ρ β + 2 * integThetaSin k (2 * π - θ₁) π ρ β -
          2 * π * integSin k (2 * π - θ₁) π ρ β := by
  have h1 := lemforSCD_part1 k θ₁ hρ β
  have h1' := lemforSCD_part1 k (2 * π - θ₁) hρ β
  have hSs := integSin_symm k 0 (2 * π - θ₁) ρ β
  have hCs := integCos_symm k 0 (2 * π - θ₁) ρ β
  have hDs := integThetaSin_symm k 0 (2 * π - θ₁) hρ β
  have hDs0 := integThetaSin_symm k 0 θ₁ hρ β
  have hsub : 2 * π - (2 * π - θ₁) = θ₁ := by ring
  rw [hsub, sub_zero] at hSs hCs hDs
  rw [sub_zero] at hDs0
  have hS_eq : integSin k 0 θ₁ ρ β = integSin k 0 (2 * π - θ₁) ρ β := by linarith
  refine ⟨hS_eq, by linarith, ?_, hCs, hDs, ?_⟩
  · have hCs0 := integCos_symm k 0 θ₁ ρ β
    rw [sub_zero] at hCs0
    linarith [h1'.2.1]
  · have hD1' := h1'.2.2
    rw [mul_add] at hD1'
    rw [hS_eq] at hDs0
    linarith

end BasisSymmetries

/-! ### 2. First-Order Melnikov Formula `(equa6)` and Proposition `prop1` -/

section FirstOrderMelnikov

/-- Expansion `(equa6)` of the first-order Melnikov function `abelM1` as `zoneMeanDrift` plus
two-zone `Qtilde₁` integrals. -/
theorem abelM1_eq_zoneMeanDrift_add (θ₁ : ℝ) (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs) (α : ℝ)
    {ρ : ℝ} (hρ : ρ ∈ reducedNegComponent ∪ reducedPosComponent) :
    abelM1 θ₁ m P₁ Qtilde₁ α ρ =
      zoneMeanDrift θ₁ m P₁ +
        (∫ θ in (0 : ℝ)..θ₁, Qtilde₁.evalPlus m θ * |1 + ρ - cos θ| ^ α) +
        (∫ θ in θ₁..(2 * π), Qtilde₁.evalMinus m θ * |1 + ρ - cos θ| ^ α) := by
  have hP1 : IntervalIntegrable _ volume 0 θ₁ := (continuous_evalPlus m P₁).intervalIntegrable 0 θ₁
  have hP2 : IntervalIntegrable _ volume θ₁ (2 * π) :=
    (continuous_evalMinus m P₁).intervalIntegrable θ₁ (2 * π)
  have hQ1 : IntervalIntegrable (fun θ ↦ Qtilde₁.evalPlus m θ * |1 + ρ - cos θ| ^ α)
      volume 0 θ₁ := ((continuous_evalPlus m Qtilde₁).mul
    (continuous_abs_one_add_sub_cos_rpow hρ α)).intervalIntegrable 0 θ₁
  have hQ2 : IntervalIntegrable (fun θ ↦ Qtilde₁.evalMinus m θ * |1 + ρ - cos θ| ^ α)
      volume θ₁ (2 * π) := ((continuous_evalMinus m Qtilde₁).mul
    (continuous_abs_one_add_sub_cos_rpow hρ α)).intervalIntegrable θ₁ (2 * π)
  have heq1 : (fun θ ↦ reducedPert1Plus m P₁ Qtilde₁ α θ (unperturbedOrbit ρ θ)) =
      fun θ ↦ P₁.evalPlus m θ + Qtilde₁.evalPlus m θ * |1 + ρ - cos θ| ^ α := by
    ext θ; rw [reducedPert1Plus_apply, unperturbedOrbit_eq_one_add]
  have heq2 : (fun θ ↦ reducedPert1Minus m P₁ Qtilde₁ α θ (unperturbedOrbit ρ θ)) =
      fun θ ↦ P₁.evalMinus m θ + Qtilde₁.evalMinus m θ * |1 + ρ - cos θ| ^ α := by
    ext θ; rw [reducedPert1Minus_apply, unperturbedOrbit_eq_one_add]
  rw [abelM1_apply, ODE.piecewiseMelnikovM1_apply, heq1, heq2,
    intervalIntegral.integral_add hP1 hQ1, intervalIntegral.integral_add hP2 hQ2,
    zoneMeanDrift_apply]
  ring

/-- Expansion of the weighted integral of `trigPoly m a b` into basis integrals `integSin` and
`integCos`. -/
theorem integral_trigPoly_mul_abs_rpow (m : ℕ) (a b : ℕ → ℝ) (x₀ x₁ : ℝ) {ρ : ℝ}
    (hρ : ρ ∈ reducedNegComponent ∪ reducedPosComponent) (β : ℝ) :
    (∫ θ in x₀..x₁, trigPoly m a b θ * |1 + ρ - cos θ| ^ β) =
      ∑ k ∈ Finset.range (m + 1), (a k * integSin k x₀ x₁ ρ β + b k * integCos k x₀ x₁ ρ β) := by
  have heq : (fun θ ↦ trigPoly m a b θ * |1 + ρ - cos θ| ^ β) =
      fun θ ↦ ∑ k ∈ Finset.range (m + 1),
        (a k * (sin ((k : ℝ) * θ) * |1 + ρ - cos θ| ^ β) +
          b k * (cos ((k : ℝ) * θ) * |1 + ρ - cos θ| ^ β)) := by
    ext θ
    simp only [trigPoly_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hint : ∀ k ∈ Finset.range (m + 1),
      IntervalIntegrable (fun θ ↦
        a k * (sin ((k : ℝ) * θ) * |1 + ρ - cos θ| ^ β) +
          b k * (cos ((k : ℝ) * θ) * |1 + ρ - cos θ| ^ β)) volume x₀ x₁ :=
    fun k _ ↦ ((intervalIntegrable_integSin k x₀ x₁ hρ β).const_mul (a k)).add
      ((intervalIntegrable_integCos k x₀ x₁ hρ β).const_mul (b k))
  rw [heq, intervalIntegral.integral_finsetSum hint]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_add
    ((intervalIntegrable_integSin k x₀ x₁ hρ β).const_mul (a k))
    ((intervalIntegrable_integCos k x₀ x₁ hρ β).const_mul (b k)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integSin_apply, integCos_apply]

private lemma sum_range_integSin_eq_Icc (m : ℕ) (c : ℕ → ℝ) (x₀ x₁ ρ β : ℝ) :
    ∑ k ∈ Finset.range (m + 1), c k * integSin k x₀ x₁ ρ β =
      ∑ k ∈ Finset.Icc 1 m, c k * integSin k x₀ x₁ ρ β := by
  rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m),
    show Finset.Ico 1 m.succ = Finset.Icc 1 m from Finset.Ico_succ_right_eq_Icc 1 m,
    integSin_zero, mul_zero, zero_add]

private lemma integZones_eq_sums (θ₁ : ℝ) (m : ℕ) (Qtilde₁ : TwoZoneTrigCoeffs) (α : ℝ)
    {ρ : ℝ} (hρ : ρ ∈ reducedNegComponent ∪ reducedPosComponent) :
    (∫ θ in (0 : ℝ)..θ₁, Qtilde₁.evalPlus m θ * |1 + ρ - cos θ| ^ α) =
      ∑ k ∈ Finset.range (m + 1),
        (Qtilde₁.aP k * integSin k 0 θ₁ ρ α + Qtilde₁.bP k * integCos k 0 θ₁ ρ α) ∧
    (∫ θ in θ₁..(2 * π), Qtilde₁.evalMinus m θ * |1 + ρ - cos θ| ^ α) =
      ∑ k ∈ Finset.range (m + 1),
        (Qtilde₁.aM k * integSin k θ₁ (2 * π) ρ α +
          Qtilde₁.bM k * integCos k θ₁ (2 * π) ρ α) := by
  simp_rw [TwoZoneTrigCoeffs.evalPlus_apply, TwoZoneTrigCoeffs.evalMinus_apply]
  exact ⟨integral_trigPoly_mul_abs_rpow m Qtilde₁.aP Qtilde₁.bP 0 θ₁ hρ α,
    integral_trigPoly_mul_abs_rpow m Qtilde₁.aM Qtilde₁.bM θ₁ (2 * π) hρ α⟩

/-- Case 1 of Proposition `prop1` (generalizing `(equa7-1)` to arbitrary `θ₁ : ℝ`): expression of
`abelM1` via basis integrals on `[0, θ₁]` and `[θ₁, π]`. -/
theorem prop1_case1 (θ₁ : ℝ) (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs) (α : ℝ) {ρ : ℝ}
    (hρ : ρ ∈ reducedNegComponent ∪ reducedPosComponent) :
    abelM1 θ₁ m P₁ Qtilde₁ α ρ =
      zoneMeanDrift θ₁ m P₁ +
        ∑ k ∈ Finset.range (m + 1), (Qtilde₁.bP k + Qtilde₁.bM k) * integCos k 0 θ₁ ρ α +
        ∑ k ∈ Finset.Icc 1 m, (Qtilde₁.aP k - Qtilde₁.aM k) * integSin k 0 θ₁ ρ α +
        2 * ∑ k ∈ Finset.range (m + 1), Qtilde₁.bM k * integCos k θ₁ π ρ α := by
  obtain ⟨hP, hM⟩ := integZones_eq_sums θ₁ m Qtilde₁ α hρ
  rw [abelM1_eq_zoneMeanDrift_add θ₁ m P₁ Qtilde₁ α hρ, hP, hM]
  have hsum :
      (∑ k ∈ Finset.range (m + 1),
        (Qtilde₁.aP k * integSin k 0 θ₁ ρ α + Qtilde₁.bP k * integCos k 0 θ₁ ρ α)) +
      (∑ k ∈ Finset.range (m + 1),
        (Qtilde₁.aM k * integSin k θ₁ (2 * π) ρ α +
          Qtilde₁.bM k * integCos k θ₁ (2 * π) ρ α)) =
      ∑ k ∈ Finset.range (m + 1), (Qtilde₁.bP k + Qtilde₁.bM k) * integCos k 0 θ₁ ρ α +
      ∑ k ∈ Finset.range (m + 1), (Qtilde₁.aP k - Qtilde₁.aM k) * integSin k 0 θ₁ ρ α +
      2 * ∑ k ∈ Finset.range (m + 1), Qtilde₁.bM k * integCos k θ₁ π ρ α := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    obtain ⟨hS, hC, _⟩ := lemforSCD_part1 k θ₁ hρ α
    rw [hS, hC]
    ring
  rw [add_assoc (zoneMeanDrift θ₁ m P₁), hsum, sum_range_integSin_eq_Icc]
  ring

/-- Case 2 of Proposition `prop1` (generalizing `(equa8)` to arbitrary `θ₁ : ℝ`): expression of
`abelM1` via basis integrals on `[0, 2π - θ₁]` and `[2π - θ₁, π]`. -/
theorem prop1_case2 (θ₁ : ℝ) (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs) (α : ℝ) {ρ : ℝ}
    (hρ : ρ ∈ reducedNegComponent ∪ reducedPosComponent) :
    abelM1 θ₁ m P₁ Qtilde₁ α ρ =
      zoneMeanDrift θ₁ m P₁ +
        ∑ k ∈ Finset.range (m + 1),
          (Qtilde₁.bP k + Qtilde₁.bM k) * integCos k 0 (2 * π - θ₁) ρ α +
        ∑ k ∈ Finset.Icc 1 m,
          (Qtilde₁.aP k - Qtilde₁.aM k) * integSin k 0 (2 * π - θ₁) ρ α +
        2 * ∑ k ∈ Finset.range (m + 1), Qtilde₁.bP k * integCos k (2 * π - θ₁) π ρ α := by
  obtain ⟨hP, hM⟩ := integZones_eq_sums θ₁ m Qtilde₁ α hρ
  rw [abelM1_eq_zoneMeanDrift_add θ₁ m P₁ Qtilde₁ α hρ, hP, hM]
  have hsum :
      (∑ k ∈ Finset.range (m + 1),
        (Qtilde₁.aP k * integSin k 0 θ₁ ρ α + Qtilde₁.bP k * integCos k 0 θ₁ ρ α)) +
      (∑ k ∈ Finset.range (m + 1),
        (Qtilde₁.aM k * integSin k θ₁ (2 * π) ρ α +
          Qtilde₁.bM k * integCos k θ₁ (2 * π) ρ α)) =
      ∑ k ∈ Finset.range (m + 1),
        (Qtilde₁.bP k + Qtilde₁.bM k) * integCos k 0 (2 * π - θ₁) ρ α +
      ∑ k ∈ Finset.range (m + 1),
        (Qtilde₁.aP k - Qtilde₁.aM k) * integSin k 0 (2 * π - θ₁) ρ α +
      2 * ∑ k ∈ Finset.range (m + 1), Qtilde₁.bP k * integCos k (2 * π - θ₁) π ρ α := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    obtain ⟨hS0, hSm, hC0, hCm, _, _⟩ := lemforSCD_part2 k θ₁ hρ α
    have hSm' : integSin k θ₁ (2 * π) ρ α = -integSin k 0 (2 * π - θ₁) ρ α := by linarith
    rw [hS0, hSm', hC0, hCm]
    ring
  rw [add_assoc (zoneMeanDrift θ₁ m P₁), hsum, sum_range_integSin_eq_Icc]
  ring

/-- Case 3 (`θ₁ = π`) of Proposition `prop1` (`equa1-40`, first branch). -/
theorem prop1_case3_pi (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs) (α : ℝ) {ρ : ℝ}
    (hρ : ρ ∈ reducedNegComponent ∪ reducedPosComponent) :
    abelM1 π m P₁ Qtilde₁ α ρ =
      zoneMeanDrift π m P₁ +
        ∑ k ∈ Finset.range (m + 1), (Qtilde₁.bP k + Qtilde₁.bM k) * integCos k 0 π ρ α +
        ∑ k ∈ Finset.Icc 1 m, (Qtilde₁.aP k - Qtilde₁.aM k) * integSin k 0 π ρ α := by
  have h1 := prop1_case1 π m P₁ Qtilde₁ α hρ
  have h0 : ∀ k, integCos k π π ρ α = 0 := fun k ↦ by
    rw [integCos_apply, intervalIntegral.integral_same]
  simp only [h0, mul_zero, Finset.sum_const_zero, add_zero] at h1
  exact h1

/-- Case 3 (`θ₁ = 2π`) of Proposition `prop1` (`equa1-40`, second branch). -/
theorem prop1_case3_two_pi (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs) (α : ℝ) {ρ : ℝ}
    (hρ : ρ ∈ reducedNegComponent ∪ reducedPosComponent) :
    abelM1 (2 * π) m P₁ Qtilde₁ α ρ =
      zoneMeanDrift (2 * π) m P₁ +
        2 * ∑ k ∈ Finset.range (m + 1), Qtilde₁.bP k * integCos k 0 π ρ α := by
  have h2 := prop1_case2 (2 * π) m P₁ Qtilde₁ α hρ
  have hsub : 2 * π - 2 * π = 0 := by ring
  have hC0 : ∀ k, integCos k 0 0 ρ α = 0 := fun k ↦ by
    rw [integCos_apply, intervalIntegral.integral_same]
  have hS0 : ∀ k, integSin k 0 0 ρ α = 0 := fun k ↦ by
    rw [integSin_apply, intervalIntegral.integral_same]
  simp only [hsub, hC0, hS0, mul_zero, Finset.sum_const_zero, add_zero] at h2
  exact h2

/-- Case 3 (`θ₁ = 2π`) of Proposition `prop1` under `P₁.ZonesAgree m`, simplifying `p₁₀` to
`2π b₁₀⁺`. -/
theorem prop1_case3_two_pi_of_zonesAgree (m : ℕ) {P₁ : TwoZoneTrigCoeffs}
    (hag : P₁.ZonesAgree m) (Qtilde₁ : TwoZoneTrigCoeffs) (α : ℝ) {ρ : ℝ}
    (hρ : ρ ∈ reducedNegComponent ∪ reducedPosComponent) :
    abelM1 (2 * π) m P₁ Qtilde₁ α ρ =
      2 * π * P₁.bP 0 +
        2 * ∑ k ∈ Finset.range (m + 1), Qtilde₁.bP k * integCos k 0 π ρ α := by
  rw [prop1_case3_two_pi m P₁ Qtilde₁ α hρ, zoneMeanDrift_eq_two_pi_b0_of_zonesAgree hag]

end FirstOrderMelnikov

/-! ### 3. Vanishing of `(equa4-2a1)` and Second-Order Integral Reduction `(equa7-2)` -/

section SecondOrderReduction

/-- Coefficient symmetry condition under which `θ ↦ Qtilde₁.eval m θ₁ (θ + π)` is odd on
`(-π, π) \ {0}` (and everywhere when `θ₁ ≠ π`). Here `aP`/`aM` are the sine coefficients `c̃₁ₖ^±`
and `bP`/`bM` are the cosine coefficients `d̃₁ₖ^±`. -/
def IsQtildeOddShift (m : ℕ) (θ₁ : ℝ) (Qtilde₁ : TwoZoneTrigCoeffs) : Prop :=
  (θ₁ ≠ π ∧ ∀ k ≤ m, Qtilde₁.bP k = 0 ∧ Qtilde₁.bM k = 0 ∧ Qtilde₁.aP k = Qtilde₁.aM k) ∨
    (θ₁ = π ∧ ∀ k ≤ m, Qtilde₁.bP k = -Qtilde₁.bM k ∧ Qtilde₁.aP k = Qtilde₁.aM k)

/-- Defining equality for `IsQtildeOddShift`. -/
theorem isQtildeOddShift_def (m : ℕ) (θ₁ : ℝ) (Qtilde₁ : TwoZoneTrigCoeffs) :
    IsQtildeOddShift m θ₁ Qtilde₁ =
      ((θ₁ ≠ π ∧ ∀ k ≤ m, Qtilde₁.bP k = 0 ∧ Qtilde₁.bM k = 0 ∧ Qtilde₁.aP k = Qtilde₁.aM k) ∨
        (θ₁ = π ∧ ∀ k ≤ m, Qtilde₁.bP k = -Qtilde₁.bM k ∧ Qtilde₁.aP k = Qtilde₁.aM k)) := by rfl

/-- Characterization of `IsQtildeOddShift`. -/
@[simp, grind =]
theorem isQtildeOddShift_iff {m : ℕ} {θ₁ : ℝ} {Qtilde₁ : TwoZoneTrigCoeffs} :
    IsQtildeOddShift m θ₁ Qtilde₁ ↔
      (θ₁ ≠ π ∧ ∀ k ≤ m, Qtilde₁.bP k = 0 ∧ Qtilde₁.bM k = 0 ∧ Qtilde₁.aP k = Qtilde₁.aM k) ∨
        (θ₁ = π ∧ ∀ k ≤ m, Qtilde₁.bP k = -Qtilde₁.bM k ∧ Qtilde₁.aP k = Qtilde₁.aM k) :=
  Iff.rfl

private lemma cos_nat_mul_neg_add_pi (k : ℕ) (θ : ℝ) :
    cos ((k : ℝ) * (-θ + π)) = cos ((k : ℝ) * (θ + π)) := by
  rw [mul_add, mul_add, mul_neg, cos_add, cos_add, sin_nat_mul_pi, cos_neg]
  ring

private lemma sin_nat_mul_neg_add_pi (k : ℕ) (θ : ℝ) :
    sin ((k : ℝ) * (-θ + π)) = -sin ((k : ℝ) * (θ + π)) := by
  rw [mul_add, mul_add, mul_neg, sin_add, sin_add, sin_nat_mul_pi, sin_neg]
  ring

private lemma cos_neg_add_pi (θ : ℝ) : cos (-θ + π) = cos (θ + π) := by
  rw [cos_add_pi, cos_add_pi, cos_neg]

private lemma integral_odd_ae_neg_pi_pi (a : ℝ) (g : ℝ → ℝ)
    (hg : ∀ θ : ℝ, θ ≠ 0 → g (-θ) = -g θ) : (∫ θ in (-a)..a, g θ) = 0 := by
  have hae : ∀ᵐ θ ∂volume, θ ∈ uIoc (-a) a → g θ = -g (-θ) := by
    have hne : ∀ᵐ θ ∂volume, θ ≠ (0 : ℝ) :=
      MeasureTheory.ae_iff.mpr (by simp)
    filter_upwards [hne] with θ hθ _
    have h1 := hg (-θ) (neg_ne_zero.mpr hθ)
    rw [neg_neg] at h1
    exact h1
  have h1 : (∫ θ in (-a)..a, g θ) = ∫ θ in (-a)..a, -g (-θ) :=
    intervalIntegral.integral_congr_ae hae
  have h2 : (∫ θ in (-a)..a, g (-θ)) = ∫ θ in (-a)..a, g θ := by
    rw [intervalIntegral.integral_comp_neg, neg_neg]
  rw [intervalIntegral.integral_neg, h2] at h1
  linarith

/-- Under `IsQtildeOddShift m θ₁ Qtilde₁`, the shifted function `θ ↦ Qtilde₁.eval m θ₁ (θ + π)`
is odd away from `θ = 0`. -/
theorem isQtildeOddShift_eval_neg_add_pi {m : ℕ} {θ₁ : ℝ} {Qtilde₁ : TwoZoneTrigCoeffs}
    (hq : IsQtildeOddShift m θ₁ Qtilde₁) {θ : ℝ} (hθ : θ ≠ 0) :
    Qtilde₁.eval m θ₁ (-θ + π) = -Qtilde₁.eval m θ₁ (θ + π) := by
  rw [isQtildeOddShift_iff] at hq
  rcases hq with ⟨_, hk⟩ | ⟨rfl, hk⟩
  · have hev : ∀ s : ℝ, Qtilde₁.eval m θ₁ s =
        ∑ k ∈ Finset.range (m + 1), Qtilde₁.aP k * sin ((k : ℝ) * s) := fun s ↦ by
      rw [TwoZoneTrigCoeffs.eval_apply]
      split_ifs
      · rw [TwoZoneTrigCoeffs.evalPlus_apply, trigPoly_apply]
        refine Finset.sum_congr rfl fun k hk' ↦ ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk')
        rw [(hk k hkm).1, zero_mul, add_zero]
      · rw [TwoZoneTrigCoeffs.evalMinus_apply, trigPoly_apply]
        refine Finset.sum_congr rfl fun k hk' ↦ ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk')
        rw [(hk k hkm).2.1, (hk k hkm).2.2, zero_mul, add_zero]
    rw [hev (-θ + π), hev (θ + π), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sin_nat_mul_neg_add_pi, mul_neg]
  · rw [TwoZoneTrigCoeffs.eval_apply, TwoZoneTrigCoeffs.eval_apply]
    rcases lt_or_gt_of_ne hθ with hlt | hgt
    · have h1 : ¬ (-θ + π < π) := by linarith
      have h2 : θ + π < π := by linarith
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
        TwoZoneTrigCoeffs.evalMinus_apply, TwoZoneTrigCoeffs.evalPlus_apply,
        trigPoly_apply, trigPoly_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk' ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk')
      rw [sin_nat_mul_neg_add_pi, cos_nat_mul_neg_add_pi, (hk k hkm).1, (hk k hkm).2]
      ring
    · have h1 : -θ + π < π := by linarith
      have h2 : ¬ (θ + π < π) := by linarith
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        TwoZoneTrigCoeffs.evalPlus_apply, TwoZoneTrigCoeffs.evalMinus_apply,
        trigPoly_apply, trigPoly_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk' ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk')
      rw [sin_nat_mul_neg_add_pi, cos_nat_mul_neg_add_pi, (hk k hkm).1, (hk k hkm).2]
      ring

/-- Interval integrability of the piecewise weighted integrand
`θ ↦ c.eval m θ₁ θ * |1 + ρ - cos θ| ^ β` on any `[a, b]` for `ρ ∈ (-∞, -2) ∪ (0, +∞)`. -/
theorem intervalIntegrable_eval_mul_abs_rpow (m : ℕ) (θ₁ : ℝ) (c : TwoZoneTrigCoeffs)
    (a b : ℝ) {ρ : ℝ} (hρ : ρ ∈ reducedNegComponent ∪ reducedPosComponent) (β : ℝ) :
    IntervalIntegrable (fun θ ↦ c.eval m θ₁ θ * |1 + ρ - cos θ| ^ β) volume a b := by
  have heq : (fun θ ↦ c.eval m θ₁ θ * |1 + ρ - cos θ| ^ β) =
      fun θ ↦ if θ < θ₁ then c.evalPlus m θ * |1 + ρ - cos θ| ^ β
        else c.evalMinus m θ * |1 + ρ - cos θ| ^ β := by
    ext θ; rw [TwoZoneTrigCoeffs.eval_apply]; split_ifs <;> rfl
  rw [heq]
  exact intervalIntegrable_ite_lt
    ((continuous_evalPlus m c).mul (continuous_abs_one_add_sub_cos_rpow hρ β))
    ((continuous_evalMinus m c).mul (continuous_abs_one_add_sub_cos_rpow hρ β))

private lemma intervalIntegrable_twoZone_eval (m : ℕ) (θ₁ : ℝ) (c : TwoZoneTrigCoeffs)
    (a b : ℝ) : IntervalIntegrable (fun θ ↦ c.eval m θ₁ θ) volume a b := by
  have heq : (fun θ ↦ c.eval m θ₁ θ) =
      fun θ ↦ if θ < θ₁ then c.evalPlus m θ else c.evalMinus m θ := by
    ext θ; exact TwoZoneTrigCoeffs.eval_apply m θ₁ c θ
  rw [heq]
  exact intervalIntegrable_ite_lt (continuous_evalPlus m c) (continuous_evalMinus m c)

/-- Evenness of `L₁(θ) := ∫ s in 0..(θ + π), Qtilde₁.eval m θ₁ s * |1 + ρ - cos s|^α` under
`IsQtildeOddShift m θ₁ Qtilde₁`. -/
theorem integral_qtilde_shift_pi_even {m : ℕ} {θ₁ : ℝ} {Qtilde₁ : TwoZoneTrigCoeffs}
    (hq : IsQtildeOddShift m θ₁ Qtilde₁) {ρ : ℝ}
    (hρ : ρ ∈ reducedNegComponent ∪ reducedPosComponent) (α θ : ℝ) :
    (∫ s in (0 : ℝ)..(-θ + π), Qtilde₁.eval m θ₁ s * |1 + ρ - cos s| ^ α) =
      ∫ s in (0 : ℝ)..(θ + π), Qtilde₁.eval m θ₁ s * |1 + ρ - cos s| ^ α := by
  let f : ℝ → ℝ := fun s ↦ Qtilde₁.eval m θ₁ s * |1 + ρ - cos s| ^ α
  have hint : ∀ a b : ℝ, IntervalIntegrable f volume a b :=
    fun a b ↦ intervalIntegrable_eval_mul_abs_rpow m θ₁ Qtilde₁ a b hρ α
  have hdiff : (∫ s in (0 : ℝ)..(θ + π), f s) - ∫ s in (0 : ℝ)..(-θ + π), f s =
      ∫ s in (-θ + π)..(θ + π), f s := by
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hint 0 (-θ + π)) (hint (-θ + π) (θ + π))]
  have hshift : (∫ s in (-θ + π)..(θ + π), f s) = ∫ s in (-θ)..θ, f (s + π) :=
    (intervalIntegral.integral_comp_add_right f π).symm
  have hzero : (∫ s in (-θ)..θ, f (s + π)) = 0 :=
    integral_odd_ae_neg_pi_pi θ (fun s ↦ f (s + π)) fun s hs ↦ by
      dsimp only [f]
      rw [isQtildeOddShift_eval_neg_add_pi hq hs, cos_neg_add_pi, neg_mul]
  change (∫ s in (0 : ℝ)..(-θ + π), f s) = ∫ s in (0 : ℝ)..(θ + π), f s
  linarith

/-- Vanishing `(equa4-2a1)` of the quadratic first-order perturbation integral on `[0, 2π]` under
`IsQtildeOddShift m θ₁ Qtilde₁` and `ρ ∈ (-∞, -2) ∪ (0, +∞)`. -/
theorem equa4_2a1_zero {m : ℕ} {θ₁ : ℝ} {Qtilde₁ : TwoZoneTrigCoeffs}
    (hq : IsQtildeOddShift m θ₁ Qtilde₁) {ρ : ℝ}
    (hρ : ρ ∈ reducedNegComponent ∪ reducedPosComponent) (α : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * π),
      (Qtilde₁.eval m θ₁ θ * (α * |unperturbedOrbit ρ θ| ^ α / unperturbedOrbit ρ θ)) *
        (∫ s in (0 : ℝ)..θ, Qtilde₁.eval m θ₁ s * |unperturbedOrbit ρ s| ^ α)) = 0 := by
  let g : ℝ → ℝ := fun θ ↦
    (Qtilde₁.eval m θ₁ θ * (α * |1 + ρ - cos θ| ^ α / (1 + ρ - cos θ))) *
      (∫ s in (0 : ℝ)..θ, Qtilde₁.eval m θ₁ s * |1 + ρ - cos s| ^ α)
  have heq : (fun θ ↦
      (Qtilde₁.eval m θ₁ θ * (α * |unperturbedOrbit ρ θ| ^ α / unperturbedOrbit ρ θ)) *
        (∫ s in (0 : ℝ)..θ, Qtilde₁.eval m θ₁ s * |unperturbedOrbit ρ s| ^ α)) = g := by
    ext θ; simp only [g, unperturbedOrbit_eq_one_add]
  rw [heq]
  have hshift : (∫ θ in (0 : ℝ)..(2 * π), g θ) = ∫ θ in (-π)..π, g (θ + π) := by
    rw [show (0 : ℝ) = -π + π by ring, show 2 * π = π + π by ring]
    exact (intervalIntegral.integral_comp_add_right g π).symm
  rw [hshift]
  refine integral_odd_ae_neg_pi_pi π (fun θ ↦ g (θ + π)) fun θ hθ ↦ ?_
  dsimp only [g]
  rw [isQtildeOddShift_eval_neg_add_pi hq hθ, cos_neg_add_pi,
    integral_qtilde_shift_pi_even hq hρ α θ]
  ring

private lemma ae_evalPlus_eq_eval (m : ℕ) (c : TwoZoneTrigCoeffs) {θ₁ t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ θ₁) :
    ∀ᵐ s ∂volume, s ∈ uIoc 0 t → c.evalPlus m s = c.eval m θ₁ s := by
  have hne : ∀ᵐ s ∂volume, s ≠ θ₁ := MeasureTheory.ae_iff.mpr (by simp)
  filter_upwards [hne] with s hs hmem
  rw [uIoc_of_le ht] at hmem
  have hlt : s < θ₁ := lt_of_le_of_ne (hmem.2.trans ht1) hs
  rw [TwoZoneTrigCoeffs.eval_apply, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]

private lemma evalMinus_eq_eval_of_mem {m : ℕ} (c : TwoZoneTrigCoeffs) {θ₁ t s : ℝ}
    (hθ₁t : θ₁ ≤ t) (hs : s ∈ uIoc θ₁ t) : c.evalMinus m s = c.eval m θ₁ s := by
  rw [uIoc_of_le hθ₁t] at hs
  have hnot : ¬ (s < θ₁) := not_lt.mpr hs.1.le
  rw [TwoZoneTrigCoeffs.eval_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]

/-- Integral representation `(equa4-2)` of the first-order variational shift `abelS1` on
`[0, 2π]` for `0 ≤ θ₁`. -/
theorem abelS1_eq_integral_add {θ₁ : ℝ} (hθ₁ : 0 ≤ θ₁) (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs)
    (α : ℝ) {ρ : ℝ} (hρ : ρ ∈ reducedNegComponent ∪ reducedPosComponent) {θ : ℝ}
    (hθ : 0 ≤ θ) :
    abelS1 θ₁ m P₁ Qtilde₁ α ρ θ =
      (∫ s in (0 : ℝ)..θ, P₁.eval m θ₁ s) +
        ∫ s in (0 : ℝ)..θ, Qtilde₁.eval m θ₁ s * |unperturbedOrbit ρ s| ^ α := by
  have hint_P : ∀ a b : ℝ, IntervalIntegrable (fun s ↦ P₁.eval m θ₁ s) volume a b :=
    fun a b ↦ intervalIntegrable_twoZone_eval m θ₁ P₁ a b
  have hint_Q : ∀ a b : ℝ,
      IntervalIntegrable (fun s ↦ Qtilde₁.eval m θ₁ s * |unperturbedOrbit ρ s| ^ α) volume a b :=
    fun a b ↦ by
      rw [show (fun s ↦ Qtilde₁.eval m θ₁ s * |unperturbedOrbit ρ s| ^ α) =
          fun s ↦ Qtilde₁.eval m θ₁ s * |1 + ρ - cos s| ^ α from by
        ext s; rw [unperturbedOrbit_eq_one_add]]
      exact intervalIntegrable_eval_mul_abs_rpow m θ₁ Qtilde₁ a b hρ α
  have hint_Qp : ∀ a b : ℝ,
      IntervalIntegrable (fun s ↦ Qtilde₁.evalPlus m s * |unperturbedOrbit ρ s| ^ α) volume a b :=
    fun a b ↦ by
      simp_rw [unperturbedOrbit_eq_one_add]
      exact ((continuous_evalPlus m Qtilde₁).mul
        (continuous_abs_one_add_sub_cos_rpow hρ α)).intervalIntegrable a b
  have hint_Qm : ∀ a b : ℝ,
      IntervalIntegrable (fun s ↦ Qtilde₁.evalMinus m s * |unperturbedOrbit ρ s| ^ α) volume a b :=
    fun a b ↦ by
      simp_rw [unperturbedOrbit_eq_one_add]
      exact ((continuous_evalMinus m Qtilde₁).mul
        (continuous_abs_one_add_sub_cos_rpow hρ α)).intervalIntegrable a b
  rw [abelS1_apply, ODE.piecewiseVariationalShift_apply]
  simp only [reducedPert1Plus_apply, reducedPert1Minus_apply]
  split_ifs with hle
  · have hP : (∫ s in (0 : ℝ)..θ, P₁.evalPlus m s) = ∫ s in (0 : ℝ)..θ, P₁.eval m θ₁ s :=
      intervalIntegral.integral_congr_ae (ae_evalPlus_eq_eval m P₁ hθ hle)
    have hQ : (∫ s in (0 : ℝ)..θ, Qtilde₁.evalPlus m s * |unperturbedOrbit ρ s| ^ α) =
        ∫ s in (0 : ℝ)..θ, Qtilde₁.eval m θ₁ s * |unperturbedOrbit ρ s| ^ α := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_evalPlus_eq_eval m Qtilde₁ hθ hle] with s hs hmem
      rw [hs hmem]
    rw [intervalIntegral.integral_add ((continuous_evalPlus m P₁).intervalIntegrable 0 θ)
      (hint_Qp 0 θ), hP, hQ]
  · have hgt : θ₁ < θ := not_le.mp hle
    have hP1 : (∫ s in (0 : ℝ)..θ₁, P₁.evalPlus m s) = ∫ s in (0 : ℝ)..θ₁, P₁.eval m θ₁ s :=
      intervalIntegral.integral_congr_ae (ae_evalPlus_eq_eval m P₁ hθ₁ le_rfl)
    have hP2 : (∫ s in θ₁..θ, P₁.evalMinus m s) = ∫ s in θ₁..θ, P₁.eval m θ₁ s :=
      intervalIntegral.integral_congr_ae
        (Filter.Eventually.of_forall fun s hs ↦ evalMinus_eq_eval_of_mem P₁ hgt.le hs)
    have hQ1 : (∫ s in (0 : ℝ)..θ₁, Qtilde₁.evalPlus m s * |unperturbedOrbit ρ s| ^ α) =
        ∫ s in (0 : ℝ)..θ₁, Qtilde₁.eval m θ₁ s * |unperturbedOrbit ρ s| ^ α := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_evalPlus_eq_eval m Qtilde₁ hθ₁ le_rfl] with s hs hmem
      rw [hs hmem]
    have hQ2 : (∫ s in θ₁..θ, Qtilde₁.evalMinus m s * |unperturbedOrbit ρ s| ^ α) =
        ∫ s in θ₁..θ, Qtilde₁.eval m θ₁ s * |unperturbedOrbit ρ s| ^ α :=
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ by
        rw [evalMinus_eq_eval_of_mem Qtilde₁ hgt.le hs])
    rw [intervalIntegral.integral_add ((continuous_evalPlus m P₁).intervalIntegrable 0 θ₁)
        (hint_Qp 0 θ₁),
      intervalIntegral.integral_add ((continuous_evalMinus m P₁).intervalIntegrable θ₁ θ)
        (hint_Qm θ₁ θ),
      hP1, hP2, hQ1, hQ2]
    have haddP := intervalIntegral.integral_add_adjacent_intervals (hint_P 0 θ₁) (hint_P θ₁ θ)
    have haddQ := intervalIntegral.integral_add_adjacent_intervals (hint_Q 0 θ₁) (hint_Q θ₁ θ)
    linarith

/-- Signed second-order coupling integral `I(ρ)` from `(equa7-2)` and `(equadefI)`, using
`|unperturbedOrbit ρ θ|^α / unperturbedOrbit ρ θ` so that both period-annulus components
`ρ > 0` (`y₀ > 0`) and `ρ < -2` (`y₀ < 0`) carry the exact derivative sign of `|y₀|^α`. -/
def signedSecondOrderI (θ₁ : ℝ) (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs) (α ρ : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * π),
    Qtilde₁.eval m θ₁ θ * (|unperturbedOrbit ρ θ| ^ α / unperturbedOrbit ρ θ) *
      ∫ s in (0 : ℝ)..θ, P₁.eval m θ₁ s

/-- Defining equality for `signedSecondOrderI`. -/
theorem signedSecondOrderI_def (θ₁ : ℝ) (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs) (α ρ : ℝ) :
    signedSecondOrderI θ₁ m P₁ Qtilde₁ α ρ =
      ∫ θ in (0 : ℝ)..(2 * π),
        Qtilde₁.eval m θ₁ θ * (|unperturbedOrbit ρ θ| ^ α / unperturbedOrbit ρ θ) *
          ∫ s in (0 : ℝ)..θ, P₁.eval m θ₁ s := by rfl

/-- Evaluation identity for `signedSecondOrderI`. -/
@[simp, grind =]
theorem signedSecondOrderI_apply (θ₁ : ℝ) (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs) (α ρ : ℝ) :
    signedSecondOrderI θ₁ m P₁ Qtilde₁ α ρ =
      ∫ θ in (0 : ℝ)..(2 * π),
        Qtilde₁.eval m θ₁ θ * (|unperturbedOrbit ρ θ| ^ α / unperturbedOrbit ρ θ) *
          ∫ s in (0 : ℝ)..θ, P₁.eval m θ₁ s := by rfl

/-- Reduction `(equa7-2)` of the second-order Melnikov function `abelM2` when
`θ₁ ∈ (0, 2π]`, `IsQtildeOddShift m θ₁ Qtilde₁`, and `ρ ∈ (-∞, -2) ∪ (0, +∞)`. -/
theorem abelM2_eq_drift_add_signedI {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Ioc 0 (2 * π)) (m : ℕ)
    (P₁ P₂ : TwoZoneTrigCoeffs) {Qtilde₁ Qtilde₂ : TwoZoneTrigCoeffs}
    (hq : IsQtildeOddShift m θ₁ Qtilde₁) (α : ℝ) {ρ : ℝ}
    (hρ : ρ ∈ reducedNegComponent ∪ reducedPosComponent) :
    abelM2 θ₁ m P₁ P₂ Qtilde₁ Qtilde₂ α ρ =
      zoneMeanDrift θ₁ m P₂ +
        (∫ θ in (0 : ℝ)..θ₁, Qtilde₂.evalPlus m θ * |1 + ρ - cos θ| ^ α) +
        (∫ θ in θ₁..(2 * π), Qtilde₂.evalMinus m θ * |1 + ρ - cos θ| ^ α) +
        α * signedSecondOrderI θ₁ m P₁ Qtilde₁ α ρ := by
  let L_P : ℝ → ℝ := fun θ ↦ ∫ s in (0 : ℝ)..θ, P₁.eval m θ₁ s
  let L_Q : ℝ → ℝ := fun θ ↦ ∫ s in (0 : ℝ)..θ, Qtilde₁.eval m θ₁ s * |unperturbedOrbit ρ s| ^ α
  let w : ℝ → ℝ := fun θ ↦ |unperturbedOrbit ρ θ| ^ α / unperturbedOrbit ρ θ
  have hcont_LP : Continuous L_P :=
    intervalIntegral.continuous_primitive (fun a b ↦ intervalIntegrable_twoZone_eval m θ₁ P₁ a b) 0
  have hcont_LQ : Continuous L_Q :=
    intervalIntegral.continuous_primitive (fun a b ↦ by
      rw [show (fun s ↦ Qtilde₁.eval m θ₁ s * |unperturbedOrbit ρ s| ^ α) =
          fun s ↦ Qtilde₁.eval m θ₁ s * |1 + ρ - cos s| ^ α from by
        ext s; rw [unperturbedOrbit_eq_one_add]]
      exact intervalIntegrable_eval_mul_abs_rpow m θ₁ Qtilde₁ a b hρ α) 0
  have hcont_w : Continuous w := by
    have hcont_y : Continuous (fun θ ↦ unperturbedOrbit ρ θ) := by
      rw [show (fun θ ↦ unperturbedOrbit ρ θ) = fun θ ↦ 1 + ρ - cos θ from by
        ext θ; exact unperturbedOrbit_eq_one_add ρ θ]
      exact continuous_const.sub continuous_cos
    have hcont_abs : Continuous (fun θ ↦ |unperturbedOrbit ρ θ| ^ α) := by
      rw [show (fun θ ↦ |unperturbedOrbit ρ θ| ^ α) = fun θ ↦ |1 + ρ - cos θ| ^ α from by
        ext θ; rw [unperturbedOrbit_eq_one_add]]
      exact continuous_abs_one_add_sub_cos_rpow hρ α
    exact hcont_abs.div hcont_y fun θ ↦ unperturbedOrbit_ne_zero hρ
  have hint_P₂p : IntervalIntegrable _ volume 0 θ₁ :=
    (continuous_evalPlus m P₂).intervalIntegrable 0 θ₁
  have hint_P₂m : IntervalIntegrable _ volume θ₁ (2 * π) :=
    (continuous_evalMinus m P₂).intervalIntegrable θ₁ (2 * π)
  have hint_Q₂p : IntervalIntegrable (fun θ ↦ Qtilde₂.evalPlus m θ * |1 + ρ - cos θ| ^ α)
      volume 0 θ₁ := ((continuous_evalPlus m Qtilde₂).mul
    (continuous_abs_one_add_sub_cos_rpow hρ α)).intervalIntegrable 0 θ₁
  have hint_Q₂m : IntervalIntegrable (fun θ ↦ Qtilde₂.evalMinus m θ * |1 + ρ - cos θ| ^ α)
      volume θ₁ (2 * π) := ((continuous_evalMinus m Qtilde₂).mul
    (continuous_abs_one_add_sub_cos_rpow hρ α)).intervalIntegrable θ₁ (2 * π)
  have hint_I1 : ∀ a b : ℝ,
      IntervalIntegrable (fun θ ↦ Qtilde₁.eval m θ₁ θ * w θ * L_P θ) volume a b := fun a b ↦ by
    rw [show (fun θ ↦ Qtilde₁.eval m θ₁ θ * w θ * L_P θ) =
        fun θ ↦ if θ < θ₁ then Qtilde₁.evalPlus m θ * w θ * L_P θ
          else Qtilde₁.evalMinus m θ * w θ * L_P θ from by
      ext θ; rw [TwoZoneTrigCoeffs.eval_apply]; split_ifs <;> rfl]
    exact intervalIntegrable_ite_lt
      (((continuous_evalPlus m Qtilde₁).mul hcont_w).mul hcont_LP)
      (((continuous_evalMinus m Qtilde₁).mul hcont_w).mul hcont_LP)
  have hint_I2 : ∀ a b : ℝ,
      IntervalIntegrable (fun θ ↦ Qtilde₁.eval m θ₁ θ * (α * w θ) * L_Q θ) volume a b :=
    fun a b ↦ by
      rw [show (fun θ ↦ Qtilde₁.eval m θ₁ θ * (α * w θ) * L_Q θ) =
          fun θ ↦ if θ < θ₁ then Qtilde₁.evalPlus m θ * (α * w θ) * L_Q θ
            else Qtilde₁.evalMinus m θ * (α * w θ) * L_Q θ from by
        ext θ; rw [TwoZoneTrigCoeffs.eval_apply]; split_ifs <;> rfl]
      exact intervalIntegrable_ite_lt
        (((continuous_evalPlus m Qtilde₁).mul (continuous_const.mul hcont_w)).mul hcont_LQ)
        (((continuous_evalMinus m Qtilde₁).mul (continuous_const.mul hcont_w)).mul hcont_LQ)
  have hzone1 :
      (∫ θ in (0 : ℝ)..θ₁,
        reducedPert2Plus m P₂ Qtilde₂ α θ (unperturbedOrbit ρ θ) +
          deriv (reducedPert1Plus m P₁ Qtilde₁ α θ) (unperturbedOrbit ρ θ) *
            ODE.piecewiseVariationalShift θ₁ (reducedPert1Plus m P₁ Qtilde₁ α)
              (reducedPert1Minus m P₁ Qtilde₁ α) unperturbedOrbit ρ θ) =
      (∫ θ in (0 : ℝ)..θ₁, P₂.evalPlus m θ) +
        (∫ θ in (0 : ℝ)..θ₁, Qtilde₂.evalPlus m θ * |1 + ρ - cos θ| ^ α) +
        α * (∫ θ in (0 : ℝ)..θ₁, Qtilde₁.eval m θ₁ θ * w θ * L_P θ) +
        (∫ θ in (0 : ℝ)..θ₁, Qtilde₁.eval m θ₁ θ * (α * w θ) * L_Q θ) := by
    have hae : ∀ᵐ θ ∂volume, θ ∈ uIoc 0 θ₁ →
        reducedPert2Plus m P₂ Qtilde₂ α θ (unperturbedOrbit ρ θ) +
          deriv (reducedPert1Plus m P₁ Qtilde₁ α θ) (unperturbedOrbit ρ θ) *
            ODE.piecewiseVariationalShift θ₁ (reducedPert1Plus m P₁ Qtilde₁ α)
              (reducedPert1Minus m P₁ Qtilde₁ α) unperturbedOrbit ρ θ =
        P₂.evalPlus m θ + Qtilde₂.evalPlus m θ * |1 + ρ - cos θ| ^ α +
          α * (Qtilde₁.eval m θ₁ θ * w θ * L_P θ) +
          Qtilde₁.eval m θ₁ θ * (α * w θ) * L_Q θ := by
      filter_upwards [ae_evalPlus_eq_eval m Qtilde₁ hθ₁.1.le le_rfl] with θ hQp hmem
      have h0 : 0 ≤ θ := by rw [uIoc_of_le hθ₁.1.le] at hmem; exact hmem.1.le
      have hS1 : ODE.piecewiseVariationalShift θ₁ (reducedPert1Plus m P₁ Qtilde₁ α)
          (reducedPert1Minus m P₁ Qtilde₁ α) unperturbedOrbit ρ θ = L_P θ + L_Q θ := by
        rw [← abelS1_apply]
        exact abelS1_eq_integral_add hθ₁.1.le m P₁ Qtilde₁ α hρ h0
      have hdev := (deriv_reducedPert1_eq (m := m) (P₁ := P₁) (Qtilde₁ := Qtilde₁) (α := α)
        (θ := θ) (y := unperturbedOrbit ρ θ) (unperturbedOrbit_ne_zero hρ)).1
      rw [reducedPert2Plus_apply, hdev, hS1, hQp hmem]
      dsimp only [w]
      rw [unperturbedOrbit_eq_one_add]
      ring
    rw [intervalIntegral.integral_congr_ae hae,
      intervalIntegral.integral_add
        ((hint_P₂p.add hint_Q₂p).add ((hint_I1 0 θ₁).const_mul α)) (hint_I2 0 θ₁),
      intervalIntegral.integral_add (hint_P₂p.add hint_Q₂p) ((hint_I1 0 θ₁).const_mul α),
      intervalIntegral.integral_add hint_P₂p hint_Q₂p,
      intervalIntegral.integral_const_mul]
  have hzone2 :
      (∫ θ in θ₁..(2 * π),
        reducedPert2Minus m P₂ Qtilde₂ α θ (unperturbedOrbit ρ θ) +
          deriv (reducedPert1Minus m P₁ Qtilde₁ α θ) (unperturbedOrbit ρ θ) *
            ODE.piecewiseVariationalShift θ₁ (reducedPert1Plus m P₁ Qtilde₁ α)
              (reducedPert1Minus m P₁ Qtilde₁ α) unperturbedOrbit ρ θ) =
      (∫ θ in θ₁..(2 * π), P₂.evalMinus m θ) +
        (∫ θ in θ₁..(2 * π), Qtilde₂.evalMinus m θ * |1 + ρ - cos θ| ^ α) +
        α * (∫ θ in θ₁..(2 * π), Qtilde₁.eval m θ₁ θ * w θ * L_P θ) +
        (∫ θ in θ₁..(2 * π), Qtilde₁.eval m θ₁ θ * (α * w θ) * L_Q θ) := by
    have hae : ∀ θ ∈ uIoc θ₁ (2 * π),
        reducedPert2Minus m P₂ Qtilde₂ α θ (unperturbedOrbit ρ θ) +
          deriv (reducedPert1Minus m P₁ Qtilde₁ α θ) (unperturbedOrbit ρ θ) *
            ODE.piecewiseVariationalShift θ₁ (reducedPert1Plus m P₁ Qtilde₁ α)
              (reducedPert1Minus m P₁ Qtilde₁ α) unperturbedOrbit ρ θ =
        P₂.evalMinus m θ + Qtilde₂.evalMinus m θ * |1 + ρ - cos θ| ^ α +
          α * (Qtilde₁.eval m θ₁ θ * w θ * L_P θ) +
          Qtilde₁.eval m θ₁ θ * (α * w θ) * L_Q θ := by
      intro θ hmem
      have h0 : 0 ≤ θ := by
        rw [uIoc_of_le hθ₁.2] at hmem
        exact le_trans hθ₁.1.le hmem.1.le
      have hS1 : ODE.piecewiseVariationalShift θ₁ (reducedPert1Plus m P₁ Qtilde₁ α)
          (reducedPert1Minus m P₁ Qtilde₁ α) unperturbedOrbit ρ θ = L_P θ + L_Q θ := by
        rw [← abelS1_apply]
        exact abelS1_eq_integral_add hθ₁.1.le m P₁ Qtilde₁ α hρ h0
      have hdev := (deriv_reducedPert1_eq (m := m) (P₁ := P₁) (Qtilde₁ := Qtilde₁) (α := α)
        (θ := θ) (y := unperturbedOrbit ρ θ) (unperturbedOrbit_ne_zero hρ)).2
      rw [reducedPert2Minus_apply, hdev, hS1, evalMinus_eq_eval_of_mem Qtilde₁ hθ₁.2 hmem]
      dsimp only [w]
      rw [unperturbedOrbit_eq_one_add]
      ring
    rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hae),
      intervalIntegral.integral_add
        ((hint_P₂m.add hint_Q₂m).add ((hint_I1 θ₁ (2 * π)).const_mul α)) (hint_I2 θ₁ (2 * π)),
      intervalIntegral.integral_add (hint_P₂m.add hint_Q₂m) ((hint_I1 θ₁ (2 * π)).const_mul α),
      intervalIntegral.integral_add hint_P₂m hint_Q₂m,
      intervalIntegral.integral_const_mul]
  have hadd1 := intervalIntegral.integral_add_adjacent_intervals (hint_I1 0 θ₁) (hint_I1 θ₁ (2 * π))
  have hadd2 := intervalIntegral.integral_add_adjacent_intervals (hint_I2 0 θ₁) (hint_I2 θ₁ (2 * π))
  have hzero : (∫ θ in (0 : ℝ)..(2 * π), Qtilde₁.eval m θ₁ θ * (α * w θ) * L_Q θ) = 0 := by
    have h4 := equa4_2a1_zero hq hρ α
    simpa only [mul_div_assoc', w, L_Q] using h4
  have hmul : α * (∫ θ in (0 : ℝ)..θ₁, Qtilde₁.eval m θ₁ θ * w θ * L_P θ) +
      α * (∫ θ in θ₁..(2 * π), Qtilde₁.eval m θ₁ θ * w θ * L_P θ) =
      α * signedSecondOrderI θ₁ m P₁ Qtilde₁ α ρ := by
    rw [← mul_add, hadd1, signedSecondOrderI_apply]
  rw [abelM2_apply, ODE.piecewiseMelnikovM2_apply, hzone1, hzone2, zoneMeanDrift_apply]
  linarith

end SecondOrderReduction

end Papers.arxiv_2603_25149
