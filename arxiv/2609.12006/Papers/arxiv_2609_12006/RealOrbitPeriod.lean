module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alvaro H. Salas, "Painlevé Integrability, Hamiltonian Structure and Exact Elliptic Reductions of a
Generalized Nonlinear Wave Equation", arXiv:2609.12006 (v1), https://arxiv.org/abs/2609.12006v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2609_12006/README.md. -/

public import Mathlib.Algebra.Polynomial.Derivative
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Cubic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Gauss
import TauCeti.Analysis.SpecialFunctions.Sqrt

/-!
# Real Traveling-Wave Orbit Period and Exact Elliptic Integral Reductions

Real phase-portrait period formula `T = 2 ∫_α^β dU / √R(U)` between consecutive real turning
points `α < β`, local integrability and strict positivity at simple roots, and exact evaluation in
terms of the complete elliptic integral of the first kind `TauCeti.Real.legendreK` for general
four-root quartics and symmetric biquadratic quartics via descending Landen's transformation.

## Main declarations

* `Papers.arxiv_2609_12006.realOrbitPeriod`,
  `Papers.arxiv_2609_12006.realOrbitPeriod_def`: real-orbit period integral
  `2 ∫_α^β dU / √R(U)`.
* `Papers.arxiv_2609_12006.intervalIntegrable_inv_sqrt_of_simple_roots`,
  `Papers.arxiv_2609_12006.realOrbitPeriod_pos_of_simple_roots`: local integrability and strict
  positivity of the period between consecutive simple real roots `α < β` with `R > 0` on `(α, β)`.
* `Papers.arxiv_2609_12006.realOrbitPeriod_quartic_four_roots_eq_legendreK`,
  `Papers.arxiv_2609_12006.realOrbitPeriod_symmetric_quartic_eq_legendreK`: exact evaluation of
  quartic periods via `TauCeti.Real.legendreK` and descending Landen's transformation.

## Source correspondence

* `main.tex` (`arXiv:2609.12006v1`):
  * Section 6.1: `realOrbitPeriod`,
    `intervalIntegrable_inv_sqrt_of_simple_roots`, `realOrbitPeriod_pos_of_simple_roots`,
    `realOrbitPeriod_quartic_four_roots_eq_legendreK`,
    `realOrbitPeriod_symmetric_quartic_eq_legendreK`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped ENNReal Topology

namespace Papers.arxiv_2609_12006

/-! ### 1. Real Orbit Period and Simple-Root Integrability -/

section RealPeriod

/-- Period `T = 2 ∫_α^β dU / √R(U)` of a real traveling-wave orbit between consecutive real
turning points `α < β` where `R(U) > 0` on `(α, β)`. -/
def realOrbitPeriod (R : Polynomial ℝ) (α β : ℝ) : ℝ :=
  2 * ∫ U in α..β, (√(R.eval U))⁻¹

/-- Definitional expansion of `realOrbitPeriod`. -/
theorem realOrbitPeriod_def (R : Polynomial ℝ) (α β : ℝ) :
    realOrbitPeriod R α β = 2 * ∫ U in α..β, (√(R.eval U))⁻¹ := by rfl

private lemma aestronglyMeasurable_inv_sqrt (R : Polynomial ℝ) :
    AEStronglyMeasurable (fun U : ℝ ↦ (√(R.eval U))⁻¹) volume :=
  R.continuous.sqrt.measurable.inv.aestronglyMeasurable

private lemma polynomial_factor_two_roots {R : Polynomial ℝ} {α β : ℝ} (hαβ : α ≠ β)
    (hRα : R.eval α = 0) (hRβ : R.eval β = 0) :
    ∃ Q : Polynomial ℝ, ∀ U : ℝ, R.eval U = (U - α) * (β - U) * Q.eval U := by
  obtain ⟨R₁, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hRα
  have hR₁β : R₁.eval β = 0 := by
    simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hRβ
    exact hRβ.resolve_left hαβ.symm
  obtain ⟨Q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hR₁β
  refine ⟨-Q, fun U ↦ ?_⟩
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_neg]
  ring

private lemma deriv_factor_two_roots_left {R Q : Polynomial ℝ} {α β : ℝ}
    (hQ : ∀ U : ℝ, R.eval U = (U - α) * (β - U) * Q.eval U) :
    R.derivative.eval α = (β - α) * Q.eval α := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (x - α) * (β - x))
      (1 * (β - α) + (α - α) * (-1)) α :=
    ((hasDerivAt_id α).sub_const α).mul ((hasDerivAt_id α).const_sub β)
  have h2 : HasDerivAt (fun x : ℝ ↦ (x - α) * (β - x) * Q.eval x)
      ((1 * (β - α) + (α - α) * (-1)) * Q.eval α + (α - α) * (β - α) * Q.derivative.eval α) α :=
    h1.mul (Q.hasDerivAt α)
  have hR : HasDerivAt (fun x : ℝ ↦ R.eval x) ((β - α) * Q.eval α) α := by
    convert h2.congr_of_eventuallyEq (Eventually.of_forall hQ) using 1
    ring
  exact (R.hasDerivAt α).unique hR

private lemma deriv_factor_two_roots_right {R Q : Polynomial ℝ} {α β : ℝ}
    (hQ : ∀ U : ℝ, R.eval U = (U - α) * (β - U) * Q.eval U) :
    R.derivative.eval β = -(β - α) * Q.eval β := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (x - α) * (β - x))
      (1 * (β - β) + (β - α) * (-1)) β :=
    ((hasDerivAt_id β).sub_const α).mul ((hasDerivAt_id β).const_sub β)
  have h2 : HasDerivAt (fun x : ℝ ↦ (x - α) * (β - x) * Q.eval x)
      ((1 * (β - β) + (β - α) * (-1)) * Q.eval β + (β - α) * (β - β) * Q.derivative.eval β) β :=
    h1.mul (Q.hasDerivAt β)
  have hR : HasDerivAt (fun x : ℝ ↦ R.eval x) (-(β - α) * Q.eval β) β := by
    convert h2.congr_of_eventuallyEq (Eventually.of_forall hQ) using 1
    ring
  exact (R.hasDerivAt β).unique hR

private lemma intervalIntegrable_inv_sqrt_left_root {R : Polynomial ℝ} {a b m : ℝ}
    (hab : a ≤ b) (hm : 0 < m) (hbound : ∀ U ∈ Ioo a b, m * (U - a) ≤ R.eval U) :
    IntervalIntegrable (fun U : ℝ ↦ (√(R.eval U))⁻¹) volume a b := by
  have hrpow : IntervalIntegrable (fun U : ℝ ↦ (U - a) ^ (-(1 / 2 : ℝ))) volume a b := by
    have h0 := (intervalIntegral.intervalIntegrable_rpow'
      (a := 0) (b := b - a) (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).comp_sub_right a
    simpa [zero_add, sub_add_cancel] using h0
  refine (hrpow.const_mul (√m)⁻¹).mono_fun'
    (aestronglyMeasurable_inv_sqrt R).restrict ?_
  change ∀ᵐ x ∂volume.restrict (uIoc a b),
    ‖(√(R.eval x))⁻¹‖ ≤ (√m)⁻¹ * (x - a) ^ (-(1 / 2 : ℝ))
  rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hab]
  filter_upwards [Ioo_ae_eq_Ioc] with U hUIoo hU
  obtain ⟨hUa, hUb⟩ := hUIoo.mpr hU
  have hsub : 0 < U - a := sub_pos.mpr hUa
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    Real.rpow_neg hsub.le, ← Real.sqrt_eq_rpow, ← mul_inv, ← Real.sqrt_mul hm.le]
  exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hm hsub))
    (Real.sqrt_le_sqrt (hbound U ⟨hUa, hUb⟩))

private lemma intervalIntegrable_inv_sqrt_right_root {R : Polynomial ℝ} {a b m : ℝ}
    (hab : a ≤ b) (hm : 0 < m) (hbound : ∀ U ∈ Ioo a b, m * (b - U) ≤ R.eval U) :
    IntervalIntegrable (fun U : ℝ ↦ (√(R.eval U))⁻¹) volume a b := by
  have hrpow : IntervalIntegrable (fun U : ℝ ↦ (b - U) ^ (-(1 / 2 : ℝ))) volume a b := by
    have h0 := ((intervalIntegral.intervalIntegrable_rpow'
      (a := 0) (b := b - a) (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).comp_sub_left b).symm
    simpa [sub_sub_cancel, sub_zero] using h0
  refine (hrpow.const_mul (√m)⁻¹).mono_fun'
    (aestronglyMeasurable_inv_sqrt R).restrict ?_
  change ∀ᵐ x ∂volume.restrict (uIoc a b),
    ‖(√(R.eval x))⁻¹‖ ≤ (√m)⁻¹ * (b - x) ^ (-(1 / 2 : ℝ))
  rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hab]
  filter_upwards [Ioo_ae_eq_Ioc] with U hUIoo hU
  obtain ⟨hUa, hUb⟩ := hUIoo.mpr hU
  have hsub : 0 < b - U := sub_pos.mpr hUb
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    Real.rpow_neg hsub.le, ← Real.sqrt_eq_rpow, ← mul_inv, ← Real.sqrt_mul hm.le]
  exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hm hsub))
    (Real.sqrt_le_sqrt (hbound U ⟨hUa, hUb⟩))

/-- If `α < β` are simple roots of `R : Polynomial ℝ` (`R(α) = R(β) = 0`, `R'(α) ≠ 0`,
`R'(β) ≠ 0`) with `R(U) > 0` on `(α, β)`, then `U ↦ (√(R(U)))⁻¹` is interval integrable on
`α..β`. -/
theorem intervalIntegrable_inv_sqrt_of_simple_roots
    {R : Polynomial ℝ} {α β : ℝ} (hαβ : α < β)
    (hRα : R.eval α = 0) (hRβ : R.eval β = 0)
    (hdα : R.derivative.eval α ≠ 0) (hdβ : R.derivative.eval β ≠ 0)
    (hpos : ∀ U ∈ Ioo α β, 0 < R.eval U) :
    IntervalIntegrable (fun U ↦ (√(R.eval U))⁻¹) volume α β := by
  obtain ⟨Q, hQ⟩ := polynomial_factor_two_roots hαβ.ne hRα hRβ
  have hQ_oo : ∀ U ∈ Ioo α β, 0 < Q.eval U := by
    intro U hU
    have hprod : 0 < (U - α) * (β - U) := mul_pos (sub_pos.mpr hU.1) (sub_pos.mpr hU.2)
    have hR := hpos U hU
    rw [hQ U] at hR
    exact (mul_pos_iff_of_pos_left hprod).mp hR
  have hQ_cc_nonneg : ∀ U ∈ Icc α β, 0 ≤ Q.eval U := fun U hU ↦
    ContinuousWithinAt.closure_le (s := Ioo α β) (x := U)
      (by rw [closure_Ioo hαβ.ne]; exact hU)
      continuousWithinAt_const Q.continuous.continuousWithinAt fun y hy ↦ (hQ_oo y hy).le
  have hQ_cc_pos : ∀ U ∈ Icc α β, 0 < Q.eval U := by
    intro U hU
    rcases eq_or_lt_of_le hU.1 with rfl | hUa
    · have hne : Q.eval α ≠ 0 := fun h0 ↦ by
        have hd := deriv_factor_two_roots_left hQ
        rw [h0, mul_zero] at hd
        exact hdα hd
      exact lt_of_le_of_ne (hQ_cc_nonneg α hU) hne.symm
    · rcases eq_or_lt_of_le hU.2 with hUβ | hUb
      · subst hUβ
        have hne : Q.eval U ≠ 0 := fun h0 ↦ by
          have hd := deriv_factor_two_roots_right hQ
          rw [h0, mul_zero] at hd
          exact hdβ hd
        exact lt_of_le_of_ne (hQ_cc_nonneg U hU) hne.symm
      · exact hQ_oo U ⟨hUa, hUb⟩
  obtain ⟨U₀, hU₀, hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨α, left_mem_Icc.mpr hαβ.le⟩ Q.continuous.continuousOn
  set m := Q.eval U₀
  have hm : 0 < m := hQ_cc_pos U₀ hU₀
  set c := (α + β) / 2
  have hαc : α ≤ c := by dsimp [c]; linarith
  have hcβ : c ≤ β := by dsimp [c]; linarith
  have hleft : IntervalIntegrable (fun U ↦ (√(R.eval U))⁻¹) volume α c := by
    refine intervalIntegrable_inv_sqrt_left_root hαc (by positivity : 0 < m * ((β - α) / 2)) ?_
    intro U hU
    have hUcc : U ∈ Icc α β := ⟨hU.1.le, hU.2.le.trans hcβ⟩
    have hQm : m ≤ Q.eval U := hmin hUcc
    have hβU : (β - α) / 2 ≤ β - U := by
      have hUc : U < (α + β) / 2 := hU.2
      linarith
    have hUa : 0 ≤ U - α := (sub_pos.mpr hU.1).le
    rw [hQ U]
    calc m * ((β - α) / 2) * (U - α)
        ≤ Q.eval U * (β - U) * (U - α) := by
          gcongr
          exact hQ_cc_nonneg U hUcc
      _ = (U - α) * (β - U) * Q.eval U := by ring
  have hright : IntervalIntegrable (fun U ↦ (√(R.eval U))⁻¹) volume c β := by
    refine intervalIntegrable_inv_sqrt_right_root hcβ (by positivity : 0 < m * ((β - α) / 2)) ?_
    intro U hU
    have hUcc : U ∈ Icc α β := ⟨hαc.trans hU.1.le, hU.2.le⟩
    have hQm : m ≤ Q.eval U := hmin hUcc
    have hUα : (β - α) / 2 ≤ U - α := by
      have hcU : (α + β) / 2 < U := hU.1
      linarith
    have hβU : 0 ≤ β - U := (sub_pos.mpr hU.2).le
    rw [hQ U]
    calc m * ((β - α) / 2) * (β - U)
        ≤ Q.eval U * (U - α) * (β - U) := by
          gcongr
          exact hQ_cc_nonneg U hUcc
      _ = (U - α) * (β - U) * Q.eval U := by ring
  exact hleft.trans hright

/-- For consecutive simple roots `α < β` with `R > 0` on `(α, β)`, the real orbit period
`realOrbitPeriod R α β` is strictly positive. -/
theorem realOrbitPeriod_pos_of_simple_roots
    {R : Polynomial ℝ} {α β : ℝ} (hαβ : α < β)
    (hRα : R.eval α = 0) (hRβ : R.eval β = 0)
    (hdα : R.derivative.eval α ≠ 0) (hdβ : R.derivative.eval β ≠ 0)
    (hpos : ∀ U ∈ Ioo α β, 0 < R.eval U) :
    0 < realOrbitPeriod R α β := by
  rw [realOrbitPeriod_def]
  have hint := intervalIntegrable_inv_sqrt_of_simple_roots hαβ hRα hRβ hdα hdβ hpos
  set c₁ := (3 * α + β) / 4
  set c₂ := (α + 3 * β) / 4
  have hαc₁ : α ≤ c₁ := by dsimp [c₁]; linarith
  have hc₁c₂ : c₁ < c₂ := by dsimp [c₁, c₂]; linarith
  have hc₂β : c₂ ≤ β := by dsimp [c₂]; linarith
  have hsub_oo : ∀ U ∈ Icc c₁ c₂, U ∈ Ioo α β := fun U hU ↦
    ⟨by dsimp [c₁] at *; linarith [hU.1], by dsimp [c₂] at *; linarith [hU.2]⟩
  have hcont : ContinuousOn (fun U : ℝ ↦ (√(R.eval U))⁻¹) (Icc c₁ c₂) := fun U hU ↦
    (R.continuous.continuousAt.sqrt.inv₀
      (Real.sqrt_pos.mpr (hpos U (hsub_oo U hU))).ne').continuousWithinAt
  have hmid_pos : 0 < ∫ U in c₁..c₂, (√(R.eval U))⁻¹ :=
    intervalIntegral.integral_pos hc₁c₂ hcont
      (fun U hU ↦ (inv_pos.mpr (Real.sqrt_pos.mpr (hpos U (hsub_oo U ⟨hU.1.le, hU.2⟩)))).le)
      ⟨(c₁ + c₂) / 2, ⟨by linarith, by linarith⟩, inv_pos.mpr (Real.sqrt_pos.mpr
        (hpos _ (hsub_oo _ ⟨by linarith, by linarith⟩)))⟩
  have hu : uIcc α β = Icc α β := uIcc_of_le hαβ.le
  have h1 : IntervalIntegrable (fun U ↦ (√(R.eval U))⁻¹) volume α c₁ :=
    hint.mono_set (uIcc_subset_uIcc_left (hu ▸ ⟨hαc₁, by linarith⟩))
  have h2 : IntervalIntegrable (fun U ↦ (√(R.eval U))⁻¹) volume c₁ c₂ :=
    hcont.intervalIntegrable_of_Icc hc₁c₂.le
  have h3 : IntervalIntegrable (fun U ↦ (√(R.eval U))⁻¹) volume c₂ β :=
    hint.mono_set (uIcc_subset_uIcc_right (hu ▸ ⟨by linarith, hc₂β⟩))
  have hsplit : ∫ U in α..β, (√(R.eval U))⁻¹ =
      (∫ U in α..c₁, (√(R.eval U))⁻¹) + (∫ U in c₁..c₂, (√(R.eval U))⁻¹) +
        (∫ U in c₂..β, (√(R.eval U))⁻¹) := by
    rw [intervalIntegral.integral_add_adjacent_intervals h1 h2,
      intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3]
  have hnn1 : 0 ≤ ∫ U in α..c₁, (√(R.eval U))⁻¹ :=
    intervalIntegral.integral_nonneg hαc₁ fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hnn3 : 0 ≤ ∫ U in c₂..β, (√(R.eval U))⁻¹ :=
    intervalIntegral.integral_nonneg hc₂β fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
  linarith

end RealPeriod

/-! ### 2. Exact Elliptic Integral Reductions for Quartic Orbits -/

section EllipticPeriodReductions

/-- **Exact complete elliptic integral formula for a four-root quartic**: if `R : Polynomial ℝ`
factors as `R(U) = c (r₄ - U)(U - r₃)(U - r₂)(U - r₁)` with `r₁ < r₂ < r₃ < r₄` and `c > 0`, then
the real period on `(r₃, r₄)` is
`realOrbitPeriod R r₃ r₄ =
4 * legendreK √(((r₄ - r₃)(r₂ - r₁)) / ((r₃ - r₁)(r₄ - r₂))) / √(c (r₃ - r₁)(r₄ - r₂))`. -/
theorem realOrbitPeriod_quartic_four_roots_eq_legendreK
    {R : Polynomial ℝ} {c r₁ r₂ r₃ r₄ : ℝ}
    (h₁₂ : r₁ < r₂) (h₂₃ : r₂ < r₃) (h₃₄ : r₃ < r₄) (hc : 0 < c)
    (hR : ∀ U : ℝ, R.eval U = c * (r₄ - U) * (U - r₃) * (U - r₂) * (U - r₁)) :
    realOrbitPeriod R r₃ r₄ =
      4 * TauCeti.Real.legendreK √(((r₄ - r₃) * (r₂ - r₁)) / ((r₃ - r₁) * (r₄ - r₂))) /
        √(c * (r₃ - r₁) * (r₄ - r₂)) := by
  have hQ_fac : ∀ U : ℝ,
      R.eval U = (U - r₃) * (r₄ - U) * (c * (U - r₂) * (U - r₁)) := fun U ↦ by
    rw [hR U]; ring
  have hR3 : R.eval r₃ = 0 := by simp [hR]
  have hR4 : R.eval r₄ = 0 := by simp [hR]
  have hd3 : R.derivative.eval r₃ ≠ 0 := by
    have hd := deriv_factor_two_roots_left (Q := C c * (X - C r₂) * (X - C r₁)) (fun U ↦ by
      simp only [eval_mul, eval_sub, eval_X, eval_C]; exact hQ_fac U)
    simp only [eval_mul, eval_sub, eval_X, eval_C] at hd
    rw [hd]
    exact mul_ne_zero (sub_ne_zero.mpr h₃₄.ne')
      (mul_ne_zero (mul_ne_zero hc.ne' (sub_ne_zero.mpr h₂₃.ne'))
        (sub_ne_zero.mpr (h₁₂.trans h₂₃).ne'))
  have hd4 : R.derivative.eval r₄ ≠ 0 := by
    have hd := deriv_factor_two_roots_right (Q := C c * (X - C r₂) * (X - C r₁)) (fun U ↦ by
      simp only [eval_mul, eval_sub, eval_X, eval_C]; exact hQ_fac U)
    simp only [eval_mul, eval_sub, eval_X, eval_C] at hd
    rw [hd]
    exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr h₃₄.ne'))
      (mul_ne_zero (mul_ne_zero hc.ne' (sub_ne_zero.mpr (h₂₃.trans h₃₄).ne'))
        (sub_ne_zero.mpr (h₁₂.trans (h₂₃.trans h₃₄)).ne'))
  have hpos : ∀ U ∈ Ioo r₃ r₄, 0 < R.eval U := fun U hU ↦ by
    rw [hR U]
    have h1 : 0 < r₄ - U := sub_pos.mpr hU.2
    have h2 : 0 < U - r₃ := sub_pos.mpr hU.1
    have h3 : 0 < U - r₂ := by linarith [h₂₃, hU.1]
    have h4 : 0 < U - r₁ := by linarith [h₁₂, h₂₃, hU.1]
    positivity
  have hint := intervalIntegrable_inv_sqrt_of_simple_roots h₃₄ hR3 hR4 hd3 hd4 hpos
  have hint_oo : IntegrableOn (fun U : ℝ ↦ (√(R.eval U))⁻¹) (Ioo r₃ r₄) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le h₃₄.le).mp hint).mono_set Ioo_subset_Ioc_self
  have hofReal_int : ENNReal.ofReal (∫ U in r₃..r₄, (√(R.eval U))⁻¹) =
      ∫⁻ U in Ioo r₃ r₄, ENNReal.ofReal (√(R.eval U))⁻¹ := by
    rw [intervalIntegral.integral_of_le h₃₄.le, integral_Ioc_eq_integral_Ioo]
    exact ofReal_integral_eq_lintegral_ofReal hint_oo
      (Eventually.of_forall fun U ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))
  set d₁ := r₂ - r₁
  set d₂ := r₃ - r₁
  set d₃ := r₄ - r₁
  have hr₂_eq : r₂ = r₁ + d₁ := by dsimp [d₁]; ring
  have hr₃_eq : r₃ = r₁ + d₂ := by dsimp [d₂]; ring
  have hr₄_eq : r₄ = r₁ + d₃ := by dsimp [d₃]; ring
  have hd₁ : 0 < d₁ := sub_pos.mpr h₁₂
  have hd₂ : 0 < d₂ := sub_pos.mpr (h₁₂.trans h₂₃)
  have hd₃ : 0 < d₃ := sub_pos.mpr (h₁₂.trans (h₂₃.trans h₃₄))
  have hd₁₂ : d₁ < d₂ := by dsimp [d₁, d₂]; linarith
  have hd₂₃ : d₂ < d₃ := by dsimp [d₂, d₃]; linarith
  set e₁ := d₁⁻¹
  set e₂ := d₂⁻¹
  set e₃ := d₃⁻¹
  have he₃ : 0 < e₃ := inv_pos.mpr hd₃
  have he₃₂ : e₃ < e₂ := (inv_lt_inv₀ hd₃ hd₂).mpr hd₂₃
  have he₂₁ : e₂ < e₁ := (inv_lt_inv₀ hd₂ hd₁).mpr hd₁₂
  set φ : ℝ → ℝ := fun x ↦ r₁ + x⁻¹
  set φ' : ℝ → ℝ := fun x ↦ -(x ^ 2)⁻¹
  have hderiv : ∀ x ∈ Ioo e₃ e₂, HasDerivWithinAt φ (φ' x) (Ioo e₃ e₂) x := fun x hx ↦ by
    have hx_pos : 0 < x := he₃.trans hx.1
    exact ((hasDerivAt_inv hx_pos.ne').const_add r₁).hasDerivWithinAt
  have hinj : InjOn φ (Ioo e₃ e₂) := fun x _ y _ hxy ↦
    inv_injective (add_left_cancel hxy)
  have himage : φ '' Ioo e₃ e₂ = Ioo r₃ r₄ := by
    ext U
    simp only [mem_image, mem_Ioo, φ]
    constructor
    · rintro ⟨x, ⟨hx3, hx2⟩, rfl⟩
      have hx_pos : 0 < x := he₃.trans hx3
      have he₂ : 0 < e₂ := inv_pos.mpr hd₂
      have h1 : d₂ < x⁻¹ := by simpa [e₂] using (inv_lt_inv₀ he₂ hx_pos).mpr hx2
      have h2 : x⁻¹ < d₃ := by simpa [e₃] using (inv_lt_inv₀ hx_pos he₃).mpr hx3
      exact ⟨by dsimp [d₂] at h1; linarith, by dsimp [d₃] at h2; linarith⟩
    · rintro ⟨hU3, hU4⟩
      have hU1 : 0 < U - r₁ := by linarith [h₁₂, h₂₃]
      refine ⟨(U - r₁)⁻¹, ⟨?_, ?_⟩, by rw [inv_inv, add_sub_cancel]⟩
      · simpa [e₃] using (inv_lt_inv₀ hd₃ hU1).mpr (by dsimp [d₃]; linarith)
      · simpa [e₂] using (inv_lt_inv₀ hU1 hd₂).mpr (by dsimp [d₂]; linarith)
  set A := c * d₃ * d₂ * d₁ / 4
  have hA : 0 < A := by positivity
  have hpoly_eq : ∀ x ∈ Ioo e₃ e₂,
      R.eval (φ x) = φ' x ^ 2 * A * (4 * (x - e₁) * (x - e₂) * (x - e₃)) := by
    intro x hx
    have hx_ne : x ≠ 0 := (he₃.trans hx.1).ne'
    rw [hR (φ x), hr₂_eq, hr₃_eq, hr₄_eq]
    simp only [φ, φ', A, e₁, e₂, e₃]
    field_simp [hx_ne, hd₁.ne', hd₂.ne', hd₃.ne']
    ring
  have hlint : ∫⁻ U in Ioo r₃ r₄, ENNReal.ofReal (√(R.eval U))⁻¹ =
      ENNReal.ofReal ((√A)⁻¹ *
        (TauCeti.Real.legendreK √((e₂ - e₃) / (e₁ - e₃)) / √(e₁ - e₃))) := by
    rw [← himage, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
    have hcongr : ∫⁻ x in Ioo e₃ e₂,
        ENNReal.ofReal |φ' x| * ENNReal.ofReal (√(R.eval (φ x)))⁻¹ =
        ∫⁻ x in Ioo e₃ e₂, ENNReal.ofReal (√A)⁻¹ *
          ENNReal.ofReal (√(4 * (x - e₁) * (x - e₂) * (x - e₃)))⁻¹ := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hφ'0 : φ' x ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 (he₃.trans hx.1).ne'))
      rw [← ENNReal.ofReal_mul (abs_nonneg _),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        hpoly_eq x hx, Real.abs_mul_inv_sqrt_sq_mul_mul hφ'0 hA.le]
    rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      TauCeti.Real.lintegral_Ioo_inv_sqrt_cubic_eq_legendreK he₃₂ he₂₁,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have hint_eq : ∫ U in r₃..r₄, (√(R.eval U))⁻¹ =
      (√A)⁻¹ * (TauCeti.Real.legendreK √((e₂ - e₃) / (e₁ - e₃)) / √(e₁ - e₃)) := by
    have h_mod_sq : (√((e₂ - e₃) / (e₁ - e₃))) ^ 2 < 1 := by
      rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr he₃₂.le) (sub_pos.mpr (he₃₂.trans he₂₁)).le),
        div_lt_one (sub_pos.mpr (he₃₂.trans he₂₁))]
      exact sub_lt_sub_right he₂₁ e₃
    have hK_nn : 0 ≤ TauCeti.Real.legendreK √((e₂ - e₃) / (e₁ - e₃)) :=
      (TauCeti.Real.legendreK_pos h_mod_sq).le
    have h_lhs_nn : 0 ≤ ∫ U in r₃..r₄, (√(R.eval U))⁻¹ :=
      intervalIntegral.integral_nonneg h₃₄.le fun U _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
    have h_rhs_nn : 0 ≤ (√A)⁻¹ *
        (TauCeti.Real.legendreK √((e₂ - e₃) / (e₁ - e₃)) / √(e₁ - e₃)) := by
      positivity
    rw [← ENNReal.ofReal_eq_ofReal_iff h_lhs_nn h_rhs_nn, hofReal_int, hlint]
  have hmod_eq : (e₂ - e₃) / (e₁ - e₃) = ((r₄ - r₃) * (r₂ - r₁)) / ((r₃ - r₁) * (r₄ - r₂)) := by
    rw [hr₂_eq, hr₃_eq, hr₄_eq]
    simp only [e₁, e₂, e₃]
    field_simp [hd₁.ne', hd₂.ne', hd₃.ne']
    ring
  have hden_eq : √A * √(e₁ - e₃) = √(c * (r₃ - r₁) * (r₄ - r₂)) / 2 := by
    have hsub_nn : 0 ≤ e₁ - e₃ := sub_nonneg.mpr (he₃₂.trans he₂₁).le
    rw [← Real.sqrt_mul hA.le]
    have halg : A * (e₁ - e₃) = c * (r₃ - r₁) * (r₄ - r₂) / 4 := by
      rw [hr₃_eq, hr₄_eq, show r₂ = r₁ + d₁ from hr₂_eq]
      simp only [A, e₁, e₃]
      field_simp [hd₁.ne', hd₃.ne']
      ring
    have hrad_nn : 0 ≤ c * (r₃ - r₁) * (r₄ - r₂) := by
      have h31 : 0 < r₃ - r₁ := sub_pos.mpr (h₁₂.trans h₂₃)
      have h42 : 0 < r₄ - r₂ := sub_pos.mpr (h₂₃.trans h₃₄)
      positivity
    rw [halg, Real.sqrt_div hrad_nn, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [realOrbitPeriod_def, hint_eq, hmod_eq]
  calc 2 * ((√A)⁻¹ *
      (TauCeti.Real.legendreK √(((r₄ - r₃) * (r₂ - r₁)) / ((r₃ - r₁) * (r₄ - r₂))) / √(e₁ - e₃)))
      = 2 * TauCeti.Real.legendreK √(((r₄ - r₃) * (r₂ - r₁)) / ((r₃ - r₁) * (r₄ - r₂))) /
        (√A * √(e₁ - e₃)) := by ring
    _ = 4 * TauCeti.Real.legendreK √(((r₄ - r₃) * (r₂ - r₁)) / ((r₃ - r₁) * (r₄ - r₂))) /
        √(c * (r₃ - r₁) * (r₄ - r₂)) := by
      rw [hden_eq]
      ring

/-- **Symmetric quartic period reduction via descending Landen's transformation**: if
`R(U) = c (b^2 - U^2)(U^2 - a^2)` with `0 < a < b` and `c > 0`, then
`realOrbitPeriod R a b = 2 * legendreK √(1 - a^2 / b^2) / (√c * b)`. -/
theorem realOrbitPeriod_symmetric_quartic_eq_legendreK
    {R : Polynomial ℝ} {c a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    (hR : ∀ U : ℝ, R.eval U = c * (b ^ 2 - U ^ 2) * (U ^ 2 - a ^ 2)) :
    realOrbitPeriod R a b =
      2 * TauCeti.Real.legendreK √(1 - a ^ 2 / b ^ 2) / (√c * b) := by
  have hb : 0 < b := ha.trans hab
  have h4 := realOrbitPeriod_quartic_four_roots_eq_legendreK
    (R := R) (c := c) (r₁ := -b) (r₂ := -a) (r₃ := a) (r₄ := b)
    (by linarith) (by linarith) hab hc (fun U ↦ by rw [hR U]; ring)
  set k := √(1 - a ^ 2 / b ^ 2)
  have hk_sq : k ^ 2 < 1 := by
    rw [Real.sq_sqrt (by rw [sub_nonneg, div_le_one (sq_pos_of_pos hb)]; gcongr)]
    have : 0 < a ^ 2 / b ^ 2 := by positivity
    linarith
  have hlanden := TauCeti.Real.legendreK_eq_one_add_mul_legendreK hk_sq
  have hk'_eq : √(1 - k ^ 2) = a / b := by
    rw [Real.sq_sqrt (by rw [sub_nonneg, div_le_one (sq_pos_of_pos hb)]; gcongr),
      sub_sub_cancel, Real.sqrt_div (sq_nonneg a), Real.sqrt_sq ha.le, Real.sqrt_sq hb.le]
  have hk1_eq : (1 - √(1 - k ^ 2)) / (1 + √(1 - k ^ 2)) = (b - a) / (b + a) := by
    rw [hk'_eq]
    field_simp [hb.ne']
  have h1pk1_eq : 1 + (1 - √(1 - k ^ 2)) / (1 + √(1 - k ^ 2)) = 2 * b / (a + b) := by
    rw [hk1_eq]
    field_simp [show a + b ≠ 0 by linarith]
    ring
  have hmod_symm : √(((b - a) * (-a - -b)) / ((a - -b) * (b - -a))) = (b - a) / (b + a) := by
    have halg : ((b - a) * (-a - -b)) / ((a - -b) * (b - -a)) = ((b - a) / (b + a)) ^ 2 := by
      rw [div_pow]
      congr 1 <;> ring
    rw [halg, Real.sqrt_sq (div_nonneg (sub_nonneg.mpr hab.le) (by linarith))]
  have hden_symm : √(c * (a - -b) * (b - -a)) = √c * (a + b) := by
    have halg : c * (a - -b) * (b - -a) = c * (a + b) ^ 2 := by ring
    rw [halg, Real.sqrt_mul hc.le, Real.sqrt_sq (by linarith)]
  rw [h4, hmod_symm, hden_symm]
  have hK_symm : TauCeti.Real.legendreK k =
      (2 * b / (a + b)) * TauCeti.Real.legendreK ((b - a) / (b + a)) := by
    calc TauCeti.Real.legendreK k
        = (1 + (1 - √(1 - k ^ 2)) / (1 + √(1 - k ^ 2))) *
            TauCeti.Real.legendreK ((1 - √(1 - k ^ 2)) / (1 + √(1 - k ^ 2))) := hlanden
      _ = (2 * b / (a + b)) * TauCeti.Real.legendreK ((b - a) / (b + a)) := by
          rw [h1pk1_eq, hk1_eq]
  rw [hK_symm]
  field_simp [hc.ne', hb.ne', show a + b ≠ 0 by linarith]
  ring

end EllipticPeriodReductions

end Papers.arxiv_2609_12006
