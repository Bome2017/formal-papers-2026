module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibin Ye, Hao Ge, Gong Cheng, "A Note on
   the Point-Clothoid Distance Algorithm", arXiv:2609.10179, https://arxiv.org/abs/2609.10179.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_10179.EvoluteIntegrals

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# Three-Stationary-Point Counterexample Configuration (`min`--`max`--`min`)

Rigorous analytic verification under standard Lean axioms of the concrete counterexample
configuration exhibiting three interior stationary points—two strict local minima separated by one
strict local maximum—on a proper no-inflection clothoid segment with tangent-angle variation
`9 * π / 5 < 2 * π`.

## Main declarations

- **Parameters**: `counterexampleK`, `counterexampleLength`, `counterexampleQuery`,
  `counterexampleLength_pos`, `angle_counterexampleLength`,
  `angle_counterexampleLength_lt_two_pi`, `no_interior_inflection_counterexample`.
- **Sign alternation of `sqDistDeriv`**: `counterexample_sqDistDeriv_zero_neg`,
  `counterexample_sqDistDeriv_halfPi_pos`, `counterexample_sqDistDeriv_pi_neg`,
  `counterexample_sqDistDeriv_end_pos`.
- **Three interior stationary points (`min`--`max`--`min`) & sharpness**:
  `counterexample_exists_min_max_min`, `counterexample_three_le_stationarySet_ncard`,
  `counterexample_three_le_stationarySet_sTwoPi_ncard`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2609.10179), Section 3
(`\label{sec:main}`, L136–L143): concrete segment with
`k = 1 / 2`, `k₀ = 0`, total angle variation `1.8 * π < 2 * π`, and query point
`q = (0.233, 0.881)`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2609_10179

/-! ### 1. Concrete Counterexample Parameters -/

/-- Curvature rate `k = 1 / 2` of the counterexample clothoid segment. -/
noncomputable def counterexampleK : ℝ := 1 / 2

/-- Definitional unfolding of `counterexampleK`. -/
theorem counterexampleK_def : counterexampleK = 1 / 2 := by rfl

/-- Positivity of `counterexampleK`. -/
theorem counterexampleK_pos : 0 < counterexampleK := by
  rw [counterexampleK_def]; norm_num

/-- Nonvanishing of `counterexampleK`. -/
theorem counterexampleK_ne_zero : counterexampleK ≠ 0 := counterexampleK_pos.ne'

/-- Arc-length endpoint `L = s_{9π/5}` achieving tangent-angle variation `9 * π / 5`. -/
noncomputable def counterexampleLength : ℝ :=
  sAlpha 0 counterexampleK (9 * Real.pi / 5)

/-- Definitional unfolding of `counterexampleLength`. -/
theorem counterexampleLength_def :
    counterexampleLength = sAlpha 0 counterexampleK (9 * Real.pi / 5) := by rfl

/-- Positivity of `counterexampleLength`. -/
theorem counterexampleLength_pos : 0 < counterexampleLength := by
  rw [counterexampleLength_def]
  exact sAlpha_pos le_rfl counterexampleK_pos (by positivity)

/-- Tangent angle at `counterexampleLength` equals `9 * π / 5`. -/
theorem angle_counterexampleLength :
    angle 0 0 counterexampleK counterexampleLength = 9 * Real.pi / 5 := by
  rw [counterexampleLength_def]
  exact angle_sAlpha counterexampleK_pos
    (add_nonneg (sq_nonneg 0)
      (mul_nonneg (mul_nonneg two_pos.le counterexampleK_pos.le) (by positivity)))

/-- Tangent-angle variation at `counterexampleLength` is strictly less than `2 * π`. -/
theorem angle_counterexampleLength_lt_two_pi :
    angle 0 0 counterexampleK counterexampleLength < 2 * Real.pi := by
  rw [angle_counterexampleLength]
  linarith [Real.pi_pos]

/-- The counterexample segment has no interior inflection point on `(0, counterexampleLength)`. -/
theorem no_interior_inflection_counterexample :
    ∀ s ∈ Set.Ioo 0 counterexampleLength, curvature 0 counterexampleK s ≠ 0 := by
  intro s hs
  rw [curvature_def, counterexampleK_def]
  linarith [hs.1]

/-- Query point `q = (233 / 1000, 881 / 1000)` exhibiting three stationary points. -/
noncomputable def counterexampleQuery : EuclideanSpace ℝ (Fin 2) :=
  vec2 (233 / 1000) (881 / 1000)

/-- Definitional unfolding of `counterexampleQuery`. -/
theorem counterexampleQuery_def :
    counterexampleQuery = vec2 (233 / 1000) (881 / 1000) := by rfl

@[simp]
theorem counterexampleQuery_apply_zero : counterexampleQuery 0 = 233 / 1000 := by
  rw [counterexampleQuery_def, vec2_zero]

@[simp]
theorem counterexampleQuery_apply_one : counterexampleQuery 1 = 881 / 1000 := by
  rw [counterexampleQuery_def, vec2_one]

/-! ### 2. Fresnel-Integral Estimates and Alternating Derivative Signs -/

private lemma sAlpha_counterexample (α : ℝ) : sAlpha 0 counterexampleK α = 2 * √α := by
  rw [sAlpha_def, counterexampleK_def]
  have h : (0 : ℝ) ^ 2 + 2 * (1 / 2) * α = α := by ring
  rw [h]
  ring

private lemma angle_counterexample (s : ℝ) :
    angle 0 0 counterexampleK s = s ^ 2 / 4 := by
  rw [angle_def, counterexampleK_def]; ring

private lemma curvature_counterexample (s : ℝ) :
    curvature 0 counterexampleK s = s / 2 := by
  rw [curvature_def, counterexampleK_def]; ring

private lemma divParam_one_bounds :
    5 / 2 < divParam 0 counterexampleK 1 ∧ divParam 0 counterexampleK 1 < 251 / 100 := by
  rw [divParam_def, divAngle_one, sAlpha_counterexample]
  have hpi_lo := Real.pi_gt_d2
  have hpi_hi := Real.pi_lt_d2
  have hnn : 0 ≤ √(Real.pi / 2) := Real.sqrt_nonneg _
  have hsq : √(Real.pi / 2) ^ 2 = Real.pi / 2 := Real.sq_sqrt (by positivity)
  exact ⟨by nlinarith, by nlinarith⟩

private lemma divParam_two_bounds :
    354 / 100 < divParam 0 counterexampleK 2 ∧ divParam 0 counterexampleK 2 < 355 / 100 := by
  rw [divParam_def, divAngle_two, sAlpha_counterexample]
  have hpi_lo := Real.pi_gt_d2
  have hpi_hi := Real.pi_lt_d2
  have hnn : 0 ≤ √Real.pi := Real.sqrt_nonneg _
  have hsq : (√Real.pi) ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  exact ⟨by nlinarith, by nlinarith⟩

private lemma counterexampleLength_bounds :
    475 / 100 < counterexampleLength ∧ counterexampleLength < 477 / 100 := by
  rw [counterexampleLength_def, sAlpha_counterexample]
  have hpi_lo := Real.pi_gt_d2
  have hpi_hi := Real.pi_lt_d2
  have hnn : 0 ≤ √(9 * Real.pi / 5) := Real.sqrt_nonneg _
  have hsq : √(9 * Real.pi / 5) ^ 2 = 9 * Real.pi / 5 := Real.sq_sqrt (by positivity)
  exact ⟨by nlinarith, by nlinarith⟩

private lemma sub_cube_le_sin {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · exact (Real.sin_gt_sub_cube hpos).le

private lemma integral_sin_divParam_one_lower :
    divParam 0 counterexampleK 1 * (Real.pi / 6 - Real.pi ^ 3 / 336) ≤
      ∫ τ in (0 : ℝ)..divParam 0 counterexampleK 1,
        Real.sin (angle 0 0 counterexampleK τ) := by
  set s₁ := divParam 0 counterexampleK 1
  have hs₁_pos : 0 < s₁ := by linarith [divParam_one_bounds.1]
  have hs₁_sq : s₁ ^ 2 = 2 * Real.pi := by
    rw [show s₁ = 2 * √(Real.pi / 2) by
      dsimp only [s₁]; rw [divParam_def, divAngle_one, sAlpha_counterexample]]
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ Real.pi / 2)
    linear_combination 4 * hsq
  have hpoly : (∫ τ in (0 : ℝ)..s₁, (τ ^ 2 / 4 - τ ^ 6 / 384)) =
      s₁ ^ 3 / 12 - s₁ ^ 7 / 2688 := by
    have hd : ∀ τ ∈ Set.uIcc (0 : ℝ) s₁,
        HasDerivAt (fun t : ℝ ↦ t ^ 3 / 12 - t ^ 7 / 2688) (τ ^ 2 / 4 - τ ^ 6 / 384) τ := by
      intro τ _
      convert (((hasDerivAt_pow 3 τ).div_const 12).sub
        ((hasDerivAt_pow 7 τ).div_const 2688)) using 1
      ring
    have hc : Continuous (fun τ : ℝ ↦ τ ^ 2 / 4 - τ ^ 6 / 384) := by continuity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hc.intervalIntegrable (μ := volume) 0 s₁)]
    ring
  have hmono : (∫ τ in (0 : ℝ)..s₁, (τ ^ 2 / 4 - τ ^ 6 / 384)) ≤
      ∫ τ in (0 : ℝ)..s₁, Real.sin (angle 0 0 counterexampleK τ) := by
    refine intervalIntegral.integral_mono_on hs₁_pos.le
      ((by continuity : Continuous fun τ : ℝ ↦ τ ^ 2 / 4 - τ ^ 6 / 384).intervalIntegrable
        (μ := volume) 0 s₁)
      ((Real.continuous_sin.comp (continuous_angle 0 0 counterexampleK)).intervalIntegrable
        (μ := volume) 0 s₁)
      fun τ _ ↦ ?_
    rw [angle_counterexample]
    have h := sub_cube_le_sin (by positivity : 0 ≤ τ ^ 2 / 4)
    linarith [show (τ ^ 2 / 4) ^ 3 / 6 = τ ^ 6 / 384 by ring]
  have halg : s₁ ^ 3 / 12 - s₁ ^ 7 / 2688 = s₁ * (Real.pi / 6 - Real.pi ^ 3 / 336) := by
    calc s₁ ^ 3 / 12 - s₁ ^ 7 / 2688
        = s₁ * ((s₁ ^ 2) / 12 - (s₁ ^ 2) ^ 3 / 2688) := by ring
      _ = s₁ * (Real.pi / 6 - Real.pi ^ 3 / 336) := by rw [hs₁_sq]; ring
  linarith

private lemma integral_sin_divParam_one_upper :
    (∫ τ in (0 : ℝ)..divParam 0 counterexampleK 1,
      Real.sin (angle 0 0 counterexampleK τ)) ≤
        (divParam 0 counterexampleK 1) ^ 3 / 12 := by
  set s₁ := divParam 0 counterexampleK 1
  have hs₁_pos : 0 < s₁ := by linarith [divParam_one_bounds.1]
  have hpoly : (∫ τ in (0 : ℝ)..s₁, τ ^ 2 / 4) = s₁ ^ 3 / 12 := by
    have hd : ∀ τ ∈ Set.uIcc (0 : ℝ) s₁,
        HasDerivAt (fun t : ℝ ↦ t ^ 3 / 12) (τ ^ 2 / 4) τ := fun τ _ ↦ by
      convert (hasDerivAt_pow 3 τ).div_const 12 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_pow 2).div_const 4).intervalIntegrable (μ := volume) 0 s₁)]
    ring
  rw [← hpoly]
  refine intervalIntegral.integral_mono_on hs₁_pos.le
    ((Real.continuous_sin.comp (continuous_angle 0 0 counterexampleK)).intervalIntegrable
      (μ := volume) 0 s₁)
    (((continuous_pow 2).div_const 4).intervalIntegrable (μ := volume) 0 s₁) fun τ _ ↦ ?_
  rw [angle_counterexample]
  exact Real.sin_le (by positivity)

private lemma integral_cos_divParam_one_lower :
    divParam 0 counterexampleK 1 * (1 - Real.pi ^ 2 / 40) ≤
      ∫ τ in (0 : ℝ)..divParam 0 counterexampleK 1,
        Real.cos (angle 0 0 counterexampleK τ) := by
  set s₁ := divParam 0 counterexampleK 1
  have hs₁_pos : 0 < s₁ := by linarith [divParam_one_bounds.1]
  have hs₁_sq : s₁ ^ 2 = 2 * Real.pi := by
    rw [show s₁ = 2 * √(Real.pi / 2) by
      dsimp only [s₁]; rw [divParam_def, divAngle_one, sAlpha_counterexample]]
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ Real.pi / 2)
    linear_combination 4 * hsq
  have hpoly : (∫ τ in (0 : ℝ)..s₁, (1 - τ ^ 4 / 32)) = s₁ - s₁ ^ 5 / 160 := by
    have hd : ∀ τ ∈ Set.uIcc (0 : ℝ) s₁,
        HasDerivAt (fun t : ℝ ↦ t - t ^ 5 / 160) (1 - τ ^ 4 / 32) τ := fun τ _ ↦ by
      convert (hasDerivAt_id' τ).sub ((hasDerivAt_pow 5 τ).div_const 160) using 1
      ring
    have hc : Continuous (fun τ : ℝ ↦ 1 - τ ^ 4 / 32) := by continuity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hc.intervalIntegrable (μ := volume) 0 s₁)]
    ring
  have hmono : (∫ τ in (0 : ℝ)..s₁, (1 - τ ^ 4 / 32)) ≤
      ∫ τ in (0 : ℝ)..s₁, Real.cos (angle 0 0 counterexampleK τ) := by
    refine intervalIntegral.integral_mono_on hs₁_pos.le
      ((by continuity : Continuous fun τ : ℝ ↦ 1 - τ ^ 4 / 32).intervalIntegrable
        (μ := volume) 0 s₁)
      ((Real.continuous_cos.comp (continuous_angle 0 0 counterexampleK)).intervalIntegrable
        (μ := volume) 0 s₁)
      fun τ _ ↦ ?_
    rw [angle_counterexample]
    have h := Real.one_sub_sq_div_two_le_cos (x := τ ^ 2 / 4)
    linarith [show (τ ^ 2 / 4) ^ 2 / 2 = τ ^ 4 / 32 by ring]
  have halg : s₁ - s₁ ^ 5 / 160 = s₁ * (1 - Real.pi ^ 2 / 40) := by
    calc s₁ - s₁ ^ 5 / 160 = s₁ * (1 - (s₁ ^ 2) ^ 2 / 160) := by ring
      _ = s₁ * (1 - Real.pi ^ 2 / 40) := by rw [hs₁_sq]; ring
  linarith

private lemma integral_cos_weighted_eq (a b : ℝ) :
    (∫ τ in a..b, Real.cos (angle 0 0 counterexampleK τ) * (τ / 2)) =
      Real.sin (angle 0 0 counterexampleK b) - Real.sin (angle 0 0 counterexampleK a) := by
  have hd : ∀ τ ∈ Set.uIcc a b,
      HasDerivAt (fun t ↦ Real.sin (angle 0 0 counterexampleK t))
        (Real.cos (angle 0 0 counterexampleK τ) * (τ / 2)) τ := fun τ _ ↦ by
    convert (Real.hasDerivAt_sin (angle 0 0 counterexampleK τ)).scomp τ
      (hasDerivAt_angle 0 0 counterexampleK τ) using 1
    · rfl
    · rw [curvature_counterexample, smul_eq_mul, mul_comm]
  have hc : Continuous (fun τ ↦ Real.cos (angle 0 0 counterexampleK τ) * (τ / 2)) :=
    (Real.continuous_cos.comp (continuous_angle 0 0 counterexampleK)).mul
      (continuous_id.div_const 2)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc.intervalIntegrable (μ := volume) a b)

private lemma integral_sin_weighted_eq (a b : ℝ) :
    (∫ τ in a..b, Real.sin (angle 0 0 counterexampleK τ) * (τ / 2)) =
      Real.cos (angle 0 0 counterexampleK a) - Real.cos (angle 0 0 counterexampleK b) := by
  have hd : ∀ τ ∈ Set.uIcc a b,
      HasDerivAt (fun t ↦ -Real.cos (angle 0 0 counterexampleK t))
        (Real.sin (angle 0 0 counterexampleK τ) * (τ / 2)) τ := fun τ _ ↦ by
    convert ((Real.hasDerivAt_cos (angle 0 0 counterexampleK τ)).scomp τ
      (hasDerivAt_angle 0 0 counterexampleK τ)).neg using 1
    · rfl
    · rw [curvature_counterexample, smul_eq_mul]; ring
  have hc : Continuous (fun τ ↦ Real.sin (angle 0 0 counterexampleK τ) * (τ / 2)) :=
    (Real.continuous_sin.comp (continuous_angle 0 0 counterexampleK)).mul
      (continuous_id.div_const 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc.intervalIntegrable (μ := volume) a b)]
  ring

private lemma integral_cos_lower_of_nonpos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hcos : ∀ τ ∈ Set.Icc a b, Real.cos (angle 0 0 counterexampleK τ) ≤ 0) :
    (2 / a) * (Real.sin (angle 0 0 counterexampleK b) -
      Real.sin (angle 0 0 counterexampleK a)) ≤
      ∫ τ in a..b, Real.cos (angle 0 0 counterexampleK τ) := by
  have hc_c : Continuous (fun τ ↦ Real.cos (angle 0 0 counterexampleK τ)) :=
    Real.continuous_cos.comp (continuous_angle 0 0 counterexampleK)
  have hc_w : Continuous (fun τ ↦
      (2 / a) * (Real.cos (angle 0 0 counterexampleK τ) * (τ / 2))) :=
    continuous_const.mul (hc_c.mul (continuous_id.div_const 2))
  have hm := intervalIntegral.integral_mono_on hab
    (hc_w.intervalIntegrable (μ := volume) a b)
    (hc_c.intervalIntegrable (μ := volume) a b) fun τ hτ ↦ by
      have hge : 1 ≤ (2 / a) * (τ / 2) := by
        rw [show (2 / a) * (τ / 2) = τ / a by ring, one_le_div ha]; exact hτ.1
      linarith [mul_le_mul_of_nonpos_left hge (hcos τ hτ)]
  rwa [intervalIntegral.integral_const_mul, integral_cos_weighted_eq] at hm

private lemma integral_cos_lower_of_nonneg {a b : ℝ} (hb : 0 < b) (hab : a ≤ b)
    (hcos : ∀ τ ∈ Set.Icc a b, 0 ≤ Real.cos (angle 0 0 counterexampleK τ)) :
    (2 / b) * (Real.sin (angle 0 0 counterexampleK b) -
      Real.sin (angle 0 0 counterexampleK a)) ≤
      ∫ τ in a..b, Real.cos (angle 0 0 counterexampleK τ) := by
  have hc_c : Continuous (fun τ ↦ Real.cos (angle 0 0 counterexampleK τ)) :=
    Real.continuous_cos.comp (continuous_angle 0 0 counterexampleK)
  have hc_w : Continuous (fun τ ↦
      (2 / b) * (Real.cos (angle 0 0 counterexampleK τ) * (τ / 2))) :=
    continuous_const.mul (hc_c.mul (continuous_id.div_const 2))
  have hm := intervalIntegral.integral_mono_on hab
    (hc_w.intervalIntegrable (μ := volume) a b)
    (hc_c.intervalIntegrable (μ := volume) a b) fun τ hτ ↦ by
      have hle : (2 / b) * (τ / 2) ≤ 1 := by
        rw [show (2 / b) * (τ / 2) = τ / b by ring, div_le_one hb]; exact hτ.2
      linarith [mul_le_mul_of_nonneg_left hle (hcos τ hτ)]
  rwa [intervalIntegral.integral_const_mul, integral_cos_weighted_eq] at hm

private lemma integral_sin_upper_of_nonneg {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hsin : ∀ τ ∈ Set.Icc a b, 0 ≤ Real.sin (angle 0 0 counterexampleK τ)) :
    (∫ τ in a..b, Real.sin (angle 0 0 counterexampleK τ)) ≤
      (2 / a) * (Real.cos (angle 0 0 counterexampleK a) -
        Real.cos (angle 0 0 counterexampleK b)) := by
  have hc_s : Continuous (fun τ ↦ Real.sin (angle 0 0 counterexampleK τ)) :=
    Real.continuous_sin.comp (continuous_angle 0 0 counterexampleK)
  have hc_w : Continuous (fun τ ↦
      (2 / a) * (Real.sin (angle 0 0 counterexampleK τ) * (τ / 2))) :=
    continuous_const.mul (hc_s.mul (continuous_id.div_const 2))
  have hm := intervalIntegral.integral_mono_on hab
    (hc_s.intervalIntegrable (μ := volume) a b)
    (hc_w.intervalIntegrable (μ := volume) a b) fun τ hτ ↦ by
      have hge : 1 ≤ (2 / a) * (τ / 2) := by
        rw [show (2 / a) * (τ / 2) = τ / a by ring, one_le_div ha]; exact hτ.1
      linarith [mul_le_mul_of_nonneg_left hge (hsin τ hτ)]
  rwa [intervalIntegral.integral_const_mul, integral_sin_weighted_eq] at hm

private lemma integral_sin_upper_of_nonpos {a b : ℝ} (hb : 0 < b) (hab : a ≤ b)
    (hsin : ∀ τ ∈ Set.Icc a b, Real.sin (angle 0 0 counterexampleK τ) ≤ 0) :
    (∫ τ in a..b, Real.sin (angle 0 0 counterexampleK τ)) ≤
      (2 / b) * (Real.cos (angle 0 0 counterexampleK a) -
        Real.cos (angle 0 0 counterexampleK b)) := by
  have hc_s : Continuous (fun τ ↦ Real.sin (angle 0 0 counterexampleK τ)) :=
    Real.continuous_sin.comp (continuous_angle 0 0 counterexampleK)
  have hc_w : Continuous (fun τ ↦
      (2 / b) * (Real.sin (angle 0 0 counterexampleK τ) * (τ / 2))) :=
    continuous_const.mul (hc_s.mul (continuous_id.div_const 2))
  have hm := intervalIntegral.integral_mono_on hab
    (hc_s.intervalIntegrable (μ := volume) a b)
    (hc_w.intervalIntegrable (μ := volume) a b) fun τ hτ ↦ by
      have hle : (2 / b) * (τ / 2) ≤ 1 := by
        rw [show (2 / b) * (τ / 2) = τ / b by ring, div_le_one hb]; exact hτ.2
      linarith [mul_le_mul_of_nonpos_left hle (hsin τ hτ)]
  rwa [intervalIntegral.integral_const_mul, integral_sin_weighted_eq] at hm

private lemma mono_angle_counterexample {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    angle 0 0 counterexampleK s ≤ angle 0 0 counterexampleK t := by
  rw [angle_counterexample, angle_counterexample]; nlinarith

private lemma angle_divParam_counterexample (i : Fin 5) :
    angle 0 0 counterexampleK (divParam 0 counterexampleK i) = divAngle i := by
  rw [divParam_def]
  refine angle_sAlpha counterexampleK_pos ?_
  rw [divAngle_def]
  exact add_nonneg (sq_nonneg 0)
    (mul_nonneg (mul_nonneg two_pos.le counterexampleK_pos.le)
      (mul_nonneg (Nat.cast_nonneg i) Real.pi_div_two_pos.le))

private lemma integral_cos_divParam_one_two_lower :
    -(2 / divParam 0 counterexampleK 1) ≤
      ∫ τ in divParam 0 counterexampleK 1..divParam 0 counterexampleK 2,
        Real.cos (angle 0 0 counterexampleK τ) := by
  set s₁ := divParam 0 counterexampleK 1
  set s₂ := divParam 0 counterexampleK 2
  have hs₁_pos : 0 < s₁ := by linarith [divParam_one_bounds.1]
  have hs₁₂ : s₁ ≤ s₂ :=
    (strictMono_divParam counterexampleK_pos (by decide : (1 : Fin 5) < 2)).le
  have hm := integral_cos_lower_of_nonpos hs₁_pos hs₁₂ fun τ hτ ↦ by
    refine Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_
    · have h := mono_angle_counterexample hs₁_pos.le hτ.1
      rwa [angle_divParam_counterexample 1, divAngle_one] at h
    · have h := mono_angle_counterexample (hs₁_pos.le.trans hτ.1) hτ.2
      rw [angle_divParam_counterexample 2, divAngle_two] at h
      linarith [Real.pi_pos]
  rw [angle_divParam_counterexample 1, divAngle_one,
    angle_divParam_counterexample 2, divAngle_two,
    Real.sin_pi, Real.sin_pi_div_two] at hm
  linarith [show (2 / s₁) * (0 - 1) = -(2 / s₁) by ring]

/-- At `s = 0`, `sqDistDeriv` is strictly negative (`-233 / 1000 < 0`). -/
theorem counterexample_sqDistDeriv_zero_neg :
    sqDistDeriv 0 0 0 counterexampleK counterexampleQuery 0 < 0 := by
  rw [sqDistDeriv_def, point_zero, angle_zero, unitTan_zero, counterexampleQuery_def,
    zero_sub, vec2_neg, inner_vec2]
  norm_num

/-- At `s_{π/2} = divParam 0 counterexampleK 1`, `sqDistDeriv` is strictly positive. -/
theorem counterexample_sqDistDeriv_halfPi_pos :
    0 < sqDistDeriv 0 0 0 counterexampleK counterexampleQuery (divParam 0 counterexampleK 1) := by
  rw [sqDistDeriv_def, angle_divParam_counterexample 1, divAngle_one, unitTan_def,
    Real.cos_pi_div_two, Real.sin_pi_div_two, ← vec2_eta (point 0 0 0 counterexampleK _),
    counterexampleQuery_def, vec2_sub, inner_vec2]
  simp only [mul_zero, mul_one, zero_add, point_apply_one, PiLp.zero_apply]
  have hsin := integral_sin_divParam_one_lower
  have hs₁ := divParam_one_bounds.1
  have hpi_lo := Real.pi_gt_d2
  have hpi_hi : Real.pi ≤ 315 / 100 := by linarith [Real.pi_lt_d2]
  have hpi_cube : Real.pi ^ 3 ≤ (315 / 100 : ℝ) ^ 3 := by
    have h0 : 0 ≤ Real.pi := Real.pi_pos.le
    gcongr
  have hpoly : (43 / 100 : ℝ) ≤ Real.pi / 6 - Real.pi ^ 3 / 336 := by linarith
  have hprod : (5 / 2 : ℝ) * (43 / 100) ≤
      divParam 0 counterexampleK 1 * (Real.pi / 6 - Real.pi ^ 3 / 336) :=
    mul_le_mul hs₁.le hpoly (by norm_num) (by linarith)
  linarith

/-- At `s_π = divParam 0 counterexampleK 2`, `sqDistDeriv` is strictly negative. -/
theorem counterexample_sqDistDeriv_pi_neg :
    sqDistDeriv 0 0 0 counterexampleK counterexampleQuery (divParam 0 counterexampleK 2) < 0 := by
  set s₁ := divParam 0 counterexampleK 1
  set s₂ := divParam 0 counterexampleK 2
  rw [sqDistDeriv_def, angle_divParam_counterexample 2, divAngle_two, unitTan_def,
    Real.cos_pi, Real.sin_pi, ← vec2_eta (point 0 0 0 counterexampleK s₂),
    counterexampleQuery_def, vec2_sub, inner_vec2]
  simp only [mul_neg, mul_one, mul_zero, add_zero, point_apply_zero, PiLp.zero_apply, zero_add]
  have hs₁_lo := divParam_one_bounds.1
  have hcos_cont : Continuous (fun τ ↦ Real.cos (angle 0 0 counterexampleK τ)) :=
    Real.continuous_cos.comp (continuous_angle 0 0 counterexampleK)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hcos_cont.intervalIntegrable (μ := volume) 0 s₁)
    (hcos_cont.intervalIntegrable (μ := volume) s₁ s₂)).symm
  have hpart1 := integral_cos_divParam_one_lower
  have hpart2 : -(2 / s₁) ≤ ∫ τ in s₁..s₂, Real.cos (angle 0 0 counterexampleK τ) :=
    integral_cos_divParam_one_two_lower
  have hinv : 2 / s₁ ≤ 2 / (5 / 2 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs₁_lo.le
  have hpi_sq : Real.pi ^ 2 ≤ (315 / 100 : ℝ) ^ 2 := by
    have h0 : 0 ≤ Real.pi := Real.pi_pos.le
    have hhi : Real.pi ≤ 315 / 100 := by linarith [Real.pi_lt_d2]
    gcongr
  have hprod : (5 / 2 : ℝ) * (1 - (315 / 100 : ℝ) ^ 2 / 40) ≤ s₁ * (1 - Real.pi ^ 2 / 40) :=
    mul_le_mul hs₁_lo.le (by linarith) (by norm_num) (by linarith)
  linarith

/-- At `L = counterexampleLength` (`s_{9π/5}`), `sqDistDeriv` is strictly positive. -/
theorem counterexample_sqDistDeriv_end_pos :
    0 < sqDistDeriv 0 0 0 counterexampleK counterexampleQuery counterexampleLength := by
  set s₁ := divParam 0 counterexampleK 1
  set s₂ := divParam 0 counterexampleK 2
  set s₃ := divParam 0 counterexampleK 3
  set L := counterexampleLength
  have hs₁_lo := divParam_one_bounds.1
  have hs₁_hi := divParam_one_bounds.2
  have hs₂_lo := divParam_two_bounds.1
  have hL_lo := counterexampleLength_bounds.1
  have hL_hi := counterexampleLength_bounds.2
  have hs₁_pos : 0 < s₁ := by linarith
  have hs₂_pos : 0 < s₂ := by linarith
  have hL_pos : 0 < L := by linarith
  have hs₁₂ : s₁ ≤ s₂ :=
    (strictMono_divParam counterexampleK_pos (by decide : (1 : Fin 5) < 2)).le
  have hs₂₃ : s₂ ≤ s₃ :=
    (strictMono_divParam counterexampleK_pos (by decide : (2 : Fin 5) < 3)).le
  have hs₃L : s₃ ≤ L := by
    dsimp only [s₃, L]
    rw [divParam_def, divAngle_three, counterexampleLength_def]
    exact (strictMonoOn_sAlpha counterexampleK_pos
      (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity))
      (by linarith [Real.pi_pos])).le
  have hcos_cont : Continuous (fun τ ↦ Real.cos (angle 0 0 counterexampleK τ)) :=
    Real.continuous_cos.comp (continuous_angle 0 0 counterexampleK)
  have hsin_cont : Continuous (fun τ ↦ Real.sin (angle 0 0 counterexampleK τ)) :=
    Real.continuous_sin.comp (continuous_angle 0 0 counterexampleK)
  have hsin_3pi2 : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
  have hcos_9pi5 : Real.cos (9 * Real.pi / 5) = Real.cos (Real.pi / 5) := by
    rw [show 9 * Real.pi / 5 = 2 * Real.pi - Real.pi / 5 by ring, Real.cos_two_pi_sub]
  have hsin_9pi5 : Real.sin (9 * Real.pi / 5) = -Real.sin (Real.pi / 5) := by
    rw [show 9 * Real.pi / 5 = 2 * Real.pi - Real.pi / 5 by ring, Real.sin_two_pi_sub]
  have hx1 : s₁ * (1 - Real.pi ^ 2 / 40) ≤
      ∫ τ in (0 : ℝ)..s₁, Real.cos (angle 0 0 counterexampleK τ) :=
    integral_cos_divParam_one_lower
  have hx2 : -(2 / s₁) ≤ ∫ τ in s₁..s₂, Real.cos (angle 0 0 counterexampleK τ) :=
    integral_cos_divParam_one_two_lower
  have hx3 : -(2 / s₂) ≤ ∫ τ in s₂..s₃, Real.cos (angle 0 0 counterexampleK τ) := by
    have hm := integral_cos_lower_of_nonpos hs₂_pos hs₂₃ fun τ hτ ↦ by
      refine Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_
      · have h := mono_angle_counterexample hs₂_pos.le hτ.1
        rw [angle_divParam_counterexample 2, divAngle_two] at h
        linarith [Real.pi_pos]
      · have h := mono_angle_counterexample (hs₂_pos.le.trans hτ.1) hτ.2
        rw [angle_divParam_counterexample 3, divAngle_three] at h
        linarith [Real.pi_pos]
    rw [angle_divParam_counterexample 2, divAngle_two,
      angle_divParam_counterexample 3, divAngle_three,
      Real.sin_pi, hsin_3pi2] at hm
    linarith [show (2 / s₂) * (-1 - 0) = -(2 / s₂) by ring]
  have hx4 : (2 / L) * (1 - Real.sin (Real.pi / 5)) ≤
      ∫ τ in s₃..L, Real.cos (angle 0 0 counterexampleK τ) := by
    have hs₃_pos : 0 < s₃ := hs₂_pos.trans_le hs₂₃
    have hm := integral_cos_lower_of_nonneg hL_pos hs₃L fun τ hτ ↦ by
      have hlo := mono_angle_counterexample hs₃_pos.le hτ.1
      have hhi := mono_angle_counterexample (hs₃_pos.le.trans hτ.1) hτ.2
      rw [angle_divParam_counterexample 3, divAngle_three] at hlo
      rw [angle_counterexampleLength] at hhi
      rw [← Real.cos_two_pi_sub]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [angle_divParam_counterexample 3, divAngle_three, angle_counterexampleLength,
      hsin_9pi5, hsin_3pi2] at hm
    linarith [show (2 / L) * (-Real.sin (Real.pi / 5) - -1) =
      (2 / L) * (1 - Real.sin (Real.pi / 5)) by ring]
  have hx_split : point 0 0 0 counterexampleK L 0 =
      (∫ τ in (0 : ℝ)..s₁, Real.cos (angle 0 0 counterexampleK τ)) +
      (∫ τ in s₁..s₂, Real.cos (angle 0 0 counterexampleK τ)) +
      (∫ τ in s₂..s₃, Real.cos (angle 0 0 counterexampleK τ)) +
      (∫ τ in s₃..L, Real.cos (angle 0 0 counterexampleK τ)) := by
    rw [point_apply_zero, PiLp.zero_apply, zero_add]
    have h02 := (intervalIntegral.integral_add_adjacent_intervals
      (hcos_cont.intervalIntegrable (μ := volume) 0 s₁)
      (hcos_cont.intervalIntegrable (μ := volume) s₁ s₂)).symm
    have h03 := (intervalIntegral.integral_add_adjacent_intervals
      (hcos_cont.intervalIntegrable (μ := volume) 0 s₂)
      (hcos_cont.intervalIntegrable (μ := volume) s₂ s₃)).symm
    have h0L := (intervalIntegral.integral_add_adjacent_intervals
      (hcos_cont.intervalIntegrable (μ := volume) 0 s₃)
      (hcos_cont.intervalIntegrable (μ := volume) s₃ L)).symm
    linarith
  have hy1 : (∫ τ in (0 : ℝ)..s₁, Real.sin (angle 0 0 counterexampleK τ)) ≤ s₁ ^ 3 / 12 :=
    integral_sin_divParam_one_upper
  have hy2 : (∫ τ in s₁..s₂, Real.sin (angle 0 0 counterexampleK τ)) ≤ 2 / s₁ := by
    have hm := integral_sin_upper_of_nonneg hs₁_pos hs₁₂ fun τ hτ ↦ by
      refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_
      · have h := mono_angle_counterexample hs₁_pos.le hτ.1
        rw [angle_divParam_counterexample 1, divAngle_one] at h
        linarith [Real.pi_pos]
      · have h := mono_angle_counterexample (hs₁_pos.le.trans hτ.1) hτ.2
        rwa [angle_divParam_counterexample 2, divAngle_two] at h
    rw [angle_divParam_counterexample 1, divAngle_one,
      angle_divParam_counterexample 2, divAngle_two,
      Real.cos_pi_div_two, Real.cos_pi] at hm
    linarith [show (2 / s₁) * (0 - -1) = 2 / s₁ by ring]
  have hy3 : (∫ τ in s₂..L, Real.sin (angle 0 0 counterexampleK τ)) ≤
      -((2 / L) * (1 + Real.cos (Real.pi / 5))) := by
    have hm := integral_sin_upper_of_nonpos hL_pos (hs₂₃.trans hs₃L) fun τ hτ ↦ by
      have hlo := mono_angle_counterexample hs₂_pos.le hτ.1
      have hhi := mono_angle_counterexample (hs₂_pos.le.trans hτ.1) hτ.2
      rw [angle_divParam_counterexample 2, divAngle_two] at hlo
      rw [angle_counterexampleLength] at hhi
      have hsub : 0 ≤ Real.sin (angle 0 0 counterexampleK τ - Real.pi) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
      rw [Real.sin_sub_pi] at hsub
      linarith
    rw [angle_divParam_counterexample 2, divAngle_two, angle_counterexampleLength,
      Real.cos_pi, hcos_9pi5] at hm
    linarith [show (2 / L) * (-1 - Real.cos (Real.pi / 5)) =
      -((2 / L) * (1 + Real.cos (Real.pi / 5))) by ring]
  have hy_split : point 0 0 0 counterexampleK L 1 =
      (∫ τ in (0 : ℝ)..s₁, Real.sin (angle 0 0 counterexampleK τ)) +
      (∫ τ in s₁..s₂, Real.sin (angle 0 0 counterexampleK τ)) +
      (∫ τ in s₂..L, Real.sin (angle 0 0 counterexampleK τ)) := by
    rw [point_apply_one, PiLp.zero_apply, zero_add]
    have h02 := (intervalIntegral.integral_add_adjacent_intervals
      (hsin_cont.intervalIntegrable (μ := volume) 0 s₁)
      (hsin_cont.intervalIntegrable (μ := volume) s₁ s₂)).symm
    have h0L := (intervalIntegral.integral_add_adjacent_intervals
      (hsin_cont.intervalIntegrable (μ := volume) 0 s₂)
      (hsin_cont.intervalIntegrable (μ := volume) s₂ L)).symm
    linarith
  have hpi_hi : Real.pi ≤ 315 / 100 := by linarith [Real.pi_lt_d2]
  have hpi_sq : Real.pi ^ 2 ≤ (315 / 100 : ℝ) ^ 2 := by
    have h0 : 0 ≤ Real.pi := Real.pi_pos.le
    gcongr
  have hs5_pos : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hs5_hi : Real.sin (Real.pi / 5) ≤ 63 / 100 :=
    (Real.sin_le (by positivity)).trans (by linarith)
  have hc5_lo : 80 / 100 ≤ Real.cos (Real.pi / 5) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := Real.pi / 5)
    have hsq5 : (Real.pi / 5) ^ 2 = Real.pi ^ 2 / 25 := by ring
    linarith
  have h_inv_s₁ : 2 / s₁ ≤ 2 / (5 / 2 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs₁_lo.le
  have h_inv_s₂ : 2 / s₂ ≤ 2 / (354 / 100 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs₂_lo.le
  have h_inv_L : 2 / (477 / 100 : ℝ) ≤ 2 / L :=
    div_le_div_of_nonneg_left (by norm_num) hL_pos hL_hi.le
  have hx_num : (67 / 100 : ℝ) ≤ point 0 0 0 counterexampleK L 0 := by
    have hx1_num : (5 / 2 : ℝ) * (1 - (315 / 100 : ℝ) ^ 2 / 40) ≤
        s₁ * (1 - Real.pi ^ 2 / 40) :=
      mul_le_mul hs₁_lo.le (by linarith) (by norm_num) (by linarith)
    have hx4_num : (2 / (477 / 100 : ℝ)) * (1 - 63 / 100) ≤
        (2 / L) * (1 - Real.sin (Real.pi / 5)) :=
      mul_le_mul h_inv_L (by linarith) (by norm_num) (by positivity)
    linarith
  have hy_num : point 0 0 0 counterexampleK L 1 ≤ 137 / 100 := by
    have hy1_num : s₁ ^ 3 / 12 ≤ (251 / 100 : ℝ) ^ 3 / 12 := by
      have hs₁_nn : 0 ≤ s₁ := hs₁_pos.le
      have hle : s₁ ≤ 251 / 100 := hs₁_hi.le
      gcongr
    have hy3_num : (2 / (477 / 100 : ℝ)) * (1 + 80 / 100) ≤
        (2 / L) * (1 + Real.cos (Real.pi / 5)) :=
      mul_le_mul h_inv_L (by linarith) (by norm_num) (by positivity)
    linarith
  rw [sqDistDeriv_def, angle_counterexampleLength, unitTan_def, hcos_9pi5, hsin_9pi5,
    ← vec2_eta (point 0 0 0 counterexampleK L), counterexampleQuery_def, vec2_sub, inner_vec2]
  have hterm1 : (67 / 100 - 233 / 1000) * (80 / 100) ≤
      (point 0 0 0 counterexampleK L 0 - 233 / 1000) * Real.cos (Real.pi / 5) :=
    mul_le_mul (by linarith) hc5_lo (by norm_num) (by linarith)
  have hterm2 : (point 0 0 0 counterexampleK L 1 - 881 / 1000) * Real.sin (Real.pi / 5) ≤
      (137 / 100 - 881 / 1000) * (63 / 100) := by
    have hstep : (point 0 0 0 counterexampleK L 1 - 881 / 1000) * Real.sin (Real.pi / 5) ≤
        (137 / 100 - 881 / 1000) * Real.sin (Real.pi / 5) :=
      mul_le_mul_of_nonneg_right (by linarith) hs5_pos.le
    exact hstep.trans (mul_le_mul_of_nonneg_left hs5_hi (by norm_num))
  linarith

/-! ### 3. Three Interior Stationary Points (`min`--`max`--`min`) and Sharpness -/

private lemma exists_Ioo_isLocalMinOn_of_deriv_sign {f f' : ℝ → ℝ} (S : Set ℝ) {a b : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hab : a < b) (hfa : f' a < 0) (hfb : 0 < f' b) :
    ∃ s ∈ Set.Ioo a b, IsLocalMinOn f S s := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hf x).continuousAt
  obtain ⟨s, hsI, hsmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab.le)
    hc.continuousOn
  have hsa : s ≠ a := by
    intro hsa_eq; rw [hsa_eq] at hsmin
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp ((hf a).tendsto_slope.eventually (Iio_mem_nhds hfa)))
    set r := min (δ / 2) ((b - a) / 2)
    have hr : 0 < r := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))
    have hr_δ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hr_ba : r < b - a := (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hab))
    have hsl : slope f a (a + r) < 0 :=
      hball (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hr]; exact hr_δ)
        (Set.mem_compl_singleton_iff.mpr (by linarith))
    rw [slope_def_field, add_sub_cancel_left, div_neg_iff] at hsl
    have hle : f a ≤ f (a + r) := hsmin ⟨by linarith, by linarith⟩
    rcases hsl with ⟨_, hbad⟩ | ⟨hbad, _⟩ <;> linarith
  have hsb : s ≠ b := by
    intro hsb_eq; rw [hsb_eq] at hsmin
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp ((hf b).tendsto_slope.eventually (Ioi_mem_nhds hfb)))
    set r := min (δ / 2) ((b - a) / 2)
    have hr : 0 < r := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))
    have hr_δ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hr_ba : r < b - a := (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hab))
    have hsl : 0 < slope f b (b - r) :=
      hball (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hr]; exact hr_δ)
        (Set.mem_compl_singleton_iff.mpr (by linarith))
    rw [slope_def_field, sub_sub_cancel_left, div_pos_iff] at hsl
    have hle : f b ≤ f (b - r) := hsmin ⟨by linarith, by linarith⟩
    rcases hsl with ⟨_, hbad⟩ | ⟨hbad, _⟩ <;> linarith
  have hs_oo : s ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne hsI.1 hsa.symm, lt_of_le_of_ne hsI.2 hsb⟩
  refine ⟨s, hs_oo, ?_⟩
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
  filter_upwards [isOpen_Ioo.mem_nhds hs_oo] with t ht _
  exact hsmin (Set.Ioo_subset_Icc_self ht)

private lemma exists_Ioo_isLocalMaxOn_of_deriv_sign {f f' : ℝ → ℝ} (S : Set ℝ) {a b : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hab : a < b) (hfa : 0 < f' a) (hfb : f' b < 0) :
    ∃ s ∈ Set.Ioo a b, IsLocalMaxOn f S s := by
  obtain ⟨s, hs, hmin⟩ := exists_Ioo_isLocalMinOn_of_deriv_sign S
    (fun x ↦ (hf x).neg) hab (neg_neg_of_pos hfa) (neg_pos.mpr hfb)
  refine ⟨s, hs, ?_⟩
  rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin
  filter_upwards [hmin] with t ht htI
  exact neg_le_neg_iff.mp (ht htI)

private lemma isStrictLocalMinOn_of_secondDeriv_pos {f f' : ℝ → ℝ} {S : Set ℝ} {f''s s : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : HasDerivAt f' f''s s)
    (hsS : s ∈ S) (hs₁ : f' s = 0) (hs₂ : 0 < f''s) :
    Optimization.IsStrictLocalMinOn f S s := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hf x).continuousAt
  have hpos : ∀ᶠ t in 𝓝 s, t ≠ s → 0 < slope f' s t :=
    eventually_nhdsWithin_iff.mp (hf'.tendsto_slope.eventually (Ioi_mem_nhds hs₂))
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp hpos
  rw [Optimization.isStrictLocalMinOn_iff]
  refine ⟨hsS, Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun t ht _ hts ↦ ?_⟩⟩
  rcases lt_or_gt_of_ne hts with hlt | hgt
  · have hsa := strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc t s) hc.continuousOn
      (fun x _ ↦ (hf x).hasDerivWithinAt) fun x hx ↦ by
        rw [interior_Icc] at hx
        have hx_dist : dist x s < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)]
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)] at ht
          linarith [hx.1]
        have hsl := hδ_prop hx_dist hx.2.ne
        rw [slope_def_field, hs₁, sub_zero, div_pos_iff] at hsl
        rcases hsl with ⟨_, hbad⟩ | ⟨hneg, _⟩
        · linarith [hx.2]
        · exact hneg
    exact hsa ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  · have hsm := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc s t) hc.continuousOn
      (fun x _ ↦ (hf x).hasDerivWithinAt) fun x hx ↦ by
        rw [interior_Icc] at hx
        have hx_dist : dist x s < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)] at ht
          linarith [hx.2]
        have hsl := hδ_prop hx_dist hx.1.ne'
        rw [slope_def_field, hs₁, sub_zero, div_pos_iff] at hsl
        rcases hsl with ⟨hpos', _⟩ | ⟨_, hbad⟩
        · exact hpos'
        · linarith [hx.1]
    exact hsm ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt

private lemma isStrictLocalMaxOn_of_secondDeriv_neg {f f' : ℝ → ℝ} {S : Set ℝ} {f''s s : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : HasDerivAt f' f''s s)
    (hsS : s ∈ S) (hs₁ : f' s = 0) (hs₂ : f''s < 0) :
    IsStrictLocalMaxOn f S s := by
  rw [isStrictLocalMaxOn_def]
  exact isStrictLocalMinOn_of_secondDeriv_pos (fun x ↦ (hf x).neg) hf'.neg hsS
    (by simp [hs₁]) (neg_pos.mpr hs₂)

/-- Concrete three-stationary-point counterexample: on `[0, counterexampleLength]`, the squared
distance from `counterexampleQuery` to the normalized clothoid with `k₀ = 0` and
`k = counterexampleK` admits three interior stationary points `0 < s₁ < s₂ < s₃ < L` that are, in
order, a strict local minimum, a strict local maximum, and a strict local minimum. -/
theorem counterexample_exists_min_max_min :
    ∃ s₁ s₂ s₃ : ℝ,
      0 < s₁ ∧ s₁ < s₂ ∧ s₂ < s₃ ∧ s₃ < counterexampleLength ∧
      s₁ ∈ stationarySet 0 0 0 counterexampleK counterexampleQuery counterexampleLength ∧
      s₂ ∈ stationarySet 0 0 0 counterexampleK counterexampleQuery counterexampleLength ∧
      s₃ ∈ stationarySet 0 0 0 counterexampleK counterexampleQuery counterexampleLength ∧
      Optimization.IsStrictLocalMinOn (sqDist 0 0 0 counterexampleK counterexampleQuery)
        (Set.Icc 0 counterexampleLength) s₁ ∧
      IsStrictLocalMaxOn (sqDist 0 0 0 counterexampleK counterexampleQuery)
        (Set.Icc 0 counterexampleLength) s₂ ∧
      Optimization.IsStrictLocalMinOn (sqDist 0 0 0 counterexampleK counterexampleQuery)
        (Set.Icc 0 counterexampleLength) s₃ := by
  set g₁ := divParam 0 counterexampleK 1
  set g₂ := divParam 0 counterexampleK 2
  set L := counterexampleLength
  have hg₁_pos : 0 < g₁ := by linarith [divParam_one_bounds.1]
  have hg₁₂ : g₁ < g₂ := strictMono_divParam counterexampleK_pos (by decide : (1 : Fin 5) < 2)
  have hg₂L : g₂ < L := by
    dsimp only [g₂, L]
    rw [divParam_def, divAngle_two, counterexampleLength_def]
    exact strictMonoOn_sAlpha counterexampleK_pos
      (Set.mem_Ici.mpr Real.pi_pos.le) (Set.mem_Ici.mpr (by positivity))
      (by linarith [Real.pi_pos])
  obtain ⟨s₁, hs₁_oo, hmin₁⟩ := exists_Ioo_isLocalMinOn_of_deriv_sign (Set.Icc 0 L)
    (hasDerivAt_sqDist 0 0 0 counterexampleK counterexampleQuery) hg₁_pos
    counterexample_sqDistDeriv_zero_neg counterexample_sqDistDeriv_halfPi_pos
  obtain ⟨s₂, hs₂_oo, hmax₂⟩ := exists_Ioo_isLocalMaxOn_of_deriv_sign (Set.Icc 0 L)
    (hasDerivAt_sqDist 0 0 0 counterexampleK counterexampleQuery) hg₁₂
    counterexample_sqDistDeriv_halfPi_pos counterexample_sqDistDeriv_pi_neg
  obtain ⟨s₃, hs₃_oo, hmin₃⟩ := exists_Ioo_isLocalMinOn_of_deriv_sign (Set.Icc 0 L)
    (hasDerivAt_sqDist 0 0 0 counterexampleK counterexampleQuery) hg₂L
    counterexample_sqDistDeriv_pi_neg counterexample_sqDistDeriv_end_pos
  have hs₁_int : s₁ ∈ Set.Ioo 0 L := ⟨hs₁_oo.1, hs₁_oo.2.trans (hg₁₂.trans hg₂L)⟩
  have hs₂_int : s₂ ∈ Set.Ioo 0 L := ⟨hg₁_pos.trans hs₂_oo.1, hs₂_oo.2.trans hg₂L⟩
  have hs₃_int : s₃ ∈ Set.Ioo 0 L := ⟨(hg₁_pos.trans hg₁₂).trans hs₃_oo.1, hs₃_oo.2⟩
  have hd₁ := sqDistDeriv_eq_zero_of_isLocalMinOn hs₁_int hmin₁
  have hd₂ := sqDistDeriv_eq_zero_of_isLocalMaxOn hs₂_int hmax₂
  have hd₃ := sqDistDeriv_eq_zero_of_isLocalMinOn hs₃_int hmin₃
  have hdd₁ := sqDistSecondDeriv_pos_of_isLocalMinOn counterexampleK_ne_zero hs₁_int hmin₁
  have hdd₂ := sqDistSecondDeriv_neg_of_isLocalMaxOn counterexampleK_ne_zero hs₂_int hmax₂
  have hdd₃ := sqDistSecondDeriv_pos_of_isLocalMinOn counterexampleK_ne_zero hs₃_int hmin₃
  refine ⟨s₁, s₂, s₃, hs₁_oo.1, hs₁_oo.2.trans hs₂_oo.1, hs₂_oo.2.trans hs₃_oo.1, hs₃_oo.2,
    mem_stationarySet_iff.mpr ⟨Set.Ioo_subset_Icc_self hs₁_int, hd₁⟩,
    mem_stationarySet_iff.mpr ⟨Set.Ioo_subset_Icc_self hs₂_int, hd₂⟩,
    mem_stationarySet_iff.mpr ⟨Set.Ioo_subset_Icc_self hs₃_int, hd₃⟩,
    isStrictLocalMinOn_of_secondDeriv_pos
      (hasDerivAt_sqDist 0 0 0 counterexampleK counterexampleQuery)
      (hasDerivAt_sqDistDeriv 0 0 0 counterexampleK counterexampleQuery s₁)
      (Set.Ioo_subset_Icc_self hs₁_int) hd₁ hdd₁,
    isStrictLocalMaxOn_of_secondDeriv_neg
      (hasDerivAt_sqDist 0 0 0 counterexampleK counterexampleQuery)
      (hasDerivAt_sqDistDeriv 0 0 0 counterexampleK counterexampleQuery s₂)
      (Set.Ioo_subset_Icc_self hs₂_int) hd₂ hdd₂,
    isStrictLocalMinOn_of_secondDeriv_pos
      (hasDerivAt_sqDist 0 0 0 counterexampleK counterexampleQuery)
      (hasDerivAt_sqDistDeriv 0 0 0 counterexampleK counterexampleQuery s₃)
      (Set.Ioo_subset_Icc_self hs₃_int) hd₃ hdd₃⟩

/-- The counterexample configuration achieves at least `3` stationary points on
`[0, counterexampleLength]`. -/
theorem counterexample_three_le_stationarySet_ncard :
    3 ≤ (stationarySet 0 0 0 counterexampleK counterexampleQuery counterexampleLength).ncard := by
  obtain ⟨s₁, s₂, s₃, _, hs₁₂, hs₂₃, _, hmem₁, hmem₂, hmem₃, _, _, _⟩ :=
    counterexample_exists_min_max_min
  have hsub : ({s₁, s₂, s₃} : Set ℝ) ⊆
      stationarySet 0 0 0 counterexampleK counterexampleQuery counterexampleLength := by
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact hmem₁
    · exact hmem₂
    · exact hmem₃
  have hcard : ({s₁, s₂, s₃} : Set ℝ).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hs₁₂.ne, (hs₁₂.trans hs₂₃).ne]),
      Set.ncard_insert_of_notMem (by simp [hs₂₃.ne]), Set.ncard_singleton]
  rw [← hcard]
  exact Set.ncard_le_ncard hsub
    (finite_stationarySet 0 counterexampleQuery 0 0 counterexampleK
      counterexampleLength counterexampleK_ne_zero)

/-- Extending the counterexample segment to `sTwoPi 0 counterexampleK` preserves the lower bound
`3 ≤ (stationarySet ... (sTwoPi 0 counterexampleK)).ncard`, witnessing sharpness of the global
three-stationary-point bound. -/
theorem counterexample_three_le_stationarySet_sTwoPi_ncard :
    3 ≤ (stationarySet 0 0 0 counterexampleK counterexampleQuery
      (sTwoPi 0 counterexampleK)).ncard :=
  counterexample_three_le_stationarySet_ncard.trans
    (stationarySet_ncard_le_sTwoPi counterexampleQuery le_rfl counterexampleK_pos
      counterexampleLength_pos.le angle_counterexampleLength_lt_two_pi.le)

end Papers.arxiv_2609_10179
