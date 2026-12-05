/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiming Ou, Xiao Wang, "Revisiting AdaGrad
   in Stochastic Convex Optimization: Last Iterates, High Probability, and Lower Bounds",
   arXiv:2609.32729, https://arxiv.org/abs/2609.32729. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2609_32729.Setup

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Analytical and Martingale Setup for the Logarithmic Average-Error Lower Bound

Analytical building blocks for Section 2.4 (`thm:log-lb`, `rem:sgd-consequence`) and
Appendix `app:log-lb` of arXiv:2609.32729:

1. **Smooth hinge objective (`logLowerObj`, `logLowerObjDeriv`)**: piecewise quadratic-linear
   objective `0` on `(-∞, 0]`, `L x² / 2` on `(0, a / L)`, and `a x - a² / (2 L)` on `[a / L, ∞)`,
   together with its canonical lift to `EuclideanSpace ℝ (Fin 1)`, convexity, `L`-smoothness,
   global minimality at `0`, and hinge lower bound `a * max (x - a / L) 0 ≤ logLowerObj L a x`.
2. **Deterministic weights and harmonic/root estimates (`logLowerWeight`, `logLowerWeightSqSum`)**:
   inverse-square-root sum bound `∑ s ∈ Ico 1 T, s ^ (-(1/2 : ℝ)) ≤ 2 √T` (`eq:log-drift`) and
   harmonic variance bounds `(η² / 16) log T ≤ W_T ≤ η² (1 + log T)` (`eq:log-harmonic`).
3. **Bounded martingale difference fourth-moment and positive-part fluctuation bounds**:
   inductive fourth-moment bound `𝔼[(∑ s < N, X_s)⁴] ≤ 81 W²` (`eq:log-fourth`), Cauchy–Schwarz
   `L¹`–`L²`–`L⁴` comparison, and expected positive-part lower bound
   `𝔼[(Y_T)_+] ≥ (√3 / 192) η √(log T)` (`eq:log-positive`).

## Main declarations

* `Papers.arxiv_2609_32729.logLowerObj`, `Papers.arxiv_2609_32729.logLowerObjDeriv`,
  `Papers.arxiv_2609_32729.logLowerObjFinOne`,
  `Papers.arxiv_2609_32729.logLowerObjGradFinOne`: smooth hinge objective and gradient on `ℝ`
  and `EuclideanSpace ℝ (Fin 1)`.
* `Papers.arxiv_2609_32729.convexOn_logLowerObj`,
  `Papers.arxiv_2609_32729.hasLipschitzGrad_logLowerObj`,
  `Papers.arxiv_2609_32729.isMinOn_logLowerObj_zero`,
  `Papers.arxiv_2609_32729.logLowerObj_ge_mul_max_sub`: regularity and hinge bounds.
* `Papers.arxiv_2609_32729.sum_Ico_rpow_neg_half_le`,
  `Papers.arxiv_2609_32729.logLowerWeight`, `Papers.arxiv_2609_32729.logLowerWeightSqSum`,
  `Papers.arxiv_2609_32729.logLowerWeight_drift_sum_le`,
  `Papers.arxiv_2609_32729.logLowerWeightSqSum_le`,
  `Papers.arxiv_2609_32729.exists_logLowerWeightSqSum_ge`: drift and harmonic weight bounds.
* `Papers.arxiv_2609_32729.logLowerConst`: universal constant `k = √3 / 192`.
* `Papers.arxiv_2609_32729.integral_martingaleSum_pow_four_le`,
  `Papers.arxiv_2609_32729.integral_max_zero_ge_of_fourth_moment`,
  `Papers.arxiv_2609_32729.integral_martingaleSum_max_zero_ge`: positive-part fluctuation
  lower bound for bounded martingale difference sums.

## Source correspondence

* `appendix-new.tex` Section `\label{app:log-lb}`:
  - Objective: `logLowerObj`, `logLowerObjDeriv`,
    `convexOn_logLowerObj`, `hasLipschitzGrad_logLowerObj`, `isMinOn_logLowerObj_zero`,
    `logLowerObj_ge_mul_max_sub`.
  - Weights and drift:
    `logLowerWeight`, `sum_Ico_rpow_neg_half_le`, `logLowerWeight_drift_sum_le`.
  - Harmonic bounds: `logLowerWeightSqSum`,
    `logLowerWeightSqSum_le`, `exists_logLowerWeightSqSum_ge`.
  - Fourth moment and positive fluctuation: `logLowerConst`, `integral_martingaleSum_pow_four_le`,
    `integral_max_zero_ge_of_fourth_moment`, `integral_martingaleSum_max_zero_ge`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2609_32729

/-! ### Smooth hinge objective on `ℝ` and `EuclideanSpace ℝ (Fin 1)` -/

section SmoothHingeObjective

/-- Smooth hinge objective `f_T(x)`: `0` for `x ≤ 0`, `L * x ^ 2 / 2` for `0 < x < a / L`, and
`a * x - a ^ 2 / (2 * L)` for `x ≥ a / L`. -/
def logLowerObj (L a x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x < a / L then L * x ^ 2 / 2 else a * x - a ^ 2 / (2 * L)

/-- Derivative `f_T'(x)` of `logLowerObj L a`: `0` for `x ≤ 0`, `L * x` for `0 < x < a / L`, and
`a` for `x ≥ a / L`. -/
def logLowerObjDeriv (L a x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x < a / L then L * x else a

/-- Definitional expansion of `logLowerObj`. -/
theorem logLowerObj_def (L a x : ℝ) :
    logLowerObj L a x =
      if x ≤ 0 then 0 else if x < a / L then L * x ^ 2 / 2 else a * x - a ^ 2 / (2 * L) :=
  rfl

/-- Definitional expansion of `logLowerObjDeriv`. -/
theorem logLowerObjDeriv_def (L a x : ℝ) :
    logLowerObjDeriv L a x = if x ≤ 0 then 0 else if x < a / L then L * x else a :=
  rfl

@[simp, grind =]
theorem logLowerObj_zero (L a : ℝ) : logLowerObj L a 0 = 0 := by
  simp [logLowerObj_def]

@[simp, grind =]
theorem logLowerObjDeriv_zero (L a : ℝ) : logLowerObjDeriv L a 0 = 0 := by
  simp [logLowerObjDeriv_def]

theorem logLowerObj_of_nonpos {L a x : ℝ} (hx : x ≤ 0) : logLowerObj L a x = 0 := by
  simp [logLowerObj_def, hx]

theorem logLowerObj_of_lt {L a x : ℝ} (hx0 : 0 < x) (hxa : x < a / L) :
    logLowerObj L a x = L * x ^ 2 / 2 := by
  simp only [logLowerObj_def]
  split_ifs <;> first | rfl | linarith

theorem logLowerObj_of_le {L a x : ℝ} (hx0 : 0 < x) (hax : a / L ≤ x) :
    logLowerObj L a x = a * x - a ^ 2 / (2 * L) := by
  simp only [logLowerObj_def]
  split_ifs <;> first | rfl | linarith

theorem logLowerObjDeriv_of_nonpos {L a x : ℝ} (hx : x ≤ 0) : logLowerObjDeriv L a x = 0 := by
  simp [logLowerObjDeriv_def, hx]

theorem logLowerObjDeriv_of_lt {L a x : ℝ} (hx0 : 0 < x) (hxa : x < a / L) :
    logLowerObjDeriv L a x = L * x := by
  simp only [logLowerObjDeriv_def]
  split_ifs <;> first | rfl | linarith

theorem logLowerObjDeriv_of_le {L a x : ℝ} (hx0 : 0 < x) (hax : a / L ≤ x) :
    logLowerObjDeriv L a x = a := by
  simp only [logLowerObjDeriv_def]
  split_ifs <;> first | rfl | linarith

/-- Clamped form `logLowerObjDeriv L a x = min a (max 0 (L * x))` for `0 < L` and `0 ≤ a`. -/
theorem logLowerObjDeriv_eq_min_max {L a : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (x : ℝ) :
    logLowerObjDeriv L a x = min a (max 0 (L * x)) := by
  rw [logLowerObjDeriv_def]
  split_ifs with hx0 hxa
  · have hLx : L * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hL.le hx0
    rw [max_eq_left hLx, min_eq_right ha]
  · have hLx0 : 0 ≤ L * x := mul_nonneg hL.le (le_of_not_ge hx0)
    have hLxa : L * x ≤ a := by linarith [(lt_div_iff₀ hL).mp hxa]
    rw [max_eq_right hLx0, min_eq_right hLxa]
  · have hLxa : a ≤ L * x := by linarith [(div_le_iff₀ hL).mp (le_of_not_gt hxa)]
    have hLx0 : 0 ≤ L * x := ha.trans hLxa
    rw [max_eq_right hLx0, min_eq_left hLxa]

/-- `logLowerObjDeriv L a x` lies in `[0, a]` whenever `0 < L` and `0 ≤ a`. -/
theorem logLowerObjDeriv_mem_Icc {L a : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (x : ℝ) :
    logLowerObjDeriv L a x ∈ Set.Icc 0 a := by
  rw [logLowerObjDeriv_eq_min_max hL ha]
  exact ⟨le_min ha (le_max_left _ _), min_le_left _ _⟩

/-- Nonnegativity of `logLowerObj L a` whenever `0 < L` and `0 ≤ a`. -/
theorem logLowerObj_nonneg {L a : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (x : ℝ) :
    0 ≤ logLowerObj L a x := by
  rw [logLowerObj_def]
  split_ifs with hx0 hxa
  · exact le_rfl
  · positivity
  · have hax : a / L ≤ x := le_of_not_gt hxa
    have hLxa : a ≤ L * x := by linarith [(div_le_iff₀ hL).mp hax]
    have hmul : a * a ≤ a * (L * x) := mul_le_mul_of_nonneg_left hLxa ha
    have hdiv : a ^ 2 / (2 * L) ≤ a * x := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith

/-- `0` is a global minimizer of `logLowerObj L a` whenever `0 < L` and `0 ≤ a`. -/
theorem isMinOn_logLowerObj_zero {L a : ℝ} (hL : 0 < L) (ha : 0 ≤ a) :
    IsMinOn (logLowerObj L a) Set.univ 0 := fun x _ ↦ by
  rw [logLowerObj_zero]
  exact logLowerObj_nonneg hL ha x

/-- Linear growth bound `logLowerObj L a x ≤ a * |x| + a ^ 2 / (2 * L)` for `0 < L`, `0 ≤ a`. -/
theorem logLowerObj_le {L a : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (x : ℝ) :
    logLowerObj L a x ≤ a * |x| + a ^ 2 / (2 * L) := by
  rw [logLowerObj_def]
  split_ifs with hx0 hxa
  · positivity
  · have hpos : 0 < x := lt_of_not_ge hx0
    have hLx : L * x ≤ a := by linarith [(lt_div_iff₀ hL).mp hxa]
    have hsq : L * x ^ 2 ≤ a ^ 2 / L := by
      rw [le_div_iff₀ hL]
      calc L * x ^ 2 * L = (L * x) ^ 2 := by ring
        _ ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) hLx 2
    have hhalf : L * x ^ 2 / 2 ≤ a ^ 2 / (2 * L) := by
      have : a ^ 2 / L / 2 = a ^ 2 / (2 * L) := by ring
      linarith
    have habs : 0 ≤ a * |x| := mul_nonneg ha (abs_nonneg x)
    linarith
  · have hax : a * x ≤ a * |x| := mul_le_mul_of_nonneg_left (le_abs_self x) ha
    have hsq : 0 ≤ a ^ 2 / (2 * L) := by positivity
    linarith

/-- Hinge lower bound `a * max (x - a / L) 0 ≤ logLowerObj L a x` for `0 < L` and `0 ≤ a`. -/
theorem logLowerObj_ge_mul_max_sub {L a : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (x : ℝ) :
    a * max (x - a / L) 0 ≤ logLowerObj L a x := by
  by_cases hxa : x < a / L
  · have hmax : max (x - a / L) 0 = 0 := max_eq_right (sub_nonpos.mpr hxa.le)
    rw [hmax, mul_zero]
    exact logLowerObj_nonneg hL ha x
  · have hax : a / L ≤ x := le_of_not_gt hxa
    have hmax : max (x - a / L) 0 = x - a / L := max_eq_left (sub_nonneg.mpr hax)
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [zero_mul, zero_div, sub_zero]
      exact logLowerObj_nonneg hL le_rfl x
    · have hx0 : 0 < x := lt_of_lt_of_le (div_pos ha_pos hL) hax
      rw [hmax, logLowerObj_of_le hx0 hax]
      have hid : a * (x - a / L) = a * x - a ^ 2 / L := by ring
      have hsq : a ^ 2 / (2 * L) ≤ a ^ 2 / L := by
        rw [div_le_div_iff₀ (by positivity) hL]
        nlinarith [sq_nonneg a]
      linarith

/-- Monotonicity of `logLowerObjDeriv L a` for `0 < L` and `0 ≤ a`. -/
theorem monotone_logLowerObjDeriv {L a : ℝ} (hL : 0 < L) (ha : 0 ≤ a) :
    Monotone (logLowerObjDeriv L a) := by
  intro x y hxy
  rw [logLowerObjDeriv_eq_min_max hL ha, logLowerObjDeriv_eq_min_max hL ha]
  exact min_le_min_left a (max_le_max_left 0 (mul_le_mul_of_nonneg_left hxy hL.le))

/-- Global `L`-Lipschitz bound on `logLowerObjDeriv L a` for `0 < L` and `0 ≤ a`. -/
theorem abs_logLowerObjDeriv_sub_le {L a : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (x y : ℝ) :
    |logLowerObjDeriv L a x - logLowerObjDeriv L a y| ≤ L * |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm (logLowerObjDeriv L a x), abs_sub_comm x]
    exact this y x (le_of_not_ge hxy)
  have hmono : logLowerObjDeriv L a x ≤ logLowerObjDeriv L a y :=
    monotone_logLowerObjDeriv hL ha hxy
  rw [abs_of_nonpos (sub_nonpos.mpr hmono), abs_of_nonpos (sub_nonpos.mpr hxy)]
  have hsub_le : logLowerObjDeriv L a y - logLowerObjDeriv L a x ≤ L * (y - x) := by
    by_cases hx0 : x ≤ 0
    · rw [logLowerObjDeriv_of_nonpos hx0, sub_zero]
      by_cases hy0 : y ≤ 0
      · rw [logLowerObjDeriv_of_nonpos hy0]; nlinarith
      · have hy_pos : 0 < y := lt_of_not_ge hy0
        by_cases hya : y < a / L
        · rw [logLowerObjDeriv_of_lt hy_pos hya]; nlinarith
        · rw [logLowerObjDeriv_of_le hy_pos (le_of_not_gt hya)]
          have hLya : a ≤ L * y := by linarith [(div_le_iff₀ hL).mp (le_of_not_gt hya)]
          nlinarith
    · have hx_pos : 0 < x := lt_of_not_ge hx0
      have hy_pos : 0 < y := hx_pos.trans_le hxy
      by_cases hxa : x < a / L
      · rw [logLowerObjDeriv_of_lt hx_pos hxa]
        by_cases hya : y < a / L
        · rw [logLowerObjDeriv_of_lt hy_pos hya]; ring_nf; exact le_rfl
        · rw [logLowerObjDeriv_of_le hy_pos (le_of_not_gt hya)]
          have hLya : a ≤ L * y := by linarith [(div_le_iff₀ hL).mp (le_of_not_gt hya)]
          linarith
      · have hax : a / L ≤ x := le_of_not_gt hxa
        rw [logLowerObjDeriv_of_le hx_pos hax, logLowerObjDeriv_of_le hy_pos (hax.trans hxy),
          sub_self]
        exact mul_nonneg hL.le (sub_nonneg.mpr hxy)
  linarith

/-- Continuity of `logLowerObjDeriv L a` for `0 < L` and `0 ≤ a`. -/
theorem continuous_logLowerObjDeriv {L a : ℝ} (hL : 0 < L) (ha : 0 ≤ a) :
    Continuous (logLowerObjDeriv L a) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨L, hL.le⟩) fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq]
    exact abs_logLowerObjDeriv_sub_le hL ha x y).continuous

/-- Differentiability of `logLowerObj L a` with derivative `logLowerObjDeriv L a x` everywhere
on `ℝ` whenever `0 < L` and `0 ≤ a`. -/
theorem hasDerivAt_logLowerObj {L a : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (x : ℝ) :
    HasDerivAt (logLowerObj L a) (logLowerObjDeriv L a x) x := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hfun : logLowerObj L 0 = fun _ ↦ (0 : ℝ) := by
      ext y; rw [logLowerObj_def]; split_ifs with hy0 hya
      · rfl
      · exfalso; linarith [zero_div L]
      · simp
    have hderiv : logLowerObjDeriv L 0 x = 0 := by
      rw [logLowerObjDeriv_eq_min_max hL le_rfl]; simp
    rw [hfun, hderiv]; exact hasDerivAt_const x 0
  have haL_pos : 0 < a / L := div_pos ha_pos hL
  rcases lt_trichotomy x 0 with hx_lt0 | rfl | hx_gt0
  · rw [logLowerObjDeriv_of_nonpos hx_lt0.le]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hx_lt0] with y hy
    exact logLowerObj_of_nonpos (le_of_lt hy)
  · rw [logLowerObjDeriv_zero, hasDerivAt_iff_tendsto]
    have hbound : ∀ᶠ y in 𝓝 (0 : ℝ),
        ‖y - 0‖⁻¹ * ‖logLowerObj L a y - logLowerObj L a 0 - (y - 0) • (0 : ℝ)‖ ≤
          (L / 2) * ‖y - 0‖ := by
      filter_upwards [isOpen_Iio.mem_nhds haL_pos] with y hy
      rw [logLowerObj_zero, sub_zero, smul_zero, sub_zero, sub_zero, Real.norm_eq_abs,
        Real.norm_eq_abs]
      by_cases hy0 : y ≤ 0
      · rw [logLowerObj_of_nonpos hy0, abs_zero, mul_zero]; positivity
      · have hy_pos : 0 < y := lt_of_not_ge hy0
        rw [logLowerObj_of_lt hy_pos hy, abs_of_pos hy_pos, abs_of_nonneg (by positivity)]
        field_simp [hy_pos.ne']; linarith
    have hlim : Tendsto (fun y : ℝ ↦ (L / 2) * ‖y - 0‖) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have hcont : Continuous (fun y : ℝ ↦ (L / 2) * ‖y - 0‖) := by fun_prop
      simpa using hcont.tendsto (0 : ℝ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun y ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
      hbound
  · rcases lt_trichotomy x (a / L) with hx_lta | hx_eqa | hx_gta
    · rw [logLowerObjDeriv_of_lt hx_gt0 hx_lta]
      have hd : HasDerivAt (fun y : ℝ ↦ L * y ^ 2 / 2) (L * x) x := by
        have h1 : HasDerivAt (fun y : ℝ ↦ L * y ^ 2 / 2) (L * (↑2 * x ^ (2 - 1)) / 2) x :=
          ((hasDerivAt_pow 2 x).const_mul L).div_const 2
        convert h1 using 1; ring
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Ioo (a := (0 : ℝ)) (b := a / L)).mem_nhds ⟨hx_gt0, hx_lta⟩] with
        y hy
      exact logLowerObj_of_lt hy.1 hy.2
    · rw [hx_eqa, logLowerObjDeriv_of_le haL_pos le_rfl, hasDerivAt_iff_tendsto]
      have hbound : ∀ᶠ y in 𝓝 (a / L),
          ‖y - a / L‖⁻¹ *
            ‖logLowerObj L a y - logLowerObj L a (a / L) - (y - a / L) • a‖ ≤
              (L / 2) * ‖y - a / L‖ := by
        filter_upwards [isOpen_Ioi.mem_nhds haL_pos] with y hy
        rw [logLowerObj_of_le haL_pos le_rfl, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        by_cases hya : y < a / L
        · rw [logLowerObj_of_lt hy hya]
          have hrem :
              L * y ^ 2 / 2 - (a * (a / L) - a ^ 2 / (2 * L)) - (y - a / L) * a =
                (L / 2) * (y - a / L) ^ 2 := by
            field_simp [hL.ne']; ring
          have hrem_abs : |(L / 2) * (y - a / L) ^ 2| = (L / 2) * (y - a / L) ^ 2 :=
            abs_of_nonneg (by positivity)
          rw [hrem, hrem_abs]
          rcases eq_or_ne |y - a / L| 0 with h0 | hne
          · simp [h0]
          · have hpos : 0 < |y - a / L| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
            rw [← sq_abs (y - a / L), sq]
            field_simp [hpos.ne']; linarith
        · rw [logLowerObj_of_le hy (le_of_not_gt hya)]
          have hrem :
              a * y - a ^ 2 / (2 * L) - (a * (a / L) - a ^ 2 / (2 * L)) - (y - a / L) * a = 0 := by
            field_simp [hL.ne']; ring
          rw [hrem, abs_zero, mul_zero]; positivity
      have hlim : Tendsto (fun y : ℝ ↦ (L / 2) * ‖y - a / L‖) (𝓝 (a / L)) (𝓝 0) := by
        have hcont : Continuous (fun y : ℝ ↦ (L / 2) * ‖y - a / L‖) := by fun_prop
        simpa using hcont.tendsto (a / L)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun y ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
        hbound
    · rw [logLowerObjDeriv_of_le hx_gt0 hx_gta.le]
      have hd : HasDerivAt (fun y : ℝ ↦ a * y - a ^ 2 / (2 * L)) a x := by
        simpa only [id_eq, mul_one] using
          ((hasDerivAt_id x).const_mul a).sub_const (a ^ 2 / (2 * L))
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hx_gta] with y hy
      exact logLowerObj_of_le (haL_pos.trans hy) hy.le

/-- Continuity of `logLowerObj L a` whenever `0 < L` and `0 ≤ a`. -/
theorem continuous_logLowerObj {L a : ℝ} (hL : 0 < L) (ha : 0 ≤ a) :
    Continuous (logLowerObj L a) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_logLowerObj hL ha x).continuousAt

/-- Convexity of `logLowerObj L a` on `ℝ` whenever `0 < L` and `0 ≤ a`. -/
theorem convexOn_logLowerObj {L a : ℝ} (hL : 0 < L) (ha : 0 ≤ a) :
    ConvexOn ℝ Set.univ (logLowerObj L a) := by
  have hdiff : Differentiable ℝ (logLowerObj L a) := fun x ↦
    (hasDerivAt_logLowerObj hL ha x).differentiableAt
  have hderiv : deriv (logLowerObj L a) = logLowerObjDeriv L a :=
    funext fun x ↦ (hasDerivAt_logLowerObj hL ha x).deriv
  refine Monotone.convexOn_univ_of_deriv hdiff ?_
  rw [hderiv]
  exact monotone_logLowerObjDeriv hL ha

/-- `logLowerObj L a` is `L`-smooth (`TauCeti.HasLipschitzGrad L`) whenever `0 < L` and `0 ≤ a`. -/
theorem hasLipschitzGrad_logLowerObj {L a : ℝ} (hL : 0 < L) (ha : 0 ≤ a) :
    TauCeti.HasLipschitzGrad L (logLowerObj L a) (logLowerObjDeriv L a) := by
  refine ⟨hL.le, fun x ↦ ?_, fun x y ↦ ?_⟩
  · exact (hasDerivAt_logLowerObj hL ha x).hasFDerivAt.congr_fderiv (by ext; simp)
  · simpa [Real.norm_eq_abs] using abs_logLowerObjDeriv_sub_le hL ha x y

/-- Lift of `logLowerObj L a` to `EuclideanSpace ℝ (Fin 1)` via coordinate `0`. -/
def logLowerObjFinOne (L a : ℝ) (v : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  logLowerObj L a (v 0)

/-- Gradient field of `logLowerObjFinOne L a` on `EuclideanSpace ℝ (Fin 1)`. -/
def logLowerObjGradFinOne (L a : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ logLowerObjDeriv L a (v 0)

theorem logLowerObjFinOne_def (L a : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    logLowerObjFinOne L a v = logLowerObj L a (v 0) := rfl

theorem logLowerObjGradFinOne_def (L a : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    logLowerObjGradFinOne L a v = WithLp.toLp 2 fun _ ↦ logLowerObjDeriv L a (v 0) := rfl

@[simp, grind =]
theorem logLowerObjFinOne_zero (L a : ℝ) : logLowerObjFinOne L a 0 = 0 := by
  simp [logLowerObjFinOne]

/-- `0` is a global minimizer of `logLowerObjFinOne L a` whenever `0 < L` and `0 ≤ a`. -/
theorem isMinOn_logLowerObjFinOne_zero {L a : ℝ} (hL : 0 < L) (ha : 0 ≤ a) :
    IsMinOn (logLowerObjFinOne L a) Set.univ 0 := fun v _ ↦ by
  rw [logLowerObjFinOne_zero]
  exact logLowerObj_nonneg hL ha (v 0)

/-- Continuity of `logLowerObjFinOne L a` whenever `0 < L` and `0 ≤ a`. -/
theorem continuous_logLowerObjFinOne {L a : ℝ} (hL : 0 < L) (ha : 0 ≤ a) :
    Continuous (logLowerObjFinOne L a) :=
  (continuous_logLowerObj hL ha).comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)

/-- Continuity of `logLowerObjGradFinOne L a` whenever `0 < L` and `0 ≤ a`. -/
theorem continuous_logLowerObjGradFinOne {L a : ℝ} (hL : 0 < L) (ha : 0 ≤ a) :
    Continuous (logLowerObjGradFinOne L a) := by
  have hcomp : Continuous (fun v : EuclideanSpace ℝ (Fin 1) ↦ fun _ : Fin 1 ↦
      logLowerObjDeriv L a (v 0)) :=
    continuous_pi fun _ ↦
      (continuous_logLowerObjDeriv hL ha).comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp hcomp

/-- Convexity of `logLowerObjFinOne L a` on `EuclideanSpace ℝ (Fin 1)` whenever `0 < L`, `0 ≤ a`. -/
theorem convexOn_logLowerObjFinOne {L a : ℝ} (hL : 0 < L) (ha : 0 ≤ a) :
    ConvexOn ℝ Set.univ (logLowerObjFinOne L a) := by
  have hconv := convexOn_logLowerObj hL ha
  refine ⟨convex_univ, fun u _ v _ c₁ c₂ hc₁ hc₂ hsum ↦ ?_⟩
  simpa [logLowerObjFinOne, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
    hconv.2 (Set.mem_univ (u 0)) (Set.mem_univ (v 0)) hc₁ hc₂ hsum

/-- `logLowerObjFinOne L a` is `L`-smooth (`TauCeti.HasLipschitzGrad L`) for `0 < L`, `0 ≤ a`. -/
theorem hasLipschitzGrad_logLowerObjFinOne {L a : ℝ} (hL : 0 < L) (ha : 0 ≤ a) :
    TauCeti.HasLipschitzGrad L (logLowerObjFinOne L a) (logLowerObjGradFinOne L a) := by
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    { toFun := fun v ↦ v 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0 }
  refine ⟨hL.le, fun v ↦ ?_, fun u v ↦ ?_⟩
  · have hfd := ((hasDerivAt_logLowerObj hL ha (v 0)).hasFDerivAt).comp v proj0.hasFDerivAt
    refine hfd.congr_fderiv ?_
    ext w
    have h1 : (ContinuousLinearMap.toSpanSingleton ℝ (logLowerObjDeriv L a (v 0)) ∘SL proj0) w =
        w 0 * logLowerObjDeriv L a (v 0) := rfl
    have h2 : innerSL ℝ (logLowerObjGradFinOne L a v) w = w 0 * logLowerObjDeriv L a (v 0) := by
      simp [logLowerObjGradFinOne, PiLp.inner_apply]
    exact h1.trans h2.symm
  · have hnorm : ∀ z : EuclideanSpace ℝ (Fin 1), ‖z‖ = |z 0| := fun z ↦ by
      rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]
    rw [hnorm (logLowerObjGradFinOne L a u - logLowerObjGradFinOne L a v), hnorm (u - v)]
    simpa [logLowerObjGradFinOne] using abs_logLowerObjDeriv_sub_le hL ha (u 0) (v 0)

end SmoothHingeObjective

/-! ### Deterministic weights, drift sum, and harmonic variance estimates -/

section DeterministicWeights

/-- Telescoping bound `∑ s ∈ Finset.Ico 1 T, 1 / Real.sqrt s ≤ 2 * Real.sqrt T` for all `T : ℕ`. -/
theorem sum_Ico_one_div_sqrt_le (T : ℕ) :
    ∑ s ∈ Finset.Ico 1 T, 1 / Real.sqrt (s : ℝ) ≤ 2 * Real.sqrt (T : ℝ) := by
  have hmain : ∀ m : ℕ,
      ∑ s ∈ Finset.Ico 1 (m + 1), 1 / Real.sqrt (s : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Ico_succ_top (by omega)]
      have hstep : 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
          2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
        have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
        have hsk1_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
        have hsq :
            (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
              (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
          have : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (k : ℝ) ^ 2 = 1 := by
            rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
            push_cast; ring
          linarith
        have hle_sum : Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) ≤
            2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
          have hle_sqrt : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
          linarith
        have hpos_diff : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ) := by
          have hpos_sum : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) := by positivity
          nlinarith
        have hle1 : 1 ≤ 2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
            Real.sqrt ((k + 1 : ℕ) : ℝ) := by
          calc 1 = (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
                (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) := hsq.symm
            _ ≤ (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
                  (2 * Real.sqrt ((k + 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hle_sum hpos_diff.le
            _ = 2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
                  Real.sqrt ((k + 1 : ℕ) : ℝ) := by ring
        rwa [div_le_iff₀ hsk1_pos]
      linarith
  cases T with
  | zero => simp
  | succ m =>
    calc ∑ s ∈ Finset.Ico 1 (m + 1), 1 / Real.sqrt (s : ℝ)
        ≤ 2 * Real.sqrt (m : ℝ) := hmain m
      _ ≤ 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m))
          (by norm_num)

/-- Inverse-square-root sum estimate `∑ s ∈ Finset.Ico 1 T, (s : ℝ) ^ (-(1/2 : ℝ)) ≤ 2 * √T`
(`eq:log-drift`). -/
theorem sum_Ico_rpow_neg_half_le (T : ℕ) :
    ∑ s ∈ Finset.Ico 1 T, (s : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * Real.sqrt (T : ℝ) := by
  have heq : ∑ s ∈ Finset.Ico 1 T, (s : ℝ) ^ (-(1 / 2 : ℝ)) =
      ∑ s ∈ Finset.Ico 1 T, 1 / Real.sqrt (s : ℝ) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr (Finset.mem_Ico.mp hs).1
    rw [Real.rpow_neg hspos.le, ← Real.sqrt_eq_rpow, one_div]
  rw [heq]
  exact sum_Ico_one_div_sqrt_le T

/-- Deterministic averaging weight `α_{s+1} = η * (T - (s + 1)) / (T * √(b₀² + (s + 1) * γ²))`
corresponding to 0-indexed gradient step `s < T - 1` (`eq:log-decomposition`). -/
def logLowerWeight (η b₀ γ : ℝ) (T s : ℕ) : ℝ :=
  η * ((T - (s + 1) : ℕ) : ℝ) /
    ((T : ℝ) * Real.sqrt (b₀ ^ 2 + ((s + 1 : ℕ) : ℝ) * γ ^ 2))

/-- Definitional expansion of `logLowerWeight`. -/
theorem logLowerWeight_def (η b₀ γ : ℝ) (T s : ℕ) :
    logLowerWeight η b₀ γ T s =
      η * ((T - (s + 1) : ℕ) : ℝ) /
        ((T : ℝ) * Real.sqrt (b₀ ^ 2 + ((s + 1 : ℕ) : ℝ) * γ ^ 2)) :=
  rfl

/-- Nonnegativity of `logLowerWeight` when `0 ≤ η`. -/
theorem logLowerWeight_nonneg {η : ℝ} (hη : 0 ≤ η) (b₀ γ : ℝ) (T s : ℕ) :
    0 ≤ logLowerWeight η b₀ γ T s := by
  rw [logLowerWeight_def]
  positivity

/-- Pointwise upper bound `logLowerWeight η b₀ γ T s ≤ η / (γ * √(s + 1))` for `0 ≤ η`, `0 < γ`. -/
theorem logLowerWeight_le_div_sqrt {η b₀ γ : ℝ} (hη : 0 ≤ η) (hγ : 0 < γ) {T s : ℕ}
    (hT : 0 < T) :
    logLowerWeight η b₀ γ T s ≤ η / (γ * Real.sqrt ((s + 1 : ℕ) : ℝ)) := by
  rw [logLowerWeight_def]
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hspos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
  have hnum : η * ((T - (s + 1) : ℕ) : ℝ) ≤ η * (T : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le T (s + 1)) hη
  have hden1 : γ * Real.sqrt ((s + 1 : ℕ) : ℝ) ≤
      Real.sqrt (b₀ ^ 2 + ((s + 1 : ℕ) : ℝ) * γ ^ 2) := by
    calc γ * Real.sqrt ((s + 1 : ℕ) : ℝ)
        = Real.sqrt (((s + 1 : ℕ) : ℝ) * γ ^ 2) := by
          rw [Real.sqrt_mul hspos.le, Real.sqrt_sq hγ.le]; ring
      _ ≤ Real.sqrt (b₀ ^ 2 + ((s + 1 : ℕ) : ℝ) * γ ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg b₀])
  have hden2 : (T : ℝ) * (γ * Real.sqrt ((s + 1 : ℕ) : ℝ)) ≤
      (T : ℝ) * Real.sqrt (b₀ ^ 2 + ((s + 1 : ℕ) : ℝ) * γ ^ 2) :=
    mul_le_mul_of_nonneg_left hden1 hTpos.le
  calc η * ((T - (s + 1) : ℕ) : ℝ) /
        ((T : ℝ) * Real.sqrt (b₀ ^ 2 + ((s + 1 : ℕ) : ℝ) * γ ^ 2))
      ≤ (η * (T : ℝ)) / ((T : ℝ) * (γ * Real.sqrt ((s + 1 : ℕ) : ℝ))) :=
        div_le_div₀ (mul_nonneg hη (Nat.cast_nonneg T)) hnum (by positivity) hden2
    _ = η / (γ * Real.sqrt ((s + 1 : ℕ) : ℝ)) := by
        field_simp [hTpos.ne']

/-- Deterministic drift sum bound `∑ s < T - 1, logLowerWeight η b₀ γ T s * a ≤ 2 * η * a * √T / γ`
(`eq:log-drift`). -/
theorem logLowerWeight_drift_sum_le {η b₀ γ a : ℝ} (hη : 0 ≤ η) (hγ : 0 < γ) (ha : 0 ≤ a)
    (T : ℕ) :
    ∑ s ∈ Finset.range (T - 1), logLowerWeight η b₀ γ T s * a ≤
      2 * η * a * Real.sqrt (T : ℝ) / γ := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  · have hsum_le : ∑ s ∈ Finset.range (T - 1), logLowerWeight η b₀ γ T s ≤
        (η / γ) * ∑ k ∈ Finset.Ico 1 T, 1 / Real.sqrt (k : ℝ) := by
      have hico : ∑ k ∈ Finset.Ico 1 T, 1 / Real.sqrt (k : ℝ) =
          ∑ s ∈ Finset.range (T - 1), 1 / Real.sqrt ((s + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp [add_comm]
      rw [hico, Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      calc logLowerWeight η b₀ γ T s
          ≤ η / (γ * Real.sqrt ((s + 1 : ℕ) : ℝ)) := logLowerWeight_le_div_sqrt hη hγ hT
        _ = (η / γ) * (1 / Real.sqrt ((s + 1 : ℕ) : ℝ)) := by ring
    have hmul := mul_le_mul_of_nonneg_right hsum_le ha
    rw [Finset.sum_mul] at hmul
    have hsqrt := sum_Ico_one_div_sqrt_le T
    have h1 : (η / γ) * (∑ k ∈ Finset.Ico 1 T, 1 / Real.sqrt (k : ℝ)) * a ≤
        (η / γ) * (2 * Real.sqrt (T : ℝ)) * a :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsqrt (div_nonneg hη hγ.le)) ha
    have h2 : (η / γ) * (2 * Real.sqrt (T : ℝ)) * a = 2 * η * a * Real.sqrt (T : ℝ) / γ := by
      ring
    linarith

/-- Variance weight sum `W_T = γ ^ 2 * ∑ s ∈ Finset.range (T - 1), (logLowerWeight η b₀ γ T s) ^ 2`
(`eq:log-harmonic`). -/
def logLowerWeightSqSum (η b₀ γ : ℝ) (T : ℕ) : ℝ :=
  γ ^ 2 * ∑ s ∈ Finset.range (T - 1), logLowerWeight η b₀ γ T s ^ 2

/-- Definitional expansion of `logLowerWeightSqSum`. -/
theorem logLowerWeightSqSum_def (η b₀ γ : ℝ) (T : ℕ) :
    logLowerWeightSqSum η b₀ γ T =
      γ ^ 2 * ∑ s ∈ Finset.range (T - 1), logLowerWeight η b₀ γ T s ^ 2 :=
  rfl

/-- Nonnegativity of `logLowerWeightSqSum`. -/
theorem logLowerWeightSqSum_nonneg (η b₀ γ : ℝ) (T : ℕ) :
    0 ≤ logLowerWeightSqSum η b₀ γ T := by
  rw [logLowerWeightSqSum_def]
  exact mul_nonneg (sq_nonneg γ) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Elementary harmonic upper bound `∑ s ∈ Finset.range T, 1 / (s + 1 : ℝ) ≤ 1 + Real.log T`
for `1 ≤ T`. -/
theorem sum_range_one_div_succ_le_one_add_log {T : ℕ} (hT : 1 ≤ T) :
    ∑ s ∈ Finset.range T, 1 / ((s + 1 : ℕ) : ℝ) ≤ 1 + Real.log (T : ℝ) := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_range_succ]
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlog : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hk1pos hkpos)
      rw [Real.log_div hk1pos.ne' hkpos.ne'] at h1
      have hrew : 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ = 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hkpos.ne', hk1pos.ne']; ring
      linarith
    linarith

/-- Harmonic upper bound `logLowerWeightSqSum η b₀ γ T ≤ η ^ 2 * (1 + Real.log T)` for all `T : ℕ`
whenever `0 < η` and `0 < γ` (`eq:log-harmonic`). -/
theorem logLowerWeightSqSum_le {η : ℝ} (hη : 0 < η) (b₀ : ℝ) {γ : ℝ} (hγ : 0 < γ) (T : ℕ) :
    logLowerWeightSqSum η b₀ γ T ≤ η ^ 2 * (1 + Real.log (T : ℝ)) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [logLowerWeightSqSum, sq_nonneg]
  · rw [logLowerWeightSqSum_def, Finset.mul_sum]
    have hterm : ∀ s ∈ Finset.range (T - 1),
        γ ^ 2 * logLowerWeight η b₀ γ T s ^ 2 ≤ η ^ 2 * (1 / ((s + 1 : ℕ) : ℝ)) := fun s _ ↦ by
      have hw : logLowerWeight η b₀ γ T s ≤ η / (γ * Real.sqrt ((s + 1 : ℕ) : ℝ)) :=
        logLowerWeight_le_div_sqrt hη.le hγ hT
      have hw0 : 0 ≤ logLowerWeight η b₀ γ T s := logLowerWeight_nonneg hη.le b₀ γ T s
      have hsq := pow_le_pow_left₀ hw0 hw 2
      have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg γ)
      have hspos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
      have hsimp : γ ^ 2 * (η / (γ * Real.sqrt ((s + 1 : ℕ) : ℝ))) ^ 2 =
          η ^ 2 * (1 / ((s + 1 : ℕ) : ℝ)) := by
        rw [div_pow, mul_pow, Real.sq_sqrt hspos.le]
        field_simp [hγ.ne', hspos.ne']
      linarith
    have hsub : ∑ s ∈ Finset.range (T - 1), (1 / ((s + 1 : ℕ) : ℝ)) ≤
        ∑ s ∈ Finset.range T, (1 / ((s + 1 : ℕ) : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le T 1)) fun s _ _ ↦ by
        positivity
    calc ∑ s ∈ Finset.range (T - 1), γ ^ 2 * logLowerWeight η b₀ γ T s ^ 2
        ≤ ∑ s ∈ Finset.range (T - 1), η ^ 2 * (1 / ((s + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = η ^ 2 * ∑ s ∈ Finset.range (T - 1), (1 / ((s + 1 : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ η ^ 2 * ∑ s ∈ Finset.range T, (1 / ((s + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsub (sq_nonneg η)
      _ ≤ η ^ 2 * (1 + Real.log (T : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_range_one_div_succ_le_one_add_log hT) (sq_nonneg η)

/-- Telescoping lower bound `Real.log b - Real.log a ≤ ∑ k ∈ Finset.Ico a b, 1 / (k : ℝ)`
for `1 ≤ a ≤ b`. -/
theorem log_sub_log_le_sum_Ico {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log (b : ℝ) - Real.log (a : ℝ) ≤ ∑ k ∈ Finset.Ico a b, 1 / (k : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have ham : a ≤ m := hm
    rw [Finset.sum_Ico_succ_top ham (fun k ↦ 1 / (k : ℝ))]
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (ha.trans hm)
    have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlog : Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hm1pos hmpos)
      rw [Real.log_div hm1pos.ne' hmpos.ne'] at h1
      have hrew : ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 = 1 / (m : ℝ) := by
        push_cast; field_simp [hmpos.ne']; ring
      linarith
    linarith

/-- Harmonic lower bound `(η ^ 2 / 16) * Real.log T ≤ logLowerWeightSqSum η b₀ γ T` for all
sufficiently large `T` (`eq:log-harmonic`). -/
theorem exists_logLowerWeightSqSum_ge {η b₀ γ : ℝ} (hη : 0 < η) (hγ : 0 < γ) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → (η ^ 2 / 16) * Real.log (T : ℝ) ≤ logLowerWeightSqSum η b₀ γ T := by
  let s₀ : ℕ := max 1 (Nat.ceil (b₀ ^ 2 / γ ^ 2))
  have hs₀_pos : 1 ≤ s₀ := le_max_left 1 _
  have hs₀_real : (0 : ℝ) < s₀ := Nat.cast_pos.mpr hs₀_pos
  let C : ℝ := Real.log 2 + Real.log (s₀ : ℝ)
  refine ⟨max (max 4 (2 * s₀)) (Nat.ceil (Real.exp (2 * C))), fun T hT ↦ ?_⟩
  have hT4 : 4 ≤ T := (le_max_left 4 _).trans ((le_max_left _ _).trans hT)
  have hTs₀ : 2 * s₀ ≤ T := (le_max_right 4 _).trans ((le_max_left _ _).trans hT)
  have hTexp : Real.exp (2 * C) ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans hT))
  have hTpos : (0 : ℝ) < T := by positivity
  have hlog_ge : 2 * C ≤ Real.log (T : ℝ) := by
    rw [← Real.log_exp (2 * C)]
    exact Real.log_le_log (Real.exp_pos _) hTexp
  have hsub_ico : Finset.Ico s₀ (T / 2 + 1) ⊆ Finset.Ico 1 T :=
    Finset.Ico_subset_Ico hs₀_pos (by omega)
  have hterm_ge : ∀ k ∈ Finset.Ico s₀ (T / 2 + 1),
      (η ^ 2 / 8) * (1 / (k : ℝ)) ≤ γ ^ 2 * logLowerWeight η b₀ γ T (k - 1) ^ 2 := fun k hk ↦ by
    obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Ico.mp hk
    have hk1 : 1 ≤ k := hs₀_pos.trans hk_lo
    have hk_sub_add : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hkb : b₀ ^ 2 ≤ (k : ℝ) * γ ^ 2 := by
      have hceil : b₀ ^ 2 / γ ^ 2 ≤ (k : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right 1 _).trans hk_lo))
      exact (div_le_iff₀ (sq_pos_of_pos hγ)).mp hceil
    have hnum_ge : (T : ℝ) / 2 ≤ ((T - k : ℕ) : ℝ) := by
      have hk_le_half : k ≤ T / 2 := Nat.lt_succ_iff.mp hk_hi
      have hnat : T ≤ 2 * (T - k) := by omega
      have hreal : (T : ℝ) ≤ 2 * ((T - k : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hden_le : b₀ ^ 2 + (k : ℝ) * γ ^ 2 ≤ 2 * (k : ℝ) * γ ^ 2 := by linarith
    have hw_sq : (η ^ 2 / 4) / (2 * (k : ℝ) * γ ^ 2) ≤ logLowerWeight η b₀ γ T (k - 1) ^ 2 := by
      rw [logLowerWeight_def, hk_sub_add, div_pow, mul_pow (T : ℝ),
        Real.sq_sqrt (by positivity)]
      have hnum_sq : (η * ((T : ℝ) / 2)) ^ 2 ≤ (η * ((T - k : ℕ) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hnum_ge hη.le) 2
      have hden_sq : (T : ℝ) ^ 2 * (b₀ ^ 2 + (k : ℝ) * γ ^ 2) ≤
          (T : ℝ) ^ 2 * (2 * (k : ℝ) * γ ^ 2) :=
        mul_le_mul_of_nonneg_left hden_le (sq_nonneg _)
      calc (η ^ 2 / 4) / (2 * (k : ℝ) * γ ^ 2)
          = (η * ((T : ℝ) / 2)) ^ 2 / ((T : ℝ) ^ 2 * (2 * (k : ℝ) * γ ^ 2)) := by
            field_simp [hTpos.ne', hkpos.ne', hγ.ne']; ring
        _ ≤ (η * ((T - k : ℕ) : ℝ)) ^ 2 / ((T : ℝ) ^ 2 * (b₀ ^ 2 + (k : ℝ) * γ ^ 2)) :=
            div_le_div₀ (by positivity) hnum_sq (by positivity) hden_sq
    have hmul := mul_le_mul_of_nonneg_left hw_sq (sq_nonneg γ)
    have hrew : γ ^ 2 * ((η ^ 2 / 4) / (2 * (k : ℝ) * γ ^ 2)) = (η ^ 2 / 8) * (1 / (k : ℝ)) := by
      field_simp [hγ.ne', hkpos.ne']; ring
    linarith
  have hsum_ico : ∑ k ∈ Finset.Ico 1 T, γ ^ 2 * logLowerWeight η b₀ γ T (k - 1) ^ 2 =
      logLowerWeightSqSum η b₀ γ T := by
    rw [logLowerWeightSqSum_def, Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [add_comm]
  have hs₀_le_half : s₀ ≤ T / 2 + 1 := by omega
  have hharm : (1 / 2 : ℝ) * Real.log (T : ℝ) ≤ ∑ k ∈ Finset.Ico s₀ (T / 2 + 1), 1 / (k : ℝ) := by
    have hlog_step := log_sub_log_le_sum_Ico hs₀_pos hs₀_le_half
    have hhalf_le : (T : ℝ) / 2 ≤ ((T / 2 + 1 : ℕ) : ℝ) := by
      have : T ≤ 2 * (T / 2 + 1) := by omega
      have hreal : (T : ℝ) ≤ 2 * ((T / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hlog_half : Real.log (T : ℝ) - Real.log 2 ≤ Real.log ((T / 2 + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div hTpos.ne' (by norm_num)]
      exact Real.log_le_log (by positivity) hhalf_le
    linarith
  calc (η ^ 2 / 16) * Real.log (T : ℝ)
      = (η ^ 2 / 8) * ((1 / 2 : ℝ) * Real.log (T : ℝ)) := by ring
    _ ≤ (η ^ 2 / 8) * ∑ k ∈ Finset.Ico s₀ (T / 2 + 1), 1 / (k : ℝ) :=
        mul_le_mul_of_nonneg_left hharm (by positivity)
    _ = ∑ k ∈ Finset.Ico s₀ (T / 2 + 1), (η ^ 2 / 8) * (1 / (k : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.Ico s₀ (T / 2 + 1), γ ^ 2 * logLowerWeight η b₀ γ T (k - 1) ^ 2 :=
        Finset.sum_le_sum hterm_ge
    _ ≤ ∑ k ∈ Finset.Ico 1 T, γ ^ 2 * logLowerWeight η b₀ γ T (k - 1) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_ico fun _ _ _ ↦ by positivity
    _ = logLowerWeightSqSum η b₀ γ T := hsum_ico

end DeterministicWeights

/-! ### Bounded martingale difference fourth-moment and positive-part bounds -/

section MartingaleFluctuation

/-- Universal constant `k = √3 / 192` in the expected positive-part fluctuation lower bound
(`eq:log-positive`). -/
def logLowerConst : ℝ := Real.sqrt 3 / 192

/-- Definitional expansion of `logLowerConst`. -/
theorem logLowerConst_def : logLowerConst = Real.sqrt 3 / 192 := rfl

theorem logLowerConst_pos : 0 < logLowerConst := by
  rw [logLowerConst_def]; positivity

private lemma integrable_of_stronglyMeasurable_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : StronglyMeasurable f) {C : ℝ} (hbdd : ∀ ω, |f ω| ≤ C) :
    Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun ω ↦ by
    simpa [Real.norm_eq_abs] using hbdd ω)

private lemma martingaleSum_bdd {Ω : Type*} {X : ℕ → Ω → ℝ} {d : ℕ → ℝ}
    (hbdd : ∀ s ω, |X s ω| ≤ d s) (n : ℕ) (ω : Ω) :
    |martingaleSum X n ω| ≤ ∑ s ∈ Finset.range n, d s := by
  rw [martingaleSum_def]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ hbdd s ω)

private lemma stronglyMeasurable_martingaleSum_filtration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hsm : ∀ s, StronglyMeasurable[ℱ (s + 1)] (X s)) (n : ℕ) :
    StronglyMeasurable[ℱ n] (martingaleSum X n) := by
  have hdef : martingaleSum X n = fun ω ↦ ∑ s ∈ Finset.range n, X s ω := by
    ext ω; exact martingaleSum_def X n ω
  rw [hdef]
  refine Finset.stronglyMeasurable_fun_sum _ fun s hs ↦ ?_
  have hle : s + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hs)
  exact (hsm s).mono (ℱ.mono hle)

/-- Second-moment upper bound `∫ ω, (∑ s < n, X s ω) ^ 2 ∂P ≤ ∑ s < n, d s ^ 2` for bounded
martingale differences. -/
theorem integral_martingaleSum_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hmd : IsMartingaleDifference X ℱ P) {d : ℕ → ℝ} (_hd : ∀ s, 0 ≤ d s)
    (hbdd : ∀ s ω, |X s ω| ≤ d s) (n : ℕ) :
    ∫ ω, martingaleSum X n ω ^ 2 ∂P ≤ ∑ s ∈ Finset.range n, d s ^ 2 := by
  have hL2 : ∀ k, MemLp (X k) 2 P := fun k ↦
    MemLp.of_bound (hmd.integrable k).aestronglyMeasurable (d k)
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hbdd k ω)
  have heq := hmd.integral_norm_martingaleSum_sq_eq hL2 n
  simp only [Real.norm_eq_abs, sq_abs] at heq
  rw [heq]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hint1 : Integrable (fun ω ↦ X s ω ^ 2) P :=
    integrable_of_stronglyMeasurable_bound
      (((hmd.stronglyMeasurable_succ s).mono (ℱ.le (s + 1))).pow 2) fun ω ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbdd s ω) 2
  calc ∫ ω, X s ω ^ 2 ∂P
      ≤ ∫ _, d s ^ 2 ∂P := integral_mono hint1 (integrable_const _) fun ω ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbdd s ω) 2
    _ = d s ^ 2 := by simp

/-- Inductive fourth-moment upper bound `∫ ω, (∑ s < n, X s ω) ^ 4 ∂P ≤ 16 * (∑ s < n, d s ^ 2) ^ 2`
for bounded martingale differences (`eq:log-fourth`). -/
theorem integral_martingaleSum_pow_four_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hmd : IsMartingaleDifference X ℱ P) {d : ℕ → ℝ} (hd : ∀ s, 0 ≤ d s)
    (hbdd : ∀ s ω, |X s ω| ≤ d s) (n : ℕ) :
    ∫ ω, martingaleSum X n ω ^ 4 ∂P ≤ 16 * (∑ s ∈ Finset.range n, d s ^ 2) ^ 2 := by
  have heven4 : Even 4 := by decide
  induction n with
  | zero => simp [martingaleSum_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    set S : Ω → ℝ := martingaleSum X k
    set Y : Ω → ℝ := X k
    set D : ℝ := d k
    set v : ℝ := ∑ s ∈ Finset.range k, d s ^ 2
    set B : ℝ := ∑ s ∈ Finset.range k, d s
    have hD : 0 ≤ D := hd k
    have hv : 0 ≤ v := Finset.sum_nonneg fun s _ ↦ sq_nonneg (d s)
    have hB : 0 ≤ B := Finset.sum_nonneg fun s _ ↦ hd s
    have hS_sm : StronglyMeasurable[ℱ k] S :=
      stronglyMeasurable_martingaleSum_filtration hmd.stronglyMeasurable_succ k
    have hS_sm_top : StronglyMeasurable S := hS_sm.mono (ℱ.le k)
    have hY_sm_top : StronglyMeasurable Y :=
      (hmd.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))
    have hS_bdd : ∀ ω, |S ω| ≤ B := martingaleSum_bdd hbdd k
    have hY_bdd : ∀ ω, |Y ω| ≤ D := hbdd k
    have hS2_int : Integrable (fun ω ↦ S ω ^ 2) P :=
      integrable_of_stronglyMeasurable_bound (hS_sm_top.pow 2) fun ω ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hS_bdd ω) 2
    have hS4_int : Integrable (fun ω ↦ S ω ^ 4) P :=
      integrable_of_stronglyMeasurable_bound (hS_sm_top.pow 4) fun ω ↦ by
        rw [abs_of_nonneg (by positivity), ← heven4.pow_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hS_bdd ω) 4
    have hS3Y_int : Integrable (fun ω ↦ 4 * S ω ^ 3 * Y ω) P :=
      integrable_of_stronglyMeasurable_bound
        ((stronglyMeasurable_const.mul (hS_sm_top.pow 3)).mul hY_sm_top) fun ω ↦ by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow]
          exact mul_le_mul (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) (hS_bdd ω) 3) (by norm_num)) (hY_bdd ω)
            (abs_nonneg _) (by positivity)
    have hS2Y2_int : Integrable (fun ω ↦ 6 * S ω ^ 2 * Y ω ^ 2) P :=
      integrable_of_stronglyMeasurable_bound
        ((stronglyMeasurable_const.mul (hS_sm_top.pow 2)).mul (hY_sm_top.pow 2)) fun ω ↦ by
          rw [abs_of_nonneg (by positivity), ← sq_abs (S ω), ← sq_abs (Y ω)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) (hS_bdd ω) 2) (by norm_num))
            (pow_le_pow_left₀ (abs_nonneg _) (hY_bdd ω) 2) (sq_nonneg _) (by positivity)
    have hSY3_int : Integrable (fun ω ↦ 4 * S ω * Y ω ^ 3) P :=
      integrable_of_stronglyMeasurable_bound
        ((stronglyMeasurable_const.mul hS_sm_top).mul (hY_sm_top.pow 3)) fun ω ↦ by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hS_bdd ω) (by norm_num))
            (pow_le_pow_left₀ (abs_nonneg _) (hY_bdd ω) 3) (by positivity) (by positivity)
    have hY4_int : Integrable (fun ω ↦ Y ω ^ 4) P :=
      integrable_of_stronglyMeasurable_bound (hY_sm_top.pow 4) fun ω ↦ by
        rw [abs_of_nonneg (by positivity), ← heven4.pow_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hY_bdd ω) 4
    have hexp : ∀ ω, martingaleSum X (k + 1) ω ^ 4 =
        (((S ω ^ 4 + 4 * S ω ^ 3 * Y ω) + 6 * S ω ^ 2 * Y ω ^ 2) + 4 * S ω * Y ω ^ 3) +
          Y ω ^ 4 := fun ω ↦ by
      simp only [martingaleSum_succ, S, Y]
      ring
    simp_rw [hexp]
    rw [integral_add (f := fun ω ↦ ((S ω ^ 4 + 4 * S ω ^ 3 * Y ω) +
          6 * S ω ^ 2 * Y ω ^ 2) + 4 * S ω * Y ω ^ 3) (g := fun ω ↦ Y ω ^ 4)
        (((hS4_int.add hS3Y_int).add hS2Y2_int).add hSY3_int) hY4_int,
      integral_add (f := fun ω ↦ (S ω ^ 4 + 4 * S ω ^ 3 * Y ω) + 6 * S ω ^ 2 * Y ω ^ 2)
        (g := fun ω ↦ 4 * S ω * Y ω ^ 3)
        ((hS4_int.add hS3Y_int).add hS2Y2_int) hSY3_int,
      integral_add (f := fun ω ↦ S ω ^ 4 + 4 * S ω ^ 3 * Y ω)
        (g := fun ω ↦ 6 * S ω ^ 2 * Y ω ^ 2)
        (hS4_int.add hS3Y_int) hS2Y2_int,
      integral_add (f := fun ω ↦ S ω ^ 4) (g := fun ω ↦ 4 * S ω ^ 3 * Y ω)
        hS4_int hS3Y_int]
    have hcross : ∫ ω, 4 * S ω ^ 3 * Y ω ∂P = 0 := by
      have hL2_S3 : MemLp (fun ω ↦ 4 * S ω ^ 3) 2 P :=
        MemLp.of_bound (stronglyMeasurable_const.mul (hS_sm_top.pow 3)).aestronglyMeasurable
          (4 * B ^ 3) (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (abs_nonneg _) (hS_bdd ω) 3) (by norm_num))
      have hL2_Y : MemLp Y 2 P :=
        MemLp.of_bound hY_sm_top.aestronglyMeasurable D
          (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hY_bdd ω)
      simpa [RCLike.inner_apply, conj_trivial, mul_comm] using
        hmd.integral_inner_left_eq_zero (stronglyMeasurable_const.mul (hS_sm.pow 3)) hL2_S3 hL2_Y
    have hS2_le : ∫ ω, S ω ^ 2 ∂P ≤ v := integral_martingaleSum_sq_le hmd hd hbdd k
    have hS2Y2_le : ∫ ω, 6 * S ω ^ 2 * Y ω ^ 2 ∂P ≤ 6 * D ^ 2 * v := by
      calc ∫ ω, 6 * S ω ^ 2 * Y ω ^ 2 ∂P
          ≤ ∫ ω, 6 * D ^ 2 * S ω ^ 2 ∂P :=
            integral_mono hS2Y2_int (hS2_int.const_mul _) fun ω ↦ by
              have hYsq : Y ω ^ 2 ≤ D ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hY_bdd ω) 2
              nlinarith [sq_nonneg (S ω)]
        _ = 6 * D ^ 2 * ∫ ω, S ω ^ 2 ∂P := integral_const_mul _ _
        _ ≤ 6 * D ^ 2 * v := mul_le_mul_of_nonneg_left hS2_le (by positivity)
    have hSY3_le : ∫ ω, 4 * S ω * Y ω ^ 3 ∂P ≤ D ^ 2 * v + 4 * D ^ 4 := by
      have hpt : ∀ ω, 4 * S ω * Y ω ^ 3 ≤ D ^ 2 * S ω ^ 2 + 4 * D ^ 4 := fun ω ↦ by
        have habs : 4 * S ω * Y ω ^ 3 ≤ 4 * |S ω| * |Y ω| ^ 3 := by
          calc 4 * S ω * Y ω ^ 3
              ≤ |4 * S ω * Y ω ^ 3| := le_abs_self _
            _ = 4 * |S ω| * |Y ω| ^ 3 := by
                rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow]
        have hY3 : |Y ω| ^ 3 ≤ D ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (hY_bdd ω) 3
        have hamgm : 4 * |S ω| * D ^ 3 ≤ D ^ 2 * S ω ^ 2 + 4 * D ^ 4 := by
          have : 0 ≤ (|S ω| * D - 2 * D ^ 2) ^ 2 := sq_nonneg _
          have hsq : |S ω| ^ 2 = S ω ^ 2 := sq_abs (S ω)
          nlinarith
        nlinarith [abs_nonneg (S ω)]
      calc ∫ ω, 4 * S ω * Y ω ^ 3 ∂P
          ≤ ∫ ω, (D ^ 2 * S ω ^ 2 + 4 * D ^ 4) ∂P :=
            integral_mono hSY3_int ((hS2_int.const_mul _).add (integrable_const _)) hpt
        _ = D ^ 2 * (∫ ω, S ω ^ 2 ∂P) + 4 * D ^ 4 := by
            rw [integral_add (hS2_int.const_mul _) (integrable_const _),
              integral_const_mul, integral_const]
            simp
        _ ≤ D ^ 2 * v + 4 * D ^ 4 := by
            linarith [mul_le_mul_of_nonneg_left hS2_le (sq_nonneg D)]
    have hY4_le : ∫ ω, Y ω ^ 4 ∂P ≤ D ^ 4 := by
      calc ∫ ω, Y ω ^ 4 ∂P
          ≤ ∫ _, D ^ 4 ∂P := integral_mono hY4_int (integrable_const _) fun ω ↦ by
            rw [← heven4.pow_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hY_bdd ω) 4
        _ = D ^ 4 := by simp
    nlinarith [ih]

private lemma integral_mul_sq_le_mul_integral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f g : Ω → ℝ}
    (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    {Cf Cg : ℝ} (hbf : ∀ ω, |f ω| ≤ Cf) (hbg : ∀ ω, |g ω| ≤ Cg) :
    (∫ ω, f ω * g ω ∂P) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂P) * (∫ ω, g ω ^ 2 ∂P) := by
  have hf2_int : Integrable (fun ω ↦ f ω ^ 2) P :=
    integrable_of_stronglyMeasurable_bound (hf.pow 2) fun ω ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbf ω) 2
  have hg2_int : Integrable (fun ω ↦ g ω ^ 2) P :=
    integrable_of_stronglyMeasurable_bound (hg.pow 2) fun ω ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbg ω) 2
  have hfg_int : Integrable (fun ω ↦ f ω * g ω) P :=
    integrable_of_stronglyMeasurable_bound (hf.mul hg) fun ω ↦ by
      rw [abs_mul]; exact mul_le_mul (hbf ω) (hbg ω) (abs_nonneg _) (by
        have := (abs_nonneg (f ω)).trans (hbf ω); positivity)
  have hquad : ∀ t : ℝ, 0 ≤ (∫ ω, f ω ^ 2 ∂P) - 2 * t * (∫ ω, f ω * g ω ∂P) +
      t ^ 2 * (∫ ω, g ω ^ 2 ∂P) := fun t ↦ by
    have hpt : ∀ ω, (f ω - t * g ω) ^ 2 = f ω ^ 2 - 2 * t * (f ω * g ω) + t ^ 2 * g ω ^ 2 :=
      fun ω ↦ by ring
    have hnonneg : 0 ≤ ∫ ω, (f ω - t * g ω) ^ 2 ∂P :=
      integral_nonneg fun ω ↦ sq_nonneg _
    simp_rw [hpt] at hnonneg
    rw [integral_add (f := fun ω ↦ f ω ^ 2 - 2 * t * (f ω * g ω)) (g := fun ω ↦ t ^ 2 * g ω ^ 2)
        (hf2_int.sub (hfg_int.const_mul (2 * t))) (hg2_int.const_mul (t ^ 2)),
      integral_sub (f := fun ω ↦ f ω ^ 2) (g := fun ω ↦ 2 * t * (f ω * g ω))
        hf2_int (hfg_int.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnonneg
    exact hnonneg
  set A := ∫ ω, f ω ^ 2 ∂P
  set B := ∫ ω, f ω * g ω ∂P
  set C := ∫ ω, g ω ^ 2 ∂P
  have hC_nn : 0 ≤ C := integral_nonneg fun ω ↦ sq_nonneg _
  rcases hC_nn.eq_or_lt with hC0 | hC_pos
  · have hB0 : B = 0 := by
      by_contra hB_ne
      have h1 := hquad ((A + 1) / (2 * B))
      rw [← hC0, mul_zero, add_zero] at h1
      have hsimp : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by field_simp [hB_ne]
      linarith
    rw [hB0, ← hC0]; norm_num
  · have h1 := hquad (B / C)
    have hsimp : A - 2 * (B / C) * B + (B / C) ^ 2 * C = A - B ^ 2 / C := by
      field_simp [hC_pos.ne']; ring
    rw [hsimp] at h1
    have hle : B ^ 2 / C ≤ A := sub_nonneg.mp h1
    exact (div_le_iff₀ hC_pos).mp hle

/-- Fourth-moment `L¹`–`L²`–`L⁴` comparison `(∫ Y ^ 2) ^ 3 ≤ (∫ |Y|) ^ 2 * (∫ Y ^ 4)` for bounded
strongly measurable `Y`. -/
theorem integral_sq_cube_le_integral_abs_sq_mul_integral_pow_four {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : StronglyMeasurable Y) {CY : ℝ} (_hCY : 0 ≤ CY) (hbdd : ∀ ω, |Y ω| ≤ CY) :
    (∫ ω, Y ω ^ 2 ∂P) ^ 3 ≤ (∫ ω, |Y ω| ∂P) ^ 2 * (∫ ω, Y ω ^ 4 ∂P) := by
  have hYabs_sm : StronglyMeasurable (fun ω ↦ |Y ω|) := by
    simpa only [Real.norm_eq_abs] using hY.norm
  let f1 : Ω → ℝ := fun ω ↦ Real.sqrt |Y ω|
  let g1 : Ω → ℝ := fun ω ↦ Real.sqrt |Y ω| * |Y ω|
  have hf1_sm : StronglyMeasurable f1 := Real.continuous_sqrt.comp_stronglyMeasurable hYabs_sm
  have hg1_sm : StronglyMeasurable g1 := hf1_sm.mul hYabs_sm
  have hcs1 := integral_mul_sq_le_mul_integral_sq (P := P) hf1_sm hg1_sm
    (Cf := Real.sqrt CY) (Cg := Real.sqrt CY * CY)
    (fun ω ↦ by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (hbdd ω))
    (fun ω ↦ by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul (Real.sqrt_le_sqrt (hbdd ω)) (hbdd ω) (abs_nonneg _) (Real.sqrt_nonneg _))
  have hfg1 : (fun ω ↦ f1 ω * g1 ω) = fun ω ↦ Y ω ^ 2 := by
    ext ω; dsimp only [f1, g1]
    calc Real.sqrt |Y ω| * (Real.sqrt |Y ω| * |Y ω|)
        = (Real.sqrt |Y ω| ^ 2) * |Y ω| := by ring
      _ = |Y ω| * |Y ω| := by rw [Real.sq_sqrt (abs_nonneg _)]
      _ = Y ω ^ 2 := by rw [← sq, sq_abs]
  have hf1_sq : (fun ω ↦ f1 ω ^ 2) = fun ω ↦ |Y ω| := by
    ext ω; exact Real.sq_sqrt (abs_nonneg _)
  have hg1_sq : (fun ω ↦ g1 ω ^ 2) = fun ω ↦ |Y ω| ^ 3 := by
    ext ω; dsimp only [g1]
    calc (Real.sqrt |Y ω| * |Y ω|) ^ 2
        = Real.sqrt |Y ω| ^ 2 * |Y ω| ^ 2 := by ring
      _ = |Y ω| * |Y ω| ^ 2 := by rw [Real.sq_sqrt (abs_nonneg _)]
      _ = |Y ω| ^ 3 := by ring
  rw [hfg1, hf1_sq, hg1_sq] at hcs1
  have hY2_sm : StronglyMeasurable (fun ω ↦ Y ω ^ 2) := hY.pow 2
  have hcs2 := integral_mul_sq_le_mul_integral_sq (P := P) hYabs_sm hY2_sm
    (Cf := CY) (Cg := CY ^ 2) (fun ω ↦ by rw [abs_abs]; exact hbdd ω)
    (fun ω ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbdd ω) 2)
  have hfg2 : (fun ω ↦ |Y ω| * Y ω ^ 2) = fun ω ↦ |Y ω| ^ 3 := by
    ext ω; rw [← sq_abs (Y ω)]; ring
  have hf2_sq : (fun ω ↦ |Y ω| ^ 2) = fun ω ↦ Y ω ^ 2 := by
    ext ω; exact sq_abs (Y ω)
  have hg2_sq : (fun ω ↦ (Y ω ^ 2) ^ 2) = fun ω ↦ Y ω ^ 4 := by
    ext ω; ring
  rw [hfg2, hf2_sq, hg2_sq] at hcs2
  set I1 := ∫ ω, |Y ω| ∂P
  set I2 := ∫ ω, Y ω ^ 2 ∂P
  set I3 := ∫ ω, |Y ω| ^ 3 ∂P
  set I4 := ∫ ω, Y ω ^ 4 ∂P
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun ω ↦ sq_nonneg _
  rcases hI2_nn.eq_or_lt with hI2_0 | hI2_pos
  · rw [← hI2_0]; norm_num
    exact mul_nonneg (sq_nonneg _)
      (integral_nonneg fun ω ↦ Even.pow_nonneg (by decide : Even 4) (Y ω))
  · have hpow4 : I2 ^ 4 ≤ I1 ^ 2 * I4 * I2 := by
      calc I2 ^ 4 = (I2 ^ 2) ^ 2 := by ring
        _ ≤ (I1 * I3) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
        _ = I1 ^ 2 * I3 ^ 2 := by ring
        _ ≤ I1 ^ 2 * (I2 * I4) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
        _ = I1 ^ 2 * I4 * I2 := by ring
    have hpow4' : I2 ^ 3 * I2 ≤ (I1 ^ 2 * I4) * I2 := by
      linarith [show I2 ^ 4 = I2 ^ 3 * I2 by ring]
    exact le_of_mul_le_mul_right hpow4' hI2_pos

/-- Expected positive-part lower bound from zero mean, variance lower bound `(3/4) * W`, and
fourth-moment upper bound `81 * W ^ 2` (`eq:log-positive`). -/
theorem integral_max_zero_ge_of_fourth_moment {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : StronglyMeasurable Y) {CY : ℝ} (hCY : 0 ≤ CY) (hbdd : ∀ ω, |Y ω| ≤ CY)
    (hmean : ∫ ω, Y ω ∂P = 0) {W : ℝ} (hW : 0 ≤ W)
    (hvar : (3 / 4 : ℝ) * W ≤ ∫ ω, Y ω ^ 2 ∂P)
    (hfourth : ∫ ω, Y ω ^ 4 ∂P ≤ 81 * W ^ 2) :
    (Real.sqrt 3 / 48) * Real.sqrt W ≤ ∫ ω, max (Y ω) 0 ∂P := by
  have hcs := integral_sq_cube_le_integral_abs_sq_mul_integral_pow_four (P := P) hY hCY hbdd
  have hI1_nn : 0 ≤ ∫ ω, |Y ω| ∂P := integral_nonneg fun ω ↦ abs_nonneg _
  have hcube : ((3 / 4 : ℝ) * W) ^ 3 ≤ (∫ ω, |Y ω| ∂P) ^ 2 * (81 * W ^ 2) := by
    calc ((3 / 4 : ℝ) * W) ^ 3
        ≤ (∫ ω, Y ω ^ 2 ∂P) ^ 3 :=
          pow_le_pow_left₀ (mul_nonneg (by norm_num) hW) hvar 3
      _ ≤ (∫ ω, |Y ω| ∂P) ^ 2 * (∫ ω, Y ω ^ 4 ∂P) := hcs
      _ ≤ (∫ ω, |Y ω| ∂P) ^ 2 * (81 * W ^ 2) :=
          mul_le_mul_of_nonneg_left hfourth (sq_nonneg _)
  have habs_ge : (Real.sqrt 3 / 24) * Real.sqrt W ≤ ∫ ω, |Y ω| ∂P := by
    rcases hW.eq_or_lt with rfl | hW_pos
    · simp [hI1_nn]
    · have hsq_le : ((Real.sqrt 3 / 24) * Real.sqrt W) ^ 2 ≤ (∫ ω, |Y ω| ∂P) ^ 2 := by
        have hLHS : ((Real.sqrt 3 / 24) * Real.sqrt W) ^ 2 * (81 * W ^ 2) =
            ((3 / 4 : ℝ) * W) ^ 3 := by
          have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          have hsW : Real.sqrt W ^ 2 = W := Real.sq_sqrt hW
          calc ((Real.sqrt 3 / 24) * Real.sqrt W) ^ 2 * (81 * W ^ 2)
              = (Real.sqrt 3 ^ 2 / 576) * Real.sqrt W ^ 2 * (81 * W ^ 2) := by ring
            _ = (3 / 576) * W * (81 * W ^ 2) := by rw [hs3, hsW]
            _ = ((3 / 4 : ℝ) * W) ^ 3 := by ring
        have hpos81 : 0 < 81 * W ^ 2 := by positivity
        nlinarith
      nlinarith [show 0 ≤ (Real.sqrt 3 / 24) * Real.sqrt W by positivity]
  have hY_int : Integrable Y P := integrable_of_stronglyMeasurable_bound hY hbdd
  have hYabs_sm : StronglyMeasurable (fun ω ↦ |Y ω|) := by
    simpa only [Real.norm_eq_abs] using hY.norm
  have hYabs_int : Integrable (fun ω ↦ |Y ω|) P :=
    integrable_of_stronglyMeasurable_bound hYabs_sm fun ω ↦ by
      rw [abs_abs]; exact hbdd ω
  have hpos_id : ∫ ω, max (Y ω) 0 ∂P = (∫ ω, |Y ω| ∂P) / 2 := by
    have hpt : (fun ω ↦ max (Y ω) 0) = fun ω ↦ (|Y ω| + Y ω) / 2 := by
      ext ω
      rcases le_total (Y ω) 0 with h | h
      · rw [max_eq_right h, abs_of_nonpos h]; ring
      · rw [max_eq_left h, abs_of_nonneg h]; ring
    rw [hpt, integral_div, integral_add hYabs_int hY_int, hmean, add_zero]
  linarith

/-- Full martingale positive-part fluctuation lower bound (`eq:log-positive`): for bounded
martingale differences `|X s ω| ≤ (3 / 2) * γ * w s` with `∫ (∑ s < N, X s)^2 ≥ (3 / 4) * W`
and `W ≥ (η ^ 2 / 16) * Real.log T`, we have
`𝔼[(∑ s < N, X s)_+] ≥ logLowerConst * η * √(log T)`. -/
theorem integral_martingaleSum_max_zero_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hmd : IsMartingaleDifference X ℱ P) {w : ℕ → ℝ} (hw : ∀ s, 0 ≤ w s)
    {γ η : ℝ} (hγ : 0 ≤ γ) (hη : 0 ≤ η) (N T : ℕ) (hT : 1 ≤ T)
    (hbdd : ∀ s ω, |X s ω| ≤ (3 / 2 : ℝ) * γ * w s)
    (hvar : (3 / 4 : ℝ) * (γ ^ 2 * ∑ s ∈ Finset.range N, w s ^ 2) ≤
      ∫ ω, martingaleSum X N ω ^ 2 ∂P)
    (hharm : (η ^ 2 / 16) * Real.log (T : ℝ) ≤ γ ^ 2 * ∑ s ∈ Finset.range N, w s ^ 2) :
    logLowerConst * η * Real.sqrt (Real.log (T : ℝ)) ≤
      ∫ ω, max (martingaleSum X N ω) 0 ∂P := by
  let d : ℕ → ℝ := fun s ↦ (3 / 2 : ℝ) * γ * w s
  have hd : ∀ s, 0 ≤ d s := fun s ↦ mul_nonneg (mul_nonneg (by norm_num) hγ) (hw s)
  set W : ℝ := γ ^ 2 * ∑ s ∈ Finset.range N, w s ^ 2
  have hW : 0 ≤ W := mul_nonneg (sq_nonneg γ) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hV : ∑ s ∈ Finset.range N, d s ^ 2 = (9 / 4 : ℝ) * W := by
    dsimp only [d, W]
    have hsq : ∀ s, ((3 / 2 : ℝ) * γ * w s) ^ 2 = (9 / 4 : ℝ) * γ ^ 2 * w s ^ 2 := fun s ↦ by ring
    simp_rw [hsq]
    rw [← Finset.mul_sum]; ring
  have hfourth : ∫ ω, martingaleSum X N ω ^ 4 ∂P ≤ 81 * W ^ 2 := by
    have h1 := integral_martingaleSum_pow_four_le hmd hd hbdd N
    rw [hV] at h1
    linarith [show 16 * ((9 / 4 : ℝ) * W) ^ 2 = 81 * W ^ 2 by ring]
  have hmean : ∫ ω, martingaleSum X N ω ∂P = 0 := by
    suffices h0 : ∀ m, ∫ ω, martingaleSum X m ω ∂P = 0 from h0 N
    intro m
    induction m with
    | zero => simp [martingaleSum_zero]
    | succ k ih =>
      have hk_int : Integrable (martingaleSum X k) P :=
        integrable_of_stronglyMeasurable_bound
          ((stronglyMeasurable_martingaleSum_filtration hmd.stronglyMeasurable_succ k).mono
            (ℱ.le k)) (martingaleSum_bdd hbdd k)
      have hsucc : ∀ ω, martingaleSum X (k + 1) ω = martingaleSum X k ω + X k ω :=
        fun ω ↦ martingaleSum_succ X k ω
      simp_rw [hsucc]
      rw [integral_add hk_int (hmd.integrable k), ih, zero_add, ← integral_condExp (ℱ.le k)]
      exact (integral_congr_ae (hmd.condExp_ae_eq_zero k)).trans (by simp)
  have hS_sm : StronglyMeasurable (martingaleSum X N) :=
    (stronglyMeasurable_martingaleSum_filtration hmd.stronglyMeasurable_succ N).mono (ℱ.le N)
  have hpos := integral_max_zero_ge_of_fourth_moment hS_sm
    (Finset.sum_nonneg fun s _ ↦ hd s) (martingaleSum_bdd hbdd N) hmean hW hvar hfourth
  have hlog_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast hT)
  have hsqrt_W : (η / 4) * Real.sqrt (Real.log (T : ℝ)) ≤ Real.sqrt W := by
    have hsq : ((η / 4) * Real.sqrt (Real.log (T : ℝ))) ^ 2 ≤ W := by
      rw [mul_pow, Real.sq_sqrt hlog_nn]
      linarith [show (η / 4) ^ 2 * Real.log (T : ℝ) = (η ^ 2 / 16) * Real.log (T : ℝ) by ring]
    calc (η / 4) * Real.sqrt (Real.log (T : ℝ))
        ≤ Real.sqrt (((η / 4) * Real.sqrt (Real.log (T : ℝ))) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm.le
      _ ≤ Real.sqrt W := Real.sqrt_le_sqrt hsq
  calc logLowerConst * η * Real.sqrt (Real.log (T : ℝ))
      = (Real.sqrt 3 / 48) * ((η / 4) * Real.sqrt (Real.log (T : ℝ))) := by
        rw [logLowerConst_def]; ring
    _ ≤ (Real.sqrt 3 / 48) * Real.sqrt W :=
        mul_le_mul_of_nonneg_left hsqrt_W (div_nonneg (Real.sqrt_nonneg 3) (by norm_num))
    _ ≤ ∫ ω, max (martingaleSum X N ω) 0 ∂P := hpos

end MartingaleFluctuation

/-! ### Product probability spaces, coordinate filtrations, and sum/asymptotic helpers -/

section ProductSpaces

/-- Uniform probability measure on `[0, 1]` used for each query draw in `thm:log-lb`. -/
def logLowerStepMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

instance instIsProbabilityMeasureLogLowerStepMeasure :
    IsProbabilityMeasure logLowerStepMeasure where
  measure_univ := by simp [logLowerStepMeasure, Real.volume_Icc]

/-- Infinite product probability measure on `ℕ → ℝ` with uniform `[0, 1]` coordinates. -/
def logLowerProb : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ logLowerStepMeasure)

instance instIsProbabilityMeasureLogLowerProb : IsProbabilityMeasure logLowerProb := by
  dsimp only [logLowerProb]; infer_instance

/-- Fair Rademacher probability measure on `Bool` (`1/2` on `true` and `1/2` on `false`). -/
def rademacherStepMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.count

theorem rademacherStepMeasure_def :
    rademacherStepMeasure = (1 / 2 : ℝ≥0∞) • Measure.count := rfl

instance instIsProbabilityMeasureRademacherStepMeasure :
    IsProbabilityMeasure rademacherStepMeasure where
  measure_univ := by
    rw [rademacherStepMeasure_def, smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_bool]
    norm_num; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Infinite product probability measure on `ℕ → Bool` with i.i.d. fair Rademacher draws. -/
def rademacherProb : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ rademacherStepMeasure)

instance instIsProbabilityMeasureRademacherProb : IsProbabilityMeasure rademacherProb := by
  dsimp only [rademacherProb]; infer_instance

/-- Coordinate `σ`-algebra generated by the `k`-th draw on `ℕ → Ω₀`. -/
abbrev coordSigma {Ω₀ : Type*} [MeasurableSpace Ω₀] (k : ℕ) :
    MeasurableSpace (ℕ → Ω₀) :=
  MeasurableSpace.comap (fun ω : ℕ → Ω₀ ↦ ω k) inferInstance

/-- Past `σ`-algebra generated by draws `0, …, t - 1` on `ℕ → Ω₀`. -/
abbrev coordPastSigma {Ω₀ : Type*} [MeasurableSpace Ω₀] (t : ℕ) :
    MeasurableSpace (ℕ → Ω₀) :=
  ⨆ k ∈ Finset.range t, coordSigma k

lemma coordSigma_le {Ω₀ : Type*} [MeasurableSpace Ω₀] (k : ℕ) :
    coordSigma (Ω₀ := Ω₀) k ≤ MeasurableSpace.pi :=
  (measurable_pi_apply k).comap_le

lemma coordPastSigma_le {Ω₀ : Type*} [MeasurableSpace Ω₀] (t : ℕ) :
    coordPastSigma (Ω₀ := Ω₀) t ≤ MeasurableSpace.pi :=
  iSup₂_le fun k _ ↦ coordSigma_le k

lemma coordPastSigma_mono {Ω₀ : Type*} [MeasurableSpace Ω₀] {s t : ℕ} (hst : s ≤ t) :
    coordPastSigma (Ω₀ := Ω₀) s ≤ coordPastSigma (Ω₀ := Ω₀) t := by
  refine iSup₂_mono' fun k hk ↦ ⟨k, ?_, le_rfl⟩
  rw [Finset.mem_range] at hk ⊢; omega

lemma coordSigma_le_coordPastSigma_succ {Ω₀ : Type*} [MeasurableSpace Ω₀] (t : ℕ) :
    coordSigma (Ω₀ := Ω₀) t ≤ coordPastSigma (Ω₀ := Ω₀) (t + 1) :=
  le_iSup₂ (f := fun k _ ↦ coordSigma (Ω₀ := Ω₀) k) t
    (Finset.mem_range.mpr (Nat.lt_succ_self t))

lemma indep_coordSigma_coordPastSigma {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀] (t : ℕ) :
    Indep (coordSigma t) (coordPastSigma t) (Measure.infinitePi (fun _ : ℕ ↦ μ₀)) := by
  have hind : iIndep (coordSigma (Ω₀ := Ω₀)) (Measure.infinitePi (fun _ : ℕ ↦ μ₀)) :=
    iIndepFun_infinitePi (X := fun _ (u : Ω₀) ↦ u) (fun _ ↦ measurable_id)
  have hdisj : Disjoint ({t} : Set ℕ) (Finset.range t : Set ℕ) :=
    Set.disjoint_singleton_left.mpr (by simp)
  have hsup := indep_iSup_of_disjoint (fun k ↦ coordSigma_le k) hind hdisj
  rwa [_root_.iSup_singleton] at hsup

lemma logLowerProb_coord_le (t : ℕ) {r : ℝ} (_hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    logLowerProb {ω : ℕ → ℝ | ω t ≤ r} = ENNReal.ofReal r := by
  have hmp : MeasurePreserving (Function.eval t) logLowerProb logLowerStepMeasure :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ logLowerStepMeasure) t
  have hpre : (Function.eval t) ⁻¹' Set.Iic r = {ω : ℕ → ℝ | ω t ≤ r} := rfl
  rw [← hpre, hmp.measure_preimage measurableSet_Iic.nullMeasurableSet,
    logLowerStepMeasure, Measure.restrict_apply measurableSet_Iic]
  have hinter : Set.Iic r ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 r := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun ⟨hxr, hx0, _⟩ ↦ ⟨hx0, hxr⟩, fun ⟨hx0, hxr⟩ ↦ ⟨hxr, hx0, hxr.trans hr1⟩⟩
  rw [hinter, Real.volume_Icc, sub_zero]

lemma setIntegral_indicator_coord_le (t : ℕ) {p : (ℕ → ℝ) → ℝ}
    (hp_meas : Measurable[coordPastSigma t] p)
    (hp0 : ∀ ω, 0 ≤ p ω) (hp1 : ∀ ω, p ω ≤ 1)
    {s : Set (ℕ → ℝ)} (hs : MeasurableSet[coordPastSigma t] s) :
    ∫ ω in s, Set.indicator {ω' | ω' t ≤ p ω'} (fun _ ↦ (1 : ℝ)) ω ∂logLowerProb =
      ∫ ω in s, p ω ∂logLowerProb := by
  have hP_eval : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ A : Set (ℕ → ℝ),
      MeasurableSet[coordPastSigma t] A →
      ∫ ω in A, Set.indicator {ω' | ω' t ≤ r} (fun _ ↦ (1 : ℝ)) ω ∂logLowerProb =
        r * logLowerProb.real A := by
    intro r hr0 hr1 A hA
    have hAr_m1 : MeasurableSet[coordSigma t] {ω' : ℕ → ℝ | ω' t ≤ r} :=
      ⟨Set.Iic r, measurableSet_Iic, rfl⟩
    have hAr_top : MeasurableSet {ω' : ℕ → ℝ | ω' t ≤ r} := coordSigma_le t _ hAr_m1
    have hind := indep_coordSigma_coordPastSigma logLowerStepMeasure t
    rw [Indep_iff] at hind
    have hind_eq : logLowerProb ({ω' : ℕ → ℝ | ω' t ≤ r} ∩ A) =
        logLowerProb {ω' : ℕ → ℝ | ω' t ≤ r} * logLowerProb A := hind _ _ hAr_m1 hA
    rw [integral_indicator hAr_top, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Measure.real, Measure.restrict_apply hAr_top, hind_eq,
      logLowerProb_coord_le t hr0 hr1, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr0]
  have hp_top : Measurable p := hp_meas.mono (coordPastSigma_le t) le_rfl
  have hind_set : MeasurableSet {ω' : ℕ → ℝ | ω' t ≤ p ω'} :=
    measurableSet_le (measurable_pi_apply t) hp_top
  have hp_int : IntegrableOn p s logLowerProb :=
    (Integrable.of_bound hp_top.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hp0 ω)]; exact hp1 ω)).integrableOn
  have hind_int :
      IntegrableOn (Set.indicator {ω' | ω' t ≤ p ω'} (fun _ ↦ (1 : ℝ))) s logLowerProb :=
    (Integrable.of_bound (aestronglyMeasurable_const.indicator hind_set) 1
      (Eventually.of_forall fun ω ↦ by by_cases hω : ω t ≤ p ω <;> simp [hω])).integrableOn
  have hdiff_bound : ∀ n : ℕ,
      |∫ ω in s, Set.indicator {ω' | ω' t ≤ p ω'} (fun _ ↦ (1 : ℝ)) ω ∂logLowerProb -
        ∫ ω in s, p ω ∂logLowerProb| ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
    intro n
    set N : ℕ := n + 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    let kFn : (ℕ → ℝ) → ℕ := fun ω ↦ Nat.floor ((N : ℝ) * p ω)
    have hk_meas : Measurable[coordPastSigma t] kFn :=
      (Monotone.measurable Nat.floor_mono).comp (measurable_const.mul hp_meas)
    have hk_le_N : ∀ ω, kFn ω ≤ N := fun ω ↦ Nat.floor_le_of_le (by nlinarith [hp1 ω])
    let fiber : ℕ → Set (ℕ → ℝ) := fun k ↦ s ∩ {ω | kFn ω = k}
    have hfiber_m2 : ∀ k, MeasurableSet[coordPastSigma t] (fiber k) := fun k ↦
      hs.inter (hk_meas (measurableSet_singleton k))
    have hfiber_top : ∀ k, MeasurableSet (fiber k) := fun k ↦ coordPastSigma_le t _ (hfiber_m2 k)
    have hdisj : Set.PairwiseDisjoint (Finset.range (N + 1) : Set ℕ) fiber := fun i _ j _ hij ↦ by
      rw [Function.onFun, Set.disjoint_left]; exact fun ω hωi hωj ↦ hij (hωi.2.symm.trans hωj.2)
    have hunion : (⋃ k ∈ Finset.range (N + 1), fiber k) = s := by
      ext ω
      simp only [fiber, Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, _, hωs, _⟩ ↦ hωs, fun hωs ↦ ⟨kFn ω, Nat.lt_succ_of_le (hk_le_N ω), hωs, rfl⟩⟩
    have hsum_ind :
        ∫ ω in s, Set.indicator {ω' | ω' t ≤ p ω'} (fun _ ↦ (1 : ℝ)) ω ∂logLowerProb =
          ∑ k ∈ Finset.range (N + 1),
            ∫ ω in fiber k, Set.indicator {ω' | ω' t ≤ p ω'} (fun _ ↦ (1 : ℝ)) ω ∂logLowerProb := by
      rw [← hunion]; exact integral_biUnion_finset (Finset.range (N + 1)) (fun k _ ↦ hfiber_top k)
        hdisj fun k hk ↦ hind_int.mono_set
          (hunion ▸ Set.subset_biUnion_of_mem (u := fiber) (Finset.mem_coe.mpr hk))
    have hsum_p :
        ∫ ω in s, p ω ∂logLowerProb =
          ∑ k ∈ Finset.range (N + 1), ∫ ω in fiber k, p ω ∂logLowerProb := by
      rw [← hunion]; exact integral_biUnion_finset (Finset.range (N + 1)) (fun k _ ↦ hfiber_top k)
        hdisj fun k hk ↦ hp_int.mono_set
          (hunion ▸ Set.subset_biUnion_of_mem (u := fiber) (Finset.mem_coe.mpr hk))
    have hterm_diff : ∀ k ∈ Finset.range (N + 1),
        |∫ ω in fiber k, Set.indicator {ω' | ω' t ≤ p ω'} (fun _ ↦ (1 : ℝ)) ω ∂logLowerProb -
          ∫ ω in fiber k, p ω ∂logLowerProb| ≤
          (1 / (N : ℝ)) * logLowerProb.real (fiber k) := by
      intro k hk
      have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      set lo : ℝ := (k : ℝ) / (N : ℝ)
      set hi : ℝ := min 1 (((k + 1 : ℕ) : ℝ) / (N : ℝ))
      have hlo0 : 0 ≤ lo := by positivity
      have hlo1 : lo ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hk_le)
      have hhi0 : 0 ≤ hi := le_min zero_le_one (by positivity)
      have hhi1 : hi ≤ 1 := min_le_left 1 _
      have hhi_sub_lo : hi - lo ≤ 1 / (N : ℝ) := by
        have h1 := sub_le_sub_right (min_le_right 1 (((k + 1 : ℕ) : ℝ) / (N : ℝ))) lo
        have h2 : ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
          push_cast; field_simp [hN_pos.ne']; ring
        linarith
      have hp_between : ∀ ω ∈ fiber k, lo ≤ p ω ∧ p ω ≤ hi := fun ω hω ↦ by
        have hfl : Nat.floor ((N : ℝ) * p ω) = k := hω.2
        have hfl_le : (k : ℝ) ≤ p ω * (N : ℝ) := by
          rw [mul_comm, ← hfl]; exact Nat.floor_le (mul_nonneg hN_pos.le (hp0 ω))
        have hlt_fl : p ω * (N : ℝ) < ((k + 1 : ℕ) : ℝ) := by
          have := Nat.lt_floor_add_one ((N : ℝ) * p ω)
          rw [hfl] at this; rw [mul_comm]; exact_mod_cast this
        exact ⟨(div_le_iff₀ hN_pos).mpr hfl_le, le_min (hp1 ω) ((le_div_iff₀ hN_pos).mpr hlt_fl.le)⟩
      have hind_lo_le :
          lo * logLowerProb.real (fiber k) ≤
            ∫ ω in fiber k, Set.indicator {ω' | ω' t ≤ p ω'} (fun _ ↦ (1 : ℝ)) ω ∂logLowerProb := by
        rw [← hP_eval lo hlo0 hlo1 (fiber k) (hfiber_m2 k)]
        refine setIntegral_mono_on
          ((Integrable.of_bound (aestronglyMeasurable_const.indicator
            (coordSigma_le t _ ⟨Set.Iic lo, measurableSet_Iic, rfl⟩)) 1
            (Eventually.of_forall fun ω ↦ by by_cases hω : ω t ≤ lo <;> simp [hω])).integrableOn)
          (hind_int.mono_set Set.inter_subset_left) (hfiber_top k) fun ω hω ↦ ?_
        by_cases hωlo : ω t ≤ lo
        · have hωp : ω t ≤ p ω := hωlo.trans (hp_between ω hω).1; simp [hωlo, hωp]
        · rw [Set.indicator_of_notMem hωlo]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      have hind_le_hi :
          ∫ ω in fiber k, Set.indicator {ω' | ω' t ≤ p ω'} (fun _ ↦ (1 : ℝ)) ω ∂logLowerProb ≤
            hi * logLowerProb.real (fiber k) := by
        rw [← hP_eval hi hhi0 hhi1 (fiber k) (hfiber_m2 k)]
        refine setIntegral_mono_on
          (hind_int.mono_set Set.inter_subset_left)
          ((Integrable.of_bound (aestronglyMeasurable_const.indicator
            (coordSigma_le t _ ⟨Set.Iic hi, measurableSet_Iic, rfl⟩)) 1
            (Eventually.of_forall fun ω ↦ by by_cases hω : ω t ≤ hi <;> simp [hω])).integrableOn)
          (hfiber_top k) fun ω hω ↦ ?_
        by_cases hωp : ω t ≤ p ω
        · have hωhi : ω t ≤ hi := hωp.trans (hp_between ω hω).2; simp [hωp, hωhi]
        · rw [Set.indicator_of_notMem hωp]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      have hp_lo_le : lo * logLowerProb.real (fiber k) ≤ ∫ ω in fiber k, p ω ∂logLowerProb := by
        have hmono := setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
          (hp_int.mono_set Set.inter_subset_left) (hfiber_top k) fun ω hω ↦ (hp_between ω hω).1
        simpa [smul_eq_mul, mul_comm] using hmono
      have hp_le_hi : ∫ ω in fiber k, p ω ∂logLowerProb ≤ hi * logLowerProb.real (fiber k) := by
        have hmono := setIntegral_mono_on (hp_int.mono_set Set.inter_subset_left)
          (integrableOn_const (measure_ne_top _ _)) (hfiber_top k) fun ω hω ↦ (hp_between ω hω).2
        simpa [smul_eq_mul, mul_comm] using hmono
      rw [abs_le]
      have hmul_sub : (hi - lo) * logLowerProb.real (fiber k) ≤
          (1 / (N : ℝ)) * logLowerProb.real (fiber k) :=
        mul_le_mul_of_nonneg_right hhi_sub_lo ENNReal.toReal_nonneg
      constructor <;> linarith
    have hsum_meas :
        ∑ k ∈ Finset.range (N + 1), logLowerProb.real (fiber k) = logLowerProb.real s := by
      have hmeas_union := measure_biUnion_finset (μ := logLowerProb) hdisj (fun k _ ↦ hfiber_top k)
      rw [← hunion, Measure.real, hmeas_union, ENNReal.toReal_sum (fun k _ ↦ measure_ne_top _ _)]
      rfl
    have hs_le_one : logLowerProb.real s ≤ 1 := by
      calc logLowerProb.real s ≤ logLowerProb.real Set.univ :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ s))
        _ = 1 := by simp [Measure.real]
    rw [hsum_ind, hsum_p, ← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.range (N + 1),
            (∫ ω in fiber k, Set.indicator {ω' | ω' t ≤ p ω'} (fun _ ↦ (1 : ℝ)) ω ∂logLowerProb -
              ∫ ω in fiber k, p ω ∂logLowerProb)|
        ≤ ∑ k ∈ Finset.range (N + 1),
            |∫ ω in fiber k, Set.indicator {ω' | ω' t ≤ p ω'} (fun _ ↦ (1 : ℝ)) ω ∂logLowerProb -
              ∫ ω in fiber k, p ω ∂logLowerProb| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (N + 1), (1 / (N : ℝ)) * logLowerProb.real (fiber k) :=
          Finset.sum_le_sum hterm_diff
      _ = (1 / (N : ℝ)) * logLowerProb.real s := by rw [← Finset.mul_sum, hsum_meas]
      _ ≤ (1 / (N : ℝ)) * 1 := mul_le_mul_of_nonneg_left hs_le_one (by positivity)
      _ = 1 / ((n + 1 : ℕ) : ℝ) := by simp [N]
  have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat
  have hzero := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hdiff_bound
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)

/-- Double-sum index swap `∑ t < M, ∑ s < t, f s = ∑ s < M - 1, (M - (s + 1)) * f s`. -/
lemma sum_range_sum_range_eq (f : ℕ → ℝ) {M : ℕ} (hM : 1 ≤ M) :
    ∑ t ∈ Finset.range M, ∑ s ∈ Finset.range t, f s =
      ∑ s ∈ Finset.range (M - 1), ((M - (s + 1) : ℕ) : ℝ) * f s := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_range_succ, ih]
    cases m with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have h1 : k + 1 + 1 - (k + 1) = 1 := by omega
      conv_rhs => rw [Finset.sum_range_succ]
      conv_lhs => enter [2]; rw [Finset.sum_range_succ]
      simp only [h1, Nat.cast_one, one_mul]
      rw [← add_assoc (G := ℝ), ← Finset.sum_add_distrib (M := ℝ)]
      congr 1
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsk : s + 1 ≤ k + 1 := by have := Finset.mem_range.mp hs; omega
      have hnat : k + 1 + 1 - (s + 1) = (k + 1 - (s + 1)) + 1 := by omega
      rw [hnat, Nat.cast_add, Nat.cast_one]; ring

/-- Asymptotic convergence `√(log T / T) → 0` as `T → ∞`. -/
lemma tendsto_sqrt_log_div_nat :
    Tendsto (fun T : ℕ ↦ Real.sqrt (Real.log (T : ℝ) / (T : ℝ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simpa only [Function.comp_def, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp (h1.comp tendsto_natCast_atTop_atTop)

/-- Asymptotic convergence `c * √(log T / T) / √(log T) → 0` as `T → ∞`. -/
lemma tendsto_const_mul_sqrt_log_div_sqrt_nat (c : ℝ) :
    Tendsto (fun T : ℕ ↦
      c * Real.sqrt (Real.log (T : ℝ) / (T : ℝ)) / Real.sqrt (Real.log (T : ℝ)))
      atTop (𝓝 0) := by
  have hlog_top : Tendsto (fun T : ℕ ↦ Real.log (T : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt_top : Tendsto (fun T : ℕ ↦ Real.sqrt (Real.log (T : ℝ))) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun B ↦ by
      obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hlog_top (max 0 B ^ 2)
      exact ⟨N, fun n hn ↦ (le_max_right 0 B).trans
        ((Real.sqrt_sq (le_max_left 0 B)).symm.trans_le (Real.sqrt_le_sqrt (hN n hn)))⟩
  simpa [div_eq_mul_inv] using
    (tendsto_sqrt_log_div_nat.const_mul c).mul (tendsto_inv_atTop_zero.comp hsqrt_top)

end ProductSpaces

end Papers.arxiv_2609_32729

end
