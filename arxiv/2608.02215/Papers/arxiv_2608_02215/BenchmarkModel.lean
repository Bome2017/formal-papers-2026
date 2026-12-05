module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximiliano Larrain Silva, Amit Acharya,
   "Solving the Dissipation Inequality not as a constitutive restriction", arXiv:2608.02215
   (v1), https://arxiv.org/abs/2608.02215v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02215.PrimalProblem
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Power-Law Benchmark Model, Smoothstep Modulation, and Elastic Gap

This module formalizes the benchmark elastoplastic bar problem of Subsection 3.1 under standard
Lean axioms, constructing the cubic Hermite smoothstep, the globally $C^1$ modulating curve, the
power-law plastic strain rate under ramp loading, the deliberate Second-Law violation on the
negative plateau, the emergence of the purely elastic gap under optimal control, and a joint
non-vacuity instantiation of the Table 2 benchmark parameters for both `m = 1` and `m = 0.1`.

## Main declarations

* `smoothStep`: Cubic Hermite smoothstep `3 * t^2 - 2 * t^3` with endpoint values, derivatives,
  monotonicity on `[0, 1]`, and range containment (`[0, 1]`).
* `modulatingCurve` and `modulatingCurveDeriv`: Piecewise-smooth modulating curve `g(τ)` and its
  continuous derivative, proving global `C^1` regularity (`ContDiff ℝ 1 modulatingCurve`) and
  range bounds `[-1 / 10, 1]`.
* `rampLoad` and `powerLawRate`: Linear ramp loading `l(t) = l₀ * t` and power-law constitutive
  plastic rate `f^c(t) = (l(t) / σ₀)^(1 / m) * (γhat * g(t / T₀))`.
* `powerLawRate_neg_on_negative_plateau` and `rampLoad_mul_powerLawRate_neg_on_negative_plateau`:
  Proof that the uncorrected constitutive rate drives `l(t) * f^c(t) < 0` on
  `[(15 / 8) * T₀, (17 / 8) * T₀]`.
* `elastic_gap_on_subthreshold_interval` and `elastic_gap_on_negative_plateau`: Emergence of
  vanishing dissipation (`s^2 = 0`), constant plastic strain (`p_t = 0`), purely elastic total
  strain rate (`u_x' = l' / E`), and strictly positive corrective control `a > 0`.
* `DimensionlessBarParameters`, `benchmarkBarParameters`, `benchmarkBarParameters_table_two_ratios`,
  `meanOnInterval`, `percentError`, `benchmark_optimal_solution_properties`, and
  `benchmark_joint_nonvacuity`: Parameter bundle for Table 2 ratios, relative percent error
  metric, and joint realization of the primal optimization and elastic-gap theorems for `m = 1`
  and `m = 1 / 10`.

## Source correspondence

Formalizes Subsection 3.1 (`\label{sec:results_sec}`, lines 446–714), Figure 2, Table 2, and
equations
`\eqref{eq:c(t)}`–`\eqref{eq:error_formula}` of `main.tex`
(`arXiv:2608.02215v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_02215

open Filter MeasureTheory Set Topology

noncomputable section

/-! ### Cubic Hermite Smoothstep -/

/-- Cubic Hermite smoothstep polynomial `S_step(t) = 3 * t^2 - 2 * t^3`. -/
@[expose] def smoothStep (t : ℝ) : ℝ :=
  3 * t ^ 2 - 2 * t ^ 3

@[simp]
theorem smoothStep_apply (t : ℝ) : smoothStep t = 3 * t ^ 2 - 2 * t ^ 3 :=
  rfl

theorem smoothStep_zero : smoothStep 0 = 0 := by
  rw [smoothStep_apply]
  norm_num

theorem smoothStep_one : smoothStep 1 = 1 := by
  rw [smoothStep_apply]
  norm_num

/-- Everywhere differentiability of `smoothStep` with derivative `6 * t * (1 - t)`. -/
theorem hasDerivAt_smoothStep (t : ℝ) : HasDerivAt smoothStep (6 * t * (1 - t)) t := by
  have h1 : HasDerivAt (fun x : ℝ => 3 * x ^ 2) (3 * ((2 : ℕ) * t ^ (2 - 1))) t :=
    (hasDerivAt_pow 2 t).const_mul 3
  have h2 : HasDerivAt (fun x : ℝ => 2 * x ^ 3) (2 * ((3 : ℕ) * t ^ (3 - 1))) t :=
    (hasDerivAt_pow 3 t).const_mul 2
  have hsub : HasDerivAt (fun x : ℝ => 3 * x ^ 2 - 2 * x ^ 3) (6 * t * (1 - t)) t := by
    convert h1.sub h2 using 1
    norm_num
    ring
  have hfun : smoothStep = fun x : ℝ => 3 * x ^ 2 - 2 * x ^ 3 := funext smoothStep_apply
  rwa [hfun]

theorem deriv_smoothStep (t : ℝ) : deriv smoothStep t = 6 * t * (1 - t) :=
  (hasDerivAt_smoothStep t).deriv

theorem deriv_smoothStep_zero : deriv smoothStep 0 = 0 := by
  rw [deriv_smoothStep]
  norm_num

theorem deriv_smoothStep_one : deriv smoothStep 1 = 0 := by
  rw [deriv_smoothStep]
  norm_num

/-- `smoothStep` is strictly increasing on `[0, 1]`. -/
theorem smoothStep_strictMonoOn : StrictMonoOn smoothStep (Icc 0 1) := by
  intro a ha b hb hab
  rw [smoothStep_apply, smoothStep_apply]
  have hdiff :
      (3 * b ^ 2 - 2 * b ^ 3) - (3 * a ^ 2 - 2 * a ^ 3) =
        (b - a) * (2 * a * (1 - a) + 2 * b * (1 - b) + a * (1 - b) + b * (1 - a)) := by
    ring
  have h1 : 0 ≤ a * (1 - a) := mul_nonneg ha.1 (sub_nonneg.mpr ha.2)
  have h2 : 0 ≤ b * (1 - b) := mul_nonneg hb.1 (sub_nonneg.mpr hb.2)
  have h3 : 0 ≤ a * (1 - b) := mul_nonneg ha.1 (sub_nonneg.mpr hb.2)
  have h4 : 0 < b * (1 - a) :=
    mul_pos (lt_of_le_of_lt ha.1 hab) (sub_pos.mpr (lt_of_lt_of_le hab hb.2))
  have hpos :
      0 < (b - a) * (2 * a * (1 - a) + 2 * b * (1 - b) + a * (1 - b) + b * (1 - a)) :=
    mul_pos (sub_pos.mpr hab) (by linarith)
  linarith

/-- `smoothStep` is monotone increasing on `[0, 1]`. -/
theorem smoothStep_monotoneOn : MonotoneOn smoothStep (Icc 0 1) :=
  smoothStep_strictMonoOn.monotoneOn

/-- For `t ∈ [0, 1]`, `smoothStep t ∈ [0, 1]`. -/
theorem smoothStep_mem_Icc {t : ℝ} (ht : t ∈ Icc 0 1) : smoothStep t ∈ Icc 0 1 :=
  ⟨smoothStep_zero ▸ smoothStep_monotoneOn ⟨le_rfl, zero_le_one⟩ ht ht.1,
    smoothStep_one ▸ smoothStep_monotoneOn ht ⟨zero_le_one, le_rfl⟩ ht.2⟩

/-! ### Piecewise-Smooth Modulating Function `modulatingCurve` -/

/-- Piecewise-smooth dimensionless modulating function `g(τ)`:
equal to `1` on `(-∞, 7 / 4]` and `(9 / 4, ∞)`, `-1 / 10` on `(15 / 8, 17 / 8]`, and transitioning
via `smoothStep` on `(7 / 4, 15 / 8]` and `(17 / 8, 9 / 4]`. -/
@[expose] def modulatingCurve (τ : ℝ) : ℝ :=
  if τ ≤ 7 / 4 then 1
  else if τ ≤ 15 / 8 then 1 - (11 / 10) * smoothStep ((τ - 7 / 4) / (1 / 8))
  else if τ ≤ 17 / 8 then -(1 / 10)
  else if τ ≤ 9 / 4 then -(1 / 10) + (11 / 10) * smoothStep ((τ - 17 / 8) / (1 / 8))
  else 1

@[simp]
theorem modulatingCurve_apply (τ : ℝ) :
    modulatingCurve τ =
      if τ ≤ 7 / 4 then 1
      else if τ ≤ 15 / 8 then 1 - (11 / 10) * smoothStep ((τ - 7 / 4) / (1 / 8))
      else if τ ≤ 17 / 8 then -(1 / 10)
      else if τ ≤ 9 / 4 then -(1 / 10) + (11 / 10) * smoothStep ((τ - 17 / 8) / (1 / 8))
      else 1 :=
  rfl

/-- Explicit continuous derivative of `modulatingCurve`. -/
@[expose] def modulatingCurveDeriv (τ : ℝ) : ℝ :=
  if 7 / 4 < τ ∧ τ ≤ 15 / 8 then
    -(44 / 5) * (6 * ((τ - 7 / 4) / (1 / 8)) * (1 - (τ - 7 / 4) / (1 / 8)))
  else if 17 / 8 < τ ∧ τ ≤ 9 / 4 then
    (44 / 5) * (6 * ((τ - 17 / 8) / (1 / 8)) * (1 - (τ - 17 / 8) / (1 / 8)))
  else 0

@[simp]
theorem modulatingCurveDeriv_apply (τ : ℝ) :
    modulatingCurveDeriv τ =
      if 7 / 4 < τ ∧ τ ≤ 15 / 8 then
        -(44 / 5) * (6 * ((τ - 7 / 4) / (1 / 8)) * (1 - (τ - 7 / 4) / (1 / 8)))
      else if 17 / 8 < τ ∧ τ ≤ 9 / 4 then
        (44 / 5) * (6 * ((τ - 17 / 8) / (1 / 8)) * (1 - (τ - 17 / 8) / (1 / 8)))
      else 0 :=
  rfl

theorem modulatingCurve_of_le {τ : ℝ} (hτ : τ ≤ 7 / 4) : modulatingCurve τ = 1 := by
  rw [modulatingCurve_apply]
  split_ifs
  rfl

theorem modulatingCurve_of_mem_Icc_left {τ : ℝ} (hτ : τ ∈ Icc (7 / 4) (15 / 8)) :
    modulatingCurve τ = 1 - (11 / 10) * smoothStep ((τ - 7 / 4) / (1 / 8)) := by
  rcases hτ.1.eq_or_lt with rfl | hgt
  · rw [modulatingCurve_of_le le_rfl]
    norm_num [smoothStep_zero]
  · rw [modulatingCurve_apply]
    split_ifs <;> first | rfl | linarith [hτ.2]

theorem modulatingCurve_on_neg_plateau {τ : ℝ} (hτ : τ ∈ Icc (15 / 8) (17 / 8)) :
    modulatingCurve τ = -(1 / 10) := by
  rcases hτ.1.eq_or_lt with rfl | hgt
  · rw [modulatingCurve_of_mem_Icc_left ⟨by norm_num, le_rfl⟩]
    have hu : ((15 / 8 : ℝ) - 7 / 4) / (1 / 8) = 1 := by norm_num
    rw [hu, smoothStep_one]
    norm_num
  · rw [modulatingCurve_apply]
    split_ifs <;> first | rfl | linarith [hτ.2]

theorem modulatingCurve_of_mem_Icc_right {τ : ℝ} (hτ : τ ∈ Icc (17 / 8) (9 / 4)) :
    modulatingCurve τ = -(1 / 10) + (11 / 10) * smoothStep ((τ - 17 / 8) / (1 / 8)) := by
  rcases hτ.1.eq_or_lt with rfl | hgt
  · rw [modulatingCurve_on_neg_plateau ⟨by norm_num, le_rfl⟩]
    norm_num [smoothStep_zero]
  · rw [modulatingCurve_apply]
    split_ifs <;> first | rfl | linarith [hτ.2]

theorem modulatingCurve_of_ge {τ : ℝ} (hτ : 9 / 4 ≤ τ) : modulatingCurve τ = 1 := by
  rcases hτ.eq_or_lt with rfl | hgt
  · rw [modulatingCurve_of_mem_Icc_right ⟨by norm_num, le_rfl⟩]
    have hu : ((9 / 4 : ℝ) - 17 / 8) / (1 / 8) = 1 := by norm_num
    rw [hu, smoothStep_one]
    norm_num
  · rw [modulatingCurve_apply]
    split_ifs <;> first | rfl | linarith

/-- Global range bounds `-1 / 10 ≤ modulatingCurve τ ≤ 1` for all `τ : ℝ`. -/
theorem modulatingCurve_mem_Icc (τ : ℝ) :
    -(1 / 10) ≤ modulatingCurve τ ∧ modulatingCurve τ ≤ 1 := by
  by_cases h1 : τ ≤ 7 / 4
  · rw [modulatingCurve_of_le h1]
    norm_num
  · by_cases h2 : τ ≤ 15 / 8
    · have ht : τ ∈ Icc (7 / 4) (15 / 8) := ⟨(not_le.mp h1).le, h2⟩
      have hu : (τ - 7 / 4) / (1 / 8) ∈ Icc 0 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hs := smoothStep_mem_Icc hu
      rw [modulatingCurve_of_mem_Icc_left ht]
      constructor <;> linarith [hs.1, hs.2]
    · by_cases h3 : τ ≤ 17 / 8
      · rw [modulatingCurve_on_neg_plateau ⟨(not_le.mp h2).le, h3⟩]
        norm_num
      · by_cases h4 : τ ≤ 9 / 4
        · have ht : τ ∈ Icc (17 / 8) (9 / 4) := ⟨(not_le.mp h3).le, h4⟩
          have hu : (τ - 17 / 8) / (1 / 8) ∈ Icc 0 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have hs := smoothStep_mem_Icc hu
          rw [modulatingCurve_of_mem_Icc_right ht]
          constructor <;> linarith [hs.1, hs.2]
        · rw [modulatingCurve_of_ge (not_le.mp h4).le]
          norm_num

private lemma modulatingCurveDeriv_of_le {τ : ℝ} (hτ : τ ≤ 7 / 4) :
    modulatingCurveDeriv τ = 0 := by
  rw [modulatingCurveDeriv_apply]
  split_ifs with ha hb
  · exfalso; linarith [ha.1]
  · exfalso; linarith [hb.1]
  · rfl

private lemma modulatingCurveDeriv_on_neg_plateau {τ : ℝ} (hτ : τ ∈ Icc (15 / 8) (17 / 8)) :
    modulatingCurveDeriv τ = 0 := by
  rcases hτ.1.eq_or_lt with rfl | hgt
  · rw [modulatingCurveDeriv_apply]
    split_ifs with ha hb
    · norm_num
    · exfalso; linarith [hb.1]
    · rfl
  · rw [modulatingCurveDeriv_apply]
    split_ifs with ha hb
    · exfalso; linarith [ha.2]
    · exfalso; linarith [hb.1, hτ.2]
    · rfl

private lemma modulatingCurveDeriv_of_ge {τ : ℝ} (hτ : 9 / 4 ≤ τ) :
    modulatingCurveDeriv τ = 0 := by
  rcases hτ.eq_or_lt with rfl | hgt
  · rw [modulatingCurveDeriv_apply]
    split_ifs with ha hb
    · exfalso; linarith [ha.2]
    · norm_num
    · rfl
  · rw [modulatingCurveDeriv_apply]
    split_ifs with ha hb
    · exfalso; linarith [ha.2]
    · exfalso; linarith [hb.2]
    · rfl

private lemma hasDerivAt_leftTransition (τ : ℝ) :
    HasDerivAt (fun x : ℝ => 1 - (11 / 10) * smoothStep ((x - 7 / 4) / (1 / 8)))
      (-(44 / 5) * (6 * ((τ - 7 / 4) / (1 / 8)) * (1 - (τ - 7 / 4) / (1 / 8)))) τ := by
  have hlin : HasDerivAt (fun x : ℝ => (x - 7 / 4) / (1 / 8)) (1 / (1 / 8)) τ :=
    ((hasDerivAt_id τ).sub_const (7 / 4)).div_const (1 / 8)
  have hcomp := (hasDerivAt_smoothStep ((τ - 7 / 4) / (1 / 8))).comp τ hlin
  have hmul : HasDerivAt (fun x : ℝ => 1 - (11 / 10) * smoothStep ((x - 7 / 4) / (1 / 8)))
      (-(11 / 10 *
        (6 * ((τ - 7 / 4) / (1 / 8)) * (1 - (τ - 7 / 4) / (1 / 8)) * (1 / (1 / 8))))) τ :=
    (hcomp.const_mul (11 / 10)).const_sub 1
  convert hmul using 1
  ring

private lemma hasDerivAt_rightTransition (τ : ℝ) :
    HasDerivAt (fun x : ℝ => -(1 / 10) + (11 / 10) * smoothStep ((x - 17 / 8) / (1 / 8)))
      ((44 / 5) * (6 * ((τ - 17 / 8) / (1 / 8)) * (1 - (τ - 17 / 8) / (1 / 8)))) τ := by
  have hlin : HasDerivAt (fun x : ℝ => (x - 17 / 8) / (1 / 8)) (1 / (1 / 8)) τ :=
    ((hasDerivAt_id τ).sub_const (17 / 8)).div_const (1 / 8)
  have hcomp := (hasDerivAt_smoothStep ((τ - 17 / 8) / (1 / 8))).comp τ hlin
  have hmul : HasDerivAt
      (fun x : ℝ => -(1 / 10) + (11 / 10) * smoothStep ((x - 17 / 8) / (1 / 8)))
      (11 / 10 *
        (6 * ((τ - 17 / 8) / (1 / 8)) * (1 - (τ - 17 / 8) / (1 / 8)) * (1 / (1 / 8)))) τ :=
    (hcomp.const_mul (11 / 10)).const_add (-(1 / 10))
  convert hmul using 1
  ring

private lemma hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {a f' : ℝ}
    (hleft : HasDerivWithinAt f f' (Iic a) a)
    (hright : HasDerivWithinAt f f' (Ici a) a) :
    HasDerivAt f f' a := by
  have hu := hleft.union hright
  rw [Iic_union_Ici] at hu
  exact hasDerivWithinAt_univ.mp hu

/-- `modulatingCurve` is everywhere differentiable with explicit derivative
`modulatingCurveDeriv`. -/
theorem hasDerivAt_modulatingCurve (τ : ℝ) :
    HasDerivAt modulatingCurve (modulatingCurveDeriv τ) τ := by
  rcases lt_trichotomy τ (7 / 4) with h1 | rfl | h1
  · rw [modulatingCurveDeriv_of_le h1.le]
    have heq : modulatingCurve =ᶠ[𝓝 τ] fun _ => (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds h1] with x hx
      exact modulatingCurve_of_le hx.le
    exact (hasDerivAt_const τ (1 : ℝ)).congr_of_eventuallyEq heq
  · rw [modulatingCurveDeriv_of_le le_rfl]
    refine hasDerivAt_of_Iic_Ici ?_ ?_
    · refine (hasDerivAt_const (7 / 4 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr ?_
        (modulatingCurve_of_le le_rfl)
      intro x hx
      exact modulatingCurve_of_le hx
    · have heq : modulatingCurve =ᶠ[𝓝[≥] (7 / 4 : ℝ)]
          fun x => 1 - (11 / 10) * smoothStep ((x - 7 / 4) / (1 / 8)) := by
        filter_upwards [Icc_mem_nhdsGE (by norm_num : (7 / 4 : ℝ) < 15 / 8)] with x hx
        exact modulatingCurve_of_mem_Icc_left hx
      have hpoly : HasDerivAt (fun x : ℝ => 1 - (11 / 10) * smoothStep ((x - 7 / 4) / (1 / 8)))
          0 (7 / 4) := by
        simpa using hasDerivAt_leftTransition (7 / 4)
      exact hpoly.hasDerivWithinAt.congr_of_eventuallyEq heq
        (by rw [modulatingCurve_of_le le_rfl]; norm_num [smoothStep_zero])
  · rcases lt_trichotomy τ (15 / 8) with h2 | rfl | h2
    · rw [modulatingCurveDeriv_apply, ite_eq_left_iff.mpr (fun h => absurd ⟨h1, h2.le⟩ h)]
      have heq : modulatingCurve =ᶠ[𝓝 τ]
          fun x => 1 - (11 / 10) * smoothStep ((x - 7 / 4) / (1 / 8)) := by
        filter_upwards [Ioo_mem_nhds h1 h2] with x hx
        exact modulatingCurve_of_mem_Icc_left ⟨hx.1.le, hx.2.le⟩
      exact (hasDerivAt_leftTransition τ).congr_of_eventuallyEq heq
    · rw [modulatingCurveDeriv_on_neg_plateau ⟨le_rfl, by norm_num⟩]
      refine hasDerivAt_of_Iic_Ici ?_ ?_
      · have heq : modulatingCurve =ᶠ[𝓝[≤] (15 / 8 : ℝ)]
            fun x => 1 - (11 / 10) * smoothStep ((x - 7 / 4) / (1 / 8)) := by
          filter_upwards [Icc_mem_nhdsLE (by norm_num : (7 / 4 : ℝ) < 15 / 8)] with x hx
          exact modulatingCurve_of_mem_Icc_left hx
        have hpoly : HasDerivAt
            (fun x : ℝ => 1 - (11 / 10) * smoothStep ((x - 7 / 4) / (1 / 8))) 0 (15 / 8) := by
          convert hasDerivAt_leftTransition (15 / 8) using 1
          norm_num
        exact hpoly.hasDerivWithinAt.congr_of_eventuallyEq heq
          (by rw [modulatingCurve_on_neg_plateau ⟨le_rfl, by norm_num⟩]
              have hu : ((15 / 8 : ℝ) - 7 / 4) / (1 / 8) = 1 := by norm_num
              rw [hu, smoothStep_one]
              norm_num)
      · have heq : modulatingCurve =ᶠ[𝓝[≥] (15 / 8 : ℝ)] fun _ => (-(1 / 10) : ℝ) := by
          filter_upwards [Icc_mem_nhdsGE (by norm_num : (15 / 8 : ℝ) < 17 / 8)] with x hx
          exact modulatingCurve_on_neg_plateau hx
        exact (hasDerivAt_const (15 / 8 : ℝ) (-(1 / 10) : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
          heq (modulatingCurve_on_neg_plateau ⟨le_rfl, by norm_num⟩)
    · rcases lt_trichotomy τ (17 / 8) with h3 | rfl | h3
      · rw [modulatingCurveDeriv_on_neg_plateau ⟨h2.le, h3.le⟩]
        have heq : modulatingCurve =ᶠ[𝓝 τ] fun _ => (-(1 / 10) : ℝ) := by
          filter_upwards [Ioo_mem_nhds h2 h3] with x hx
          exact modulatingCurve_on_neg_plateau ⟨hx.1.le, hx.2.le⟩
        exact (hasDerivAt_const τ (-(1 / 10) : ℝ)).congr_of_eventuallyEq heq
      · rw [modulatingCurveDeriv_on_neg_plateau ⟨by norm_num, le_rfl⟩]
        refine hasDerivAt_of_Iic_Ici ?_ ?_
        · have heq : modulatingCurve =ᶠ[𝓝[≤] (17 / 8 : ℝ)] fun _ => (-(1 / 10) : ℝ) := by
            filter_upwards [Icc_mem_nhdsLE (by norm_num : (15 / 8 : ℝ) < 17 / 8)] with x hx
            exact modulatingCurve_on_neg_plateau hx
          exact (hasDerivAt_const (17 / 8 : ℝ)
            (-(1 / 10) : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
            heq (modulatingCurve_on_neg_plateau ⟨by norm_num, le_rfl⟩)
        · have heq : modulatingCurve =ᶠ[𝓝[≥] (17 / 8 : ℝ)]
              fun x => -(1 / 10) + (11 / 10) * smoothStep ((x - 17 / 8) / (1 / 8)) := by
            filter_upwards [Icc_mem_nhdsGE (by norm_num : (17 / 8 : ℝ) < 9 / 4)] with x hx
            exact modulatingCurve_of_mem_Icc_right hx
          have hpoly : HasDerivAt
              (fun x : ℝ => -(1 / 10) + (11 / 10) * smoothStep ((x - 17 / 8) / (1 / 8)))
              0 (17 / 8) := by
            simpa using hasDerivAt_rightTransition (17 / 8)
          exact hpoly.hasDerivWithinAt.congr_of_eventuallyEq heq
            (by rw [modulatingCurve_on_neg_plateau ⟨by norm_num, le_rfl⟩]
                norm_num [smoothStep_zero])
      · rcases lt_trichotomy τ (9 / 4) with h4 | rfl | h4
        · rw [modulatingCurveDeriv_apply, ite_eq_right_iff.mpr (fun h => by linarith [h.2]),
            ite_eq_left_iff.mpr (fun h => absurd ⟨h3, h4.le⟩ h)]
          have heq : modulatingCurve =ᶠ[𝓝 τ]
              fun x => -(1 / 10) + (11 / 10) * smoothStep ((x - 17 / 8) / (1 / 8)) := by
            filter_upwards [Ioo_mem_nhds h3 h4] with x hx
            exact modulatingCurve_of_mem_Icc_right ⟨hx.1.le, hx.2.le⟩
          exact (hasDerivAt_rightTransition τ).congr_of_eventuallyEq heq
        · rw [modulatingCurveDeriv_of_ge le_rfl]
          refine hasDerivAt_of_Iic_Ici ?_ ?_
          · have heq : modulatingCurve =ᶠ[𝓝[≤] (9 / 4 : ℝ)]
                fun x => -(1 / 10) + (11 / 10) * smoothStep ((x - 17 / 8) / (1 / 8)) := by
              filter_upwards [Icc_mem_nhdsLE (by norm_num : (17 / 8 : ℝ) < 9 / 4)] with x hx
              exact modulatingCurve_of_mem_Icc_right hx
            have hpoly : HasDerivAt
                (fun x : ℝ => -(1 / 10) + (11 / 10) * smoothStep ((x - 17 / 8) / (1 / 8)))
                0 (9 / 4) := by
              convert hasDerivAt_rightTransition (9 / 4) using 1
              norm_num
            exact hpoly.hasDerivWithinAt.congr_of_eventuallyEq heq
              (by rw [modulatingCurve_of_ge le_rfl]
                  have hu : ((9 / 4 : ℝ) - 17 / 8) / (1 / 8) = 1 := by norm_num
                  rw [hu, smoothStep_one]
                  norm_num)
          · refine (hasDerivAt_const (9 / 4 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr ?_
              (modulatingCurve_of_ge le_rfl)
            intro x hx
            exact modulatingCurve_of_ge hx
        · rw [modulatingCurveDeriv_of_ge h4.le]
          have heq : modulatingCurve =ᶠ[𝓝 τ] fun _ => (1 : ℝ) := by
            filter_upwards [Ioi_mem_nhds h4] with x hx
            exact modulatingCurve_of_ge hx.le
          exact (hasDerivAt_const τ (1 : ℝ)).congr_of_eventuallyEq heq

theorem deriv_modulatingCurve (τ : ℝ) : deriv modulatingCurve τ = modulatingCurveDeriv τ :=
  (hasDerivAt_modulatingCurve τ).deriv

theorem differentiable_modulatingCurve : Differentiable ℝ modulatingCurve :=
  fun τ => (hasDerivAt_modulatingCurve τ).differentiableAt

theorem continuous_modulatingCurve : Continuous modulatingCurve :=
  differentiable_modulatingCurve.continuous

private lemma modulatingCurveDeriv_eq_max (τ : ℝ) :
    modulatingCurveDeriv τ =
      -(44 / 5) * max 0 (6 * ((τ - 7 / 4) / (1 / 8)) * (1 - (τ - 7 / 4) / (1 / 8))) +
        (44 / 5) * max 0 (6 * ((τ - 17 / 8) / (1 / 8)) * (1 - (τ - 17 / 8) / (1 / 8))) := by
  have h1_nonpos : ∀ h : ¬(7 / 4 ≤ τ ∧ τ ≤ 15 / 8),
      6 * ((τ - 7 / 4) / (1 / 8)) * (1 - (τ - 7 / 4) / (1 / 8)) ≤ 0 := by
    intro h
    by_cases ha : τ < 7 / 4
    · nlinarith
    · have hb : 15 / 8 < τ := by
        by_contra hb
        exact h ⟨not_lt.mp ha, not_lt.mp hb⟩
      nlinarith
  have h2_nonpos : ∀ h : ¬(17 / 8 ≤ τ ∧ τ ≤ 9 / 4),
      6 * ((τ - 17 / 8) / (1 / 8)) * (1 - (τ - 17 / 8) / (1 / 8)) ≤ 0 := by
    intro h
    by_cases ha : τ < 17 / 8
    · nlinarith
    · have hb : 9 / 4 < τ := by
        by_contra hb
        exact h ⟨not_lt.mp ha, not_lt.mp hb⟩
      nlinarith
  rw [modulatingCurveDeriv_apply]
  split_ifs with ha hb
  · have hm1 : 0 ≤ 6 * ((τ - 7 / 4) / (1 / 8)) * (1 - (τ - 7 / 4) / (1 / 8)) := by
      nlinarith [ha.1, ha.2]
    have hm2 : 6 * ((τ - 17 / 8) / (1 / 8)) * (1 - (τ - 17 / 8) / (1 / 8)) ≤ 0 :=
      h2_nonpos (fun h => by linarith [ha.2, h.1])
    rw [max_eq_right hm1, max_eq_left hm2]
    ring
  · have hm1 : 6 * ((τ - 7 / 4) / (1 / 8)) * (1 - (τ - 7 / 4) / (1 / 8)) ≤ 0 :=
      h1_nonpos (fun h => by linarith [hb.1, h.2])
    have hm2 : 0 ≤ 6 * ((τ - 17 / 8) / (1 / 8)) * (1 - (τ - 17 / 8) / (1 / 8)) := by
      nlinarith [hb.1, hb.2]
    rw [max_eq_left hm1, max_eq_right hm2]
    ring
  · have hm1 : 6 * ((τ - 7 / 4) / (1 / 8)) * (1 - (τ - 7 / 4) / (1 / 8)) ≤ 0 := by
      by_cases h0 : τ = 7 / 4
      · subst h0; norm_num
      · exact h1_nonpos (fun h => ha ⟨lt_of_le_of_ne h.1 (Ne.symm h0), h.2⟩)
    have hm2 : 6 * ((τ - 17 / 8) / (1 / 8)) * (1 - (τ - 17 / 8) / (1 / 8)) ≤ 0 := by
      by_cases h0 : τ = 17 / 8
      · subst h0; norm_num
      · exact h2_nonpos (fun h => hb ⟨lt_of_le_of_ne h.1 (Ne.symm h0), h.2⟩)
    rw [max_eq_left hm1, max_eq_left hm2]
    ring

/-- Global continuity of `modulatingCurveDeriv`. -/
theorem continuous_modulatingCurveDeriv : Continuous modulatingCurveDeriv := by
  have hfun : modulatingCurveDeriv = fun τ : ℝ =>
      -(44 / 5) * max 0 (6 * ((τ - 7 / 4) / (1 / 8)) * (1 - (τ - 7 / 4) / (1 / 8))) +
        (44 / 5) * max 0 (6 * ((τ - 17 / 8) / (1 / 8)) * (1 - (τ - 17 / 8) / (1 / 8))) :=
    funext modulatingCurveDeriv_eq_max
  rw [hfun]
  fun_prop

/-- Global `C^1` regularity of `modulatingCurve`. -/
theorem contDiff_one_modulatingCurve : ContDiff ℝ 1 modulatingCurve := by
  rw [contDiff_one_iff_deriv]
  refine ⟨differentiable_modulatingCurve, ?_⟩
  simpa only [show deriv modulatingCurve = modulatingCurveDeriv from funext deriv_modulatingCurve]
    using continuous_modulatingCurveDeriv

/-! ### Power-Law Constitutive Response and Deliberate Second-Law Violation -/

/-- Monotonically increasing applied ramp traction `l(t) = l₀ * t` (`\eqref{eq:c(t)}`). -/
@[expose] def rampLoad (l₀ t : ℝ) : ℝ :=
  l₀ * t

@[simp]
theorem rampLoad_apply (l₀ t : ℝ) : rampLoad l₀ t = l₀ * t :=
  rfl

theorem hasDerivAt_rampLoad (l₀ t : ℝ) : HasDerivAt (rampLoad l₀) l₀ t := by
  have h : HasDerivAt (fun x : ℝ => l₀ * x) (l₀ * 1) t := (hasDerivAt_id t).const_mul l₀
  rw [mul_one] at h
  exact h

/-- Power-law prescribed plastic strain rate
`f^c(t) = (l(t) / σ₀)^(1 / m) * (γhat * g(t / T₀))`
(`\eqref{eq:fc_generic}`–`\eqref{eq:c(t)dim}`). -/
@[expose] def powerLawRate (σ₀ m γhat T₀ l₀ t : ℝ) : ℝ :=
  (rampLoad l₀ t / σ₀) ^ (1 / m) * (γhat * modulatingCurve (t / T₀))

@[simp]
theorem powerLawRate_apply (σ₀ m γhat T₀ l₀ t : ℝ) :
    powerLawRate σ₀ m γhat T₀ l₀ t =
      (rampLoad l₀ t / σ₀) ^ (1 / m) * (γhat * modulatingCurve (t / T₀)) :=
  rfl

theorem continuous_powerLawRate {σ₀ m γhat T₀ l₀ : ℝ} (hm : 0 < m) :
    Continuous (powerLawRate σ₀ m γhat T₀ l₀) := by
  unfold powerLawRate rampLoad
  refine Continuous.mul ?_ ?_
  · refine Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (div_nonneg zero_le_one hm.le))
  · exact continuous_const.mul (continuous_modulatingCurve.comp (continuous_id.div_const T₀))

theorem powerLawRate_zero {σ₀ m γhat T₀ l₀ : ℝ} (hm : 0 < m) :
    powerLawRate σ₀ m γhat T₀ l₀ 0 = 0 := by
  rw [powerLawRate_apply, rampLoad_apply, mul_zero, zero_div,
    Real.zero_rpow (one_div_ne_zero hm.ne'), zero_mul]

/-- On the negative plateau `t ∈ [(15 / 8) * T₀, (17 / 8) * T₀]`, the uncorrected power-law
constitutive plastic rate is strictly negative. -/
theorem powerLawRate_neg_on_negative_plateau {T₀ l₀ σ₀ γhat m t : ℝ}
    (hT₀ : 0 < T₀) (hl₀ : 0 < l₀) (hσ₀ : 0 < σ₀) (hγhat : 0 < γhat) (_hm : 0 < m)
    (ht : t ∈ Icc ((15 / 8) * T₀) ((17 / 8) * T₀)) :
    powerLawRate σ₀ m γhat T₀ l₀ t < 0 := by
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
  have hτ : t / T₀ ∈ Icc (15 / 8) (17 / 8) :=
    ⟨(le_div_iff₀ hT₀).mpr ht.1, (div_le_iff₀ hT₀).mpr ht.2⟩
  have hmod : modulatingCurve (t / T₀) = -(1 / 10) := modulatingCurve_on_neg_plateau hτ
  have hpow : 0 < (rampLoad l₀ t / σ₀) ^ (1 / m) :=
    Real.rpow_pos_of_pos (div_pos (mul_pos hl₀ ht_pos) hσ₀) (1 / m)
  have hcoef : γhat * modulatingCurve (t / T₀) < 0 := by
    rw [hmod]
    nlinarith
  rw [powerLawRate_apply]
  exact mul_neg_of_pos_of_neg hpow hcoef

/-- Deliberate Second-Law violation without correction (`l(t) * f^c(t) < 0`) on the negative
plateau `[(15 / 8) * T₀, (17 / 8) * T₀]`. -/
theorem rampLoad_mul_powerLawRate_neg_on_negative_plateau {T₀ l₀ σ₀ γhat m t : ℝ}
    (hT₀ : 0 < T₀) (hl₀ : 0 < l₀) (hσ₀ : 0 < σ₀) (hγhat : 0 < γhat) (hm : 0 < m)
    (ht : t ∈ Icc ((15 / 8) * T₀) ((17 / 8) * T₀)) :
    rampLoad l₀ t * powerLawRate σ₀ m γhat T₀ l₀ t < 0 := by
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
  have hl_pos : 0 < rampLoad l₀ t := mul_pos hl₀ ht_pos
  have hfc_neg : powerLawRate σ₀ m γhat T₀ l₀ t < 0 :=
    powerLawRate_neg_on_negative_plateau hT₀ hl₀ hσ₀ hγhat hm ht
  exact constitutive_rate_violates_second_law hl_pos hfc_neg

/-! ### Emergence of the Elastic Gap -/

/-- Under positive loading `l(t) > 0`, the optimal dissipation density `(1 / 2) * s^2` vanishes
if and only if the optimal plastic strain rate vanishes. -/
theorem optimalSlackSq_eq_zero_iff_optimalPlasticRate_eq_zero {l fc cs ca : ℝ} (hl : 0 < l) :
    optimalSlackSq l fc cs ca = 0 ↔ optimalPlasticRate l fc cs ca = 0 := by
  rw [optimalPlasticRate_eq_div hl]
  constructor
  · intro h
    rw [h, zero_div]
  · intro h
    exact (div_eq_zero_iff.mp h).resolve_right (mul_ne_zero two_ne_zero hl.ne')

/-- General emergence of the elastic gap on any subthreshold open interval `(t₁, t₂)` where
`f^c(t) < (c_s / c_a) * l(t)`: the optimal dissipation slack and plastic strain rate vanish, `p` is
constant on `(t₁, t₂)`, the total strain rate equals `l'(t) / E` (yielding elastic slope
`dσ / du_x = E`), and whenever `f^c(t) < 0` the corrective control `a^*(t)` is strictly positive. -/
theorem elastic_gap_on_subthreshold_interval {ca cs E t₁ t₂ : ℝ}
    (hca : 0 < ca) (hcs : 0 < cs) (hE : E ≠ 0) {l fc p l' : ℝ → ℝ}
    (hl_pos : ∀ t ∈ Ioo t₁ t₂, 0 < l t)
    (hsub : ∀ t ∈ Ioo t₁ t₂, fc t < (cs / ca) * l t)
    (hl_deriv : ∀ t ∈ Ioo t₁ t₂, HasDerivAt l (l' t) t)
    (hp_deriv : ∀ t ∈ Ioo t₁ t₂,
      HasDerivAt p (optimalPlasticRate (l t) (fc t) cs ca) t) :
    (∀ t ∈ Ioo t₁ t₂, 0 < (cs / ca) * l t) ∧
      (∀ t ∈ Ioo t₁ t₂, optimalSlackSq (l t) (fc t) cs ca = 0) ∧
      (∀ t ∈ Ioo t₁ t₂, optimalPlasticRate (l t) (fc t) cs ca = 0) ∧
      (∀ t ∈ Ioo t₁ t₂, HasDerivAt p 0 t) ∧
      (∀ s ∈ Ioo t₁ t₂, ∀ t ∈ Ioo t₁ t₂, p s = p t) ∧
      (∀ t ∈ Ioo t₁ t₂, HasDerivAt (fun τ => l τ / E + p τ) (l' t / E) t) ∧
      (∀ t ∈ Ioo t₁ t₂, E * (l' t / E) = l' t) ∧
      (∀ t ∈ Ioo t₁ t₂, fc t < 0 → 0 < optimalControl (l t) (fc t) cs ca) := by
  have hthresh : ∀ t ∈ Ioo t₁ t₂, 0 < (cs / ca) * l t := fun t ht =>
    mul_pos (div_pos hcs hca) (hl_pos t ht)
  have hs2 : ∀ t ∈ Ioo t₁ t₂, optimalSlackSq (l t) (fc t) cs ca = 0 := fun t ht =>
    optimalSlackSq_of_lt (sub_lt_zero.mpr (hsub t ht)) (hl_pos t ht)
  have hpr : ∀ t ∈ Ioo t₁ t₂, optimalPlasticRate (l t) (fc t) cs ca = 0 := fun t ht =>
    (optimalSlackSq_eq_zero_iff_optimalPlasticRate_eq_zero (hl_pos t ht)).mp (hs2 t ht)
  have hp0 : ∀ t ∈ Ioo t₁ t₂, HasDerivAt p 0 t := fun t ht => by
    simpa only [hpr t ht] using hp_deriv t ht
  have hpconst : ∀ s ∈ Ioo t₁ t₂, ∀ t ∈ Ioo t₁ t₂, p s = p t := fun s hs t ht =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun z hz => (hp0 z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hp0 z hz).deriv) hs ht
  have hu : ∀ t ∈ Ioo t₁ t₂, HasDerivAt (fun τ => l τ / E + p τ) (l' t / E) t := fun t ht => by
    have hsum := ((hl_deriv t ht).div_const E).fun_add (hp0 t ht)
    rwa [add_zero] at hsum
  have hslope : ∀ t ∈ Ioo t₁ t₂, E * (l' t / E) = l' t := fun t _ => by
    field_simp [hE]
  have ha : ∀ t ∈ Ioo t₁ t₂, fc t < 0 → 0 < optimalControl (l t) (fc t) cs ca := by
    intro t ht hfc
    rw [optimalControl_eq_div_sub (hl_pos t ht), hs2 t ht, zero_div, zero_sub]
    exact neg_pos.mpr hfc
  exact ⟨hthresh, hs2, hpr, hp0, hpconst, hu, hslope, ha⟩

/-- Specialization of `elastic_gap_on_subthreshold_interval` to the power-law benchmark model on
the negative-plateau open interval `((15 / 8) * T₀, (17 / 8) * T₀)`. -/
theorem elastic_gap_on_negative_plateau {T₀ l₀ σ₀ γhat m ca cs E : ℝ}
    (hT₀ : 0 < T₀) (hl₀ : 0 < l₀) (hσ₀ : 0 < σ₀) (hγhat : 0 < γhat) (hm : 0 < m)
    (hca : 0 < ca) (hcs : 0 < cs) (hE : E ≠ 0) {p : ℝ → ℝ}
    (hp_deriv : ∀ t ∈ Ioo ((15 / 8) * T₀) ((17 / 8) * T₀),
      HasDerivAt p
        (optimalPlasticRate (rampLoad l₀ t) (powerLawRate σ₀ m γhat T₀ l₀ t) cs ca) t) :
    (∀ t ∈ Ioo ((15 / 8) * T₀) ((17 / 8) * T₀),
      optimalSlackSq (rampLoad l₀ t) (powerLawRate σ₀ m γhat T₀ l₀ t) cs ca = 0) ∧
      (∀ t ∈ Ioo ((15 / 8) * T₀) ((17 / 8) * T₀),
        optimalPlasticRate (rampLoad l₀ t) (powerLawRate σ₀ m γhat T₀ l₀ t) cs ca = 0) ∧
      (∀ t ∈ Ioo ((15 / 8) * T₀) ((17 / 8) * T₀),
        0 < optimalControl (rampLoad l₀ t) (powerLawRate σ₀ m γhat T₀ l₀ t) cs ca) ∧
      (∀ t ∈ Ioo ((15 / 8) * T₀) ((17 / 8) * T₀), HasDerivAt p 0 t) ∧
      (∀ s ∈ Ioo ((15 / 8) * T₀) ((17 / 8) * T₀),
        ∀ t ∈ Ioo ((15 / 8) * T₀) ((17 / 8) * T₀), p s = p t) ∧
      (∀ t ∈ Ioo ((15 / 8) * T₀) ((17 / 8) * T₀),
        HasDerivAt (fun τ => rampLoad l₀ τ / E + p τ) (l₀ / E) t) := by
  have hl_pos : ∀ t ∈ Ioo ((15 / 8) * T₀) ((17 / 8) * T₀), 0 < rampLoad l₀ t := by
    intro t ht
    exact mul_pos hl₀ (lt_of_lt_of_le (by positivity) ht.1.le)
  have hfc_neg : ∀ t ∈ Ioo ((15 / 8) * T₀) ((17 / 8) * T₀),
      powerLawRate σ₀ m γhat T₀ l₀ t < 0 := fun t ht =>
    powerLawRate_neg_on_negative_plateau hT₀ hl₀ hσ₀ hγhat hm (Ioo_subset_Icc_self ht)
  have hsub : ∀ t ∈ Ioo ((15 / 8) * T₀) ((17 / 8) * T₀),
      powerLawRate σ₀ m γhat T₀ l₀ t < (cs / ca) * rampLoad l₀ t := fun t ht =>
    lt_trans (hfc_neg t ht) (mul_pos (div_pos hcs hca) (hl_pos t ht))
  have hl_deriv : ∀ t ∈ Ioo ((15 / 8) * T₀) ((17 / 8) * T₀), HasDerivAt (rampLoad l₀) l₀ t :=
    fun t _ => hasDerivAt_rampLoad l₀ t
  rcases elastic_gap_on_subthreshold_interval hca hcs hE hl_pos hsub hl_deriv hp_deriv with
    ⟨_, hs2, hpr, hp0, hpconst, hu, _, ha⟩
  exact ⟨hs2, hpr, fun t ht => ha t ht (hfc_neg t ht), hp0, hpconst, hu⟩

/-- Time-domain mean `(1 / T) * ∫_0^T f(τ) dτ` on `[0, T]`. -/
@[expose] def meanOnInterval (T : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ τ in (0 : ℝ)..T, f τ) / T

@[simp]
theorem meanOnInterval_apply (T : ℝ) (f : ℝ → ℝ) :
    meanOnInterval T f = (∫ τ in (0 : ℝ)..T, f τ) / T :=
  rfl

/-- Hybrid relative/mean-normalized percent error `v_e(t)` (`\eqref{eq:error_formula}`) comparing
an approximate value `v` against a reference value `vr` with time-domain mean `meanVr`. -/
@[expose] def percentError (v vr meanVr : ℝ) : ℝ :=
  if |vr| ≤ 1 / 1000 then ((v - vr) / meanVr) * 100 else ((v - vr) / vr) * 100

@[simp]
theorem percentError_apply (v vr meanVr : ℝ) :
    percentError v vr meanVr =
      if |vr| ≤ 1 / 1000 then ((v - vr) / meanVr) * 100 else ((v - vr) / vr) * 100 :=
  rfl

theorem percentError_self (vr meanVr : ℝ) : percentError vr vr meanVr = 0 := by
  simp [percentError]

/-! ### Table 2 Benchmark Parameters and Joint Non-Vacuity -/

/-- Physical and auxiliary penalty parameters for the dimensionless bar benchmark. -/
@[ext]
structure DimensionlessBarParameters where
  /-- Characteristic time scale `T₀ > 0`. -/
  T₀ : ℝ
  /-- Initial yield stress scale `σ₀ > 0`. -/
  σ₀ : ℝ
  /-- Applied axial loading rate `l₀ > 0`. -/
  l₀ : ℝ
  /-- Young's modulus `E > 0`. -/
  E : ℝ
  /-- Reference plastic strain rate `γhat > 0`. -/
  γhat : ℝ
  /-- Auxiliary penalty weight `c_p > 0` for plastic strain. -/
  cp : ℝ
  /-- Auxiliary penalty weight `c_s > 0` for dissipation slack. -/
  cs : ℝ
  /-- Auxiliary penalty weight `c_a > 0` for constitutive correction. -/
  ca : ℝ
  /-- Power-law rate-sensitivity exponent `m > 0`. -/
  m : ℝ
  hT₀ : 0 < T₀
  hσ₀ : 0 < σ₀
  hl₀ : 0 < l₀
  hE : 0 < E
  hγhat : 0 < γhat
  hcp : 0 < cp
  hcs : 0 < cs
  hca : 0 < ca
  hm : 0 < m

/-- Concrete benchmark realization of Table 2 with unit reference scales
`T₀ = 1`, `σ₀ = 1`, `l₀ = 1` and given rate sensitivity `m > 0`. -/
@[expose] def benchmarkBarParameters (m : ℝ) (hm : 0 < m) : DimensionlessBarParameters where
  T₀ := 1
  σ₀ := 1
  l₀ := 1
  E := 1000
  γhat := 1 / 1000
  cp := 1000
  cs := 1000
  ca := 10 ^ 15
  m := m
  hT₀ := zero_lt_one
  hσ₀ := zero_lt_one
  hl₀ := zero_lt_one
  hE := by norm_num
  hγhat := by norm_num
  hcp := by norm_num
  hcs := by norm_num
  hca := by positivity
  hm := hm

@[simp]
theorem benchmarkBarParameters_apply (m : ℝ) (hm : 0 < m) :
    benchmarkBarParameters m hm =
      { T₀ := 1, σ₀ := 1, l₀ := 1, E := 1000, γhat := 1 / 1000, cp := 1000, cs := 1000,
        ca := 10 ^ 15, m := m, hT₀ := zero_lt_one, hσ₀ := zero_lt_one, hl₀ := zero_lt_one,
        hE := by norm_num, hγhat := by norm_num, hcp := by norm_num, hcs := by norm_num,
        hca := by positivity, hm := hm } :=
  rfl

/-- Verification of all dimensionless ratios in Table 2, line 472, and
line 629 for `benchmarkBarParameters m hm`. -/
theorem benchmarkBarParameters_table_two_ratios (m : ℝ) (hm : 0 < m) :
    let p := benchmarkBarParameters m hm
    p.E / p.σ₀ = 1000 ∧
      p.γhat * p.T₀ = 1 / 1000 ∧
      p.cp / p.σ₀ = 1000 ∧
      p.cs / p.T₀ = 1000 ∧
      p.ca / (p.σ₀ * p.T₀ ^ 2) = 10 ^ 15 ∧
      p.T₀ * p.l₀ / p.σ₀ = 1 ∧
      (p.cs * p.σ₀) / (p.ca * p.γhat) = 10 ^ (-9 : ℤ) := by
  intro p
  dsimp [p, benchmarkBarParameters]
  norm_num

/-- Optimal plastic strain trajectory `p(t) = p₀ + ∫_0^t p_t^*(τ) dτ` for the power-law
benchmark problem. -/
@[expose] def benchmarkOptimalPlasticStrain (p : DimensionlessBarParameters) (p₀ t : ℝ) : ℝ :=
  p₀ + ∫ τ in (0 : ℝ)..t,
    optimalPlasticRate (rampLoad p.l₀ τ) (powerLawRate p.σ₀ p.m p.γhat p.T₀ p.l₀ τ) p.cs p.ca

@[simp]
theorem benchmarkOptimalPlasticStrain_apply (p : DimensionlessBarParameters) (p₀ t : ℝ) :
    benchmarkOptimalPlasticStrain p p₀ t =
      p₀ + ∫ τ in (0 : ℝ)..t,
        optimalPlasticRate (rampLoad p.l₀ τ) (powerLawRate p.σ₀ p.m p.γhat p.T₀ p.l₀ τ) p.cs p.ca :=
  rfl

/-- Optimal slack field `s^*(t) = √(s^2(t))` for the power-law benchmark problem. -/
@[expose] def benchmarkOptimalSlack (p : DimensionlessBarParameters) (t : ℝ) : ℝ :=
  Real.sqrt (optimalSlackSq (rampLoad p.l₀ t) (powerLawRate p.σ₀ p.m p.γhat p.T₀ p.l₀ t) p.cs p.ca)

@[simp]
theorem benchmarkOptimalSlack_apply (p : DimensionlessBarParameters) (t : ℝ) :
    benchmarkOptimalSlack p t =
      Real.sqrt
        (optimalSlackSq (rampLoad p.l₀ t) (powerLawRate p.σ₀ p.m p.γhat p.T₀ p.l₀ t) p.cs p.ca) :=
  rfl

/-- Optimal corrective control `a^*(t)` for the power-law benchmark problem. -/
@[expose] def benchmarkOptimalControl (p : DimensionlessBarParameters) (t : ℝ) : ℝ :=
  optimalControl (rampLoad p.l₀ t) (powerLawRate p.σ₀ p.m p.γhat p.T₀ p.l₀ t) p.cs p.ca

@[simp]
theorem benchmarkOptimalControl_apply (p : DimensionlessBarParameters) (t : ℝ) :
    benchmarkOptimalControl p t =
      optimalControl (rampLoad p.l₀ t) (powerLawRate p.σ₀ p.m p.γhat p.T₀ p.l₀ t) p.cs p.ca :=
  rfl

/-- Total axial strain `u_x(t) = l(t) / E + p(t)` for the power-law benchmark problem. -/
@[expose] def benchmarkTotalStrain (p : DimensionlessBarParameters) (p₀ t : ℝ) : ℝ :=
  rampLoad p.l₀ t / p.E + benchmarkOptimalPlasticStrain p p₀ t

@[simp]
theorem benchmarkTotalStrain_apply (p : DimensionlessBarParameters) (p₀ t : ℝ) :
    benchmarkTotalStrain p p₀ t = rampLoad p.l₀ t / p.E + benchmarkOptimalPlasticStrain p p₀ t :=
  rfl

/-- Complete analytical realization for any `DimensionlessBarParameters`: the canonical fields
`(benchmarkOptimalPlasticStrain, benchmarkOptimalSlack, benchmarkOptimalControl)` solve the
initial-value problem, satisfy the governing equations and Second Law for `t > 0`, minimize
the pointwise and integral objective on `[0, T]`, trigger an uncorrected Second-Law violation on
`[(15 / 8) * T₀, (17 / 8) * T₀]`, and exhibit the purely elastic gap on
`((15 / 8) * T₀, (17 / 8) * T₀)`. -/
theorem benchmark_optimal_solution_properties (p : DimensionlessBarParameters) (p₀ : ℝ) :
    benchmarkOptimalPlasticStrain p p₀ 0 = p₀ ∧
      (∀ t : ℝ, HasDerivAt (benchmarkOptimalPlasticStrain p p₀)
        (optimalPlasticRate (rampLoad p.l₀ t)
          (powerLawRate p.σ₀ p.m p.γhat p.T₀ p.l₀ t) p.cs p.ca) t) ∧
      (∀ t : ℝ, 0 < t →
        SatisfiesGoverningEquations (rampLoad p.l₀ t)
          (powerLawRate p.σ₀ p.m p.γhat p.T₀ p.l₀ t)
          (optimalPlasticRate (rampLoad p.l₀ t)
            (powerLawRate p.σ₀ p.m p.γhat p.T₀ p.l₀ t) p.cs p.ca)
          (benchmarkOptimalSlack p t) (benchmarkOptimalControl p t)) ∧
      (∀ t : ℝ, 0 < t → ∀ a s : ℝ,
        rampLoad p.l₀ t * (powerLawRate p.σ₀ p.m p.γhat p.T₀ p.l₀ t + a) - (1 / 2) * s ^ 2 = 0 →
        dissipationObjective p.ca p.cs (benchmarkOptimalControl p t) (benchmarkOptimalSlack p t) ≤
          dissipationObjective p.ca p.cs a s) ∧
      (∀ T : ℝ, 0 ≤ T → ∀ a s : ℝ → ℝ,
        (∀ t ∈ Icc 0 T,
          rampLoad p.l₀ t * (powerLawRate p.σ₀ p.m p.γhat p.T₀ p.l₀ t + a t) -
            (1 / 2) * s t ^ 2 = 0) →
        IntervalIntegrable
          (fun t => dissipationObjective p.ca p.cs
            (benchmarkOptimalControl p t) (benchmarkOptimalSlack p t)) volume 0 T →
        IntervalIntegrable (fun t => dissipationObjective p.ca p.cs (a t) (s t)) volume 0 T →
        ∫ t in (0 : ℝ)..T,
          dissipationObjective p.ca p.cs
            (benchmarkOptimalControl p t) (benchmarkOptimalSlack p t) ≤
          ∫ t in (0 : ℝ)..T, dissipationObjective p.ca p.cs (a t) (s t)) ∧
      (∀ t ∈ Icc ((15 / 8) * p.T₀) ((17 / 8) * p.T₀),
        powerLawRate p.σ₀ p.m p.γhat p.T₀ p.l₀ t < 0 ∧
          rampLoad p.l₀ t * powerLawRate p.σ₀ p.m p.γhat p.T₀ p.l₀ t < 0) ∧
      (∀ t ∈ Ioo ((15 / 8) * p.T₀) ((17 / 8) * p.T₀),
        benchmarkOptimalSlack p t = 0 ∧
          0 < benchmarkOptimalControl p t ∧
          HasDerivAt (benchmarkOptimalPlasticStrain p p₀) 0 t ∧
          HasDerivAt (benchmarkTotalStrain p p₀) (p.l₀ / p.E) t) ∧
      (∀ s ∈ Ioo ((15 / 8) * p.T₀) ((17 / 8) * p.T₀),
        ∀ t ∈ Ioo ((15 / 8) * p.T₀) ((17 / 8) * p.T₀),
        benchmarkOptimalPlasticStrain p p₀ s = benchmarkOptimalPlasticStrain p p₀ t) ∧
      StrictMonoOn (benchmarkTotalStrain p p₀) (Ioo ((15 / 8) * p.T₀) ((17 / 8) * p.T₀)) := by
  let fc : ℝ → ℝ := powerLawRate p.σ₀ p.m p.γhat p.T₀ p.l₀
  let r : ℝ → ℝ := fun t => optimalPlasticRate (rampLoad p.l₀ t) (fc t) p.cs p.ca
  have hr_cont : Continuous r := by
    have hfc : Continuous fc := continuous_powerLawRate p.hm
    have hl : Continuous (rampLoad p.l₀) := by
      unfold rampLoad
      fun_prop
    have hr_eq : r = fun t => max 0 (fc t - (p.cs / p.ca) * rampLoad p.l₀ t) := rfl
    rw [hr_eq]
    exact continuous_const.max (hfc.sub (continuous_const.mul hl))
  have hp0 : benchmarkOptimalPlasticStrain p p₀ 0 = p₀ := by
    simp [benchmarkOptimalPlasticStrain_apply]
  have hp_deriv : ∀ t : ℝ, HasDerivAt (benchmarkOptimalPlasticStrain p p₀) (r t) t := by
    intro t
    have hint : IntervalIntegrable r volume 0 t := hr_cont.intervalIntegrable 0 t
    have hmeas : StronglyMeasurableAtFilter r (𝓝 t) volume :=
      hr_cont.stronglyMeasurableAtFilter volume (𝓝 t)
    have hd := intervalIntegral.integral_hasDerivAt_right hint hmeas hr_cont.continuousAt
    have hfun : benchmarkOptimalPlasticStrain p p₀ = fun x => p₀ + ∫ τ in (0 : ℝ)..x, r τ :=
      funext (benchmarkOptimalPlasticStrain_apply p p₀)
    rw [hfun]
    exact hd.const_add p₀
  have hs_sq : ∀ t : ℝ,
      benchmarkOptimalSlack p t ^ 2 = optimalSlackSq (rampLoad p.l₀ t) (fc t) p.cs p.ca := by
    intro t
    rw [benchmarkOptimalSlack_apply]
    exact Real.sq_sqrt (optimalSlackSq_nonneg _ _ _ _)
  have hgov : ∀ t : ℝ, 0 < t →
      SatisfiesGoverningEquations (rampLoad p.l₀ t) (fc t) (r t)
        (benchmarkOptimalSlack p t) (benchmarkOptimalControl p t) := fun t ht =>
    optimal_satisfiesGoverningEquations (mul_pos p.hl₀ ht) (hs_sq t)
  have hpt : ∀ t : ℝ, 0 < t → ∀ a s : ℝ,
      rampLoad p.l₀ t * (fc t + a) - (1 / 2) * s ^ 2 = 0 →
      dissipationObjective p.ca p.cs (benchmarkOptimalControl p t) (benchmarkOptimalSlack p t) ≤
        dissipationObjective p.ca p.cs a s := by
    intro t ht a s hfeas
    exact (primal_pointwise_global_min p.hca (mul_pos p.hl₀ ht) hfeas (hs_sq t)).1
  have hint_min : ∀ T : ℝ, 0 ≤ T → ∀ a s : ℝ → ℝ,
      (∀ t ∈ Icc 0 T, rampLoad p.l₀ t * (fc t + a t) - (1 / 2) * s t ^ 2 = 0) →
      IntervalIntegrable
        (fun t => dissipationObjective p.ca p.cs
          (benchmarkOptimalControl p t) (benchmarkOptimalSlack p t)) volume 0 T →
      IntervalIntegrable (fun t => dissipationObjective p.ca p.cs (a t) (s t)) volume 0 T →
      ∫ t in (0 : ℝ)..T,
        dissipationObjective p.ca p.cs
          (benchmarkOptimalControl p t) (benchmarkOptimalSlack p t) ≤
        ∫ t in (0 : ℝ)..T, dissipationObjective p.ca p.cs (a t) (s t) := by
    intro T hT a s hfeas hint_opt hint_feas
    refine intervalIntegral.integral_mono_on hT hint_opt hint_feas ?_
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · have hfc0 : fc 0 = 0 := powerLawRate_zero p.hm
      have hs0 : optimalSlackSq (rampLoad p.l₀ 0) (fc 0) p.cs p.ca = 0 := by
        have hdef : optimalSlackSq (rampLoad p.l₀ 0) (fc 0) p.cs p.ca =
            max 0 (2 * (p.l₀ * 0) * (fc 0 - (p.cs / p.ca) * (p.l₀ * 0))) := rfl
        rw [hdef]
        norm_num
      have hs_opt0 : benchmarkOptimalSlack p 0 = 0 := by
        rw [benchmarkOptimalSlack_apply]
        change Real.sqrt (optimalSlackSq (rampLoad p.l₀ 0) (fc 0) p.cs p.ca) = 0
        rw [hs0, Real.sqrt_zero]
      have ha_opt0 : benchmarkOptimalControl p 0 = 0 := by
        have hdef : benchmarkOptimalControl p 0 =
            max (-fc 0) (-(p.cs / p.ca) * (p.l₀ * 0)) := rfl
        rw [hdef, hfc0]
        norm_num
      have hzero :
          dissipationObjective p.ca p.cs (benchmarkOptimalControl p 0) (benchmarkOptimalSlack p 0) =
            0 := by
        rw [hs_opt0, ha_opt0, dissipationObjective_apply]
        ring
      have hnonneg : 0 ≤ dissipationObjective p.ca p.cs (a 0) (s 0) := by
        rw [dissipationObjective_apply]
        have hca_le : 0 ≤ p.ca := p.hca.le
        have hcs_le : 0 ≤ p.cs := p.hcs.le
        positivity
      linarith
    · exact hpt t ht_pos (a t) (s t) (hfeas t ht)
  have hviol : ∀ t ∈ Icc ((15 / 8) * p.T₀) ((17 / 8) * p.T₀),
      fc t < 0 ∧ rampLoad p.l₀ t * fc t < 0 := fun t ht =>
    ⟨powerLawRate_neg_on_negative_plateau p.hT₀ p.hl₀ p.hσ₀ p.hγhat p.hm ht,
      rampLoad_mul_powerLawRate_neg_on_negative_plateau p.hT₀ p.hl₀ p.hσ₀ p.hγhat p.hm ht⟩
  rcases elastic_gap_on_negative_plateau p.hT₀ p.hl₀ p.hσ₀ p.hγhat p.hm p.hca p.hcs p.hE.ne'
      (fun t _ => hp_deriv t) with
    ⟨hs2_gap, _, ha_gap, hp0_gap, hpconst_gap, hu_gap⟩
  have hgap : ∀ t ∈ Ioo ((15 / 8) * p.T₀) ((17 / 8) * p.T₀),
      benchmarkOptimalSlack p t = 0 ∧
        0 < benchmarkOptimalControl p t ∧
        HasDerivAt (benchmarkOptimalPlasticStrain p p₀) 0 t ∧
        HasDerivAt (benchmarkTotalStrain p p₀) (p.l₀ / p.E) t := by
    intro t ht
    refine ⟨?_, ha_gap t ht, hp0_gap t ht, ?_⟩
    · rw [benchmarkOptimalSlack_apply, hs2_gap t ht, Real.sqrt_zero]
    · have hfun : benchmarkTotalStrain p p₀ =
          fun τ => rampLoad p.l₀ τ / p.E + benchmarkOptimalPlasticStrain p p₀ τ :=
        funext (benchmarkTotalStrain_apply p p₀)
      rw [hfun]
      exact hu_gap t ht
  have hu_mono :
      StrictMonoOn (benchmarkTotalStrain p p₀) (Ioo ((15 / 8) * p.T₀) ((17 / 8) * p.T₀)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_
    · exact fun t ht => ((hgap t ht).2.2.2.continuousAt.continuousWithinAt)
    · rw [isOpen_Ioo.interior_eq]
      intro t ht
      rw [(hgap t ht).2.2.2.deriv]
      exact div_pos p.hl₀ p.hE
  exact ⟨hp0, hp_deriv, hgov, hpt, hint_min, hviol, hgap, hpconst_gap, hu_mono⟩

/-- Joint non-vacuity realization for both `m = 1` (`rate-sensitive`) and `m = 1 / 10`
(`rate-insensitive`) on the Table 2 parameters: simultaneously establishes Table 2 ratios,
primal governing equations and integral optimality on `[0, 12 / 5]`, strictly positive plastic
dissipation before and after the modulation dip (`t = 1` and `t = 12 / 5`), Second-Law violation
without `a`, elastic gap on `(15 / 8, 17 / 8)`, and explicit midpoint values at `t = 2`. -/
theorem benchmark_joint_nonvacuity (p₀ : ℝ) :
    let p₁ := benchmarkBarParameters 1 zero_lt_one
    let p₂ := benchmarkBarParameters (1 / 10) (by norm_num)
    (p₁.E / p₁.σ₀ = 1000 ∧ p₁.γhat * p₁.T₀ = 1 / 1000 ∧
      p₁.cp / p₁.σ₀ = 1000 ∧ p₁.cs / p₁.T₀ = 1000 ∧
      p₁.ca / (p₁.σ₀ * p₁.T₀ ^ 2) = 10 ^ 15 ∧
      p₁.T₀ * p₁.l₀ / p₁.σ₀ = 1 ∧
      (p₁.cs * p₁.σ₀) / (p₁.ca * p₁.γhat) = 10 ^ (-9 : ℤ)) ∧
      (p₂.E / p₂.σ₀ = 1000 ∧ p₂.γhat * p₂.T₀ = 1 / 1000 ∧
        p₂.cp / p₂.σ₀ = 1000 ∧ p₂.cs / p₂.T₀ = 1000 ∧
        p₂.ca / (p₂.σ₀ * p₂.T₀ ^ 2) = 10 ^ 15 ∧
        p₂.T₀ * p₂.l₀ / p₂.σ₀ = 1 ∧
        (p₂.cs * p₂.σ₀) / (p₂.ca * p₂.γhat) = 10 ^ (-9 : ℤ)) ∧
      (0 < benchmarkOptimalSlack p₁ 1 ∧ 0 < benchmarkOptimalSlack p₁ (12 / 5)) ∧
      (0 < benchmarkOptimalSlack p₂ 1 ∧ 0 < benchmarkOptimalSlack p₂ (12 / 5)) ∧
      (powerLawRate p₁.σ₀ p₁.m p₁.γhat p₁.T₀ p₁.l₀ 2 = -(1 / 5000) ∧
        benchmarkOptimalControl p₁ 2 = 1 / 5000 ∧
        benchmarkOptimalSlack p₁ 2 = 0 ∧
        HasDerivAt (benchmarkOptimalPlasticStrain p₁ p₀) 0 2) ∧
      (powerLawRate p₂.σ₀ p₂.m p₂.γhat p₂.T₀ p₂.l₀ 2 = -(2 ^ 10 / 10000) ∧
        benchmarkOptimalControl p₂ 2 = 2 ^ 10 / 10000 ∧
        benchmarkOptimalSlack p₂ 2 = 0 ∧
        HasDerivAt (benchmarkOptimalPlasticStrain p₂ p₀) 0 2) ∧
      (∀ t ∈ Ioo (15 / 8 : ℝ) (17 / 8),
        HasDerivAt (benchmarkTotalStrain p₁ p₀) (1 / 1000) t ∧
          HasDerivAt (benchmarkTotalStrain p₂ p₀) (1 / 1000) t) ∧
      StrictMonoOn (benchmarkTotalStrain p₁ p₀) (Ioo (15 / 8 : ℝ) (17 / 8)) ∧
      StrictMonoOn (benchmarkTotalStrain p₂ p₀) (Ioo (15 / 8 : ℝ) (17 / 8)) := by
  intro p₁ p₂
  have hr₁ := benchmarkBarParameters_table_two_ratios 1 zero_lt_one
  have hr₂ := benchmarkBarParameters_table_two_ratios (1 / 10) (by norm_num)
  have hsol₁ := benchmark_optimal_solution_properties p₁ p₀
  have hsol₂ := benchmark_optimal_solution_properties p₂ p₀
  have hslack₁_1 : 0 < benchmarkOptimalSlack p₁ 1 := by
    rw [benchmarkOptimalSlack_apply, Real.sqrt_pos, optimalSlackSq_of_ge
      (by rw [powerLawRate_apply, rampLoad_apply]; dsimp [p₁, benchmarkBarParameters]; norm_num)
      (by dsimp [p₁, benchmarkBarParameters, rampLoad]; norm_num)]
    rw [powerLawRate_apply, rampLoad_apply]
    dsimp [p₁, benchmarkBarParameters]
    norm_num
  have hslack₁_12 : 0 < benchmarkOptimalSlack p₁ (12 / 5) := by
    rw [benchmarkOptimalSlack_apply, Real.sqrt_pos, optimalSlackSq_of_ge
      (by rw [powerLawRate_apply, rampLoad_apply]; dsimp [p₁, benchmarkBarParameters]; norm_num)
      (by dsimp [p₁, benchmarkBarParameters, rampLoad]; norm_num)]
    rw [powerLawRate_apply, rampLoad_apply]
    dsimp [p₁, benchmarkBarParameters]
    norm_num
  have hslack₂_1 : 0 < benchmarkOptimalSlack p₂ 1 := by
    rw [benchmarkOptimalSlack_apply, Real.sqrt_pos, optimalSlackSq_of_ge
      (by rw [powerLawRate_apply, rampLoad_apply]; dsimp [p₂, benchmarkBarParameters]; norm_num)
      (by dsimp [p₂, benchmarkBarParameters, rampLoad]; norm_num)]
    rw [powerLawRate_apply, rampLoad_apply]
    dsimp [p₂, benchmarkBarParameters]
    norm_num
  have hslack₂_12 : 0 < benchmarkOptimalSlack p₂ (12 / 5) := by
    rw [benchmarkOptimalSlack_apply, Real.sqrt_pos, optimalSlackSq_of_ge
      (by dsimp [p₂, benchmarkBarParameters, rampLoad]; norm_num)
      (by dsimp [p₂, benchmarkBarParameters, rampLoad]; norm_num)]
    dsimp [p₂, benchmarkBarParameters, rampLoad]
    norm_num
  have hfc₁_2 : powerLawRate p₁.σ₀ p₁.m p₁.γhat p₁.T₀ p₁.l₀ 2 = -(1 / 5000) := by
    rw [powerLawRate_apply, rampLoad_apply]
    dsimp [p₁, benchmarkBarParameters]
    norm_num
  have hfc₂_2 : powerLawRate p₂.σ₀ p₂.m p₂.γhat p₂.T₀ p₂.l₀ 2 = -(2 ^ 10 / 10000) := by
    rw [powerLawRate_apply, rampLoad_apply]
    dsimp [p₂, benchmarkBarParameters]
    have hpow : (2 : ℝ) ^ (1 / (1 / 10 : ℝ)) = 2 ^ (10 : ℕ) := by
      have hdiv : (1 / (1 / 10 : ℝ)) = ((10 : ℕ) : ℝ) := by norm_num
      rw [hdiv, Real.rpow_natCast]
    rw [one_mul, div_one, hpow]
    norm_num
  have h2_mem : (2 : ℝ) ∈ Ioo (15 / 8 : ℝ) (17 / 8) := ⟨by norm_num, by norm_num⟩
  have hgap₁_2 := hsol₁.2.2.2.2.2.2.1 2 (by simpa [p₁, benchmarkBarParameters] using h2_mem)
  have hgap₂_2 := hsol₂.2.2.2.2.2.2.1 2 (by simpa [p₂, benchmarkBarParameters] using h2_mem)
  have ha₁_2 : benchmarkOptimalControl p₁ 2 = 1 / 5000 := by
    rw [benchmarkOptimalControl_apply,
      optimalControl_eq_div_sub (by dsimp [p₁, benchmarkBarParameters, rampLoad]; norm_num),
      optimalSlackSq_of_lt
        (by rw [hfc₁_2]; dsimp [p₁, benchmarkBarParameters, rampLoad]; norm_num)
        (by dsimp [p₁, benchmarkBarParameters, rampLoad]; norm_num),
      zero_div, zero_sub, hfc₁_2]
    norm_num
  have ha₂_2 : benchmarkOptimalControl p₂ 2 = 2 ^ 10 / 10000 := by
    rw [benchmarkOptimalControl_apply,
      optimalControl_eq_div_sub (by dsimp [p₂, benchmarkBarParameters, rampLoad]; norm_num),
      optimalSlackSq_of_lt
        (by rw [hfc₂_2]; dsimp [p₂, benchmarkBarParameters, rampLoad]; norm_num)
        (by dsimp [p₂, benchmarkBarParameters, rampLoad]; norm_num),
      zero_div, zero_sub, hfc₂_2]
    norm_num
  refine ⟨hr₁, hr₂, ⟨hslack₁_1, hslack₁_12⟩, ⟨hslack₂_1, hslack₂_12⟩,
    ⟨hfc₁_2, ha₁_2, hgap₁_2.1, hgap₁_2.2.2.1⟩,
    ⟨hfc₂_2, ha₂_2, hgap₂_2.1, hgap₂_2.2.2.1⟩, ?_, ?_, ?_⟩
  · intro t ht
    have ht₁ : t ∈ Ioo ((15 / 8) * p₁.T₀) ((17 / 8) * p₁.T₀) := by
      simpa [p₁, benchmarkBarParameters] using ht
    have ht₂ : t ∈ Ioo ((15 / 8) * p₂.T₀) ((17 / 8) * p₂.T₀) := by
      simpa [p₂, benchmarkBarParameters] using ht
    exact ⟨by simpa [p₁, benchmarkBarParameters] using (hsol₁.2.2.2.2.2.2.1 t ht₁).2.2.2,
      by simpa [p₂, benchmarkBarParameters] using (hsol₂.2.2.2.2.2.2.1 t ht₂).2.2.2⟩
  · simpa [p₁, benchmarkBarParameters] using hsol₁.2.2.2.2.2.2.2.2
  · simpa [p₂, benchmarkBarParameters] using hsol₂.2.2.2.2.2.2.2.2

end

end Papers.arxiv_2608_02215
