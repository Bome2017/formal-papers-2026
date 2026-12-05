module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devansh Jalota, Xuan Di, Adam N.
   Elmachtoub, "Simple vs. Optimal Congestion Pricing", arXiv:2602.21495 (v3),
   https://arxiv.org/abs/2602.21495. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21495.SystemCost
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# System-Cost-Optimal Static Toll Characterization in Vickrey's Bottleneck Model

This module formalizes the derivative of the mixed-mode static system cost function, global
reduction from the mixed-mode interval to all nonnegative static tolls, the sharp three-regime
characterization of the system-cost-optimal static toll `τ_SO^*` (`sysCostOptStaticToll`), and
the counterexample to the Case (ii) equality interval in Appendix E.2 (`apdx:sco-static-toll`).

## Main declarations
- `Papers.arxiv_2602_21495.mixedStaticSystemCostDeriv`,
  `Papers.arxiv_2602_21495.hasDerivAt_mixedStaticSystemCost`: exact derivative `SC'(τ)` of
  `mixedStaticSystemCost B` (`arxiv_oct2026.tex:2982`).
- `Papers.arxiv_2602_21495.mixedStaticSystemCost_min_implies_staticSystemCost_min`: reduction of
  global static toll optimality over `τ ≥ 0` to `[max 0 (z_T - z_C - T_C), z_T - z_C]`.
- `Papers.arxiv_2602_21495.unconstrainedSysCostStaticToll`,
  `Papers.arxiv_2602_21495.sysCostOptStaticToll`: unconstrained stationary point and piecewise
  system-cost-optimal static toll `τ_SO^*` across all three capacity-ratio regimes.
- `Papers.arxiv_2602_21495.appendix_E1_case_one_gt`,
  `Papers.arxiv_2602_21495.appendix_E1_case_one_lt`,
  `Papers.arxiv_2602_21495.appendix_E1_case_one_eq`: Appendix E.2 (`apdx:sco-static-toll`)
  Case (i) (`μ / λ = 2 / 3`).
- `Papers.arxiv_2602_21495.appendix_E1_case_two_le_maxWait`,
  `Papers.arxiv_2602_21495.appendix_E1_case_two_lt_sharp`,
  `Papers.arxiv_2602_21495.appendix_E1_case_two_gt_sharp`,
  `Papers.arxiv_2602_21495.appendix_E1_case_two_eq_sharp`,
  `Papers.arxiv_2602_21495.appendix_E1_case_two_eq_interior_counterexample`: Appendix E.2
  (`apdx:sco-static-toll`) Case (ii) (`2 / 3 < μ / λ`) with endpoints and strict-concavity
  counterexample at equality.
- `Papers.arxiv_2602_21495.appendix_E1_case_three_le_zero`,
  `Papers.arxiv_2602_21495.appendix_E1_case_three_ge_diff`,
  `Papers.arxiv_2602_21495.appendix_E1_case_three_interior`: Appendix E.2
  (`apdx:sco-static-toll`) Case (iii) (`μ / λ < 2 / 3`).
- `Papers.arxiv_2602_21495.sysCostOptStaticToll_minimizes_mixed`,
  `Papers.arxiv_2602_21495.sysCostOptStaticToll_minimizes`: global optimality of `τ_SO^*`.

## Source correspondence
Formalizes Appendix E.2 (`apdx:sco-static-toll`, `arxiv_oct2026.tex:2970-3035`) of
`arXiv:2602.21495v3`, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization notes
In Appendix E.2 (`apdx:sco-static-toll`) Case (ii) (`μ / λ > 2 / 3`,
`arxiv_oct2026.tex:3006-3018`), at the equality boundary
`z_T - z_C = T_C (2 - μ / λ) / (2 (1 - μ / λ))` (`arxiv_oct2026.tex:3016`), the source states
the optimal static toll set as the closed interval `[z_T - z_C - T_C, z_T - z_C]`. Because
`SC(τ)` is strictly concave on this interval when `μ / λ > 2 / 3`, only the two endpoints
`{z_T - z_C - T_C, z_T - z_C}` minimize `SC`, while every interior toll
`τ ∈ (z_T - z_C - T_C, z_T - z_C)` is strictly suboptimal (`appendix_E1_case_two_eq_sharp` and
`appendix_E1_case_two_eq_interior_counterexample`).
-/

public section

namespace Papers.arxiv_2602_21495

private lemma syscost_ne_zero (B : Bottleneck) :
    B.totalDemand ≠ 0 ∧ B.capacity ≠ 0 ∧ B.arrivalRate ≠ 0 ∧
      B.earlyPenalty ≠ 0 ∧ B.latePenalty ≠ 0 ∧ B.earlyPenalty + B.latePenalty ≠ 0 :=
  ⟨B.hDemand_pos.ne', B.hCapacity_pos.ne', B.arrivalRate_pos.ne',
    B.hEarly_pos.ne', B.hLate_pos.ne', B.early_add_late_pos.ne'⟩

private lemma harmonic_rate_pos (B : Bottleneck) :
    0 < B.capacity * (B.earlyPenalty + B.latePenalty) / (B.earlyPenalty * B.latePenalty) :=
  div_pos (mul_pos B.hCapacity_pos B.early_add_late_pos) (mul_pos B.hEarly_pos B.hLate_pos)

private lemma static_quad_term_nonneg (B : Bottleneck) (hr : B.capacityRatio < 2 / 3) (x : ℝ) :
    0 ≤ B.capacity * (B.earlyPenalty + B.latePenalty) /
      (2 * B.earlyPenalty * B.latePenalty) * (2 - 3 * B.capacityRatio) * x ^ 2 :=
  mul_nonneg (mul_nonneg
    (div_nonneg (mul_nonneg B.hCapacity_pos.le B.early_add_late_pos.le)
      (mul_nonneg (mul_nonneg two_pos.le B.hEarly_pos.le) B.hLate_pos.le))
    (by linarith)) (sq_nonneg x)

private lemma static_quad_coeff_neg (B : Bottleneck) (hr : 2 / 3 < B.capacityRatio) :
    B.capacity * (B.earlyPenalty + B.latePenalty) /
      (2 * B.earlyPenalty * B.latePenalty) * (2 - 3 * B.capacityRatio) < 0 :=
  mul_neg_of_pos_of_neg
    (div_pos (mul_pos B.hCapacity_pos B.early_add_late_pos)
      (mul_pos (mul_pos two_pos B.hEarly_pos) B.hLate_pos)) (by linarith)

/-! ### System-Cost-Optimal Static Toll (Appendix E.2, `apdx:sco-static-toll`) -/

/-- Derivative `SC'(τ)` of the mixed-mode static system cost (`arxiv_oct2026.tex:2982`). -/
noncomputable def mixedStaticSystemCostDeriv (B : Bottleneck) (τ : ℝ) : ℝ :=
  τ * (B.capacity * (B.earlyPenalty + B.latePenalty) / (B.earlyPenalty * B.latePenalty)) *
      (2 - 3 * B.capacityRatio) -
    B.totalDemand * B.capacityRatio +
    B.costDiff * (B.capacity * (B.earlyPenalty + B.latePenalty) /
      (B.earlyPenalty * B.latePenalty)) * (2 * B.capacityRatio - 1)

lemma mixedStaticSystemCostDeriv_def (B : Bottleneck) (τ : ℝ) :
    mixedStaticSystemCostDeriv B τ =
      τ * (B.capacity * (B.earlyPenalty + B.latePenalty) / (B.earlyPenalty * B.latePenalty)) *
          (2 - 3 * B.capacityRatio) -
        B.totalDemand * B.capacityRatio +
        B.costDiff * (B.capacity * (B.earlyPenalty + B.latePenalty) /
          (B.earlyPenalty * B.latePenalty)) * (2 * B.capacityRatio - 1) := by rfl

private lemma mixedStaticSystemCostDeriv_eq (B : Bottleneck) (τ : ℝ) :
    mixedStaticSystemCostDeriv B τ =
      (B.capacity * (B.earlyPenalty + B.latePenalty) / (B.earlyPenalty * B.latePenalty)) *
        (τ * (2 - 3 * B.capacityRatio) - B.maxWaitNoOutside * B.capacityRatio +
          B.costDiff * (2 * B.capacityRatio - 1)) := by
  obtain ⟨_, hμ, _, he, hL, heL⟩ := syscost_ne_zero B
  rw [mixedStaticSystemCostDeriv_def, Bottleneck.maxWaitNoOutside_def]; field_simp

/-- Exact derivative `HasDerivAt` of `mixedStaticSystemCost B` (`arxiv_oct2026.tex:2982`). -/
theorem hasDerivAt_mixedStaticSystemCost (B : Bottleneck) (τ : ℝ) :
    HasDerivAt (mixedStaticSystemCost B) (mixedStaticSystemCostDeriv B τ) τ := by
  have heq : mixedStaticSystemCost B =
      fun x : ℝ ↦
        (B.carCost * B.totalDemand * B.capacityRatio +
          B.transitCost * (1 - B.capacityRatio) * B.totalDemand) +
        (B.totalDemand * B.capacityRatio -
          B.costDiff * (B.capacity * (B.earlyPenalty + B.latePenalty) /
            (B.earlyPenalty * B.latePenalty)) * (1 - B.capacityRatio)) * (B.costDiff - x) +
        (B.capacity * (B.earlyPenalty + B.latePenalty) /
          (2 * B.earlyPenalty * B.latePenalty)) * (2 - 3 * B.capacityRatio) *
          (B.costDiff - x) ^ 2 := funext (mixedStaticSystemCost_eq_quadratic B)
  rw [heq]
  set c0 := B.carCost * B.totalDemand * B.capacityRatio +
    B.transitCost * (1 - B.capacityRatio) * B.totalDemand
  set c1 := B.totalDemand * B.capacityRatio -
    B.costDiff * (B.capacity * (B.earlyPenalty + B.latePenalty) /
      (B.earlyPenalty * B.latePenalty)) * (1 - B.capacityRatio)
  set c2 := (B.capacity * (B.earlyPenalty + B.latePenalty) /
    (2 * B.earlyPenalty * B.latePenalty)) * (2 - 3 * B.capacityRatio)
  have hd_sub : HasDerivAt (fun x : ℝ ↦ B.costDiff - x) (0 - 1) τ :=
    (hasDerivAt_const τ B.costDiff).sub (hasDerivAt_id τ)
  have hd_sq : HasDerivAt (fun x : ℝ ↦ (B.costDiff - x) ^ 2)
      (((2 : ℕ) : ℝ) * (B.costDiff - τ) ^ (2 - 1) * (0 - 1)) τ := hd_sub.fun_pow 2
  have hd_tot := ((hasDerivAt_const τ c0).add (hd_sub.const_mul c1)).add (hd_sq.const_mul c2)
  convert hd_tot using 1
  rw [mixedStaticSystemCostDeriv_def]; dsimp only [c1, c2]; norm_num; ring

private lemma mixedStaticSystemCost_sub_eq (B : Bottleneck) (τ τ₀ : ℝ) :
    mixedStaticSystemCost B τ - mixedStaticSystemCost B τ₀ =
      mixedStaticSystemCostDeriv B τ₀ * (τ - τ₀) +
        (B.capacity * (B.earlyPenalty + B.latePenalty) /
          (2 * B.earlyPenalty * B.latePenalty)) * (2 - 3 * B.capacityRatio) *
          (τ - τ₀) ^ 2 := by
  rw [mixedStaticSystemCost_eq_quadratic, mixedStaticSystemCost_eq_quadratic,
    mixedStaticSystemCostDeriv_def]; ring

/-- Any minimizer of `mixedStaticSystemCost B` on `[max 0 (z_T - z_C - T_C), z_T - z_C]` is
globally optimal for `staticSystemCost B` over all nonnegative static tolls `τ ≥ 0`. -/
theorem mixedStaticSystemCost_min_implies_staticSystemCost_min (B : Bottleneck)
    (hdiff : 0 ≤ B.costDiff) {τStar : ℝ}
    (hmem : τStar ∈ Set.Icc (max 0 (B.costDiff - B.maxWaitNoOutside)) B.costDiff)
    (hmin : ∀ τ ∈ Set.Icc (max 0 (B.costDiff - B.maxWaitNoOutside)) B.costDiff,
      mixedStaticSystemCost B τStar ≤ mixedStaticSystemCost B τ)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    staticSystemCost B τStar ≤ staticSystemCost B τ := by
  rw [staticSystemCost_of_mem B (le_trans (le_max_right _ _) hmem.1) hmem.2]
  by_cases hgt : B.costDiff < τ
  · rw [staticSystemCost_of_gt B hgt]
    have h1 := hmin B.costDiff ⟨max_le hdiff (by linarith [B.maxWaitNoOutside_pos]), le_rfl⟩
    have h2 : mixedStaticSystemCost B B.costDiff =
        B.carCost * B.totalDemand * B.capacityRatio +
          B.transitCost * (1 - B.capacityRatio) * B.totalDemand := by
      rw [mixedStaticSystemCost_eq_quadratic, sub_self]; ring
    have hid : B.transitCost * B.totalDemand -
        (B.carCost * B.totalDemand * B.capacityRatio +
          B.transitCost * (1 - B.capacityRatio) * B.totalDemand) =
        B.costDiff * B.totalDemand * B.capacityRatio := by rw [Bottleneck.costDiff_def]; ring
    linarith [mul_nonneg (mul_nonneg hdiff B.hDemand_pos.le) B.capacityRatio_pos.le]
  · push Not at hgt
    by_cases hlt : τ < B.costDiff - B.maxWaitNoOutside
    · rw [staticSystemCost_of_lt_allCar B hlt]
      refine hmin _ ⟨?_, by linarith [B.maxWaitNoOutside_pos]⟩
      rw [max_eq_right (by linarith)]
    · push Not at hlt
      rw [staticSystemCost_of_mem B hlt hgt]
      exact hmin τ ⟨max_le hτ hlt, hgt⟩

/-- Unconstrained stationary point `τ_unc` of `mixedStaticSystemCost B` when `μ / λ ≠ 2 / 3`
(`arxiv_oct2026.tex:3024`). -/
noncomputable def unconstrainedSysCostStaticToll (B : Bottleneck) : ℝ :=
  (B.maxWaitNoOutside * B.capacityRatio + B.costDiff * (1 - 2 * B.capacityRatio)) /
    (2 - 3 * B.capacityRatio)

lemma unconstrainedSysCostStaticToll_def (B : Bottleneck) :
    unconstrainedSysCostStaticToll B =
      (B.maxWaitNoOutside * B.capacityRatio + B.costDiff * (1 - 2 * B.capacityRatio)) /
        (2 - 3 * B.capacityRatio) := by rfl

/-- System-cost-optimal static toll `τ_SO^*` across all three capacity-ratio regimes
(Appendix E.2, `apdx:sco-static-toll`, `arxiv_oct2026.tex:2993-3034`). -/
noncomputable def sysCostOptStaticToll (B : Bottleneck) : ℝ :=
  if B.capacityRatio = 2 / 3 then
    if 2 * B.maxWaitNoOutside < B.costDiff then max 0 (B.costDiff - B.maxWaitNoOutside)
    else B.costDiff
  else if 2 / 3 < B.capacityRatio then
    if B.costDiff ≤ B.maxWaitNoOutside then B.costDiff
    else if B.maxWaitNoOutside * (2 - B.capacityRatio) / (2 * (1 - B.capacityRatio)) <
        B.costDiff then B.costDiff - B.maxWaitNoOutside
    else B.costDiff
  else
    min B.costDiff (max (max 0 (B.costDiff - B.maxWaitNoOutside))
      (unconstrainedSysCostStaticToll B))

lemma sysCostOptStaticToll_def (B : Bottleneck) :
    sysCostOptStaticToll B =
      if B.capacityRatio = 2 / 3 then
        if 2 * B.maxWaitNoOutside < B.costDiff then max 0 (B.costDiff - B.maxWaitNoOutside)
        else B.costDiff
      else if 2 / 3 < B.capacityRatio then
        if B.costDiff ≤ B.maxWaitNoOutside then B.costDiff
        else if B.maxWaitNoOutside * (2 - B.capacityRatio) / (2 * (1 - B.capacityRatio)) <
            B.costDiff then B.costDiff - B.maxWaitNoOutside
        else B.costDiff
      else
        min B.costDiff (max (max 0 (B.costDiff - B.maxWaitNoOutside))
          (unconstrainedSysCostStaticToll B)) := by rfl

lemma sysCostOptStaticToll_mem (B : Bottleneck) (hdiff : 0 ≤ B.costDiff) :
    sysCostOptStaticToll B ∈ Set.Icc (max 0 (B.costDiff - B.maxWaitNoOutside)) B.costDiff := by
  have hlo_le : max 0 (B.costDiff - B.maxWaitNoOutside) ≤ B.costDiff :=
    max_le hdiff (by linarith [B.maxWaitNoOutside_pos])
  rw [sysCostOptStaticToll_def]
  split_ifs with h1 h2 h3 h4 h5
  · exact ⟨le_rfl, hlo_le⟩
  · exact ⟨hlo_le, le_rfl⟩
  · exact ⟨hlo_le, le_rfl⟩
  · exact ⟨max_le (by linarith) le_rfl, by linarith [B.maxWaitNoOutside_pos]⟩
  · exact ⟨hlo_le, le_rfl⟩
  · exact ⟨le_min hlo_le (le_max_left _ _), min_le_left _ _⟩

/-! #### Appendix E.2 Case (i): `μ / λ = 2 / 3` -/

theorem appendix_E1_case_one_gt (B : Bottleneck) (hr : B.capacityRatio = 2 / 3)
    (hgt : 2 * B.maxWaitNoOutside < B.costDiff) :
    ∀ τ ∈ Set.Icc (max 0 (B.costDiff - B.maxWaitNoOutside)) B.costDiff,
      mixedStaticSystemCost B (max 0 (B.costDiff - B.maxWaitNoOutside)) ≤
        mixedStaticSystemCost B τ := by
  intro τ hτ
  have hsub := mixedStaticSystemCost_sub_eq B τ (max 0 (B.costDiff - B.maxWaitNoOutside))
  rw [hr] at hsub
  have hd_pos : 0 < mixedStaticSystemCostDeriv B (max 0 (B.costDiff - B.maxWaitNoOutside)) := by
    rw [mixedStaticSystemCostDeriv_eq, hr]
    have hrew : max 0 (B.costDiff - B.maxWaitNoOutside) * (2 - 3 * ((2 : ℝ) / 3)) -
        B.maxWaitNoOutside * ((2 : ℝ) / 3) + B.costDiff * (2 * ((2 : ℝ) / 3) - 1) =
        (B.costDiff - 2 * B.maxWaitNoOutside) / 3 := by ring
    rw [hrew]; exact mul_pos (harmonic_rate_pos B) (div_pos (sub_pos.mpr hgt) (by norm_num))
  linarith [mul_nonneg hd_pos.le (sub_nonneg.mpr hτ.1)]

theorem appendix_E1_case_one_lt (B : Bottleneck) (hr : B.capacityRatio = 2 / 3)
    (hlt : B.costDiff < 2 * B.maxWaitNoOutside) :
    ∀ τ ∈ Set.Icc (max 0 (B.costDiff - B.maxWaitNoOutside)) B.costDiff,
      mixedStaticSystemCost B B.costDiff ≤ mixedStaticSystemCost B τ := by
  intro τ hτ
  have hsub := mixedStaticSystemCost_sub_eq B τ B.costDiff
  rw [hr] at hsub
  have hd_neg : mixedStaticSystemCostDeriv B B.costDiff < 0 := by
    rw [mixedStaticSystemCostDeriv_eq, hr]
    have hrew : B.costDiff * (2 - 3 * ((2 : ℝ) / 3)) -
        B.maxWaitNoOutside * ((2 : ℝ) / 3) + B.costDiff * (2 * ((2 : ℝ) / 3) - 1) =
        (B.costDiff - 2 * B.maxWaitNoOutside) / 3 := by ring
    rw [hrew]
    exact mul_neg_of_pos_of_neg (harmonic_rate_pos B)
      (div_neg_of_neg_of_pos (sub_neg.mpr hlt) (by norm_num))
  linarith [mul_nonneg_of_nonpos_of_nonpos hd_neg.le (sub_nonpos.mpr hτ.2)]

theorem appendix_E1_case_one_eq (B : Bottleneck) (hr : B.capacityRatio = 2 / 3)
    (heq : B.costDiff = 2 * B.maxWaitNoOutside) (τ : ℝ) :
    mixedStaticSystemCost B τ = mixedStaticSystemCost B B.costDiff := by
  have hsub := mixedStaticSystemCost_sub_eq B τ B.costDiff
  have hd0 : mixedStaticSystemCostDeriv B B.costDiff = 0 := by
    rw [mixedStaticSystemCostDeriv_eq, hr, heq]; ring
  rw [hr, hd0] at hsub; linarith

/-! #### Appendix E.2 Case (ii): `2 / 3 < μ / λ` -/

private lemma concave_interval_min (B : Bottleneck) (hr : 2 / 3 < B.capacityRatio)
    {a b τ : ℝ} (hτ : τ ∈ Set.Icc a b) :
    min (mixedStaticSystemCost B a) (mixedStaticSystemCost B b) ≤
      mixedStaticSystemCost B τ := by
  by_cases hab : a = b
  · subst hab; rw [le_antisymm hτ.2 hτ.1, min_self]
  · have hba_pos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne (hτ.1.trans hτ.2) hab)
    have h1 := mixedStaticSystemCost_sub_eq B a τ; have h2 := mixedStaticSystemCost_sub_eq B b τ
    have hcomb :
        (b - τ) * (mixedStaticSystemCost B a - mixedStaticSystemCost B τ) +
          (τ - a) * (mixedStaticSystemCost B b - mixedStaticSystemCost B τ) =
        (B.capacity * (B.earlyPenalty + B.latePenalty) /
            (2 * B.earlyPenalty * B.latePenalty) * (2 - 3 * B.capacityRatio)) *
          ((b - τ) * (τ - a) * (b - a)) := by rw [h1, h2]; ring
    have hnonpos := mul_nonpos_of_nonpos_of_nonneg (static_quad_coeff_neg B hr).le
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hτ.2) (sub_nonneg.mpr hτ.1)) hba_pos.le)
    have hmin_le : (b - a) * min (mixedStaticSystemCost B a) (mixedStaticSystemCost B b) ≤
        (b - τ) * mixedStaticSystemCost B a + (τ - a) * mixedStaticSystemCost B b := by
      have hm1 := mul_le_mul_of_nonneg_left (min_le_left (mixedStaticSystemCost B a)
        (mixedStaticSystemCost B b)) (sub_nonneg.mpr hτ.2)
      have hm2 := mul_le_mul_of_nonneg_left (min_le_right (mixedStaticSystemCost B a)
        (mixedStaticSystemCost B b)) (sub_nonneg.mpr hτ.1)
      linarith
    exact le_of_mul_le_mul_left (by linarith) hba_pos

/-- Exact endpoint difference `SC(z_T - z_C) - SC(0)` (`arxiv_oct2026.tex:3006`). -/
lemma mixedStaticSystemCost_diff_sub_zero (B : Bottleneck) :
    mixedStaticSystemCost B B.costDiff - mixedStaticSystemCost B 0 =
      (B.costDiff / 2) * B.capacityRatio *
        (B.costDiff * B.capacity * (B.earlyPenalty + B.latePenalty) /
          (B.earlyPenalty * B.latePenalty) - 2 * B.totalDemand) := by
  obtain ⟨_, hμ, hlam, he, hL, _⟩ := syscost_ne_zero B
  rw [mixedStaticSystemCost_eq_quadratic, mixedStaticSystemCost_eq_quadratic,
    Bottleneck.capacityRatio_def]; field_simp; ring

/-- Exact endpoint difference `SC(z_T - z_C) - SC(z_T - z_C - T_C)` across the mixed-mode
interval `[z_T - z_C - T_C, z_T - z_C]` under congestion `μ < λ`
(`arxiv_oct2026.tex:3006`). -/
lemma mixedStaticSystemCost_diff_sub_allCar (B : Bottleneck) (hc : B.IsCongested) :
    mixedStaticSystemCost B B.costDiff -
      mixedStaticSystemCost B (B.costDiff - B.maxWaitNoOutside) =
      B.totalDemand * (1 - B.capacityRatio) *
        (B.costDiff - B.maxWaitNoOutside * (2 - B.capacityRatio) /
          (2 * (1 - B.capacityRatio))) := by
  obtain ⟨_, hμ, hlam, he, hL, heL⟩ := syscost_ne_zero B
  have hsub : B.arrivalRate - B.capacity ≠ 0 := (sub_pos.mpr (B.isCongested_iff.mp hc)).ne'
  have h1r : 1 - B.capacityRatio ≠ 0 := (B.one_sub_capacityRatio_pos hc).ne'
  rw [mixedStaticSystemCost_eq_quadratic, mixedStaticSystemCost_eq_quadratic,
    B.maxWaitNoOutside_def, Bottleneck.capacityRatio_def]; field_simp; ring

theorem appendix_E1_case_two_le_maxWait (B : Bottleneck) (hr : 2 / 3 < B.capacityRatio)
    (hdiff : 0 ≤ B.costDiff) (hle : B.costDiff ≤ B.maxWaitNoOutside) :
    ∀ τ ∈ Set.Icc (max 0 (B.costDiff - B.maxWaitNoOutside)) B.costDiff,
      mixedStaticSystemCost B B.costDiff ≤ mixedStaticSystemCost B τ := by
  intro τ hτ
  rw [max_eq_left (sub_nonpos.mpr hle)] at hτ
  have hlt : B.costDiff * B.capacity * (B.earlyPenalty + B.latePenalty) /
      (B.earlyPenalty * B.latePenalty) - 2 * B.totalDemand ≤ 0 := by
    rw [B.maxWaitNoOutside_def] at hle
    have hmul : B.costDiff * B.capacity * (B.earlyPenalty + B.latePenalty) ≤
        B.totalDemand * B.earlyPenalty * B.latePenalty := by
      have := (le_div_iff₀ (mul_pos B.hCapacity_pos B.early_add_late_pos)).mp hle; linarith
    have hdiv : B.costDiff * B.capacity * (B.earlyPenalty + B.latePenalty) /
        (B.earlyPenalty * B.latePenalty) ≤ B.totalDemand := by
      rw [div_le_iff₀ (mul_pos B.hEarly_pos B.hLate_pos)]; linarith
    linarith [B.hDemand_pos]
  have hid := mixedStaticSystemCost_diff_sub_zero B
  have hnp := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (div_nonneg hdiff two_pos.le) B.capacityRatio_pos.le) hlt
  exact (le_min (by linarith) le_rfl).trans (concave_interval_min B hr hτ)

theorem appendix_E1_case_two_lt_sharp (B : Bottleneck) (hc : B.IsCongested)
    (hr : 2 / 3 < B.capacityRatio) (hgt : B.maxWaitNoOutside < B.costDiff)
    (hlt : B.costDiff < B.maxWaitNoOutside * (2 - B.capacityRatio) /
      (2 * (1 - B.capacityRatio))) :
    ∀ τ ∈ Set.Icc (max 0 (B.costDiff - B.maxWaitNoOutside)) B.costDiff,
      mixedStaticSystemCost B B.costDiff ≤ mixedStaticSystemCost B τ := by
  intro τ hτ
  rw [max_eq_right (sub_nonneg.mpr hgt.le)] at hτ
  have hid := mixedStaticSystemCost_diff_sub_allCar B hc
  have hnp := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg B.hDemand_pos.le (B.one_sub_capacityRatio_pos hc).le) (sub_nonpos.mpr hlt.le)
  exact (le_min (by linarith) le_rfl).trans (concave_interval_min B hr hτ)

theorem appendix_E1_case_two_gt_sharp (B : Bottleneck) (hc : B.IsCongested)
    (hr : 2 / 3 < B.capacityRatio)
    (hgt : B.maxWaitNoOutside * (2 - B.capacityRatio) / (2 * (1 - B.capacityRatio)) <
      B.costDiff) :
    ∀ τ ∈ Set.Icc (max 0 (B.costDiff - B.maxWaitNoOutside)) B.costDiff,
      mixedStaticSystemCost B (B.costDiff - B.maxWaitNoOutside) ≤ mixedStaticSystemCost B τ := by
  intro τ hτ
  have h1r := B.one_sub_capacityRatio_pos hc
  have hthresh_gt : B.maxWaitNoOutside <
      B.maxWaitNoOutside * (2 - B.capacityRatio) / (2 * (1 - B.capacityRatio)) := by
    rw [lt_div_iff₀ (mul_pos two_pos h1r)]
    nlinarith [B.maxWaitNoOutside_pos, B.capacityRatio_lt_one hc]
  rw [max_eq_right (sub_nonneg.mpr (hthresh_gt.trans hgt).le)] at hτ
  have hid := mixedStaticSystemCost_diff_sub_allCar B hc
  have hnn := mul_nonneg (mul_nonneg B.hDemand_pos.le h1r.le) (sub_nonneg.mpr hgt.le)
  exact (le_min le_rfl (by linarith)).trans (concave_interval_min B hr hτ)

theorem appendix_E1_case_two_eq_sharp (B : Bottleneck) (hc : B.IsCongested)
    (hr : 2 / 3 < B.capacityRatio)
    (heq : B.costDiff = B.maxWaitNoOutside * (2 - B.capacityRatio) /
      (2 * (1 - B.capacityRatio))) :
    mixedStaticSystemCost B (B.costDiff - B.maxWaitNoOutside) =
        mixedStaticSystemCost B B.costDiff ∧
      (∀ τ ∈ Set.Icc (max 0 (B.costDiff - B.maxWaitNoOutside)) B.costDiff,
        mixedStaticSystemCost B B.costDiff ≤ mixedStaticSystemCost B τ) ∧
      (∀ τ ∈ Set.Ioo (B.costDiff - B.maxWaitNoOutside) B.costDiff,
        mixedStaticSystemCost B B.costDiff < mixedStaticSystemCost B τ) := by
  have h1r := B.one_sub_capacityRatio_pos hc
  have hthresh_gt : B.maxWaitNoOutside <
      B.maxWaitNoOutside * (2 - B.capacityRatio) / (2 * (1 - B.capacityRatio)) := by
    rw [lt_div_iff₀ (mul_pos two_pos h1r)]
    nlinarith [B.maxWaitNoOutside_pos, B.capacityRatio_lt_one hc]
  have hend_eq : mixedStaticSystemCost B (B.costDiff - B.maxWaitNoOutside) =
      mixedStaticSystemCost B B.costDiff := by
    have hid := mixedStaticSystemCost_diff_sub_allCar B hc
    rw [sub_eq_zero.mpr heq, mul_zero] at hid; linarith
  refine ⟨hend_eq, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · rw [max_eq_right (sub_nonneg.mpr (hthresh_gt.trans_eq heq.symm).le)] at hτ
    have hmin := concave_interval_min B hr hτ; rwa [hend_eq, min_self] at hmin
  · have h1 := mixedStaticSystemCost_sub_eq B (B.costDiff - B.maxWaitNoOutside) τ
    have h2 := mixedStaticSystemCost_sub_eq B B.costDiff τ
    have hcomb :
        (B.costDiff - τ) *
            (mixedStaticSystemCost B (B.costDiff - B.maxWaitNoOutside) -
              mixedStaticSystemCost B τ) +
          (τ - (B.costDiff - B.maxWaitNoOutside)) *
            (mixedStaticSystemCost B B.costDiff - mixedStaticSystemCost B τ) =
        (B.capacity * (B.earlyPenalty + B.latePenalty) /
            (2 * B.earlyPenalty * B.latePenalty) * (2 - 3 * B.capacityRatio)) *
          ((B.costDiff - τ) * (τ - (B.costDiff - B.maxWaitNoOutside)) *
            B.maxWaitNoOutside) := by rw [h1, h2]; ring
    have hneg := mul_neg_of_neg_of_pos (static_quad_coeff_neg B hr)
      (mul_pos (mul_pos (sub_pos.mpr hτ.2) (sub_pos.mpr hτ.1)) B.maxWaitNoOutside_pos)
    rw [hend_eq] at hcomb
    have hfact :
        (B.costDiff - τ) * (mixedStaticSystemCost B B.costDiff - mixedStaticSystemCost B τ) +
          (τ - (B.costDiff - B.maxWaitNoOutside)) *
            (mixedStaticSystemCost B B.costDiff - mixedStaticSystemCost B τ) =
        B.maxWaitNoOutside *
          (mixedStaticSystemCost B B.costDiff - mixedStaticSystemCost B τ) := by ring
    rw [hfact] at hcomb
    nlinarith [B.maxWaitNoOutside_pos]

/-- Explicit counterexample to Appendix E.2 (`apdx:sco-static-toll`) Case (ii) at equality
(`arxiv_oct2026.tex:3016`): for `2 / 3 < μ / λ` and
`z_T - z_C = T_C (2 - μ / λ) / (2 (1 - μ / λ))`, an interior static toll
`τ ∈ (z_T - z_C - T_C, z_T - z_C)` is strictly suboptimal rather than optimal. -/
theorem appendix_E1_case_two_eq_interior_counterexample :
    ∃ (B : Bottleneck) (τ : ℝ), B.IsCongested ∧ 2 / 3 < B.capacityRatio ∧
      0 ≤ B.carCost ∧ 0 ≤ B.costDiff ∧
      B.costDiff = B.maxWaitNoOutside * (2 - B.capacityRatio) /
        (2 * (1 - B.capacityRatio)) ∧
      τ ∈ Set.Ioo (B.costDiff - B.maxWaitNoOutside) B.costDiff ∧
      0 ≤ τ ∧
      staticSystemCost B B.costDiff < staticSystemCost B τ ∧
      staticSystemCost B (B.costDiff - B.maxWaitNoOutside) < staticSystemCost B τ := by
  let B : Bottleneck := {
    t₁ := 0, t₂ := 1, totalDemand := 4, capacity := 3,
    earlyPenalty := 1 / 2, latePenalty := 1 / 2, carCost := 0, transitCost := 5 / 6,
    ht_lt := by norm_num, hDemand_pos := by norm_num, hCapacity_pos := by norm_num,
    hEarly_pos := by norm_num, hEarly_lt_one := by norm_num, hLate_pos := by norm_num }
  have hc : B.IsCongested := by
    rw [Bottleneck.isCongested_iff, Bottleneck.arrivalRate_def]; norm_num [B]
  have hr : 2 / 3 < B.capacityRatio := by
    rw [Bottleneck.capacityRatio_def, Bottleneck.arrivalRate_def]; norm_num [B]
  have hcar : 0 ≤ B.carCost := by norm_num [B]
  have hdiff : 0 ≤ B.costDiff := by rw [Bottleneck.costDiff_def]; norm_num [B]
  have heq : B.costDiff = B.maxWaitNoOutside * (2 - B.capacityRatio) /
      (2 * (1 - B.capacityRatio)) := by
    rw [Bottleneck.costDiff_def, Bottleneck.maxWaitNoOutside_def, Bottleneck.capacityRatio_def,
      Bottleneck.arrivalRate_def]
    norm_num [B]
  have hτ : (2 / 3 : ℝ) ∈ Set.Ioo (B.costDiff - B.maxWaitNoOutside) B.costDiff := by
    rw [Bottleneck.costDiff_def, Bottleneck.maxWaitNoOutside_def]
    norm_num [B]
  have hτ_nn : (0 : ℝ) ≤ 2 / 3 := by norm_num
  obtain ⟨hend_eq, _, hstrict⟩ := appendix_E1_case_two_eq_sharp B hc hr heq
  have hlt_mixed : mixedStaticSystemCost B B.costDiff < mixedStaticSystemCost B (2 / 3) :=
    hstrict (2 / 3) hτ
  have hsc_diff : staticSystemCost B B.costDiff = mixedStaticSystemCost B B.costDiff :=
    staticSystemCost_of_mem B (by linarith [B.maxWaitNoOutside_pos]) le_rfl
  have hsc_allCar : staticSystemCost B (B.costDiff - B.maxWaitNoOutside) =
      mixedStaticSystemCost B (B.costDiff - B.maxWaitNoOutside) :=
    staticSystemCost_of_mem B le_rfl (by linarith [B.maxWaitNoOutside_pos])
  have hsc_τ : staticSystemCost B (2 / 3) = mixedStaticSystemCost B (2 / 3) :=
    staticSystemCost_of_mem B hτ.1.le hτ.2.le
  refine ⟨B, 2 / 3, hc, hr, hcar, hdiff, heq, hτ, hτ_nn, ?_, ?_⟩
  · rw [hsc_diff, hsc_τ]; exact hlt_mixed
  · rw [hsc_allCar, hend_eq, hsc_τ]; exact hlt_mixed

/-! #### Appendix E.2 Case (iii): `μ / λ < 2 / 3` -/

theorem appendix_E1_case_three_le_zero (B : Bottleneck) (hr : B.capacityRatio < 2 / 3)
    (hdiff : 0 ≤ B.costDiff)
    (hcond : B.maxWaitNoOutside * B.capacityRatio ≤ B.costDiff * (2 * B.capacityRatio - 1)) :
    ∀ τ ∈ Set.Icc (max 0 (B.costDiff - B.maxWaitNoOutside)) B.costDiff,
      mixedStaticSystemCost B (max 0 (B.costDiff - B.maxWaitNoOutside)) ≤
        mixedStaticSystemCost B τ := by
  intro τ hτ
  have hc_lt : B.capacity < B.arrivalRate := by
    rw [← div_lt_one B.arrivalRate_pos, ← Bottleneck.capacityRatio_def]; linarith
  have h1r := B.one_sub_capacityRatio_pos (B.isCongested_iff.mpr hc_lt)
  have h23 : 0 < 2 - 3 * B.capacityRatio := by linarith
  have h2r_pos : 0 < 2 * B.capacityRatio - 1 := by
    have hpos := (mul_pos B.maxWaitNoOutside_pos B.capacityRatio_pos).trans_le hcond
    by_contra hnp; push Not at hnp; linarith [mul_nonpos_of_nonneg_of_nonpos hdiff hnp]
  have hdiff_gt_2tc : 2 * B.maxWaitNoOutside < B.costDiff := by
    have h1 : 2 * B.maxWaitNoOutside * (2 * B.capacityRatio - 1) <
        B.costDiff * (2 * B.capacityRatio - 1) := by linarith [mul_pos B.maxWaitNoOutside_pos h23]
    exact lt_of_mul_lt_mul_right h1 h2r_pos.le
  rw [max_eq_right (by linarith [B.maxWaitNoOutside_pos])] at hτ ⊢
  have hsub := mixedStaticSystemCost_sub_eq B τ (B.costDiff - B.maxWaitNoOutside)
  have hd_pos : 0 < mixedStaticSystemCostDeriv B (B.costDiff - B.maxWaitNoOutside) := by
    rw [mixedStaticSystemCostDeriv_eq]
    have hrew : (B.costDiff - B.maxWaitNoOutside) * (2 - 3 * B.capacityRatio) -
        B.maxWaitNoOutside * B.capacityRatio + B.costDiff * (2 * B.capacityRatio - 1) =
        (1 - B.capacityRatio) * (B.costDiff - 2 * B.maxWaitNoOutside) := by ring
    rw [hrew]; exact mul_pos (harmonic_rate_pos B) (mul_pos h1r (sub_pos.mpr hdiff_gt_2tc))
  linarith [mul_nonneg hd_pos.le (sub_nonneg.mpr hτ.1),
    static_quad_term_nonneg B hr (τ - (B.costDiff - B.maxWaitNoOutside))]

theorem appendix_E1_case_three_ge_diff (B : Bottleneck) (hr : B.capacityRatio < 2 / 3)
    (hcond : B.costDiff * (1 - B.capacityRatio) ≤ B.maxWaitNoOutside * B.capacityRatio) :
    ∀ τ ∈ Set.Icc (max 0 (B.costDiff - B.maxWaitNoOutside)) B.costDiff,
      mixedStaticSystemCost B B.costDiff ≤ mixedStaticSystemCost B τ := by
  intro τ hτ
  have hsub := mixedStaticSystemCost_sub_eq B τ B.costDiff
  have hd_np : mixedStaticSystemCostDeriv B B.costDiff ≤ 0 := by
    rw [mixedStaticSystemCostDeriv_eq]
    have hrew : B.costDiff * (2 - 3 * B.capacityRatio) -
        B.maxWaitNoOutside * B.capacityRatio + B.costDiff * (2 * B.capacityRatio - 1) =
        B.costDiff * (1 - B.capacityRatio) - B.maxWaitNoOutside * B.capacityRatio := by ring
    rw [hrew]; exact mul_nonpos_of_nonneg_of_nonpos (harmonic_rate_pos B).le (sub_nonpos.mpr hcond)
  linarith [mul_nonneg_of_nonpos_of_nonpos hd_np (sub_nonpos.mpr hτ.2),
    static_quad_term_nonneg B hr (τ - B.costDiff)]

theorem appendix_E1_case_three_interior (B : Bottleneck) (hr : B.capacityRatio < 2 / 3)
    (hlo : B.costDiff * (2 * B.capacityRatio - 1) < B.maxWaitNoOutside * B.capacityRatio)
    (hhi : B.maxWaitNoOutside * B.capacityRatio < B.costDiff * (1 - B.capacityRatio)) :
    let τStar := max (unconstrainedSysCostStaticToll B) (B.costDiff - B.maxWaitNoOutside)
    τStar ∈ Set.Icc (max 0 (B.costDiff - B.maxWaitNoOutside)) B.costDiff ∧
      ∀ τ ∈ Set.Icc (max 0 (B.costDiff - B.maxWaitNoOutside)) B.costDiff,
        mixedStaticSystemCost B τStar ≤ mixedStaticSystemCost B τ := by
  intro τStar
  have h23 : 0 < 2 - 3 * B.capacityRatio := by linarith
  have hunc_pos : 0 < unconstrainedSysCostStaticToll B := by
    rw [unconstrainedSysCostStaticToll_def]; exact div_pos (by linarith) h23
  have hunc_lt : unconstrainedSysCostStaticToll B < B.costDiff := by
    rw [unconstrainedSysCostStaticToll_def, div_lt_iff₀ h23]; linarith
  refine ⟨⟨max_le (le_max_of_le_left hunc_pos.le) (le_max_right _ _),
    max_le hunc_lt.le (by linarith [B.maxWaitNoOutside_pos])⟩, fun τ hτ ↦ ?_⟩
  by_cases hcmp : B.costDiff - B.maxWaitNoOutside ≤ unconstrainedSysCostStaticToll B
  · rw [show τStar = unconstrainedSysCostStaticToll B from max_eq_left hcmp]
    have hsub := mixedStaticSystemCost_sub_eq B τ (unconstrainedSysCostStaticToll B)
    have hd0 : mixedStaticSystemCostDeriv B (unconstrainedSysCostStaticToll B) = 0 := by
      rw [mixedStaticSystemCostDeriv_eq, unconstrainedSysCostStaticToll_def,
        div_mul_cancel₀ _ h23.ne']; ring
    rw [hd0, zero_mul, zero_add] at hsub
    linarith [static_quad_term_nonneg B hr (τ - unconstrainedSysCostStaticToll B)]
  · push Not at hcmp
    rw [show τStar = B.costDiff - B.maxWaitNoOutside from max_eq_right hcmp.le]
    have hsub := mixedStaticSystemCost_sub_eq B τ (B.costDiff - B.maxWaitNoOutside)
    have hlt_bd : unconstrainedSysCostStaticToll B < B.costDiff - B.maxWaitNoOutside := hcmp
    rw [unconstrainedSysCostStaticToll_def, div_lt_iff₀ h23] at hlt_bd
    have hd_pos : 0 < mixedStaticSystemCostDeriv B (B.costDiff - B.maxWaitNoOutside) := by
      rw [mixedStaticSystemCostDeriv_eq]
      have hrew : (B.costDiff - B.maxWaitNoOutside) * (2 - 3 * B.capacityRatio) -
          B.maxWaitNoOutside * B.capacityRatio + B.costDiff * (2 * B.capacityRatio - 1) =
          (B.costDiff - B.maxWaitNoOutside) * (2 - 3 * B.capacityRatio) -
            (B.maxWaitNoOutside * B.capacityRatio + B.costDiff * (1 - 2 * B.capacityRatio)) := by
        ring
      rw [hrew]; exact mul_pos (harmonic_rate_pos B) (sub_pos.mpr hlt_bd)
    linarith [mul_nonneg hd_pos.le (sub_nonneg.mpr (le_trans (le_max_right _ _) hτ.1)),
      static_quad_term_nonneg B hr (τ - (B.costDiff - B.maxWaitNoOutside))]

/-- Global optimality of `sysCostOptStaticToll B` over the mixed-mode static toll interval
`[max 0 (z_T - z_C - T_C), z_T - z_C]` across all parameter regimes
(Appendix E.2, `apdx:sco-static-toll`). -/
theorem sysCostOptStaticToll_minimizes_mixed (B : Bottleneck) (hc : B.IsCongested)
    (hdiff : 0 ≤ B.costDiff) :
    ∀ τ ∈ Set.Icc (max 0 (B.costDiff - B.maxWaitNoOutside)) B.costDiff,
      mixedStaticSystemCost B (sysCostOptStaticToll B) ≤ mixedStaticSystemCost B τ := by
  rw [sysCostOptStaticToll_def]
  by_cases h1 : B.capacityRatio = 2 / 3
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn)]
    by_cases h2 : 2 * B.maxWaitNoOutside < B.costDiff
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn)]; exact appendix_E1_case_one_gt B h1 h2
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
      rcases lt_or_eq_of_le (not_lt.mp h2) with hlt | heq
      · exact appendix_E1_case_one_lt B h1 hlt
      · intro τ _; rw [appendix_E1_case_one_eq B h1 heq τ]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
    by_cases h3 : 2 / 3 < B.capacityRatio
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h3 hn)]
      by_cases h4 : B.costDiff ≤ B.maxWaitNoOutside
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h4 hn)]
        exact appendix_E1_case_two_le_maxWait B h3 hdiff h4
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h4)]
        by_cases h5 : B.maxWaitNoOutside * (2 - B.capacityRatio) /
            (2 * (1 - B.capacityRatio)) < B.costDiff
        · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h5 hn)]
          exact appendix_E1_case_two_gt_sharp B hc h3 h5
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h5)]
          rcases lt_or_eq_of_le (not_lt.mp h5) with hlt | heq
          · exact appendix_E1_case_two_lt_sharp B hc h3 (not_le.mp h4) hlt
          · exact (appendix_E1_case_two_eq_sharp B hc h3 heq).2.1
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h3)]
      have hr_lt := lt_of_le_of_ne (not_lt.mp h3) h1
      have h23 : 0 < 2 - 3 * B.capacityRatio := by linarith
      by_cases hc1 : B.maxWaitNoOutside * B.capacityRatio ≤
          B.costDiff * (2 * B.capacityRatio - 1)
      · have hunc_le : unconstrainedSysCostStaticToll B ≤ 0 := by
          rw [unconstrainedSysCostStaticToll_def]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) h23.le
        have hmin_eq : min B.costDiff (max (max 0 (B.costDiff - B.maxWaitNoOutside))
            (unconstrainedSysCostStaticToll B)) = max 0 (B.costDiff - B.maxWaitNoOutside) := by
          rw [max_eq_left (hunc_le.trans (le_max_left _ _))]
          exact min_eq_right (max_le hdiff (by linarith [B.maxWaitNoOutside_pos]))
        rw [hmin_eq]; exact appendix_E1_case_three_le_zero B hr_lt hdiff hc1
      · push Not at hc1
        by_cases hc2 : B.costDiff * (1 - B.capacityRatio) ≤
            B.maxWaitNoOutside * B.capacityRatio
        · have hunc_ge : B.costDiff ≤ unconstrainedSysCostStaticToll B := by
            rw [unconstrainedSysCostStaticToll_def, le_div_iff₀ h23]; linarith
          rw [min_eq_left (hunc_ge.trans (le_max_right _ _))]
          exact appendix_E1_case_three_ge_diff B hr_lt hc2
        · push Not at hc2
          obtain ⟨hmem_int, hopt_int⟩ := appendix_E1_case_three_interior B hr_lt hc1 hc2
          have hunc_pos : 0 < unconstrainedSysCostStaticToll B := by
            rw [unconstrainedSysCostStaticToll_def]; exact div_pos (by linarith) h23
          have hmax_eq : max (max 0 (B.costDiff - B.maxWaitNoOutside))
              (unconstrainedSysCostStaticToll B) =
              max (unconstrainedSysCostStaticToll B) (B.costDiff - B.maxWaitNoOutside) := by
            by_cases h0 : 0 ≤ B.costDiff - B.maxWaitNoOutside
            · rw [max_eq_right h0, max_comm]
            · push Not at h0
              rw [max_eq_left h0.le, max_eq_right hunc_pos.le,
                max_eq_left (h0.le.trans hunc_pos.le)]
          rw [hmax_eq, min_eq_right hmem_int.2]; exact hopt_int

/-- Global optimality of `sysCostOptStaticToll B` for `staticSystemCost B` over all
nonnegative static tolls `τ ≥ 0`. -/
theorem sysCostOptStaticToll_minimizes (B : Bottleneck) (hc : B.IsCongested)
    (hdiff : 0 ≤ B.costDiff) {τ : ℝ} (hτ : 0 ≤ τ) :
    staticSystemCost B (sysCostOptStaticToll B) ≤ staticSystemCost B τ :=
  mixedStaticSystemCost_min_implies_staticSystemCost_min B hdiff
    (sysCostOptStaticToll_mem B hdiff) (sysCostOptStaticToll_minimizes_mixed B hc hdiff) hτ

end Papers.arxiv_2602_21495

end
