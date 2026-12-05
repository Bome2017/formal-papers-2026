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

public import Papers.arxiv_2602_21495.Defs
public import Papers.arxiv_2602_21495.BottleneckEquilibrium
public import Papers.arxiv_2602_21495.DynamicBottleneck
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Total System Cost in Vickrey's Bottleneck Model

This module formalizes equilibrium total system cost metrics and closed-form system cost
evaluations under dynamic and static tolling policies in Vickrey's bottleneck model with a
public-transit outside option.

## Main declarations
- `Papers.arxiv_2602_21495.BottleneckTolledEq.waitCost`,
  `Papers.arxiv_2602_21495.BottleneckTolledEq.schedCost`,
  `Papers.arxiv_2602_21495.BottleneckTolledEq.systemCost`,
  `Papers.arxiv_2602_21495.BottleneckTolledEq.systemCost_eq_desired`: equilibrium system cost
  decomposition and equivalence with `Bottleneck.systemCostDesired` (Section 2.3,
  `subsec:perf-metrics`).
- `Papers.arxiv_2602_21495.optDynamicEq_systemCost_of_midFrac`,
  `Papers.arxiv_2602_21495.optDynamicEq_systemCost_of_le_threshold`,
  `Papers.arxiv_2602_21495.optDynamicEq_systemCost_of_threshold_lt`,
  `Papers.arxiv_2602_21495.optDynamicEq_systemCost_le_cap`: total system cost under the
  revenue-optimal dynamic toll (`eq:dynamic-rev-opt-sc-expression`) and its upper bound.
- `Papers.arxiv_2602_21495.mixedStaticSystemCost`,
  `Papers.arxiv_2602_21495.staticSystemCost`,
  `Papers.arxiv_2602_21495.BottleneckTolledEq.systemCost_eq_mixed_of_static`,
  `Papers.arxiv_2602_21495.staticTrapezoidalEq`,
  `Papers.arxiv_2602_21495.mixedStaticSystemCost_allCar`,
  `Papers.arxiv_2602_21495.staticSystemCost_opt_regime_one`,
  `Papers.arxiv_2602_21495.staticSystemCost_opt_regime_two`,
  `Papers.arxiv_2602_21495.staticSystemCost_opt_regime_three`,
  `Papers.arxiv_2602_21495.staticSystemCost_opt_le_cap`: static toll system cost formula
  (`eq:sc-expression-toll-static`) and evaluations at `optStaticToll`.

## Source correspondence
Formalizes Section 2.3 (`subsec:perf-metrics`, `arxiv_oct2026.tex:384-391`), the bottleneck
system cost evaluations in Appendix C.2 (`apdx:pf-sc-comp`, `arxiv_oct2026.tex:1951-2000`), and
Appendix E.2 (`apdx:sco-static-toll`, `arxiv_oct2026.tex:2978-2981`) of `arXiv:2602.21495v3`,
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2602_21495

open MeasureTheory

/-! ### Private Algebraic and Integration Helpers -/

private lemma syscost_ne_zero (B : Bottleneck) :
    B.totalDemand ≠ 0 ∧ B.capacity ≠ 0 ∧ B.arrivalRate ≠ 0 ∧
      B.earlyPenalty ≠ 0 ∧ B.latePenalty ≠ 0 ∧ B.earlyPenalty + B.latePenalty ≠ 0 :=
  ⟨B.hDemand_pos.ne', B.hCapacity_pos.ne', B.arrivalRate_pos.ne',
    B.hEarly_pos.ne', B.hLate_pos.ne', B.early_add_late_pos.ne'⟩

private lemma integral_sub_interval {f : ℝ → ℝ} {a b u v : ℝ} (hab : a ≤ b)
    (hint : IntervalIntegrable f volume a b) (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    IntervalIntegrable f volume u v :=
  hint.mono_set (by
    rw [Set.uIcc_of_le huv, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc hau hvb)

private lemma integral_comp_aff {f : ℝ → ℝ} {a b c d : ℝ} (hc : c ≠ 0)
    (hint : IntervalIntegrable f volume (c * a + d) (c * b + d)) :
    IntervalIntegrable (fun s ↦ f (c * s + d)) volume a b ∧
      ∫ s in a..b, f (c * s + d) = c⁻¹ * ∫ t in (c * a + d)..(c * b + d), f t := by
  have h1 := (hint.comp_add_right d).comp_mul_left (c := c)
  have ha : (c * a + d - d) / c = a := by field_simp; ring
  have hb : (c * b + d - d) / c = b := by field_simp; ring
  rw [ha, hb] at h1
  exact ⟨h1, by rw [intervalIntegral.integral_comp_mul_add (f := f) hc d, smul_eq_mul]⟩

private lemma integral_sub_right_lin (a b c k : ℝ) :
    ∫ t in a..b, (c - k * (b - t)) = c * (b - a) - k * (b - a) ^ 2 / 2 := by
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ c) volume a b := intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ k * (b - t)) volume a b :=
    ((continuous_const.sub continuous_id).const_mul k).intervalIntegrable a b
  have hint_id : IntervalIntegrable (fun x : ℝ ↦ x) volume a b :=
    continuous_id.intervalIntegrable a b
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const hint_id,
    intervalIntegral.integral_const, smul_eq_mul, integral_id]; ring

private lemma integral_sub_left_lin (a b c k : ℝ) :
    ∫ t in a..b, (c - k * (t - a)) = c * (b - a) - k * (b - a) ^ 2 / 2 := by
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ c) volume a b := intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ k * (t - a)) volume a b :=
    ((continuous_id.sub continuous_const).const_mul k).intervalIntegrable a b
  have hint_id : IntervalIntegrable (fun x : ℝ ↦ x) volume a b :=
    continuous_id.intervalIntegrable a b
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hint_id intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, integral_id]; ring

private lemma integral_const_add_right_lin (a b c k : ℝ) :
    ∫ t in a..b, (c + k * (b - t)) = c * (b - a) + k * (b - a) ^ 2 / 2 := by
  have h := integral_sub_right_lin a b c (-k)
  have hfn : (fun t : ℝ ↦ c + k * (b - t)) = (fun t : ℝ ↦ c - (-k) * (b - t)) := by
    funext t; ring
  rw [hfn, h]; ring

private lemma integral_const_add_left_lin (a b c k : ℝ) :
    ∫ t in a..b, (c + k * (t - a)) = c * (b - a) + k * (b - a) ^ 2 / 2 := by
  have h := integral_sub_left_lin a b c (-k)
  have hfn : (fun t : ℝ ↦ c + k * (t - a)) = (fun t : ℝ ↦ c - (-k) * (t - a)) := by
    funext t; ring
  rw [hfn, h]; ring

private lemma integral_trapezoid_profile {f : ℝ → ℝ} {tA tB tC tD w e L : ℝ}
    (hAB : tA ≤ tB) (hBC : tB ≤ tC) (hCD : tC ≤ tD)
    (hint : IntervalIntegrable f volume tA tD)
    (hE : ∀ t ∈ Set.Icc tA tB, f t = w - e * (tB - t))
    (hM : ∀ t ∈ Set.Icc tB tC, f t = w)
    (hL : ∀ t ∈ Set.Icc tC tD, f t = w - L * (t - tC)) :
    ∫ t in tA..tD, f t =
      w * (tB - tA) - e * (tB - tA) ^ 2 / 2 + w * (tC - tB) +
        (w * (tD - tC) - L * (tD - tC) ^ 2 / 2) := by
  have hAD : tA ≤ tD := (hAB.trans hBC).trans hCD
  have hI1 : ∫ t in tA..tB, f t = w * (tB - tA) - e * (tB - tA) ^ 2 / 2 := by
    rw [intervalIntegral.integral_congr fun t ht ↦ hE t (by rwa [Set.uIcc_of_le hAB] at ht),
      integral_sub_right_lin]
  have hI2 : ∫ t in tB..tC, f t = w * (tC - tB) := by
    rw [intervalIntegral.integral_congr fun t ht ↦ hM t (by rwa [Set.uIcc_of_le hBC] at ht),
      intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hI3 : ∫ t in tC..tD, f t = w * (tD - tC) - L * (tD - tC) ^ 2 / 2 := by
    rw [intervalIntegral.integral_congr fun t ht ↦ hL t (by rwa [Set.uIcc_of_le hCD] at ht),
      integral_sub_left_lin]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      ((integral_sub_interval hAD hint le_rfl hAB (hBC.trans hCD)).trans
        (integral_sub_interval hAD hint hAB hBC hCD))
      (integral_sub_interval hAD hint (hAB.trans hBC) hCD le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals
      (integral_sub_interval hAD hint le_rfl hAB (hBC.trans hCD))
      (integral_sub_interval hAD hint hAB hBC hCD),
    hI1, hI2, hI3]

/-! ### Equilibrium Total System Cost and Desired-Time Equivalence -/

namespace BottleneckTolledEq

variable {B : Bottleneck}

/-- Cumulative waiting-time delay cost `∫_{tA}^{tD} μ w(t) dt` of an admissible tolled
equilibrium schedule `E`. -/
noncomputable def waitCost (E : BottleneckTolledEq B) : ℝ :=
  ∫ t in E.tA..E.tD, B.capacity * E.wait t

lemma waitCost_def (E : BottleneckTolledEq B) :
    E.waitCost = ∫ t in E.tA..E.tD, B.capacity * E.wait t := by rfl

lemma waitCost_nonneg (E : BottleneckTolledEq B) : 0 ≤ E.waitCost :=
  intervalIntegral.integral_nonneg E.tA_le_tD
    (fun t ht ↦ mul_nonneg B.hCapacity_pos.le (E.hWait_nonneg t ht))

lemma waitCost_eq_zero_of_zero_wait (E : BottleneckTolledEq B)
    (hw : ∀ t ∈ Set.Icc E.tA E.tD, E.wait t = 0) : E.waitCost = 0 := by
  rw [waitCost_def, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
    rw [Set.uIcc_of_le E.tA_le_tD] at ht; rw [hw t ht, mul_zero], intervalIntegral.integral_zero]

/-- Automatic interval integrability of `E.wait` on `[tA, tD]`. -/
lemma wait_intervalIntegrable (E : BottleneckTolledEq B) :
    IntervalIntegrable E.wait volume E.tA E.tD := by
  let trap : ℝ → ℝ := fun t ↦
    E.peakCost - B.earlyPenalty * max (E.tB - t) 0 - B.latePenalty * max (t - E.tC) 0
  have hcont : Continuous trap :=
    (continuous_const.sub
      (continuous_const.mul ((continuous_const.sub continuous_id).max continuous_const))).sub
      (continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const))
  refine ((hcont.intervalIntegrable E.tA E.tD).sub E.hToll_int).congr fun t ht ↦ ?_
  rw [Set.uIoc_of_le E.tA_le_tD] at ht
  have hsum : E.wait t + E.toll t = trap t := by
    dsimp only [trap]
    by_cases h1 : t ≤ E.tB
    · rw [E.hSum_early t ⟨ht.1.le, h1⟩, max_eq_left (sub_nonneg.mpr h1),
        max_eq_right (sub_nonpos.mpr (h1.trans E.htB_le_tC))]; ring
    · push Not at h1
      by_cases h2 : t ≤ E.tC
      · rw [E.hSum_mid t ⟨h1.le, h2⟩, max_eq_right (sub_nonpos.mpr h1.le),
          max_eq_right (sub_nonpos.mpr h2)]; ring
      · push Not at h2
        rw [E.hSum_late t ⟨h2.le, ht.2⟩, max_eq_right (sub_nonpos.mpr h1.le),
          max_eq_left (sub_nonneg.mpr h2.le)]; ring
  linarith

/-- Aggregate schedule-delay cost
`(e μ / 2)(1 - μ / λ)(tB - tA)^2 + (L μ / 2)(1 - μ / λ)(tD - tC)^2`. -/
noncomputable def schedCost (E : BottleneckTolledEq B) : ℝ :=
  (B.earlyPenalty * B.capacity / 2) * (1 - B.capacityRatio) * (E.tB - E.tA) ^ 2 +
    (B.latePenalty * B.capacity / 2) * (1 - B.capacityRatio) * (E.tD - E.tC) ^ 2

lemma schedCost_def (E : BottleneckTolledEq B) :
    E.schedCost =
      (B.earlyPenalty * B.capacity / 2) * (1 - B.capacityRatio) * (E.tB - E.tA) ^ 2 +
        (B.latePenalty * B.capacity / 2) * (1 - B.capacityRatio) * (E.tD - E.tC) ^ 2 := by rfl

lemma schedCost_nonneg (E : BottleneckTolledEq B) (hc : B.IsCongested) : 0 ≤ E.schedCost := by
  have h1r := (B.one_sub_capacityRatio_pos hc).le
  exact add_nonneg
    (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg B.hEarly_pos.le B.hCapacity_pos.le)
      two_pos.le) h1r) (sq_nonneg _))
    (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg B.hLate_pos.le B.hCapacity_pos.le)
      two_pos.le) h1r) (sq_nonneg _))

/-- Total system cost `SC` of an admissible tolled equilibrium schedule `E`. -/
noncomputable def systemCost (E : BottleneckTolledEq B) : ℝ :=
  B.transitCost * ((B.arrivalRate - B.capacity) * (E.tC - E.tB)) +
    B.carCost * (B.capacity * (E.tD - E.tA)) + E.schedCost + E.waitCost

lemma systemCost_def (E : BottleneckTolledEq B) :
    E.systemCost =
      B.transitCost * ((B.arrivalRate - B.capacity) * (E.tC - E.tB)) +
        B.carCost * (B.capacity * (E.tD - E.tA)) + E.schedCost + E.waitCost := by rfl

lemma systemCost_ge_noWait (E : BottleneckTolledEq B) :
    B.transitCost * ((B.arrivalRate - B.capacity) * (E.tC - E.tB)) +
      B.carCost * (B.capacity * (E.tD - E.tA)) + E.schedCost ≤ E.systemCost := by
  rw [systemCost_def]; linarith [E.waitCost_nonneg]

lemma systemCost_eq_of_zero_wait (E : BottleneckTolledEq B)
    (hw : ∀ t ∈ Set.Icc E.tA E.tD, E.wait t = 0) :
    E.systemCost =
      B.transitCost * ((B.arrivalRate - B.capacity) * (E.tC - E.tB)) +
        B.carCost * (B.capacity * (E.tD - E.tA)) + E.schedCost := by
  rw [systemCost_def, E.waitCost_eq_zero_of_zero_wait hw, add_zero]

/-- Equilibrium car-mode share `x_C(t*)` induced by `E`. -/
noncomputable def carShare (E : BottleneckTolledEq B) (tStar : ℝ) : ℝ :=
  if E.tB < tStar ∧ tStar < E.tC then B.capacityRatio else 1

lemma carShare_def (E : BottleneckTolledEq B) (tStar : ℝ) :
    E.carShare tStar = if E.tB < tStar ∧ tStar < E.tC then B.capacityRatio else 1 := by rfl

/-- FIFO desired-time bottleneck crossing map `t(t*)` induced by `E`. -/
noncomputable def crossTime (E : BottleneckTolledEq B) (tStar : ℝ) : ℝ :=
  if tStar ≤ E.tB then E.tB - (B.arrivalRate / B.capacity) * (E.tB - tStar)
  else if tStar ≤ E.tC then tStar
  else E.tC + (B.arrivalRate / B.capacity) * (tStar - E.tC)

lemma crossTime_def (E : BottleneckTolledEq B) (tStar : ℝ) :
    E.crossTime tStar =
      if tStar ≤ E.tB then E.tB - (B.arrivalRate / B.capacity) * (E.tB - tStar)
      else if tStar ≤ E.tC then tStar
      else E.tC + (B.arrivalRate / B.capacity) * (tStar - E.tC) := by rfl

/-- Equivalence between `E.systemCost` and the desired-time integral `B.systemCostDesired`
(Section 2.3, `subsec:perf-metrics`). -/
theorem systemCost_eq_desired (E : BottleneckTolledEq B) (hc : B.IsCongested) :
    E.systemCost = B.systemCostDesired E.carShare E.crossTime E.wait E.toll := by
  obtain ⟨_, hμ, hlam, _, _, _⟩ := syscost_ne_zero B
  have h1B := E.ht₁_le_tB; have hBC := E.htB_le_tC; have hC2 := E.htC_le_t₂
  have hAB := E.tA_le_tB; have hCD := E.tC_le_tD; have hAD := E.tA_le_tD
  have hc_ne : B.arrivalRate / B.capacity ≠ 0 := div_ne_zero hlam hμ
  have hrat_ge : 1 ≤ B.arrivalRate / B.capacity :=
    (one_le_div B.hCapacity_pos).mpr (B.isCongested_iff.mp hc).le
  set c := B.arrivalRate / B.capacity; set dE := E.tB - c * E.tB; set dL := E.tC - c * E.tC
  have hdE_t₁ : c * B.t₁ + dE = E.tA := by
    have : c * (E.tB - B.t₁) = E.tB - E.tA := by
      dsimp only [c]; rw [div_mul_eq_mul_div, ← E.hMass_early, mul_div_cancel_left₀ _ hμ]
    dsimp only [dE]; linarith
  have hdE_tB : c * E.tB + dE = E.tB := by dsimp only [dE]; ring
  have hdL_tC : c * E.tC + dL = E.tC := by dsimp only [dL]; ring
  have hdL_t₂ : c * B.t₂ + dL = E.tD := by
    have : c * (B.t₂ - E.tC) = E.tD - E.tC := by
      dsimp only [c]; rw [div_mul_eq_mul_div, ← E.hMass_late, mul_div_cancel_left₀ _ hμ]
    dsimp only [dL]; linarith
  have hw_AB := integral_sub_interval hAD E.wait_intervalIntegrable le_rfl hAB (hBC.trans hCD)
  have hw_BC := integral_sub_interval hAD E.wait_intervalIntegrable hAB hBC hCD
  have hw_CD := integral_sub_interval hAD E.wait_intervalIntegrable (hAB.trans hBC) hCD le_rfl
  obtain ⟨hwE_int, hwE_val⟩ := integral_comp_aff (a := B.t₁) (b := E.tB) hc_ne
    (by rwa [hdE_t₁, hdE_tB])
  obtain ⟨hwL_int, hwL_val⟩ := integral_comp_aff (a := E.tC) (b := B.t₂) hc_ne
    (by rwa [hdL_tC, hdL_t₂])
  let g : ℝ → ℝ := fun tStar ↦
    B.arrivalRate *
      (E.carShare tStar *
          (B.normUserCost E.wait E.toll (E.crossTime tStar) tStar - E.toll (E.crossTime tStar)) +
        (1 - E.carShare tStar) * B.transitCost)
  let gE : ℝ → ℝ := fun tStar ↦
    B.arrivalRate * B.carCost + (B.arrivalRate * B.earlyPenalty * (c - 1)) * (E.tB - tStar) +
      B.arrivalRate * E.wait (c * tStar + dE)
  let gM : ℝ → ℝ := fun tStar ↦
    (B.transitCost * (B.arrivalRate - B.capacity) + B.carCost * B.capacity) +
      B.capacity * E.wait tStar
  let gL : ℝ → ℝ := fun tStar ↦
    B.arrivalRate * B.carCost + (B.arrivalRate * B.latePenalty * (c - 1)) * (tStar - E.tC) +
      B.arrivalRate * E.wait (c * tStar + dL)
  have hgE_eq : ∀ tStar ∈ Set.Icc B.t₁ E.tB, g tStar = gE tStar := by
    intro tStar ht
    have hcr : E.crossTime tStar = c * tStar + dE := by
      rw [crossTime_def, ite_eq_left_iff.mpr (fun hn ↦ absurd ht.2 hn)]; dsimp only [c, dE]; ring
    have hle : c * tStar + dE ≤ tStar := by
      have : c * tStar + dE = tStar - (c - 1) * (E.tB - tStar) := by dsimp only [dE]; ring
      rw [this]; linarith [mul_nonneg (sub_nonneg.mpr hrat_ge) (sub_nonneg.mpr ht.2)]
    dsimp only [g, gE]
    rw [carShare_def, ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr ht.2 h.1).elim), hcr,
      one_mul, sub_self, zero_mul, add_zero, Bottleneck.normUserCost_eq_add_scheduleDelay,
      Bottleneck.scheduleDelay_early B hle]
    have : tStar - (c * tStar + dE) = (c - 1) * (E.tB - tStar) := by dsimp only [dE]; ring
    rw [this]; ring
  have hgM_eq : ∀ tStar ∈ Set.Ioo E.tB E.tC, g tStar = gM tStar := by
    intro tStar ht
    have hcr : E.crossTime tStar = tStar := by
      rw [crossTime_def, ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr ht.1 h).elim),
        ite_eq_left_iff.mpr (fun hn ↦ absurd ht.2.le hn)]
    dsimp only [g, gM]
    rw [carShare_def, ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨ht.1, ht.2⟩ hn), hcr,
      Bottleneck.normUserCost_eq_add_scheduleDelay, Bottleneck.scheduleDelay_self,
      Bottleneck.capacityRatio_def]
    field_simp; ring
  have hgL_eq : ∀ tStar ∈ Set.Ioc E.tC B.t₂, g tStar = gL tStar := by
    intro tStar ht
    have hcr : E.crossTime tStar = c * tStar + dL := by
      rw [crossTime_def, ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr (hBC.trans_lt ht.1) h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr ht.1 h).elim)]; dsimp only [c, dL]; ring
    have hle : tStar ≤ c * tStar + dL := by
      have : c * tStar + dL = tStar + (c - 1) * (tStar - E.tC) := by dsimp only [dL]; ring
      rw [this]; linarith [mul_nonneg (sub_nonneg.mpr hrat_ge) (sub_nonneg.mpr ht.1.le)]
    dsimp only [g, gL]
    rw [carShare_def, ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr ht.1.le h.2).elim), hcr,
      one_mul, sub_self, zero_mul, add_zero, Bottleneck.normUserCost_eq_add_scheduleDelay,
      Bottleneck.scheduleDelay_late B hle]
    have : c * tStar + dL - tStar = (c - 1) * (tStar - E.tC) := by dsimp only [dL]; ring
    rw [this]; ring
  have hp1 : IntervalIntegrable (fun tStar : ℝ ↦ B.arrivalRate * B.carCost +
      (B.arrivalRate * B.earlyPenalty * (c - 1)) * (E.tB - tStar)) volume B.t₁ E.tB :=
    intervalIntegrable_const.add
      (((continuous_const.sub continuous_id).const_mul _).intervalIntegrable B.t₁ E.tB)
  have hint_gM : IntervalIntegrable gM volume E.tB E.tC :=
    intervalIntegrable_const.add (hw_BC.const_mul B.capacity)
  have hp3 : IntervalIntegrable (fun tStar : ℝ ↦ B.arrivalRate * B.carCost +
      (B.arrivalRate * B.latePenalty * (c - 1)) * (tStar - E.tC)) volume E.tC B.t₂ :=
    intervalIntegrable_const.add
      (((continuous_id.sub continuous_const).const_mul _).intervalIntegrable E.tC B.t₂)
  have hne : ∀ᵐ tStar ∂volume, tStar ≠ E.tC := by simp [MeasureTheory.ae_iff]
  have hint1 : IntervalIntegrable g volume B.t₁ E.tB :=
    (hp1.add (hwE_int.const_mul B.arrivalRate)).congr fun tStar ht ↦ by
      rw [Set.uIoc_of_le h1B] at ht; exact (hgE_eq tStar ⟨ht.1.le, ht.2⟩).symm
  have hint2 : IntervalIntegrable g volume E.tB E.tC := by
    refine hint_gM.congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hBC]
    filter_upwards [hne] with tStar hneC ht
    exact (hgM_eq tStar ⟨ht.1, lt_of_le_of_ne ht.2 hneC⟩).symm
  have hint3 : IntervalIntegrable g volume E.tC B.t₂ :=
    (hp3.add (hwL_int.const_mul B.arrivalRate)).congr fun tStar ht ↦ by
      rw [Set.uIoc_of_le hC2] at ht; exact (hgL_eq tStar ht).symm
  have hw_coef : B.arrivalRate * c⁻¹ = B.capacity := by dsimp only [c]; field_simp
  have hI1 : ∫ tStar in B.t₁..E.tB, g tStar =
      B.carCost * (B.capacity * (E.tB - E.tA)) +
        (B.earlyPenalty * B.capacity / 2) * (1 - B.capacityRatio) * (E.tB - E.tA) ^ 2 +
        ∫ t in E.tA..E.tB, B.capacity * E.wait t := by
    rw [intervalIntegral.integral_congr fun tStar ht ↦
        hgE_eq tStar (by rwa [Set.uIcc_of_le h1B] at ht),
      intervalIntegral.integral_add hp1 (hwE_int.const_mul B.arrivalRate),
      integral_const_add_right_lin, intervalIntegral.integral_const_mul, hwE_val, hdE_t₁, hdE_tB,
      intervalIntegral.integral_const_mul, ← mul_assoc, hw_coef]
    have hm : E.tB - B.t₁ = (B.capacity / B.arrivalRate) * (E.tB - E.tA) := by
      have := E.hMass_early; field_simp; linarith
    have hc1 : B.arrivalRate * B.carCost * (E.tB - B.t₁) =
        B.carCost * (B.capacity * (E.tB - E.tA)) := by
      calc B.arrivalRate * B.carCost * (E.tB - B.t₁)
          = B.carCost * (B.arrivalRate * (E.tB - B.t₁)) := by ring
        _ = B.carCost * (B.capacity * (E.tB - E.tA)) := by rw [← E.hMass_early]
    have hs1 : B.arrivalRate * B.earlyPenalty * (c - 1) * (E.tB - B.t₁) ^ 2 / 2 =
        (B.earlyPenalty * B.capacity / 2) * (1 - B.capacityRatio) * (E.tB - E.tA) ^ 2 := by
      rw [hm, Bottleneck.capacityRatio_def]; dsimp only [c]; field_simp
    rw [hc1, hs1]
  have hI2 : ∫ tStar in E.tB..E.tC, g tStar =
      B.transitCost * ((B.arrivalRate - B.capacity) * (E.tC - E.tB)) +
        B.carCost * (B.capacity * (E.tC - E.tB)) + ∫ t in E.tB..E.tC, B.capacity * E.wait t := by
    have hcongr : ∫ tStar in E.tB..E.tC, g tStar = ∫ tStar in E.tB..E.tC, gM tStar := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hne] with tStar hneC ht
      rw [Set.uIoc_of_le hBC] at ht; exact hgM_eq tStar ⟨ht.1, lt_of_le_of_ne ht.2 hneC⟩
    rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const (hw_BC.const_mul B.capacity),
      intervalIntegral.integral_const, smul_eq_mul]; ring
  have hI3 : ∫ tStar in E.tC..B.t₂, g tStar =
      B.carCost * (B.capacity * (E.tD - E.tC)) +
        (B.latePenalty * B.capacity / 2) * (1 - B.capacityRatio) * (E.tD - E.tC) ^ 2 +
        ∫ t in E.tC..E.tD, B.capacity * E.wait t := by
    have hcongr : ∫ tStar in E.tC..B.t₂, g tStar = ∫ tStar in E.tC..B.t₂, gL tStar :=
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun tStar ht ↦
        hgL_eq tStar (by rwa [Set.uIoc_of_le hC2] at ht))
    rw [hcongr, intervalIntegral.integral_add hp3 (hwL_int.const_mul B.arrivalRate),
      integral_const_add_left_lin, intervalIntegral.integral_const_mul, hwL_val, hdL_tC, hdL_t₂,
      intervalIntegral.integral_const_mul, ← mul_assoc, hw_coef]
    have hm : B.t₂ - E.tC = (B.capacity / B.arrivalRate) * (E.tD - E.tC) := by
      have := E.hMass_late; field_simp; linarith
    have hc3 : B.arrivalRate * B.carCost * (B.t₂ - E.tC) =
        B.carCost * (B.capacity * (E.tD - E.tC)) := by
      calc B.arrivalRate * B.carCost * (B.t₂ - E.tC)
          = B.carCost * (B.arrivalRate * (B.t₂ - E.tC)) := by ring
        _ = B.carCost * (B.capacity * (E.tD - E.tC)) := by rw [← E.hMass_late]
    have hs3 : B.arrivalRate * B.latePenalty * (c - 1) * (B.t₂ - E.tC) ^ 2 / 2 =
        (B.latePenalty * B.capacity / 2) * (1 - B.capacityRatio) * (E.tD - E.tC) ^ 2 := by
      rw [hm, Bottleneck.capacityRatio_def]; dsimp only [c]; field_simp
    rw [hc3, hs3]
  have hw_tot : (∫ t in E.tA..E.tB, B.capacity * E.wait t) +
      (∫ t in E.tB..E.tC, B.capacity * E.wait t) +
      (∫ t in E.tC..E.tD, B.capacity * E.wait t) = E.waitCost := by
    rw [waitCost_def,
      ← intervalIntegral.integral_add_adjacent_intervals
        ((hw_AB.const_mul B.capacity).trans (hw_BC.const_mul B.capacity))
        (hw_CD.const_mul B.capacity),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hw_AB.const_mul B.capacity) (hw_BC.const_mul B.capacity)]
  rw [Bottleneck.systemCostDesired_def]
  change E.systemCost = ∫ tStar in B.t₁..B.t₂, g tStar
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3,
    ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    hI1, hI2, hI3, systemCost_def, schedCost_def]
  linarith [hw_tot]

end BottleneckTolledEq

/-! ### Total System Cost of Dynamic Revenue-Optimal Tolls -/

/-- Total system cost of `optDynamicEq` expressed in terms of the optimal middle-plateau
fraction `f* = optDynamicFrac B` (Appendix C.2, `apdx:pf-sc-comp`). -/
theorem optDynamicEq_systemCost_of_midFrac (B : Bottleneck) (hc : B.IsCongested)
    (hdiff : 0 ≤ B.costDiff) :
    (optDynamicEq B hc hdiff).systemCost =
      B.transitCost * (optDynamicFrac B * B.totalDemand * (1 - B.capacityRatio)) +
        B.carCost * (optDynamicFrac B * B.totalDemand * B.capacityRatio +
          (1 - optDynamicFrac B) * B.totalDemand) +
        B.totalDemand ^ 2 / (2 * B.capacity) * B.schedCoeff *
          (1 - optDynamicFrac B) ^ 2 * (1 - B.capacityRatio) := by
  set E := optDynamicEq B hc hdiff
  have hf : E.midFrac = optDynamicFrac B := optDynamicEq_midFrac B hc hdiff
  have hrev_eq : E.revenue = dynamicRevOfFrac B E.midFrac := by
    rw [optDynamicEq_revenue_eq_dynamicRevOfFrac B hc hdiff, hf]
  have hsum_int : E.waitCost + E.revenue =
      B.capacity * (E.peakCost * (E.tD - E.tA) -
        B.earlyPenalty * (E.tB - E.tA) ^ 2 / 2 - B.latePenalty * (E.tD - E.tC) ^ 2 / 2) := by
    have hfn : (fun t : ℝ ↦ B.capacity * E.wait t + B.capacity * E.toll t) =
        (fun t : ℝ ↦ B.capacity * (E.wait t + E.toll t)) := funext fun t ↦ (mul_add _ _ _).symm
    rw [BottleneckTolledEq.waitCost_def, BottleneckTolledEq.revenue_def,
      ← intervalIntegral.integral_add (E.wait_intervalIntegrable.const_mul B.capacity)
        (E.hToll_int.const_mul B.capacity), hfn, intervalIntegral.integral_const_mul]
    congr 1
    rw [integral_trapezoid_profile E.tA_le_tB E.htB_le_tC E.tC_le_tD
      (E.wait_intervalIntegrable.add E.hToll_int)
      (fun t ht ↦ E.hSum_early t ht) (fun t ht ↦ E.hSum_mid t ht) (fun t ht ↦ E.hSum_late t ht)]
    ring
  have hpeak := mul_le_mul_of_nonneg_right E.hPeak_le
    (mul_nonneg B.hCapacity_pos.le (sub_nonneg.mpr E.tA_le_tD))
  have hquad := E.quad_penalty_ge
  have hrew : B.capacity * (E.peakCost * (E.tD - E.tA) -
        B.earlyPenalty * (E.tB - E.tA) ^ 2 / 2 - B.latePenalty * (E.tD - E.tC) ^ 2 / 2) =
      E.peakCost * (B.capacity * (E.tD - E.tA)) -
        B.capacity * (B.earlyPenalty * (E.tB - E.tA) ^ 2 / 2 +
          B.latePenalty * (E.tD - E.tC) ^ 2 / 2) := by ring
  have hle_rev : E.waitCost + E.revenue ≤ dynamicRevOfFrac B E.midFrac := by
    rw [hsum_int, hrew, dynamicRevOfFrac_def, ← E.capacity_mul_total_duration]; linarith
  have hquad_eq :
      B.capacity * (B.earlyPenalty * (E.tB - E.tA) ^ 2 / 2 +
        B.latePenalty * (E.tD - E.tC) ^ 2 / 2) =
      B.totalDemand ^ 2 / (2 * B.capacity) * B.schedCoeff * (1 - E.midFrac) ^ 2 := by
    rw [dynamicRevOfFrac_def, ← E.capacity_mul_total_duration] at hrev_eq
    linarith [E.waitCost_nonneg]
  have htr : (B.arrivalRate - B.capacity) * (E.tC - E.tB) =
      optDynamicFrac B * B.totalDemand * (1 - B.capacityRatio) := by
    have hsub : E.tC - E.tB = optDynamicFrac B * B.rushDuration := by
      rw [← hf, BottleneckTolledEq.midFrac_def, div_mul_cancel₀ _ B.rushDuration_pos.ne']
    rw [hsub, Bottleneck.capacityRatio_def]
    have hlam := B.arrivalRate_pos.ne'
    calc (B.arrivalRate - B.capacity) * (optDynamicFrac B * B.rushDuration)
        = optDynamicFrac B * (B.arrivalRate * B.rushDuration) *
            (1 - B.capacity / B.arrivalRate) := by field_simp
      _ = optDynamicFrac B * B.totalDemand * (1 - B.capacity / B.arrivalRate) := by
          rw [B.arrivalRate_mul_rushDuration]
  have hsch : E.schedCost =
      B.totalDemand ^ 2 / (2 * B.capacity) * B.schedCoeff *
        (1 - optDynamicFrac B) ^ 2 * (1 - B.capacityRatio) := by
    rw [← hf, ← hquad_eq, BottleneckTolledEq.schedCost_def]; ring
  rw [BottleneckTolledEq.systemCost_def, htr, E.capacity_mul_total_duration, hf, hsch,
    (by linarith [E.waitCost_nonneg] : E.waitCost = 0), add_zero]

/-- Exact total system cost of `optDynamicEq` in the interior regime
`z_T - z_C ≤ dynamicThreshold` (`eq:dynamic-rev-opt-sc-expression`,
`arxiv_oct2026.tex:1973-1975`). -/
theorem optDynamicEq_systemCost_of_le_threshold (B : Bottleneck) (hc : B.IsCongested)
    (hdiff : 0 ≤ B.costDiff) (hle : B.costDiff ≤ B.dynamicThreshold) :
    (optDynamicEq B hc hdiff).systemCost =
      B.carCost * B.totalDemand * B.capacityRatio +
        B.transitCost * (1 - B.capacityRatio) * B.totalDemand -
        B.costDiff ^ 2 * B.capacity * (B.earlyPenalty + B.latePenalty) /
          (2 * B.earlyPenalty * B.latePenalty) *
          (1 - B.capacityRatio) ^ 2 * (1 + B.capacityRatio) := by
  obtain ⟨hD, hμ, hlam, he, hL, heL⟩ := syscost_ne_zero B
  have hthr_pos : 0 < B.dynamicThreshold := by
    rw [B.dynamicThreshold_eq_maxWait_div hc]
    exact div_pos B.maxWaitNoOutside_pos (B.one_sub_capacityRatio_pos hc)
  have h1f : 1 - optDynamicFrac B = B.costDiff / B.dynamicThreshold := by
    rw [one_sub_optDynamicFrac_eq_min B hc, min_eq_left ((div_le_one hthr_pos).mpr hle)]
  have hf : optDynamicFrac B = 1 - B.costDiff / B.dynamicThreshold := by linarith
  have h1r : 1 - B.capacityRatio ≠ 0 := (B.one_sub_capacityRatio_pos hc).ne'
  rw [optDynamicEq_systemCost_of_midFrac B hc hdiff, h1f, hf,
    B.dynamicThreshold_eq_maxWait_div hc, Bottleneck.maxWaitNoOutside_def,
    Bottleneck.schedCoeff_def, Bottleneck.costDiff_def]
  field_simp; ring

/-- Exact total system cost of `optDynamicEq` in the boundary regime
`dynamicThreshold < z_T - z_C` (`f* = 0`). -/
theorem optDynamicEq_systemCost_of_threshold_lt (B : Bottleneck) (hc : B.IsCongested)
    (hdiff : 0 ≤ B.costDiff) (hlt : B.dynamicThreshold < B.costDiff) :
    (optDynamicEq B hc hdiff).systemCost =
      B.carCost * B.totalDemand +
        B.totalDemand ^ 2 / (2 * B.capacity) * B.schedCoeff * (1 - B.capacityRatio) := by
  have hthr_pos : 0 < B.dynamicThreshold := by
    rw [B.dynamicThreshold_eq_maxWait_div hc]
    exact div_pos B.maxWaitNoOutside_pos (B.one_sub_capacityRatio_pos hc)
  have hf : optDynamicFrac B = 0 := by
    rw [optDynamicFrac_eq_max_div B hc,
      max_eq_right (sub_nonpos.mpr ((one_lt_div hthr_pos).mpr hlt).le)]
  rw [optDynamicEq_systemCost_of_midFrac B hc hdiff, hf]; ring

/-- Upper bound `SC(τ_d^*) ≤ z_C Λ (μ / λ) + z_T (1 - μ / λ) Λ` on the dynamic revenue-optimal
total system cost (Appendix C.2, `apdx:pf-sc-comp`). -/
theorem optDynamicEq_systemCost_le_cap (B : Bottleneck) (hc : B.IsCongested)
    (hdiff : 0 ≤ B.costDiff) :
    (optDynamicEq B hc hdiff).systemCost ≤
      B.carCost * B.totalDemand * B.capacityRatio +
        B.transitCost * (1 - B.capacityRatio) * B.totalDemand := by
  by_cases hle : B.costDiff ≤ B.dynamicThreshold
  · rw [optDynamicEq_systemCost_of_le_threshold B hc hdiff hle]
    have hnn := mul_nonneg (mul_nonneg
      (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg B.costDiff) B.hCapacity_pos.le)
        B.early_add_late_pos.le)
        (mul_nonneg (mul_nonneg two_pos.le B.hEarly_pos.le) B.hLate_pos.le))
      (sq_nonneg (1 - B.capacityRatio)))
      (by linarith [B.capacityRatio_pos] : 0 ≤ 1 + B.capacityRatio)
    linarith
  · push Not at hle
    rw [optDynamicEq_systemCost_of_threshold_lt B hc hdiff hle]
    have hthr : B.maxWaitNoOutside < B.costDiff := by
      have := B.dynamicThreshold_eq hc; have := B.staticLowerThreshold_pos hc; linarith
    have hgap :
        (B.carCost * B.totalDemand * B.capacityRatio +
            B.transitCost * (1 - B.capacityRatio) * B.totalDemand) -
          (B.carCost * B.totalDemand +
            B.totalDemand ^ 2 / (2 * B.capacity) * B.schedCoeff * (1 - B.capacityRatio)) =
        (1 - B.capacityRatio) * B.totalDemand * (B.costDiff - B.maxWaitNoOutside / 2) := by
      rw [Bottleneck.costDiff_def, B.maxWaitNoOutside_eq_mul_schedCoeff]
      have hμ := B.hCapacity_pos.ne'; field_simp; ring
    have hpos := mul_nonneg (mul_nonneg (B.one_sub_capacityRatio_pos hc).le B.hDemand_pos.le)
      (by linarith [B.maxWaitNoOutside_pos] : 0 ≤ B.costDiff - B.maxWaitNoOutside / 2)
    linarith

/-! ### Static Toll Total System Cost (`eq:sc-expression-toll-static`) -/

/-- Mixed-mode static toll total system cost `SC(τ)` for `τ ∈ [z_T - z_C - T_C, z_T - z_C]`
(Appendix E.2, `apdx:sco-static-toll`, `arxiv_oct2026.tex:2978-2981`). -/
noncomputable def mixedStaticSystemCost (B : Bottleneck) (τ : ℝ) : ℝ :=
  let w := B.costDiff - τ
  B.transitCost * (B.totalDemand - B.capacity * (B.earlyPenalty + B.latePenalty) * w /
      (B.earlyPenalty * B.latePenalty)) * (1 - B.capacity / B.arrivalRate) +
    B.carCost * B.capacity * w * (B.earlyPenalty + B.latePenalty) /
      (B.earlyPenalty * B.latePenalty) +
    B.carCost * (B.totalDemand - B.capacity * (B.earlyPenalty + B.latePenalty) * w /
      (B.earlyPenalty * B.latePenalty)) * (B.capacity / B.arrivalRate) +
    B.capacity * w ^ 2 / 2 * ((B.earlyPenalty + B.latePenalty) /
      (B.earlyPenalty * B.latePenalty)) * (1 - B.capacity / B.arrivalRate) +
    w * (B.totalDemand - B.capacity * (B.earlyPenalty + B.latePenalty) * w /
      (B.earlyPenalty * B.latePenalty)) * (B.capacity / B.arrivalRate) +
    B.capacity * w ^ 2 / 2 * ((B.earlyPenalty + B.latePenalty) /
      (B.earlyPenalty * B.latePenalty))

lemma mixedStaticSystemCost_def (B : Bottleneck) (τ : ℝ) :
    mixedStaticSystemCost B τ =
      let w := B.costDiff - τ
      B.transitCost * (B.totalDemand - B.capacity * (B.earlyPenalty + B.latePenalty) * w /
          (B.earlyPenalty * B.latePenalty)) * (1 - B.capacity / B.arrivalRate) +
        B.carCost * B.capacity * w * (B.earlyPenalty + B.latePenalty) /
          (B.earlyPenalty * B.latePenalty) +
        B.carCost * (B.totalDemand - B.capacity * (B.earlyPenalty + B.latePenalty) * w /
          (B.earlyPenalty * B.latePenalty)) * (B.capacity / B.arrivalRate) +
        B.capacity * w ^ 2 / 2 * ((B.earlyPenalty + B.latePenalty) /
          (B.earlyPenalty * B.latePenalty)) * (1 - B.capacity / B.arrivalRate) +
        w * (B.totalDemand - B.capacity * (B.earlyPenalty + B.latePenalty) * w /
          (B.earlyPenalty * B.latePenalty)) * (B.capacity / B.arrivalRate) +
        B.capacity * w ^ 2 / 2 * ((B.earlyPenalty + B.latePenalty) /
          (B.earlyPenalty * B.latePenalty)) := by rfl

/-- Equivalence between `mixedStaticSystemCost` (`arxiv_oct2026.tex:2978-2981`) and the
`T_C`-normalized formula (`eq:sc-expression-toll-static`, `arxiv_oct2026.tex:1980-1983`). -/
lemma mixedStaticSystemCost_eq_normalized (B : Bottleneck) (τ : ℝ) :
    mixedStaticSystemCost B τ =
      let w := B.costDiff - τ
      B.transitCost * (1 - w / B.maxWaitNoOutside) * B.totalDemand *
          (1 - B.capacity / B.arrivalRate) +
        B.carCost * (B.capacity * w * (1 / B.earlyPenalty + 1 / B.latePenalty) +
          (1 - w / B.maxWaitNoOutside) * (B.totalDemand * B.capacity / B.arrivalRate)) +
        B.capacity * w ^ 2 / 2 * (1 - B.capacity / B.arrivalRate) *
          (1 / B.earlyPenalty + 1 / B.latePenalty) +
        w * ((1 - w / B.maxWaitNoOutside) * (B.totalDemand * B.capacity / B.arrivalRate) +
          B.capacity * w / 2 * (1 / B.earlyPenalty + 1 / B.latePenalty)) := by
  obtain ⟨hD, hμ, hlam, he, hL, heL⟩ := syscost_ne_zero B
  rw [mixedStaticSystemCost_def, Bottleneck.maxWaitNoOutside_def]; field_simp; ring

/-- Quadratic expansion of `mixedStaticSystemCost B τ` in powers of `w = z_T - z_C - τ`. -/
lemma mixedStaticSystemCost_eq_quadratic (B : Bottleneck) (τ : ℝ) :
    mixedStaticSystemCost B τ =
      (B.carCost * B.totalDemand * B.capacityRatio +
        B.transitCost * (1 - B.capacityRatio) * B.totalDemand) +
      (B.totalDemand * B.capacityRatio -
        B.costDiff * (B.capacity * (B.earlyPenalty + B.latePenalty) /
          (B.earlyPenalty * B.latePenalty)) * (1 - B.capacityRatio)) * (B.costDiff - τ) +
      (B.capacity * (B.earlyPenalty + B.latePenalty) /
        (2 * B.earlyPenalty * B.latePenalty)) * (2 - 3 * B.capacityRatio) *
        (B.costDiff - τ) ^ 2 := by
  obtain ⟨_, _, hlam, he, hL, _⟩ := syscost_ne_zero B
  rw [mixedStaticSystemCost_def, Bottleneck.capacityRatio_def, Bottleneck.costDiff_def]
  field_simp; ring

/-- Full piecewise static-toll system cost `SC(τ)` for all `τ : ℝ`. -/
noncomputable def staticSystemCost (B : Bottleneck) (τ : ℝ) : ℝ :=
  if B.costDiff < τ then B.transitCost * B.totalDemand
  else if τ < B.costDiff - B.maxWaitNoOutside then
    mixedStaticSystemCost B (B.costDiff - B.maxWaitNoOutside)
  else mixedStaticSystemCost B τ

lemma staticSystemCost_def (B : Bottleneck) (τ : ℝ) :
    staticSystemCost B τ =
      if B.costDiff < τ then B.transitCost * B.totalDemand
      else if τ < B.costDiff - B.maxWaitNoOutside then
        mixedStaticSystemCost B (B.costDiff - B.maxWaitNoOutside)
      else mixedStaticSystemCost B τ := by rfl

lemma staticSystemCost_of_gt (B : Bottleneck) {τ : ℝ} (h : B.costDiff < τ) :
    staticSystemCost B τ = B.transitCost * B.totalDemand := by
  rw [staticSystemCost_def, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]

lemma staticSystemCost_of_lt_allCar (B : Bottleneck) {τ : ℝ}
    (h : τ < B.costDiff - B.maxWaitNoOutside) :
    staticSystemCost B τ = mixedStaticSystemCost B (B.costDiff - B.maxWaitNoOutside) := by
  have hnot : ¬(B.costDiff < τ) := by linarith [B.maxWaitNoOutside_pos]
  rw [staticSystemCost_def, ite_eq_right_iff.mpr (fun hn ↦ absurd hn hnot),
    ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]

lemma staticSystemCost_of_mem (B : Bottleneck) {τ : ℝ}
    (hlo : B.costDiff - B.maxWaitNoOutside ≤ τ) (hhi : τ ≤ B.costDiff) :
    staticSystemCost B τ = mixedStaticSystemCost B τ := by
  rw [staticSystemCost_def, ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hhi h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hlo h).elim)]

/-- Any admissible equilibrium schedule `E` with constant toll `τ`, peak cost `z_T - z_C`,
and zero boundary waiting times has total system cost `mixedStaticSystemCost B τ`. -/
theorem BottleneckTolledEq.systemCost_eq_mixed_of_static {B : Bottleneck}
    (E : BottleneckTolledEq B) {τ : ℝ}
    (htoll : ∀ t ∈ Set.Icc E.tA E.tD, E.toll t = τ)
    (hpeak : E.peakCost = B.costDiff) (hwA : E.wait E.tA = 0) (hwD : E.wait E.tD = 0) :
    E.systemCost = mixedStaticSystemCost B τ := by
  obtain ⟨hD, hμ, hlam, he, hL, heL⟩ := syscost_ne_zero B
  set w := B.costDiff - τ
  have hAB := E.tA_le_tB; have hBC := E.htB_le_tC; have hCD := E.tC_le_tD; have hAD := E.tA_le_tD
  have hlen_AB : E.tB - E.tA = w / B.earlyPenalty := by
    have h1 := E.hSum_early E.tA ⟨le_rfl, hAB⟩
    rw [hwA, htoll E.tA ⟨le_rfl, hAD⟩, zero_add, hpeak] at h1; dsimp only [w]; field_simp; linarith
  have hlen_CD : E.tD - E.tC = w / B.latePenalty := by
    have h1 := E.hSum_late E.tD ⟨hCD, le_rfl⟩
    rw [hwD, htoll E.tD ⟨hAD, le_rfl⟩, zero_add, hpeak] at h1; dsimp only [w]; field_simp; linarith
  have hlen_BC : E.tC - E.tB = (1 - w / B.maxWaitNoOutside) * B.rushDuration := by
    have h1 : B.capacity * ((E.tB - E.tA) + (E.tD - E.tC)) =
        B.arrivalRate * (B.rushDuration - (E.tC - E.tB)) := by
      rw [mul_add, E.hMass_early, E.hMass_late, Bottleneck.rushDuration_def]; ring
    rw [hlen_AB, hlen_CD, ← B.demand_div_arrivalRate] at h1
    have h1' : B.arrivalRate * (E.tC - E.tB) =
        B.totalDemand - B.capacity * w * (B.earlyPenalty + B.latePenalty) /
          (B.earlyPenalty * B.latePenalty) := by field_simp at h1 ⊢; linarith
    calc E.tC - E.tB
        = (B.arrivalRate * (E.tC - E.tB)) / B.arrivalRate := by rw [mul_div_cancel_left₀ _ hlam]
      _ = (B.totalDemand - B.capacity * w * (B.earlyPenalty + B.latePenalty) /
            (B.earlyPenalty * B.latePenalty)) / B.arrivalRate := by rw [h1']
      _ = (1 - w / B.maxWaitNoOutside) * B.rushDuration := by
            rw [Bottleneck.maxWaitNoOutside_def, ← B.demand_div_arrivalRate]; field_simp
  have hwait_cost : E.waitCost =
      B.capacity * (w * (E.tB - E.tA) - B.earlyPenalty * (E.tB - E.tA) ^ 2 / 2 +
        w * (E.tC - E.tB) + (w * (E.tD - E.tC) - B.latePenalty * (E.tD - E.tC) ^ 2 / 2)) := by
    rw [BottleneckTolledEq.waitCost_def, intervalIntegral.integral_const_mul]
    congr 1
    refine integral_trapezoid_profile hAB hBC hCD E.wait_intervalIntegrable
      (fun t ht ↦ by
        have h1 := E.hSum_early t ht
        rw [htoll t ⟨ht.1, ht.2.trans (hBC.trans hCD)⟩, hpeak] at h1; dsimp only [w]; linarith)
      (fun t ht ↦ by
        have h1 := E.hSum_mid t ht
        rw [htoll t ⟨hAB.trans ht.1, ht.2.trans hCD⟩, hpeak] at h1; dsimp only [w]; linarith)
      (fun t ht ↦ by
        have h1 := E.hSum_late t ht
        rw [htoll t ⟨(hAB.trans hBC).trans ht.1, ht.2⟩, hpeak] at h1; dsimp only [w]; linarith)
  have hdur : E.tD - E.tA = (E.tB - E.tA) + (E.tC - E.tB) + (E.tD - E.tC) := by ring
  rw [BottleneckTolledEq.systemCost_def, BottleneckTolledEq.schedCost_def, hwait_cost, hdur,
    hlen_AB, hlen_CD, hlen_BC, Bottleneck.capacityRatio_def, Bottleneck.maxWaitNoOutside_def,
    ← B.demand_div_arrivalRate, mixedStaticSystemCost_def]
  dsimp only; field_simp; ring

/-- Explicit trapezoidal equilibrium `BottleneckTolledEq B` under static toll `τ`, matching
`staticTollEq` and `staticSystemCost B τ`. -/
noncomputable def staticTrapezoidalEq (B : Bottleneck) (τ : ℝ) (hc : B.IsCongested)
    (hτ_lo : max 0 (B.costDiff - B.maxWaitNoOutside) ≤ τ) (hτ_hi : τ ≤ B.costDiff) :
    BottleneckTolledEq B where
  wait := trapWait B (B.costDiff - τ)
  toll := fun _ ↦ τ
  tA := trapTA B (B.costDiff - τ); tB := trapTB B (B.costDiff - τ)
  tC := trapTC B (B.costDiff - τ); tD := trapTD B (B.costDiff - τ)
  peakCost := B.costDiff
  htA_le_t₁ := trapTA_le_t₁ B hc (sub_nonneg.mpr hτ_hi)
  ht₁_le_tB := t₁_le_trapTB B (sub_nonneg.mpr hτ_hi)
  htB_le_tC := trapTB_le_trapTC B (by linarith [le_trans (le_max_right _ _) hτ_lo])
  htC_le_t₂ := trapTC_le_t₂ B (sub_nonneg.mpr hτ_hi)
  ht₂_le_tD := t₂_le_trapTD B hc (sub_nonneg.mpr hτ_hi)
  hPeak_le := le_rfl; hPeak_eq_of_lt := fun _ ↦ rfl
  hWait_nonneg := fun u _ ↦ trapWait_nonneg B (B.costDiff - τ) u
  hToll_nonneg := fun _ _ ↦ le_trans (le_max_left _ _) hτ_lo
  hSum_early := fun u hu ↦ by
    rw [trapWait_early B (by linarith [le_trans (le_max_right _ _) hτ_lo]) hu]; ring
  hSum_mid := fun u hu ↦ by rw [trapWait_mid B (sub_nonneg.mpr hτ_hi) hu]; ring
  hSum_late := fun u hu ↦ by
    rw [trapWait_late B (by linarith [le_trans (le_max_right _ _) hτ_lo]) hu]; ring
  hMass_early := trap_mass_early B (B.costDiff - τ)
  hMass_late := trap_mass_late B (B.costDiff - τ)
  hToll_int := intervalIntegrable_const

theorem staticTrapezoidalEq_systemCost_eq_mixed (B : Bottleneck) (τ : ℝ) (hc : B.IsCongested)
    (hτ_lo : max 0 (B.costDiff - B.maxWaitNoOutside) ≤ τ) (hτ_hi : τ ≤ B.costDiff) :
    (staticTrapezoidalEq B τ hc hτ_lo hτ_hi).systemCost = mixedStaticSystemCost B τ := by
  have hw0 : 0 ≤ B.costDiff - τ := sub_nonneg.mpr hτ_hi
  have hw1 : B.costDiff - τ ≤ B.maxWaitNoOutside := by linarith [le_trans (le_max_right _ _) hτ_lo]
  exact (staticTrapezoidalEq B τ hc hτ_lo hτ_hi).systemCost_eq_mixed_of_static
    (fun _ _ ↦ rfl) rfl (trapWait_start B hw0 hw1) (trapWait_end B hw0 hw1)

theorem staticTrapezoidalEq_systemCost (B : Bottleneck) (τ : ℝ) (hc : B.IsCongested)
    (hτ_lo : max 0 (B.costDiff - B.maxWaitNoOutside) ≤ τ) (hτ_hi : τ ≤ B.costDiff) :
    (staticTrapezoidalEq B τ hc hτ_lo hτ_hi).systemCost = staticSystemCost B τ := by
  rw [staticTrapezoidalEq_systemCost_eq_mixed,
    staticSystemCost_of_mem B (le_trans (le_max_right _ _) hτ_lo) hτ_hi]

lemma mixedStaticSystemCost_allCar (B : Bottleneck) :
    mixedStaticSystemCost B (B.costDiff - B.maxWaitNoOutside) =
      B.carCost * B.totalDemand +
        B.totalDemand ^ 2 * B.schedCoeff / (2 * B.capacity) * (1 - B.capacityRatio) +
        B.totalDemand ^ 2 * B.schedCoeff / (2 * B.capacity) := by
  obtain ⟨_, hμ, hlam, he, hL, heL⟩ := syscost_ne_zero B
  rw [mixedStaticSystemCost_def, Bottleneck.maxWaitNoOutside_def, Bottleneck.schedCoeff_def,
    Bottleneck.capacityRatio_def]
  have hw : B.costDiff - (B.costDiff - B.totalDemand * B.earlyPenalty * B.latePenalty /
      (B.capacity * (B.earlyPenalty + B.latePenalty))) =
      B.totalDemand * B.earlyPenalty * B.latePenalty /
        (B.capacity * (B.earlyPenalty + B.latePenalty)) := by ring
  rw [hw]; field_simp; ring

/-- Regime (i) (`z_T - z_C ≤ staticLowerThreshold`): `optStaticToll B = z_T - z_C`. -/
theorem staticSystemCost_opt_regime_one (B : Bottleneck)
    (hle : B.costDiff ≤ B.staticLowerThreshold) :
    staticSystemCost B (optStaticToll B) =
      B.carCost * B.totalDemand * B.capacityRatio +
        B.transitCost * (1 - B.capacityRatio) * B.totalDemand := by
  have hopt : optStaticToll B = B.costDiff := by
    rw [optStaticToll_def]; split_ifs with h
    · rw [le_antisymm hle h]
      have hle' : B.staticLowerThreshold - B.maxWaitNoOutside ≤
          B.staticLowerThreshold / 2 + B.staticLowerThreshold / 2 := by
        linarith [B.maxWaitNoOutside_pos]
      exact (max_eq_left hle').trans (by ring)
    · rfl
  rw [hopt, staticSystemCost_of_mem B (by linarith [B.maxWaitNoOutside_pos]) le_rfl,
    mixedStaticSystemCost_eq_quadratic, sub_self]; ring

/-- Regime (ii) (`staticLowerThreshold ≤ z_T - z_C ≤ staticUpperThreshold`): closed-form total
system cost at `τ_s^* = (z_T - z_C + staticLowerThreshold) / 2`
(Appendix C.2, `apdx:pf-sc-comp`). -/
theorem staticSystemCost_opt_regime_two (B : Bottleneck) (hc : B.IsCongested)
    (hlo : B.staticLowerThreshold ≤ B.costDiff) (hhi : B.costDiff ≤ B.staticUpperThreshold) :
    staticSystemCost B (optStaticToll B) =
      B.carCost * B.totalDemand * B.capacityRatio +
        B.transitCost * (1 - B.capacityRatio) * B.totalDemand -
        B.capacity * (2 * B.arrivalRate - B.capacity) /
          (8 * B.arrivalRate * B.earlyPenalty * B.latePenalty *
            (B.earlyPenalty + B.latePenalty) * (B.arrivalRate - B.capacity) ^ 2) *
          (B.costDiff * (B.earlyPenalty + B.latePenalty) * (B.arrivalRate - B.capacity) -
            B.totalDemand * B.earlyPenalty * B.latePenalty) ^ 2 := by
  obtain ⟨_, hμ, hlam, he, hL, heL⟩ := syscost_ne_zero B
  have hsub : B.arrivalRate - B.capacity ≠ 0 := (sub_pos.mpr (B.isCongested_iff.mp hc)).ne'
  have hup := B.staticUpperThreshold_eq hc
  have hopt : optStaticToll B = B.costDiff / 2 + B.staticLowerThreshold / 2 := by
    rw [optStaticToll_def]; split_ifs; exact max_eq_left (by linarith)
  have hopt_b := optStaticToll_bounds B hc ((B.staticLowerThreshold_pos hc).le.trans hlo)
  rw [staticSystemCost_of_mem B (le_trans (le_max_right _ _) hopt_b.1) hopt_b.2,
    mixedStaticSystemCost_eq_quadratic, hopt, Bottleneck.staticLowerThreshold_def,
    Bottleneck.capacityRatio_def]
  field_simp; ring

/-- Regime (iii) (`staticUpperThreshold < z_T - z_C`): closed-form total system cost at the
all-car static toll `τ_s^* = z_T - z_C - T_C` (`arxiv_oct2026.tex:1996` and `2037`). -/
theorem staticSystemCost_opt_regime_three (B : Bottleneck) (hc : B.IsCongested)
    (hgt : B.staticUpperThreshold < B.costDiff) :
    staticSystemCost B (optStaticToll B) =
      B.carCost * B.totalDemand +
        B.totalDemand ^ 2 * B.schedCoeff / (2 * B.capacity) * (1 - B.capacityRatio) +
        B.totalDemand ^ 2 * B.schedCoeff / (2 * B.capacity) := by
  have hup := B.staticUpperThreshold_eq hc
  have hlo : B.staticLowerThreshold ≤ B.costDiff := by linarith [B.maxWaitNoOutside_pos]
  have hopt : optStaticToll B = B.costDiff - B.maxWaitNoOutside := by
    rw [optStaticToll_def]; split_ifs; exact max_eq_right (by linarith)
  rw [hopt, staticSystemCost_of_mem B le_rfl (by linarith [B.maxWaitNoOutside_pos]),
    mixedStaticSystemCost_allCar]

/-- Upper bound `SC(τ_s^*) ≤ z_C Λ (μ / λ) + z_T (1 - μ / λ) Λ` on the static revenue-optimal
total system cost (Appendix C.2, `apdx:pf-sc-comp`). -/
theorem staticSystemCost_opt_le_cap (B : Bottleneck) (hc : B.IsCongested) :
    staticSystemCost B (optStaticToll B) ≤
      B.carCost * B.totalDemand * B.capacityRatio +
        B.transitCost * (1 - B.capacityRatio) * B.totalDemand := by
  by_cases h1 : B.costDiff ≤ B.staticLowerThreshold
  · rw [staticSystemCost_opt_regime_one B h1]
  · push Not at h1
    by_cases h2 : B.costDiff ≤ B.staticUpperThreshold
    · rw [staticSystemCost_opt_regime_two B hc h1.le h2]
      have hsub := sub_pos.mpr (B.isCongested_iff.mp hc)
      have hnum : 0 ≤ B.capacity * (2 * B.arrivalRate - B.capacity) :=
        mul_nonneg B.hCapacity_pos.le (by linarith [B.hCapacity_pos])
      have hden : 0 ≤ 8 * B.arrivalRate * B.earlyPenalty * B.latePenalty *
          (B.earlyPenalty + B.latePenalty) * (B.arrivalRate - B.capacity) ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          B.arrivalRate_pos.le) B.hEarly_pos.le) B.hLate_pos.le) B.early_add_late_pos.le)
          (sq_nonneg _)
      have hnn := mul_nonneg (div_nonneg hnum hden)
        (sq_nonneg (B.costDiff * (B.earlyPenalty + B.latePenalty) *
          (B.arrivalRate - B.capacity) - B.totalDemand * B.earlyPenalty * B.latePenalty))
      linarith
    · push Not at h2
      rw [staticSystemCost_opt_regime_three B hc h2]
      have hμ := B.hCapacity_pos.ne'; have hlam := B.arrivalRate_pos.ne'
      have heL := B.early_add_late_pos.ne'
      have hsub : B.arrivalRate - B.capacity ≠ 0 := (sub_pos.mpr (B.isCongested_iff.mp hc)).ne'
      have h1r := B.one_sub_capacityRatio_pos hc
      have h1r_ne : 1 - B.capacityRatio ≠ 0 := h1r.ne'
      have hup_eq : B.staticUpperThreshold =
          B.maxWaitNoOutside * (2 - B.capacityRatio) / (1 - B.capacityRatio) := by
        rw [B.staticUpperThreshold_eq hc, B.staticLowerThreshold_def,
          B.maxWaitNoOutside_def, Bottleneck.capacityRatio_def]; field_simp; ring
      have hgt_half : B.maxWaitNoOutside * (2 - B.capacityRatio) /
          (2 * (1 - B.capacityRatio)) < B.costDiff := by
        have hhalf : B.maxWaitNoOutside * (2 - B.capacityRatio) / (2 * (1 - B.capacityRatio)) =
            (B.maxWaitNoOutside * (2 - B.capacityRatio) / (1 - B.capacityRatio)) / 2 := by
          rw [div_div, mul_comm 2]
        have h2r : 0 < 2 - B.capacityRatio := by linarith [B.capacityRatio_lt_one hc]
        have hpos_tc : 0 < B.maxWaitNoOutside * (2 - B.capacityRatio) / (1 - B.capacityRatio) :=
          div_pos (mul_pos B.maxWaitNoOutside_pos h2r) h1r
        rw [hhalf]; linarith [hup_eq]
      have hgap :
          (B.carCost * B.totalDemand * B.capacityRatio +
              B.transitCost * (1 - B.capacityRatio) * B.totalDemand) -
            (B.carCost * B.totalDemand +
              B.totalDemand ^ 2 * B.schedCoeff / (2 * B.capacity) * (1 - B.capacityRatio) +
              B.totalDemand ^ 2 * B.schedCoeff / (2 * B.capacity)) =
          B.totalDemand * (1 - B.capacityRatio) *
            (B.costDiff - B.maxWaitNoOutside * (2 - B.capacityRatio) /
              (2 * (1 - B.capacityRatio))) := by
        rw [Bottleneck.costDiff_def, B.maxWaitNoOutside_eq_mul_schedCoeff,
          Bottleneck.capacityRatio_def]; field_simp; ring
      have hpos := mul_nonneg (mul_nonneg B.hDemand_pos.le h1r.le)
        (sub_nonneg.mpr hgt_half.le)
      linarith

end Papers.arxiv_2602_21495

end
