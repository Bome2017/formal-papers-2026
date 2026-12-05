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
public import Papers.arxiv_2602_21495.SystemCostBounds
public import Papers.arxiv_2602_21495.MFDDefs
public import Papers.arxiv_2602_21495.MFDDynamic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Static Tolling and System Cost under Triangular MFD

This module formalizes Section 4.2 (`subsec:static-tolls-mfd`, Theorem `thm:rev-static-tolls-mfd`),
Section 4.3 (`subsec:static-v-dynamic-triangular-mfd`), and Appendix E.3
(`apdx:derivation-tsc-triangular-mfd`) of Jalota, Di, and Elmachtoub, *Simple vs. Optimal
Congestion Pricing*, deriving closed-form static toll revenue under a triangular MFD, proving
`2 / (3 - μ_f / λ) ≥ 2 / 3` revenue and `2`-approximation system-cost guarantees for
`τ = z_T - z_C` under the combined threshold
`min {Λ e L / ((λ - μ_f)(e + L)), Λ e L / (μ_f (e + L))}`, establishing sharpness of the `T_C`
threshold, and evaluating all seven total system cost components.

## Main declarations
- `Papers.arxiv_2602_21495.triangularMFD_static_revenue_eq`: Theorem 5
  (`thm:rev-static-tolls-mfd`, `eq:rev-rlation-static-mfd`) closed-form static toll revenue under a
  triangular MFD.
- `Papers.arxiv_2602_21495.triangularMFD_static_revenue_at_costDiff_eq`,
  `Papers.arxiv_2602_21495.mfd_dynamic_revenue_le_mfdDynOptRevLow`,
  `Papers.arxiv_2602_21495.mfdDynOptRevLow_eq_optDynamicMFDEq_revenue`,
  `Papers.arxiv_2602_21495.staticSystemCost_at_costDiff_eq_mfdStaticCost`,
  `Papers.arxiv_2602_21495.triangularMFD_static_rev_ratio_ge`,
  `Papers.arxiv_2602_21495.triangularMFD_static_rev_ratio_mfd_ge`,
  `Papers.arxiv_2602_21495.triangularMFD_static_sc_le_two_opt`,
  `Papers.arxiv_2602_21495.mfdMinSystemCostLow_eq_minSystemCost`,
  `Papers.arxiv_2602_21495.triangularMFDStaticSystemCost_at_costDiff`,
  `Papers.arxiv_2602_21495.triangularMFD_static_sc_le_two_minSystemCost`,
  `Papers.arxiv_2602_21495.triangularMFD_section_4_3_combined`,
  `Papers.arxiv_2602_21495.section_4_3_sc_threshold_counterexample`: Section 4.3
  (`subsec:static-v-dynamic-triangular-mfd`) combined revenue and system-cost guarantees for static
  toll `τ = z_T - z_C` (bridged to MFD integrals, `optDynamicMFDEq`,
  `triangularMFDStaticSystemCost`, and `staticSystemCost`) and sharpness witness for `T_C`.
- `Papers.arxiv_2602_21495.triangularMFD_tsc_transit_ff_ontime`,
  `Papers.arxiv_2602_21495.triangularMFD_tsc_early_late_queuing`,
  `Papers.arxiv_2602_21495.triangularMFD_tsc_early_schedule_delay`,
  `Papers.arxiv_2602_21495.triangularMFD_tsc_late_schedule_delay`,
  `Papers.arxiv_2602_21495.triangularMFDStaticSystemCost`,
  `Papers.arxiv_2602_21495.triangularMFDStaticSystemCost_eq_closed_form`: Appendix E.3
  (`apdx:derivation-tsc-triangular-mfd`) exact flow-conservation derivation of all seven total
  system cost components and total system cost identity.

## Source correspondence
Formalizes Sections 4.2–4.3 (`subsec:static-tolls-mfd`, `subsec:static-v-dynamic-triangular-mfd`)
and Appendix E.3 (`apdx:derivation-tsc-triangular-mfd`) of `arXiv:2602.21495v3`
(`arxiv_oct2026.tex`), proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_21495

open MeasureTheory Set
open scoped Topology

/-! ### Section 4.2: Theorem 5 (Revenue under Static Tolls in Triangular MFD) -/

/-- Fundamental logarithmic integral for triangular MFD throughput along a linear waiting profile:
`∫_0^{w / c} n_j / (a + (w - c Δ)) dΔ = (n_j / c) * log (1 + w / a)`. -/
private lemma integral_triangular_linear {a nj c w : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hw : 0 ≤ w) :
    (∫ Δ in (0 : ℝ)..(w / c), nj / (a + (w - c * Δ))) = (nj / c) * Real.log (1 + w / a) := by
  have hwc : 0 ≤ w / c := div_nonneg hw hc.le
  have hpos : ∀ Δ ∈ uIcc (0 : ℝ) (w / c), 0 < a + (w - c * Δ) := by
    intro Δ hΔ
    rw [uIcc_of_le hwc] at hΔ
    have h1 : c * Δ ≤ w := by
      calc c * Δ ≤ c * (w / c) := mul_le_mul_of_nonneg_left hΔ.2 hc.le
        _ = w := mul_div_cancel₀ w hc.ne'
    linarith
  let F : ℝ → ℝ := fun Δ ↦ -(nj / c) * Real.log (a + (w - c * Δ))
  have hderiv : ∀ Δ ∈ uIcc (0 : ℝ) (w / c), HasDerivAt F (nj / (a + (w - c * Δ))) Δ := by
    intro Δ hΔ
    have hd1 : HasDerivAt (fun x : ℝ ↦ a + (w - c * x)) (-c) Δ := by
      have hmul : HasDerivAt (fun x : ℝ ↦ c * x) c Δ := by
        simpa using (hasDerivAt_id Δ).const_mul c
      simpa using (hmul.const_sub w).const_add a
    have hd2 := hd1.log (hpos Δ hΔ).ne'
    convert hd2.const_mul (-(nj / c)) using 1
    have hne : a + (w - c * Δ) ≠ 0 := (hpos Δ hΔ).ne'
    have hc' : c ≠ 0 := hc.ne'
    field_simp
  have hcont : ContinuousOn (fun Δ : ℝ ↦ nj / (a + (w - c * Δ))) (uIcc 0 (w / c)) :=
    continuousOn_const.div (by fun_prop) fun Δ hΔ ↦ (hpos Δ hΔ).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp only [F, mul_div_cancel₀ w hc.ne', sub_self, add_zero, mul_zero, sub_zero]
  have hlog : Real.log (a + w) - Real.log a = Real.log (1 + w / a) := by
    rw [← Real.log_div (by linarith) ha.ne']
    congr 1
    have ha' : a ≠ 0 := ha.ne'
    field_simp
  rw [← hlog]
  ring

/-- Peak-plateau throughput `μ_τ = n_j / (n_j / μ_f + z_T - z_C - τ)` under static toll `τ`. -/
noncomputable def triangularMFDStaticPeakFlow (B : Bottleneck) (T : TriangularMFD) (τ : ℝ) : ℝ :=
  T.throughputOfWait (B.costDiff - τ)

lemma triangularMFDStaticPeakFlow_def (B : Bottleneck) (T : TriangularMFD) (τ : ℝ) :
    triangularMFDStaticPeakFlow B T τ = T.throughputOfWait (B.costDiff - τ) := by rfl

/-- Early-plus-late car mass `N_e + N_L` under static toll `τ` in a triangular MFD. -/
noncomputable def triangularMFDStaticEarlyLateMass (B : Bottleneck) (T : TriangularMFD)
    (τ : ℝ) : ℝ :=
  T.jamAccum * ((B.earlyPenalty + B.latePenalty) / (B.earlyPenalty * B.latePenalty)) *
    Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum)

lemma triangularMFDStaticEarlyLateMass_def (B : Bottleneck) (T : TriangularMFD) (τ : ℝ) :
    triangularMFDStaticEarlyLateMass B T τ =
      T.jamAccum * ((B.earlyPenalty + B.latePenalty) / (B.earlyPenalty * B.latePenalty)) *
        Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum) := by rfl

/-- Minimum nonnegative static toll `\underline{τ}` with an indifferent user
(`thm:rev-static-tolls-mfd`). -/
noncomputable def triangularMFDStaticUnderlineTau (B : Bottleneck) (T : TriangularMFD) : ℝ :=
  max 0 (B.costDiff - (T.jamAccum / T.maxThroughput) *
    (Real.exp (B.totalDemand * B.earlyPenalty * B.latePenalty /
      (T.jamAccum * (B.earlyPenalty + B.latePenalty))) - 1))

lemma triangularMFDStaticUnderlineTau_def (B : Bottleneck) (T : TriangularMFD) :
    triangularMFDStaticUnderlineTau B T =
      max 0 (B.costDiff - (T.jamAccum / T.maxThroughput) *
        (Real.exp (B.totalDemand * B.earlyPenalty * B.latePenalty /
          (T.jamAccum * (B.earlyPenalty + B.latePenalty))) - 1)) := by rfl

lemma triangularMFDStaticEarlyLateMass_le_totalDemand (B : Bottleneck) (T : TriangularMFD)
    {τ : ℝ} (hlo : triangularMFDStaticUnderlineTau B T ≤ τ) (hhi : τ ≤ B.costDiff) :
    triangularMFDStaticEarlyLateMass B T τ ≤ B.totalDemand := by
  rw [triangularMFDStaticEarlyLateMass_def]; rw [triangularMFDStaticUnderlineTau_def] at hlo
  set E := B.totalDemand * B.earlyPenalty * B.latePenalty /
    (T.jamAccum * (B.earlyPenalty + B.latePenalty))
  have hlo' : B.costDiff - (T.jamAccum / T.maxThroughput) * (Real.exp E - 1) ≤ τ :=
    (le_max_right _ _).trans hlo
  have hnj := T.jamAccum_pos; have hμf := T.hMaxThroughput_pos
  have harg_pos : 0 < 1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum := by
    linarith [div_nonneg (mul_nonneg (sub_nonneg.mpr hhi) hμf.le) hnj.le]
  have harg_le : 1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum ≤ Real.exp E := by
    have hmul := mul_le_mul_of_nonneg_right (by linarith : B.costDiff - τ ≤
      (T.jamAccum / T.maxThroughput) * (Real.exp E - 1)) hμf.le
    have hsimp : T.jamAccum / T.maxThroughput * (Real.exp E - 1) * T.maxThroughput =
        (Real.exp E - 1) * T.jamAccum := by field_simp
    have hdiv : (B.costDiff - τ) * T.maxThroughput / T.jamAccum ≤ Real.exp E - 1 :=
      (div_le_iff₀ hnj).mpr (by linarith)
    linarith
  have hlog_le : Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum) ≤ E := by
    rw [← Real.log_exp E]; exact Real.log_le_log harg_pos harg_le
  have hcoeff_nn : 0 ≤ T.jamAccum *
      ((B.earlyPenalty + B.latePenalty) / (B.earlyPenalty * B.latePenalty)) :=
    mul_nonneg hnj.le (div_nonneg B.early_add_late_pos.le (mul_pos B.hEarly_pos B.hLate_pos).le)
  calc
    T.jamAccum * ((B.earlyPenalty + B.latePenalty) / (B.earlyPenalty * B.latePenalty)) *
        Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum)
      ≤ T.jamAccum * ((B.earlyPenalty + B.latePenalty) / (B.earlyPenalty * B.latePenalty)) * E :=
        mul_le_mul_of_nonneg_left hlog_le hcoeff_nn
    _ = B.totalDemand := by
        simp only [E]
        have := hnj.ne'; have := B.hEarly_pos.ne'; have := B.hLate_pos.ne'
        have := B.early_add_late_pos.ne'; field_simp

/-- Closed-form static toll revenue `R(τ)` under a triangular MFD (`eq:rev-rlation-static-mfd`). -/
noncomputable def triangularMFDStaticRev (B : Bottleneck) (T : TriangularMFD) (τ : ℝ) : ℝ :=
  τ * (B.totalDemand / B.arrivalRate *
      (T.jamAccum / (T.jamAccum / T.maxThroughput + (B.costDiff - τ))) +
    T.jamAccum * ((B.earlyPenalty + B.latePenalty) / (B.earlyPenalty * B.latePenalty)) *
      Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum) *
      (1 - (T.jamAccum / (T.jamAccum / T.maxThroughput + (B.costDiff - τ))) / B.arrivalRate))

lemma triangularMFDStaticRev_def (B : Bottleneck) (T : TriangularMFD) (τ : ℝ) :
    triangularMFDStaticRev B T τ =
      τ * (B.totalDemand / B.arrivalRate *
          (T.jamAccum / (T.jamAccum / T.maxThroughput + (B.costDiff - τ))) +
        T.jamAccum * ((B.earlyPenalty + B.latePenalty) / (B.earlyPenalty * B.latePenalty)) *
          Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum) *
          (1 - (T.jamAccum / (T.jamAccum / T.maxThroughput + (B.costDiff - τ))) /
            B.arrivalRate)) := by rfl

/-- Endogenous start time `t_B` of the middle plateau under static toll `τ` in a triangular MFD. -/
noncomputable def staticTB (B : Bottleneck) (T : TriangularMFD) (τ : ℝ) : ℝ :=
  B.t₁ + T.jamAccum / (B.arrivalRate * B.earlyPenalty) *
    Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum)

/-- Endogenous first crossing time `t_A` under static toll `τ` in a triangular MFD. -/
noncomputable def staticTA (B : Bottleneck) (T : TriangularMFD) (τ : ℝ) : ℝ :=
  staticTB B T τ - (B.costDiff - τ) / B.earlyPenalty

/-- Endogenous end time `t_C` of the middle plateau under static toll `τ` in a triangular MFD. -/
noncomputable def staticTC (B : Bottleneck) (T : TriangularMFD) (τ : ℝ) : ℝ :=
  B.t₂ - T.jamAccum / (B.arrivalRate * B.latePenalty) *
    Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum)

/-- Endogenous last crossing time `t_D` under static toll `τ` in a triangular MFD. -/
noncomputable def staticTD (B : Bottleneck) (T : TriangularMFD) (τ : ℝ) : ℝ :=
  staticTC B T τ + (B.costDiff - τ) / B.latePenalty

/-- Trapezoidal waiting-time profile `w(t)` under static toll `τ` in a triangular MFD. -/
noncomputable def staticWait (B : Bottleneck) (T : TriangularMFD) (τ t : ℝ) : ℝ :=
  max 0 ((B.costDiff - τ) - B.earlyPenalty * max (staticTB B T τ - t) 0 -
    B.latePenalty * max (t - staticTC B T τ) 0)

/-- Vehicle accumulation profile `n(t) = accumOfWait (w(t))` under static toll `τ`. -/
noncomputable def staticAccum (B : Bottleneck) (T : TriangularMFD) (τ t : ℝ) : ℝ :=
  T.accumOfWait (staticWait B T τ t)

lemma staticTB_def (B : Bottleneck) (T : TriangularMFD) (τ : ℝ) :
    staticTB B T τ = B.t₁ + T.jamAccum / (B.arrivalRate * B.earlyPenalty) *
      Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum) := by rfl

lemma staticTA_def (B : Bottleneck) (T : TriangularMFD) (τ : ℝ) :
    staticTA B T τ = staticTB B T τ - (B.costDiff - τ) / B.earlyPenalty := by rfl

lemma staticTC_def (B : Bottleneck) (T : TriangularMFD) (τ : ℝ) :
    staticTC B T τ = B.t₂ - T.jamAccum / (B.arrivalRate * B.latePenalty) *
      Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum) := by rfl

lemma staticTD_def (B : Bottleneck) (T : TriangularMFD) (τ : ℝ) :
    staticTD B T τ = staticTC B T τ + (B.costDiff - τ) / B.latePenalty := by rfl

lemma staticWait_def (B : Bottleneck) (T : TriangularMFD) (τ t : ℝ) :
    staticWait B T τ t = max 0 ((B.costDiff - τ) - B.earlyPenalty * max (staticTB B T τ - t) 0 -
      B.latePenalty * max (t - staticTC B T τ) 0) := by rfl

lemma staticAccum_def (B : Bottleneck) (T : TriangularMFD) (τ t : ℝ) :
    staticAccum B T τ t = T.accumOfWait (staticWait B T τ t) := by rfl

lemma staticWait_nonneg (B : Bottleneck) (T : TriangularMFD) (τ t : ℝ) :
    0 ≤ staticWait B T τ t := le_max_left _ _

lemma staticTB_le_staticTC (B : Bottleneck) (T : TriangularMFD) {τ : ℝ}
    (hlo : triangularMFDStaticUnderlineTau B T ≤ τ) (hhi : τ ≤ B.costDiff) :
    staticTB B T τ ≤ staticTC B T τ := by
  have hmass := triangularMFDStaticEarlyLateMass_le_totalDemand B T hlo hhi
  rw [triangularMFDStaticEarlyLateMass_def] at hmass
  rw [staticTB_def, staticTC_def]
  have hdur : B.t₂ - B.t₁ = B.totalDemand / B.arrivalRate := by
    rw [← B.rushDuration_def, ← B.demand_div_arrivalRate]
  have hsum : T.jamAccum / (B.arrivalRate * B.earlyPenalty) *
        Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum) +
      T.jamAccum / (B.arrivalRate * B.latePenalty) *
        Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum) =
      T.jamAccum * ((B.earlyPenalty + B.latePenalty) / (B.earlyPenalty * B.latePenalty)) *
        Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum) / B.arrivalRate := by
    have := B.arrivalRate_pos.ne'; have := B.hEarly_pos.ne'; have := B.hLate_pos.ne'
    field_simp; ring
  linarith [div_le_div_of_nonneg_right hmass B.arrivalRate_pos.le]

private lemma log_shift_le_div {B : Bottleneck} {T : TriangularMFD} {c τ : ℝ}
    (hcong : T.maxThroughput < B.arrivalRate) (hc : 0 < c) (hhi : τ ≤ B.costDiff) :
    T.jamAccum / (B.arrivalRate * c) *
      Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum) ≤ (B.costDiff - τ) / c := by
  have hw := sub_nonneg.mpr hhi; have hnj := T.jamAccum_pos
  have harg : 0 < 1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum := by
    linarith [div_nonneg (mul_nonneg hw T.hMaxThroughput_pos.le) hnj.le]
  calc
    T.jamAccum / (B.arrivalRate * c) *
        Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum)
      ≤ T.jamAccum / (B.arrivalRate * c) * ((B.costDiff - τ) * T.maxThroughput / T.jamAccum) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos harg])
          (div_nonneg hnj.le (mul_pos B.arrivalRate_pos hc).le)
    _ = (B.costDiff - τ) * T.maxThroughput / (B.arrivalRate * c) := by
        have := hnj.ne'; field_simp
    _ ≤ (B.costDiff - τ) / c := by
        rw [div_le_div_iff₀ (mul_pos B.arrivalRate_pos hc) hc]
        nlinarith [mul_le_mul_of_nonneg_left hcong.le hw]

lemma staticTA_le_t₁ (B : Bottleneck) (T : TriangularMFD)
    (hcong : T.maxThroughput < B.arrivalRate) {τ : ℝ} (hhi : τ ≤ B.costDiff) :
    staticTA B T τ ≤ B.t₁ := by
  rw [staticTA_def, staticTB_def]; linarith [log_shift_le_div hcong B.hEarly_pos hhi]

lemma t₂_le_staticTD (B : Bottleneck) (T : TriangularMFD)
    (hcong : T.maxThroughput < B.arrivalRate) {τ : ℝ} (hhi : τ ≤ B.costDiff) :
    B.t₂ ≤ staticTD B T τ := by
  rw [staticTD_def, staticTC_def]; linarith [log_shift_le_div hcong B.hLate_pos hhi]

lemma staticWait_early (B : Bottleneck) (T : TriangularMFD) {τ t : ℝ}
    (hlo : triangularMFDStaticUnderlineTau B T ≤ τ) (hhi : τ ≤ B.costDiff)
    (ht : t ∈ Icc (staticTA B T τ) (staticTB B T τ)) :
    staticWait B T τ t = (B.costDiff - τ) - B.earlyPenalty * (staticTB B T τ - t) := by
  have hBC := staticTB_le_staticTC B T hlo hhi
  rw [staticWait_def, max_eq_left (sub_nonneg.mpr ht.2),
    max_eq_right (sub_nonpos.mpr (ht.2.trans hBC)), mul_zero, sub_zero]
  refine max_eq_right ?_
  have h1 : staticTB B T τ - t ≤ (B.costDiff - τ) / B.earlyPenalty := by
    have := ht.1; rw [staticTA_def] at this; linarith
  have h2 := mul_le_mul_of_nonneg_left h1 B.hEarly_pos.le
  rw [mul_div_cancel₀ _ B.hEarly_pos.ne'] at h2; linarith

lemma staticWait_mid (B : Bottleneck) (T : TriangularMFD) {τ t : ℝ}
    (hhi : τ ≤ B.costDiff) (ht : t ∈ Icc (staticTB B T τ) (staticTC B T τ)) :
    staticWait B T τ t = B.costDiff - τ := by
  rw [staticWait_def, max_eq_right (sub_nonpos.mpr ht.1), max_eq_right (sub_nonpos.mpr ht.2)]
  simpa using sub_nonneg.mpr hhi

lemma staticWait_late (B : Bottleneck) (T : TriangularMFD) {τ t : ℝ}
    (hlo : triangularMFDStaticUnderlineTau B T ≤ τ) (hhi : τ ≤ B.costDiff)
    (ht : t ∈ Icc (staticTC B T τ) (staticTD B T τ)) :
    staticWait B T τ t = (B.costDiff - τ) - B.latePenalty * (t - staticTC B T τ) := by
  have hBC := staticTB_le_staticTC B T hlo hhi
  rw [staticWait_def, max_eq_right (sub_nonpos.mpr (hBC.trans ht.1)),
    max_eq_left (sub_nonneg.mpr ht.1), mul_zero, sub_zero]
  refine max_eq_right ?_
  have h1 : t - staticTC B T τ ≤ (B.costDiff - τ) / B.latePenalty := by
    have := ht.2; rw [staticTD_def] at this; linarith
  have h2 := mul_le_mul_of_nonneg_left h1 B.hLate_pos.le
  rw [mul_div_cancel₀ _ B.hLate_pos.ne'] at h2; linarith

/-- Early car mass integral `∫_{tA}^{tB} μ(n(t)) dt = (n_j / e) log(1 + w̄ μ_f / n_j)`. -/
lemma static_early_mass_integral (B : Bottleneck) (T : TriangularMFD) {τ : ℝ}
    (hlo : triangularMFDStaticUnderlineTau B T ≤ τ) (hhi : τ ≤ B.costDiff) :
    (∫ t in staticTA B T τ..staticTB B T τ, T.throughput (staticAccum B T τ t)) =
      (T.jamAccum / B.earlyPenalty) *
        Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum) := by
  have hAB : staticTA B T τ ≤ staticTB B T τ := by
    rw [staticTA_def]; linarith [div_nonneg (sub_nonneg.mpr hhi) B.hEarly_pos.le]
  have hEq : EqOn (fun t ↦ T.throughput (staticAccum B T τ t))
      (fun t ↦ T.jamAccum / (T.jamAccum / T.maxThroughput +
        ((B.costDiff - τ) - B.earlyPenalty * (staticTB B T τ - t))))
      (uIcc (staticTA B T τ) (staticTB B T τ)) := fun t ht ↦ by
    rw [uIcc_of_le hAB] at ht; dsimp only
    rw [staticAccum_def, T.throughput_accumOfWait (staticWait_nonneg B T τ t),
      T.throughputOfWait_def, staticWait_early B T hlo hhi ht]
  have hrew : (∫ t in staticTA B T τ..staticTB B T τ, T.jamAccum / (T.jamAccum / T.maxThroughput +
      ((B.costDiff - τ) - B.earlyPenalty * (staticTB B T τ - t)))) =
      ∫ Δ in (0 : ℝ)..((B.costDiff - τ) / B.earlyPenalty),
        T.jamAccum / (T.jamAccum / T.maxThroughput + ((B.costDiff - τ) - B.earlyPenalty * Δ)) := by
    have hsub_eq : staticTB B T τ - (B.costDiff - τ) / B.earlyPenalty = staticTA B T τ := rfl
    simpa [hsub_eq, sub_sub_cancel] using (intervalIntegral.integral_comp_sub_left
      (fun t ↦ T.jamAccum / (T.jamAccum / T.maxThroughput +
        ((B.costDiff - τ) - B.earlyPenalty * (staticTB B T τ - t))))
      (staticTB B T τ) (a := 0) (b := (B.costDiff - τ) / B.earlyPenalty)).symm
  rw [intervalIntegral.integral_congr hEq, hrew,
    integral_triangular_linear (div_pos T.jamAccum_pos T.hMaxThroughput_pos)
      B.hEarly_pos (sub_nonneg.mpr hhi)]
  congr 2; have := T.hMaxThroughput_pos.ne'; have := T.jamAccum_pos.ne'; field_simp

/-- Late car mass integral `∫_{tC}^{tD} μ(n(t)) dt = (n_j / L) log(1 + w̄ μ_f / n_j)`. -/
lemma static_late_mass_integral (B : Bottleneck) (T : TriangularMFD) {τ : ℝ}
    (hlo : triangularMFDStaticUnderlineTau B T ≤ τ) (hhi : τ ≤ B.costDiff) :
    (∫ t in staticTC B T τ..staticTD B T τ, T.throughput (staticAccum B T τ t)) =
      (T.jamAccum / B.latePenalty) *
        Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum) := by
  have hCD : staticTC B T τ ≤ staticTD B T τ := by
    rw [staticTD_def]; linarith [div_nonneg (sub_nonneg.mpr hhi) B.hLate_pos.le]
  have hEq : EqOn (fun t ↦ T.throughput (staticAccum B T τ t))
      (fun t ↦ T.jamAccum / (T.jamAccum / T.maxThroughput +
        ((B.costDiff - τ) - B.latePenalty * (t - staticTC B T τ))))
      (uIcc (staticTC B T τ) (staticTD B T τ)) := fun t ht ↦ by
    rw [uIcc_of_le hCD] at ht; dsimp only
    rw [staticAccum_def, T.throughput_accumOfWait (staticWait_nonneg B T τ t),
      T.throughputOfWait_def, staticWait_late B T hlo hhi ht]
  have hrew : (∫ t in staticTC B T τ..staticTD B T τ, T.jamAccum / (T.jamAccum / T.maxThroughput +
      ((B.costDiff - τ) - B.latePenalty * (t - staticTC B T τ)))) =
      ∫ Δ in (0 : ℝ)..((B.costDiff - τ) / B.latePenalty),
        T.jamAccum / (T.jamAccum / T.maxThroughput + ((B.costDiff - τ) - B.latePenalty * Δ)) := by
    have hadd_eq : staticTC B T τ + (B.costDiff - τ) / B.latePenalty = staticTD B T τ := rfl
    simpa [hadd_eq, add_sub_cancel_left] using (intervalIntegral.integral_comp_add_left
      (fun t ↦ T.jamAccum / (T.jamAccum / T.maxThroughput +
        ((B.costDiff - τ) - B.latePenalty * (t - staticTC B T τ))))
      (staticTC B T τ) (a := 0) (b := (B.costDiff - τ) / B.latePenalty)).symm
  rw [intervalIntegral.integral_congr hEq, hrew,
    integral_triangular_linear (div_pos T.jamAccum_pos T.hMaxThroughput_pos)
      B.hLate_pos (sub_nonneg.mpr hhi)]
  congr 2; have := T.hMaxThroughput_pos.ne'; have := T.jamAccum_pos.ne'; field_simp

/-- Total car ridership integral `∫_{tA}^{tD} μ(n(t)) dt` under static toll `τ`. -/
lemma static_total_car_mass (B : Bottleneck) (T : TriangularMFD) {τ : ℝ}
    (hlo : triangularMFDStaticUnderlineTau B T ≤ τ) (hhi : τ ≤ B.costDiff) :
    (∫ t in staticTA B T τ..staticTD B T τ, T.throughput (staticAccum B T τ t)) =
      B.totalDemand / B.arrivalRate *
          (T.jamAccum / (T.jamAccum / T.maxThroughput + (B.costDiff - τ))) +
        T.jamAccum * ((B.earlyPenalty + B.latePenalty) / (B.earlyPenalty * B.latePenalty)) *
          Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum) *
          (1 - (T.jamAccum / (T.jamAccum / T.maxThroughput + (B.costDiff - τ))) /
            B.arrivalRate) := by
  have hcont_w : Continuous (staticWait B T τ) := by
    have : staticWait B T τ = fun t ↦ max 0 ((B.costDiff - τ) -
        B.earlyPenalty * max (staticTB B T τ - t) 0 -
        B.latePenalty * max (t - staticTC B T τ) 0) := by ext t; exact staticWait_def B T τ t
    rw [this]; fun_prop
  have hcont_flow : Continuous (fun t ↦ T.throughput (staticAccum B T τ t)) := by
    have : (fun t ↦ T.throughput (staticAccum B T τ t)) =
        fun t ↦ T.jamAccum / (T.jamAccum / T.maxThroughput + staticWait B T τ t) := by
      ext t; rw [staticAccum_def, T.throughput_accumOfWait (staticWait_nonneg B T τ t),
        T.throughputOfWait_def]
    rw [this]
    exact continuous_const.div (continuous_const.add hcont_w) fun t ↦
      (add_pos_of_pos_of_nonneg (div_pos T.jamAccum_pos T.hMaxThroughput_pos)
        (staticWait_nonneg B T τ t)).ne'
  rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont_flow.intervalIntegrable (μ := volume) _ _)
        (hcont_flow.intervalIntegrable (μ := volume) _ _),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont_flow.intervalIntegrable (μ := volume) _ _)
        (hcont_flow.intervalIntegrable (μ := volume) _ _),
      static_early_mass_integral B T hlo hhi, static_late_mass_integral B T hlo hhi]
  have hmid : (∫ t in staticTB B T τ..staticTC B T τ, T.throughput (staticAccum B T τ t)) =
      (staticTC B T τ - staticTB B T τ) *
        (T.jamAccum / (T.jamAccum / T.maxThroughput + (B.costDiff - τ))) := by
    have hEq : EqOn (fun t ↦ T.throughput (staticAccum B T τ t))
        (fun _ ↦ T.jamAccum / (T.jamAccum / T.maxThroughput + (B.costDiff - τ)))
        (uIcc (staticTB B T τ) (staticTC B T τ)) := fun t ht ↦ by
      rw [uIcc_of_le (staticTB_le_staticTC B T hlo hhi)] at ht; dsimp only
      rw [staticAccum_def, T.throughput_accumOfWait (staticWait_nonneg B T τ t),
        T.throughputOfWait_def, staticWait_mid B T hhi ht]
    rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_const, smul_eq_mul]
  rw [hmid, staticTB_def, staticTC_def]
  have hdur : B.t₂ - B.t₁ = B.totalDemand / B.arrivalRate := by
    rw [← B.rushDuration_def, ← B.demand_div_arrivalRate]
  have he := B.hEarly_pos.ne'; have hL := B.hLate_pos.ne'; have hlam := B.arrivalRate_pos.ne'
  have hsub : B.t₂ - T.jamAccum / (B.arrivalRate * B.latePenalty) *
      Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum) -
      (B.t₁ + T.jamAccum / (B.arrivalRate * B.earlyPenalty) *
        Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum)) =
      B.totalDemand / B.arrivalRate -
        T.jamAccum * ((B.earlyPenalty + B.latePenalty) / (B.earlyPenalty * B.latePenalty)) *
          Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum) / B.arrivalRate := by
    have hdt : (B.t₂ - B.t₁) * B.arrivalRate = B.totalDemand := by
      rw [hdur, div_mul_cancel₀ _ hlam]
    field_simp; rw [← hdt]; ring
  rw [hsub]; field_simp; ring

/-- **Theorem 5** (`thm:rev-static-tolls-mfd`, `eq:rev-rlation-static-mfd`): for any static toll
`τ ∈ [\underline{τ}, z_T - z_C]` under a triangular MFD, equilibrium toll revenue equals
`triangularMFDStaticRev B T τ`. -/
theorem triangularMFD_static_revenue_eq (B : Bottleneck) (T : TriangularMFD) {τ : ℝ}
    (hlo : triangularMFDStaticUnderlineTau B T ≤ τ) (hhi : τ ≤ B.costDiff) :
    (∫ t in staticTA B T τ..staticTD B T τ, T.throughput (staticAccum B T τ t) * τ) =
      triangularMFDStaticRev B T τ := by
  rw [intervalIntegral.integral_mul_const, static_total_car_mass B T hlo hhi,
    triangularMFDStaticRev_def, mul_comm]

/-! ### Section 4.3: Static vs. Dynamic Tolling under Triangular MFD -/

/-- Dynamic revenue benchmark at capacity `μ_f` (`eq:dynamic-opt-rev` with `μ = μ_f`). -/
noncomputable def mfdDynOptRevLow (B : Bottleneck) (T : TriangularMFD) : ℝ :=
  B.costDiff * B.totalDemand * (T.maxThroughput / B.arrivalRate) +
    B.costDiff ^ 2 * T.maxThroughput * (B.earlyPenalty + B.latePenalty) /
      (2 * B.earlyPenalty * B.latePenalty) * (1 - T.maxThroughput / B.arrivalRate) ^ 2

lemma mfdDynOptRevLow_def (B : Bottleneck) (T : TriangularMFD) :
    mfdDynOptRevLow B T =
      B.costDiff * B.totalDemand * (T.maxThroughput / B.arrivalRate) +
        B.costDiff ^ 2 * T.maxThroughput * (B.earlyPenalty + B.latePenalty) /
          (2 * B.earlyPenalty * B.latePenalty) * (1 - T.maxThroughput / B.arrivalRate) ^ 2 := by rfl

/-- Minimum achievable total system cost `SC*` in the mixed-mode regime `0 < z_T - z_C ≤ T_C`
with peak capacity `μ_f` (Sections 3.4 and 4.3). -/
noncomputable def mfdMinSystemCostLow (B : Bottleneck) (T : TriangularMFD) : ℝ :=
  B.carCost * B.totalDemand + (1 - T.maxThroughput / B.arrivalRate) * B.totalDemand * B.costDiff -
    (1 - T.maxThroughput / B.arrivalRate) *
      (T.maxThroughput * (B.earlyPenalty + B.latePenalty) /
        (2 * B.earlyPenalty * B.latePenalty)) * B.costDiff ^ 2

lemma mfdMinSystemCostLow_def (B : Bottleneck) (T : TriangularMFD) :
    mfdMinSystemCostLow B T =
      B.carCost * B.totalDemand +
        (1 - T.maxThroughput / B.arrivalRate) * B.totalDemand * B.costDiff -
        (1 - T.maxThroughput / B.arrivalRate) *
          (T.maxThroughput * (B.earlyPenalty + B.latePenalty) /
            (2 * B.earlyPenalty * B.latePenalty)) * B.costDiff ^ 2 := by rfl

/-- Total system cost under static toll `τ = z_T - z_C` (free-flow capacity `μ_f`, zero delay). -/
noncomputable def mfdStaticCostAtCostDiff (B : Bottleneck) (T : TriangularMFD) : ℝ :=
  B.carCost * B.totalDemand * (T.maxThroughput / B.arrivalRate) +
    B.transitCost * (1 - T.maxThroughput / B.arrivalRate) * B.totalDemand

lemma mfdStaticCostAtCostDiff_def (B : Bottleneck) (T : TriangularMFD) :
    mfdStaticCostAtCostDiff B T =
      B.carCost * B.totalDemand * (T.maxThroughput / B.arrivalRate) +
        B.transitCost * (1 - T.maxThroughput / B.arrivalRate) * B.totalDemand := by rfl

/-- When `0 ≤ z_T - z_C`, the static toll `τ = z_T - z_C` lies in `[\underline{τ}, z_T - z_C]`
(`thm:rev-static-tolls-mfd`, `subsec:static-v-dynamic-triangular-mfd`). -/
lemma triangularMFDStaticUnderlineTau_le_costDiff (B : Bottleneck) (T : TriangularMFD)
    (hdiff_nn : 0 ≤ B.costDiff) :
    triangularMFDStaticUnderlineTau B T ≤ B.costDiff := by
  rw [triangularMFDStaticUnderlineTau_def]
  refine max_le hdiff_nn ?_
  have hE : 0 < B.totalDemand * B.earlyPenalty * B.latePenalty /
      (T.jamAccum * (B.earlyPenalty + B.latePenalty)) :=
    div_pos (mul_pos (mul_pos B.hDemand_pos B.hEarly_pos) B.hLate_pos)
      (mul_pos T.jamAccum_pos B.early_add_late_pos)
  have hsub : 0 ≤ (T.jamAccum / T.maxThroughput) *
      (Real.exp (B.totalDemand * B.earlyPenalty * B.latePenalty /
        (T.jamAccum * (B.earlyPenalty + B.latePenalty))) - 1) :=
    mul_nonneg (div_pos T.jamAccum_pos T.hMaxThroughput_pos).le
      (sub_nonneg.mpr (Real.one_le_exp hE.le))
  linarith

/-- Specialization of Theorem 5 (`triangularMFD_static_revenue_eq`) to `τ = z_T - z_C`: the
equilibrium MFD revenue integral equals `triangularMFDStaticRev B T B.costDiff`. -/
theorem triangularMFD_static_revenue_at_costDiff_eq (B : Bottleneck) (T : TriangularMFD)
    (hdiff_nn : 0 ≤ B.costDiff) :
    (∫ t in staticTA B T B.costDiff..staticTD B T B.costDiff,
        T.throughput (staticAccum B T B.costDiff t) * B.costDiff) =
      triangularMFDStaticRev B T B.costDiff :=
  triangularMFD_static_revenue_eq B T
    (triangularMFDStaticUnderlineTau_le_costDiff B T hdiff_nn) le_rfl

/-- At `τ = z_T - z_C`, static toll revenue equals `(z_T - z_C) Λ (μ_f / λ)`. -/
theorem triangularMFDStaticRev_at_costDiff (B : Bottleneck) (T : TriangularMFD) :
    triangularMFDStaticRev B T B.costDiff =
      B.costDiff * B.totalDemand * (T.maxThroughput / B.arrivalRate) := by
  rw [triangularMFDStaticRev_def]
  simp only [sub_self, zero_mul, zero_div, add_zero, Real.log_one, mul_zero]
  have := T.jamAccum_pos.ne'; have := T.hMaxThroughput_pos.ne'; have := B.arrivalRate_pos.ne'
  field_simp

/-- Any dynamic-toll MFD equilibrium `E` under an MFD `M` with peak throughput
`μ_f = T.maxThroughput` has revenue bounded above by `mfdDynOptRevLow B T` (linking Theorem 4 to
Section 4.3). -/
theorem mfd_dynamic_revenue_le_mfdDynOptRevLow {B : Bottleneck} {M : MFD} {T : TriangularMFD}
    (E : MFDTolledEq B M) (hμ : M.maxThroughput = T.maxThroughput)
    (hcong : M.maxThroughput < B.arrivalRate) :
    E.revenue ≤ mfdDynOptRevLow B T := by
  have hdom := E.mfd_dynamic_opt_le_critAccum hcong
  have hmid : (∫ t in E.tB..E.tC, M.maxThroughput * E.critToll t) =
      M.maxThroughput * B.costDiff * (E.tC - E.tB) := by
    have hEq : EqOn (fun t ↦ M.maxThroughput * E.critToll t)
        (fun _ ↦ M.maxThroughput * B.costDiff) (uIcc E.tB E.tC) := fun t ht ↦ by
      rw [uIcc_of_le E.htB_le_tC] at ht; dsimp only; rw [E.critToll_mid ht.1 ht.2]
    rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  set f₁ : ℝ := B.arrivalRate * (E.tB - B.t₁)
  set f₂ : ℝ := B.arrivalRate * (B.t₂ - E.tC)
  set x : ℝ := f₁ + f₂
  have hlam := B.arrivalRate_pos; have hμf := T.hMaxThroughput_pos
  have he := B.hEarly_pos; have hL := B.hLate_pos; have heL := B.early_add_late_pos
  have hdur : B.arrivalRate * (E.tC - E.tB) = B.totalDemand - x := by
    have := B.arrivalRate_mul_rushDuration; rw [Bottleneck.rushDuration_def] at this
    simp only [x, f₁, f₂]; linarith
  have hcrit_eq : (E.critAccumLift hcong).revenue =
      B.costDiff * B.totalDemand * (T.maxThroughput / B.arrivalRate) +
        B.costDiff * (1 - T.maxThroughput / B.arrivalRate) * x -
        (B.earlyPenalty * f₁ ^ 2 + B.latePenalty * f₂ ^ 2) / (2 * T.maxThroughput) := by
    rw [(E.critAccumLift hcong).revenue_split]
    simp only [MFDTolledEq.critAccumLift_accum, MFDTolledEq.critAccumLift_toll,
      MFDTolledEq.critAccumLift_tA, MFDTolledEq.critAccumLift_tB, MFDTolledEq.critAccumLift_tC,
      MFDTolledEq.critAccumLift_tD, M.throughput_at_crit]
    rw [E.crit_early_revenue, E.crit_late_revenue, hmid, E.critTA_def, E.critTD_def, hμ]
    have hsub_mid : E.tC - E.tB = (B.totalDemand - x) / B.arrivalRate :=
      (eq_div_iff hlam.ne').mpr (by linarith)
    have h1 : B.arrivalRate * (E.tB - B.t₁) = f₁ := rfl
    have h2 : B.arrivalRate * (B.t₂ - E.tC) = f₂ := rfl
    rw [h1, h2, hsub_mid]
    have := hμf.ne'; have := hlam.ne'; simp only [x]; field_simp; ring
  have hCS : B.earlyPenalty * B.latePenalty / (B.earlyPenalty + B.latePenalty) * x ^ 2 ≤
      B.earlyPenalty * f₁ ^ 2 + B.latePenalty * f₂ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ heL]
    simp only [x]; nlinarith [sq_nonneg (B.earlyPenalty * f₁ - B.latePenalty * f₂)]
  set A : ℝ := B.costDiff * (1 - T.maxThroughput / B.arrivalRate)
  set c : ℝ :=
    B.earlyPenalty * B.latePenalty / (2 * T.maxThroughput * (B.earlyPenalty + B.latePenalty))
  have hc_pos : 0 < c := div_pos (mul_pos he hL) (mul_pos (by linarith) heL)
  have hquad_id : A ^ 2 / (4 * c) - (A * x - c * x ^ 2) = c * (x - A / (2 * c)) ^ 2 := by
    have := hc_pos.ne'; field_simp; ring
  have hc1 : B.earlyPenalty * B.latePenalty / (B.earlyPenalty + B.latePenalty) * x ^ 2 /
      (2 * T.maxThroughput) = c * x ^ 2 := by
    simp only [c]; have := hμf.ne'; have := heL.ne'; field_simp
  have hc2 : A ^ 2 / (4 * c) =
      B.costDiff ^ 2 * T.maxThroughput * (B.earlyPenalty + B.latePenalty) /
        (2 * B.earlyPenalty * B.latePenalty) * (1 - T.maxThroughput / B.arrivalRate) ^ 2 := by
    simp only [A, c]; have := hμf.ne'; have := he.ne'; have := hL.ne'; have := heL.ne'
    field_simp; ring
  have hdiv := div_le_div_of_nonneg_right hCS (by linarith : (0 : ℝ) ≤ 2 * T.maxThroughput)
  rw [mfdDynOptRevLow_def]
  nlinarith [mul_nonneg hc_pos.le (sq_nonneg (x - A / (2 * c)))]

/-- Direct Theorem 4 revenue upper bound instantiated on the canonical MFD `T.toMFD` of a
triangular MFD `T` (`subsec:dynamic-tolls-mfd`, `subsec:static-v-dynamic-triangular-mfd`). -/
theorem triangularMFD_dynamic_revenue_le_mfdDynOptRevLow {B : Bottleneck} {T : TriangularMFD}
    (E : MFDTolledEq B T.toMFD) (hcong : T.maxThroughput < B.arrivalRate) :
    E.revenue ≤ mfdDynOptRevLow B T :=
  mfd_dynamic_revenue_le_mfdDynOptRevLow E
    T.toMFD_maxThroughput (T.toMFD_maxThroughput.symm ▸ hcong)

/-- Direct Theorem 4 optimality (`mfd_optDynamicEq_coincides`) instantiated on a triangular MFD
`T.toMFD` (`arxiv_oct2026.tex:1313, 1336`). -/
theorem triangularMFD_optDynamicEq_coincides (B : Bottleneck) (T : TriangularMFD)
    (hcap : B.capacity = T.maxThroughput) (hcong : T.maxThroughput < B.arrivalRate)
    (hdiff : 0 ≤ B.costDiff) :
    have hc : B.IsCongested := (Bottleneck.isCongested_iff B).mpr (hcap ▸ hcong)
    have hcap' : B.capacity = T.toMFD.maxThroughput := hcap.trans T.toMFD_maxThroughput.symm
    have hcong' : T.toMFD.maxThroughput < B.arrivalRate := T.toMFD_maxThroughput.symm ▸ hcong
    (MFDTolledEq.optDynamicMFDEq B T.toMFD hcap' hcong' hdiff).revenue =
        (optDynamicEq B hc hdiff).revenue ∧
      ∀ E : MFDTolledEq B T.toMFD,
        E.revenue ≤ (MFDTolledEq.optDynamicMFDEq B T.toMFD hcap' hcong' hdiff).revenue :=
  MFDTolledEq.mfd_optDynamicEq_coincides B T.toMFD
    (hcap.trans T.toMFD_maxThroughput.symm) (T.toMFD_maxThroughput.symm ▸ hcong) hdiff

/-- In Section 4.3 (`z_T - z_C ≤ Λ e L / ((λ - μ_f)(e + L))`), the optimal dynamic MFD
equilibrium revenue on `T.toMFD` equals `mfdDynOptRevLow B T`. -/
theorem mfdDynOptRevLow_eq_optDynamicMFDEq_revenue (B : Bottleneck) (T : TriangularMFD)
    (hcap : B.capacity = T.maxThroughput) (hcong : T.maxThroughput < B.arrivalRate)
    (hdiff_nn : 0 ≤ B.costDiff) (hdiff_le : B.costDiff ≤ B.staticLowerThreshold) :
    (MFDTolledEq.optDynamicMFDEq B T.toMFD
      (hcap.trans T.toMFD_maxThroughput.symm)
      (T.toMFD_maxThroughput.symm ▸ hcong) hdiff_nn).revenue =
      mfdDynOptRevLow B T := by
  have hc : B.IsCongested := (Bottleneck.isCongested_iff B).mpr (hcap ▸ hcong)
  have hdyn_le : B.costDiff ≤ B.dynamicThreshold :=
    hdiff_le.trans (by rw [B.dynamicThreshold_eq hc]; linarith [B.maxWaitNoOutside_pos])
  rw [(triangularMFD_optDynamicEq_coincides B T hcap hcong hdiff_nn).1,
    optDynamicEq_revenue_of_le_threshold B hc hdiff_nn hdyn_le, mfdDynOptRevLow_def, hcap]

/-- Bridge connecting `mfdStaticCostAtCostDiff B T` to the canonical bottleneck static system
cost `staticSystemCost B B.costDiff` when `B.capacity = T.maxThroughput`. -/
theorem staticSystemCost_at_costDiff_eq_mfdStaticCost (B : Bottleneck) (T : TriangularMFD)
    (hcap : B.capacity = T.maxThroughput) :
    staticSystemCost B B.costDiff = mfdStaticCostAtCostDiff B T := by
  rw [staticSystemCost_of_mem B (by linarith [B.maxWaitNoOutside_pos]) le_rfl,
    mixedStaticSystemCost_eq_quadratic, mfdStaticCostAtCostDiff_def,
    Bottleneck.capacityRatio_def, hcap]
  ring

/-- **Section 4.3 revenue guarantee** (`subsec:static-v-dynamic-triangular-mfd`): in the regime
`0 < z_T - z_C ≤ Λ e L / ((λ - μ_f)(e + L))`, the static toll `τ = z_T - z_C` achieves at least
a `2 / (3 - μ_f / λ)` (and hence `≥ 2 / 3`) fraction of the optimal dynamic revenue. -/
theorem triangularMFD_static_rev_ratio_ge (B : Bottleneck) (T : TriangularMFD)
    (hcap : B.capacity = T.maxThroughput) (hc : B.IsCongested)
    (hdiff_pos : 0 < B.costDiff) (hdiff_le : B.costDiff ≤ B.staticLowerThreshold) :
    2 / (3 - T.maxThroughput / B.arrivalRate) ≤
      triangularMFDStaticRev B T B.costDiff / mfdDynOptRevLow B T ∧
    (2 : ℝ) / 3 ≤ triangularMFDStaticRev B T B.costDiff / mfdDynOptRevLow B T := by
  have hcong : T.maxThroughput < B.arrivalRate := hcap ▸ (Bottleneck.isCongested_iff B).mp hc
  have hr_pos : 0 < T.maxThroughput / B.arrivalRate :=
    div_pos T.hMaxThroughput_pos B.arrivalRate_pos
  have hr_lt : T.maxThroughput / B.arrivalRate < 1 := (div_lt_one B.arrivalRate_pos).mpr hcong
  have hR_stat := triangularMFDStaticRev_at_costDiff B T
  have hR_stat_pos : 0 < triangularMFDStaticRev B T B.costDiff := by
    rw [hR_stat]; exact mul_pos (mul_pos hdiff_pos B.hDemand_pos) hr_pos
  have hden_pos : 0 < 2 * B.earlyPenalty * B.latePenalty :=
    mul_pos (mul_pos (by norm_num) B.hEarly_pos) B.hLate_pos
  have hterm_le : B.costDiff ^ 2 * T.maxThroughput * (B.earlyPenalty + B.latePenalty) /
      (2 * B.earlyPenalty * B.latePenalty) * (1 - T.maxThroughput / B.arrivalRate) ^ 2 ≤
      triangularMFDStaticRev B T B.costDiff * ((1 - T.maxThroughput / B.arrivalRate) / 2) := by
    rw [Bottleneck.staticLowerThreshold_def, hcap] at hdiff_le; rw [hR_stat]
    have hcoeff_nn : 0 ≤ B.costDiff * T.maxThroughput * (B.earlyPenalty + B.latePenalty) /
        (2 * B.earlyPenalty * B.latePenalty) * (1 - T.maxThroughput / B.arrivalRate) ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hdiff_pos.le T.hMaxThroughput_pos.le)
        B.early_add_late_pos.le) hden_pos.le) (sq_nonneg _)
    calc
      B.costDiff ^ 2 * T.maxThroughput * (B.earlyPenalty + B.latePenalty) /
          (2 * B.earlyPenalty * B.latePenalty) * (1 - T.maxThroughput / B.arrivalRate) ^ 2
        = B.costDiff * (B.costDiff * T.maxThroughput * (B.earlyPenalty + B.latePenalty) /
            (2 * B.earlyPenalty * B.latePenalty) * (1 - T.maxThroughput / B.arrivalRate) ^ 2) := by
          ring
      _ ≤ (B.totalDemand * B.earlyPenalty * B.latePenalty /
            ((B.arrivalRate - T.maxThroughput) * (B.earlyPenalty + B.latePenalty))) *
          (B.costDiff * T.maxThroughput * (B.earlyPenalty + B.latePenalty) /
            (2 * B.earlyPenalty * B.latePenalty) * (1 - T.maxThroughput / B.arrivalRate) ^ 2) :=
          mul_le_mul_of_nonneg_right hdiff_le hcoeff_nn
      _ = B.costDiff * B.totalDemand * (T.maxThroughput / B.arrivalRate) *
          ((1 - T.maxThroughput / B.arrivalRate) / 2) := by
          have := B.hEarly_pos.ne'; have := B.hLate_pos.ne'; have := B.early_add_late_pos.ne'
          have := (sub_pos.mpr hcong).ne'; have := B.arrivalRate_pos.ne'; field_simp
  have hR_dyn_pos : 0 < mfdDynOptRevLow B T := by
    rw [mfdDynOptRevLow_def, ← hR_stat]
    linarith [mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg B.costDiff)
      T.hMaxThroughput_pos.le) B.early_add_late_pos.le) hden_pos.le)
      (sq_nonneg (1 - T.maxThroughput / B.arrivalRate))]
  have hR_dyn_le : mfdDynOptRevLow B T ≤
      triangularMFDStaticRev B T B.costDiff * ((3 - T.maxThroughput / B.arrivalRate) / 2) := by
    rw [mfdDynOptRevLow_def, ← hR_stat]; linarith
  have h1 : 2 / (3 - T.maxThroughput / B.arrivalRate) ≤
      triangularMFDStaticRev B T B.costDiff / mfdDynOptRevLow B T :=
    (div_le_div_iff₀ (by linarith) hR_dyn_pos).mpr (by linarith)
  exact ⟨h1, ((div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)).trans h1⟩

/-- **Section 4.3 revenue guarantee (bridged to MFD integrals and `MFDTolledEq.optDynamicMFDEq`)**:
under `0 < z_T - z_C ≤ Λ e L / ((λ - μ_f)(e + L))`, the equilibrium MFD toll revenue at
`τ = z_T - z_C` achieves at least `2 / (3 - μ_f / λ)` (and `≥ 2 / 3`) of the optimal dynamic
MFD revenue. -/
theorem triangularMFD_static_rev_ratio_mfd_ge (B : Bottleneck) (T : TriangularMFD)
    (hcap : B.capacity = T.maxThroughput) (hc : B.IsCongested)
    (hdiff_pos : 0 < B.costDiff) (hdiff_le : B.costDiff ≤ B.staticLowerThreshold) :
    let revS := ∫ t in staticTA B T B.costDiff..staticTD B T B.costDiff,
      T.throughput (staticAccum B T B.costDiff t) * B.costDiff
    let revD := (MFDTolledEq.optDynamicMFDEq B T.toMFD
      (hcap.trans T.toMFD_maxThroughput.symm)
      (T.toMFD_maxThroughput.symm ▸ hcap ▸ (Bottleneck.isCongested_iff B).mp hc)
      hdiff_pos.le).revenue
    2 / (3 - T.maxThroughput / B.arrivalRate) ≤ revS / revD ∧ (2 : ℝ) / 3 ≤ revS / revD := by
  have hcong : T.maxThroughput < B.arrivalRate := hcap ▸ (Bottleneck.isCongested_iff B).mp hc
  dsimp only
  rw [triangularMFD_static_revenue_at_costDiff_eq B T hdiff_pos.le,
    mfdDynOptRevLow_eq_optDynamicMFDEq_revenue B T hcap hcong hdiff_pos.le hdiff_le]
  exact triangularMFD_static_rev_ratio_ge B T hcap hc hdiff_pos hdiff_le

/-- **Section 4.3 system cost guarantee** (`subsec:static-v-dynamic-triangular-mfd`, sharp
condition from Theorem 3): when `0 ≤ z_C` and `0 ≤ z_T - z_C ≤ T_C = Λ e L / (μ_f (e + L))`,
the static toll `τ = z_T - z_C` incurs at most twice the minimum achievable system cost `SC*`. -/
theorem triangularMFD_static_sc_le_two_opt (B : Bottleneck) (T : TriangularMFD)
    (hcap : B.capacity = T.maxThroughput) (hc : B.IsCongested)
    (hcar : 0 ≤ B.carCost) (hdiff_nn : 0 ≤ B.costDiff)
    (hdiff_le : B.costDiff ≤ B.maxWaitNoOutside) :
    mfdStaticCostAtCostDiff B T ≤ 2 * mfdMinSystemCostLow B T := by
  have hcong : T.maxThroughput < B.arrivalRate := hcap ▸ (Bottleneck.isCongested_iff B).mp hc
  have h1r : 0 < 1 - T.maxThroughput / B.arrivalRate :=
    sub_pos.mpr ((div_lt_one B.arrivalRate_pos).mpr hcong)
  rw [Bottleneck.maxWaitNoOutside_def, hcap] at hdiff_le
  have hquad : T.maxThroughput * (B.earlyPenalty + B.latePenalty) /
      (B.earlyPenalty * B.latePenalty) * B.costDiff ≤ B.totalDemand := by
    have hcoeff := div_nonneg (mul_nonneg T.hMaxThroughput_pos.le B.early_add_late_pos.le)
      (mul_pos B.hEarly_pos B.hLate_pos).le
    calc
      T.maxThroughput * (B.earlyPenalty + B.latePenalty) /
          (B.earlyPenalty * B.latePenalty) * B.costDiff
        ≤ T.maxThroughput * (B.earlyPenalty + B.latePenalty) /
            (B.earlyPenalty * B.latePenalty) *
            (B.totalDemand * B.earlyPenalty * B.latePenalty /
              (T.maxThroughput * (B.earlyPenalty + B.latePenalty))) :=
          mul_le_mul_of_nonneg_left hdiff_le hcoeff
      _ = B.totalDemand := by
          have := T.hMaxThroughput_pos.ne'; have := B.hEarly_pos.ne'
          have := B.hLate_pos.ne'; have := B.early_add_late_pos.ne'; field_simp
  have hterm : (1 - T.maxThroughput / B.arrivalRate) *
      (T.maxThroughput * (B.earlyPenalty + B.latePenalty) /
        (B.earlyPenalty * B.latePenalty) * B.costDiff ^ 2) ≤
      (1 - T.maxThroughput / B.arrivalRate) * (B.totalDemand * B.costDiff) :=
    mul_le_mul_of_nonneg_left (by
      have := mul_le_mul_of_nonneg_right hquad hdiff_nn; nlinarith) h1r.le
  rw [mfdStaticCostAtCostDiff_def, mfdMinSystemCostLow_def]
  rw [Bottleneck.costDiff_def] at hterm ⊢
  have hcar_nn : 0 ≤ B.carCost * B.totalDemand := mul_nonneg hcar B.hDemand_pos.le
  have h2 : 2 * ((1 - T.maxThroughput / B.arrivalRate) *
      (T.maxThroughput * (B.earlyPenalty + B.latePenalty) /
        (2 * B.earlyPenalty * B.latePenalty)) * (B.transitCost - B.carCost) ^ 2) =
      (1 - T.maxThroughput / B.arrivalRate) *
        (T.maxThroughput * (B.earlyPenalty + B.latePenalty) /
          (B.earlyPenalty * B.latePenalty) * (B.transitCost - B.carCost) ^ 2) := by ring
  linarith

/-- In the mixed-mode regime `0 < z_T - z_C ≤ T_C`, `mfdMinSystemCostLow B T` agrees with the
canonical bottleneck minimum system cost `minSystemCost B` when `B.capacity = T.maxThroughput`. -/
theorem mfdMinSystemCostLow_eq_minSystemCost (B : Bottleneck) (T : TriangularMFD)
    (hcap : B.capacity = T.maxThroughput) (hdiff_pos : 0 < B.costDiff)
    (hdiff_le : B.costDiff ≤ B.maxWaitNoOutside) :
    mfdMinSystemCostLow B T = minSystemCost B := by
  have hμ := T.hMaxThroughput_pos.ne'
  have hlam := B.arrivalRate_pos.ne'
  have he := B.hEarly_pos.ne'
  have hL := B.hLate_pos.ne'
  have heL := B.early_add_late_pos.ne'
  rcases hdiff_le.lt_or_eq with hlt | heq
  · rw [mfdMinSystemCostLow_def, minSystemCost_of_between B hdiff_pos hlt,
      Bottleneck.capacityRatio_def, Bottleneck.schedCoeff_def, hcap]
    field_simp
  · rw [mfdMinSystemCostLow_def, minSystemCost_of_ge_maxWait B heq.symm.le, heq,
      Bottleneck.maxWaitNoOutside_def, Bottleneck.schedCoeff_def, hcap]
    field_simp
    ring

/-! ### Appendix E.3: Total System Cost under Static Tolling for Triangular MFD -/

/-- Continuity of the equilibrium throughput profile `t ↦ μ(n(t))` under static toll `τ`. -/
private lemma continuous_staticThroughput (B : Bottleneck) (T : TriangularMFD) (τ : ℝ) :
    Continuous (fun t ↦ T.throughput (staticAccum B T τ t)) := by
  have hcont_w : Continuous (staticWait B T τ) := by
    have : staticWait B T τ = fun t ↦ max 0 ((B.costDiff - τ) -
        B.earlyPenalty * max (staticTB B T τ - t) 0 -
        B.latePenalty * max (t - staticTC B T τ) 0) := by ext t; exact staticWait_def B T τ t
    rw [this]; fun_prop
  have : (fun t ↦ T.throughput (staticAccum B T τ t)) =
      fun t ↦ T.jamAccum / (T.jamAccum / T.maxThroughput + staticWait B T τ t) := by
    ext t; rw [staticAccum_def, T.throughput_accumOfWait (staticWait_nonneg B T τ t),
      T.throughputOfWait_def]
  rw [this]
  exact continuous_const.div (continuous_const.add hcont_w) fun t ↦
    (add_pos_of_pos_of_nonneg (div_pos T.jamAccum_pos T.hMaxThroughput_pos)
      (staticWait_nonneg B T τ t)).ne'

/-- Queuing-delay integral helper:
`∫_0^{w/c} nj (w - c Δ) / (a + w - c Δ) dΔ = (nj / c) (w - a log(1 + w / a))`. -/
private lemma integral_triangular_queuing {a nj c w : ℝ} (ha : 0 < a) (hc : 0 < c) (hw : 0 ≤ w) :
    (∫ Δ in (0 : ℝ)..(w / c), nj * (w - c * Δ) / (a + (w - c * Δ))) =
      (nj / c) * (w - a * Real.log (1 + w / a)) := by
  have hwc : 0 ≤ w / c := div_nonneg hw hc.le
  have hpos : ∀ Δ ∈ uIcc (0 : ℝ) (w / c), 0 < a + (w - c * Δ) := fun Δ hΔ ↦ by
    rw [uIcc_of_le hwc] at hΔ
    have h1 : c * Δ ≤ w := by
      calc c * Δ ≤ c * (w / c) := mul_le_mul_of_nonneg_left hΔ.2 hc.le
        _ = w := mul_div_cancel₀ w hc.ne'
    linarith
  have hEq : EqOn (fun Δ ↦ nj * (w - c * Δ) / (a + (w - c * Δ)))
      (fun Δ ↦ nj - (nj * a) / (a + (w - c * Δ))) (uIcc 0 (w / c)) := fun Δ hΔ ↦ by
    dsimp only; have hne := (hpos Δ hΔ).ne'; field_simp; ring
  have hint : IntervalIntegrable (fun Δ ↦ (nj * a) / (a + (w - c * Δ))) volume 0 (w / c) :=
    (continuousOn_const.div (by fun_prop) fun Δ hΔ ↦ (hpos Δ hΔ).ne').intervalIntegrable
  rw [intervalIntegral.integral_congr hEq,
    intervalIntegral.integral_sub intervalIntegrable_const hint,
    intervalIntegral.integral_const, smul_eq_mul,
    integral_triangular_linear ha hc hw]
  ring

/-- Schedule-delay moment integral helper along the triangular MFD waiting profile:
`∫_0^{w/c} (nj / (a + w - c Δ)) * Δ dΔ = (nj / c^2) ((a + w) log(1 + w / a) - w)`. -/
private lemma integral_triangular_sched_moment {a nj c w : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hw : 0 ≤ w) :
    (∫ Δ in (0 : ℝ)..(w / c), nj / (a + (w - c * Δ)) * Δ) =
      (nj / c ^ 2) * ((a + w) * Real.log (1 + w / a) - w) := by
  have hwc : 0 ≤ w / c := div_nonneg hw hc.le
  have hpos : ∀ Δ ∈ uIcc (0 : ℝ) (w / c), 0 < a + (w - c * Δ) := fun Δ hΔ ↦ by
    rw [uIcc_of_le hwc] at hΔ
    have h1 : c * Δ ≤ w := by
      calc c * Δ ≤ c * (w / c) := mul_le_mul_of_nonneg_left hΔ.2 hc.le
        _ = w := mul_div_cancel₀ w hc.ne'
    linarith
  have hEq : EqOn (fun Δ ↦ nj / (a + (w - c * Δ)) * Δ)
      (fun Δ ↦ (nj * (a + w) / c) / (a + (w - c * Δ)) - nj / c) (uIcc 0 (w / c)) := fun Δ hΔ ↦ by
    dsimp only; have := (hpos Δ hΔ).ne'; have := hc.ne'; field_simp; ring
  have hcont : IntervalIntegrable (fun Δ ↦ (nj * (a + w) / c) / (a + (w - c * Δ)))
      volume 0 (w / c) :=
    (continuousOn_const.div (by fun_prop) fun Δ hΔ ↦ (hpos Δ hΔ).ne').intervalIntegrable
  rw [intervalIntegral.integral_congr hEq,
    intervalIntegral.integral_sub hcont intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, integral_triangular_linear ha hc hw]
  have := hc.ne'; field_simp; ring

/-- Self-convolution FTC identity for continuous functions (late branch):
`∫_a^b f(t) (∫_a^t f(s) ds) dt = (1 / 2) * (∫_a^b f(s) ds)^2`. -/
private lemma integral_mul_integral_right {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    (∫ t in a..b, f t * (∫ s in a..t, f s)) = (1 / 2 : ℝ) * (∫ s in a..b, f s) ^ 2 := by
  let H : ℝ → ℝ := fun t ↦ ∫ s in a..t, f s
  have hH : ∀ t : ℝ, HasDerivAt H (f t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable (μ := volume) a t)
      (hf.stronglyMeasurableAtFilter volume (𝓝 t)) hf.continuousAt
  have hH_cont : Continuous H := continuous_iff_continuousAt.mpr fun t ↦ (hH t).continuousAt
  have hF : ∀ t ∈ uIcc a b, HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * H x ^ 2) (f t * H t) t :=
    fun t _ ↦ by
      convert ((hH t).pow 2).const_mul (1 / 2 : ℝ) using 1
      ring
  have hcont : Continuous (fun t : ℝ ↦ f t * H t) := hf.mul hH_cont
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable (μ :=
    volume) a b)]
  simp only [H, intervalIntegral.integral_same, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, sub_zero]

/-- Self-convolution FTC identity for continuous functions (early branch):
`∫_a^b f(t) (∫_t^b f(s) ds) dt = (1 / 2) * (∫_a^b f(s) ds)^2`. -/
private lemma integral_mul_integral_left {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    (∫ t in a..b, f t * (∫ s in t..b, f s)) = (1 / 2 : ℝ) * (∫ s in a..b, f s) ^ 2 := by
  let G : ℝ → ℝ := fun t ↦ ∫ s in t..b, f s
  let H : ℝ → ℝ := fun t ↦ ∫ s in a..t, f s
  have hG_eq : G = fun t ↦ (∫ s in a..b, f s) - H t := by
    ext t
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) a t) (hf.intervalIntegrable (μ := volume) t b)
    dsimp only [G, H]; linarith
  have hH : ∀ t : ℝ, HasDerivAt H (f t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable (μ := volume) a t)
      (hf.stronglyMeasurableAtFilter volume (𝓝 t)) hf.continuousAt
  have hG : ∀ t : ℝ, HasDerivAt G (-f t) t := fun t ↦ by
    rw [hG_eq]
    simpa [zero_sub] using (hasDerivAt_const t (∫ s in a..b, f s)).fun_sub (hH t)
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun t ↦ (hG t).continuousAt
  have hF : ∀ t ∈ uIcc a b, HasDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * G x ^ 2) (f t * G t) t :=
    fun t _ ↦ by
      convert ((hG t).pow 2).const_mul (-(1 / 2 : ℝ)) using 1
      ring
  have hcont : Continuous (fun t : ℝ ↦ f t * G t) := hf.mul hG_cont
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable (μ :=
    volume) a b)]
  simp only [G, intervalIntegral.integral_same, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, neg_mul, sub_neg_eq_add]
  ring

/-- Flow-conservation identity for early desired exit times `t*(t)` on `[t_A, t_B]`
(`apdx:derivation-tsc-triangular-mfd`, `arxiv_oct2026.tex:3255`):
`t_1 + (1 / λ) ∫_{t_A}^t μ(n(s)) ds - t = t_B - t - (1 / λ) ∫_t^{t_B} μ(n(s)) ds`. -/
lemma static_early_desiredTime_eq (B : Bottleneck) (T : TriangularMFD) {τ : ℝ}
    (hlo : triangularMFDStaticUnderlineTau B T ≤ τ) (hhi : τ ≤ B.costDiff) (t : ℝ) :
    B.t₁ + (1 / B.arrivalRate) *
        (∫ s in staticTA B T τ..t, T.throughput (staticAccum B T τ s)) - t =
      (staticTB B T τ - t) - (1 / B.arrivalRate) *
        (∫ s in t..staticTB B T τ, T.throughput (staticAccum B T τ s)) := by
  have hcont := continuous_staticThroughput B T τ
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (staticTA B T τ) t)
    (hcont.intervalIntegrable (μ := volume) t (staticTB B T τ))
  rw [static_early_mass_integral B T hlo hhi] at hadd
  have htb := staticTB_def B T τ
  have hlam := B.arrivalRate_pos.ne'
  have he := B.hEarly_pos.ne'
  have hsplit : (1 / B.arrivalRate) *
      (∫ s in staticTA B T τ..t, T.throughput (staticAccum B T τ s)) +
      (1 / B.arrivalRate) *
      (∫ s in t..staticTB B T τ, T.throughput (staticAccum B T τ s)) =
      T.jamAccum / (B.arrivalRate * B.earlyPenalty) *
        Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum) := by
    rw [← mul_add, hadd]; field_simp
  linarith

/-- Flow-conservation identity for late desired exit times `t*(t)` on `[t_C, t_D]`
(`apdx:derivation-tsc-triangular-mfd`, `arxiv_oct2026.tex:3284`):
`t - (t_2 - (1 / λ) ∫_t^{t_D} μ(n(s)) ds) = t - t_C - (1 / λ) ∫_{t_C}^t μ(n(s)) ds`. -/
lemma static_late_desiredTime_eq (B : Bottleneck) (T : TriangularMFD) {τ : ℝ}
    (hlo : triangularMFDStaticUnderlineTau B T ≤ τ) (hhi : τ ≤ B.costDiff) (t : ℝ) :
    t - (B.t₂ - (1 / B.arrivalRate) *
        (∫ s in t..staticTD B T τ, T.throughput (staticAccum B T τ s))) =
      (t - staticTC B T τ) - (1 / B.arrivalRate) *
        (∫ s in staticTC B T τ..t, T.throughput (staticAccum B T τ s)) := by
  have hcont := continuous_staticThroughput B T τ
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (staticTC B T τ) t)
    (hcont.intervalIntegrable (μ := volume) t (staticTD B T τ))
  rw [static_late_mass_integral B T hlo hhi] at hadd
  have htc := staticTC_def B T τ
  have hlam := B.arrivalRate_pos.ne'
  have hL := B.hLate_pos.ne'
  have hsplit : (1 / B.arrivalRate) *
      (∫ s in staticTC B T τ..t, T.throughput (staticAccum B T τ s)) +
      (1 / B.arrivalRate) *
      (∫ s in t..staticTD B T τ, T.throughput (staticAccum B T τ s)) =
      T.jamAccum / (B.arrivalRate * B.latePenalty) *
        Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum) := by
    rw [← mul_add, hadd]; field_simp
  linarith

/-- **Appendix E.3 (`eq:transit-cost`, `eq:car-cost-ff`, `eq:on-time-users`)**: transit cost
`C_T(τ)`, free-flow car cost `C_F(τ)`, and on-time queuing delay `C_Q^O(τ)`. -/
theorem triangularMFD_tsc_transit_ff_ontime (B : Bottleneck) (T : TriangularMFD) {τ : ℝ}
    (hlo : triangularMFDStaticUnderlineTau B T ≤ τ) (hhi : τ ≤ B.costDiff) :
    B.transitCost *
      (B.totalDemand - ∫ t in staticTA B T τ..staticTD B T τ, T.throughput (staticAccum B T τ t)) =
      B.transitCost * (B.totalDemand -
        B.totalDemand / B.arrivalRate *
          (T.jamAccum / (T.jamAccum / T.maxThroughput + (B.costDiff - τ))) -
        T.jamAccum * ((B.earlyPenalty + B.latePenalty) / (B.earlyPenalty * B.latePenalty)) *
          Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum) *
          (1 - (T.jamAccum / (T.jamAccum / T.maxThroughput + (B.costDiff - τ))) /
            B.arrivalRate)) ∧
    B.carCost * (∫ t in staticTA B T τ..staticTD B T τ, T.throughput (staticAccum B T τ t)) =
      B.carCost * (B.totalDemand / B.arrivalRate *
          (T.jamAccum / (T.jamAccum / T.maxThroughput + (B.costDiff - τ))) +
        T.jamAccum * ((B.earlyPenalty + B.latePenalty) / (B.earlyPenalty * B.latePenalty)) *
          Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum) *
          (1 - (T.jamAccum / (T.jamAccum / T.maxThroughput + (B.costDiff - τ))) /
            B.arrivalRate)) ∧
    (∫ t in staticTB B T τ..staticTC B T τ,
        T.throughput (staticAccum B T τ t) * T.waitingTime (staticAccum B T τ t)) =
      (B.totalDemand / B.arrivalRate -
        1 / B.arrivalRate * T.jamAccum *
          ((B.earlyPenalty + B.latePenalty) / (B.earlyPenalty * B.latePenalty)) *
          Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum)) *
        (T.jamAccum / (T.jamAccum / T.maxThroughput + (B.costDiff - τ))) * (B.costDiff - τ) := by
  have htot := static_total_car_mass B T hlo hhi
  refine ⟨by rw [htot]; ring, by rw [htot], ?_⟩
  have hEq : EqOn
      (fun t ↦ T.throughput (staticAccum B T τ t) * T.waitingTime (staticAccum B T τ t))
      (fun _ ↦ T.jamAccum / (T.jamAccum / T.maxThroughput + (B.costDiff - τ)) * (B.costDiff - τ))
      (uIcc (staticTB B T τ) (staticTC B T τ)) := fun t ht ↦ by
    rw [uIcc_of_le (staticTB_le_staticTC B T hlo hhi)] at ht; dsimp only
    rw [staticAccum_def, T.throughput_accumOfWait (staticWait_nonneg B T τ t),
      T.waitingTime_accumOfWait (staticWait_nonneg B T τ t),
      T.throughputOfWait_def, staticWait_mid B T hhi ht]
  rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_const, smul_eq_mul,
    staticTB_def, staticTC_def]
  have hdur : (B.t₂ - B.t₁) * B.arrivalRate = B.totalDemand := by
    rw [← B.rushDuration_def, mul_comm, B.arrivalRate_mul_rushDuration]
  have := B.hEarly_pos.ne'; have := B.hLate_pos.ne'; have := B.arrivalRate_pos.ne'
  have hsub : B.t₂ - T.jamAccum / (B.arrivalRate * B.latePenalty) *
      Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum) -
      (B.t₁ + T.jamAccum / (B.arrivalRate * B.earlyPenalty) *
        Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum)) =
      B.totalDemand / B.arrivalRate - 1 / B.arrivalRate * T.jamAccum *
        ((B.earlyPenalty + B.latePenalty) / (B.earlyPenalty * B.latePenalty)) *
        Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum) := by
    field_simp; rw [← hdur]; ring
  rw [hsub]; ring

/-- **Appendix E.3 (`eq:early-queuing` and late queuing `C_Q^L(τ)`)**: exact integral and
closed-form evaluations of early and late queuing delays `C_Q^E(τ)` and `C_Q^L(τ)`. -/
theorem triangularMFD_tsc_early_late_queuing (B : Bottleneck) (T : TriangularMFD) {τ : ℝ}
    (hlo : triangularMFDStaticUnderlineTau B T ≤ τ) (hhi : τ ≤ B.costDiff) :
    (∫ t in staticTA B T τ..staticTB B T τ,
        T.throughput (staticAccum B T τ t) * T.waitingTime (staticAccum B T τ t)) =
      (T.jamAccum / B.earlyPenalty) *
        ((B.costDiff - τ) - (T.jamAccum / T.maxThroughput) *
          Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum)) ∧
    (∫ t in staticTC B T τ..staticTD B T τ,
        T.throughput (staticAccum B T τ t) * T.waitingTime (staticAccum B T τ t)) =
      (T.jamAccum / B.latePenalty) *
        ((B.costDiff - τ) - (T.jamAccum / T.maxThroughput) *
          Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum)) := by
  have ha := div_pos T.jamAccum_pos T.hMaxThroughput_pos
  have hw := sub_nonneg.mpr hhi
  have hratio : (B.costDiff - τ) / (T.jamAccum / T.maxThroughput) =
      (B.costDiff - τ) * T.maxThroughput / T.jamAccum := by
    have := T.jamAccum_pos.ne'; have := T.hMaxThroughput_pos.ne'; field_simp
  constructor
  · have hAB : staticTA B T τ ≤ staticTB B T τ := by
      rw [staticTA_def]; linarith [div_nonneg hw B.hEarly_pos.le]
    have hEq : EqOn
        (fun t ↦ T.throughput (staticAccum B T τ t) * T.waitingTime (staticAccum B T τ t))
        (fun t ↦ T.jamAccum * ((B.costDiff - τ) - B.earlyPenalty * (staticTB B T τ - t)) /
          (T.jamAccum / T.maxThroughput +
            ((B.costDiff - τ) - B.earlyPenalty * (staticTB B T τ - t))))
        (uIcc (staticTA B T τ) (staticTB B T τ)) := fun t ht ↦ by
      rw [uIcc_of_le hAB] at ht; dsimp only
      rw [staticAccum_def, T.throughput_accumOfWait (staticWait_nonneg B T τ t),
        T.waitingTime_accumOfWait (staticWait_nonneg B T τ t),
        T.throughputOfWait_def, staticWait_early B T hlo hhi ht, div_mul_eq_mul_div]
    have hrew : (∫ t in staticTA B T τ..staticTB B T τ,
        T.jamAccum * ((B.costDiff - τ) - B.earlyPenalty * (staticTB B T τ - t)) /
          (T.jamAccum / T.maxThroughput +
            ((B.costDiff - τ) - B.earlyPenalty * (staticTB B T τ - t)))) =
        ∫ Δ in (0 : ℝ)..((B.costDiff - τ) / B.earlyPenalty),
          T.jamAccum * ((B.costDiff - τ) - B.earlyPenalty * Δ) /
            (T.jamAccum / T.maxThroughput + ((B.costDiff - τ) - B.earlyPenalty * Δ)) := by
      have hsub_eq : staticTB B T τ - (B.costDiff - τ) / B.earlyPenalty = staticTA B T τ := rfl
      simpa [hsub_eq, sub_sub_cancel] using (intervalIntegral.integral_comp_sub_left
        (fun t ↦ T.jamAccum * ((B.costDiff - τ) - B.earlyPenalty * (staticTB B T τ - t)) /
          (T.jamAccum / T.maxThroughput +
            ((B.costDiff - τ) - B.earlyPenalty * (staticTB B T τ - t))))
        (staticTB B T τ) (a := 0) (b := (B.costDiff - τ) / B.earlyPenalty)).symm
    rw [intervalIntegral.integral_congr hEq, hrew,
      integral_triangular_queuing ha B.hEarly_pos hw, hratio]
  · have hCD : staticTC B T τ ≤ staticTD B T τ := by
      rw [staticTD_def]; linarith [div_nonneg hw B.hLate_pos.le]
    have hEq : EqOn
        (fun t ↦ T.throughput (staticAccum B T τ t) * T.waitingTime (staticAccum B T τ t))
        (fun t ↦ T.jamAccum * ((B.costDiff - τ) - B.latePenalty * (t - staticTC B T τ)) /
          (T.jamAccum / T.maxThroughput +
            ((B.costDiff - τ) - B.latePenalty * (t - staticTC B T τ))))
        (uIcc (staticTC B T τ) (staticTD B T τ)) := fun t ht ↦ by
      rw [uIcc_of_le hCD] at ht; dsimp only
      rw [staticAccum_def, T.throughput_accumOfWait (staticWait_nonneg B T τ t),
        T.waitingTime_accumOfWait (staticWait_nonneg B T τ t),
        T.throughputOfWait_def, staticWait_late B T hlo hhi ht, div_mul_eq_mul_div]
    have hrew : (∫ t in staticTC B T τ..staticTD B T τ,
        T.jamAccum * ((B.costDiff - τ) - B.latePenalty * (t - staticTC B T τ)) /
          (T.jamAccum / T.maxThroughput +
            ((B.costDiff - τ) - B.latePenalty * (t - staticTC B T τ)))) =
        ∫ Δ in (0 : ℝ)..((B.costDiff - τ) / B.latePenalty),
          T.jamAccum * ((B.costDiff - τ) - B.latePenalty * Δ) /
            (T.jamAccum / T.maxThroughput + ((B.costDiff - τ) - B.latePenalty * Δ)) := by
      have hadd_eq : staticTC B T τ + (B.costDiff - τ) / B.latePenalty = staticTD B T τ := rfl
      simpa [hadd_eq, add_sub_cancel_left] using (intervalIntegral.integral_comp_add_left
        (fun t ↦ T.jamAccum * ((B.costDiff - τ) - B.latePenalty * (t - staticTC B T τ)) /
          (T.jamAccum / T.maxThroughput +
            ((B.costDiff - τ) - B.latePenalty * (t - staticTC B T τ))))
        (staticTC B T τ) (a := 0) (b := (B.costDiff - τ) / B.latePenalty)).symm
    rw [intervalIntegral.integral_congr hEq, hrew,
      integral_triangular_queuing ha B.hLate_pos hw, hratio]

/-- **Appendix E.3 (`C_S^E(τ)`, `arxiv_oct2026.tex:3255-3282`)**: using the exact
flow-conservation earliness identity `t*(t) - t = t_B - t - (1 / λ) ∫_t^{t_B} μ(n(s)) ds`,
early schedule delay evaluates to
`(n_j / e) [(n_j / μ_f + w̄) log(1 + w̄ μ_f / n_j) - w̄ - (n_j / (2 λ)) log(1 +
  w̄ μ_f / n_j)^2]`. -/
theorem triangularMFD_tsc_early_schedule_delay (B : Bottleneck) (T : TriangularMFD) {τ : ℝ}
    (hlo : triangularMFDStaticUnderlineTau B T ≤ τ) (hhi : τ ≤ B.costDiff) :
    B.earlyPenalty * (∫ t in staticTA B T τ..staticTB B T τ,
        T.throughput (staticAccum B T τ t) *
          ((staticTB B T τ - t) - (1 / B.arrivalRate) *
            ∫ s in t..staticTB B T τ, T.throughput (staticAccum B T τ s))) =
      (T.jamAccum / B.earlyPenalty) *
        ((T.jamAccum / T.maxThroughput + (B.costDiff - τ)) *
          Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum) -
          (B.costDiff - τ) -
          (T.jamAccum / (2 * B.arrivalRate)) *
            Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum) ^ 2) := by
  have hw := sub_nonneg.mpr hhi
  have ha := div_pos T.jamAccum_pos T.hMaxThroughput_pos
  have he := B.hEarly_pos; have hnj := T.jamAccum_pos; have hμf := T.hMaxThroughput_pos
  have hlam := B.arrivalRate_pos
  have hAB : staticTA B T τ ≤ staticTB B T τ := by
    rw [staticTA_def]; linarith [div_nonneg hw he.le]
  have hcont_f := continuous_staticThroughput B T τ
  have hcont_G : Continuous (fun t ↦ ∫ s in t..staticTB B T τ,
    T.throughput (staticAccum B T τ s)) := by
    let H : ℝ → ℝ := fun t ↦ ∫ s in staticTA B T τ..t, T.throughput (staticAccum B T τ s)
    have hH : Continuous H := continuous_iff_continuousAt.mpr fun t ↦
      (intervalIntegral.integral_hasDerivAt_right (hcont_f.intervalIntegrable (μ := volume) _ t)
        (hcont_f.stronglyMeasurableAtFilter volume (𝓝 t)) hcont_f.continuousAt).continuousAt
    have hG_eq : (fun t ↦ ∫ s in t..staticTB B T τ, T.throughput (staticAccum B T τ s)) =
        fun t ↦ (∫ s in staticTA B T τ..staticTB B T τ, T.throughput (staticAccum B T τ s)) -
          H t := by
      ext t
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hcont_f.intervalIntegrable (μ := volume) (staticTA B T τ) t)
        (hcont_f.intervalIntegrable (μ := volume) t (staticTB B T τ))
      dsimp only [H]; linarith
    rw [hG_eq]; exact continuous_const.sub hH
  have hi1 : IntervalIntegrable
      (fun t ↦ T.throughput (staticAccum B T τ t) * (staticTB B T τ - t))
      volume (staticTA B T τ) (staticTB B T τ) :=
    (hcont_f.mul (continuous_const.sub continuous_id)).intervalIntegrable (μ := volume) _ _
  have hi2 : IntervalIntegrable
      (fun t ↦ (1 / B.arrivalRate) * (T.throughput (staticAccum B T τ t) *
        ∫ s in t..staticTB B T τ, T.throughput (staticAccum B T τ s)))
      volume (staticTA B T τ) (staticTB B T τ) :=
    (continuous_const.mul (hcont_f.mul hcont_G)).intervalIntegrable (μ := volume) _ _
  have hsplit : (∫ t in staticTA B T τ..staticTB B T τ,
      T.throughput (staticAccum B T τ t) *
        ((staticTB B T τ - t) - (1 / B.arrivalRate) *
          ∫ s in t..staticTB B T τ, T.throughput (staticAccum B T τ s))) =
      (∫ t in staticTA B T τ..staticTB B T τ,
        T.throughput (staticAccum B T τ t) * (staticTB B T τ - t)) -
      (1 / B.arrivalRate) * (∫ t in staticTA B T τ..staticTB B T τ,
        T.throughput (staticAccum B T τ t) *
          ∫ s in t..staticTB B T τ, T.throughput (staticAccum B T τ s)) := by
    have hfn : (fun t ↦ T.throughput (staticAccum B T τ t) *
          ((staticTB B T τ - t) - (1 / B.arrivalRate) *
            ∫ s in t..staticTB B T τ, T.throughput (staticAccum B T τ s))) =
        fun t ↦ T.throughput (staticAccum B T τ t) * (staticTB B T τ - t) -
          (1 / B.arrivalRate) * (T.throughput (staticAccum B T τ t) *
            ∫ s in t..staticTB B T τ, T.throughput (staticAccum B T τ s)) := by
      ext t; ring
    rw [hfn, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
  have hterm1 : (∫ t in staticTA B T τ..staticTB B T τ,
      T.throughput (staticAccum B T τ t) * (staticTB B T τ - t)) =
      (T.jamAccum / B.earlyPenalty ^ 2) *
        ((T.jamAccum / T.maxThroughput + (B.costDiff - τ)) *
          Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum) - (B.costDiff - τ)) := by
    have hEq : EqOn (fun t ↦ T.throughput (staticAccum B T τ t) * (staticTB B T τ - t))
        (fun t ↦ T.jamAccum / (T.jamAccum / T.maxThroughput +
          ((B.costDiff - τ) - B.earlyPenalty * (staticTB B T τ - t))) * (staticTB B T τ - t))
        (uIcc (staticTA B T τ) (staticTB B T τ)) := fun t ht ↦ by
      rw [uIcc_of_le hAB] at ht; dsimp only
      rw [staticAccum_def, T.throughput_accumOfWait (staticWait_nonneg B T τ t),
        T.throughputOfWait_def, staticWait_early B T hlo hhi ht]
    have hcomp : (∫ t in staticTA B T τ..staticTB B T τ,
        T.jamAccum / (T.jamAccum / T.maxThroughput +
          ((B.costDiff - τ) - B.earlyPenalty * (staticTB B T τ - t))) * (staticTB B T τ - t)) =
        ∫ Δ in (0 : ℝ)..((B.costDiff - τ) / B.earlyPenalty),
          T.jamAccum / (T.jamAccum / T.maxThroughput +
            ((B.costDiff - τ) - B.earlyPenalty * Δ)) * Δ := by
      have hsub_eq : staticTB B T τ - (B.costDiff - τ) / B.earlyPenalty = staticTA B T τ := rfl
      simpa [hsub_eq, sub_sub_cancel] using (intervalIntegral.integral_comp_sub_left
        (fun t ↦ T.jamAccum / (T.jamAccum / T.maxThroughput +
          ((B.costDiff - τ) - B.earlyPenalty * (staticTB B T τ - t))) * (staticTB B T τ - t))
        (staticTB B T τ) (a := 0) (b := (B.costDiff - τ) / B.earlyPenalty)).symm
    have hratio : (B.costDiff - τ) / (T.jamAccum / T.maxThroughput) =
        (B.costDiff - τ) * T.maxThroughput / T.jamAccum := by
      have := hnj.ne'; have := hμf.ne'; field_simp
    rw [intervalIntegral.integral_congr hEq, hcomp,
      integral_triangular_sched_moment ha he hw, hratio]
  have hterm2 : (∫ t in staticTA B T τ..staticTB B T τ,
      T.throughput (staticAccum B T τ t) *
        ∫ s in t..staticTB B T τ, T.throughput (staticAccum B T τ s)) =
      (1 / 2 : ℝ) * ((T.jamAccum / B.earlyPenalty) *
        Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum)) ^ 2 := by
    rw [integral_mul_integral_left hcont_f, static_early_mass_integral B T hlo hhi]
  rw [hsplit, hterm1, hterm2]
  have := he.ne'; have := hlam.ne'; field_simp

/-- **Appendix E.3 (`C_S^L(τ)`, `arxiv_oct2026.tex:3284-3310`)**: using the exact
flow-conservation lateness identity `t - t*(t) = t - t_C - (1 / λ) ∫_{t_C}^t μ(n(s)) ds`,
late schedule delay evaluates to
`(n_j / L) [(n_j / μ_f + w̄) log(1 + w̄ μ_f / n_j) - w̄ - (n_j / (2 λ)) log(1 +
  w̄ μ_f / n_j)^2]`. -/
theorem triangularMFD_tsc_late_schedule_delay (B : Bottleneck) (T : TriangularMFD) {τ : ℝ}
    (hlo : triangularMFDStaticUnderlineTau B T ≤ τ) (hhi : τ ≤ B.costDiff) :
    B.latePenalty * (∫ t in staticTC B T τ..staticTD B T τ,
        T.throughput (staticAccum B T τ t) *
          ((t - staticTC B T τ) - (1 / B.arrivalRate) *
            ∫ s in staticTC B T τ..t, T.throughput (staticAccum B T τ s))) =
      (T.jamAccum / B.latePenalty) *
        ((T.jamAccum / T.maxThroughput + (B.costDiff - τ)) *
          Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum) -
          (B.costDiff - τ) -
          (T.jamAccum / (2 * B.arrivalRate)) *
            Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum) ^ 2) := by
  have hw := sub_nonneg.mpr hhi
  have ha := div_pos T.jamAccum_pos T.hMaxThroughput_pos
  have hL := B.hLate_pos; have hnj := T.jamAccum_pos; have hμf := T.hMaxThroughput_pos
  have hlam := B.arrivalRate_pos
  have hCD : staticTC B T τ ≤ staticTD B T τ := by
    rw [staticTD_def]; linarith [div_nonneg hw hL.le]
  have hcont_f := continuous_staticThroughput B T τ
  have hcont_H : Continuous (fun t ↦ ∫ s in staticTC B T τ..t,
    T.throughput (staticAccum B T τ s)) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (intervalIntegral.integral_hasDerivAt_right (hcont_f.intervalIntegrable (μ := volume) _ t)
        (hcont_f.stronglyMeasurableAtFilter volume (𝓝 t)) hcont_f.continuousAt).continuousAt
  have hi1 : IntervalIntegrable
      (fun t ↦ T.throughput (staticAccum B T τ t) * (t - staticTC B T τ))
      volume (staticTC B T τ) (staticTD B T τ) :=
    (hcont_f.mul (continuous_id.sub continuous_const)).intervalIntegrable (μ := volume) _ _
  have hi2 : IntervalIntegrable
      (fun t ↦ (1 / B.arrivalRate) * (T.throughput (staticAccum B T τ t) *
        ∫ s in staticTC B T τ..t, T.throughput (staticAccum B T τ s)))
      volume (staticTC B T τ) (staticTD B T τ) :=
    (continuous_const.mul (hcont_f.mul hcont_H)).intervalIntegrable (μ := volume) _ _
  have hsplit : (∫ t in staticTC B T τ..staticTD B T τ,
      T.throughput (staticAccum B T τ t) *
        ((t - staticTC B T τ) - (1 / B.arrivalRate) *
          ∫ s in staticTC B T τ..t, T.throughput (staticAccum B T τ s))) =
      (∫ t in staticTC B T τ..staticTD B T τ,
        T.throughput (staticAccum B T τ t) * (t - staticTC B T τ)) -
      (1 / B.arrivalRate) * (∫ t in staticTC B T τ..staticTD B T τ,
        T.throughput (staticAccum B T τ t) *
          ∫ s in staticTC B T τ..t, T.throughput (staticAccum B T τ s)) := by
    have hfn : (fun t ↦ T.throughput (staticAccum B T τ t) *
          ((t - staticTC B T τ) - (1 / B.arrivalRate) *
            ∫ s in staticTC B T τ..t, T.throughput (staticAccum B T τ s))) =
        fun t ↦ T.throughput (staticAccum B T τ t) * (t - staticTC B T τ) -
          (1 / B.arrivalRate) * (T.throughput (staticAccum B T τ t) *
            ∫ s in staticTC B T τ..t, T.throughput (staticAccum B T τ s)) := by
      ext t; ring
    rw [hfn, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
  have hterm1 : (∫ t in staticTC B T τ..staticTD B T τ,
      T.throughput (staticAccum B T τ t) * (t - staticTC B T τ)) =
      (T.jamAccum / B.latePenalty ^ 2) *
        ((T.jamAccum / T.maxThroughput + (B.costDiff - τ)) *
          Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum) - (B.costDiff - τ)) := by
    have hEq : EqOn (fun t ↦ T.throughput (staticAccum B T τ t) * (t - staticTC B T τ))
        (fun t ↦ T.jamAccum / (T.jamAccum / T.maxThroughput +
          ((B.costDiff - τ) - B.latePenalty * (t - staticTC B T τ))) * (t - staticTC B T τ))
        (uIcc (staticTC B T τ) (staticTD B T τ)) := fun t ht ↦ by
      rw [uIcc_of_le hCD] at ht; dsimp only
      rw [staticAccum_def, T.throughput_accumOfWait (staticWait_nonneg B T τ t),
        T.throughputOfWait_def, staticWait_late B T hlo hhi ht]
    have hcomp : (∫ t in staticTC B T τ..staticTD B T τ,
        T.jamAccum / (T.jamAccum / T.maxThroughput +
          ((B.costDiff - τ) - B.latePenalty * (t - staticTC B T τ))) * (t - staticTC B T τ)) =
        ∫ Δ in (0 : ℝ)..((B.costDiff - τ) / B.latePenalty),
          T.jamAccum / (T.jamAccum / T.maxThroughput +
            ((B.costDiff - τ) - B.latePenalty * Δ)) * Δ := by
      have hadd_eq : staticTC B T τ + (B.costDiff - τ) / B.latePenalty = staticTD B T τ := rfl
      simpa [hadd_eq, add_sub_cancel_left] using (intervalIntegral.integral_comp_add_left
        (fun t ↦ T.jamAccum / (T.jamAccum / T.maxThroughput +
          ((B.costDiff - τ) - B.latePenalty * (t - staticTC B T τ))) * (t - staticTC B T τ))
        (staticTC B T τ) (a := 0) (b := (B.costDiff - τ) / B.latePenalty)).symm
    have hratio : (B.costDiff - τ) / (T.jamAccum / T.maxThroughput) =
        (B.costDiff - τ) * T.maxThroughput / T.jamAccum := by
      have := hnj.ne'; have := hμf.ne'; field_simp
    rw [intervalIntegral.integral_congr hEq, hcomp,
      integral_triangular_sched_moment ha hL hw, hratio]
  have hterm2 : (∫ t in staticTC B T τ..staticTD B T τ,
      T.throughput (staticAccum B T τ t) *
        ∫ s in staticTC B T τ..t, T.throughput (staticAccum B T τ s)) =
      (1 / 2 : ℝ) * ((T.jamAccum / B.latePenalty) *
        Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum)) ^ 2 := by
    rw [integral_mul_integral_right hcont_f, static_late_mass_integral B T hlo hhi]
  rw [hsplit, hterm1, hterm2]
  have := hL.ne'; have := hlam.ne'; field_simp

/-- Total system cost `SC(τ) = C_T + C_F + C_Q^O + C_Q^E + C_Q^L + C_S^E + C_S^L` under static
toll `τ` in a triangular MFD, using the exact equilibrium throughput, waiting-time, and
flow-conservation schedule-delay integrands (`apdx:derivation-tsc-triangular-mfd`,
`arxiv_oct2026.tex:3200-3312`). -/
noncomputable def triangularMFDStaticSystemCost (B : Bottleneck) (T : TriangularMFD)
    (τ : ℝ) : ℝ :=
  B.transitCost *
      (B.totalDemand - ∫ t in staticTA B T τ..staticTD B T τ, T.throughput (staticAccum B T τ t)) +
    B.carCost * (∫ t in staticTA B T τ..staticTD B T τ, T.throughput (staticAccum B T τ t)) +
    (∫ t in staticTB B T τ..staticTC B T τ,
      T.throughput (staticAccum B T τ t) * T.waitingTime (staticAccum B T τ t)) +
    (∫ t in staticTA B T τ..staticTB B T τ,
      T.throughput (staticAccum B T τ t) * T.waitingTime (staticAccum B T τ t)) +
    (∫ t in staticTC B T τ..staticTD B T τ,
      T.throughput (staticAccum B T τ t) * T.waitingTime (staticAccum B T τ t)) +
    B.earlyPenalty * (∫ t in staticTA B T τ..staticTB B T τ,
      T.throughput (staticAccum B T τ t) *
        ((staticTB B T τ - t) - (1 / B.arrivalRate) *
          ∫ s in t..staticTB B T τ, T.throughput (staticAccum B T τ s))) +
    B.latePenalty * (∫ t in staticTC B T τ..staticTD B T τ,
      T.throughput (staticAccum B T τ t) *
        ((t - staticTC B T τ) - (1 / B.arrivalRate) *
          ∫ s in staticTC B T τ..t, T.throughput (staticAccum B T τ s)))

lemma triangularMFDStaticSystemCost_def (B : Bottleneck) (T : TriangularMFD) (τ : ℝ) :
    triangularMFDStaticSystemCost B T τ =
      B.transitCost *
          (B.totalDemand -
            ∫ t in staticTA B T τ..staticTD B T τ, T.throughput (staticAccum B T τ t)) +
        B.carCost * (∫ t in staticTA B T τ..staticTD B T τ, T.throughput (staticAccum B T τ t)) +
        (∫ t in staticTB B T τ..staticTC B T τ,
          T.throughput (staticAccum B T τ t) * T.waitingTime (staticAccum B T τ t)) +
        (∫ t in staticTA B T τ..staticTB B T τ,
          T.throughput (staticAccum B T τ t) * T.waitingTime (staticAccum B T τ t)) +
        (∫ t in staticTC B T τ..staticTD B T τ,
          T.throughput (staticAccum B T τ t) * T.waitingTime (staticAccum B T τ t)) +
        B.earlyPenalty * (∫ t in staticTA B T τ..staticTB B T τ,
          T.throughput (staticAccum B T τ t) *
            ((staticTB B T τ - t) - (1 / B.arrivalRate) *
              ∫ s in t..staticTB B T τ, T.throughput (staticAccum B T τ s))) +
        B.latePenalty * (∫ t in staticTC B T τ..staticTD B T τ,
          T.throughput (staticAccum B T τ t) *
            ((t - staticTC B T τ) - (1 / B.arrivalRate) *
              ∫ s in staticTC B T τ..t, T.throughput (staticAccum B T τ s))) := by rfl

/-- **Appendix E.3 (`apdx:derivation-tsc-triangular-mfd`, `arxiv_oct2026.tex:3312`)**: closed-form
evaluation of the seven-component static toll total system cost
`triangularMFDStaticSystemCost B T τ` for `τ ∈ [\underline{τ}, z_T - z_C]`. -/
theorem triangularMFDStaticSystemCost_eq_closed_form (B : Bottleneck) (T : TriangularMFD)
    {τ : ℝ} (hlo : triangularMFDStaticUnderlineTau B T ≤ τ) (hhi : τ ≤ B.costDiff) :
    triangularMFDStaticSystemCost B T τ =
      B.transitCost * (B.totalDemand -
        B.totalDemand / B.arrivalRate *
          (T.jamAccum / (T.jamAccum / T.maxThroughput + (B.costDiff - τ))) -
        T.jamAccum * ((B.earlyPenalty + B.latePenalty) / (B.earlyPenalty * B.latePenalty)) *
          Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum) *
          (1 - (T.jamAccum / (T.jamAccum / T.maxThroughput + (B.costDiff - τ))) /
            B.arrivalRate)) +
      B.carCost * (B.totalDemand / B.arrivalRate *
          (T.jamAccum / (T.jamAccum / T.maxThroughput + (B.costDiff - τ))) +
        T.jamAccum * ((B.earlyPenalty + B.latePenalty) / (B.earlyPenalty * B.latePenalty)) *
          Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum) *
          (1 - (T.jamAccum / (T.jamAccum / T.maxThroughput + (B.costDiff - τ))) /
            B.arrivalRate)) +
      (B.totalDemand / B.arrivalRate -
        1 / B.arrivalRate * T.jamAccum *
          ((B.earlyPenalty + B.latePenalty) / (B.earlyPenalty * B.latePenalty)) *
          Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum)) *
        (T.jamAccum / (T.jamAccum / T.maxThroughput + (B.costDiff - τ))) * (B.costDiff - τ) +
      (T.jamAccum / B.earlyPenalty) *
        ((B.costDiff - τ) - (T.jamAccum / T.maxThroughput) *
          Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum)) +
      (T.jamAccum / B.latePenalty) *
        ((B.costDiff - τ) - (T.jamAccum / T.maxThroughput) *
          Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum)) +
      (T.jamAccum / B.earlyPenalty) *
        ((T.jamAccum / T.maxThroughput + (B.costDiff - τ)) *
          Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum) -
          (B.costDiff - τ) -
          (T.jamAccum / (2 * B.arrivalRate)) *
            Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum) ^ 2) +
      (T.jamAccum / B.latePenalty) *
        ((T.jamAccum / T.maxThroughput + (B.costDiff - τ)) *
          Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum) -
          (B.costDiff - τ) -
          (T.jamAccum / (2 * B.arrivalRate)) *
            Real.log (1 + (B.costDiff - τ) * T.maxThroughput / T.jamAccum) ^ 2) := by
  obtain ⟨hCT, hCF, hCQO⟩ := triangularMFD_tsc_transit_ff_ontime B T hlo hhi
  obtain ⟨hCQE, hCQL⟩ := triangularMFD_tsc_early_late_queuing B T hlo hhi
  have hCSE := triangularMFD_tsc_early_schedule_delay B T hlo hhi
  have hCSL := triangularMFD_tsc_late_schedule_delay B T hlo hhi
  rw [triangularMFDStaticSystemCost_def, hCT, hCF, hCQO, hCQE, hCQL, hCSE, hCSL]

/-- At `τ = z_T - z_C` (`0 ≤ z_T - z_C`), the seven-component triangular MFD static total system
cost `triangularMFDStaticSystemCost B T B.costDiff` reduces to `mfdStaticCostAtCostDiff B T`
(and hence agrees with `staticSystemCost B B.costDiff` when `B.capacity = T.maxThroughput`). -/
theorem triangularMFDStaticSystemCost_at_costDiff (B : Bottleneck) (T : TriangularMFD)
    (hdiff_nn : 0 ≤ B.costDiff) :
    triangularMFDStaticSystemCost B T B.costDiff = mfdStaticCostAtCostDiff B T := by
  rw [triangularMFDStaticSystemCost_eq_closed_form B T
    (triangularMFDStaticUnderlineTau_le_costDiff B T hdiff_nn) le_rfl,
    mfdStaticCostAtCostDiff_def]
  simp only [sub_self, zero_mul, zero_div, add_zero, Real.log_one, mul_zero,
    sub_zero, zero_pow (by norm_num : 2 ≠ 0)]
  have hμ := T.hMaxThroughput_pos.ne'
  have hlam := B.arrivalRate_pos.ne'
  have hnj := T.jamAccum_pos.ne'
  field_simp
  ring

/-- **Section 4.3 system cost guarantee** (`subsec:static-v-dynamic-triangular-mfd`): when
`0 ≤ z_C` and `0 ≤ z_T - z_C ≤ T_C`, the static toll `τ = z_T - z_C` incurs at most
`2 * minSystemCost B` both in the seven-component MFD total system cost
`triangularMFDStaticSystemCost B T B.costDiff` and in `staticSystemCost B B.costDiff`. -/
theorem triangularMFD_static_sc_le_two_minSystemCost (B : Bottleneck) (T : TriangularMFD)
    (hcap : B.capacity = T.maxThroughput) (hc : B.IsCongested)
    (hcar : 0 ≤ B.carCost) (hdiff_nn : 0 ≤ B.costDiff)
    (hdiff_le : B.costDiff ≤ B.maxWaitNoOutside) :
    triangularMFDStaticSystemCost B T B.costDiff ≤ 2 * minSystemCost B ∧
      staticSystemCost B B.costDiff ≤ 2 * minSystemCost B := by
  rw [triangularMFDStaticSystemCost_at_costDiff B T hdiff_nn,
    staticSystemCost_at_costDiff_eq_mfdStaticCost B T hcap, and_self]
  rcases hdiff_nn.eq_or_lt with hzero | hpos
  · have htc : B.transitCost = B.carCost := by
      rw [Bottleneck.costDiff_def] at hzero; linarith
    rw [mfdStaticCostAtCostDiff_def, minSystemCost_of_le_zero B hzero.symm.le, htc]
    have hcar_nn : 0 ≤ B.carCost * B.totalDemand := mul_nonneg hcar B.hDemand_pos.le
    linarith [show B.carCost * B.totalDemand * (T.maxThroughput / B.arrivalRate) +
      B.carCost * (1 - T.maxThroughput / B.arrivalRate) * B.totalDemand =
      B.carCost * B.totalDemand by ring]
  · rw [← mfdMinSystemCostLow_eq_minSystemCost B T hcap hpos hdiff_le]
    exact triangularMFD_static_sc_le_two_opt B T hcap hc hcar hdiff_nn hdiff_le

/-- **Section 4.3 combined static-to-dynamic guarantee**
(`subsec:static-v-dynamic-triangular-mfd`, `arxiv_oct2026.tex:1420`): when `0 ≤ z_C` and
`0 < z_T - z_C ≤ min {Λ e L / ((λ - μ_f)(e + L)), Λ e L / (μ_f (e + L))}`, the static toll
`τ = z_T - z_C` simultaneously achieves at least `2 / (3 - μ_f / λ)` (and `≥ 2 / 3`) of the
optimal dynamic MFD revenue on `T.toMFD` and incurs at most `2 * minSystemCost B` in both
`triangularMFDStaticSystemCost` and `staticSystemCost`. -/
theorem triangularMFD_section_4_3_combined (B : Bottleneck) (T : TriangularMFD)
    (hcap : B.capacity = T.maxThroughput) (hc : B.IsCongested)
    (hcar : 0 ≤ B.carCost) (hdiff_pos : 0 < B.costDiff)
    (hdiff_le : B.costDiff ≤ min B.staticLowerThreshold B.maxWaitNoOutside) :
    let revS := ∫ t in staticTA B T B.costDiff..staticTD B T B.costDiff,
      T.throughput (staticAccum B T B.costDiff t) * B.costDiff
    let revD := (MFDTolledEq.optDynamicMFDEq B T.toMFD
      (hcap.trans T.toMFD_maxThroughput.symm)
      (T.toMFD_maxThroughput.symm ▸ hcap ▸ (Bottleneck.isCongested_iff B).mp hc)
      hdiff_pos.le).revenue
    (2 / (3 - T.maxThroughput / B.arrivalRate) ≤ revS / revD ∧ (2 : ℝ) / 3 ≤ revS / revD) ∧
      triangularMFDStaticSystemCost B T B.costDiff ≤ 2 * minSystemCost B ∧
      staticSystemCost B B.costDiff ≤ 2 * minSystemCost B :=
  ⟨triangularMFD_static_rev_ratio_mfd_ge B T hcap hc hdiff_pos (hdiff_le.trans (min_le_left _ _)),
    triangularMFD_static_sc_le_two_minSystemCost B T hcap hc hcar hdiff_pos.le
      (hdiff_le.trans (min_le_right _ _))⟩

/-- Sharpness witness for the `T_C = Λ e L / (μ_f (e + L))` threshold in Section 4.3
(`subsec:static-v-dynamic-triangular-mfd`, `arxiv_oct2026.tex:1420`): when
`T_C < z_T - z_C ≤ Λ e L / ((λ - μ_f)(e + L))`, the combined `min` condition fails and both
`triangularMFDStaticSystemCost B T B.costDiff` and `staticSystemCost B B.costDiff` strictly exceed
`2 * minSystemCost B`. -/
theorem section_4_3_sc_threshold_counterexample :
    ∃ (B : Bottleneck) (T : TriangularMFD),
      B.capacity = T.maxThroughput ∧ B.IsCongested ∧ 0 ≤ B.carCost ∧
        B.maxWaitNoOutside < B.costDiff ∧ B.costDiff ≤ B.staticLowerThreshold ∧
        2 * minSystemCost B < triangularMFDStaticSystemCost B T B.costDiff ∧
        2 * minSystemCost B < staticSystemCost B B.costDiff := by
  let B : Bottleneck := {
    t₁ := 0, t₂ := 1, totalDemand := 1, capacity := 3 / 4,
    earlyPenalty := 1 / 2, latePenalty := 1 / 2, carCost := 0, transitCost := 1,
    ht_lt := by norm_num, hDemand_pos := by norm_num, hCapacity_pos := by norm_num,
    hEarly_pos := by norm_num, hEarly_lt_one := by norm_num, hLate_pos := by norm_num }
  let T : TriangularMFD := {
    critAccum := 1, jamAccum := 2, maxThroughput := 3 / 4, tripDistance := 1,
    hCrit_pos := by norm_num, hCrit_lt_jam := by norm_num,
    hMaxThroughput_pos := by norm_num, hDistance_pos := by norm_num }
  refine ⟨B, T, rfl, ?_, by norm_num, ?_, ?_, ?_⟩
  · rw [Bottleneck.isCongested_iff, Bottleneck.arrivalRate_def]; dsimp only [B]; norm_num
  · rw [Bottleneck.maxWaitNoOutside_def, Bottleneck.costDiff_def]; dsimp only [B]; norm_num
  · rw [Bottleneck.costDiff_def, Bottleneck.staticLowerThreshold_def, Bottleneck.arrivalRate_def]
    dsimp only [B]; norm_num
  · have hdiff_nn : 0 ≤ B.costDiff := by rw [Bottleneck.costDiff_def]; dsimp only [B]; norm_num
    have hge : B.maxWaitNoOutside ≤ B.costDiff := by
      rw [Bottleneck.maxWaitNoOutside_def, Bottleneck.costDiff_def]; dsimp only [B]; norm_num
    rw [triangularMFDStaticSystemCost_at_costDiff B T hdiff_nn,
      staticSystemCost_at_costDiff_eq_mfdStaticCost B T rfl,
      minSystemCost_of_ge_maxWait B hge, mfdStaticCostAtCostDiff_def,
      Bottleneck.schedCoeff_def, Bottleneck.arrivalRate_def]
    dsimp only [B, T]
    constructor <;> norm_num

end Papers.arxiv_2602_21495

end
