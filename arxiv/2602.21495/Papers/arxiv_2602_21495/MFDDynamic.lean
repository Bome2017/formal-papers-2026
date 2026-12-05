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
public import Papers.arxiv_2602_21495.DynamicBottleneck
public import Papers.arxiv_2602_21495.MFDDefs
import all Papers.arxiv_2602_21495.MFDDefs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Revenue-Optimal Dynamic Tolls in Urban Systems (MFD Framework)

This module formalizes Section 4.1 (`subsec:dynamic-tolls-mfd`, Theorem
`thm:rev-opt-dynamic-tolls-mfd`) and Appendix C.6 (`apdx:pf-mfd-dynamic-opt`) of Jalota, Di, and
Elmachtoub, *Simple vs. Optimal Congestion Pricing*, proving that for any urban system governed by
an MFD satisfying Properties 1 and 2 (`μ_f < λ`, `z_T ≥ z_C`), operating constantly at the
critical vehicle accumulation `n_c` with zero queuing delay weakly (and strictly whenever throughput
drops below `μ_f` on a non-degenerate subinterval) dominates any admissible dynamic-toll MFD
equilibrium and coincides with the bottleneck dynamic revenue optimum at capacity `μ = μ_f`.

## Main declarations
- `Papers.arxiv_2602_21495.MFDTolledEq`: admissible dynamic-toll MFD equilibrium schedule.
- `Papers.arxiv_2602_21495.MFDTolledEq.critAccumLift`,
  `Papers.arxiv_2602_21495.MFDTolledEq.critAccumBottleneckEq`: zero-wait comparison schedule
  operating at `n_c` (throughput `μ_f`) and its correspondence with `BottleneckTolledEq`.
- `Papers.arxiv_2602_21495.MFDTolledEq.mfd_dynamic_opt_le_critAccum`: Theorem 4
  (`thm:rev-opt-dynamic-tolls-mfd`) weak revenue dominance of operating at critical accumulation
  `n_c` with zero queuing delay.
- `Papers.arxiv_2602_21495.MFDTolledEq.mfd_dynamic_strict_lt_of_subinterval`: Theorem 4 strict
  revenue dominance whenever throughput drops below `μ_f` on a non-degenerate subinterval.
- `Papers.arxiv_2602_21495.MFDTolledEq.critAccumLift_revenue_le_optDynamicRev`,
  `Papers.arxiv_2602_21495.MFDTolledEq.mfd_optDynamicEq_coincides`: Section 4.1
  (`arxiv_oct2026.tex:1354`) corollary connecting `critAccumBottleneckEq` and `optDynamicEq`
  (with `μ = μ_f`).
- `Papers.arxiv_2602_21495.nycCRZCongestedMFDEq`,
  `Papers.arxiv_2602_21495.nycCRZ_mfd_dynamic_witness`: concrete congested NYC CRZ dynamic-toll
  witness strictly dominated by operating at critical accumulation `n_c`.

## Source correspondence
Formalizes Section 4.1 (`subsec:dynamic-tolls-mfd`, Theorem `thm:rev-opt-dynamic-tolls-mfd`) and
Appendix C.6 (`apdx:pf-mfd-dynamic-opt`) of `arXiv:2602.21495v3`, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_21495

open MeasureTheory Set

/-! ### Integration-by-parts helper for `IntervalIntegrable` functions -/

private lemma intervalIntegrable_subinterval {f : ℝ → ℝ} {a b c d : ℝ}
    (hf : IntervalIntegrable f volume a d) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    IntervalIntegrable f volume b c := by
  have had : a ≤ d := (hab.trans hbc).trans hcd
  exact hf.mono_set (uIcc_subset_uIcc (uIcc_of_le had ▸ ⟨hab, hbc.trans hcd⟩)
    (uIcc_of_le had ▸ ⟨hab.trans hbc, hcd⟩))

/-- Integration by parts for `IntervalIntegrable` functions on `[0, T]` (`0 ≤ T`):
`∫ Δ in 0..T, f Δ * Δ = T * ∫ Δ in 0..T, f Δ - ∫ Δ in 0..T, ∫ x in 0..Δ, f x`. -/
private lemma intervalIntegral_mul_id_eq {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : IntervalIntegrable f volume 0 T) :
    (∫ Δ in (0 : ℝ)..T, f Δ * Δ) =
      T * (∫ Δ in (0 : ℝ)..T, f Δ) - ∫ Δ in (0 : ℝ)..T, ∫ x in (0 : ℝ)..Δ, f x := by
  let μ := volume.restrict (Ioc (0 : ℝ) T)
  let G : ℝ → ℝ → ℝ := fun Δ x ↦ Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p ↦ f p.2) (Δ, x)
  have hf_int : Integrable f μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hf
  have hS : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
    (isClosed_le continuous_snd continuous_fst).measurableSet
  have hswap := MeasureTheory.integral_integral_swap
    (show Integrable (Function.uncurry G) (μ.prod μ) from (hf_int.comp_snd μ).indicator hS)
  have hlhs : (∫ Δ, ∫ x, G Δ x ∂μ ∂μ) = ∫ Δ in (0 : ℝ)..T, ∫ x in (0 : ℝ)..Δ, f x := by
    rw [intervalIntegral.integral_of_le hT]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun Δ hΔ ↦ ?_
    rw [intervalIntegral.integral_of_le hΔ.1.le,
      show (fun x ↦ G Δ x) = Set.indicator (Iic Δ) f by ext x; simp [G, Set.indicator],
      MeasureTheory.integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic,
      show Iic Δ ∩ Ioc (0 : ℝ) T = Ioc (0 : ℝ) Δ by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hΔ.2⟩⟩]
  have hrhs : (∫ x, ∫ Δ, G Δ x ∂μ ∂μ) = ∫ x in (0 : ℝ)..T, f x * (T - x) := by
    rw [intervalIntegral.integral_of_le hT]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [show (fun Δ ↦ G Δ x) = Set.indicator (Ici x) (fun _ ↦ f x) by
        ext Δ; simp [G, Set.indicator],
      MeasureTheory.integral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici,
      show Ici x ∩ Ioc (0 : ℝ) T = Icc x T by
        ext Δ; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
        exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hx.1.trans_le h1, h2⟩⟩,
      MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hx.2]; ring
  rw [hlhs, hrhs] at hswap
  have hsplit : (∫ x in (0 : ℝ)..T, f x * (T - x)) =
      T * (∫ x in (0 : ℝ)..T, f x) - ∫ x in (0 : ℝ)..T, f x * x := by
    rw [show (fun x ↦ f x * (T - x)) = fun x ↦ f x * T - f x * x by ext x; ring,
      intervalIntegral.integral_sub (hf.mul_const T)
        (show IntervalIntegrable (fun x ↦ f x * x) volume 0 T from
          hf.mul_continuousOn continuous_id.continuousOn),
      intervalIntegral.integral_mul_const]; ring
  linarith

/-! ### Section 4.1: Theorem 4 (Revenue-Optimal Dynamic Tolls under MFD) -/

/-- An admissible dynamic-toll equilibrium schedule in an urban system governed by an MFD `M`
satisfying Properties 1 and 2, with demand parameters `B` (`apdx:pf-mfd-dynamic-opt`). -/
structure MFDTolledEq (B : Bottleneck) (M : MFD) where
  /-- Vehicle accumulation trajectory `n(t)`. -/
  accum : ℝ → ℝ
  /-- Waiting-time profile `w(t)`. -/
  wait : ℝ → ℝ
  /-- Dynamic tolling policy `τ(t)`. -/
  toll : ℝ → ℝ
  /-- First car crossing time `t_A*`. -/
  tA : ℝ
  /-- Start of the middle on-time interval `t_B*`. -/
  tB : ℝ
  /-- End of the middle on-time interval `t_C*`. -/
  tC : ℝ
  /-- Last car crossing time `t_D*`. -/
  tD : ℝ
  /-- Peak combined waiting-plus-toll cost on `[tB, tC]`. -/
  peakCost : ℝ
  /-- Breakpoint ordering `tA ≤ t₁`. -/
  htA_le_t₁ : tA ≤ B.t₁
  /-- Breakpoint ordering `t₁ ≤ tB`. -/
  ht₁_le_tB : B.t₁ ≤ tB
  /-- Breakpoint ordering `tB ≤ tC`. -/
  htB_le_tC : tB ≤ tC
  /-- Breakpoint ordering `tC ≤ t₂`. -/
  htC_le_t₂ : tC ≤ B.t₂
  /-- Breakpoint ordering `t₂ ≤ tD`. -/
  ht₂_le_tD : B.t₂ ≤ tD
  /-- Combined waiting-plus-toll cost never exceeds `z_T - z_C`. -/
  hPeak_le : peakCost ≤ B.costDiff
  /-- Whenever on-time transit/car indifference occurs (`tB < tC`), peak cost equals `z_T - z_C`. -/
  hPeak_eq_of_lt : tB < tC → peakCost = B.costDiff
  /-- Vehicle accumulation is nonnegative on `[tA, tD]`. -/
  hAccum_nonneg : ∀ t ∈ Icc tA tD, 0 ≤ accum t
  /-- Waiting times are nonnegative on `[tA, tD]`. -/
  hWait_nonneg : ∀ t ∈ Icc tA tD, 0 ≤ wait t
  /-- Tolls are nonnegative on `[tA, tD]`. -/
  hToll_nonneg : ∀ t ∈ Icc tA tD, 0 ≤ toll t
  /-- Early-period first-order equilibrium condition on `[tA, tB]`. -/
  hSum_early : ∀ t ∈ Icc tA tB, wait t + toll t = peakCost - B.earlyPenalty * (tB - t)
  /-- Middle-period equilibrium condition on `[tB, tC]`. -/
  hSum_mid : ∀ t ∈ Icc tB tC, wait t + toll t = peakCost
  /-- Late-period first-order equilibrium condition on `[tC, tD]`. -/
  hSum_late : ∀ t ∈ Icc tC tD, wait t + toll t = peakCost - B.latePenalty * (t - tC)
  /-- Early car mass conservation `∫_{tA}^{tB} μ(n(t)) dt = λ (tB - t₁)`. -/
  hMass_early : (∫ t in tA..tB, M.throughput (accum t)) = B.arrivalRate * (tB - B.t₁)
  /-- Late car mass conservation `∫_{tC}^{tD} μ(n(t)) dt = λ (t₂ - tC)`. -/
  hMass_late : (∫ t in tC..tD, M.throughput (accum t)) = B.arrivalRate * (B.t₂ - tC)
  /-- Integrability of throughput `μ(n(t))` on `[tA, tD]`. -/
  hFlow_int : IntervalIntegrable (fun t ↦ M.throughput (accum t)) volume tA tD
  /-- Integrability of instantaneous revenue `μ(n(t)) τ(t)` on `[tA, tD]`. -/
  hFlowToll_int : IntervalIntegrable (fun t ↦ M.throughput (accum t) * toll t) volume tA tD

namespace MFDTolledEq

variable {B : Bottleneck} {M : MFD}

lemma tA_le_tB (E : MFDTolledEq B M) : E.tA ≤ E.tB := E.htA_le_t₁.trans E.ht₁_le_tB
lemma tC_le_tD (E : MFDTolledEq B M) : E.tC ≤ E.tD := E.htC_le_t₂.trans E.ht₂_le_tD
lemma tA_le_tC (E : MFDTolledEq B M) : E.tA ≤ E.tC := E.tA_le_tB.trans E.htB_le_tC
lemma tB_le_tD (E : MFDTolledEq B M) : E.tB ≤ E.tD := E.htB_le_tC.trans E.tC_le_tD
lemma tA_le_tD (E : MFDTolledEq B M) : E.tA ≤ E.tD := E.tA_le_tC.trans E.tC_le_tD

/-- State-dependent system throughput `μ(n(t))` along the trajectory `E`. -/
noncomputable def flow (E : MFDTolledEq B M) (t : ℝ) : ℝ := M.throughput (E.accum t)
lemma flow_def (E : MFDTolledEq B M) (t : ℝ) : E.flow t = M.throughput (E.accum t) := by rfl

lemma flow_nonneg (E : MFDTolledEq B M) {t : ℝ} (ht : t ∈ Icc E.tA E.tD) : 0 ≤ E.flow t :=
  M.hThroughput_nonneg _ (E.hAccum_nonneg t ht)

lemma flow_le_max (E : MFDTolledEq B M) {t : ℝ} (ht : t ∈ Icc E.tA E.tD) :
    E.flow t ≤ M.maxThroughput := M.throughput_le_max (E.hAccum_nonneg t ht)

/-- Cumulative dynamic toll revenue `R = ∫_{tA}^{tD} μ(n(t)) τ(t) dt`. -/
noncomputable def revenue (E : MFDTolledEq B M) : ℝ :=
  ∫ t in E.tA..E.tD, M.throughput (E.accum t) * E.toll t

lemma revenue_def (E : MFDTolledEq B M) :
    E.revenue = ∫ t in E.tA..E.tD, M.throughput (E.accum t) * E.toll t := by rfl

/-- Revenue decomposition across `[tA, tB]`, `[tB, tC]`, and `[tC, tD]`. -/
lemma revenue_split (E : MFDTolledEq B M) :
    E.revenue =
      (∫ t in E.tA..E.tB, M.throughput (E.accum t) * E.toll t) +
      (∫ t in E.tB..E.tC, M.throughput (E.accum t) * E.toll t) +
      (∫ t in E.tC..E.tD, M.throughput (E.accum t) * E.toll t) := by
  rw [revenue_def,
    ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_subinterval E.hFlowToll_int le_rfl E.tA_le_tC E.tC_le_tD)
        (intervalIntegrable_subinterval E.hFlowToll_int E.tA_le_tC E.tC_le_tD le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_subinterval E.hFlowToll_int le_rfl E.tA_le_tB E.tB_le_tD)
        (intervalIntegrable_subinterval E.hFlowToll_int E.tA_le_tB E.htB_le_tC E.tC_le_tD)]

/-- Start time `t̃_A = tB - λ (tB - t₁) / μ_f` of the critical-accumulation comparison policy. -/
noncomputable def critTA (E : MFDTolledEq B M) : ℝ :=
  E.tB - B.arrivalRate * (E.tB - B.t₁) / M.maxThroughput
lemma critTA_def (E : MFDTolledEq B M) :
    E.critTA = E.tB - B.arrivalRate * (E.tB - B.t₁) / M.maxThroughput := by rfl

/-- End time `t̃_D = tC + λ (t₂ - tC) / μ_f` of the critical-accumulation comparison policy. -/
noncomputable def critTD (E : MFDTolledEq B M) : ℝ :=
  E.tC + B.arrivalRate * (B.t₂ - E.tC) / M.maxThroughput
lemma critTD_def (E : MFDTolledEq B M) :
    E.critTD = E.tC + B.arrivalRate * (B.t₂ - E.tC) / M.maxThroughput := by rfl

lemma tA_le_critTA (E : MFDTolledEq B M) : E.tA ≤ E.critTA := by
  have hle := intervalIntegral.integral_mono_on E.tA_le_tB
    (intervalIntegrable_subinterval E.hFlow_int le_rfl E.tA_le_tB E.tB_le_tD)
    (intervalIntegrable_const (c := M.maxThroughput))
    fun _ ht ↦ E.flow_le_max ⟨ht.1, ht.2.trans E.tB_le_tD⟩
  rw [E.hMass_early, intervalIntegral.integral_const, smul_eq_mul] at hle
  rw [critTA_def]
  linarith [(div_le_iff₀ M.hMaxThroughput_pos).mpr (by linarith :
    B.arrivalRate * (E.tB - B.t₁) ≤ (E.tB - E.tA) * M.maxThroughput)]

lemma critTA_le_t₁ (E : MFDTolledEq B M) (hcong : M.maxThroughput < B.arrivalRate) :
    E.critTA ≤ B.t₁ := by
  rw [critTA_def]
  linarith [(le_div_iff₀ M.hMaxThroughput_pos).mpr (by nlinarith [E.ht₁_le_tB] :
    (E.tB - B.t₁) * M.maxThroughput ≤ B.arrivalRate * (E.tB - B.t₁))]

lemma critTA_le_tB (E : MFDTolledEq B M) : E.critTA ≤ E.tB := by
  rw [critTA_def]
  linarith [div_nonneg (mul_nonneg B.arrivalRate_pos.le (sub_nonneg.mpr E.ht₁_le_tB))
    M.hMaxThroughput_pos.le]

lemma critTD_le_tD (E : MFDTolledEq B M) : E.critTD ≤ E.tD := by
  have hle := intervalIntegral.integral_mono_on E.tC_le_tD
    (intervalIntegrable_subinterval E.hFlow_int E.tA_le_tC E.tC_le_tD le_rfl)
    (intervalIntegrable_const (c := M.maxThroughput))
    fun _ ht ↦ E.flow_le_max ⟨E.tA_le_tC.trans ht.1, ht.2⟩
  rw [E.hMass_late, intervalIntegral.integral_const, smul_eq_mul] at hle
  rw [critTD_def]
  linarith [(div_le_iff₀ M.hMaxThroughput_pos).mpr (by linarith :
    B.arrivalRate * (B.t₂ - E.tC) ≤ (E.tD - E.tC) * M.maxThroughput)]

lemma t₂_le_critTD (E : MFDTolledEq B M) (hcong : M.maxThroughput < B.arrivalRate) :
    B.t₂ ≤ E.critTD := by
  rw [critTD_def]
  linarith [(le_div_iff₀ M.hMaxThroughput_pos).mpr (by nlinarith [E.htC_le_t₂] :
    (B.t₂ - E.tC) * M.maxThroughput ≤ B.arrivalRate * (B.t₂ - E.tC))]

lemma tC_le_critTD (E : MFDTolledEq B M) : E.tC ≤ E.critTD := by
  rw [critTD_def]
  linarith [div_nonneg (mul_nonneg B.arrivalRate_pos.le (sub_nonneg.mpr E.htC_le_t₂))
    M.hMaxThroughput_pos.le]

/-- Trapezoidal comparison toll `τ̃(t)` operating at critical accumulation `n_c` with zero waiting
delay and matching breakpoints `tB, tC` (`apdx:pf-mfd-dynamic-opt`). -/
def critToll (E : MFDTolledEq B M) (t : ℝ) : ℝ :=
  B.costDiff - B.earlyPenalty * max (E.tB - t) 0 - B.latePenalty * max (t - E.tC) 0

lemma critToll_def (E : MFDTolledEq B M) (t : ℝ) :
    E.critToll t =
      B.costDiff - B.earlyPenalty * max (E.tB - t) 0 - B.latePenalty * max (t - E.tC) 0 := by rfl

lemma critToll_early (E : MFDTolledEq B M) {t : ℝ} (ht : t ≤ E.tB) :
    E.critToll t = B.costDiff - B.earlyPenalty * (E.tB - t) := by
  rw [critToll_def, max_eq_left (sub_nonneg.mpr ht),
    max_eq_right (sub_nonpos.mpr (ht.trans E.htB_le_tC))]; ring

lemma critToll_mid (E : MFDTolledEq B M) {t : ℝ} (h1 : E.tB ≤ t) (h2 : t ≤ E.tC) :
    E.critToll t = B.costDiff := by
  rw [critToll_def, max_eq_right (sub_nonpos.mpr h1), max_eq_right (sub_nonpos.mpr h2)]; ring

lemma critToll_late (E : MFDTolledEq B M) {t : ℝ} (ht : E.tC ≤ t) :
    E.critToll t = B.costDiff - B.latePenalty * (t - E.tC) := by
  rw [critToll_def, max_eq_right (sub_nonpos.mpr (E.htB_le_tC.trans ht)),
    max_eq_left (sub_nonneg.mpr ht)]; ring

lemma critToll_nonneg (E : MFDTolledEq B M) {t : ℝ} (ht : t ∈ Icc E.critTA E.critTD) :
    0 ≤ E.critToll t := by
  have htA_sum := E.hSum_early E.tA ⟨le_rfl, E.tA_le_tB⟩
  have htA_nn := add_nonneg (E.hWait_nonneg E.tA ⟨le_rfl, E.tA_le_tD⟩)
    (E.hToll_nonneg E.tA ⟨le_rfl, E.tA_le_tD⟩)
  have htD_sum := E.hSum_late E.tD ⟨E.tC_le_tD, le_rfl⟩
  have htD_nn := add_nonneg (E.hWait_nonneg E.tD ⟨E.tA_le_tD, le_rfl⟩)
    (E.hToll_nonneg E.tD ⟨E.tA_le_tD, le_rfl⟩)
  by_cases h1 : t ≤ E.tB
  · rw [E.critToll_early h1]
    have := E.tA_le_critTA.trans ht.1; nlinarith [E.hPeak_le, B.hEarly_pos]
  · push Not at h1
    by_cases h2 : t ≤ E.tC
    · rw [E.critToll_mid h1.le h2]
      have := add_nonneg (E.hWait_nonneg E.tB ⟨E.tA_le_tB, E.tB_le_tD⟩)
        (E.hToll_nonneg E.tB ⟨E.tA_le_tB, E.tB_le_tD⟩)
      have := E.hSum_mid E.tB ⟨le_rfl, E.htB_le_tC⟩; linarith [E.hPeak_le]
    · push Not at h2; rw [E.critToll_late h2.le]
      have := ht.2.trans E.critTD_le_tD; nlinarith [E.hPeak_le, B.hLate_pos]

lemma continuous_critToll (E : MFDTolledEq B M) : Continuous E.critToll := by
  rw [show E.critToll = fun t ↦ B.costDiff - B.earlyPenalty * max (E.tB - t) 0 -
      B.latePenalty * max (t - E.tC) 0 by ext t; exact E.critToll_def t]; fun_prop

/-- The comparison MFD equilibrium schedule operating constantly at the critical accumulation
`n_c` (throughput `μ_f`, waiting time `0`) with the same middle interval `[tB, tC]`
(`apdx:pf-mfd-dynamic-opt`). -/
noncomputable def critAccumLift (E : MFDTolledEq B M) (hcong : M.maxThroughput < B.arrivalRate) :
    MFDTolledEq B M where
  accum := fun _ ↦ M.critAccum
  wait := fun _ ↦ 0
  toll := E.critToll
  tA := E.critTA; tB := E.tB; tC := E.tC; tD := E.critTD; peakCost := B.costDiff
  htA_le_t₁ := E.critTA_le_t₁ hcong; ht₁_le_tB := E.ht₁_le_tB; htB_le_tC := E.htB_le_tC
  htC_le_t₂ := E.htC_le_t₂; ht₂_le_tD := E.t₂_le_critTD hcong
  hPeak_le := le_rfl; hPeak_eq_of_lt := fun _ ↦ rfl
  hAccum_nonneg := fun _ _ ↦ M.hCrit_pos.le; hWait_nonneg := fun _ _ ↦ le_rfl
  hToll_nonneg := fun _ ht ↦ E.critToll_nonneg ht
  hSum_early := fun _ ht ↦ by simp [E.critToll_early ht.2]
  hSum_mid := fun _ ht ↦ by simp [E.critToll_mid ht.1 ht.2]
  hSum_late := fun _ ht ↦ by simp [E.critToll_late ht.1]
  hMass_early := by
    simp only [M.throughput_at_crit, intervalIntegral.integral_const, smul_eq_mul, critTA_def]
    have := M.hMaxThroughput_pos.ne'; field_simp; ring
  hMass_late := by
    simp only [M.throughput_at_crit, intervalIntegral.integral_const, smul_eq_mul, critTD_def]
    have := M.hMaxThroughput_pos.ne'; field_simp; ring
  hFlow_int := intervalIntegrable_const
  hFlowToll_int := by
    simp only [M.throughput_at_crit]
    exact (continuous_const.mul E.continuous_critToll).intervalIntegrable _ _

@[simp]
lemma critAccumLift_accum (E : MFDTolledEq B M) (hcong : M.maxThroughput < B.arrivalRate) (t : ℝ) :
    (E.critAccumLift hcong).accum t = M.critAccum := by rfl

@[simp]
lemma critAccumLift_toll (E : MFDTolledEq B M) (hcong : M.maxThroughput < B.arrivalRate) (t : ℝ) :
    (E.critAccumLift hcong).toll t = E.critToll t := by rfl

@[simp]
lemma critAccumLift_tA (E : MFDTolledEq B M) (hcong : M.maxThroughput < B.arrivalRate) :
    (E.critAccumLift hcong).tA = E.critTA := by rfl

@[simp]
lemma critAccumLift_tB (E : MFDTolledEq B M) (hcong : M.maxThroughput < B.arrivalRate) :
    (E.critAccumLift hcong).tB = E.tB := by rfl

@[simp]
lemma critAccumLift_tC (E : MFDTolledEq B M) (hcong : M.maxThroughput < B.arrivalRate) :
    (E.critAccumLift hcong).tC = E.tC := by rfl

@[simp]
lemma critAccumLift_tD (E : MFDTolledEq B M) (hcong : M.maxThroughput < B.arrivalRate) :
    (E.critAccumLift hcong).tD = E.critTD := by rfl

/-- Correspondence with `BottleneckTolledEq`: the critical-accumulation comparison schedule
defines an admissible zero-wait bottleneck equilibrium at fixed capacity `μ = μ_f`. -/
noncomputable def critAccumBottleneckEq (E : MFDTolledEq B M) (hcap : B.capacity = M.maxThroughput)
    (hcong : M.maxThroughput < B.arrivalRate) : BottleneckTolledEq B where
  wait := fun _ ↦ 0; toll := E.critToll
  tA := E.critTA; tB := E.tB; tC := E.tC; tD := E.critTD; peakCost := B.costDiff
  htA_le_t₁ := E.critTA_le_t₁ hcong; ht₁_le_tB := E.ht₁_le_tB; htB_le_tC := E.htB_le_tC
  htC_le_t₂ := E.htC_le_t₂; ht₂_le_tD := E.t₂_le_critTD hcong
  hPeak_le := le_rfl; hPeak_eq_of_lt := fun _ ↦ rfl
  hWait_nonneg := fun _ _ ↦ le_rfl; hToll_nonneg := fun _ ht ↦ E.critToll_nonneg ht
  hSum_early := fun _ ht ↦ by simp [E.critToll_early ht.2]
  hSum_mid := fun _ ht ↦ by simp [E.critToll_mid ht.1 ht.2]
  hSum_late := fun _ ht ↦ by simp [E.critToll_late ht.1]
  hMass_early := by rw [hcap, critTA_def]; have := M.hMaxThroughput_pos.ne'; field_simp; ring
  hMass_late := by rw [hcap, critTD_def]; have := M.hMaxThroughput_pos.ne'; field_simp; ring
  hToll_int := E.continuous_critToll.intervalIntegrable _ _

lemma critAccumLift_revenue_eq_bottleneck (E : MFDTolledEq B M)
    (hcap : B.capacity = M.maxThroughput) (hcong : M.maxThroughput < B.arrivalRate) :
    (E.critAccumLift hcong).revenue = (E.critAccumBottleneckEq hcap hcong).revenue := by
  rw [revenue_def, BottleneckTolledEq.revenue_def]
  simp only [critAccumLift, critAccumBottleneckEq, M.throughput_at_crit, hcap]

/-- Exact revenue of the comparison policy on `[t̃_A, t_B]` (`eq:early-dynamic-optimal-helper`). -/
lemma crit_early_revenue (E : MFDTolledEq B M) :
    (∫ t in E.critTA..E.tB, M.maxThroughput * E.critToll t) =
      B.arrivalRate * (E.tB - B.t₁) *
        (B.costDiff - B.earlyPenalty * (E.tB - E.critTA) / 2) := by
  have hEq : EqOn (fun t ↦ M.maxThroughput * E.critToll t)
      (fun t ↦ M.maxThroughput * (B.costDiff - B.earlyPenalty * (E.tB - t)))
      (uIcc E.critTA E.tB) := fun t ht ↦ by
    rw [uIcc_of_le E.critTA_le_tB] at ht; dsimp only; rw [E.critToll_early ht.2]
  have hcomp :
      (∫ t in E.critTA..E.tB, M.maxThroughput * (B.costDiff - B.earlyPenalty * (E.tB - t))) =
        ∫ Δ in (0 : ℝ)..(E.tB - E.critTA), M.maxThroughput * (B.costDiff - B.earlyPenalty * Δ) := by
    simpa [sub_sub_cancel] using (intervalIntegral.integral_comp_sub_left
      (fun t ↦ M.maxThroughput * (B.costDiff - B.earlyPenalty * (E.tB - t)))
      E.tB (a := 0) (b := E.tB - E.critTA)).symm
  rw [intervalIntegral.integral_congr hEq, hcomp, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun x : ℝ ↦ B.earlyPenalty * x).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  have hmass : M.maxThroughput * (E.tB - E.critTA) = B.arrivalRate * (E.tB - B.t₁) := by
    rw [critTA_def]; have := M.hMaxThroughput_pos.ne'; field_simp; ring
  rw [← hmass]; ring

/-- Exact revenue of the comparison policy on `[t_C, t̃_D]`. -/
lemma crit_late_revenue (E : MFDTolledEq B M) :
    (∫ t in E.tC..E.critTD, M.maxThroughput * E.critToll t) =
      B.arrivalRate * (B.t₂ - E.tC) *
        (B.costDiff - B.latePenalty * (E.critTD - E.tC) / 2) := by
  have hEq : EqOn (fun t ↦ M.maxThroughput * E.critToll t)
      (fun t ↦ M.maxThroughput * (B.costDiff - B.latePenalty * (t - E.tC)))
      (uIcc E.tC E.critTD) := fun t ht ↦ by
    rw [uIcc_of_le E.tC_le_critTD] at ht; dsimp only; rw [E.critToll_late ht.1]
  have hcomp :
      (∫ t in E.tC..E.critTD, M.maxThroughput * (B.costDiff - B.latePenalty * (t - E.tC))) =
        ∫ Δ in (0 : ℝ)..(E.critTD - E.tC), M.maxThroughput * (B.costDiff - B.latePenalty * Δ) := by
    simpa [add_sub_cancel_left] using (intervalIntegral.integral_comp_add_left
      (fun t ↦ M.maxThroughput * (B.costDiff - B.latePenalty * (t - E.tC)))
      E.tC (a := 0) (b := E.critTD - E.tC)).symm
  rw [intervalIntegral.integral_congr hEq, hcomp, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun x : ℝ ↦ B.latePenalty * x).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  have hmass : M.maxThroughput * (E.critTD - E.tC) = B.arrivalRate * (B.t₂ - E.tC) := by
    rw [critTD_def]; have := M.hMaxThroughput_pos.ne'; field_simp; ring
  rw [← hmass]; ring

/-- **Inequality (i)** in Appendix C.6 (`apdx:pf-mfd-dynamic-opt`):
middle-interval revenue bound. -/
theorem revenue_mid_le_crit (E : MFDTolledEq B M) :
    (∫ t in E.tB..E.tC, M.throughput (E.accum t) * E.toll t) ≤
      ∫ t in E.tB..E.tC, M.maxThroughput * E.critToll t := by
  refine intervalIntegral.integral_mono_on E.htB_le_tC
    (intervalIntegrable_subinterval E.hFlowToll_int E.tA_le_tB E.htB_le_tC E.tC_le_tD)
    ((continuous_const.mul E.continuous_critToll).intervalIntegrable _ _) fun t ht ↦ ?_
  have ht_all : t ∈ Icc E.tA E.tD := ⟨E.tA_le_tB.trans ht.1, ht.2.trans E.tC_le_tD⟩
  rw [E.critToll_mid ht.1 ht.2]
  have htoll_le : E.toll t ≤ B.costDiff := by
    have := E.hSum_mid t ht; have := E.hWait_nonneg t ht_all; linarith [E.hPeak_le]
  exact mul_le_mul (E.flow_le_max ht_all) htoll_le (E.hToll_nonneg t ht_all)
    M.hMaxThroughput_pos.le

/-- Core one-sided integration-by-parts bound shared by inequalities (ii) and (iii) in
Appendix C.6 (`apdx:pf-mfd-dynamic-opt`). -/
private lemma mfd_side_integral_gap {f : ℝ → ℝ} {T₁ T₂ μf P c : ℝ}
    (hT₁ : 0 ≤ T₁) (hT : T₁ ≤ T₂) (hc : 0 < c)
    (hf_int : IntervalIntegrable f volume 0 T₂)
    (hf_nn : ∀ Δ ∈ Icc (0 : ℝ) T₂, 0 ≤ f Δ)
    (hmass : (∫ Δ in (0 : ℝ)..T₂, f Δ) = μf * T₁) :
    (∫ Δ in (0 : ℝ)..T₂, f Δ * (P - c * Δ)) ≤
      μf * T₁ * (P - c * T₁ / 2) -
        c * ∫ Δ in (0 : ℝ)..T₁, ∫ x in (0 : ℝ)..Δ, (μf - f x) := by
  have h1 := intervalIntegrable_subinterval hf_int le_rfl hT₁ hT
  have h2 := intervalIntegrable_subinterval hf_int hT₁ hT le_rfl
  have hlin : Continuous (fun Δ : ℝ ↦ P - c * Δ) := by fun_prop
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (h1.mul_continuousOn hlin.continuousOn) (h2.mul_continuousOn hlin.continuousOn)).symm
  have htail : (∫ Δ in T₁..T₂, f Δ * (P - c * Δ)) ≤ (∫ Δ in T₁..T₂, f Δ) * (P - c * T₁) := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on hT
      (h2.mul_continuousOn hlin.continuousOn) (h2.mul_const _) fun Δ hΔ ↦
      mul_le_mul_of_nonneg_left (by nlinarith [hΔ.1]) (hf_nn Δ ⟨hT₁.trans hΔ.1, hΔ.2⟩)
  have hhead : (∫ Δ in (0 : ℝ)..T₁, f Δ * (P - c * Δ)) =
      (∫ Δ in (0 : ℝ)..T₁, f Δ) * P - c * (∫ Δ in (0 : ℝ)..T₁, f Δ * Δ) := by
    rw [show (fun Δ ↦ f Δ * (P - c * Δ)) = fun Δ ↦ f Δ * P - c * (f Δ * Δ) by ext Δ; ring,
      intervalIntegral.integral_sub (h1.mul_const P)
        ((show IntervalIntegrable (fun Δ ↦ f Δ * Δ) volume 0 T₁ from
          h1.mul_continuousOn continuous_id.continuousOn).const_mul c),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  have hibp := intervalIntegral_mul_id_eq hT₁ h1
  have hI2 : (∫ Δ in T₁..T₂, f Δ) = μf * T₁ - ∫ Δ in (0 : ℝ)..T₁, f Δ := by
    have := intervalIntegral.integral_add_adjacent_intervals h1 h2; linarith
  have hinner : (∫ Δ in (0 : ℝ)..T₁, ∫ x in (0 : ℝ)..Δ, f x) =
      μf * T₁ ^ 2 / 2 - ∫ Δ in (0 : ℝ)..T₁, ∫ x in (0 : ℝ)..Δ, (μf - f x) := by
    have hcongr : EqOn (fun Δ ↦ ∫ x in (0 : ℝ)..Δ, (μf - f x))
        (fun Δ ↦ μf * Δ - ∫ x in (0 : ℝ)..Δ, f x) (uIcc 0 T₁) := fun Δ hΔ ↦ by
      rw [uIcc_of_le hT₁] at hΔ; dsimp only
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (intervalIntegrable_subinterval h1 le_rfl hΔ.1 hΔ.2),
        intervalIntegral.integral_const, smul_eq_mul]; ring
    have h1_on : IntegrableOn f (uIcc 0 T₁) volume := by
      rw [uIcc_of_le hT₁]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT₁).mp h1
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun x : ℝ ↦ μf * x).intervalIntegrable _ _)
        (intervalIntegral.continuousOn_primitive_interval h1_on).intervalIntegrable,
      intervalIntegral.integral_const_mul, integral_id]; ring
  calc
    (∫ Δ in (0 : ℝ)..T₂, f Δ * (P - c * Δ))
      ≤ (∫ Δ in (0 : ℝ)..T₁, f Δ) * P - c * (∫ Δ in (0 : ℝ)..T₁, f Δ * Δ) +
          (∫ Δ in T₁..T₂, f Δ) * (P - c * T₁) := by rw [hsplit, hhead]; linarith
    _ = μf * T₁ * (P - c * T₁ / 2) -
          c * ∫ Δ in (0 : ℝ)..T₁, ∫ x in (0 : ℝ)..Δ, (μf - f x) := by rw [hibp, hI2, hinner]; ring

private lemma early_flow_shifted_int (E : MFDTolledEq B M) :
    IntervalIntegrable (fun Δ ↦ M.throughput (E.accum (E.tB - Δ))) volume 0 (E.tB - E.tA) := by
  simpa [sub_sub_cancel] using
    ((intervalIntegrable_subinterval E.hFlow_int le_rfl E.tA_le_tB E.tB_le_tD).comp_sub_left
      E.tB).symm

private lemma early_flow_shifted_mass (E : MFDTolledEq B M) :
    (∫ Δ in (0 : ℝ)..(E.tB - E.tA), M.throughput (E.accum (E.tB - Δ))) =
      M.maxThroughput * (E.tB - E.critTA) := by
  have h' : (∫ Δ in (0 : ℝ)..(E.tB - E.tA), M.throughput (E.accum (E.tB - Δ))) =
      ∫ t in E.tA..E.tB, M.throughput (E.accum t) := by
    simpa [sub_sub_cancel] using intervalIntegral.integral_comp_sub_left
      (fun t ↦ M.throughput (E.accum t)) E.tB (a := 0) (b := E.tB - E.tA)
  rw [h', E.hMass_early, critTA_def]; have := M.hMaxThroughput_pos.ne'; field_simp; ring

private lemma late_flow_shifted_int (E : MFDTolledEq B M) :
    IntervalIntegrable (fun Δ ↦ M.throughput (E.accum (E.tC + Δ))) volume 0 (E.tD - E.tC) := by
  simpa [add_sub_cancel_left] using
    (intervalIntegrable_subinterval E.hFlow_int E.tA_le_tC E.tC_le_tD le_rfl).comp_add_left E.tC

private lemma late_flow_shifted_mass (E : MFDTolledEq B M) :
    (∫ Δ in (0 : ℝ)..(E.tD - E.tC), M.throughput (E.accum (E.tC + Δ))) =
      M.maxThroughput * (E.critTD - E.tC) := by
  have h' : (∫ Δ in (0 : ℝ)..(E.tD - E.tC), M.throughput (E.accum (E.tC + Δ))) =
      ∫ t in E.tC..E.tD, M.throughput (E.accum t) := by
    simpa [add_sub_cancel_left] using intervalIntegral.integral_comp_add_left
      (fun t ↦ M.throughput (E.accum t)) E.tC (a := 0) (b := E.tD - E.tC)
  rw [h', E.hMass_late, critTD_def]; have := M.hMaxThroughput_pos.ne'; field_simp; ring

/-- **Inequality (ii)** in Appendix C.6 (`apdx:pf-mfd-dynamic-opt`): early-period revenue bound
with explicit nonnegative gap term `e * ∫_0^{tB - t̃A} ∫_0^Δ (μ_f - μ(n(tB - x))) dx dΔ`. -/
theorem revenue_early_le_crit_sub_gap (E : MFDTolledEq B M) :
    (∫ t in E.tA..E.tB, M.throughput (E.accum t) * E.toll t) ≤
      (∫ t in E.critTA..E.tB, M.maxThroughput * E.critToll t) -
        B.earlyPenalty * ∫ Δ in (0 : ℝ)..(E.tB - E.critTA),
          ∫ x in (0 : ℝ)..Δ, (M.maxThroughput - M.throughput (E.accum (E.tB - x))) := by
  have hflow_ab := intervalIntegrable_subinterval E.hFlow_int le_rfl E.tA_le_tB E.tB_le_tD
  have hstep1 : (∫ t in E.tA..E.tB, M.throughput (E.accum t) * E.toll t) ≤
      ∫ t in E.tA..E.tB, M.throughput (E.accum t) * (B.costDiff - B.earlyPenalty * (E.tB - t)) := by
    refine intervalIntegral.integral_mono_on E.tA_le_tB
      (intervalIntegrable_subinterval E.hFlowToll_int le_rfl E.tA_le_tB E.tB_le_tD)
      (hflow_ab.mul_continuousOn (by fun_prop : Continuous _).continuousOn) fun t ht ↦ ?_
    have ht_all : t ∈ Icc E.tA E.tD := ⟨ht.1, ht.2.trans E.tB_le_tD⟩
    have := E.hSum_early t ht; have := E.hWait_nonneg t ht_all
    exact mul_le_mul_of_nonneg_left (by linarith [E.hPeak_le]) (E.flow_nonneg ht_all)
  have hcomp :
      (∫ t in E.tA..E.tB, M.throughput (E.accum t) * (B.costDiff - B.earlyPenalty * (E.tB - t))) =
        ∫ Δ in (0 : ℝ)..(E.tB - E.tA),
          M.throughput (E.accum (E.tB - Δ)) * (B.costDiff - B.earlyPenalty * Δ) := by
    simpa [sub_sub_cancel] using (intervalIntegral.integral_comp_sub_left
      (fun t ↦ M.throughput (E.accum t) * (B.costDiff - B.earlyPenalty * (E.tB - t)))
      E.tB (a := (0 : ℝ)) (b := E.tB - E.tA)).symm
  have hgap := mfd_side_integral_gap (P := B.costDiff) (sub_nonneg.mpr E.critTA_le_tB)
    (by linarith [E.tA_le_critTA]) B.hEarly_pos E.early_flow_shifted_int
    (fun Δ hΔ ↦ E.flow_nonneg ⟨by linarith [hΔ.2], by linarith [hΔ.1, E.tB_le_tD]⟩)
    E.early_flow_shifted_mass
  have hcrit : M.maxThroughput * (E.tB - E.critTA) *
      (B.costDiff - B.earlyPenalty * (E.tB - E.critTA) / 2) =
      ∫ t in E.critTA..E.tB, M.maxThroughput * E.critToll t := by
    rw [E.crit_early_revenue, critTA_def]; have := M.hMaxThroughput_pos.ne'; field_simp; ring
  linarith

/-- **Inequality (ii)** in Appendix C.6 (`apdx:pf-mfd-dynamic-opt`): early-period revenue bound. -/
theorem revenue_early_le_crit (E : MFDTolledEq B M) :
    (∫ t in E.tA..E.tB, M.throughput (E.accum t) * E.toll t) ≤
      ∫ t in E.critTA..E.tB, M.maxThroughput * E.critToll t := by
  have hgap := E.revenue_early_le_crit_sub_gap
  have hnn : 0 ≤ ∫ Δ in (0 : ℝ)..(E.tB - E.critTA),
      ∫ x in (0 : ℝ)..Δ, (M.maxThroughput - M.throughput (E.accum (E.tB - x))) :=
    intervalIntegral.integral_nonneg (sub_nonneg.mpr E.critTA_le_tB) fun Δ hΔ ↦
      intervalIntegral.integral_nonneg hΔ.1 fun x hx ↦
        sub_nonneg.mpr (E.flow_le_max
          ⟨by linarith [hx.2, hΔ.2, E.tA_le_critTA], by linarith [hx.1, E.tB_le_tD]⟩)
  nlinarith [B.hEarly_pos]

/-- **Inequality (iii)** in Appendix C.6 (`apdx:pf-mfd-dynamic-opt`): late-period revenue bound
with explicit nonnegative gap term `L * ∫_0^{t̃D - tC} ∫_0^Δ (μ_f - μ(n(tC + x))) dx dΔ`. -/
theorem revenue_late_le_crit_sub_gap (E : MFDTolledEq B M) :
    (∫ t in E.tC..E.tD, M.throughput (E.accum t) * E.toll t) ≤
      (∫ t in E.tC..E.critTD, M.maxThroughput * E.critToll t) -
        B.latePenalty * ∫ Δ in (0 : ℝ)..(E.critTD - E.tC),
          ∫ x in (0 : ℝ)..Δ, (M.maxThroughput - M.throughput (E.accum (E.tC + x))) := by
  have hflow_cd := intervalIntegrable_subinterval E.hFlow_int E.tA_le_tC E.tC_le_tD le_rfl
  have hstep1 : (∫ t in E.tC..E.tD, M.throughput (E.accum t) * E.toll t) ≤
      ∫ t in E.tC..E.tD, M.throughput (E.accum t) * (B.costDiff - B.latePenalty * (t - E.tC)) := by
    refine intervalIntegral.integral_mono_on E.tC_le_tD
      (intervalIntegrable_subinterval E.hFlowToll_int E.tA_le_tC E.tC_le_tD le_rfl)
      (hflow_cd.mul_continuousOn (by fun_prop : Continuous _).continuousOn) fun t ht ↦ ?_
    have ht_all : t ∈ Icc E.tA E.tD := ⟨E.tA_le_tC.trans ht.1, ht.2⟩
    have := E.hSum_late t ht; have := E.hWait_nonneg t ht_all
    exact mul_le_mul_of_nonneg_left (by linarith [E.hPeak_le]) (E.flow_nonneg ht_all)
  have hcomp :
      (∫ t in E.tC..E.tD, M.throughput (E.accum t) * (B.costDiff - B.latePenalty * (t - E.tC))) =
        ∫ Δ in (0 : ℝ)..(E.tD - E.tC),
          M.throughput (E.accum (E.tC + Δ)) * (B.costDiff - B.latePenalty * Δ) := by
    simpa [add_sub_cancel_left] using (intervalIntegral.integral_comp_add_left
      (fun t ↦ M.throughput (E.accum t) * (B.costDiff - B.latePenalty * (t - E.tC)))
      E.tC (a := (0 : ℝ)) (b := E.tD - E.tC)).symm
  have hgap := mfd_side_integral_gap (P := B.costDiff) (sub_nonneg.mpr E.tC_le_critTD)
    (by linarith [E.critTD_le_tD]) B.hLate_pos E.late_flow_shifted_int
    (fun Δ hΔ ↦ E.flow_nonneg ⟨by linarith [hΔ.1, E.tA_le_tC], by linarith [hΔ.2]⟩)
    E.late_flow_shifted_mass
  have hcrit : M.maxThroughput * (E.critTD - E.tC) *
      (B.costDiff - B.latePenalty * (E.critTD - E.tC) / 2) =
      ∫ t in E.tC..E.critTD, M.maxThroughput * E.critToll t := by
    rw [E.crit_late_revenue, critTD_def]; have := M.hMaxThroughput_pos.ne'; field_simp; ring
  linarith

/-- **Inequality (iii)** in Appendix C.6 (`apdx:pf-mfd-dynamic-opt`): late-period revenue bound. -/
theorem revenue_late_le_crit (E : MFDTolledEq B M) :
    (∫ t in E.tC..E.tD, M.throughput (E.accum t) * E.toll t) ≤
      ∫ t in E.tC..E.critTD, M.maxThroughput * E.critToll t := by
  have hgap := E.revenue_late_le_crit_sub_gap
  have hnn : 0 ≤ ∫ Δ in (0 : ℝ)..(E.critTD - E.tC),
      ∫ x in (0 : ℝ)..Δ, (M.maxThroughput - M.throughput (E.accum (E.tC + x))) :=
    intervalIntegral.integral_nonneg (sub_nonneg.mpr E.tC_le_critTD) fun Δ hΔ ↦
      intervalIntegral.integral_nonneg hΔ.1 fun x hx ↦
        sub_nonneg.mpr (E.flow_le_max
          ⟨by linarith [hx.1, E.tA_le_tC], by linarith [hx.2, hΔ.2, E.critTD_le_tD]⟩)
  nlinarith [B.hLate_pos]

/-- **Theorem 4** (`thm:rev-opt-dynamic-tolls-mfd`, weak dominance): for any admissible
dynamic-toll MFD equilibrium `E` under `μ_f < λ`, the zero-wait critical-accumulation policy
`E.critAccumLift` operating at `n(t) = n_c` (throughput `μ_f`) achieves weakly higher revenue:
`R(E) ≤ R(critAccum)`. -/
theorem mfd_dynamic_opt_le_critAccum (E : MFDTolledEq B M)
    (hcong : M.maxThroughput < B.arrivalRate) :
    E.revenue ≤ (E.critAccumLift hcong).revenue := by
  rw [E.revenue_split, (E.critAccumLift hcong).revenue_split]
  simp only [critAccumLift, M.throughput_at_crit]
  linarith [E.revenue_early_le_crit, E.revenue_mid_le_crit, E.revenue_late_le_crit]

private lemma intervalIntegral_pos_of_pos_on_subinterval {f : ℝ → ℝ} {u v c d : ℝ}
    (huc : u ≤ c) (hcd : c < d) (hdv : d ≤ v) (hf : IntervalIntegrable f volume u v)
    (hnn : ∀ t ∈ Icc u v, 0 ≤ f t) (hpos : ∀ t ∈ Icc c d, 0 < f t) :
    0 < ∫ t in u..v, f t := by
  have h1 := intervalIntegrable_subinterval hf le_rfl huc (hcd.le.trans hdv)
  have h2 := intervalIntegrable_subinterval hf huc hcd.le hdv
  have h3 := intervalIntegrable_subinterval hf (huc.trans hcd.le) hdv le_rfl
  have h12 := intervalIntegrable_subinterval hf le_rfl (huc.trans hcd.le) hdv
  have hsplit : (∫ t in u..v, f t) =
      (∫ t in u..c, f t) + (∫ t in c..d, f t) + (∫ t in d..v, f t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals h1 h2,
      intervalIntegral.integral_add_adjacent_intervals h12 h3]
  have hn1 : 0 ≤ ∫ t in u..c, f t := intervalIntegral.integral_nonneg huc
    fun t ht ↦ hnn t ⟨ht.1, ht.2.trans (hcd.le.trans hdv)⟩
  have hn3 : 0 ≤ ∫ t in d..v, f t := intervalIntegral.integral_nonneg hdv
    fun t ht ↦ hnn t ⟨(huc.trans hcd.le).trans ht.1, ht.2⟩
  have hmid : 0 < ∫ t in c..d, f t := by
    rw [intervalIntegral.integral_of_le hcd.le]
    refine (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae ?_
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mp h2)).mpr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t (ht : t ∈ Ioc c d)
      exact (hpos t ⟨ht.1.le, ht.2⟩).le
    · exact lt_of_lt_of_le
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hcd))
        (measure_mono fun t (ht : t ∈ Ioc c d) ↦ ⟨(hpos t ⟨ht.1.le, ht.2⟩).ne', ht⟩)
  linarith

private lemma double_integral_pos_of_integral_pos {g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hg_int : IntervalIntegrable g volume 0 T) (hg_nn : ∀ x ∈ Icc (0 : ℝ) T, 0 ≤ g x)
    (hpos : 0 < ∫ x in (0 : ℝ)..T, g x) :
    0 < ∫ Δ in (0 : ℝ)..T, ∫ x in (0 : ℝ)..Δ, g x := by
  have hT_pos : 0 < T := by
    by_contra h
    rw [le_antisymm (not_lt.mp h) hT, intervalIntegral.integral_same] at hpos
    exact lt_irrefl 0 hpos
  have hg_on : IntegrableOn g (uIcc 0 T) volume := by
    rw [uIcc_of_le hT]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hg_int
  have hG_cont : ContinuousOn (fun Δ ↦ ∫ x in (0 : ℝ)..Δ, g x) (Icc 0 T) := by
    rw [← uIcc_of_le hT]; exact intervalIntegral.continuousOn_primitive_interval hg_on
  exact intervalIntegral.integral_pos hT_pos hG_cont
    (fun Δ hΔ ↦ intervalIntegral.integral_nonneg hΔ.1.le
      fun x hx ↦ hg_nn x ⟨hx.1, hx.2.trans hΔ.2⟩) ⟨T, ⟨hT, le_rfl⟩, hpos⟩

private lemma mfd_side_double_gap_pos {f : ℝ → ℝ} {T₁ T₂ μf u v : ℝ}
    (hT₁ : 0 ≤ T₁) (hT : T₁ ≤ T₂) (hu0 : 0 ≤ u) (huv : u < v) (hv : v ≤ T₂)
    (hf_int : IntervalIntegrable f volume 0 T₂)
    (hf_nn : ∀ x ∈ Icc (0 : ℝ) T₂, 0 ≤ f x) (hf_le : ∀ x ∈ Icc (0 : ℝ) T₂, f x ≤ μf)
    (hmass : (∫ x in (0 : ℝ)..T₂, f x) = μf * T₁)
    (hpos : ∀ x ∈ Icc u v, 0 < f x) (hlt : ∀ x ∈ Icc u v, f x < μf) :
    0 < ∫ Δ in (0 : ℝ)..T₁, ∫ x in (0 : ℝ)..Δ, (μf - f x) := by
  have h1 := intervalIntegrable_subinterval hf_int le_rfl hT₁ hT
  have h2 := intervalIntegrable_subinterval hf_int hT₁ hT le_rfl
  refine double_integral_pos_of_integral_pos hT₁ (intervalIntegrable_const.sub h1)
    (fun x hx ↦ sub_nonneg.mpr (hf_le x ⟨hx.1, hx.2.trans hT⟩)) ?_
  by_cases hov : u < T₁
  · exact intervalIntegral_pos_of_pos_on_subinterval hu0 (lt_min huv hov) (min_le_right v T₁)
      (intervalIntegrable_const.sub h1)
      (fun x hx ↦ sub_nonneg.mpr (hf_le x ⟨hx.1, hx.2.trans hT⟩))
      (fun x hx ↦ sub_pos.mpr (hlt x ⟨hx.1, hx.2.trans (min_le_left _ _)⟩))
  · push Not at hov
    have heq : (∫ x in (0 : ℝ)..T₁, (μf - f x)) = ∫ x in T₁..T₂, f x := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const h1,
        intervalIntegral.integral_const, smul_eq_mul]
      have := intervalIntegral.integral_add_adjacent_intervals h1 h2; linarith
    rw [heq]
    exact intervalIntegral_pos_of_pos_on_subinterval hov huv hv h2
      (fun x hx ↦ hf_nn x ⟨hT₁.trans hx.1, hx.2⟩) hpos

/-- **Theorem 4** (`thm:rev-opt-dynamic-tolls-mfd`, strict dominance): if `0 < z_T - z_C` and on
some non-degenerate subinterval `[a, b] ⊆ [tA, tD]` (`a < b`) the throughput satisfies
`0 < μ(n(t)) < μ_f` (equivalently `n(t) ≠ n_c` with positive outflow), then operating at critical
accumulation `n_c` achieves strictly higher revenue: `R(E) < R(critAccum)`. -/
theorem mfd_dynamic_strict_lt_of_subinterval (E : MFDTolledEq B M)
    (hcong : M.maxThroughput < B.arrivalRate) (hdiff : 0 < B.costDiff)
    {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ Icc E.tA E.tD)
    (hpos_flow : ∀ t ∈ Icc a b, 0 < M.throughput (E.accum t))
    (hstrict_lt : ∀ t ∈ Icc a b, M.throughput (E.accum t) < M.maxThroughput) :
    E.revenue < (E.critAccumLift hcong).revenue := by
  rw [E.revenue_split, (E.critAccumLift hcong).revenue_split]
  simp only [critAccumLift, M.throughput_at_crit]
  have haA : E.tA ≤ a := (hsub ⟨le_rfl, hab.le⟩).1
  have hbD : b ≤ E.tD := (hsub ⟨hab.le, le_rfl⟩).2
  by_cases h_early : a < E.tB
  · let b' := min b E.tB
    have hab' : a < b' := lt_min hab h_early
    have hdbl := mfd_side_double_gap_pos (sub_nonneg.mpr E.critTA_le_tB)
      (by linarith [E.tA_le_critTA]) (sub_nonneg.mpr (min_le_right b E.tB))
      (sub_lt_sub_left hab' E.tB) (by linarith) E.early_flow_shifted_int
      (fun x hx ↦ E.flow_nonneg ⟨by linarith [hx.2], by linarith [hx.1, E.tB_le_tD]⟩)
      (fun x hx ↦ E.flow_le_max ⟨by linarith [hx.2], by linarith [hx.1, E.tB_le_tD]⟩)
      E.early_flow_shifted_mass
      (fun x hx ↦ hpos_flow (E.tB - x)
        ⟨by linarith [hx.2], (by linarith [hx.1] : E.tB - x ≤ b').trans (min_le_left _ _)⟩)
      (fun x hx ↦ hstrict_lt (E.tB - x)
        ⟨by linarith [hx.2], (by linarith [hx.1] : E.tB - x ≤ b').trans (min_le_left _ _)⟩)
    have hgap := E.revenue_early_le_crit_sub_gap
    have hlt_e : (∫ t in E.tA..E.tB, M.throughput (E.accum t) * E.toll t) <
        ∫ t in E.critTA..E.tB, M.maxThroughput * E.critToll t := by nlinarith [B.hEarly_pos]
    linarith [E.revenue_mid_le_crit, E.revenue_late_le_crit]
  · push Not at h_early
    by_cases h_mid : a < E.tC
    · let b' := min b E.tC
      have hint_l :=
        intervalIntegrable_subinterval E.hFlowToll_int E.tA_le_tB E.htB_le_tC E.tC_le_tD
      have hint_r :
          IntervalIntegrable (fun t ↦ M.maxThroughput * E.critToll t) volume E.tB E.tC :=
        (continuous_const.mul E.continuous_critToll).intervalIntegrable _ _
      have hpos_mid : 0 < ∫ t in E.tB..E.tC,
          (M.maxThroughput * E.critToll t - M.throughput (E.accum t) * E.toll t) := by
        refine intervalIntegral_pos_of_pos_on_subinterval h_early (lt_min hab h_mid)
          (min_le_right b E.tC) (hint_r.sub hint_l) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
        · have ht_all : t ∈ Icc E.tA E.tD := ⟨E.tA_le_tB.trans ht.1, ht.2.trans E.tC_le_tD⟩
          rw [E.critToll_mid ht.1 ht.2]
          have htoll_le : E.toll t ≤ B.costDiff := by
            have := E.hSum_mid t ht; have := E.hWait_nonneg t ht_all; linarith [E.hPeak_le]
          exact sub_nonneg.mpr (mul_le_mul (E.flow_le_max ht_all) htoll_le
            (E.hToll_nonneg t ht_all) M.hMaxThroughput_pos.le)
        · have ht_bc : t ∈ Icc E.tB E.tC := ⟨h_early.trans ht.1, ht.2.trans (min_le_right _ _)⟩
          have ht_all : t ∈ Icc E.tA E.tD := ⟨E.tA_le_tB.trans ht_bc.1, ht_bc.2.trans E.tC_le_tD⟩
          rw [E.critToll_mid ht_bc.1 ht_bc.2]
          have htoll_le : E.toll t ≤ B.costDiff := by
            have := E.hSum_mid t ht_bc; have := E.hWait_nonneg t ht_all; linarith [E.hPeak_le]
          have h1 := mul_le_mul_of_nonneg_left htoll_le
            (M.hThroughput_nonneg _ (E.hAccum_nonneg t ht_all))
          have h2 := mul_lt_mul_of_pos_right
            (hstrict_lt t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩) hdiff
          linarith
      rw [intervalIntegral.integral_sub hint_r hint_l] at hpos_mid
      linarith [E.revenue_early_le_crit, E.revenue_late_le_crit]
    · push Not at h_mid
      have hdbl := mfd_side_double_gap_pos (sub_nonneg.mpr E.tC_le_critTD)
        (by linarith [E.critTD_le_tD]) (sub_nonneg.mpr h_mid)
        (sub_lt_sub_right hab E.tC) (by linarith) E.late_flow_shifted_int
        (fun x hx ↦ E.flow_nonneg ⟨by linarith [hx.1, E.tA_le_tC], by linarith [hx.2]⟩)
        (fun x hx ↦ E.flow_le_max ⟨by linarith [hx.1, E.tA_le_tC], by linarith [hx.2]⟩)
        E.late_flow_shifted_mass
        (fun x hx ↦ hpos_flow (E.tC + x) ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        (fun x hx ↦ hstrict_lt (E.tC + x) ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      have hgap := E.revenue_late_le_crit_sub_gap
      have hlt_l : (∫ t in E.tC..E.tD, M.throughput (E.accum t) * E.toll t) <
          ∫ t in E.tC..E.critTD, M.maxThroughput * E.critToll t := by nlinarith [B.hLate_pos]
      linarith [E.revenue_early_le_crit, E.revenue_mid_le_crit]

/-- **Section 4.1 Corollary (`arxiv_oct2026.tex:1354`)**: under `B.capacity = M.maxThroughput` and
`0 ≤ z_T - z_C`, the comparison equilibrium `E.critAccumBottleneckEq` is dominated by
`optDynamicEq B hc hdiff`, and hence every admissible dynamic-toll MFD equilibrium `E` satisfies
`E.revenue ≤ (optDynamicEq B hc hdiff).revenue` (`= optDynamicRev B`). -/
theorem critAccumLift_revenue_le_optDynamicRev (E : MFDTolledEq B M)
    (hcap : B.capacity = M.maxThroughput) (hcong : M.maxThroughput < B.arrivalRate)
    (hdiff : 0 ≤ B.costDiff) :
    have hc : B.IsCongested := (Bottleneck.isCongested_iff B).mpr (hcap ▸ hcong)
    (E.critAccumLift hcong).revenue ≤ (optDynamicEq B hc hdiff).revenue ∧
      E.revenue ≤ optDynamicRev B := by
  have hc : B.IsCongested := (Bottleneck.isCongested_iff B).mpr (hcap ▸ hcong)
  have h1 : (E.critAccumLift hcong).revenue ≤ (optDynamicEq B hc hdiff).revenue := by
    rw [E.critAccumLift_revenue_eq_bottleneck hcap hcong]
    exact optDynamicEq_maximizes_revenue B hc hdiff (E.critAccumBottleneckEq hcap hcong)
  have h2 : E.revenue ≤ optDynamicRev B := by
    rw [← optDynamicEq_revenue_eq_optDynamicRev B hc hdiff]
    exact (E.mfd_dynamic_opt_le_critAccum hcong).trans h1
  exact ⟨h1, h2⟩

/-- Lifting `optDynamicEq B hc hdiff` (with `μ = μ_f`) back into `MFDTolledEq B M` via constant
critical accumulation `n(t) = n_c` and zero waiting delay attains the global dynamic revenue
optimum `optDynamicRev B` (`arxiv_oct2026.tex:1354`). -/
noncomputable def optDynamicMFDEq (B : Bottleneck) (M : MFD)
    (hcap : B.capacity = M.maxThroughput) (hcong : M.maxThroughput < B.arrivalRate)
    (hdiff : 0 ≤ B.costDiff) : MFDTolledEq B M :=
  have hc : B.IsCongested := (Bottleneck.isCongested_iff B).mpr (hcap ▸ hcong)
  let E0 := optDynamicEq B hc hdiff
  { accum := fun _ ↦ M.critAccum
    wait := E0.wait
    toll := E0.toll
    tA := E0.tA
    tB := E0.tB
    tC := E0.tC
    tD := E0.tD
    peakCost := E0.peakCost
    htA_le_t₁ := E0.htA_le_t₁
    ht₁_le_tB := E0.ht₁_le_tB
    htB_le_tC := E0.htB_le_tC
    htC_le_t₂ := E0.htC_le_t₂
    ht₂_le_tD := E0.ht₂_le_tD
    hPeak_le := E0.hPeak_le
    hPeak_eq_of_lt := E0.hPeak_eq_of_lt
    hAccum_nonneg := fun _ _ ↦ M.hCrit_pos.le
    hWait_nonneg := E0.hWait_nonneg
    hToll_nonneg := E0.hToll_nonneg
    hSum_early := E0.hSum_early
    hSum_mid := E0.hSum_mid
    hSum_late := E0.hSum_late
    hMass_early := by
      simp only [M.throughput_at_crit, ← hcap, intervalIntegral.integral_const, smul_eq_mul]
      rw [mul_comm]; exact E0.hMass_early
    hMass_late := by
      simp only [M.throughput_at_crit, ← hcap, intervalIntegral.integral_const, smul_eq_mul]
      rw [mul_comm]; exact E0.hMass_late
    hFlow_int := intervalIntegrable_const
    hFlowToll_int := by
      simp only [M.throughput_at_crit, ← hcap]
      exact E0.hToll_int.const_mul B.capacity }

theorem mfd_optDynamicEq_coincides (B : Bottleneck) (M : MFD)
    (hcap : B.capacity = M.maxThroughput) (hcong : M.maxThroughput < B.arrivalRate)
    (hdiff : 0 ≤ B.costDiff) :
    have hc : B.IsCongested := (Bottleneck.isCongested_iff B).mpr (hcap ▸ hcong)
    (optDynamicMFDEq B M hcap hcong hdiff).revenue = (optDynamicEq B hc hdiff).revenue ∧
      (∀ E : MFDTolledEq B M, E.revenue ≤ (optDynamicMFDEq B M hcap hcong hdiff).revenue) := by
  have hc : B.IsCongested := (Bottleneck.isCongested_iff B).mpr (hcap ▸ hcong)
  have hrev :
      (optDynamicMFDEq B M hcap hcong hdiff).revenue = (optDynamicEq B hc hdiff).revenue := by
    rw [revenue_def, BottleneckTolledEq.revenue_def]
    simp only [optDynamicMFDEq, M.throughput_at_crit, ← hcap]
  refine ⟨hrev, fun E ↦ ?_⟩
  rw [hrev]
  exact (E.mfd_dynamic_opt_le_critAccum hcong).trans
    (E.critAccumLift_revenue_le_optDynamicRev hcap hcong hdiff).1

end MFDTolledEq

private lemma nycCRZSmoothMFD_throughput_8100 :
    nycCRZSmoothMFD.throughput 8100 = 37500 := by
  change (if (8100 : ℝ) ≤ 6750 then 45000 / 6750 * 8100 else 45000 * 6750 / 8100) = 37500
  norm_num

private lemma nycCRZSmoothMFD_maxThroughput : nycCRZSmoothMFD.maxThroughput = 45000 := rfl
private lemma nycCRZBottleneck_t₁ : nycCRZBottleneck.t₁ = 5 := rfl
private lemma nycCRZBottleneck_t₂ : nycCRZBottleneck.t₂ = 10 := rfl
private lemma nycCRZBottleneck_totalDemand : nycCRZBottleneck.totalDemand = 900000 := rfl
private lemma nycCRZBottleneck_earlyPenalty : nycCRZBottleneck.earlyPenalty = 61 / 100 := rfl
private lemma nycCRZBottleneck_latePenalty : nycCRZBottleneck.latePenalty = 24 / 10 := rfl
private lemma nycCRZBottleneck_carCost : nycCRZBottleneck.carCost = 9 / 10 := rfl
private lemma nycCRZBottleneck_transitCost : nycCRZBottleneck.transitCost = 9 / 5 := rfl

/-- Concrete congested NYC CRZ dynamic-toll MFD equilibrium witness operating at constant
congested accumulation `n₀ = 8100 = (6 / 5) n_c > 6750` (throughput `μ(8100) = 37500 < μ_f`,
waiting delay `w₀ = 33 / 500`), illustrating Theorem 4 (`thm:rev-opt-dynamic-tolls-mfd`). -/
noncomputable def nycCRZCongestedMFDEq : MFDTolledEq nycCRZBottleneck nycCRZSmoothMFD where
  accum := fun _ ↦ 8100
  wait := fun _ ↦ 33 / 500
  toll := fun t ↦
    (9 / 10 - 33 / 500) - (61 / 100) * max (41 / 8 - t) 0 - (24 / 10) * max (t - 159 / 16) 0
  tA := 181 / 40
  tB := 41 / 8
  tC := 159 / 16
  tD := 819 / 80
  peakCost := 9 / 10
  htA_le_t₁ := by rw [nycCRZBottleneck_t₁]; norm_num
  ht₁_le_tB := by rw [nycCRZBottleneck_t₁]; norm_num
  htB_le_tC := by norm_num
  htC_le_t₂ := by rw [nycCRZBottleneck_t₂]; norm_num
  ht₂_le_tD := by rw [nycCRZBottleneck_t₂]; norm_num
  hPeak_le := by
    rw [Bottleneck.costDiff_def, nycCRZBottleneck_transitCost, nycCRZBottleneck_carCost]
    norm_num
  hPeak_eq_of_lt := fun _ ↦ by
    rw [Bottleneck.costDiff_def, nycCRZBottleneck_transitCost, nycCRZBottleneck_carCost]
    norm_num
  hAccum_nonneg := fun _ _ ↦ by norm_num
  hWait_nonneg := fun _ _ ↦ by norm_num
  hToll_nonneg := by
    intro t ht
    by_cases h1 : t ≤ 41 / 8
    · have h2 : t - 159 / 16 ≤ 0 := by linarith
      rw [max_eq_left (sub_nonneg.mpr h1), max_eq_right h2]
      linarith [ht.1]
    · push Not at h1
      have h1' : 41 / 8 - t ≤ 0 := by linarith
      rw [max_eq_right h1']
      by_cases h2 : 159 / 16 ≤ t
      · rw [max_eq_left (sub_nonneg.mpr h2)]
        linarith [ht.2]
      · push Not at h2
        rw [max_eq_right (sub_nonpos.mpr h2.le)]
        norm_num
  hSum_early := by
    intro t ht
    rw [nycCRZBottleneck_earlyPenalty]
    have h1 : 0 ≤ 41 / 8 - t := sub_nonneg.mpr ht.2
    have h2 : t - 159 / 16 ≤ 0 := by linarith [ht.2]
    rw [max_eq_left h1, max_eq_right h2]
    ring
  hSum_mid := by
    intro t ht
    rw [max_eq_right (sub_nonpos.mpr ht.1), max_eq_right (sub_nonpos.mpr ht.2)]
    ring
  hSum_late := by
    intro t ht
    rw [nycCRZBottleneck_latePenalty]
    have h1 : 41 / 8 - t ≤ 0 := by linarith [ht.1]
    have h2 : 0 ≤ t - 159 / 16 := sub_nonneg.mpr ht.1
    rw [max_eq_right h1, max_eq_left h2]
    ring
  hMass_early := by
    simp only [nycCRZSmoothMFD_throughput_8100, intervalIntegral.integral_const, smul_eq_mul]
    rw [Bottleneck.arrivalRate_def, nycCRZBottleneck_totalDemand, nycCRZBottleneck_t₁,
      nycCRZBottleneck_t₂]
    norm_num
  hMass_late := by
    simp only [nycCRZSmoothMFD_throughput_8100, intervalIntegral.integral_const, smul_eq_mul]
    rw [Bottleneck.arrivalRate_def, nycCRZBottleneck_totalDemand, nycCRZBottleneck_t₁,
      nycCRZBottleneck_t₂]
    norm_num
  hFlow_int := intervalIntegrable_const
  hFlowToll_int := by
    simp only [nycCRZSmoothMFD_throughput_8100]
    exact (continuous_const.mul (by fun_prop : Continuous fun t : ℝ ↦
      (9 / 10 - 33 / 500) - (61 / 100) * max (41 / 8 - t) 0 -
        (24 / 10) * max (t - 159 / 16) 0)).intervalIntegrable _ _

private lemma nycCRZCongestedMFDEq_accum (t : ℝ) : nycCRZCongestedMFDEq.accum t = 8100 := rfl
private lemma nycCRZCongestedMFDEq_tA : nycCRZCongestedMFDEq.tA = 181 / 40 := rfl
private lemma nycCRZCongestedMFDEq_tD : nycCRZCongestedMFDEq.tD = 819 / 80 := rfl

/-- Concrete Theorem 4 witness on the calibrated NYC CRZ parameters: the congested dynamic-toll
MFD equilibrium `nycCRZCongestedMFDEq` (`n₀ = 8100 > n_c`) achieves strictly lower revenue than
its critical-accumulation comparison schedule `critAccumLift`, which in turn is bounded above by
the dynamic bottleneck optimum `optDynamicEq`. -/
theorem nycCRZ_mfd_dynamic_witness :
    let hcong : nycCRZSmoothMFD.maxThroughput < nycCRZBottleneck.arrivalRate :=
      nycCRZBottleneck_cap_eq ▸ (Bottleneck.isCongested_iff _).mp nycCRZBottleneck_congested
    nycCRZCongestedMFDEq.revenue <
        (nycCRZCongestedMFDEq.critAccumLift hcong).revenue ∧
      (nycCRZCongestedMFDEq.critAccumLift hcong).revenue ≤
        (optDynamicEq nycCRZBottleneck nycCRZBottleneck_congested
          nycCRZBottleneck_costDiff_pos.le).revenue := by
  intro hcong
  refine ⟨?_, (nycCRZCongestedMFDEq.critAccumLift_revenue_le_optDynamicRev
    nycCRZBottleneck_cap_eq hcong nycCRZBottleneck_costDiff_pos.le).1⟩
  refine nycCRZCongestedMFDEq.mfd_dynamic_strict_lt_of_subinterval hcong
    nycCRZBottleneck_costDiff_pos (a := 181 / 40) (b := 819 / 80) (by norm_num) ?_ ?_ ?_
  · rw [nycCRZCongestedMFDEq_tA, nycCRZCongestedMFDEq_tD]
  · intro t _
    rw [nycCRZCongestedMFDEq_accum, nycCRZSmoothMFD_throughput_8100]
    norm_num
  · intro t _
    rw [nycCRZCongestedMFDEq_accum, nycCRZSmoothMFD_throughput_8100,
      nycCRZSmoothMFD_maxThroughput]
    norm_num

end Papers.arxiv_2602_21495

end
