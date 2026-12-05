module

/- Source paper attribution (adapted work):
   Authors: Ashwin Ram and Aaditya Ramdas.
   Title: "Optimal sequential tests yield log-optimal e-processes", arXiv:2605.12720 (v1),
   https://arxiv.org/abs/2605.12720v1. Copyright (c) 2026 Ashwin Ram and Aaditya Ramdas.
   Source paper license: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties per
   Section 5 (Disclaimer of Warranties and Limitation of Liability).
   Adaptation: This Lean 4 module is an AI-generated formalization adapted from the source
   preprint; no endorsement by the original authors is implied. -/

public import Papers.arxiv_2605_12720.Setup

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# WAIT Aggregation Theorem and Profile Asymptotics

This module formalizes the main WAIT aggregation theorem and the unweighted profile and schedule
analysis for discrete-time sequential testing over composite null hypotheses:

- **Main WAIT aggregation theorem**: if a sequential test family achieves pathwise almost-sure
  rate `I > 0` at logarithmic thresholds `b_k = log (1 / α_k)` and its cumulative weight profile
  diverges to `+∞` with profile exponent `ρ`, then the WAIT aggregate achieves almost-sure
  logarithmic growth rate `ρ * I`, which is preserved by strict positivity shifts `posShiftProcess`.
- **Unweighted counting process and counting profile**: specialization `w_k ≡ 1` yielding the
  counting process `countProcess` (`countRealProcess`) and counting profile `countingProfileENNReal`
  (`countingProfile`), with finite-cardinality representation and unweighted log-growth rate
  `ρ * I`.
- **Profile inversion and rate classification**: asymptotic inversion of `b_k / log k → c ∈ (0, ∞)`
  to profile exponent `1 / c` (and `b_k / log k → ∞` to profile exponent `0`), yielding the
  three-regime unweighted rate classification (`I / c`, `0`, and full rate `I` when `c = 1`).
- **General-`h` full-rate unweighted schedules**: construction of `generalHLevel k₀ h k` for
  nondecreasing `h(k) = o(log k)` with `∑_{k ≥ k₀} exp(-h(k)) / k < ∞`, proving level-schedule
  validity after index shift, composite e-process validity, and full logarithmic growth rate `I`.

## Main declarations

- `Papers.arxiv_2605_12720.waitProcess_hasLogGrowthAE`,
  `Papers.arxiv_2605_12720.waitRealProcess_hasLogGrowthAE`,
  `Papers.arxiv_2605_12720.posShiftProcess_waitRealProcess_hasLogGrowthAE`
- `Papers.arxiv_2605_12720.countProcess`, `Papers.arxiv_2605_12720.countRealProcess`,
  `Papers.arxiv_2605_12720.countingProfileENNReal`,
  `Papers.arxiv_2605_12720.countingProfile`, `Papers.arxiv_2605_12720.countingProfile_eq_card`
- `Papers.arxiv_2605_12720.countProcess_hasLogGrowthAE`,
  `Papers.arxiv_2605_12720.countRealProcess_hasLogGrowthAE`
- `Papers.arxiv_2605_12720.hasProfileExponent_countingProfile_of_tendsto_div_log`,
  `Papers.arxiv_2605_12720.hasProfileExponent_countingProfile_zero_of_tendsto_div_log_atTop`
- `Papers.arxiv_2605_12720.countProcess_hasLogGrowthAE_of_tendsto_div_log`,
  `Papers.arxiv_2605_12720.countProcess_hasLogGrowthAE_zero_of_tendsto_div_log_atTop`,
  `Papers.arxiv_2605_12720.countProcess_hasLogGrowthAE_full_of_tendsto_div_log`
- `Papers.arxiv_2605_12720.generalHNorm`, `Papers.arxiv_2605_12720.generalHLevel`,
  `Papers.arxiv_2605_12720.shiftedCountProcess`,
  `Papers.arxiv_2605_12720.shiftedCountRealProcess`,
  `Papers.arxiv_2605_12720.generalHLevel_isLevelSchedule_shift`,
  `Papers.arxiv_2605_12720.shiftedCountRealProcess_isCompositeEProcess`,
  `Papers.arxiv_2605_12720.shiftedCountProcess_hasLogGrowthAE`

## Source correspondence

From `neurips_2026.tex`:

- `\label{sec:cute}`, `\label{eq:G}`:
  `waitProcess_hasLogGrowthAE`, `waitRealProcess_hasLogGrowthAE`,
  `posShiftProcess_waitRealProcess_hasLogGrowthAE`.
- `\label{sec:cuter}`, `\label{eq:counting-profile}`:
  `countProcess`, `countRealProcess`, `countingProfileENNReal`, `countingProfile`,
  `countingProfile_eq_card`.
- `\label{cor:unweighted}`: `countProcess_hasLogGrowthAE`, `countRealProcess_hasLogGrowthAE`.
- `\label{lem:inversion}`: `hasProfileExponent_countingProfile_of_tendsto_div_log`,
  `hasProfileExponent_countingProfile_zero_of_tendsto_div_log_atTop`.
- `\label{cor:classification}`: `countProcess_hasLogGrowthAE_of_tendsto_div_log`,
  `countProcess_hasLogGrowthAE_zero_of_tendsto_div_log_atTop`,
  `countProcess_hasLogGrowthAE_full_of_tendsto_div_log`.
- `\label{prop:general-h}`: `generalHNorm`, `generalHLevel`, `shiftedCountProcess`,
  `shiftedCountRealProcess`, `generalHLevel_isLevelSchedule_shift`,
  `shiftedCountRealProcess_isCompositeEProcess`, `shiftedCountProcess_hasLogGrowthAE`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_12720

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Section 3: The WAIT Aggregation Theorem -/

section MainAggregation

private lemma tendsto_toReal_atTop_of_tendsto_nhds_top {W : ℝ → ℝ≥0∞}
    (hW_top : Tendsto W atTop (𝓝 ⊤)) (hW_pos : ∀ᶠ x in atTop, 0 < (W x).toReal) :
    Tendsto (fun x : ℝ ↦ (W x).toReal) atTop atTop := by
  rw [tendsto_atTop]
  intro B
  have hlt : ENNReal.ofReal B < ⊤ := ENNReal.ofReal_lt_top
  filter_upwards [hW_top.eventually (isOpen_Ioi.mem_nhds hlt), hW_pos] with x hx hxp
  have hx_ne_top : W x ≠ ⊤ := fun htop ↦ by simp [htop] at hxp
  exact (ENNReal.ofReal_le_iff_le_toReal hx_ne_top).mp hx.le

private lemma waitProcess_sandwich_of_bound {Ω : Type*} {b w : ℕ → ℝ} {τ : ℕ → Ω → WithTop ℕ}
    {I ε : ℝ} {K : ℕ} {ω : Ω} (hI : 0 < I) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hK : ∀ k, K ≤ k → τ k ω < ⊤ ∧ (1 - ε) / I * b k ≤ (((τ k ω).untopD 0 : ℕ) : ℝ) ∧
      (((τ k ω).untopD 0 : ℕ) : ℝ) ≤ (1 + ε) / I * b k) (t : ℕ) :
    weightProfileENNReal b w (I * (t : ℝ) / (1 + ε)) ≤
      waitProcess w τ t ω + ∑ k ∈ Finset.Ico 1 K, ENNReal.ofReal (w k) ∧
    waitProcess w τ t ω ≤
      (∑ k ∈ Finset.Ico 1 K, ENNReal.ofReal (w k)) +
        weightProfileENNReal b w (I * (t : ℝ) / (1 - ε)) := by
  have h1p : 0 < 1 + ε := by linarith
  have h1m : 0 < 1 - ε := by linarith
  refine ⟨weightProfileENNReal_le_waitProcess_add fun k hkK _ hbk ↦ ?_,
    waitProcess_le_add_of_forall_ge fun k hkK _ htk ↦ ?_⟩
  · obtain ⟨hfin, _, hhi⟩ := hK k hkK
    lift τ k ω to ℕ using hfin.ne with n hn
    rw [WithTop.untopD_coe] at hhi
    have hn_le : (n : ℝ) ≤ (t : ℝ) := by
      have hmul : (1 + ε) / I * b k ≤ (t : ℝ) := by
        calc (1 + ε) / I * b k
            ≤ (1 + ε) / I * (I * (t : ℝ) / (1 + ε)) :=
              mul_le_mul_of_nonneg_left hbk (div_nonneg h1p.le hI.le)
          _ = (t : ℝ) := by field_simp [hI.ne', h1p.ne']
      exact hhi.trans hmul
    exact WithTop.coe_le_coe.mpr (Nat.cast_le.mp hn_le)
  · obtain ⟨_, hlo, _⟩ := hK k hkK
    have hfin : τ k ω < ⊤ := htk.trans_lt (WithTop.coe_lt_top t)
    lift τ k ω to ℕ using hfin.ne with n hn
    rw [WithTop.untopD_coe] at hlo
    have hnt : (n : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr (WithTop.coe_le_coe.mp htk)
    have hmul : (1 - ε) / I * b k ≤ (t : ℝ) := hlo.trans hnt
    have hdiv : 0 < (1 - ε) / I := div_pos h1m hI
    have hle : b k ≤ (t : ℝ) / ((1 - ε) / I) := (le_div_iff₀' hdiv).mpr hmul
    convert hle using 1
    field_simp [hI.ne', h1m.ne']

private lemma tendsto_log_weightProfile_scaled {W_real : ℝ → ℝ} {ρ c : ℝ} (hc : 0 < c)
    (hW_log : Tendsto (fun x : ℝ ↦ Real.log (W_real x) / x) atTop (𝓝 ρ)) :
    Tendsto (fun t : ℕ ↦ Real.log (W_real (c * (t : ℝ))) / (t : ℝ)) atTop (𝓝 (c * ρ)) := by
  have hlin : Tendsto (fun t : ℕ ↦ c * (t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have hcomp : Tendsto (fun t : ℕ ↦ c * (Real.log (W_real (c * (t : ℝ))) / (c * (t : ℝ))))
      atTop (𝓝 (c * ρ)) := (hW_log.comp hlin).const_mul c
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht_pos : (t : ℝ) ≠ 0 := (Nat.cast_pos.mpr ht).ne'
  field_simp [hc.ne', ht_pos]

private lemma pathwise_log_growth_of_sandwich {α w : ℕ → ℝ} {W_real : ℝ → ℝ}
    {M : ℕ → ℝ≥0∞} {I ρ : ℝ} (hI : 0 < I) (hW_top : Tendsto W_real atTop atTop)
    (hW_fin : ∀ x : ℝ, weightProfileENNReal (logLevel α) w x < ⊤)
    (hW_eq : ∀ x : ℝ, W_real x = (weightProfileENNReal (logLevel α) w x).toReal)
    (hW_log : Tendsto (fun x : ℝ ↦ Real.log (W_real x) / x) atTop (𝓝 ρ))
    (hsand : ∀ q : ℚ, (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1 → ∃ K : ℕ, ∀ t : ℕ,
      weightProfileENNReal (logLevel α) w (I * (t : ℝ) / (1 + (q : ℝ))) ≤
        M t + ∑ k ∈ Finset.Ico 1 K, ENNReal.ofReal (w k) ∧
      M t ≤ (∑ k ∈ Finset.Ico 1 K, ENNReal.ofReal (w k)) +
        weightProfileENNReal (logLevel α) w (I * (t : ℝ) / (1 - (q : ℝ)))) :
    (∀ᶠ t in atTop, 0 < (M t).toReal) ∧
      Tendsto (fun t : ℕ ↦ Real.log (M t).toReal / (t : ℝ)) atTop (𝓝 (ρ * I)) := by
  have h_eps_bounds : ∀ q : ℚ, (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1 →
      (∀ᶠ t in atTop, 0 < (M t).toReal) ∧
      (∀ a < ρ * I / (1 + (q : ℝ)), ∀ᶠ t in atTop, a < Real.log (M t).toReal / (t : ℝ)) ∧
      (∀ b > ρ * I / (1 - (q : ℝ)), ∀ᶠ t in atTop, Real.log (M t).toReal / (t : ℝ) < b) := by
    intro q hq
    set ε : ℝ := (q : ℝ)
    have h1p : 0 < 1 + ε := by linarith [hq.1]
    have h1m : 0 < 1 - ε := by linarith [hq.2]
    obtain ⟨K, hK⟩ := hsand q hq
    let C_enn : ℝ≥0∞ := ∑ k ∈ Finset.Ico 1 K, ENNReal.ofReal (w k)
    have hC_lt_top : C_enn < ⊤ := ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top
    let C : ℝ := C_enn.toReal
    have hC_nn : 0 ≤ C := ENNReal.toReal_nonneg
    have hM_ne_top (t : ℕ) : M t ≠ ⊤ := by
      have hle : M t ≤ C_enn + weightProfileENNReal (logLevel α) w (I * (t : ℝ) / (1 - ε)) :=
        (hK t).2
      exact (hle.trans_lt (ENNReal.add_lt_top.mpr ⟨hC_lt_top, hW_fin _⟩)).ne
    have hx1_top : Tendsto (fun t : ℕ ↦ (I / (1 + ε)) * (t : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (div_pos hI h1p)
    have hx2_top : Tendsto (fun t : ℕ ↦ (I / (1 - ε)) * (t : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (div_pos hI h1m)
    have hev_W1 : ∀ᶠ t : ℕ in atTop, 2 * C + 2 ≤ W_real (I * (t : ℝ) / (1 + ε)) := by
      filter_upwards [(hW_top.comp hx1_top).eventually_ge_atTop (2 * C + 2)] with t ht
      have harg : (I / (1 + ε)) * (t : ℝ) = I * (t : ℝ) / (1 + ε) := by ring
      simpa only [Function.comp_apply, harg] using ht
    have hev_W2 : ∀ᶠ t : ℕ in atTop, C + 1 ≤ W_real (I * (t : ℝ) / (1 - ε)) := by
      filter_upwards [(hW_top.comp hx2_top).eventually_ge_atTop (C + 1)] with t ht
      have harg : (I / (1 - ε)) * (t : ℝ) = I * (t : ℝ) / (1 - ε) := by ring
      simpa only [Function.comp_apply, harg] using ht
    have hev_sand : ∀ᶠ t : ℕ in atTop,
        0 < (M t).toReal ∧
        Real.log (W_real (I * (t : ℝ) / (1 + ε))) / (t : ℝ) - Real.log 2 / (t : ℝ) ≤
          Real.log (M t).toReal / (t : ℝ) ∧
        Real.log (M t).toReal / (t : ℝ) ≤
          Real.log (W_real (I * (t : ℝ) / (1 - ε))) / (t : ℝ) + Real.log 2 / (t : ℝ) := by
      filter_upwards [eventually_ge_atTop 1, hev_W1, hev_W2] with t ht hW1 hW2
      have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
      have hW1_pos : 0 < W_real (I * (t : ℝ) / (1 + ε)) := by linarith
      have hW2_pos : 0 < W_real (I * (t : ℝ) / (1 - ε)) := by linarith
      have hlo_real : W_real (I * (t : ℝ) / (1 + ε)) ≤ (M t).toReal + C := by
        rw [hW_eq, ← ENNReal.toReal_add (hM_ne_top t) hC_lt_top.ne]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hM_ne_top t, hC_lt_top.ne⟩) (hK t).1
      have hhi_real : (M t).toReal ≤ C + W_real (I * (t : ℝ) / (1 - ε)) := by
        rw [hW_eq, ← ENNReal.toReal_add hC_lt_top.ne (hW_fin _).ne]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hC_lt_top.ne, (hW_fin _).ne⟩) (hK t).2
      have hhalf_le : (1 / 2 : ℝ) * W_real (I * (t : ℝ) / (1 + ε)) ≤ (M t).toReal := by linarith
      have hM_pos : 0 < (M t).toReal := lt_of_lt_of_le (by positivity) hhalf_le
      have hle_two : (M t).toReal ≤ 2 * W_real (I * (t : ℝ) / (1 - ε)) := by linarith
      refine ⟨hM_pos, ?_, ?_⟩
      · have hlog1 : Real.log (W_real (I * (t : ℝ) / (1 + ε))) - Real.log 2 ≤
            Real.log (M t).toReal := by
          have heq : (1 / 2 : ℝ) * W_real (I * (t : ℝ) / (1 + ε)) =
              W_real (I * (t : ℝ) / (1 + ε)) / 2 := by ring
          rw [← Real.log_div hW1_pos.ne' two_ne_zero, ← heq]
          exact Real.log_le_log (by positivity) hhalf_le
        rw [← sub_div]
        exact div_le_div_of_nonneg_right hlog1 ht_pos.le
      · have hlog2 : Real.log (M t).toReal ≤
            Real.log (W_real (I * (t : ℝ) / (1 - ε))) + Real.log 2 := by
          rw [add_comm, ← Real.log_mul two_ne_zero hW2_pos.ne']
          exact Real.log_le_log hM_pos hle_two
        rw [← add_div]
        exact div_le_div_of_nonneg_right hlog2 ht_pos.le
    have hlog2_zero : Tendsto (fun t : ℕ ↦ Real.log 2 / (t : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hlim_lo : Tendsto
        (fun t : ℕ ↦ Real.log (W_real (I * (t : ℝ) / (1 + ε))) / (t : ℝ) - Real.log 2 / (t : ℝ))
        atTop (𝓝 (ρ * I / (1 + ε))) := by
      have h1 := tendsto_log_weightProfile_scaled (div_pos hI h1p) hW_log
      have harg : (fun t : ℕ ↦ Real.log (W_real ((I / (1 + ε)) * (t : ℝ))) / (t : ℝ)) =
          fun t : ℕ ↦ Real.log (W_real (I * (t : ℝ) / (1 + ε))) / (t : ℝ) := by
        ext t; ring_nf
      rw [harg] at h1
      convert h1.sub hlog2_zero using 2
      ring
    have hlim_hi : Tendsto
        (fun t : ℕ ↦ Real.log (W_real (I * (t : ℝ) / (1 - ε))) / (t : ℝ) + Real.log 2 / (t : ℝ))
        atTop (𝓝 (ρ * I / (1 - ε))) := by
      have h1 := tendsto_log_weightProfile_scaled (div_pos hI h1m) hW_log
      have harg : (fun t : ℕ ↦ Real.log (W_real ((I / (1 - ε)) * (t : ℝ))) / (t : ℝ)) =
          fun t : ℕ ↦ Real.log (W_real (I * (t : ℝ) / (1 - ε))) / (t : ℝ) := by
        ext t; ring_nf
      rw [harg] at h1
      convert h1.add hlog2_zero using 2
      ring
    refine ⟨hev_sand.mono fun _ h ↦ h.1, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · filter_upwards [hev_sand, hlim_lo.eventually (isOpen_Ioi.mem_nhds ha)] with t ht hlt
      exact hlt.trans_le ht.2.1
    · filter_upwards [hev_sand, hlim_hi.eventually (isOpen_Iio.mem_nhds hb)] with t ht hgt
      exact ht.2.2.trans_lt hgt
  obtain ⟨hpos_half, _, _⟩ := h_eps_bounds (1 / 2) ⟨by norm_num, by norm_num⟩
  refine ⟨hpos_half, tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩⟩
  · have hcont : ContinuousAt (fun x : ℝ ↦ ρ * I / (1 + x)) 0 :=
      ContinuousAt.div continuousAt_const (continuousAt_const.add continuousAt_id) (by norm_num)
    have hval : ρ * I / (1 + (0 : ℝ)) = ρ * I := by norm_num
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      (hcont.tendsto.eventually (isOpen_Ioi.mem_nhds (hval.symm ▸ ha)))
    obtain ⟨q, hq0, hq1⟩ := exists_rat_btwn (lt_min one_pos hδ_pos)
    have hq_mem : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq0, hq1.trans_le (min_le_left _ _)⟩
    have hdist : dist (q : ℝ) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hq0]
      exact hq1.trans_le (min_le_right _ _)
    exact (h_eps_bounds q hq_mem).2.1 a (hδ hdist)
  · have hcont : ContinuousAt (fun x : ℝ ↦ ρ * I / (1 - x)) 0 :=
      ContinuousAt.div continuousAt_const (continuousAt_const.sub continuousAt_id) (by norm_num)
    have hval : ρ * I / (1 - (0 : ℝ)) = ρ * I := by norm_num
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      (hcont.tendsto.eventually (isOpen_Iio.mem_nhds (hval.symm ▸ hb)))
    obtain ⟨q, hq0, hq1⟩ := exists_rat_btwn (lt_min one_pos hδ_pos)
    have hq_mem : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq0, hq1.trans_le (min_le_left _ _)⟩
    have hdist : dist (q : ℝ) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hq0]
      exact hq1.trans_le (min_le_right _ _)
    exact (h_eps_bounds q hq_mem).2.2 b (hδ hdist)

/-- **Main WAIT Aggregation Theorem (`ℝ≥0∞` form)**: if `α` is a level schedule, `w` is a
subprobability weight sequence relative to `α`, `τ` has pathwise almost-sure rate `I > 0` under `Q`
at scale `logLevel α`, and the cumulative weight profile diverges to `+∞` with profile exponent `ρ`,
then `waitProcess w τ` has almost-sure logarithmic growth rate `ρ * I` under `Q`. -/
theorem waitProcess_hasLogGrowthAE {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    {α w : ℕ → ℝ} {τ : ℕ → Ω → WithTop ℕ} {I ρ : ℝ}
    (hα : IsLevelSchedule α) (hw : IsSubprobWeightSeq α w) (hI : 0 < I)
    (hAO : HasAlmostSureRate Q (logLevel α) I τ)
    (hW_top : Tendsto (weightProfileENNReal (logLevel α) w) atTop (𝓝 ⊤))
    (hW_exp : HasProfileExponent (weightProfileENNReal (logLevel α) w) ρ) :
    HasLogGrowthAE Q (waitProcess w τ) (ρ * I) := by
  have hb_pos : ∀ᶠ k in atTop, 0 < logLevel α k :=
    hα.tendsto_logLevel_atTop.eventually_gt_atTop 0
  obtain ⟨hW_pos, hW_log⟩ := hasProfileExponent_iff_toReal.mp hW_exp
  have hW_real_top : Tendsto (weightProfile (logLevel α) w) atTop atTop :=
    tendsto_toReal_atTop_of_tendsto_nhds_top hW_top hW_pos
  have hW_fin : ∀ x : ℝ, weightProfileENNReal (logLevel α) w x < ⊤ :=
    weightProfileENNReal_logLevel_lt_top (fun _ hk ↦ hα.pos hk) hw
  have h_all_q : ∀ᵐ ω ∂Q, ∀ q : ℚ, (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1 → ∃ K : ℕ, 1 ≤ K ∧ ∀ k, K ≤ k →
      τ k ω < ⊤ ∧ (1 - (q : ℝ)) / I * logLevel α k ≤ (((τ k ω).untopD 0 : ℕ) : ℝ) ∧
        (((τ k ω).untopD 0 : ℕ) : ℝ) ≤ (1 + (q : ℝ)) / I * logLevel α k := by
    rw [ae_all_iff]
    intro q
    by_cases hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1
    · filter_upwards [hAO.eventually_sandwich hI hq.1 hb_pos] with ω hω _ using hω
    · exact Eventually.of_forall fun _ hq' ↦ absurd hq' hq
  rw [hasLogGrowthAE_iff_toReal]
  filter_upwards [h_all_q] with ω hω
  refine pathwise_log_growth_of_sandwich hI hW_real_top hW_fin (fun _ ↦ rfl) hW_log fun q hq ↦ ?_
  obtain ⟨K, _, hK⟩ := hω q hq
  exact ⟨K, fun t ↦ waitProcess_sandwich_of_bound hI hq.1 hq.2 hK t⟩

/-- **Main WAIT Aggregation Theorem (real-valued form)**: under the hypotheses of
`waitProcess_hasLogGrowthAE`, `Q`-almost surely `waitRealProcess w τ t ω > 0` eventually and
`Real.log (waitRealProcess w τ t ω) / t → ρ * I` as `t → ∞`. -/
theorem waitRealProcess_hasLogGrowthAE {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    {α w : ℕ → ℝ} {τ : ℕ → Ω → WithTop ℕ} {I ρ : ℝ}
    (hα : IsLevelSchedule α) (hw : IsSubprobWeightSeq α w) (hI : 0 < I)
    (hAO : HasAlmostSureRate Q (logLevel α) I τ)
    (hW_top : Tendsto (weightProfileENNReal (logLevel α) w) atTop (𝓝 ⊤))
    (hW_exp : HasProfileExponent (weightProfileENNReal (logLevel α) w) ρ) :
    ∀ᵐ ω ∂Q, (∀ᶠ t in atTop, 0 < waitRealProcess w τ t ω) ∧
      Tendsto (fun t : ℕ ↦ Real.log (waitRealProcess w τ t ω) / (t : ℝ)) atTop (𝓝 (ρ * I)) :=
  hasLogGrowthAE_waitProcess_iff_waitRealProcess.mp
    (waitProcess_hasLogGrowthAE hα hw hI hAO hW_top hW_exp)

private lemma tendsto_atTop_of_tendsto_log_div {u : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (hpos : ∀ᶠ t in atTop, 0 < u t)
    (hlim : Tendsto (fun t : ℕ ↦ Real.log (u t) / (t : ℝ)) atTop (𝓝 L)) :
    Tendsto u atTop atTop := by
  have hhalf : Tendsto (fun t : ℕ ↦ (L / 2) * (t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hL)
  refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_exp_atTop.comp hhalf)
  filter_upwards [eventually_ge_atTop 1, hpos,
    hlim.eventually (isOpen_Ioi.mem_nhds (half_lt_self hL))] with t ht hut hgt
  have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have hlog : (L / 2) * (t : ℝ) ≤ Real.log (u t) := (le_div_iff₀ ht_pos).mp hgt.le
  calc Real.exp ((L / 2) * (t : ℝ))
      ≤ Real.exp (Real.log (u t)) := Real.exp_le_exp.mpr hlog
    _ = u t := Real.exp_log hut

/-- **Strictly positive shifted WAIT log-growth corollary**: when `0 < ρ * I` and `η ∈ (0, 1)`,
the strictly positive shifted aggregate `posShiftProcess η (waitRealProcess w τ)` preserves the
almost-sure logarithmic growth rate `ρ * I` under `Q`. -/
theorem posShiftProcess_waitRealProcess_hasLogGrowthAE {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Q : Measure Ω} {α w : ℕ → ℝ} {τ : ℕ → Ω → WithTop ℕ} {I ρ η : ℝ}
    (hα : IsLevelSchedule α) (hw : IsSubprobWeightSeq α w) (hI : 0 < I) (hρI : 0 < ρ * I)
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) (hAO : HasAlmostSureRate Q (logLevel α) I τ)
    (hW_top : Tendsto (weightProfileENNReal (logLevel α) w) atTop (𝓝 ⊤))
    (hW_exp : HasProfileExponent (weightProfileENNReal (logLevel α) w) ρ) :
    HasLogGrowthAE Q (fun t ω ↦ ENNReal.ofReal (posShiftProcess η (waitRealProcess w τ) t ω))
      (ρ * I) := by
  rw [hasLogGrowthAE_ofReal_iff]
  filter_upwards [waitRealProcess_hasLogGrowthAE hα hw hI hAO hW_top hW_exp] with ω ⟨hpos, hlim⟩
  refine ⟨Eventually.of_forall fun t ↦ posShiftProcess_pos hη (waitRealProcess_nonneg w τ t ω), ?_⟩
  have hM_top : Tendsto (fun t : ℕ ↦ waitRealProcess w τ t ω) atTop atTop :=
    tendsto_atTop_of_tendsto_log_div hρI hpos hlim
  have hdiff := tendsto_log_posShiftProcess_div_sub hη hM_top
  simpa only [sub_add_cancel, zero_add] using hdiff.add hlim

end MainAggregation

/-! ### Section 4: Unweighted Counting Process, Inversion Lemma, Rate Classification, and
General-`h` Schedules -/

section UnweightedAndSchedules

/-! #### Unweighted counting process and counting profile -/

/-- The extended-nonnegative *unweighted counting process* `B_t = ∑_{k=1}^∞ 1{τ_k ≤ t}`
obtained by setting `w_k ≡ 1` in `waitProcess`. -/
noncomputable def countProcess {Ω : Type*} (τ : ℕ → Ω → WithTop ℕ) (t : ℕ) (ω : Ω) : ℝ≥0∞ :=
  waitProcess (fun _ ↦ 1) τ t ω

lemma countProcess_def {Ω : Type*} (τ : ℕ → Ω → WithTop ℕ) :
    countProcess τ = waitProcess (fun _ ↦ 1) τ := rfl

@[simp, grind =]
lemma countProcess_apply {Ω : Type*} (τ : ℕ → Ω → WithTop ℕ) (t : ℕ) (ω : Ω) :
    countProcess τ t ω = waitProcess (fun _ ↦ 1) τ t ω := rfl

lemma countProcess_eq_tsum {Ω : Type*} (τ : ℕ → Ω → WithTop ℕ) (t : ℕ) (ω : Ω) :
    countProcess τ t ω = ∑' k : ℕ, if 1 ≤ k ∧ τ k ω ≤ (t : WithTop ℕ) then (1 : ℝ≥0∞) else 0 := by
  simp [countProcess_apply, waitProcess_apply]

/-- The real-valued *unweighted counting process* `(countProcess τ t ω).toReal`. -/
noncomputable def countRealProcess {Ω : Type*} (τ : ℕ → Ω → WithTop ℕ) (t : ℕ) (ω : Ω) : ℝ :=
  (countProcess τ t ω).toReal

lemma countRealProcess_def {Ω : Type*} (τ : ℕ → Ω → WithTop ℕ) :
    countRealProcess τ = fun t ω ↦ (countProcess τ t ω).toReal := rfl

@[simp, grind =]
lemma countRealProcess_apply {Ω : Type*} (τ : ℕ → Ω → WithTop ℕ) (t : ℕ) (ω : Ω) :
    countRealProcess τ t ω = (countProcess τ t ω).toReal := rfl

lemma countRealProcess_eq_waitRealProcess {Ω : Type*} (τ : ℕ → Ω → WithTop ℕ) :
    countRealProcess τ = waitRealProcess (fun _ ↦ 1) τ := rfl

/-- When `τ` is a sequential test family at levels `α` with `∑_{k ≥ 1} α_k ≤ 1`,
`countRealProcess τ` is a composite e-process for `P₀`. -/
theorem countRealProcess_isCompositeEProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P₀ : Set (Measure Ω)} {α : ℕ → ℝ} {τ : ℕ → Ω → WithTop ℕ}
    (hτ : IsSequentialTestFamily ℱ P₀ α τ) (hw : IsSubprobWeightSeq α (fun _ ↦ 1)) :
    IsCompositeEProcess (countRealProcess τ) ℱ P₀ :=
  waitRealProcess_isCompositeEProcess hτ hw

/-- The extended-nonnegative *counting profile* `N(x) = #{k ≥ 1 : b_k ≤ x}` obtained by setting
`w_k ≡ 1` in `weightProfileENNReal`. -/
noncomputable def countingProfileENNReal (b : ℕ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  weightProfileENNReal b (fun _ ↦ 1) x

lemma countingProfileENNReal_def (b : ℕ → ℝ) :
    countingProfileENNReal b = weightProfileENNReal b (fun _ ↦ 1) := rfl

@[simp, grind =]
lemma countingProfileENNReal_apply (b : ℕ → ℝ) (x : ℝ) :
    countingProfileENNReal b x = weightProfileENNReal b (fun _ ↦ 1) x := rfl

/-- The real-valued *counting profile* `(countingProfileENNReal b x).toReal`. -/
noncomputable def countingProfile (b : ℕ → ℝ) (x : ℝ) : ℝ :=
  weightProfile b (fun _ ↦ 1) x

lemma countingProfile_def (b : ℕ → ℝ) :
    countingProfile b = weightProfile b (fun _ ↦ 1) := rfl

@[simp, grind =]
lemma countingProfile_apply (b : ℕ → ℝ) (x : ℝ) :
    countingProfile b x = weightProfile b (fun _ ↦ 1) x := rfl

/-- When `{k : ℕ | 1 ≤ k ∧ b k ≤ x}` is finite, `countingProfile b x` equals its cardinality. -/
theorem countingProfile_eq_card_of_finite {b : ℕ → ℝ} {x : ℝ}
    (hfin : {k : ℕ | 1 ≤ k ∧ b k ≤ x}.Finite) :
    countingProfile b x = (hfin.toFinset.card : ℝ) := by
  rw [countingProfile_apply, weightProfile_eq_finset_sum (fun _ _ ↦ zero_le_one) hfin]
  simp

/-- When `x < b k` for all `k > N`, `countingProfile b x` equals the cardinality of
`{k ∈ Finset.Icc 1 N | b k ≤ x}`. -/
theorem countingProfile_eq_card {b : ℕ → ℝ} {x : ℝ} {N : ℕ} (hN : ∀ k, N < k → x < b k) :
    countingProfile b x = (((Finset.Icc 1 N).filter (fun k ↦ b k ≤ x)).card : ℝ) := by
  have hfin : {k : ℕ | 1 ≤ k ∧ b k ≤ x}.Finite :=
    (Finset.Icc 1 N).finite_toSet.subset fun k ⟨hk1, hbx⟩ ↦ Finset.mem_coe.mpr
      (Finset.mem_Icc.mpr ⟨hk1, not_lt.mp fun hgt ↦ (not_lt_of_ge hbx) (hN k hgt)⟩)
  rw [countingProfile_eq_card_of_finite hfin]
  congr 2
  ext k
  simp only [Set.Finite.mem_toFinset, mem_ofPred_eq, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨hk1, hbx⟩ ↦ ⟨⟨hk1, not_lt.mp fun hgt ↦ (not_lt_of_ge hbx) (hN k hgt)⟩, hbx⟩,
    fun ⟨⟨hk1, _⟩, hbx⟩ ↦ ⟨hk1, hbx⟩⟩

/-- **Unweighted WAIT Corollary (`ℝ≥0∞` form)**: specialization of `waitProcess_hasLogGrowthAE` to
the unweighted counting process `countProcess τ` (`w_k ≡ 1`). -/
theorem countProcess_hasLogGrowthAE {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    {α : ℕ → ℝ} {τ : ℕ → Ω → WithTop ℕ} {I ρ : ℝ}
    (hα : IsLevelSchedule α) (hw : IsSubprobWeightSeq α (fun _ ↦ 1)) (hI : 0 < I)
    (hAO : HasAlmostSureRate Q (logLevel α) I τ)
    (hN_top : Tendsto (countingProfileENNReal (logLevel α)) atTop (𝓝 ⊤))
    (hN_exp : HasProfileExponent (countingProfileENNReal (logLevel α)) ρ) :
    HasLogGrowthAE Q (countProcess τ) (ρ * I) :=
  waitProcess_hasLogGrowthAE hα hw hI hAO hN_top hN_exp

/-- **Unweighted WAIT Corollary (real-valued form)**: under the hypotheses of
`countProcess_hasLogGrowthAE`, `Q`-almost surely `countRealProcess τ t ω > 0` eventually and
`Real.log (countRealProcess τ t ω) / t → ρ * I` as `t → ∞`. -/
theorem countRealProcess_hasLogGrowthAE {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    {α : ℕ → ℝ} {τ : ℕ → Ω → WithTop ℕ} {I ρ : ℝ}
    (hα : IsLevelSchedule α) (hw : IsSubprobWeightSeq α (fun _ ↦ 1)) (hI : 0 < I)
    (hAO : HasAlmostSureRate Q (logLevel α) I τ)
    (hN_top : Tendsto (countingProfileENNReal (logLevel α)) atTop (𝓝 ⊤))
    (hN_exp : HasProfileExponent (countingProfileENNReal (logLevel α)) ρ) :
    ∀ᵐ ω ∂Q, (∀ᶠ t in atTop, 0 < countRealProcess τ t ω) ∧
      Tendsto (fun t : ℕ ↦ Real.log (countRealProcess τ t ω) / (t : ℝ)) atTop (𝓝 (ρ * I)) :=
  waitRealProcess_hasLogGrowthAE hα hw hI hAO hN_top hN_exp

/-! #### Profile inversion lemma and rate classification -/

private lemma finite_set_le_of_tendsto_atTop {b : ℕ → ℝ} (hb_top : Tendsto b atTop atTop)
    (x : ℝ) : {k : ℕ | 1 ≤ k ∧ b k ≤ x}.Finite := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hb_top.eventually_gt_atTop x)
  exact (Set.finite_Iio N).subset fun k hk ↦ not_le.mp fun hkn ↦ (not_lt_of_ge hk.2) (hN k hkn)

private lemma tendsto_countingProfileENNReal_atTop (b : ℕ → ℝ) :
    Tendsto (countingProfileENNReal b) atTop (𝓝 ⊤) := by
  refine ENNReal.tendsto_nhds_top fun n ↦ ?_
  let S : Finset ℕ := Finset.Icc 1 (n + 1)
  have hS_ne : S.Nonempty := ⟨1, Finset.left_mem_Icc.mpr (by omega)⟩
  let X : ℝ := S.sup' hS_ne b
  filter_upwards [eventually_ge_atTop X] with x hx
  have hS : ∀ k ∈ S, 1 ≤ k ∧ b k ≤ x := fun k hk ↦
    ⟨(Finset.mem_Icc.mp hk).1, (Finset.le_sup' b hk).trans hx⟩
  have hcard : S.card = n + 1 := by simp [S]
  calc (n : ℝ≥0∞)
      < ((n + 1 : ℕ) : ℝ≥0∞) := Nat.cast_lt.mpr (Nat.lt_succ_self n)
    _ = ∑ _ ∈ S, ENNReal.ofReal 1 := by simp [hcard]
    _ ≤ countingProfileENNReal b x := finset_sum_le_weightProfileENNReal hS

private lemma nat_le_countingProfile_of_monotone {b : ℕ → ℝ} {x : ℝ} {n : ℕ}
    (hb_mono : MonotoneOn b (Set.Ici 1)) (hb_top : Tendsto b atTop atTop)
    (hbn : b n ≤ x) : (n : ℝ) ≤ countingProfile b x := by
  have hfin := finite_set_le_of_tendsto_atTop hb_top x
  rw [countingProfile_eq_card_of_finite hfin]
  have hsub : Finset.Icc 1 n ⊆ hfin.toFinset := by
    intro k hk
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    rw [Set.Finite.mem_toFinset]
    exact ⟨hk1, (hb_mono hk1 (hk1.trans hkn) hkn).trans hbn⟩
  have hcard : (Finset.Icc 1 n).card = n := by simp
  exact Nat.cast_le.mpr (hcard ▸ Finset.card_le_card hsub)

private lemma countingProfile_le_nat_of_monotone {b : ℕ → ℝ} {x : ℝ} {n : ℕ}
    (hb_mono : MonotoneOn b (Set.Ici 1)) (hb_top : Tendsto b atTop atTop)
    (hbn : x < b (n + 1)) : countingProfile b x ≤ (n : ℝ) := by
  have hfin := finite_set_le_of_tendsto_atTop hb_top x
  rw [countingProfile_eq_card_of_finite hfin]
  have hsub : hfin.toFinset ⊆ Finset.Icc 1 n := by
    intro k hk
    obtain ⟨hk1, hbx⟩ := hfin.mem_toFinset.mp hk
    refine Finset.mem_Icc.mpr ⟨hk1, not_lt.mp fun hgt ↦ ?_⟩
    have hlt : n + 1 ≤ k := Nat.lt_of_not_ge (not_le_of_gt hgt)
    have hle : b (n + 1) ≤ b k := hb_mono (show 1 ≤ n + 1 by omega) hk1 hlt
    linarith
  have hcard : (Finset.Icc 1 n).card = n := by simp
  exact Nat.cast_le.mpr (hcard ▸ Finset.card_le_card hsub)

private lemma eventually_log_countingProfile_div_le {b : ℕ → ℝ} {A : ℝ}
    (hb_mono : MonotoneOn b (Set.Ici 1)) (hb_top : Tendsto b atTop atTop) (hA : 0 < A)
    (hpos : ∀ᶠ x in atTop, 0 < countingProfile b x)
    (hlow : ∀ᶠ k : ℕ in atTop, A * Real.log (k : ℝ) ≤ b k) :
    ∀ᶠ x : ℝ in atTop, Real.log (countingProfile b x) / x ≤ 1 / A := by
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hlow.and (eventually_ge_atTop 2))
  let X₀ : ℝ := max 1 (A * Real.log ((K₀ : ℝ) + 1))
  filter_upwards [eventually_ge_atTop X₀, hpos] with x hx hNx_pos
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hx)
  have hx_ge : A * Real.log ((K₀ : ℝ) + 1) ≤ x := (le_max_right _ _).trans hx
  let n : ℕ := Nat.floor (Real.exp (x / A))
  have hexp_ge : (K₀ : ℝ) + 1 ≤ Real.exp (x / A) := by
    have hlog_le : Real.log ((K₀ : ℝ) + 1) ≤ x / A := (le_div_iff₀' hA).mpr hx_ge
    calc (K₀ : ℝ) + 1
        = Real.exp (Real.log ((K₀ : ℝ) + 1)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (x / A) := Real.exp_le_exp.mpr hlog_le
  have hn_ge : K₀ ≤ n := Nat.le_floor (by linarith)
  have hexp_lt : Real.exp (x / A) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlog_gt : x / A < Real.log ((n + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    calc x / A
        = Real.log (Real.exp (x / A)) := (Real.log_exp _).symm
      _ < Real.log ((n : ℝ) + 1) := Real.log_lt_log (Real.exp_pos _) hexp_lt
  have hbn1 : x < b (n + 1) := by
    have h1 : x < A * Real.log ((n + 1 : ℕ) : ℝ) := (div_lt_iff₀' hA).mp hlog_gt
    exact h1.trans_le (hK₀ (n + 1) (by omega)).1
  have hN_le : countingProfile b x ≤ Real.exp (x / A) :=
    (countingProfile_le_nat_of_monotone hb_mono hb_top hbn1).trans
      (Nat.floor_le (Real.exp_pos _).le)
  have hlogN : Real.log (countingProfile b x) ≤ x / A := by
    calc Real.log (countingProfile b x)
        ≤ Real.log (Real.exp (x / A)) := Real.log_le_log hNx_pos hN_le
      _ = x / A := Real.log_exp _
  calc Real.log (countingProfile b x) / x
      ≤ (x / A) / x := div_le_div_of_nonneg_right hlogN hx_pos.le
    _ = 1 / A := by field_simp [hA.ne', hx_pos.ne']

/-- **Profile Inversion Lemma (finite limit `c ∈ (0, ∞)`)**: if `(b_k)_{k ≥ 1}` is nondecreasing
with `b_k → ∞` and `b_k / log k → c` for `c > 0`, then the counting profile diverges to `+∞` and
has profile exponent `1 / c`. -/
theorem hasProfileExponent_countingProfile_of_tendsto_div_log {b : ℕ → ℝ} {c : ℝ}
    (hb_mono : MonotoneOn b (Set.Ici 1)) (hb_top : Tendsto b atTop atTop) (hc : 0 < c)
    (hlim : Tendsto (fun k : ℕ ↦ b k / Real.log (k : ℝ)) atTop (𝓝 c)) :
    Tendsto (countingProfileENNReal b) atTop (𝓝 ⊤) ∧
      HasProfileExponent (countingProfileENNReal b) (1 / c) := by
  have hN_top := tendsto_countingProfileENNReal_atTop b
  refine ⟨hN_top, hasProfileExponent_iff_toReal.mpr ?_⟩
  have hN_pos : ∀ᶠ x in atTop, 0 < countingProfile b x := by
    filter_upwards [hN_top.eventually (isOpen_Ioi.mem_nhds ENNReal.zero_lt_top)] with x hx
    exact ENNReal.toReal_pos hx.ne' (weightProfileENNReal_lt_top_of_finite
      (finite_set_le_of_tendsto_atTop hb_top x)).ne
  refine ⟨hN_pos, tendsto_order.2 ⟨fun a ha ↦ ?_, fun b' hb' ↦ ?_⟩⟩
  · have hcont : ContinuousAt (fun δ : ℝ ↦ 1 / (c + δ)) 0 :=
      ContinuousAt.div continuousAt_const (continuousAt_const.add continuousAt_id)
        (by linarith)
    have hval : 1 / (c + (0 : ℝ)) = 1 / c := by ring
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp
      (hcont.tendsto.eventually (isOpen_Ioi.mem_nhds (hval.symm ▸ ha)))
    let δ : ℝ := min (c / 2) (δ₁ / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hc) (half_pos hδ₁_pos)
    have ha_lt : a < 1 / (c + δ) := by
      refine hδ₁ ?_
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ₁_pos)
    have hcd_pos : 0 < c + δ := by linarith
    have hev_hi : ∀ᶠ k : ℕ in atTop, b k ≤ (c + δ) * Real.log (k : ℝ) := by
      filter_upwards [eventually_ge_atTop 2,
        hlim.eventually (isOpen_Iio.mem_nhds (lt_add_of_pos_right c hδ_pos))] with k hk hlt
      have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
      exact (div_le_iff₀ hlog_pos).mp hlt.le
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hev_hi.and (eventually_ge_atTop 2))
    let X₀ : ℝ := max 1 ((c + δ) * Real.log ((K₀ : ℝ) + 2))
    have hlim_lo : Tendsto (fun x : ℝ ↦ 1 / (c + δ) + Real.log (1 / 2) / x)
        atTop (𝓝 (1 / (c + δ))) := by
      simpa using (tendsto_const_nhds (x := 1 / (c + δ))).add
        ((tendsto_const_nhds (x := Real.log (1 / 2))).div_atTop tendsto_id)
    filter_upwards [eventually_ge_atTop X₀,
      hlim_lo.eventually (isOpen_Ioi.mem_nhds ha_lt)] with x hx hgt
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hx)
    have hx_ge : (c + δ) * Real.log ((K₀ : ℝ) + 2) ≤ x := (le_max_right _ _).trans hx
    let k : ℕ := Nat.floor (Real.exp (x / (c + δ)))
    have hexp_ge : (K₀ : ℝ) + 2 ≤ Real.exp (x / (c + δ)) := by
      have hlog_le : Real.log ((K₀ : ℝ) + 2) ≤ x / (c + δ) := (le_div_iff₀' hcd_pos).mpr hx_ge
      calc (K₀ : ℝ) + 2
          = Real.exp (Real.log ((K₀ : ℝ) + 2)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (x / (c + δ)) := Real.exp_le_exp.mpr hlog_le
    have hk_ge : K₀ ≤ k := Nat.le_floor (by linarith)
    have hk1 : 1 ≤ k := by have := (hK₀ k hk_ge).2; omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hbk_le : b k ≤ x := by
      have hlog_k : Real.log (k : ℝ) ≤ x / (c + δ) := by
        calc Real.log (k : ℝ)
            ≤ Real.log (Real.exp (x / (c + δ))) :=
              Real.log_le_log hk_pos (Nat.floor_le (Real.exp_pos _).le)
          _ = x / (c + δ) := Real.log_exp _
      exact (hK₀ k hk_ge).1.trans ((le_div_iff₀' hcd_pos).mp hlog_k)
    have hhalf_le : (1 / 2 : ℝ) * Real.exp (x / (c + δ)) ≤ countingProfile b x := by
      have h1 : (1 / 2 : ℝ) * Real.exp (x / (c + δ)) ≤ Real.exp (x / (c + δ)) - 1 := by linarith
      exact h1.trans ((Nat.sub_one_lt_floor (Real.exp (x / (c + δ)))).le.trans
        (nat_le_countingProfile_of_monotone hb_mono hb_top hbk_le))
    have hlogN : 1 / (c + δ) + Real.log (1 / 2) / x ≤ Real.log (countingProfile b x) / x := by
      have hlog1 : Real.log (1 / 2) + x / (c + δ) ≤ Real.log (countingProfile b x) := by
        calc Real.log (1 / 2) + x / (c + δ)
            = Real.log (1 / 2) + Real.log (Real.exp (x / (c + δ))) := by rw [Real.log_exp]
          _ = Real.log ((1 / 2 : ℝ) * Real.exp (x / (c + δ))) :=
              (Real.log_mul (by norm_num) (Real.exp_pos _).ne').symm
          _ ≤ Real.log (countingProfile b x) := Real.log_le_log (by positivity) hhalf_le
      have hdiv : (Real.log (1 / 2) + x / (c + δ)) / x ≤ Real.log (countingProfile b x) / x :=
        div_le_div_of_nonneg_right hlog1 hx_pos.le
      convert hdiv using 1
      field_simp [hcd_pos.ne', hx_pos.ne']
      ring
    exact hgt.trans_le hlogN
  · have hcont : ContinuousAt (fun δ : ℝ ↦ 1 / (c - δ)) 0 :=
      ContinuousAt.div continuousAt_const (continuousAt_const.sub continuousAt_id)
        (by linarith)
    have hval : 1 / (c - (0 : ℝ)) = 1 / c := by ring
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp
      (hcont.tendsto.eventually (isOpen_Iio.mem_nhds (hval.symm ▸ hb')))
    let δ : ℝ := min (c / 2) (δ₁ / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hc) (half_pos hδ₁_pos)
    have hcd_pos : 0 < c - δ := by
      have : δ ≤ c / 2 := min_le_left _ _
      linarith
    have hb'_gt : 1 / (c - δ) < b' := by
      refine hδ₁ ?_
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ₁_pos)
    have hev_lo : ∀ᶠ k : ℕ in atTop, (c - δ) * Real.log (k : ℝ) ≤ b k := by
      filter_upwards [eventually_ge_atTop 2,
        hlim.eventually (isOpen_Ioi.mem_nhds (sub_lt_self c hδ_pos))] with k hk hgt
      have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
      exact (le_div_iff₀ hlog_pos).mp hgt.le
    filter_upwards [eventually_log_countingProfile_div_le hb_mono hb_top hcd_pos hN_pos hev_lo]
      with x hx using hx.trans_lt hb'_gt

/-- **Profile Inversion Lemma (infinite limit)**: if `(b_k)_{k ≥ 1}` is nondecreasing with
`b_k → ∞` and `b_k / log k → ∞`, then the counting profile diverges to `+∞` and has profile
exponent `0`. -/
theorem hasProfileExponent_countingProfile_zero_of_tendsto_div_log_atTop {b : ℕ → ℝ}
    (hb_mono : MonotoneOn b (Set.Ici 1)) (hb_top : Tendsto b atTop atTop)
    (hlim : Tendsto (fun k : ℕ ↦ b k / Real.log (k : ℝ)) atTop atTop) :
    Tendsto (countingProfileENNReal b) atTop (𝓝 ⊤) ∧
      HasProfileExponent (countingProfileENNReal b) 0 := by
  have hN_top := tendsto_countingProfileENNReal_atTop b
  refine ⟨hN_top, hasProfileExponent_iff_toReal.mpr ?_⟩
  have hN_ge_one : ∀ᶠ x in atTop, 1 ≤ countingProfile b x := by
    filter_upwards [hN_top.eventually (isOpen_Ioi.mem_nhds ENNReal.one_lt_top)] with x hx
    have hx_ne_top : countingProfileENNReal b x ≠ ⊤ :=
      (weightProfileENNReal_lt_top_of_finite (finite_set_le_of_tendsto_atTop hb_top x)).ne
    rw [countingProfile_apply, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hx_ne_top hx.le
  have hN_pos : ∀ᶠ x in atTop, 0 < countingProfile b x :=
    hN_ge_one.mono fun _ hx ↦ zero_lt_one.trans_le hx
  refine ⟨hN_pos, tendsto_order.2 ⟨fun a ha ↦ ?_, fun b' hb' ↦ ?_⟩⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hN_ge_one] with x hx hNx
    have hnonneg : 0 ≤ Real.log (countingProfile b x) / x :=
      div_nonneg (Real.log_nonneg hNx) hx.le
    exact ha.trans_le hnonneg
  · let A : ℝ := 2 / b'
    have hA : 0 < A := div_pos two_pos hb'
    have hev_lo : ∀ᶠ k : ℕ in atTop, A * Real.log (k : ℝ) ≤ b k := by
      filter_upwards [eventually_ge_atTop 2, hlim.eventually_ge_atTop A] with k hk hge
      have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
      exact (le_div_iff₀ hlog_pos).mp hge
    have h1A : 1 / A < b' := by
      have : 1 / A = b' / 2 := by simp [A]
      linarith
    filter_upwards [eventually_log_countingProfile_div_le hb_mono hb_top hA hN_pos hev_lo]
      with x hx using hx.trans_lt h1A

/-- **Rate Classification Corollary (Part 1: `b_k / log k → c ∈ (0, ∞)`)**: when
`∑_{k ≥ 1} α_k ≤ 1`, `0 < c`, and `logLevel α k / Real.log k → c`, the unweighted counting process
achieves almost-sure logarithmic growth rate `I / c` under `Q`. -/
theorem countProcess_hasLogGrowthAE_of_tendsto_div_log {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Q : Measure Ω} {α : ℕ → ℝ} {τ : ℕ → Ω → WithTop ℕ} {I c : ℝ}
    (hα : IsLevelSchedule α) (hw : IsSubprobWeightSeq α (fun _ ↦ 1)) (hI : 0 < I) (hc : 0 < c)
    (hAO : HasAlmostSureRate Q (logLevel α) I τ)
    (hlim : Tendsto (fun k : ℕ ↦ logLevel α k / Real.log (k : ℝ)) atTop (𝓝 c)) :
    HasLogGrowthAE Q (countProcess τ) (I / c) := by
  obtain ⟨hN_top, hN_exp⟩ := hasProfileExponent_countingProfile_of_tendsto_div_log
    hα.monotoneOn_logLevel hα.tendsto_logLevel_atTop hc hlim
  simpa only [one_div_mul_eq_div] using countProcess_hasLogGrowthAE hα hw hI hAO hN_top hN_exp

/-- **Rate Classification Corollary (Part 2: `b_k / log k → ∞`)**: when `∑_{k ≥ 1} α_k ≤ 1` and
`logLevel α k / Real.log k → ∞`, the unweighted counting process has almost-sure logarithmic
growth rate `0` under `Q`. -/
theorem countProcess_hasLogGrowthAE_zero_of_tendsto_div_log_atTop {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {Q : Measure Ω} {α : ℕ → ℝ} {τ : ℕ → Ω → WithTop ℕ} {I : ℝ}
    (hα : IsLevelSchedule α) (hw : IsSubprobWeightSeq α (fun _ ↦ 1)) (hI : 0 < I)
    (hAO : HasAlmostSureRate Q (logLevel α) I τ)
    (hlim : Tendsto (fun k : ℕ ↦ logLevel α k / Real.log (k : ℝ)) atTop atTop) :
    HasLogGrowthAE Q (countProcess τ) 0 := by
  obtain ⟨hN_top, hN_exp⟩ := hasProfileExponent_countingProfile_zero_of_tendsto_div_log_atTop
    hα.monotoneOn_logLevel hα.tendsto_logLevel_atTop hlim
  simpa only [zero_mul] using countProcess_hasLogGrowthAE hα hw hI hAO hN_top hN_exp

/-- **Rate Classification Corollary (Part 3: `b_k / log k → 1`)**: when `∑_{k ≥ 1} α_k ≤ 1` and
`logLevel α k / Real.log k → 1`, the unweighted counting process achieves the full almost-sure
logarithmic growth rate `I` under `Q`. -/
theorem countProcess_hasLogGrowthAE_full_of_tendsto_div_log {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Q : Measure Ω} {α : ℕ → ℝ} {τ : ℕ → Ω → WithTop ℕ} {I : ℝ}
    (hα : IsLevelSchedule α) (hw : IsSubprobWeightSeq α (fun _ ↦ 1)) (hI : 0 < I)
    (hAO : HasAlmostSureRate Q (logLevel α) I τ)
    (hlim : Tendsto (fun k : ℕ ↦ logLevel α k / Real.log (k : ℝ)) atTop (𝓝 1)) :
    HasLogGrowthAE Q (countProcess τ) I := by
  simpa only [div_one] using
    countProcess_hasLogGrowthAE_of_tendsto_div_log hα hw hI zero_lt_one hAO hlim

/-! #### General-`h` full-rate unweighted schedules -/

/-- Normalization constant `c_h = (∑_{k ≥ k₀} exp(-h(k)) / k)⁻¹` for the general-`h` schedule. -/
noncomputable def generalHNorm (k₀ : ℕ) (h : ℕ → ℝ) : ℝ :=
  (∑' k : ℕ, if k₀ ≤ k then Real.exp (-h k) / (k : ℝ) else 0)⁻¹

lemma generalHNorm_def (k₀ : ℕ) (h : ℕ → ℝ) :
    generalHNorm k₀ h = (∑' k : ℕ, if k₀ ≤ k then Real.exp (-h k) / (k : ℝ) else 0)⁻¹ := rfl

@[simp, grind =]
lemma generalHNorm_apply (k₀ : ℕ) (h : ℕ → ℝ) :
    generalHNorm k₀ h = (∑' k : ℕ, if k₀ ≤ k then Real.exp (-h k) / (k : ℝ) else 0)⁻¹ := rfl

/-- The general-`h` level sequence `α_k = c_h * exp(-h(k)) / k` for `k ≥ k₀`. -/
noncomputable def generalHLevel (k₀ : ℕ) (h : ℕ → ℝ) (k : ℕ) : ℝ :=
  generalHNorm k₀ h * (Real.exp (-h k) / (k : ℝ))

lemma generalHLevel_def (k₀ : ℕ) (h : ℕ → ℝ) :
    generalHLevel k₀ h = fun k ↦ generalHNorm k₀ h * (Real.exp (-h k) / (k : ℝ)) := rfl

@[simp, grind =]
lemma generalHLevel_apply (k₀ : ℕ) (h : ℕ → ℝ) (k : ℕ) :
    generalHLevel k₀ h k = generalHNorm k₀ h * (Real.exp (-h k) / (k : ℝ)) := rfl

/-- The extended-nonnegative *shifted counting process* `B_t^{(h)} = ∑_{k ≥ k₀} 1{τ_k ≤ t}`. -/
noncomputable def shiftedCountProcess {Ω : Type*} (k₀ : ℕ) (τ : ℕ → Ω → WithTop ℕ)
    (t : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑' k : ℕ, if k₀ ≤ k ∧ τ k ω ≤ (t : WithTop ℕ) then (1 : ℝ≥0∞) else 0

lemma shiftedCountProcess_def {Ω : Type*} (k₀ : ℕ) (τ : ℕ → Ω → WithTop ℕ) :
    shiftedCountProcess k₀ τ = fun (t : ℕ) ω ↦
      ∑' k : ℕ, if k₀ ≤ k ∧ τ k ω ≤ (t : WithTop ℕ) then (1 : ℝ≥0∞) else 0 := rfl

@[simp, grind =]
lemma shiftedCountProcess_apply {Ω : Type*} (k₀ : ℕ) (τ : ℕ → Ω → WithTop ℕ)
    (t : ℕ) (ω : Ω) :
    shiftedCountProcess k₀ τ t ω =
      ∑' k : ℕ, if k₀ ≤ k ∧ τ k ω ≤ (t : WithTop ℕ) then (1 : ℝ≥0∞) else 0 := rfl

/-- The real-valued *shifted counting process* `(shiftedCountProcess k₀ τ t ω).toReal`. -/
noncomputable def shiftedCountRealProcess {Ω : Type*} (k₀ : ℕ) (τ : ℕ → Ω → WithTop ℕ)
    (t : ℕ) (ω : Ω) : ℝ :=
  (shiftedCountProcess k₀ τ t ω).toReal

lemma shiftedCountRealProcess_def {Ω : Type*} (k₀ : ℕ) (τ : ℕ → Ω → WithTop ℕ) :
    shiftedCountRealProcess k₀ τ = fun t ω ↦ (shiftedCountProcess k₀ τ t ω).toReal := rfl

@[simp, grind =]
lemma shiftedCountRealProcess_apply {Ω : Type*} (k₀ : ℕ) (τ : ℕ → Ω → WithTop ℕ)
    (t : ℕ) (ω : Ω) :
    shiftedCountRealProcess k₀ τ t ω = (shiftedCountProcess k₀ τ t ω).toReal := rfl

private lemma generalHNorm_pos {k₀ : ℕ} {h : ℕ → ℝ} (hk₀ : 3 ≤ k₀)
    (hh_sum : Summable (fun k : ℕ ↦ if k₀ ≤ k then Real.exp (-h k) / (k : ℝ) else 0)) :
    0 < generalHNorm k₀ h := by
  rw [generalHNorm_apply, inv_pos]
  refine hh_sum.tsum_pos (fun k ↦ ?_) k₀ ?_
  · split_ifs with hk
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      exact div_nonneg (Real.exp_pos _).le hk_pos.le
    · exact le_rfl
  · simp only [le_rfl, ↓reduceIte]
    have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_pos (Real.exp_pos _) hk₀_pos

private lemma generalHLevel_mem_Ioo {k₀ : ℕ} {h : ℕ → ℝ} (hk₀ : 3 ≤ k₀)
    (hh_sum : Summable (fun k : ℕ ↦ if k₀ ≤ k then Real.exp (-h k) / (k : ℝ) else 0))
    {k : ℕ} (hk : k₀ ≤ k) : generalHLevel k₀ h k ∈ Set.Ioo (0 : ℝ) 1 := by
  let s : ℕ → ℝ := fun j ↦ if k₀ ≤ j then Real.exp (-h j) / (j : ℝ) else 0
  have hs_nn (j : ℕ) : 0 ≤ s j := by
    by_cases hj : k₀ ≤ j
    · simp only [s, hj, ↓reduceIte]
      exact div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg j)
    · simp [s, hj]
  have hs_pos {j : ℕ} (hj : k₀ ≤ j) : 0 < s j := by
    simp only [s, hj, ↓reduceIte]
    exact div_pos (Real.exp_pos _) (Nat.cast_pos.mpr (by omega))
  have hnorm_pos : 0 < generalHNorm k₀ h := generalHNorm_pos hk₀ hh_sum
  refine ⟨mul_pos hnorm_pos (by simpa [s, hk] using hs_pos hk), ?_⟩
  have htsum_pos : 0 < ∑' j : ℕ, s j := by simpa [generalHNorm_apply, inv_pos] using hnorm_pos
  have hpair : s k + s (k + 1) ≤ ∑' j : ℕ, s j := by
    have hdisj : k ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_self k)
    simpa [Finset.sum_pair hdisj] using
      hh_sum.sum_le_tsum ({k, k + 1} : Finset ℕ) (fun j _ ↦ hs_nn j)
  have hlt_tsum : s k < ∑' j : ℕ, s j := by linarith [hs_pos (show k₀ ≤ k + 1 by omega)]
  rw [generalHLevel_apply, generalHNorm_apply, inv_mul_eq_div, div_lt_one htsum_pos]
  simpa [s, hk] using hlt_tsum

private lemma generalHLevel_antitoneOn {k₀ : ℕ} {h : ℕ → ℝ} (hk₀ : 3 ≤ k₀)
    (hh_mono : MonotoneOn h (Set.Ici k₀))
    (hh_sum : Summable (fun k : ℕ ↦ if k₀ ≤ k then Real.exp (-h k) / (k : ℝ) else 0)) :
    AntitoneOn (generalHLevel k₀ h) (Set.Ici k₀) := by
  intro j hj k hk hjk
  have hj' : k₀ ≤ j := hj
  rw [generalHLevel_apply, generalHLevel_apply]
  refine mul_le_mul_of_nonneg_left ?_ (generalHNorm_pos hk₀ hh_sum).le
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp : Real.exp (-h k) ≤ Real.exp (-h j) :=
    Real.exp_le_exp.mpr (neg_le_neg (hh_mono hj hk hjk))
  exact div_le_div₀ (Real.exp_pos _).le hexp hj_pos (Nat.cast_le.mpr hjk)

private lemma generalHLevel_tendsto_zero {k₀ : ℕ} {h : ℕ → ℝ} (hk₀ : 3 ≤ k₀)
    (hh_pos : ∀ k, k₀ ≤ k → 0 < h k)
    (hh_sum : Summable (fun k : ℕ ↦ if k₀ ≤ k then Real.exp (-h k) / (k : ℝ) else 0)) :
    Tendsto (generalHLevel k₀ h) atTop (𝓝 0) := by
  have hnorm_nn : 0 ≤ generalHNorm k₀ h := (generalHNorm_pos hk₀ hh_sum).le
  have hupper : Tendsto (fun k : ℕ ↦ generalHNorm k₀ h * (1 / (k : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop k₀] with k hk
    exact (generalHLevel_mem_Ioo hk₀ hh_sum hk).1.le
  · filter_upwards [eventually_ge_atTop k₀] with k hk
    rw [generalHLevel_apply]
    refine mul_le_mul_of_nonneg_left ?_ hnorm_nn
    have hexp_le : Real.exp (-h k) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hh_pos k hk])
    exact div_le_div_of_nonneg_right hexp_le (Nat.cast_nonneg k)

/-- Reindexing `generalHLevel k₀ h` by `k ↦ k + k₀ - 1` produces a valid `IsLevelSchedule`. -/
theorem generalHLevel_isLevelSchedule_shift {k₀ : ℕ} {h : ℕ → ℝ} (hk₀ : 3 ≤ k₀)
    (hh_mono : MonotoneOn h (Set.Ici k₀)) (hh_pos : ∀ k, k₀ ≤ k → 0 < h k)
    (hh_sum : Summable (fun k : ℕ ↦ if k₀ ≤ k then Real.exp (-h k) / (k : ℝ) else 0)) :
    IsLevelSchedule (fun k ↦ generalHLevel k₀ h (k + k₀ - 1)) := by
  refine ⟨fun k hk ↦ generalHLevel_mem_Ioo hk₀ hh_sum (by omega), ?_, ?_⟩
  · intro j hj k hk hjk
    have hj' : 1 ≤ j := hj
    have hk' : 1 ≤ k := hk
    exact generalHLevel_antitoneOn hk₀ hh_mono hh_sum
      (show k₀ ≤ j + k₀ - 1 by omega) (show k₀ ≤ k + k₀ - 1 by omega) (by omega)
  · exact (generalHLevel_tendsto_zero hk₀ hh_pos hh_sum).comp
      (tendsto_atTop_mono (fun n : ℕ ↦ (by omega : n ≤ n + k₀ - 1)) tendsto_id)

private lemma generalHLevel_shift_isSubprobWeightSeq {k₀ : ℕ} {h : ℕ → ℝ} (hk₀ : 3 ≤ k₀)
    (hh_sum : Summable (fun k : ℕ ↦ if k₀ ≤ k then Real.exp (-h k) / (k : ℝ) else 0)) :
    IsSubprobWeightSeq (fun k ↦ generalHLevel k₀ h (k + k₀ - 1)) (fun _ ↦ 1) := by
  let α' : ℕ → ℝ := fun k ↦ generalHLevel k₀ h (k + k₀ - 1)
  have hα'_nn (k : ℕ) (hk : 1 ≤ k) : 0 ≤ α' k :=
    (generalHLevel_mem_Ioo hk₀ hh_sum (by omega)).1.le
  rw [isSubprobWeightSeq_iff_summable_tsum hα'_nn]
  let s : ℕ → ℝ := fun k ↦ if k₀ ≤ k then Real.exp (-h k) / (k : ℝ) else 0
  let g : ℕ → ℝ := fun k ↦ if k₀ ≤ k then generalHLevel k₀ h k else 0
  have hg_sum : Summable g := by
    have heq : g = fun k ↦ generalHNorm k₀ h * s k := by
      ext k; by_cases hk : k₀ ≤ k <;> simp [g, s, hk]
    rw [heq]; exact hh_sum.mul_left _
  have hg_shift : Summable (fun n : ℕ ↦ g (n + k₀)) :=
    (summable_nat_add_iff k₀).mpr hg_sum
  have hg_tsum_eq : ∑' n : ℕ, g (n + k₀) = 1 := by
    have hsplit := hg_sum.sum_add_tsum_nat_add k₀
    have hhead : ∑ k ∈ Finset.range k₀, g k = 0 := Finset.sum_eq_zero fun k hk ↦ by
      have hlt : ¬ k₀ ≤ k := not_le_of_gt (Finset.mem_range.mp hk)
      simp [g, hlt]
    rw [hhead, zero_add] at hsplit
    have htot : ∑' k : ℕ, g k = 1 := by
      have heq : g = fun k ↦ generalHNorm k₀ h * s k := by
        ext k; by_cases hk : k₀ ≤ k <;> simp [g, s, hk]
      have htsum_ne : (∑' k : ℕ, s k) ≠ 0 := by
        have hpos : 0 < generalHNorm k₀ h := generalHNorm_pos hk₀ hh_sum
        simpa [generalHNorm_apply, inv_pos] using hpos.ne'
      rw [heq, tsum_mul_left, generalHNorm_apply, inv_mul_cancel₀ htsum_ne]
    linarith
  let r : ℕ → ℝ := fun k ↦ if 1 ≤ k then 1 * α' k else 0
  have hr_shift : (fun n : ℕ ↦ r (n + 1)) = fun n : ℕ ↦ g (n + k₀) := by
    ext n
    have hidx : (n + 1) + k₀ - 1 = n + k₀ := by omega
    simp [r, g, α', hidx]
  have hr_sum : Summable r := by
    rw [← summable_nat_add_iff 1, hr_shift]
    exact hg_shift
  refine ⟨fun _ _ ↦ zero_le_one, hr_sum, ?_⟩
  rw [hr_sum.tsum_eq_zero_add]
  simp only [r, nonpos_iff_eq_zero, one_ne_zero, ↓reduceIte, zero_add]
  rw [hr_shift, hg_tsum_eq]

private lemma shiftedCountProcess_eq_countProcess {Ω : Type*} {k₀ : ℕ}
    (τ : ℕ → Ω → WithTop ℕ) (t : ℕ) (ω : Ω) :
    shiftedCountProcess k₀ τ t ω = countProcess (fun k ↦ τ (k + k₀ - 1)) t ω := by
  let u : ℕ → ℝ≥0∞ := fun k ↦ if k₀ ≤ k ∧ τ k ω ≤ (t : WithTop ℕ) then 1 else 0
  let v : ℕ → ℝ≥0∞ := fun k ↦ if 1 ≤ k ∧ τ (k + k₀ - 1) ω ≤ (t : WithTop ℕ) then 1 else 0
  have h1 : shiftedCountProcess k₀ τ t ω = ∑' k : ℕ, u k := by simp [shiftedCountProcess_apply, u]
  have h2 : countProcess (fun k ↦ τ (k + k₀ - 1)) t ω = ∑' k : ℕ, v k := by simp [v]
  have hu_sum : Summable (fun n ↦ u (n + k₀)) := CompleteLattice.summable
  have hv_sum : Summable (fun n ↦ v (n + 1)) := CompleteLattice.summable
  have hu_split : (∑ k ∈ Finset.range k₀, u k) + ∑' n : ℕ, u (n + k₀) = ∑' k : ℕ, u k :=
    hu_sum.sum_add_tsum_nat_add'
  have hv_split : (∑ k ∈ Finset.range 1, v k) + ∑' n : ℕ, v (n + 1) = ∑' k : ℕ, v k :=
    hv_sum.sum_add_tsum_nat_add'
  rw [h1, h2, ← hu_split, ← hv_split]
  have hhead : ∑ k ∈ Finset.range k₀, u k = 0 := Finset.sum_eq_zero fun k hk ↦ by
    have hlt : ¬ k₀ ≤ k := not_le_of_gt (Finset.mem_range.mp hk)
    simp [u, hlt]
  have hhead1 : ∑ k ∈ Finset.range 1, v k = 0 := by simp [v]
  have htail : (∑' n : ℕ, u (n + k₀)) = ∑' n : ℕ, v (n + 1) := by
    refine tsum_congr fun n ↦ ?_
    have hidx : (n + 1) + k₀ - 1 = n + k₀ := by omega
    simp [u, v, hidx]
  rw [hhead, zero_add, hhead1, zero_add, htail]

/-- **General-`h` Composite E-Process Validity**: under the hypotheses of Proposition
`\label{prop:general-h}`, the shifted counting process `shiftedCountRealProcess k₀ τ` is a
composite e-process for `P₀`. -/
theorem shiftedCountRealProcess_isCompositeEProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P₀ : Set (Measure Ω)} {k₀ : ℕ} {h : ℕ → ℝ}
    {τ : ℕ → Ω → WithTop ℕ} (hk₀ : 3 ≤ k₀)
    (hh_sum : Summable (fun k : ℕ ↦ if k₀ ≤ k then Real.exp (-h k) / (k : ℝ) else 0))
    (hτ : ∀ k, k₀ ≤ k → IsStoppingTime ℱ (τ k))
    (hV : ∀ k, k₀ ≤ k → (⨆ P ∈ P₀, P {ω | τ k ω < ⊤}) ≤ ENNReal.ofReal (generalHLevel k₀ h k)) :
    IsCompositeEProcess (shiftedCountRealProcess k₀ τ) ℱ P₀ := by
  have hτ' : IsSequentialTestFamily ℱ P₀ (fun k ↦ generalHLevel k₀ h (k + k₀ - 1))
      (fun k ↦ τ (k + k₀ - 1)) :=
    ⟨fun k hk ↦ hτ _ (by omega), fun k hk ↦ hV _ (by omega)⟩
  have hw' := generalHLevel_shift_isSubprobWeightSeq hk₀ hh_sum
  have heq : shiftedCountRealProcess k₀ τ = countRealProcess (fun k ↦ τ (k + k₀ - 1)) := by
    ext t ω
    simp only [shiftedCountRealProcess_apply, countRealProcess_apply]
    rw [shiftedCountProcess_eq_countProcess]
  rw [heq]
  exact countRealProcess_isCompositeEProcess hτ' hw'

/-- **General-`h` Full-Rate Theorem**: for `k₀ ≥ 3`, nondecreasing `h : ℕ → ℝ` with `0 < h k`
(`k ≥ k₀`), `h(k) / log k → 0`, and `∑_{k ≥ k₀} exp(-h(k)) / k < ∞`, if `τ` achieves pathwise
almost-sure rate `I > 0` at scale `logLevel (generalHLevel k₀ h)` under `Q`, then the shifted
counting process `shiftedCountProcess k₀ τ` achieves the full logarithmic growth rate `I`. -/
theorem shiftedCountProcess_hasLogGrowthAE {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    {k₀ : ℕ} {h : ℕ → ℝ} {τ : ℕ → Ω → WithTop ℕ} {I : ℝ} (hk₀ : 3 ≤ k₀)
    (hh_mono : MonotoneOn h (Set.Ici k₀)) (hh_pos : ∀ k, k₀ ≤ k → 0 < h k)
    (hh_o : Tendsto (fun k : ℕ ↦ h k / Real.log (k : ℝ)) atTop (𝓝 0))
    (hh_sum : Summable (fun k : ℕ ↦ if k₀ ≤ k then Real.exp (-h k) / (k : ℝ) else 0))
    (hI : 0 < I) (hAO : HasAlmostSureRate Q (logLevel (generalHLevel k₀ h)) I τ) :
    HasLogGrowthAE Q (shiftedCountProcess k₀ τ) I := by
  let α' : ℕ → ℝ := fun k ↦ generalHLevel k₀ h (k + k₀ - 1)
  let τ' : ℕ → Ω → WithTop ℕ := fun k ↦ τ (k + k₀ - 1)
  have hα' : IsLevelSchedule α' := generalHLevel_isLevelSchedule_shift hk₀ hh_mono hh_pos hh_sum
  have hw' : IsSubprobWeightSeq α' (fun _ ↦ 1) := generalHLevel_shift_isSubprobWeightSeq hk₀ hh_sum
  have hshift_top : Tendsto (fun k : ℕ ↦ k + k₀ - 1) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ ↦ (by omega : n ≤ n + k₀ - 1)) tendsto_id
  have hAO' : HasAlmostSureRate Q (logLevel α') I τ' := by
    filter_upwards [hAO] with ω hω
    exact hω.comp hshift_top
  have hnorm_pos : 0 < generalHNorm k₀ h := generalHNorm_pos hk₀ hh_sum
  have hlog_div : Tendsto (fun k : ℕ ↦ logLevel α' k / Real.log (k : ℝ)) atTop (𝓝 1) := by
    have hlog_nat : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hlog_ratio : Tendsto (fun k : ℕ ↦ Real.log ((k + k₀ - 1 : ℕ) : ℝ) / Real.log (k : ℝ))
        atTop (𝓝 1) := by
      have hup : Tendsto (fun k : ℕ ↦ 1 + Real.log (k₀ : ℝ) / Real.log (k : ℝ)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog_nat)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · filter_upwards [eventually_ge_atTop 2] with k hk
        have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
        have hle : (k : ℝ) ≤ ((k + k₀ - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        exact (one_le_div hlogk_pos).mpr (Real.log_le_log (Nat.cast_pos.mpr (by omega)) hle)
      · filter_upwards [eventually_ge_atTop 2] with k hk
        have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr (by omega)
        have hmul : ((k + k₀ - 1 : ℕ) : ℝ) ≤ (k₀ : ℝ) * (k : ℝ) := by
          have h1 : k + k₀ - 1 ≤ k₀ * k := by
            have : 1 * k + k₀ ≤ k₀ * k := by nlinarith
            omega
          exact_mod_cast h1
        have hlog_le : Real.log ((k + k₀ - 1 : ℕ) : ℝ) ≤ Real.log (k₀ : ℝ) + Real.log (k : ℝ) := by
          rw [← Real.log_mul hk₀_pos.ne' hk_pos.ne']
          exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) hmul
        calc Real.log ((k + k₀ - 1 : ℕ) : ℝ) / Real.log (k : ℝ)
            ≤ (Real.log (k₀ : ℝ) + Real.log (k : ℝ)) / Real.log (k : ℝ) :=
              div_le_div_of_nonneg_right hlog_le hlogk_pos.le
          _ = 1 + Real.log (k₀ : ℝ) / Real.log (k : ℝ) := by
              field_simp [hlogk_pos.ne']; ring
    have hh_ratio : Tendsto (fun k : ℕ ↦ h (k + k₀ - 1) / Real.log (k : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦
          (h (k + k₀ - 1) / Real.log ((k + k₀ - 1 : ℕ) : ℝ)) *
            (Real.log ((k + k₀ - 1 : ℕ) : ℝ) / Real.log (k : ℝ))) atTop (𝓝 (0 * 1)) :=
        (hh_o.comp hshift_top).mul hlog_ratio
      rw [zero_mul] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with k hk
      have hlogm_ne : Real.log ((k + k₀ - 1 : ℕ) : ℝ) ≠ 0 :=
        (Real.log_pos (Nat.one_lt_cast.mpr (by omega))).ne'
      field_simp [hlogm_ne]
    have hconst_ratio : Tendsto (fun k : ℕ ↦ Real.log (generalHNorm k₀ h) / Real.log (k : ℝ))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_nat
    have hcomb : Tendsto (fun k : ℕ ↦
        Real.log ((k + k₀ - 1 : ℕ) : ℝ) / Real.log (k : ℝ) +
          h (k + k₀ - 1) / Real.log (k : ℝ) -
          Real.log (generalHNorm k₀ h) / Real.log (k : ℝ)) atTop (𝓝 (1 + 0 - 0)) :=
      (hlog_ratio.add hh_ratio).sub hconst_ratio
    rw [add_zero, sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with k hk
    let m : ℕ := k + k₀ - 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hα_pos : 0 < α' k := (hα'.pos (by omega))
    have hlogα : logLevel α' k = Real.log (m : ℝ) + h m - Real.log (generalHNorm k₀ h) := by
      rw [logLevel_eq_neg_log]
      simp only [α', generalHLevel_apply, m]
      rw [Real.log_mul hnorm_pos.ne' (div_pos (Real.exp_pos _) hm_pos).ne',
        Real.log_div (Real.exp_pos _).ne' hm_pos.ne', Real.log_exp]
      ring
    rw [hlogα]
    ring
  have hfull := countProcess_hasLogGrowthAE_full_of_tendsto_div_log hα' hw' hI hAO' hlog_div
  have heq : shiftedCountProcess k₀ τ = countProcess τ' := by
    ext t ω
    exact shiftedCountProcess_eq_countProcess τ t ω
  rwa [heq]

/-- Real-valued form of `shiftedCountProcess_hasLogGrowthAE`. -/
theorem shiftedCountRealProcess_hasLogGrowthAE {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Q : Measure Ω} {k₀ : ℕ} {h : ℕ → ℝ} {τ : ℕ → Ω → WithTop ℕ} {I : ℝ} (hk₀ : 3 ≤ k₀)
    (hh_mono : MonotoneOn h (Set.Ici k₀)) (hh_pos : ∀ k, k₀ ≤ k → 0 < h k)
    (hh_o : Tendsto (fun k : ℕ ↦ h k / Real.log (k : ℝ)) atTop (𝓝 0))
    (hh_sum : Summable (fun k : ℕ ↦ if k₀ ≤ k then Real.exp (-h k) / (k : ℝ) else 0))
    (hI : 0 < I) (hAO : HasAlmostSureRate Q (logLevel (generalHLevel k₀ h)) I τ) :
    ∀ᵐ ω ∂Q, (∀ᶠ t in atTop, 0 < shiftedCountRealProcess k₀ τ t ω) ∧
      Tendsto (fun t : ℕ ↦ Real.log (shiftedCountRealProcess k₀ τ t ω) / (t : ℝ)) atTop (𝓝 I) := by
  simpa only [hasLogGrowthAE_iff_toReal, shiftedCountRealProcess_apply] using
    shiftedCountProcess_hasLogGrowthAE hk₀ hh_mono hh_pos hh_o hh_sum hI hAO

end UnweightedAndSchedules

end Papers.arxiv_2605_12720
