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

public import Papers.arxiv_2609_32729.LastIterateSetup

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi

/-!
# No Universal Last-Iterate Rate for AdaGrad-Norm and AdaGrad

Formalization of Section 2.1 and Appendix A of Ou and Wang (arXiv:2609.32729): smoothness,
conditional unbiasedness, conditional sub-Gaussian-square noise, and any prescribed almost-sure
trajectory radius do not yield a universal vanishing expected last-iterate rate for unprojected
current-gradient AdaGrad-Norm or coordinate-wise AdaGrad. Builds on the hard-instance constants,
fixed quadratic objective, and product sample space in
`Papers.arxiv_2609_32729.LastIterateSetup`.

## Main declarations

* `Papers.arxiv_2609_32729.last_iterate_schedule_instance`: schedule-parameterized spike-oracle
  construction on `SpikeΩ` with `O((n + 1)⁻²)` lower bound at `τ n + 1` and `E[Δ_t] → 0`.
* `Papers.arxiv_2609_32729.no_universal_last_iterate_rate`: absence of any universal vanishing
  last-iterate rate.
* `Papers.arxiv_2609_32729.last_iterate_double_log_lower_bound`: explicit `c / (1 + log log T_n)²`
  lower bound along `T_n = ⌈exp(exp n)⌉ + 1`.
* `Papers.arxiv_2609_32729.last_iterate_small_radius_benchmark`: non-vacuity benchmark in the
  small-radius regime `D = 1 / 2 < η = 2`.

## Source correspondence

* `reults.tex` Section 2.1.
* `appendix-new.tex` Section `\label{app:last}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2609_32729

/-! ### Schedule-parameterized oracle, trajectory, and convergence -/

section ScheduleConstruction

private def isScheduledTime (τ : ℕ → ℕ) (t : ℕ) : Bool := decide (∃ n < t + 1, τ n = t)

private lemma isScheduledTime_eq_true_iff {τ : ℕ → ℕ} (hτ : StrictMono τ) (t : ℕ) :
    isScheduledTime τ t = true ↔ ∃ n, τ n = t := by
  simp only [isScheduledTime, decide_eq_true_eq]
  exact ⟨fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩, fun ⟨n, hn⟩ ↦ ⟨n, Nat.lt_succ_of_le (hn ▸ hτ.id_le n), hn⟩⟩

private def noPulseBefore (τ : ℕ → ℕ) : ℕ → SpikeΩ → Bool
  | 0, _ => true
  | t + 1, ω => noPulseBefore τ t ω && !(isScheduledTime τ t && decide (ω t ≠ 0))

private lemma noPulseBefore_eq_true_iff (τ : ℕ → ℕ) (t : ℕ) (ω : SpikeΩ) :
    noPulseBefore τ t ω = true ↔ ∀ s < t, isScheduledTime τ s = true → ω s = 0 := by
  induction t with
  | zero => simp [noPulseBefore]
  | succ k ih =>
    simp only [noPulseBefore, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, ne_eq, not_not, ih]
    refine ⟨fun ⟨hk, hlast⟩ s hs hsched ↦ ?_, fun h ↦
      ⟨fun s hs ↦ h s (Nat.lt_succ_of_lt hs), ?_⟩⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
      · exact hk s hlt hsched
      · rcases hlast with hns | h0
        · exfalso; rw [hsched] at hns; exact Bool.false_ne_true hns.symm
        · exact h0
    · by_cases hsched : isScheduledTime τ k = true
      · exact Or.inr (h k (Nat.lt_succ_self k) hsched)
      · exact Or.inl (Bool.eq_false_iff.mpr hsched)

private lemma noPulseBefore_false_of_lt {τ : ℕ → ℕ} {s t : ℕ} (hst : s < t) {ω : SpikeΩ}
    (hs : isScheduledTime τ s = true) (hω : ω s ≠ 0) : noPulseBefore τ t ω = false := by
  by_contra htrue
  exact hω ((noPulseBefore_eq_true_iff τ t ω).mp (Bool.eq_true_of_not_eq_false htrue) s hst hs)

private lemma measurable_noPulseBefore (τ : ℕ → ℕ) (t : ℕ) :
    Measurable[coordFiltration t] (noPulseBefore τ t) := by
  induction t with
  | zero => exact measurable_const
  | succ k ih =>
    have hk := ih.mono (coordFiltration.mono (Nat.le_succ k)) le_rfl
    have hset : MeasurableSet[coordFiltration (k + 1)] {ω : SpikeΩ | ω k = 0} :=
      measurable_coord_coordFiltration (Nat.lt_succ_self k) (measurableSet_singleton (0 : Fin 3))
    by_cases hsched : isScheduledTime τ k = true
    · rw [show noPulseBefore τ (k + 1) = fun ω ↦ if ω k = 0 then noPulseBefore τ k ω else false
        from funext fun ω ↦ by by_cases h0 : ω k = 0 <;> simp [noPulseBefore, hsched, h0]]
      exact Measurable.ite hset hk measurable_const
    · rw [show noPulseBefore τ (k + 1) = noPulseBefore τ k from
        funext fun ω ↦ by simp [noPulseBefore, Bool.eq_false_iff.mpr hsched]]
      exact hk

private def isActiveStep (τ : ℕ → ℕ) (t : ℕ) (ω : SpikeΩ) : Bool :=
  noPulseBefore τ t ω && isScheduledTime τ t

private lemma stronglyMeasurable_ite_active {τ : ℕ → ℕ} (t : ℕ) (c : ℝ) :
    StronglyMeasurable[coordFiltration t] (fun ω ↦ if isActiveStep τ t ω = true then c else 0) := by
  by_cases hsched : isScheduledTime τ t = true
  · rw [show (fun ω ↦ if isActiveStep τ t ω = true then c else 0) =
        fun ω ↦ if noPulseBefore τ t ω = true then c else 0 from
      funext fun ω ↦ by simp [isActiveStep, hsched]]
    exact (Measurable.ite ((measurable_noPulseBefore τ t) (measurableSet_singleton true))
      measurable_const measurable_const).stronglyMeasurable
  · rw [show (fun ω ↦ if isActiveStep τ t ω = true then c else 0) = fun _ ↦ 0 from
      funext fun ω ↦ by simp [isActiveStep, Bool.eq_false_iff.mpr hsched]]
    exact stronglyMeasurable_const

private def spikeNoise (M : ℝ) (τ : ℕ → ℕ) (t : ℕ) (ω : SpikeΩ) : ℝ :=
  if isActiveStep τ t ω then M * pulseSign (ω t) else 0

private lemma spikeNoise_eq_mul (M : ℝ) (τ : ℕ → ℕ) (t : ℕ) (ω : SpikeΩ) :
    spikeNoise M τ t ω = (if isActiveStep τ t ω then M else 0) * pulseSign (ω t) := by
  unfold spikeNoise; split_ifs <;> ring

private lemma abs_spikeNoise_le {M : ℝ} (hM : 0 ≤ M) (τ : ℕ → ℕ) (t : ℕ) (ω : SpikeΩ) :
    |spikeNoise M τ t ω| ≤ M := by
  rw [spikeNoise]; split_ifs
  · rw [abs_mul, abs_of_nonneg hM]; exact mul_le_of_le_one_right hM (abs_pulseSign_le_one (ω t))
  · simpa using hM

private lemma spikeNoise_ne_zero {M : ℝ} (hM : M ≠ 0) {τ : ℕ → ℕ} {t : ℕ} {ω : SpikeΩ}
    (hnp : noPulseBefore τ t ω = true) (hsched : isScheduledTime τ t = true) (hω : ω t ≠ 0) :
    spikeNoise M τ t ω ≠ 0 := by
  have hact : isActiveStep τ t ω = true := Bool.and_eq_true _ _ |>.mpr ⟨hnp, hsched⟩
  simp only [spikeNoise, hact, ↓reduceIte, ne_eq, mul_eq_zero, hM, pulseSign_eq_zero_iff, hω,
    or_self, not_false_eq_true]

private lemma spikeNoise_eq_zero_of_lt {M : ℝ} (τ : ℕ → ℕ) {s t : ℕ} (hst : s < t)
    {ω : SpikeΩ} (hsn : spikeNoise M τ s ω ≠ 0) : spikeNoise M τ t ω = 0 := by
  have hs_act : isActiveStep τ s ω = true := by
    by_contra h; exact hsn (by simp [spikeNoise, Bool.eq_false_iff.mpr h])
  have hs_sched := (Bool.and_eq_true _ _ |>.mp hs_act).2
  have hωs : ω s ≠ 0 := fun h0 ↦ hsn (by simp [spikeNoise, h0])
  simp [spikeNoise, isActiveStep, noPulseBefore_false_of_lt hst hs_sched hωs]

private lemma measurable_spikeNoise (M : ℝ) (τ : ℕ → ℕ) (t : ℕ) :
    Measurable[coordFiltration (t + 1)] (spikeNoise M τ t) := by
  have hnp := (measurable_noPulseBefore τ t).mono (coordFiltration.mono (Nat.le_succ t)) le_rfl
  have hps : Measurable[coordFiltration (t + 1)] (fun ω : SpikeΩ ↦ M * pulseSign (ω t)) :=
    measurable_const.mul ((Measurable.of_discrete (f := pulseSign)).comp
      (measurable_coord_coordFiltration (Nat.lt_succ_self t)))
  by_cases hsched : isScheduledTime τ t = true
  · rw [show spikeNoise M τ t = fun ω ↦ if noPulseBefore τ t ω = true then
        M * pulseSign (ω t) else 0 from funext fun ω ↦ by simp [spikeNoise, isActiveStep, hsched]]
    exact Measurable.ite (hnp (measurableSet_singleton true)) hps measurable_const
  · rw [show spikeNoise M τ t = fun _ ↦ 0 from
      funext fun ω ↦ by simp [spikeNoise, isActiveStep, Bool.eq_false_iff.mpr hsched]]
    exact measurable_const

private def spikeState (η b₀ ℓ M : ℝ) (τ : ℕ → ℕ) : ℕ → SpikeΩ → ℝ × ℝ
  | 0, _ => (0, b₀ ^ 2)
  | t + 1, ω =>
    let st := spikeState η b₀ ℓ M τ t ω
    let g := ℓ * st.1 + spikeNoise M τ t ω; let bSq := st.2 + g ^ 2
    (st.1 - (η / Real.sqrt bSq) * g, bSq)

private def spikeOracle (η b₀ ℓ M : ℝ) (τ : ℕ → ℕ) (t : ℕ) (ω : SpikeΩ) : ℝ :=
  ℓ * (spikeState η b₀ ℓ M τ t ω).1 + spikeNoise M τ t ω

private lemma spikeState_eq (η b₀ ℓ M : ℝ) (τ : ℕ → ℕ) (t : ℕ) (ω : SpikeΩ) :
    adaGradNormIter η b₀ 0 (spikeOracle η b₀ ℓ M τ) t ω = (spikeState η b₀ ℓ M τ t ω).1 ∧
      adaGradNormAccumSq b₀ (spikeOracle η b₀ ℓ M τ) t ω = (spikeState η b₀ ℓ M τ t ω).2 := by
  induction t with
  | zero => simp [spikeState]
  | succ k ih =>
    rcases ih with ⟨ihx, ihb⟩
    have hb : adaGradNormAccumSq b₀ (spikeOracle η b₀ ℓ M τ) (k + 1) ω =
        (spikeState η b₀ ℓ M τ (k + 1) ω).2 := by
      rw [adaGradNormAccumSq_succ, ihb]; simp [spikeState, spikeOracle]
    refine ⟨?_, hb⟩
    rw [adaGradNormIter_succ, adaGradNormAccum_def, hb, ihx, smul_eq_mul]
    simp [spikeState, spikeOracle]

private lemma measurable_spikeState_fst (η b₀ ℓ M : ℝ) (τ : ℕ → ℕ) (t : ℕ) :
    Measurable[coordFiltration t] (fun ω ↦ (spikeState η b₀ ℓ M τ t ω).1) := by
  have hboth : Measurable[coordFiltration t] (fun ω ↦ (spikeState η b₀ ℓ M τ t ω).1) ∧
      Measurable[coordFiltration t] (fun ω ↦ (spikeState η b₀ ℓ M τ t ω).2) := by
    induction t with
    | zero => exact ⟨measurable_const, measurable_const⟩
    | succ k ih =>
      have hx := ih.1.mono (coordFiltration.mono (Nat.le_succ k)) le_rfl
      have hb := ih.2.mono (coordFiltration.mono (Nat.le_succ k)) le_rfl
      have hg : Measurable[coordFiltration (k + 1)]
          (fun ω ↦ ℓ * (spikeState η b₀ ℓ M τ k ω).1 + spikeNoise M τ k ω) :=
        (measurable_const.mul hx).add (measurable_spikeNoise M τ k)
      have hb_succ : Measurable[coordFiltration (k + 1)]
          (fun ω ↦ (spikeState η b₀ ℓ M τ (k + 1) ω).2) := hb.add (hg.pow_const 2)
      exact ⟨hx.sub ((measurable_const.div (Real.continuous_sqrt.measurable.comp hb_succ)).mul hg),
        hb_succ⟩
  exact hboth.1

private lemma measurable_spikeIter (η b₀ ℓ M : ℝ) (τ : ℕ → ℕ) (t : ℕ) :
    Measurable (adaGradNormIter η b₀ 0 (spikeOracle η b₀ ℓ M τ) t) := by
  rw [show adaGradNormIter η b₀ 0 (spikeOracle η b₀ ℓ M τ) t =
      fun ω ↦ (spikeState η b₀ ℓ M τ t ω).1 from funext fun ω ↦ (spikeState_eq η b₀ ℓ M τ t ω).1]
  exact (measurable_spikeState_fst η b₀ ℓ M τ t).mono (coordFiltration.le t) le_rfl

private lemma measurable_spikeOracle_coordFiltration (η b₀ ℓ M : ℝ) (τ : ℕ → ℕ) (t : ℕ) :
    Measurable[coordFiltration (t + 1)] (spikeOracle η b₀ ℓ M τ t) :=
  (measurable_const.mul ((measurable_spikeState_fst η b₀ ℓ M τ t).mono
    (coordFiltration.mono (Nat.le_succ t)) le_rfl)).add (measurable_spikeNoise M τ t)

private lemma measurable_spikeOracle (η b₀ ℓ M : ℝ) (τ : ℕ → ℕ) (t : ℕ) :
    Measurable (spikeOracle η b₀ ℓ M τ t) :=
  (measurable_spikeOracle_coordFiltration η b₀ ℓ M τ t).mono (coordFiltration.le (t + 1)) le_rfl

private lemma oracleFiltration_le_coordFiltration (η b₀ ℓ M : ℝ) (τ : ℕ → ℕ) (t : ℕ) :
    oracleFiltration (spikeOracle η b₀ ℓ M τ) (measurable_spikeOracle η b₀ ℓ M τ) t ≤
      coordFiltration t := by
  cases t with
  | zero => exact bot_le
  | succ k =>
    exact iSup₂_le fun s hs ↦ measurable_iff_comap_le.mp
      ((measurable_spikeOracle_coordFiltration η b₀ ℓ M τ s).mono
        (coordFiltration.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hs))) le_rfl)

private lemma spike_trajectory_stability {L b₀ η D : ℝ} (hL : 0 < L) (hb₀ : 0 < b₀)
    (hη : 0 < η) (hD : 0 < D) (τ : ℕ → ℕ) (t : ℕ) (ω : SpikeΩ) :
    let ℓ := lastIterateCurvature L b₀ η; let d₀ := lastIterateRadius D η
    let M := lastIteratePulse b₀ η D; let g := spikeOracle η b₀ ℓ M τ
    let x := adaGradNormIter η b₀ 0 g
    |x t ω| ≤ d₀ ∧
      (noPulseBefore τ t ω = true → x t ω = 0 ∧ adaGradNormAccumSq b₀ g t ω = b₀ ^ 2) ∧
      (∀ u, spikeNoise M τ u ω ≠ 0 → u < t →
        |x (t + 1) ω| = (1 - η * ℓ / adaGradNormAccum b₀ g (t + 1) ω) * |x t ω|) := by
  set ℓ := lastIterateCurvature L b₀ η; set d₀ := lastIterateRadius D η
  set M := lastIteratePulse b₀ η D; set g := spikeOracle η b₀ ℓ M τ
  set x := adaGradNormIter η b₀ 0 g
  have hℓ_pos := lastIterateCurvature_pos hL hb₀ hη
  have hd_pos := lastIterateRadius_pos hD hη; have hM_pos := lastIteratePulse_pos hb₀ hη hD
  have hstep_le_half : ∀ k, 0 < η * ℓ / adaGradNormAccum b₀ g (k + 1) ω ∧
      η * ℓ / adaGradNormAccum b₀ g (k + 1) ω ≤ 1 / 2 := fun k ↦ by
    have hacc_pos := adaGradNormAccum_pos hb₀ g (k + 1) ω
    have hacc_ge : b₀ ≤ adaGradNormAccum b₀ g (k + 1) ω := by
      simpa [adaGradNormAccum_zero hb₀.le g ω] using adaGradNormAccum_mono b₀ g ω (Nat.zero_le _)
    have hηℓ : η * ℓ ≤ b₀ / 2 := (mul_le_mul_of_nonneg_left (lastIterateCurvature_le_right L b₀ η)
      hη.le).trans_eq (by field_simp [hη.ne'])
    exact ⟨by positivity, (div_le_iff₀ hacc_pos).mpr (by linarith)⟩
  have hstable : ∀ k, |x k ω| ≤ d₀ ∧
      (noPulseBefore τ k ω = true → x k ω = 0 ∧ adaGradNormAccumSq b₀ g k ω = b₀ ^ 2) := by
    intro k; induction k with
    | zero => exact ⟨by simpa [x] using hd_pos.le, fun _ ↦ ⟨rfl, adaGradNormAccumSq_zero b₀ g ω⟩⟩
    | succ m ihm =>
      by_cases hnp_m : noPulseBefore τ m ω = true
      · obtain ⟨hxm0, hbm0⟩ := ihm.2 hnp_m
        have hgm : g m ω = spikeNoise M τ m ω := by
          change spikeOracle η b₀ ℓ M τ m ω = _
          rw [spikeOracle, ← (spikeState_eq η b₀ ℓ M τ m ω).1]
          change ℓ * x m ω + _ = _; rw [hxm0, mul_zero, zero_add]
        have hbm1 : adaGradNormAccumSq b₀ g (m + 1) ω = b₀ ^ 2 + spikeNoise M τ m ω ^ 2 := by
          rw [adaGradNormAccumSq_succ, hbm0, hgm, Real.norm_eq_abs, sq_abs]
        have hx_m1 : x (m + 1) ω =
            -(η / Real.sqrt (b₀ ^ 2 + spikeNoise M τ m ω ^ 2)) * spikeNoise M τ m ω := by
          change adaGradNormIter η b₀ 0 g (m + 1) ω = _; rw [adaGradNormIter_succ]
          change x m ω - _ = _; rw [hxm0, adaGradNormAccum_def, hbm1, hgm, smul_eq_mul, zero_sub]
          ring
        have hbd : |x (m + 1) ω| ≤ d₀ := by
          by_cases hsn : spikeNoise M τ m ω = 0
          · rw [hx_m1, hsn, mul_zero, abs_zero]; exact hd_pos.le
          · have hact : isActiveStep τ m ω = true := by
              by_contra hc; exact hsn (by simp [spikeNoise, Bool.eq_false_iff.mpr hc])
            have hsn_eq : spikeNoise M τ m ω = M * pulseSign (ω m) := by simp [spikeNoise, hact]
            have hsq1 := pulseSign_sq_eq_one_of_ne_zero fun (h0 : ω m = 0) ↦
              hsn (by simp [hsn_eq, h0])
            have hps_abs : |pulseSign (ω m)| = 1 := by
              rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, hsq1, Real.sqrt_one]
            rw [hx_m1, show spikeNoise M τ m ω ^ 2 = M ^ 2 by rw [hsn_eq, mul_pow, hsq1, mul_one],
              abs_mul, abs_neg, abs_of_nonneg (div_nonneg hη.le (Real.sqrt_nonneg _)),
              show |spikeNoise M τ m ω| = M by
                rw [hsn_eq, abs_mul, abs_of_pos hM_pos, hps_abs, mul_one],
              div_mul_eq_mul_div, pulse_step_displacement hb₀ hη hD]
        refine ⟨hbd, fun hnp_m1 ↦ ?_⟩
        have hsn0 : spikeNoise M τ m ω = 0 := by
          by_cases hsched : isScheduledTime τ m = true
          · have hωm0 := (noPulseBefore_eq_true_iff τ (m + 1) ω).mp hnp_m1 m
              (Nat.lt_succ_self m) hsched
            simp [spikeNoise, isActiveStep, hnp_m, hsched, hωm0]
          · simp [spikeNoise, isActiveStep, Bool.eq_false_iff.mpr hsched]
        exact ⟨by rw [hx_m1, hsn0, mul_zero], by rw [hbm1, hsn0, zero_pow two_ne_zero, add_zero]⟩
      · have hsn0 : spikeNoise M τ m ω = 0 := by
          simp [spikeNoise, isActiveStep, Bool.eq_false_iff.mpr hnp_m]
        have hgm : g m ω = ℓ * x m ω := by
          change spikeOracle η b₀ ℓ M τ m ω = _
          rw [spikeOracle, ← (spikeState_eq η b₀ ℓ M τ m ω).1, hsn0, add_zero]
        have hx_m1 : x (m + 1) ω = (1 - η * ℓ / adaGradNormAccum b₀ g (m + 1) ω) * x m ω := by
          change adaGradNormIter η b₀ 0 g (m + 1) ω = _; rw [adaGradNormIter_succ]
          change x m ω - _ = _; rw [hgm, smul_eq_mul]; ring
        have hbd : |x (m + 1) ω| ≤ d₀ := by
          rw [hx_m1, abs_mul, abs_of_nonneg (by linarith [(hstep_le_half m).2])]
          exact (mul_le_mul (by linarith [(hstep_le_half m).1]) ihm.1 (abs_nonneg _)
            zero_le_one).trans_eq (one_mul d₀)
        refine ⟨hbd, fun hnp_m1 ↦ absurd ?_ hnp_m⟩
        have : noPulseBefore τ (m + 1) ω = true := hnp_m1
        exact (Bool.and_eq_true _ _ |>.mp this).1
  refine ⟨(hstable t).1, (hstable t).2, fun u hsn hut ↦ ?_⟩
  have hgt : g t ω = ℓ * x t ω := by
    change spikeOracle η b₀ ℓ M τ t ω = _
    rw [spikeOracle, ← (spikeState_eq η b₀ ℓ M τ t ω).1, spikeNoise_eq_zero_of_lt τ hut hsn,
      add_zero]
  have hx_t1 : x (t + 1) ω = (1 - η * ℓ / adaGradNormAccum b₀ g (t + 1) ω) * x t ω := by
    change adaGradNormIter η b₀ 0 g (t + 1) ω = _; rw [adaGradNormIter_succ]
    change x t ω - _ = _; rw [hgt, smul_eq_mul]; ring
  change |x (t + 1) ω| = _; rw [hx_t1, abs_mul, abs_of_nonneg (by linarith [(hstep_le_half t).2])]

private lemma spikeOracle_abs_le {L b₀ η D : ℝ} (hL : 0 < L) (hb₀ : 0 < b₀) (hη : 0 < η)
    (hD : 0 < D) (τ : ℕ → ℕ) (t : ℕ) (ω : SpikeΩ) :
    |spikeOracle η b₀ (lastIterateCurvature L b₀ η) (lastIteratePulse b₀ η D) τ t ω| ≤
      lastIterateCurvature L b₀ η * lastIterateRadius D η + lastIteratePulse b₀ η D := by
  set ℓ := lastIterateCurvature L b₀ η; set d₀ := lastIterateRadius D η
  set M := lastIteratePulse b₀ η D
  have hℓ_pos := lastIterateCurvature_pos hL hb₀ hη; have hM_pos := lastIteratePulse_pos hb₀ hη hD
  rw [spikeOracle, ← (spikeState_eq η b₀ ℓ M τ t ω).1]
  calc |ℓ * adaGradNormIter η b₀ 0 (spikeOracle η b₀ ℓ M τ) t ω + spikeNoise M τ t ω|
      ≤ |ℓ * adaGradNormIter η b₀ 0 (spikeOracle η b₀ ℓ M τ) t ω| + |spikeNoise M τ t ω| :=
        abs_add_le _ _
    _ ≤ ℓ * d₀ + M := by
        rw [abs_mul, abs_of_pos hℓ_pos]
        exact add_le_add (mul_le_mul_of_nonneg_left
          (spike_trajectory_stability hL hb₀ hη hD τ t ω).1 hℓ_pos.le)
          (abs_spikeNoise_le hM_pos.le τ t ω)

private lemma spike_obj_sub_norm_le {L b₀ η D : ℝ} (hL : 0 < L) (hb₀ : 0 < b₀) (hη : 0 < η)
    (hD : 0 < D) (τ : ℕ → ℕ) (t : ℕ) (ω : SpikeΩ) :
    ‖lastIterateObj L b₀ η (adaGradNormIter η b₀ 0
      (spikeOracle η b₀ (lastIterateCurvature L b₀ η) (lastIteratePulse b₀ η D) τ) t ω) -
      lastIterateObj L b₀ η 0‖ ≤ (lastIterateCurvature L b₀ η / 2) * lastIterateRadius D η ^ 2 := by
  have hℓ_pos := lastIterateCurvature_pos hL hb₀ hη
  have hxb := (spike_trajectory_stability hL hb₀ hη hD τ t ω).1
  have hnn : 0 ≤ lastIterateObj L b₀ η (adaGradNormIter η b₀ 0
      (spikeOracle η b₀ (lastIterateCurvature L b₀ η) (lastIteratePulse b₀ η D) τ) t ω) -
      lastIterateObj L b₀ η 0 := by
    simp only [lastIterateObj_def, zero_pow two_ne_zero, mul_zero, sub_zero]; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  simp only [lastIterateObj_def, zero_pow two_ne_zero, mul_zero, sub_zero]
  have hsq : adaGradNormIter η b₀ 0
      (spikeOracle η b₀ (lastIterateCurvature L b₀ η) (lastIteratePulse b₀ η D) τ) t ω ^ 2 ≤
      lastIterateRadius D η ^ 2 := by
    rw [← sq_abs _]; exact pow_le_pow_left₀ (abs_nonneg _) hxb 2
  exact mul_le_mul_of_nonneg_left hsq (by positivity)

private lemma spike_condExp_subgaussian {L σ b₀ η D : ℝ} (_hL : 0 < L) (hσ : 0 < σ)
    (hb₀ : 0 < b₀) (hη : 0 < η) (hD : 0 < D) {τ : ℕ → ℕ} (hτ : StrictMono τ) (t : ℕ) :
    let ℓ := lastIterateCurvature L b₀ η; let M := lastIteratePulse b₀ η D
    let P := spikeProb σ b₀ η D τ; let g := spikeOracle η b₀ ℓ M τ
    let x := adaGradNormIter η b₀ 0 g; let gradF := lastIterateGrad L b₀ η
    let ℱ := oracleFiltration g (measurable_spikeOracle η b₀ ℓ M τ)
    Integrable (fun ω ↦ Real.exp (‖g t ω - gradF (x t ω)‖ ^ 2 / σ ^ 2)) P ∧
      P[fun ω ↦ Real.exp (‖g t ω - gradF (x t ω)‖ ^ 2 / σ ^ 2) | ℱ t] ≤ᵐ[P] fun _ ↦ Real.exp 1 := by
  set ℓ := lastIterateCurvature L b₀ η; set M := lastIteratePulse b₀ η D
  set q := lastIterateProbConst σ b₀ η D
  have hν := isProbabilityMeasure_spikeCoordLaw hσ hb₀ hη hD hτ
  have hP := isProbabilityMeasure_spikeProb hσ hb₀ hη hD hτ
  let P := spikeProb σ b₀ η D τ; let g := spikeOracle η b₀ ℓ M τ
  let x := adaGradNormIter η b₀ 0 g; let gradF := lastIterateGrad L b₀ η
  let ℱ := oracleFiltration g (measurable_spikeOracle η b₀ ℓ M τ)
  have hM_pos := lastIteratePulse_pos hb₀ hη hD; have hq0 := lastIterateProbConst_pos hσ hb₀ hη hD
  have hp0 : ∀ s, 0 ≤ schedProb τ q s := fun s ↦ schedProb_nonneg hq0.le s
  have hp1 : ∀ s, schedProb τ q s ≤ 1 := fun s ↦
    (schedProb_le hτ hq0.le (lastIterateProbConst_le_quarter σ b₀ η D) s).trans (by norm_num)
  have hξ_eq : ∀ ω, g t ω - gradF (x t ω) = spikeNoise M τ t ω := fun ω ↦ by
    dsimp only [g, gradF]; rw [spikeOracle, ← (spikeState_eq η b₀ ℓ M τ t ω).1, lastIterateGrad_def]
    ring
  have hexp_int : Integrable (fun ω ↦ Real.exp (‖g t ω - gradF (x t ω)‖ ^ 2 / σ ^ 2)) P := by
    have hg_m : Measurable (fun ω ↦ g t ω - gradF (x t ω)) := by
      rw [show (fun ω ↦ g t ω - gradF (x t ω)) = spikeNoise M τ t from funext hξ_eq]
      exact (measurable_spikeNoise M τ t).mono (coordFiltration.le (t + 1)) le_rfl
    have hmeas := Real.continuous_exp.measurable.comp
      (((continuous_norm.measurable.comp hg_m).pow_const 2).div_const (σ ^ 2))
    refine (integrable_const (Real.exp (M ^ 2 / σ ^ 2))).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (sq_nonneg σ))
    rw [Real.norm_eq_abs, sq_abs, ← sq_abs (g t ω - gradF (x t ω)), hξ_eq ω]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_spikeNoise_le hM_pos.le τ t ω) 2
  refine ⟨hexp_int, ?_⟩
  let ind : SpikeΩ → ℝ := fun ω ↦ if isActiveStep τ t ω = true then 1 else 0
  have hind_sm := stronglyMeasurable_ite_active (τ := τ) t 1
  have hind_bdd : ∀ ω, |ind ω| ≤ 1 := fun ω ↦ by dsimp only [ind]; split_ifs <;> norm_num
  let hval : Fin 3 → ℝ := fun a ↦ Real.exp (M ^ 2 * pulseSign a ^ 2 / σ ^ 2)
  have hsplit_exp : (fun ω ↦ Real.exp (‖g t ω - gradF (x t ω)‖ ^ 2 / σ ^ 2)) =
      (fun ω ↦ ind ω * hval (ω t)) + fun ω ↦ 1 - ind ω := by
    ext ω; rw [Pi.add_apply, Real.norm_eq_abs, sq_abs, hξ_eq ω, spikeNoise]
    dsimp only [ind, hval]; split_ifs <;> [rw [mul_pow, one_mul, sub_self, add_zero]; simp]
  have hprod1_int : Integrable (fun ω ↦ ind ω * hval (ω t)) P := by
    have hval_m : Measurable (fun ω : SpikeΩ ↦ hval (ω t)) :=
      (Measurable.of_discrete (f := hval)).comp (measurable_pi_apply t)
    refine (integrable_const (Real.exp (M ^ 2 / σ ^ 2))).mono'
      ((hind_sm.mono (coordFiltration.le t)).aestronglyMeasurable.mul hval_m.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |hval (ω t)| ≤ Real.exp (M ^ 2 / σ ^ 2) := by
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (sq_nonneg σ))
      have hps2 : pulseSign (ω t) ^ 2 ≤ 1 := by
        rw [← sq_abs (pulseSign (ω t))]
        exact (pow_le_pow_left₀ (abs_nonneg _) (abs_pulseSign_le_one _) 2).trans_eq (one_pow 2)
      nlinarith [sq_nonneg M]
    exact (mul_le_mul (hind_bdd ω) h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hrem_sm : StronglyMeasurable[coordFiltration t] (fun ω ↦ 1 - ind ω) :=
    stronglyMeasurable_const.sub hind_sm
  have hrem_int : Integrable (fun ω ↦ 1 - ind ω) P :=
    (integrable_const 2).mono' ((hrem_sm.mono (coordFiltration.le t)).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        have hb := abs_le.mp (hind_bdd ω); rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith)
  have hrem_ce := condExp_of_stronglyMeasurable (coordFiltration.le t) hrem_sm hrem_int
  have hcond1 := condExp_mul_eval_coordFiltration (ν := spikeCoordLaw σ b₀ η D τ) t
    hind_sm hind_bdd hval
  rw [← spikeProb_def] at hcond1
  have hint_val_le : isScheduledTime τ t = true →
      ∫ a : Fin 3, hval a ∂(spikeCoordLaw σ b₀ η D τ t) ≤ Real.exp 1 := fun hsched ↦ by
    rw [spikeCoordLaw_def, integral_coordMeasure (hp0 t) (hp1 t)]
    have h0 : hval 0 = 1 := by simp [hval]
    have h1 : hval 1 = Real.exp (M ^ 2 / σ ^ 2) := by simp [hval]
    have h2 : hval 2 = Real.exp (M ^ 2 / σ ^ 2) := by simp [hval]
    rw [h0, h1, h2, show (1 - schedProb τ q t) * 1 +
        schedProb τ q t / 2 * Real.exp (M ^ 2 / σ ^ 2) +
        schedProb τ q t / 2 * Real.exp (M ^ 2 / σ ^ 2) =
        1 + schedProb τ q t * (Real.exp (M ^ 2 / σ ^ 2) - 1) by ring]
    rcases (isScheduledTime_eq_true_iff hτ t).mp hsched with ⟨n, rfl⟩
    rw [schedProb_eq_at_schedule hτ]
    have hden : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ n by positivity]
      nlinarith
    have hqn := div_le_self hq0.le hden
    have hexp_gt1 : 1 < Real.exp (M ^ 2 / σ ^ 2) := Real.one_lt_exp_iff.mpr (by positivity)
    have hqm := lastIterateProbConst_le_mgf σ b₀ η D
    calc 1 + q / ((n : ℝ) + 1) ^ 2 * (Real.exp (M ^ 2 / σ ^ 2) - 1)
        ≤ 1 + q * (Real.exp (M ^ 2 / σ ^ 2) - 1) := by gcongr
      _ ≤ 1 + ((Real.exp 1 - 1) / (Real.exp (M ^ 2 / σ ^ 2) - 1)) *
            (Real.exp (M ^ 2 / σ ^ 2) - 1) := by gcongr
      _ = Real.exp 1 := by rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hexp_gt1.ne')]; ring
  have hcoord_le : P[fun ω ↦ Real.exp (‖g t ω - gradF (x t ω)‖ ^ 2 / σ ^ 2) |
      coordFiltration t] ≤ᵐ[P] fun _ ↦ Real.exp 1 := by
    have hadd := condExp_add hprod1_int hrem_int (coordFiltration t)
    rw [← hsplit_exp] at hadd
    filter_upwards [hadd, hcond1] with ω ha hc
    rw [Pi.add_apply, hrem_ce] at ha; rw [ha, hc]
    change ind ω * ∫ a : Fin 3, hval a ∂(spikeCoordLaw σ b₀ η D τ t) + (1 - ind ω) ≤ Real.exp 1
    dsimp only [ind]; split_ifs with hact
    · rw [one_mul, sub_self, add_zero]; exact hint_val_le (Bool.and_eq_true _ _ |>.mp hact).2
    · rw [zero_mul, sub_zero, zero_add]; exact Real.one_le_exp zero_le_one
  have htower := condExp_condExp_of_le (μ := P) (oracleFiltration_le_coordFiltration η b₀ ℓ M τ t)
    (coordFiltration.le t) (f := fun ω ↦ Real.exp (‖g t ω - gradF (x t ω)‖ ^ 2 / σ ^ 2))
  have hmono := condExp_mono (m := ℱ t) (integrable_condExp (μ := P) (m := coordFiltration t))
    (integrable_const (Real.exp 1)) hcoord_le
  rw [condExp_const (ℱ.le t) (Real.exp 1)] at hmono
  filter_upwards [htower, hmono] with ω ht hm
  change P[fun ω' ↦ Real.exp (‖g t ω' - gradF (x t ω')‖ ^ 2 / σ ^ 2) | ℱ t] ω ≤ Real.exp 1
  rw [← ht]; exact hm

private lemma spike_unbiased_and_subgaussian {L σ b₀ η D : ℝ} (hL : 0 < L) (hσ : 0 < σ)
    (hb₀ : 0 < b₀) (hη : 0 < η) (hD : 0 < D) {τ : ℕ → ℕ} (hτ : StrictMono τ) :
    let ℓ := lastIterateCurvature L b₀ η; let d₀ := lastIterateRadius D η
    let M := lastIteratePulse b₀ η D; let P := spikeProb σ b₀ η D τ
    let g := spikeOracle η b₀ ℓ M τ; let x := adaGradNormIter η b₀ 0 g
    let gradF := lastIterateGrad L b₀ η
    let ℱ := oracleFiltration g (measurable_spikeOracle η b₀ ℓ M τ)
    IsProbabilityMeasure P ∧ IsUnbiasedOracle P ℱ gradF x g ∧
      IsSubGaussianNoise P ℱ σ gradF x g ∧
      (∀ t ω, |g t ω - gradF (x t ω)| ≤ M) ∧ (∀ t ω, |g t ω| ≤ ℓ * d₀ + M) := by
  set ℓ := lastIterateCurvature L b₀ η; set d₀ := lastIterateRadius D η
  set M := lastIteratePulse b₀ η D; set q := lastIterateProbConst σ b₀ η D
  have hν := isProbabilityMeasure_spikeCoordLaw hσ hb₀ hη hD hτ
  have hP := isProbabilityMeasure_spikeProb hσ hb₀ hη hD hτ
  let P := spikeProb σ b₀ η D τ; let g := spikeOracle η b₀ ℓ M τ
  let x := adaGradNormIter η b₀ 0 g; let gradF := lastIterateGrad L b₀ η
  have hg := measurable_spikeOracle η b₀ ℓ M τ; let ℱ := oracleFiltration g hg
  have hℓ_pos := lastIterateCurvature_pos hL hb₀ hη
  have hM_pos := lastIteratePulse_pos hb₀ hη hD; have hq0 := lastIterateProbConst_pos hσ hb₀ hη hD
  have hp0 : ∀ t, 0 ≤ schedProb τ q t := fun t ↦ schedProb_nonneg hq0.le t
  have hp1 : ∀ t, schedProb τ q t ≤ 1 := fun t ↦
    (schedProb_le hτ hq0.le (lastIterateProbConst_le_quarter σ b₀ η D) t).trans (by norm_num)
  have hξ_eq : ∀ t ω, g t ω - gradF (x t ω) = spikeNoise M τ t ω := fun t ω ↦ by
    dsimp only [g, gradF]; rw [spikeOracle, ← (spikeState_eq η b₀ ℓ M τ t ω).1, lastIterateGrad_def]
    ring
  have hξ_bdd : ∀ t ω, |g t ω - gradF (x t ω)| ≤ M := fun t ω ↦ by
    rw [hξ_eq t ω]; exact abs_spikeNoise_le hM_pos.le τ t ω
  have hx_bdd : ∀ t ω, |x t ω| ≤ d₀ := fun t ω ↦
    (spike_trajectory_stability hL hb₀ hη hD τ t ω).1
  have hg_bdd := spikeOracle_abs_le hL hb₀ hη hD τ
  have hg_int : ∀ t, Integrable (g t) P := fun t ↦
    (integrable_const (ℓ * d₀ + M)).mono' (hg t).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (hg_bdd t ω))
  have hgrad_sm : ∀ t, StronglyMeasurable[ℱ t] (fun ω ↦ gradF (x t ω)) := fun t ↦ by
    rw [show (fun ω ↦ gradF (x t ω)) = fun ω ↦ ℓ * x t ω by
      ext ω; simp only [gradF, lastIterateGrad_def, ℓ]]
    exact (continuous_const.mul continuous_id).comp_stronglyMeasurable
      (stronglyMeasurable_adaGradNormIter (fun s ↦ stronglyMeasurable_oracleFiltration g hg s) t)
  have hgrad_int : ∀ t, Integrable (fun ω ↦ gradF (x t ω)) P := fun t ↦
    (integrable_const (ℓ * d₀)).mono' ((hgrad_sm t).mono (ℱ.le t)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; simp only [gradF, lastIterateGrad_def, abs_mul]
        rw [abs_of_pos hℓ_pos]; exact mul_le_mul_of_nonneg_left (hx_bdd t ω) hℓ_pos.le)
  have hξ_int : ∀ t, Integrable (spikeNoise M τ t) P := fun t ↦ by
    rw [show spikeNoise M τ t = fun ω ↦ g t ω - gradF (x t ω) from funext fun ω ↦ (hξ_eq t ω).symm]
    exact (hg_int t).sub (hgrad_int t)
  have hunb_eq : ∀ t, P[g t | ℱ t] =ᵐ[P] fun ω ↦ gradF (x t ω) := fun t ↦ by
    let amp : SpikeΩ → ℝ := fun ω ↦ if isActiveStep τ t ω = true then M else 0
    have hamp_bdd : ∀ ω, |amp ω| ≤ M := fun ω ↦ by
      dsimp only [amp]; split_ifs <;> [exact (abs_of_pos hM_pos).le; simpa using hM_pos.le]
    have hcond_coord := condExp_mul_eval_coordFiltration (ν := spikeCoordLaw σ b₀ η D τ) t
      (stronglyMeasurable_ite_active (τ := τ) t M) hamp_bdd pulseSign
    have hint_sign : ∫ a : Fin 3, pulseSign a ∂(spikeCoordLaw σ b₀ η D τ t) = 0 := by
      rw [spikeCoordLaw_def, integral_coordMeasure (hp0 t) (hp1 t)]; simp
    rw [show (fun ω ↦ amp ω * pulseSign (ω t)) = spikeNoise M τ t from
      funext fun ω ↦ (spikeNoise_eq_mul M τ t ω).symm, ← spikeProb_def] at hcond_coord
    have hξ_coord0 : P[spikeNoise M τ t | coordFiltration t] =ᵐ[P] 0 := by
      filter_upwards [hcond_coord] with ω hω; rw [hω, hint_sign, mul_zero, Pi.zero_apply]
    have hξ_ℱ0 : P[spikeNoise M τ t | ℱ t] =ᵐ[P] 0 := by
      have hc := condExp_congr_ae (m := ℱ t) hξ_coord0; rw [condExp_zero] at hc
      exact (condExp_condExp_of_le (oracleFiltration_le_coordFiltration η b₀ ℓ M τ t)
        (coordFiltration.le t) (f := spikeNoise M τ t)).symm.trans hc
    have hsplit : g t = (fun ω ↦ gradF (x t ω)) + spikeNoise M τ t :=
      funext fun ω ↦ by rw [Pi.add_apply]; linarith [hξ_eq t ω]
    have hadd := condExp_add (hgrad_int t) (hξ_int t) (ℱ t)
    rw [← hsplit] at hadd
    filter_upwards [hadd, hξ_ℱ0] with ω ha hz
    simp only [Pi.add_apply, Pi.zero_apply] at ha hz
    rw [ha, condExp_of_stronglyMeasurable (ℱ.le t) (hgrad_sm t) (hgrad_int t), hz, add_zero]
  exact ⟨hP, ⟨hg_int, hgrad_int, hunb_eq⟩,
    ⟨hσ, fun t ↦ (spike_condExp_subgaussian hL hσ hb₀ hη hD hτ t).1,
      fun t ↦ (spike_condExp_subgaussian hL hσ hb₀ hη hD hτ t).2⟩,
    hξ_bdd, hg_bdd⟩

private lemma spike_expected_lower_bound {L σ b₀ η D : ℝ} (hL : 0 < L) (hσ : 0 < σ)
    (hb₀ : 0 < b₀) (hη : 0 < η) (hD : 0 < D) {τ : ℕ → ℕ} (hτ : StrictMono τ) (n : ℕ) :
    lastIterateDoubleLogConst L σ b₀ η D / ((n : ℝ) + 1) ^ 2 ≤
      ∫ ω, lastIterateObj L b₀ η (adaGradNormIter η b₀ 0
        (spikeOracle η b₀ (lastIterateCurvature L b₀ η) (lastIteratePulse b₀ η D) τ)
        (τ n + 1) ω) - lastIterateObj L b₀ η 0 ∂(spikeProb σ b₀ η D τ) := by
  set ℓ := lastIterateCurvature L b₀ η; set d₀ := lastIterateRadius D η
  set M := lastIteratePulse b₀ η D; set q := lastIterateProbConst σ b₀ η D
  have hν := isProbabilityMeasure_spikeCoordLaw hσ hb₀ hη hD hτ
  have hP := isProbabilityMeasure_spikeProb hσ hb₀ hη hD hτ
  let P := spikeProb σ b₀ η D τ; let g := spikeOracle η b₀ ℓ M τ
  let x := adaGradNormIter η b₀ 0 g; let f := lastIterateObj L b₀ η
  have hℓ_pos := lastIterateCurvature_pos hL hb₀ hη; have hd_pos := lastIterateRadius_pos hD hη
  have hq0 := lastIterateProbConst_pos hσ hb₀ hη hD
  have hq1 := lastIterateProbConst_le_quarter σ b₀ η D
  let S : Finset ℕ := (Finset.range (n + 1)).image τ
  let tSet : ℕ → Set (Fin 3) := fun t ↦ if t = τ n then ({0} : Set (Fin 3))ᶜ else {0}
  let A : Set SpikeΩ := (S : Set ℕ).pi tSet
  have hA_meas : MeasurableSet A :=
    MeasurableSet.pi (Finset.countable_toSet S) fun _ _ ↦ by dsimp only [tSet]; split_ifs <;> simp
  have hA_mem : ∀ ω, ω ∈ A ↔ ω (τ n) ≠ 0 ∧ ∀ j < n, ω (τ j) = 0 := fun ω ↦ by
    simp only [A, Set.mem_pi, Finset.mem_coe, S, Finset.mem_image, Finset.mem_range,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, tSet]
    refine ⟨fun h ↦ ⟨by simpa using h n (Nat.lt_succ_self n), fun j hj ↦ ?_⟩,
      fun ⟨hn, hj_all⟩ j hj ↦ ?_⟩
    · simpa [hτ.injective.ne hj.ne] using h j (Nat.lt_succ_of_lt hj)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · simpa [hτ.injective.ne hlt.ne] using hj_all j hlt
      · simpa using hn
  have hPA : P A = ENNReal.ofReal (q / ((n : ℝ) + 1) ^ 2) *
      ∏ j ∈ Finset.range n, ENNReal.ofReal (1 - q / ((j : ℝ) + 1) ^ 2) := by
    dsimp only [P]; rw [spikeProb_def, Measure.infinitePi_pi (spikeCoordLaw σ b₀ η D τ)
      (fun _ _ ↦ by dsimp only [tSet]; split_ifs <;> simp),
      Finset.prod_image (fun j _ k _ hjk ↦ hτ.injective hjk), Finset.prod_range_succ, mul_comm]
    congr 1
    · rw [show tSet (τ n) = ({0} : Set (Fin 3))ᶜ by simp [tSet], spikeCoordLaw_def,
        coordMeasure_apply_ne_zero (schedProb_nonneg hq0.le _), schedProb_eq_at_schedule hτ]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [show tSet (τ j) = {0} by simp [tSet, hτ.injective.ne (Finset.mem_range.mp hj).ne],
        spikeCoordLaw_def, coordMeasure_apply_zero, schedProb_eq_at_schedule hτ]
  have hPA_real : P.real A = (q / ((n : ℝ) + 1) ^ 2) *
      ∏ j ∈ Finset.range n, (1 - q / ((j : ℝ) + 1) ^ 2) := by
    rw [Measure.real, hPA, ENNReal.toReal_mul, ENNReal.toReal_prod,
      ENNReal.toReal_ofReal (by positivity)]
    congr 1; refine Finset.prod_congr rfl fun j _ ↦ ENNReal.toReal_ofReal (sub_nonneg.mpr ?_)
    have hden : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by
      have : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ j by positivity]
      nlinarith
    exact (div_le_self hq0.le hden).trans (hq1.trans (by norm_num))
  have hprod_ge : (1 / 2 : ℝ) ≤ ∏ j ∈ Finset.range n, (1 - q / ((j : ℝ) + 1) ^ 2) := by
    have ha0 : ∀ j : ℕ, 0 ≤ q / ((j : ℝ) + 1) ^ 2 := fun j ↦ by positivity
    have ha1 : ∀ j : ℕ, q / ((j : ℝ) + 1) ^ 2 ≤ 1 := fun j ↦ by
      have hden : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by
        have : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ j by positivity]
        nlinarith
      exact (div_le_self hq0.le hden).trans (hq1.trans (by norm_num))
    have hsum_le : ∑ j ∈ Finset.range n, q / ((j : ℝ) + 1) ^ 2 ≤ 1 / 2 := by
      rw [show ∑ j ∈ Finset.range n, q / ((j : ℝ) + 1) ^ 2 =
          q * ∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 1) ^ 2 from by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring]
      nlinarith [sum_inv_sq_succ_lt_two n]
    linarith [one_sub_sum_le_prod (fun j ↦ q / ((j : ℝ) + 1) ^ 2) ha0 ha1 (Finset.range n)]
  have hPA_ge : q / (2 * ((n : ℝ) + 1) ^ 2) ≤ P.real A := by
    rw [hPA_real]
    have hmul := mul_le_mul_of_nonneg_left hprod_ge (by positivity : 0 ≤ q / ((n : ℝ) + 1) ^ 2)
    have hrw : q / ((n : ℝ) + 1) ^ 2 * (1 / 2) = q / (2 * ((n : ℝ) + 1) ^ 2) := by field_simp
    rwa [hrw] at hmul
  have hval_on_A : ∀ ω ∈ A, f (x (τ n + 1) ω) - f 0 = (ℓ / 2) * d₀ ^ 2 := fun ω hω ↦ by
    obtain ⟨hω_ne, hj_all⟩ := (hA_mem ω).mp hω
    have hnp : noPulseBefore τ (τ n) ω = true := by
      rw [noPulseBefore_eq_true_iff]; intro s hs hsched
      rcases (isScheduledTime_eq_true_iff hτ s).mp hsched with ⟨j, rfl⟩
      exact hj_all j (hτ.lt_iff_lt.mp hs)
    obtain ⟨hx0, hb0⟩ := (spike_trajectory_stability hL hb₀ hη hD τ (τ n) ω).2.1 hnp
    change x (τ n) ω = 0 at hx0
    have hsched := (isScheduledTime_eq_true_iff hτ (τ n)).mpr ⟨n, rfl⟩
    have hgn : g (τ n) ω = M * pulseSign (ω (τ n)) := by
      change spikeOracle η b₀ ℓ M τ (τ n) ω = _
      rw [spikeOracle, ← (spikeState_eq η b₀ ℓ M τ (τ n) ω).1]
      change ℓ * x (τ n) ω + spikeNoise M τ (τ n) ω = _
      rw [hx0, mul_zero, zero_add]; simp [spikeNoise, isActiveStep, hnp, hsched]
    have hsq1 := pulseSign_sq_eq_one_of_ne_zero hω_ne
    have hbn1 : adaGradNormAccumSq b₀ g (τ n + 1) ω = b₀ ^ 2 + M ^ 2 := by
      rw [adaGradNormAccumSq_succ, hb0, hgn, Real.norm_eq_abs, sq_abs, mul_pow, hsq1, mul_one]
    have hx_next : x (τ n + 1) ω =
        -(η / Real.sqrt (b₀ ^ 2 + M ^ 2)) * (M * pulseSign (ω (τ n))) := by
      change adaGradNormIter η b₀ 0 g (τ n + 1) ω = _; rw [adaGradNormIter_succ]
      change x (τ n) ω - _ = _; rw [hx0, adaGradNormAccum_def, hbn1, hgn, smul_eq_mul, zero_sub]
      ring
    have hx_sq : x (τ n + 1) ω ^ 2 = d₀ ^ 2 := by
      rw [hx_next, mul_pow, neg_sq, mul_pow, hsq1, mul_one, ← mul_pow, div_mul_eq_mul_div,
        pulse_step_displacement hb₀ hη hD]
    change lastIterateObj L b₀ η (x (τ n + 1) ω) - lastIterateObj L b₀ η 0 = ℓ / 2 * d₀ ^ 2
    simp only [lastIterateObj_def, zero_pow two_ne_zero, mul_zero, sub_zero, hx_sq]; rfl
  have hf_meas : Measurable (fun ω ↦ f (x (τ n + 1) ω) - f 0) := by
    rw [show (fun ω ↦ f (x (τ n + 1) ω) - f 0) =
      fun ω ↦ (ℓ / 2) * (x (τ n + 1) ω) ^ 2 - (ℓ / 2) * 0 ^ 2 by
        ext ω; simp only [f, lastIterateObj_def, ℓ]]
    exact ((continuous_const.mul (continuous_pow 2)).sub continuous_const).measurable.comp
      (measurable_spikeIter η b₀ ℓ M τ (τ n + 1))
  have hf_int : Integrable (fun ω ↦ f (x (τ n + 1) ω) - f 0) P :=
    (integrable_const _).mono' hf_meas.aestronglyMeasurable
      (ae_of_all _ (spike_obj_sub_norm_le hL hb₀ hη hD τ (τ n + 1)))
  have hset_le := setIntegral_le_integral (s := A) hf_int (ae_of_all _ fun ω ↦ by
    change 0 ≤ lastIterateObj L b₀ η (x (τ n + 1) ω) - lastIterateObj L b₀ η 0
    simp only [lastIterateObj_def, zero_pow two_ne_zero, mul_zero, sub_zero]; positivity)
  have hset_eq : ∫ ω in A, (f (x (τ n + 1) ω) - f 0) ∂P = ((ℓ / 2) * d₀ ^ 2) * P.real A := by
    rw [setIntegral_congr_fun hA_meas hval_on_A, setIntegral_const, smul_eq_mul, mul_comm]
  have hmul_le := mul_le_mul_of_nonneg_left hPA_ge (by positivity : 0 ≤ (ℓ / 2) * d₀ ^ 2)
  have hconst_eq : ((ℓ / 2) * d₀ ^ 2) * (q / (2 * ((n : ℝ) + 1) ^ 2)) =
      lastIterateDoubleLogConst L σ b₀ η D / ((n : ℝ) + 1) ^ 2 := by
    rw [lastIterateDoubleLogConst_def]; dsimp only [ℓ, d₀, q]; field_simp; ring
  change lastIterateDoubleLogConst L σ b₀ η D / ((n : ℝ) + 1) ^ 2 ≤
    ∫ ω, f (x (τ n + 1) ω) - f 0 ∂P
  linarith

private lemma spike_pointwise_tendsto_zero {L b₀ η D : ℝ} (hL : 0 < L) (hb₀ : 0 < b₀)
    (hη : 0 < η) (hD : 0 < D) (τ : ℕ → ℕ) (ω : SpikeΩ) :
    Tendsto (fun t ↦ adaGradNormIter η b₀ 0
      (spikeOracle η b₀ (lastIterateCurvature L b₀ η) (lastIteratePulse b₀ η D) τ) t ω)
      atTop (𝓝 0) := by
  set ℓ := lastIterateCurvature L b₀ η; set d₀ := lastIterateRadius D η
  set M := lastIteratePulse b₀ η D; set g := spikeOracle η b₀ ℓ M τ
  set x := adaGradNormIter η b₀ 0 g
  have hℓ_pos := lastIterateCurvature_pos hL hb₀ hη
  have hd_pos := lastIterateRadius_pos hD hη; have hM_pos := lastIteratePulse_pos hb₀ hη hD
  by_cases hany : ∃ u, spikeNoise M τ u ω ≠ 0
  · rcases hany with ⟨u, hu⟩
    let C1 : ℝ := Real.sqrt (b₀ ^ 2 + (ℓ * d₀ + M) ^ 2)
    have hC1_pos : 0 < C1 := Real.sqrt_pos.mpr (by positivity)
    have hacc_le : ∀ t : ℕ, adaGradNormAccum b₀ g (t + 1) ω ≤ C1 * ((t : ℝ) + 2) := fun t ↦ by
      rw [adaGradNormAccum_def, adaGradNormAccumSq_def]
      have hterm : ∀ s ∈ Finset.range (t + 1), ‖g s ω‖ ^ 2 ≤ (ℓ * d₀ + M) ^ 2 := fun s _ ↦ by
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (spikeOracle_abs_le hL hb₀ hη hD τ s ω) 2
      have hsum_le : ∑ s ∈ Finset.range (t + 1), ‖g s ω‖ ^ 2 ≤ ((t : ℝ) + 1) * (ℓ * d₀ + M) ^ 2 :=
        (Finset.sum_le_sum hterm).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl)
      have hsq : b₀ ^ 2 + ∑ s ∈ Finset.range (t + 1), ‖g s ω‖ ^ 2 ≤ (C1 * ((t : ℝ) + 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have ht2 : (1 : ℝ) ≤ ((t : ℝ) + 2) ^ 2 := by
          have : (1 : ℝ) ≤ (t : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ t by positivity]
          nlinarith
        have ht12 : (t : ℝ) + 1 ≤ ((t : ℝ) + 2) ^ 2 := by
          have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
          nlinarith
        nlinarith [sq_nonneg b₀, sq_nonneg (ℓ * d₀ + M)]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    let α : ℝ := η * ℓ / C1; have hα_pos : 0 < α := by positivity
    have hstep_exp : ∀ t, u < t → |x (t + 1) ω| ≤ Real.exp (-α / ((t : ℝ) + 2)) * |x t ω| :=
      fun t hut ↦ by
        have heq := (spike_trajectory_stability hL hb₀ hη hD τ t ω).2.2 u hu hut
        have hacc_pos := adaGradNormAccum_pos hb₀ g (t + 1) ω
        have hmul_eq : α / ((t : ℝ) + 2) = η * ℓ / (C1 * ((t : ℝ) + 2)) := by
          dsimp only [α]; field_simp [hC1_pos.ne', show (t : ℝ) + 2 ≠ 0 by positivity]
        have hlb : α / ((t : ℝ) + 2) ≤ η * ℓ / adaGradNormAccum b₀ g (t + 1) ω := by
          rw [hmul_eq]; exact div_le_div_of_nonneg_left (by positivity) hacc_pos (hacc_le t)
        have h2 : 1 - α / ((t : ℝ) + 2) ≤ Real.exp (-α / ((t : ℝ) + 2)) := by
          rw [neg_div]; linarith [Real.add_one_le_exp (-(α / ((t : ℝ) + 2)))]
        rw [heq]; exact mul_le_mul_of_nonneg_right (le_trans (by linarith) h2) (abs_nonneg _)
    let t₀ : ℕ := u + 1
    have hdecay : ∀ k : ℕ, |x (t₀ + k) ω| ≤
        d₀ * Real.exp (-α * ∑ j ∈ Finset.Ico t₀ (t₀ + k), (1 : ℝ) / ((j : ℝ) + 2)) := fun k ↦ by
      induction k with
      | zero => simpa using (spike_trajectory_stability hL hb₀ hη hD τ t₀ ω).1
      | succ m ih =>
        have hsum_step :
            (∑ j ∈ Finset.Ico t₀ (t₀ + (m + 1)), (1 : ℝ) / ((j : ℝ) + 2)) =
              (∑ j ∈ Finset.Ico t₀ (t₀ + m), (1 : ℝ) / ((j : ℝ) + 2)) +
                1 / (((t₀ + m : ℕ) : ℝ) + 2) := by
          rw [show t₀ + (m + 1) = (t₀ + m) + 1 by omega,
            Finset.sum_Ico_succ_top (Nat.le_add_right t₀ m)]
        have hprod : Real.exp (-α / (((t₀ + m : ℕ) : ℝ) + 2)) *
            (d₀ * Real.exp (-α * ∑ j ∈ Finset.Ico t₀ (t₀ + m), (1 : ℝ) / ((j : ℝ) + 2))) =
            d₀ * Real.exp (-α * ∑ j ∈ Finset.Ico t₀ (t₀ + (m + 1)),
              (1 : ℝ) / ((j : ℝ) + 2)) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; rw [hsum_step]; ring
        rw [show t₀ + (m + 1) = (t₀ + m) + 1 by omega]
        calc |x ((t₀ + m) + 1) ω|
            ≤ Real.exp (-α / (((t₀ + m : ℕ) : ℝ) + 2)) * |x (t₀ + m) ω| :=
              hstep_exp (t₀ + m) (by omega)
          _ ≤ Real.exp (-α / (((t₀ + m : ℕ) : ℝ) + 2)) *
                (d₀ * Real.exp (-α * ∑ j ∈ Finset.Ico t₀ (t₀ + m), (1 : ℝ) / ((j : ℝ) + 2))) :=
              mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
          _ = _ := hprod
    have hharm_shift : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Ico t₀ N, (1 : ℝ) / ((j : ℝ) + 2))
        atTop atTop := by
      have htail : ∀ N : ℕ, t₀ + 1 ≤ N →
          ∑ j ∈ Finset.Ico t₀ N, (1 : ℝ) / ((j : ℝ) + 2) =
            (∑ j ∈ Finset.range (N + 1), (1 : ℝ) / ((j : ℝ) + 1)) -
              ∑ j ∈ Finset.range (t₀ + 1), (1 : ℝ) / ((j : ℝ) + 1) := fun N hN ↦ by
        have hsub : ∑ j ∈ Finset.Ico (t₀ + 1) (N + 1), (1 : ℝ) / ((j : ℝ) + 1) =
            (∑ j ∈ Finset.range (N + 1), (1 : ℝ) / ((j : ℝ) + 1)) -
              ∑ j ∈ Finset.range (t₀ + 1), (1 : ℝ) / ((j : ℝ) + 1) := by
          rw [← Finset.sum_range_add_sum_Ico (fun j ↦ (1 : ℝ) / ((j : ℝ) + 1))
            (by omega : t₀ + 1 ≤ N + 1), add_sub_cancel_left]
        rw [← hsub]
        refine Finset.sum_bij (fun j _ ↦ j + 1)
          (fun j hj ↦ by rw [Finset.mem_Ico] at hj ⊢; omega) (fun _ _ _ _ h ↦ by omega)
          (fun b hb ↦ by rw [Finset.mem_Ico] at hb; exact ⟨b - 1,
            Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩) (fun j _ ↦ by push_cast; ring)
      have htend : Tendsto (fun N : ℕ ↦
          (∑ j ∈ Finset.range (N + 1), (1 : ℝ) / ((j : ℝ) + 1)) +
            (-∑ j ∈ Finset.range (t₀ + 1), (1 : ℝ) / ((j : ℝ) + 1))) atTop atTop :=
        (Real.tendsto_sum_range_one_div_nat_succ_atTop.comp
          (tendsto_add_atTop_nat 1)).atTop_add tendsto_const_nhds
      exact htend.congr' (eventually_atTop.mpr ⟨t₀ + 1, fun N hN ↦
        ((htail N hN).trans (sub_eq_add_neg _ _)).symm⟩)
    have h_rhs0 : Tendsto (fun k : ℕ ↦
        d₀ * Real.exp (-α * ∑ j ∈ Finset.Ico t₀ (t₀ + k), (1 : ℝ) / ((j : ℝ) + 2)))
        atTop (𝓝 0) := by
      have hcomp : Tendsto (fun k ↦ ∑ j ∈ Finset.Ico t₀ (t₀ + k), (1 : ℝ) / ((j : ℝ) + 2))
          atTop atTop :=
        (hharm_shift.comp (tendsto_add_atTop_nat t₀)).congr fun k ↦ by
          dsimp [Function.comp_def]; rw [add_comm k t₀]
      have hexp0 := Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα_pos) hcomp)
      simpa using hexp0.const_mul d₀
    exact (tendsto_add_atTop_iff_nat t₀).mp (tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
        simpa [Real.norm_eq_abs, add_comm k t₀] using hdecay k) h_rhs0))
  · push Not at hany
    have hnp_all : ∀ t, noPulseBefore τ t ω = true := fun t ↦ by
      rw [noPulseBefore_eq_true_iff]; intro s _ hsched; by_contra hωs
      have hnp_s : noPulseBefore τ s ω = true := by
        rw [noPulseBefore_eq_true_iff]; intro u hus hsu; by_contra hωu
        have hfirst : ∃ m ≤ s, (isScheduledTime τ m = true ∧ ω m ≠ 0) := ⟨u, hus.le, hsu, hωu⟩
        classical
        let m₀ := Nat.find hfirst; have hm₀ := Nat.find_spec hfirst
        have hnp_m₀ : noPulseBefore τ m₀ ω = true := by
          rw [noPulseBefore_eq_true_iff]; intro v hvm hsv; by_contra hωv
          exact Nat.find_min hfirst hvm ⟨by omega, hsv, hωv⟩
        exact absurd (hany m₀) (spikeNoise_ne_zero hM_pos.ne' hnp_m₀ hm₀.2.1 hm₀.2.2)
      exact absurd (hany s) (spikeNoise_ne_zero hM_pos.ne' hnp_s hsched hωs)
    have hx0 : ∀ t, x t ω = 0 := fun t ↦
      ((spike_trajectory_stability hL hb₀ hη hD τ t ω).2.1 (hnp_all t)).1
    simp only [hx0]; exact tendsto_const_nhds

private lemma spike_expected_tendsto_zero {L σ b₀ η D : ℝ} (hL : 0 < L) (hσ : 0 < σ)
    (hb₀ : 0 < b₀) (hη : 0 < η) (hD : 0 < D) {τ : ℕ → ℕ} (hτ : StrictMono τ) :
    Tendsto (fun t ↦ ∫ ω, lastIterateObj L b₀ η (adaGradNormIter η b₀ 0
      (spikeOracle η b₀ (lastIterateCurvature L b₀ η) (lastIteratePulse b₀ η D) τ) t ω) -
      lastIterateObj L b₀ η 0 ∂(spikeProb σ b₀ η D τ)) atTop (𝓝 0) := by
  have hP := isProbabilityMeasure_spikeProb hσ hb₀ hη hD hτ
  let P := spikeProb σ b₀ η D τ
  let x := adaGradNormIter η b₀ 0
    (spikeOracle η b₀ (lastIterateCurvature L b₀ η) (lastIteratePulse b₀ η D) τ)
  let f := lastIterateObj L b₀ η
  let ℓ := lastIterateCurvature L b₀ η; let M := lastIteratePulse b₀ η D
  have hfn_eq : ∀ t, (fun ω ↦ f (x t ω) - f 0) =
      fun ω ↦ (ℓ / 2) * (x t ω) ^ 2 - (ℓ / 2) * 0 ^ 2 := fun t ↦ by
    ext ω; simp only [f, lastIterateObj_def, ℓ]
  have hmeas : ∀ t, AEStronglyMeasurable (fun ω ↦ f (x t ω) - f 0) P := fun t ↦ by
    rw [hfn_eq t]
    exact (((continuous_const.mul (continuous_pow 2)).sub continuous_const).measurable.comp
      (measurable_spikeIter η b₀ ℓ M τ t)).aestronglyMeasurable
  have hlim_pt : ∀ᵐ ω ∂P, Tendsto (fun t ↦ f (x t ω) - f 0) atTop (𝓝 0) :=
    ae_of_all _ fun ω ↦ by
      have hcont : Continuous (fun z : ℝ ↦
          (lastIterateCurvature L b₀ η / 2) * z ^ 2 - (lastIterateCurvature L b₀ η / 2) * 0 ^ 2) :=
        (continuous_const.mul (continuous_pow 2)).sub continuous_const
      have hsub0 :
          (lastIterateCurvature L b₀ η / 2) * (0 : ℝ) ^ 2 -
            (lastIterateCurvature L b₀ η / 2) * 0 ^ 2 = 0 := sub_self _
      simp_rw [f, lastIterateObj_def]
      simpa [hsub0, Function.comp_def] using
        (hcont.tendsto 0).comp (spike_pointwise_tendsto_zero hL hb₀ hη hD τ ω)
  simpa using tendsto_integral_of_dominated_convergence
    (fun _ : SpikeΩ ↦ (lastIterateCurvature L b₀ η / 2) * lastIterateRadius D η ^ 2)
    hmeas (integrable_const _) (fun t ↦ ae_of_all _ (spike_obj_sub_norm_le hL hb₀ hη hD τ t))
    hlim_pt

end ScheduleConstruction

/-! ### Lift from `ℝ` to `EuclideanSpace ℝ (Fin 1)` -/

section LiftFinOne

private def liftOracle {Ω : Type*} (g : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ g t ω

private lemma liftOracle_eq_smul {Ω : Type*} (g : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    liftOracle g t ω = g t ω • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext i; fin_cases i; simp [liftOracle]

private lemma measurable_liftOracle {Ω : Type*} [MeasurableSpace Ω] {g : ℕ → Ω → ℝ}
    (hg : ∀ t, Measurable (g t)) (t : ℕ) : Measurable (liftOracle g t) := by
  rw [show liftOracle g t = fun ω ↦ g t ω • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) from
    funext (liftOracle_eq_smul g t)]
  exact (hg t).smul_const _

private lemma oracleFiltration_liftOracle_eq {Ω : Type*} [MeasurableSpace Ω]
    (g : ℕ → Ω → ℝ) (hg : ∀ t, Measurable (g t)) (hg₁ : ∀ t, Measurable (liftOracle g t)) :
    oracleFiltration (liftOracle g) hg₁ = oracleFiltration g hg := by
  ext t s; cases t with
  | zero => rfl
  | succ k =>
    have hcomap : ∀ j, MeasurableSpace.comap (liftOracle g j) inferInstance =
        MeasurableSpace.comap (g j) inferInstance := fun j ↦ by
      refine le_antisymm ?_ ?_
      · rw [show liftOracle g j = fun ω ↦ g j ω • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) from
          funext (liftOracle_eq_smul g j)]
        exact ((comap_measurable (g j)).smul_const _).comap_le
      · rw [show g j = fun ω ↦ (liftOracle g j ω) 0 from funext fun _ ↦ rfl]
        exact ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp
          (comap_measurable (liftOracle g j))).comap_le
    have heq : (oracleFiltration (liftOracle g) hg₁) (k + 1) = (oracleFiltration g hg) (k + 1) := by
      simp only [oracleFiltration_succ, hcomap]
    rw [heq]

private lemma lift_properties {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {L σ b₀ η : ℝ} (hL : 0 < L) (hb₀ : 0 < b₀) (hη : 0 < η)
    {g : ℕ → Ω → ℝ} (hg : ∀ t, Measurable (g t))
    (hunb : IsUnbiasedOracle P (oracleFiltration g hg) (lastIterateGrad L b₀ η)
      (adaGradNormIter η b₀ 0 g) g)
    (hsg : IsSubGaussianNoise P (oracleFiltration g hg) σ (lastIterateGrad L b₀ η)
      (adaGradNormIter η b₀ 0 g) g) :
    let g₁ := liftOracle g; let ℱ₁ := oracleFiltration g₁ (measurable_liftOracle hg)
    let x := adaGradNormIter η b₀ (0 : ℝ) g
    let xNorm₁ := adaGradNormIter η b₀ (0 : EuclideanSpace ℝ (Fin 1)) g₁
    let xCoord₁ := adaGradCoordIter η (fun _ ↦ b₀) (0 : EuclideanSpace ℝ (Fin 1)) g₁
    (∀ t ω, xCoord₁ t ω = xNorm₁ t ω) ∧ (∀ t ω, xNorm₁ t ω 0 = x t ω) ∧
      (∀ t ω, lastIterateObjLift L b₀ η (xCoord₁ t ω) - lastIterateObjLift L b₀ η 0 =
        lastIterateObj L b₀ η (x t ω) - lastIterateObj L b₀ η 0) ∧
      (∀ t ω, ‖xCoord₁ t ω - 0‖ = |x t ω - 0|) ∧
      IsUnbiasedOracle P ℱ₁ (lastIterateGradLift L b₀ η) xNorm₁ g₁ ∧
      IsSubGaussianNoise P ℱ₁ σ (lastIterateGradLift L b₀ η) xNorm₁ g₁ ∧
      IsUnbiasedOracle P ℱ₁ (lastIterateGradLift L b₀ η) xCoord₁ g₁ ∧
      IsSubGaussianNoise P ℱ₁ σ (lastIterateGradLift L b₀ η) xCoord₁ g₁ := by
  let g₁ := liftOracle g; let hg₁ := measurable_liftOracle hg
  let ℱ := oracleFiltration g hg; let ℱ₁ := oracleFiltration g₁ hg₁
  let x := adaGradNormIter η b₀ (0 : ℝ) g
  let xNorm₁ := adaGradNormIter η b₀ (0 : EuclideanSpace ℝ (Fin 1)) g₁
  let xCoord₁ := adaGradCoordIter η (fun _ ↦ b₀) (0 : EuclideanSpace ℝ (Fin 1)) g₁
  have hℱ_eq : ℱ₁ = ℱ := oracleFiltration_liftOracle_eq g hg hg₁
  have hcoord_eq_norm := adaGradCoordIter_finOne_eq_adaGradNormIter η b₀ 0 g₁
  have hnorm_zero : ∀ t ω, xNorm₁ t ω 0 = x t ω := fun t ω ↦ by
    simpa [xNorm₁, x, g₁, liftOracle] using adaGradNormIter_finOne_eq_real η b₀ 0 g₁ t ω
  have hobj_eq : ∀ t ω, lastIterateObjLift L b₀ η (xCoord₁ t ω) - lastIterateObjLift L b₀ η 0 =
      lastIterateObj L b₀ η (x t ω) - lastIterateObj L b₀ η 0 := fun t ω ↦ by
    dsimp only [xCoord₁, xNorm₁]
    rw [hcoord_eq_norm t ω, lastIterateObjLift_def, lastIterateObjLift_def, hnorm_zero t ω,
      PiLp.zero_apply]
  have hdist_eq : ∀ t ω, ‖xCoord₁ t ω - 0‖ = |x t ω - 0| := fun t ω ↦ by
    dsimp only [xCoord₁, xNorm₁]
    rw [sub_zero, sub_zero, hcoord_eq_norm t ω, ← Real.sqrt_sq (norm_nonneg _),
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, hnorm_zero t ω, Real.norm_eq_abs,
      Real.sqrt_sq_eq_abs, abs_abs]
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; simp [e₀]
  have hg₁_eq : ∀ t ω, g₁ t ω = g t ω • e₀ := liftOracle_eq_smul g
  have hgrad₁_eq : ∀ t ω, lastIterateGradLift L b₀ η (xNorm₁ t ω) =
      lastIterateGrad L b₀ η (x t ω) • e₀ := fun t ω ↦ by
    ext i; fin_cases i; simp [lastIterateGradLift_def, hnorm_zero t ω, e₀]
  have hdiff_norm : ∀ t ω, ‖g₁ t ω - lastIterateGradLift L b₀ η (xNorm₁ t ω)‖ =
      ‖g t ω - lastIterateGrad L b₀ η (x t ω)‖ := fun t ω ↦ by
    rw [hg₁_eq t ω, hgrad₁_eq t ω, ← sub_smul, norm_smul, he₀_norm, mul_one]
  have hunb₁ : IsUnbiasedOracle P ℱ₁ (lastIterateGradLift L b₀ η) xNorm₁ g₁ := by
    rw [hℱ_eq]; refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [show g₁ t = fun ω ↦ g t ω • e₀ from funext (hg₁_eq t)]; exact (hunb.1 t).smul_const e₀
    · rw [show (fun ω ↦ lastIterateGradLift L b₀ η (xNorm₁ t ω)) =
        fun ω ↦ lastIterateGrad L b₀ η (x t ω) • e₀ from funext (hgrad₁_eq t)]
      exact (hunb.2.1 t).smul_const e₀
    · let T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := ContinuousLinearMap.toSpanSingleton ℝ e₀
      have hcomm := T.comp_condExp_comm (m := ℱ t) (hunb.1 t)
      rw [show T ∘ g t = g₁ t from funext fun ω ↦ by ext i; simp [T, hg₁_eq t ω]] at hcomm
      filter_upwards [hcomm, hunb.2.2 t] with ω hc hu
      rw [← hc, Function.comp_apply, hu, ContinuousLinearMap.toSpanSingleton_apply,
        hgrad₁_eq t ω]
  have hsg₁ : IsSubGaussianNoise P ℱ₁ σ (lastIterateGradLift L b₀ η) xNorm₁ g₁ := by
    rw [hℱ_eq]
    exact ⟨hsg.1, fun t ↦ by simpa only [hdiff_norm t] using hsg.2.1 t,
      fun t ↦ by simpa only [hdiff_norm t] using hsg.2.2 t⟩
  have hx_fun : adaGradCoordIter η (fun _ ↦ b₀) (0 : EuclideanSpace ℝ (Fin 1)) g₁ = xNorm₁ :=
    funext fun t ↦ funext (hcoord_eq_norm t)
  have _ := lastIterateCurvature_pos hL hb₀ hη
  exact ⟨hcoord_eq_norm, hnorm_zero, hobj_eq, hdist_eq, hunb₁, hsg₁, hx_fun ▸ hunb₁, hx_fun ▸ hsg₁⟩

private lemma lift_lower_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f₁ : EuclideanSpace ℝ (Fin 1) → ℝ} {f : ℝ → ℝ}
    {x₁ : ℕ → Ω → EuclideanSpace ℝ (Fin 1)} {x : ℕ → Ω → ℝ}
    (hobj : ∀ t ω, f₁ (x₁ t ω) - f₁ 0 = f (x t ω) - f 0)
    {c : ℝ} {t : ℕ} (h : c ≤ ∫ ω, f (x t ω) - f 0 ∂P) :
    c ≤ ∫ ω, f₁ (x₁ t ω) - f₁ 0 ∂P := by
  have heq : (fun ω ↦ f₁ (x₁ t ω) - f₁ 0) = fun ω ↦ f (x t ω) - f 0 := funext (hobj t)
  rwa [heq]

private lemma lift_expected_tendsto_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f₁ : EuclideanSpace ℝ (Fin 1) → ℝ} {f : ℝ → ℝ}
    {x₁ : ℕ → Ω → EuclideanSpace ℝ (Fin 1)} {x : ℕ → Ω → ℝ}
    (hobj : ∀ t ω, f₁ (x₁ t ω) - f₁ 0 = f (x t ω) - f 0)
    (h : Tendsto (fun t ↦ ∫ ω, f (x t ω) - f 0 ∂P) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ∫ ω, f₁ (x₁ t ω) - f₁ 0 ∂P) atTop (𝓝 0) := by
  have heq : (fun t ↦ ∫ ω, f₁ (x₁ t ω) - f₁ 0 ∂P) = fun t ↦ ∫ ω, f (x t ω) - f 0 ∂P :=
    funext fun t ↦ by congr 1; exact funext (hobj t)
  rwa [heq]

end LiftFinOne

/-! ### Schedule-parameterized instance, universal rate impossibility, and double-log lower bound -/

section MainTheorems

/-- Given fixed parameters `L, σ, b₀, η, D > 0` and any strictly increasing pulse schedule
`τ : ℕ → ℕ`, constructs a fixed probability space, the fixed strongly convex `L`-smooth quadratic
`lastIterateObj L b₀ η`, and a single infinite-horizon oracle satisfying conditional unbiasedness,
conditional sub-Gaussian-square noise, pathwise noise/gradient/trajectory bounds, the `O((n + 1)⁻²)`
lower bound at `τ n + 1`, and `E[f(x_t) - f^*] → 0`. -/
theorem last_iterate_schedule_instance {L σ b₀ η D : ℝ} (hL : 0 < L) (hσ : 0 < σ)
    (hb₀ : 0 < b₀) (hη : 0 < η) (hD : 0 < D) {τ : ℕ → ℕ} (hτ : StrictMono τ) :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : Measure Ω) (g : ℕ → Ω → ℝ)
      (hg : ∀ t, Measurable (g t)),
      IsProbabilityMeasure P ∧
      let f := lastIterateObj L b₀ η; let gradF := lastIterateGrad L b₀ η
      let ℱ := oracleFiltration g hg; let x := adaGradNormIter η b₀ (0 : ℝ) g
      IsUnbiasedOracle P ℱ gradF x g ∧ IsSubGaussianNoise P ℱ σ gradF x g ∧
      (∀ t ω, |g t ω - gradF (x t ω)| ≤ lastIteratePulse b₀ η D) ∧
      (∀ t ω, |g t ω| ≤
        lastIterateCurvature L b₀ η * lastIterateRadius D η + lastIteratePulse b₀ η D) ∧
      (∀ t ω, |x t ω - 0| ≤ lastIterateRadius D η) ∧ (∀ t ω, |x t ω - 0| ≤ D) ∧
      (∀ t, ∀ᵐ ω ∂P, |x t ω - 0| ≤ D) ∧
      (∀ n : ℕ, lastIterateDoubleLogConst L σ b₀ η D / ((n : ℝ) + 1) ^ 2 ≤
        ∫ ω, f (x (τ n + 1) ω) - f 0 ∂P) ∧
      (∀ ω, Tendsto (fun t ↦ x t ω) atTop (𝓝 0)) ∧
      Tendsto (fun t ↦ ∫ ω, f (x t ω) - f 0 ∂P) atTop (𝓝 0) := by
  let ℓ := lastIterateCurvature L b₀ η; let M := lastIteratePulse b₀ η D
  let P := spikeProb σ b₀ η D τ; let g := spikeOracle η b₀ ℓ M τ
  let hg := measurable_spikeOracle η b₀ ℓ M τ
  obtain ⟨hP, hunb, hsg, hξ_bdd, hg_bdd⟩ := spike_unbiased_and_subgaussian hL hσ hb₀ hη hD hτ
  have hd_le_D : lastIterateRadius D η ≤ D :=
    (lastIterateRadius_le_half_D D η).trans (by linarith)
  have hx_bdd_d₀ : ∀ t ω, |adaGradNormIter η b₀ (0 : ℝ) g t ω - 0| ≤ lastIterateRadius D η :=
    fun t ω ↦ by simpa [sub_zero] using (spike_trajectory_stability hL hb₀ hη hD τ t ω).1
  have hx_bdd_D : ∀ t ω, |adaGradNormIter η b₀ (0 : ℝ) g t ω - 0| ≤ D := fun t ω ↦
    (hx_bdd_d₀ t ω).trans hd_le_D
  exact ⟨SpikeΩ, inferInstance, P, g, hg, hP, hunb, hsg, hξ_bdd, hg_bdd, hx_bdd_d₀, hx_bdd_D,
    fun t ↦ ae_of_all P (hx_bdd_D t), spike_expected_lower_bound hL hσ hb₀ hη hD hτ,
    spike_pointwise_tendsto_zero hL hb₀ hη hD τ,
    spike_expected_tendsto_zero hL hσ hb₀ hη hD hτ⟩

private lemma exists_invFourthSchedule_step (r : ℕ → ℝ) (hr_lim : Tendsto r atTop (𝓝 0))
    (prev n : ℕ) : ∃ t : ℕ, prev < t ∧ r (t + 1) ≤ 1 / ((n : ℝ) + 1) ^ 4 := by
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) ^ 4 := by positivity
  rcases ((hr_lim.eventually (Iio_mem_nhds hpos)).and
    (eventually_ge_atTop (prev + 2))).exists with ⟨T, hTr, hTp⟩
  refine ⟨T - 1, by omega, ?_⟩; rw [show T - 1 + 1 = T by omega]; exact hTr.le

private def invFourthScheduleAux (r : ℕ → ℝ) (hr_lim : Tendsto r atTop (𝓝 0)) : ℕ → ℕ
  | 0 => Nat.find (exists_invFourthSchedule_step r hr_lim 0 0)
  | n + 1 => Nat.find (exists_invFourthSchedule_step r hr_lim
      (invFourthScheduleAux r hr_lim n) (n + 1))

private lemma invFourthScheduleAux_strictMono (r : ℕ → ℝ) (hr_lim : Tendsto r atTop (𝓝 0)) :
    StrictMono (invFourthScheduleAux r hr_lim) :=
  strictMono_nat_of_lt_succ fun n ↦ (Nat.find_spec
    (exists_invFourthSchedule_step r hr_lim (invFourthScheduleAux r hr_lim n) (n + 1))).1

private lemma invFourthScheduleAux_bound (r : ℕ → ℝ) (hr_lim : Tendsto r atTop (𝓝 0)) (n : ℕ) :
    r (invFourthScheduleAux r hr_lim n + 1) ≤ 1 / ((n : ℝ) + 1) ^ 4 := by
  cases n with
  | zero => exact (Nat.find_spec (exists_invFourthSchedule_step r hr_lim 0 0)).2
  | succ m => exact (Nat.find_spec
    (exists_invFourthSchedule_step r hr_lim (invFourthScheduleAux r hr_lim m) (m + 1))).2

/-- **No universal last-iterate rate**: for fixed `L, σ, b₀, η, D > 0` and any prescribed `r : ℕ
→ ℝ` with
`r T > 0` (`1 ≤ T`) and `r T → 0`, there exist a fixed strongly convex `L`-smooth quadratic `f`
(`lastIterateObj L b₀ η`, with `EuclideanSpace ℝ (Fin 1)` lift `f₁`), a single infinite-horizon
oracle satisfying conditional unbiasedness, conditional sub-Gaussian-square noise, and pathwise
noise/gradient bounds, and deterministic strictly increasing times `T_n → ∞` such that AdaGrad-Norm
and coordinate-wise AdaGrad stay inside `|x_t - 0| ≤ D` almost surely, `E[f(x_t) - f^*] → 0`, and
`E[f(x_{T_n}) - f^*] / r (T_n) → ∞`. -/
theorem no_universal_last_iterate_rate {L σ b₀ η D : ℝ} (hL : 0 < L) (hσ : 0 < σ)
    (hb₀ : 0 < b₀) (hη : 0 < η) (hD : 0 < D) {r : ℕ → ℝ} (hr_pos : ∀ T, 1 ≤ T → 0 < r T)
    (hr_lim : Tendsto r atTop (𝓝 0)) :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : Measure Ω) (f gradF : ℝ → ℝ)
      (g : ℕ → Ω → ℝ) (hg : ∀ t, Measurable (g t))
      (f₁ : EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradF₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (g₁ : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (_hg₁ : ∀ t, Measurable (g₁ t))
      (T_ : ℕ → ℕ),
      IsProbabilityMeasure P ∧ f = lastIterateObj L b₀ η ∧ gradF = lastIterateGrad L b₀ η ∧
      f₁ = lastIterateObjLift L b₀ η ∧ gradF₁ = lastIterateGradLift L b₀ η ∧
      StrongConvexOn Set.univ (lastIterateCurvature L b₀ η) f ∧ ConvexOn ℝ Set.univ f ∧
      TauCeti.HasLipschitzGrad L f gradF ∧ IsMinOn f Set.univ 0 ∧
      StrongConvexOn Set.univ (lastIterateCurvature L b₀ η) f₁ ∧ ConvexOn ℝ Set.univ f₁ ∧
      TauCeti.HasLipschitzGrad L f₁ gradF₁ ∧ IsMinOn f₁ Set.univ 0 ∧
      StrictMono T_ ∧ (∀ n, 1 ≤ T_ n) ∧ Tendsto T_ atTop atTop ∧
      let ℱ := oracleFiltration g hg; let ℱ₁ := oracleFiltration g₁ _hg₁
      let x := adaGradNormIter η b₀ (0 : ℝ) g
      let xNorm₁ := adaGradNormIter η b₀ (0 : EuclideanSpace ℝ (Fin 1)) g₁
      let xCoord₁ := adaGradCoordIter η (fun _ ↦ b₀) (0 : EuclideanSpace ℝ (Fin 1)) g₁
      IsUnbiasedOracle P ℱ gradF x g ∧ IsSubGaussianNoise P ℱ σ gradF x g ∧
      IsUnbiasedOracle P ℱ₁ gradF₁ xNorm₁ g₁ ∧ IsSubGaussianNoise P ℱ₁ σ gradF₁ xNorm₁ g₁ ∧
      IsUnbiasedOracle P ℱ₁ gradF₁ xCoord₁ g₁ ∧ IsSubGaussianNoise P ℱ₁ σ gradF₁ xCoord₁ g₁ ∧
      (∀ t ω, |g t ω - gradF (x t ω)| ≤ lastIteratePulse b₀ η D) ∧
      (∀ t ω, |g t ω| ≤
        lastIterateCurvature L b₀ η * lastIterateRadius D η + lastIteratePulse b₀ η D) ∧
      (∀ t, ∀ᵐ ω ∂P, |x t ω - 0| ≤ D) ∧ (∀ t, ∀ᵐ ω ∂P, ‖xNorm₁ t ω - 0‖ ≤ D) ∧
      (∀ t, ∀ᵐ ω ∂P, ‖xCoord₁ t ω - 0‖ ≤ D) ∧
      Tendsto (fun n ↦ (∫ ω, f (x (T_ n) ω) - f 0 ∂P) / r (T_ n)) atTop atTop ∧
      Tendsto (fun n ↦ (∫ ω, f₁ (xNorm₁ (T_ n) ω) - f₁ 0 ∂P) / r (T_ n)) atTop atTop ∧
      Tendsto (fun n ↦ (∫ ω, f₁ (xCoord₁ (T_ n) ω) - f₁ 0 ∂P) / r (T_ n)) atTop atTop ∧
      Tendsto (fun t ↦ ∫ ω, f (x t ω) - f 0 ∂P) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ ∫ ω, f₁ (xNorm₁ t ω) - f₁ 0 ∂P) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ ∫ ω, f₁ (xCoord₁ t ω) - f₁ 0 ∂P) atTop (𝓝 0) := by
  let τ : ℕ → ℕ := invFourthScheduleAux r hr_lim
  have hτ := invFourthScheduleAux_strictMono r hr_lim
  obtain ⟨Ω, _mΩ, P, g, hg, hP, hunb, hsg, hξ_bdd, hg_bdd, _, hx_D, hx_ae, hlb, _, hconv⟩ :=
    last_iterate_schedule_instance hL hσ hb₀ hη hD hτ
  obtain ⟨hcoord_eq, _, hobj_eq, hdist_eq, hunb₁, hsg₁, hunb_c, hsg_c⟩ :=
    lift_properties hL hb₀ hη hg hunb hsg
  let g₁ := liftOracle g; let _hg₁ := measurable_liftOracle hg
  let T_ : ℕ → ℕ := fun n ↦ τ n + 1
  have hT_mono : StrictMono T_ := fun _ _ hmn ↦ Nat.add_lt_add_right (hτ hmn) 1
  have hT_ge1 : ∀ n, 1 ≤ T_ n := fun n ↦ Nat.succ_le_succ (Nat.zero_le (τ n))
  set c := lastIterateDoubleLogConst L σ b₀ η D
  have hc_pos := lastIterateDoubleLogConst_pos hL hσ hb₀ hη hD
  have hobjN : ∀ t ω, lastIterateObjLift L b₀ η
      (adaGradNormIter η b₀ (0 : EuclideanSpace ℝ (Fin 1)) g₁ t ω) - lastIterateObjLift L b₀ η 0 =
      lastIterateObj L b₀ η (adaGradNormIter η b₀ (0 : ℝ) g t ω) -
        lastIterateObj L b₀ η 0 := fun t ω ↦ by rw [← hcoord_eq t ω, hobj_eq t ω]
  have hratio_lb : ∀ {E_val : ℕ → ℝ}, (∀ n : ℕ, c / ((n : ℝ) + 1) ^ 2 ≤ E_val n) →
      Tendsto (fun n ↦ E_val n / r (T_ n)) atTop atTop := fun {E_val} hE ↦ by
    have hpoly : Tendsto (fun n : ℕ ↦ c * ((n : ℝ) + 1) ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop hc_pos ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    refine tendsto_atTop_mono (fun n ↦ ?_) hpoly
    have hr_n := hr_pos (T_ n) (hT_ge1 n)
    have hdiv1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ c / ((n : ℝ) + 1) ^ 2)
      hr_n (invFourthScheduleAux_bound r hr_lim n)
    have hdiv2 := div_le_div_of_nonneg_right (hE n) hr_n.le
    have hid : (c / ((n : ℝ) + 1) ^ 2) / (1 / ((n : ℝ) + 1) ^ 4) = c * ((n : ℝ) + 1) ^ 2 := by
      have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn0]
    exact hid.symm.trans_le (hdiv1.trans hdiv2)
  refine ⟨Ω, _mΩ, P, lastIterateObj L b₀ η, lastIterateGrad L b₀ η, g, hg,
    lastIterateObjLift L b₀ η, lastIterateGradLift L b₀ η, g₁, _hg₁, T_, hP, rfl, rfl, rfl, rfl,
    strongConvexOn_lastIterateObj L b₀ η, convexOn_lastIterateObj hL hb₀ hη,
    hasLipschitzGrad_lastIterateObj hL hb₀ hη, isMinOn_lastIterateObj hL hb₀ hη,
    strongConvexOn_lastIterateObjLift L b₀ η, convexOn_lastIterateObjLift hL hb₀ hη,
    hasLipschitzGrad_lastIterateObjLift hL hb₀ hη, isMinOn_lastIterateObjLift hL hb₀ hη,
    hT_mono, hT_ge1, hT_mono.tendsto_atTop, hunb, hsg, hunb₁, hsg₁, hunb_c, hsg_c, hξ_bdd, hg_bdd,
    hx_ae, fun t ↦ ae_of_all P fun ω ↦ by rw [← hcoord_eq t ω, hdist_eq t ω]; exact hx_D t ω,
    fun t ↦ ae_of_all P fun ω ↦ by rw [hdist_eq t ω]; exact hx_D t ω,
    hratio_lb hlb, hratio_lb (fun n ↦ lift_lower_bound hobjN (hlb n)),
    hratio_lb (fun n ↦ lift_lower_bound hobj_eq (hlb n)),
    hconv, lift_expected_tendsto_zero hobjN hconv, lift_expected_tendsto_zero hobj_eq hconv⟩

/-- **Explicit doubly-logarithmic last-iterate lower bound**: for fixed `L, σ, b₀, η, D > 0`,
there exist a fixed strongly
convex `L`-smooth quadratic `f` (`lastIterateObj L b₀ η`, with `EuclideanSpace ℝ (Fin 1)` lift
`f₁`), a single infinite-horizon oracle, and a positive constant `c > 0` depending only on
`L, σ, b₀, η, D` such that along `T_n = ⌈exp(exp n)⌉ + 1`, AdaGrad-Norm and coordinate-wise
AdaGrad satisfy `|x_t - 0| ≤ D` almost surely, `E[Δ_t] → 0`, and
`c / (1 + log log T_n) ^ 2 ≤ E[f(x_{T_n}) - f^*]` for all `n`. -/
theorem last_iterate_double_log_lower_bound {L σ b₀ η D : ℝ} (hL : 0 < L) (hσ : 0 < σ)
    (hb₀ : 0 < b₀) (hη : 0 < η) (hD : 0 < D) :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : Measure Ω) (f gradF : ℝ → ℝ)
      (g : ℕ → Ω → ℝ) (hg : ∀ t, Measurable (g t))
      (f₁ : EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradF₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (g₁ : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (_hg₁ : ∀ t, Measurable (g₁ t)),
      IsProbabilityMeasure P ∧ f = lastIterateObj L b₀ η ∧ gradF = lastIterateGrad L b₀ η ∧
      f₁ = lastIterateObjLift L b₀ η ∧ gradF₁ = lastIterateGradLift L b₀ η ∧
      0 < lastIterateDoubleLogConst L σ b₀ η D ∧
      StrongConvexOn Set.univ (lastIterateCurvature L b₀ η) f ∧ ConvexOn ℝ Set.univ f ∧
      TauCeti.HasLipschitzGrad L f gradF ∧ IsMinOn f Set.univ 0 ∧
      StrongConvexOn Set.univ (lastIterateCurvature L b₀ η) f₁ ∧ ConvexOn ℝ Set.univ f₁ ∧
      TauCeti.HasLipschitzGrad L f₁ gradF₁ ∧ IsMinOn f₁ Set.univ 0 ∧
      let c := lastIterateDoubleLogConst L σ b₀ η D; let T_ := doubleLogSchedule
      let ℱ := oracleFiltration g hg; let ℱ₁ := oracleFiltration g₁ _hg₁
      let x := adaGradNormIter η b₀ (0 : ℝ) g
      let xNorm₁ := adaGradNormIter η b₀ (0 : EuclideanSpace ℝ (Fin 1)) g₁
      let xCoord₁ := adaGradCoordIter η (fun _ ↦ b₀) (0 : EuclideanSpace ℝ (Fin 1)) g₁
      IsUnbiasedOracle P ℱ gradF x g ∧ IsSubGaussianNoise P ℱ σ gradF x g ∧
      IsUnbiasedOracle P ℱ₁ gradF₁ xNorm₁ g₁ ∧ IsSubGaussianNoise P ℱ₁ σ gradF₁ xNorm₁ g₁ ∧
      IsUnbiasedOracle P ℱ₁ gradF₁ xCoord₁ g₁ ∧ IsSubGaussianNoise P ℱ₁ σ gradF₁ xCoord₁ g₁ ∧
      (∀ t ω, |g t ω - gradF (x t ω)| ≤ lastIteratePulse b₀ η D) ∧
      (∀ t ω, |g t ω| ≤
        lastIterateCurvature L b₀ η * lastIterateRadius D η + lastIteratePulse b₀ η D) ∧
      (∀ t, ∀ᵐ ω ∂P, |x t ω - 0| ≤ D) ∧ (∀ t, ∀ᵐ ω ∂P, ‖xNorm₁ t ω - 0‖ ≤ D) ∧
      (∀ t, ∀ᵐ ω ∂P, ‖xCoord₁ t ω - 0‖ ≤ D) ∧
      (∀ n : ℕ, 4 ≤ T_ n ∧ 1 < Real.log (T_ n : ℝ) ∧ 0 < Real.log (Real.log (T_ n : ℝ))) ∧
      (∀ n : ℕ, c / (1 + Real.log (Real.log (T_ n : ℝ))) ^ 2 ≤
        ∫ ω, f (x (T_ n) ω) - f 0 ∂P) ∧
      (∀ n : ℕ, c / (1 + Real.log (Real.log (T_ n : ℝ))) ^ 2 ≤
        ∫ ω, f₁ (xNorm₁ (T_ n) ω) - f₁ 0 ∂P) ∧
      (∀ n : ℕ, c / (1 + Real.log (Real.log (T_ n : ℝ))) ^ 2 ≤
        ∫ ω, f₁ (xCoord₁ (T_ n) ω) - f₁ 0 ∂P) ∧
      Tendsto (fun t ↦ ∫ ω, f (x t ω) - f 0 ∂P) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ ∫ ω, f₁ (xNorm₁ t ω) - f₁ 0 ∂P) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ ∫ ω, f₁ (xCoord₁ t ω) - f₁ 0 ∂P) atTop (𝓝 0) := by
  obtain ⟨Ω, _mΩ, P, g, hg, hP, hunb, hsg, hξ_bdd, hg_bdd, _, hx_D, hx_ae, hlb, _, hconv⟩ :=
    last_iterate_schedule_instance hL hσ hb₀ hη hD strictMono_doubleLogPulseTime
  obtain ⟨hcoord_eq, _, hobj_eq, hdist_eq, hunb₁, hsg₁, hunb_c, hsg_c⟩ :=
    lift_properties hL hb₀ hη hg hunb hsg
  let g₁ := liftOracle g; let _hg₁ := measurable_liftOracle hg
  set c := lastIterateDoubleLogConst L σ b₀ η D
  have hc_pos := lastIterateDoubleLogConst_pos hL hσ hb₀ hη hD
  have hT_props : ∀ n : ℕ, 4 ≤ doubleLogSchedule n ∧ 1 < Real.log (doubleLogSchedule n : ℝ) ∧
      0 < Real.log (Real.log (doubleLogSchedule n : ℝ)) := fun n ↦ by
    have h4 := four_le_doubleLogSchedule n
    have hlt := nat_add_one_lt_one_add_log_log_doubleLogSchedule n
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hlog1_gt1 : 1 < Real.log (doubleLogSchedule n : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1)
        ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 4).trans_le (by exact_mod_cast h4))
    exact ⟨h4, hlog1_gt1, by linarith⟩
  have hdiv_le : ∀ n : ℕ, c / (1 + Real.log (Real.log (doubleLogSchedule n : ℝ))) ^ 2 ≤
      c / ((n : ℝ) + 1) ^ 2 := fun n ↦
    div_le_div_of_nonneg_left hc_pos.le (by positivity)
      (pow_le_pow_left₀ (by positivity) (nat_add_one_lt_one_add_log_log_doubleLogSchedule n).le 2)
  have hlb' : ∀ n : ℕ, c / ((n : ℝ) + 1) ^ 2 ≤ ∫ ω, lastIterateObj L b₀ η
      (adaGradNormIter η b₀ 0 g (doubleLogSchedule n) ω) - lastIterateObj L b₀ η 0 ∂P :=
    fun n ↦ by rw [doubleLogSchedule_def]; exact hlb n
  have hobjN : ∀ t ω, lastIterateObjLift L b₀ η
      (adaGradNormIter η b₀ (0 : EuclideanSpace ℝ (Fin 1)) g₁ t ω) - lastIterateObjLift L b₀ η 0 =
      lastIterateObj L b₀ η (adaGradNormIter η b₀ (0 : ℝ) g t ω) -
        lastIterateObj L b₀ η 0 := fun t ω ↦ by rw [← hcoord_eq t ω, hobj_eq t ω]
  refine ⟨Ω, _mΩ, P, lastIterateObj L b₀ η, lastIterateGrad L b₀ η, g, hg,
    lastIterateObjLift L b₀ η, lastIterateGradLift L b₀ η, g₁, _hg₁, hP, rfl, rfl, rfl, rfl,
    hc_pos, strongConvexOn_lastIterateObj L b₀ η, convexOn_lastIterateObj hL hb₀ hη,
    hasLipschitzGrad_lastIterateObj hL hb₀ hη, isMinOn_lastIterateObj hL hb₀ hη,
    strongConvexOn_lastIterateObjLift L b₀ η, convexOn_lastIterateObjLift hL hb₀ hη,
    hasLipschitzGrad_lastIterateObjLift hL hb₀ hη, isMinOn_lastIterateObjLift hL hb₀ hη,
    hunb, hsg, hunb₁, hsg₁, hunb_c, hsg_c, hξ_bdd, hg_bdd, hx_ae,
    fun t ↦ ae_of_all P fun ω ↦ by rw [← hcoord_eq t ω, hdist_eq t ω]; exact hx_D t ω,
    fun t ↦ ae_of_all P fun ω ↦ by rw [hdist_eq t ω]; exact hx_D t ω,
    hT_props, fun n ↦ (hdiv_le n).trans (hlb' n),
    fun n ↦ lift_lower_bound hobjN ((hdiv_le n).trans (hlb' n)),
    fun n ↦ lift_lower_bound hobj_eq ((hdiv_le n).trans (hlb' n)),
    hconv, lift_expected_tendsto_zero hobjN hconv, lift_expected_tendsto_zero hobj_eq hconv⟩

/-- Non-vacuity benchmark in the small-radius regime `D = 1 / 2 < η = 2` (`L = 1`, `σ = 1`,
`b₀ = 2`), instantiating the doubly-logarithmic lower bound with explicit curvature `ℓ = 1 / 2` and
radius `d₀ = 1 / 4`. -/
theorem last_iterate_small_radius_benchmark :
    lastIterateCurvature 1 2 2 = 1 / 2 ∧ lastIterateRadius (1 / 2) 2 = 1 / 4 ∧
      0 < lastIteratePulse 2 2 (1 / 2) ∧ 0 < lastIterateDoubleLogConst 1 1 2 2 (1 / 2) ∧
      ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : Measure Ω)
        (g : ℕ → Ω → ℝ) (hg : ∀ t, Measurable (g t))
        (g₁ : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (_hg₁ : ∀ t, Measurable (g₁ t)),
        IsProbabilityMeasure P ∧
        IsUnbiasedOracle P (oracleFiltration g hg) (lastIterateGrad 1 2 2)
          (adaGradNormIter 2 2 (0 : ℝ) g) g ∧
        IsSubGaussianNoise P (oracleFiltration g hg) 1 (lastIterateGrad 1 2 2)
          (adaGradNormIter 2 2 (0 : ℝ) g) g ∧
        (∀ t, ∀ᵐ ω ∂P, ‖adaGradCoordIter 2 (fun _ ↦ 2)
          (0 : EuclideanSpace ℝ (Fin 1)) g₁ t ω - 0‖ ≤ 1 / 2) ∧
        ∀ n : ℕ, lastIterateDoubleLogConst 1 1 2 2 (1 / 2) /
          (1 + Real.log (Real.log (doubleLogSchedule n : ℝ))) ^ 2 ≤
          ∫ ω, lastIterateObjLift 1 2 2
            (adaGradCoordIter 2 (fun _ ↦ 2) (0 : EuclideanSpace ℝ (Fin 1)) g₁
              (doubleLogSchedule n) ω) - lastIterateObjLift 1 2 2 0 ∂P := by
  have hℓ : lastIterateCurvature 1 2 2 = 1 / 2 := by norm_num [lastIterateCurvature_def]
  have hd : lastIterateRadius (1 / 2) 2 = 1 / 4 := by norm_num [lastIterateRadius_def]
  obtain ⟨Ω, _mΩ, P, _, _, g, hg, _, _, g₁, _hg₁, hP, rfl, rfl, rfl, rfl, hc_pos, _, _, _, _,
    _, _, _, _, hunb, hsg, _, _, _, _, _, _, _, _, hxC_ae, _, _, _, hlbC, _, _, _⟩ :=
    last_iterate_double_log_lower_bound (L := 1) (σ := 1) (b₀ := 2) (η := 2) (D := 1 / 2)
      one_pos one_pos two_pos two_pos (by norm_num)
  exact ⟨hℓ, hd, lastIteratePulse_pos two_pos two_pos (by norm_num), hc_pos,
    Ω, _mΩ, P, g, hg, g₁, _hg₁, hP, hunb, hsg, hxC_ae, hlbC⟩

end MainTheorems

end Papers.arxiv_2609_32729

end
