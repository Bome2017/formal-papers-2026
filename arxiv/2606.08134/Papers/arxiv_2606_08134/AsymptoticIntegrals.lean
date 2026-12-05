/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Braides, Abdilaziz Zoir Ugli
   Komilov, "Homogenization in fractional phase transitions at the critical scale",
   arXiv:2606.08134, https://arxiv.org/abs/2606.08134v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08134.Discretization

import PaperLib.Analysis.Sobolev.FractionalInterval.Rearrangement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Asymptotic Double-Integral Lemmas for Fractional Phase Transitions

Exact inverse-square Bochner double integrals, small-scale continuous-kernel logarithmic limits,
and periodic harmonic-sum averaging limits on expanding boxes under standard Lean axioms for the
limsup construction of Braides–Komilov (`arXiv:2606.08134v1`, `arXiv:2606.08134`, Section 4.2).

## Main declarations

* `Papers.arxiv_2606_08134.integral_add_inv_sq`,
  `Papers.arxiv_2606_08134.integral_div_add_sq_mono_box`,
  `Papers.arxiv_2606_08134.integral_div_add_sq_split_box`: exact Bochner double integral of
  `(s + t)⁻²`, box monotonicity, and four-quadrant box decomposition.
* `Papers.arxiv_2606_08134.tendsto_integral_inv_sq_continuous_of_log_ratio`,
  `Papers.arxiv_2606_08134.tendsto_integral_inv_sq_continuous`: small-scale logarithmic limit
  `(1 / |log ε|) ∫_{ε/δ}^1 ∫_{ε/δ}^1 α(s, t) / (s + t)² dt ds → (1 - λ₀) α(0, 0)` for continuous
  kernels when `λ₀ < 1`.
* `Papers.arxiv_2606_08134.harmonic_sum_lemma`,
  `Papers.arxiv_2606_08134.harmonic_sum_lemma_sub_snd`,
  `Papers.arxiv_2606_08134.tendsto_integral_periodicKernel_inv_sq_real_sub_snd`: periodic
  averaging limit `(1 / |log ε|) ∫_1^{N(ε)} ∫_1^{N(ε)} a(s + s₀, t + t₀) / (s + t)² dt ds → μ ā`
  and its real-upper-limit extension.

## Source correspondence

* `2026BK.tex`, Section 4.2:
  * Unlabeled continuous-kernel small-scale lemma (lines 976–1002):
    `tendsto_integral_inv_sq_continuous_of_log_ratio`, `tendsto_integral_inv_sq_continuous`.
  * Lemma `\ref{harmonic sum lemma}` (lines 1010–1043) and rectangular limit (lines 1049–1051):
    `harmonic_sum_lemma`, `harmonic_sum_lemma_sub_snd`,
    `tendsto_integral_periodicKernel_inv_sq_real_sub_snd`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_08134

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Interval

/-! ### Exact Bochner integral of `(s + t)⁻²` and continuous-kernel small-scale limit -/

section ContinuousKernelLemma

private lemma continuousOn_div_add_sq {α : ℝ → ℝ → ℝ} (hα : Continuous (Function.uncurry α))
    {u₀ u₁ v₀ v₁ : ℝ} (huv : 0 < u₀ + v₀) :
    ContinuousOn (fun p : ℝ × ℝ ↦ α p.1 p.2 / (p.1 + p.2) ^ 2) (Icc u₀ u₁ ×ˢ Icc v₀ v₁) := by
  refine (hα.continuousOn).div (((continuous_fst.add continuous_snd).pow 2).continuousOn) ?_
  intro p hp
  exact pow_ne_zero 2 (by linarith [hp.1.1, hp.2.1])

/-- Interval integrability of `t ↦ α s t / (s + t) ^ 2` when `s + min v₀ v₁ > 0`. -/
theorem intervalIntegrable_inner_div_add_sq {α : ℝ → ℝ → ℝ}
    (hα : Continuous (Function.uncurry α)) (s : ℝ) {v₀ v₁ : ℝ} (hs : 0 < s + min v₀ v₁) :
    IntervalIntegrable (fun t ↦ α s t / (s + t) ^ 2) volume v₀ v₁ := by
  refine (ContinuousOn.div
    ((hα.comp (continuous_const.prodMk continuous_id)).continuousOn)
    (((continuous_const.add continuous_id).pow 2).continuousOn) ?_).intervalIntegrable
  intro t ht
  rw [Set.uIcc] at ht
  simp only [Pi.pow_apply, Pi.add_apply, id_eq]
  exact pow_ne_zero 2 (by linarith [ht.1])

/-- Exact closed-form Bochner interval integral of `(s + t)⁻²` on `[u₀, u₁] × [v₀, v₁]`
when `0 < u₀ + v₀`. -/
theorem integral_add_inv_sq {u₀ u₁ v₀ v₁ : ℝ}
    (hu : u₀ ≤ u₁) (huv : 0 < u₀ + v₀) (hv : v₀ ≤ v₁) :
    (∫ s in u₀..u₁, ∫ t in v₀..v₁, (1 : ℝ) / (s + t) ^ 2) =
      Real.log (((u₀ + v₁) * (u₁ + v₀)) / ((u₀ + v₀) * (u₁ + v₁))) := by
  have hinner_eq : ∀ s ∈ Ioo u₀ u₁,
      ENNReal.ofReal (∫ t in v₀..v₁, (1 : ℝ) / (s + t) ^ 2) =
        ∫⁻ t in Ioo v₀ v₁, (ENNReal.ofReal ((s + t) ^ 2))⁻¹ := fun s hs ↦ by
    have hint : IntervalIntegrable (fun t ↦ (1 : ℝ) / (s + t) ^ 2) volume v₀ v₁ :=
      intervalIntegrable_inner_div_add_sq (α := fun _ _ ↦ 1) continuous_const s
        (by rw [min_eq_left hv]; linarith [hs.1])
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc v₀ v₁)] fun t : ℝ ↦ (1 : ℝ) / (s + t) ^ 2 :=
      Filter.Eventually.of_forall fun _ ↦ by positivity
    rw [intervalIntegral.integral_of_le hv,
      ofReal_integral_eq_lintegral_ofReal hint.1 hnn,
      ← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [one_div, ENNReal.ofReal_inv_of_pos (sq_pos_of_ne_zero (by linarith [hs.1, ht.1]))]
  have houter_cont : ContinuousOn (fun s ↦ ∫ t in v₀..v₁, (1 : ℝ) / (s + t) ^ 2) (Icc u₀ u₁) := by
    have h1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun s t ↦ (1 : ℝ) / ((u₀ + |s - u₀|) + (v₀ + |t - v₀|)) ^ 2)
      (by
        refine Continuous.div continuous_const
          (((continuous_const.add (continuous_fst.sub continuous_const).abs).add
            (continuous_const.add (continuous_snd.sub continuous_const).abs)).pow 2) ?_
        intro p
        have h1 := abs_nonneg (p.1 - u₀)
        have h2 := abs_nonneg (p.2 - v₀)
        exact pow_ne_zero 2 (by linarith)) v₀ v₁
    refine h1.continuousOn.congr fun s hs ↦ intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hv] at ht
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1), abs_of_nonneg (sub_nonneg.mpr ht.1),
      add_sub_cancel, add_sub_cancel]
  have houter_int : IntervalIntegrable
      (fun s ↦ ∫ t in v₀..v₁, (1 : ℝ) / (s + t) ^ 2) volume u₀ u₁ :=
    houter_cont.intervalIntegrable_of_Icc hu
  have houter_nn : 0 ≤ᵐ[volume.restrict (Ioc u₀ u₁)]
      fun s ↦ ∫ t in v₀..v₁, (1 : ℝ) / (s + t) ^ 2 :=
    Filter.Eventually.of_forall fun s ↦
      intervalIntegral.integral_nonneg hv fun t _ ↦ by positivity
  have hofReal :
      ENNReal.ofReal (∫ s in u₀..u₁, ∫ t in v₀..v₁, (1 : ℝ) / (s + t) ^ 2) =
        ENNReal.ofReal (Real.log (((u₀ + v₁) * (u₁ + v₀)) / ((u₀ + v₀) * (u₁ + v₁)))) := by
    rw [intervalIntegral.integral_of_le hu,
      ofReal_integral_eq_lintegral_ofReal houter_int.1 houter_nn,
      ← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume)),
      setLIntegral_congr_fun measurableSet_Ioo hinner_eq,
      MeasureTheory.lintegral_Ioo_separated_add_inv_sq hu huv hv]
  have hlhs_nn : 0 ≤ ∫ s in u₀..u₁, ∫ t in v₀..v₁, (1 : ℝ) / (s + t) ^ 2 :=
    intervalIntegral.integral_nonneg hu fun s _ ↦
      intervalIntegral.integral_nonneg hv fun t _ ↦ by positivity
  have hrhs_nn : 0 ≤ Real.log (((u₀ + v₁) * (u₁ + v₀)) / ((u₀ + v₀) * (u₁ + v₁))) := by
    refine Real.log_nonneg ?_
    have hden_pos : 0 < (u₀ + v₀) * (u₁ + v₁) := mul_pos huv (by linarith)
    rw [one_le_div hden_pos]
    nlinarith
  simpa only [ENNReal.toReal_ofReal hlhs_nn, ENNReal.toReal_ofReal hrhs_nn] using
    congr_arg ENNReal.toReal hofReal

/-- Parametric continuity of `s ↦ ∫ t in v₀..v₁, α s t / (s + t) ^ 2` on `[u₀, u₁]`. -/
theorem continuousOn_inner_div_add_sq {α : ℝ → ℝ → ℝ}
    (hα : Continuous (Function.uncurry α)) {u₀ u₁ v₀ v₁ : ℝ}
    (_hu : u₀ ≤ u₁) (huv : 0 < u₀ + v₀) (hv : v₀ ≤ v₁) :
    ContinuousOn (fun s ↦ ∫ t in v₀..v₁, α s t / (s + t) ^ 2) (Icc u₀ u₁) := by
  have h1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun s t ↦ α s t / ((u₀ + |s - u₀|) + (v₀ + |t - v₀|)) ^ 2)
    (by
      refine hα.div
        (((continuous_const.add (continuous_fst.sub continuous_const).abs).add
          (continuous_const.add (continuous_snd.sub continuous_const).abs)).pow 2) ?_
      intro p
      have hp1 := abs_nonneg (p.1 - u₀)
      have hp2 := abs_nonneg (p.2 - v₀)
      exact pow_ne_zero 2 (by linarith)) v₀ v₁
  refine h1.continuousOn.congr fun s hs ↦ intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hv] at ht
  rw [abs_of_nonneg (sub_nonneg.mpr hs.1), abs_of_nonneg (sub_nonneg.mpr ht.1),
    add_sub_cancel, add_sub_cancel]

/-- Box monotonicity for nonnegative continuous kernels weighted by `(s + t)⁻²`. -/
theorem integral_div_add_sq_mono_box {g : ℝ → ℝ → ℝ}
    (hg : Continuous (Function.uncurry g)) (hnn : ∀ s t, 0 ≤ g s t)
    {u₀ u₁ u₂ v₀ v₁ v₂ : ℝ} (huv : 0 < u₀ + v₀)
    (hu₁ : u₀ ≤ u₁) (hu₂ : u₁ ≤ u₂) (hv₁ : v₀ ≤ v₁) (hv₂ : v₁ ≤ v₂) :
    (∫ s in u₀..u₁, ∫ t in v₀..v₁, g s t / (s + t) ^ 2) ≤
      ∫ s in u₀..u₂, ∫ t in v₀..v₂, g s t / (s + t) ^ 2 := by
  have h1 : (∫ s in u₀..u₁, ∫ t in v₀..v₁, g s t / (s + t) ^ 2) ≤
      ∫ s in u₀..u₁, ∫ t in v₀..v₂, g s t / (s + t) ^ 2 := by
    refine intervalIntegral.integral_mono_on hu₁
      ((continuousOn_inner_div_add_sq hg hu₁ huv hv₁).intervalIntegrable_of_Icc hu₁)
      ((continuousOn_inner_div_add_sq hg hu₁ huv (hv₁.trans hv₂)).intervalIntegrable_of_Icc hu₁)
      fun s hs ↦ ?_
    exact intervalIntegral.integral_mono_interval le_rfl hv₁ hv₂
      (Filter.Eventually.of_forall fun t ↦ div_nonneg (hnn s t) (sq_nonneg _))
      (intervalIntegrable_inner_div_add_sq hg s
        (by rw [min_eq_left (hv₁.trans hv₂)]; linarith [hs.1]))
  exact h1.trans <| intervalIntegral.integral_mono_interval le_rfl hu₁ hu₂
    (Filter.Eventually.of_forall fun s ↦
      intervalIntegral.integral_nonneg (hv₁.trans hv₂) fun t _ ↦ div_nonneg (hnn s t) (sq_nonneg _))
    ((continuousOn_inner_div_add_sq hg (hu₁.trans hu₂) huv
      (hv₁.trans hv₂)).intervalIntegrable_of_Icc (hu₁.trans hu₂))

/-- Four-rectangle decomposition of `∫_{u₀}^{u₂} ∫_{v₀}^{v₂} g(s, t) / (s + t)²`. -/
theorem integral_div_add_sq_split_box {g : ℝ → ℝ → ℝ}
    (hg : Continuous (Function.uncurry g)) {u₀ u₁ u₂ v₀ v₁ v₂ : ℝ}
    (hu₁ : u₀ ≤ u₁) (hu₂ : u₁ ≤ u₂) (hv₁ : v₀ ≤ v₁) (hv₂ : v₁ ≤ v₂) (huv : 0 < u₀ + v₀) :
    (∫ s in u₀..u₂, ∫ t in v₀..v₂, g s t / (s + t) ^ 2) =
      (∫ s in u₀..u₁, ∫ t in v₀..v₁, g s t / (s + t) ^ 2) +
        (∫ s in u₀..u₁, ∫ t in v₁..v₂, g s t / (s + t) ^ 2) +
        (∫ s in u₁..u₂, ∫ t in v₀..v₁, g s t / (s + t) ^ 2) +
        (∫ s in u₁..u₂, ∫ t in v₁..v₂, g s t / (s + t) ^ 2) := by
  have hint_top : IntervalIntegrable
      (fun s ↦ ∫ t in v₀..v₂, g s t / (s + t) ^ 2) volume u₀ u₁ :=
    (continuousOn_inner_div_add_sq hg hu₁ huv (hv₁.trans hv₂)).intervalIntegrable_of_Icc hu₁
  have hint_bot : IntervalIntegrable
      (fun s ↦ ∫ t in v₀..v₂, g s t / (s + t) ^ 2) volume u₁ u₂ :=
    (continuousOn_inner_div_add_sq hg hu₂ (by linarith)
      (hv₁.trans hv₂)).intervalIntegrable_of_Icc hu₂
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_top hint_bot]
  have hrow : ∀ a b, u₀ ≤ a → a ≤ b →
      (∫ s in a..b, ∫ t in v₀..v₂, g s t / (s + t) ^ 2) =
        (∫ s in a..b, ∫ t in v₀..v₁, g s t / (s + t) ^ 2) +
          (∫ s in a..b, ∫ t in v₁..v₂, g s t / (s + t) ^ 2) := fun a b hua hab ↦ by
    have hsp : ∀ s ∈ uIcc a b,
        (∫ t in v₀..v₂, g s t / (s + t) ^ 2) =
          (∫ t in v₀..v₁, g s t / (s + t) ^ 2) +
            (∫ t in v₁..v₂, g s t / (s + t) ^ 2) := fun s hs ↦ by
      rw [Set.uIcc_of_le hab] at hs
      exact (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_inner_div_add_sq hg s (by rw [min_eq_left hv₁]; linarith [hs.1]))
        (intervalIntegrable_inner_div_add_sq hg s (by rw [min_eq_left hv₂]; linarith [hs.1]))).symm
    rw [intervalIntegral.integral_congr hsp, intervalIntegral.integral_add
      ((continuousOn_inner_div_add_sq hg hab (by linarith) hv₁).intervalIntegrable_of_Icc hab)
      ((continuousOn_inner_div_add_sq hg hab (by linarith) hv₂).intervalIntegrable_of_Icc hab)]
  rw [hrow u₀ u₁ le_rfl hu₁, hrow u₁ u₂ hu₁ hu₂]
  ring

private lemma abs_integral_div_add_sq_le {g : ℝ → ℝ → ℝ}
    (hg : Continuous (Function.uncurry g)) {u₀ u₁ v₀ v₁ M c : ℝ}
    (hu : u₀ ≤ u₁) (hv : v₀ ≤ v₁) (hu_len : u₁ - u₀ ≤ 1) (hv_len : v₁ - v₀ ≤ 1)
    (hc : 0 < c) (huv_c : c ≤ u₀ + v₀) (hM_nn : 0 ≤ M)
    (hM : ∀ s ∈ Icc u₀ u₁, ∀ t ∈ Icc v₀ v₁, |g s t| ≤ M) :
    |∫ s in u₀..u₁, ∫ t in v₀..v₁, g s t / (s + t) ^ 2| ≤ M / c ^ 2 := by
  have hint_out : IntervalIntegrable
      (fun s ↦ ∫ t in v₀..v₁, g s t / (s + t) ^ 2) volume u₀ u₁ :=
    (continuousOn_inner_div_add_sq hg hu (by linarith) hv).intervalIntegrable_of_Icc hu
  have hconst_in : ∀ s ∈ Icc u₀ u₁,
      |∫ t in v₀..v₁, g s t / (s + t) ^ 2| ≤ M / c ^ 2 := fun s hs ↦ by
    have h1 := (intervalIntegral.abs_integral_le_integral_abs hv).trans
      (intervalIntegral.integral_mono_on hv
        (intervalIntegrable_inner_div_add_sq hg s (by rw [min_eq_left hv]; linarith [hs.1])).abs
        (intervalIntegrable_const (c := M / c ^ 2)) fun t ht ↦ by
          have hst_c : c ≤ s + t := by linarith [hs.1, ht.1]
          rw [abs_div, abs_of_pos (sq_pos_of_pos (hc.trans_le hst_c))]
          exact (div_le_div_of_nonneg_right (hM s hs t ht) (sq_nonneg _)).trans
            (div_le_div_of_nonneg_left hM_nn (sq_pos_of_pos hc)
              (pow_le_pow_left₀ hc.le hst_c 2)))
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    exact h1.trans (mul_le_of_le_one_left (by positivity) hv_len)
  have h2 := (intervalIntegral.abs_integral_le_integral_abs hu).trans
    (intervalIntegral.integral_mono_on hu hint_out.abs
      (intervalIntegrable_const (c := M / c ^ 2)) fun s hs ↦ hconst_in s hs)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  exact h2.trans (mul_le_of_le_one_left (by positivity) hu_len)

/-- When `ε_i → 0⁺`, `δ_i > 0`, and `log δ_i / log ε_i → λ₀ < 1`, `ε_i / δ_i → 0⁺`. -/
theorem tendsto_div_pos_nhdsGT_zero_of_log_ratio {ι : Type*} {l' : Filter ι}
    {δ ε : ι → ℝ} {lam₀ : ℝ}
    (hε : Tendsto ε l' (𝓝[>] (0 : ℝ)))
    (hδ_pos : ∀ᶠ i in l', 0 < δ i)
    (hδ_log : Tendsto (fun i ↦ Real.log (δ i) / Real.log (ε i)) l' (𝓝 lam₀))
    (hlam₀ : lam₀ < 1) :
    Tendsto (fun i ↦ ε i / δ i) l' (𝓝[>] (0 : ℝ)) := by
  have hpos_ev : ∀ᶠ i in l', 0 < ε i / δ i := by
    filter_upwards [hε self_mem_nhdsWithin, hδ_pos] with i hεi hδi
    exact div_pos hεi hδi
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, hpos_ev⟩
  have hratio : Tendsto (fun i ↦ Real.log (ε i / δ i) / Real.log (ε i)) l' (𝓝 (1 - lam₀)) := by
    refine (tendsto_const_nhds.sub hδ_log).congr' ?_
    filter_upwards [hε (Ioo_mem_nhdsGT zero_lt_one), hδ_pos] with i hεi hδi
    have hlog_ne : Real.log (ε i) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hεi.1 hεi.2.ne
    rw [Real.log_div hεi.1.ne' hδi.ne', sub_div, div_self hlog_ne]
  have hlog_atBot : Tendsto (fun i ↦ Real.log (ε i / δ i)) l' atBot := by
    have hneg_atTop :
        Tendsto (fun i ↦ (Real.log (ε i / δ i) / Real.log (ε i)) * (-Real.log (ε i))) l' atTop :=
      Filter.Tendsto.pos_mul_atTop (sub_pos.mpr hlam₀) hratio
        (tendsto_abs_log_atTop hε |>.congr' <| by
          filter_upwards [hε (Ioo_mem_nhdsGT zero_lt_one)] with i hi
          exact abs_of_neg (Real.log_neg hi.1 hi.2))
    refine Filter.tendsto_neg_atTop_iff.mp (hneg_atTop.congr' ?_)
    filter_upwards [hε (Ioo_mem_nhdsGT zero_lt_one)] with i hεi
    have hne := Real.log_ne_zero_of_pos_of_ne_one hεi.1 hεi.2.ne
    field_simp [hne]
  have hexp : Tendsto (fun i ↦ Real.exp (Real.log (ε i / δ i))) l' (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlog_atBot
  refine hexp.congr' ?_
  filter_upwards [hpos_ev] with i hi
  exact Real.exp_log hi

/-- General filter form of the small-scale logarithmic limit for continuous kernels when
`log δ / log ε → λ₀ < 1`. -/
theorem tendsto_integral_inv_sq_continuous_of_log_ratio {ι : Type*} {l' : Filter ι}
    {α : ℝ → ℝ → ℝ} {δ ε : ι → ℝ} {lam₀ : ℝ}
    (hα : Continuous (Function.uncurry α))
    (hε : Tendsto ε l' (𝓝[>] (0 : ℝ)))
    (hδ_pos : ∀ᶠ i in l', 0 < δ i)
    (hδ_log : Tendsto (fun i ↦ Real.log (δ i) / Real.log (ε i)) l' (𝓝 lam₀))
    (hlam₀ : lam₀ < 1) :
    Tendsto
      (fun i ↦ (1 / |Real.log (ε i)|) *
        ∫ s in (ε i / δ i)..1, ∫ t in (ε i / δ i)..1, α s t / (s + t) ^ 2)
      l' (𝓝 ((1 - lam₀) * α 0 0)) := by
  let r : ι → ℝ := fun i ↦ ε i / δ i
  have hr_nhds : Tendsto r l' (𝓝[>] (0 : ℝ)) :=
    tendsto_div_pos_nhdsGT_zero_of_log_ratio hε hδ_pos hδ_log hlam₀
  have hr_zero : Tendsto r l' (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hr_nhds
  have hatTop : Tendsto (fun i ↦ |Real.log (ε i)|) l' atTop := tendsto_abs_log_atTop hε
  have hlog_r : Tendsto (fun i ↦ Real.log (r i) / |Real.log (ε i)|) l' (𝓝 (lam₀ - 1)) := by
    have hratio : Tendsto (fun i ↦ Real.log (r i) / Real.log (ε i)) l' (𝓝 (1 - lam₀)) := by
      refine (tendsto_const_nhds.sub hδ_log).congr' ?_
      filter_upwards [hε (Ioo_mem_nhdsGT zero_lt_one), hδ_pos] with i hεi hδi
      rw [Real.log_div hεi.1.ne' hδi.ne', sub_div,
        div_self (Real.log_ne_zero_of_pos_of_ne_one hεi.1 hεi.2.ne)]
    simpa only [neg_sub] using tendsto_log_div_abs_log hε hratio
  have hbase : Tendsto
      (fun i ↦ (1 / |Real.log (ε i)|) *
        ∫ s in (r i)..1, ∫ t in (r i)..1, (1 : ℝ) / (s + t) ^ 2)
      l' (𝓝 (1 - lam₀)) := by
    have hnum_const : Tendsto
        (fun i ↦ (2 * Real.log (r i + 1) - Real.log 4) / |Real.log (ε i)|) l' (𝓝 0) := by
      have hc : Tendsto (fun i ↦ 2 * Real.log (r i + 1) - Real.log 4) l'
          (𝓝 (2 * Real.log (0 + 1) - Real.log 4)) :=
        ((hr_zero.add_const 1).log (by norm_num) |>.const_mul 2).sub_const _
      exact hc.div_atTop hatTop
    have hcomb : Tendsto
        (fun i ↦ (2 * Real.log (r i + 1) - Real.log 4) / |Real.log (ε i)| -
          Real.log (r i) / |Real.log (ε i)|)
        l' (𝓝 (0 - (lam₀ - 1))) := hnum_const.sub hlog_r
    rw [show (0 : ℝ) - (lam₀ - 1) = 1 - lam₀ by ring] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hr_nhds (Ioo_mem_nhdsGT zero_lt_one),
      hε (Ioo_mem_nhdsGT zero_lt_one)] with i hri hεi
    have hri' : r i ∈ Ioo 0 1 := hri
    have hlog_ne : |Real.log (ε i)| ≠ 0 :=
      abs_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hεi.1 hεi.2.ne)
    rw [integral_add_inv_sq hri'.2.le (by linarith [hri'.1]) hri'.2.le]
    have hr1 : 0 < r i + 1 := by linarith [hri'.1]
    have h4r : 4 * r i ≠ 0 := by linarith [hri'.1]
    have hratio_eq : ((r i + 1) * (1 + r i)) / ((r i + r i) * (1 + 1)) =
        (r i + 1) ^ 2 / (4 * r i) := by ring
    rw [hratio_eq, Real.log_div (sq_pos_of_pos hr1).ne' h4r,
      Real.log_pow, Real.log_mul (by norm_num) hri'.1.ne']
    push_cast
    field_simp [hlog_ne]
    ring
  let g : ℝ → ℝ → ℝ := fun s t ↦ α s t - α 0 0
  have hg_cont : Continuous (Function.uncurry g) := hα.sub continuous_const
  have hrem : Tendsto
      (fun i ↦ (1 / |Real.log (ε i)|) *
        ∫ s in (r i)..1, ∫ t in (r i)..1, g s t / (s + t) ^ 2)
      l' (𝓝 0) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.prod isCompact_Icc |>.exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) hg_cont.continuousOn
    let M' : ℝ := max M 0
    have hM'_nn : 0 ≤ M' := le_max_right _ _
    have hM'_bound : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |g s t| ≤ M' := fun s hs t ht ↦
      (Real.norm_eq_abs _ ▸ hM (s, t) ⟨hs, ht⟩).trans (le_max_left _ _)
    rw [Metric.tendsto_nhds]
    intro η₀ hη₀
    let η : ℝ := η₀ / (2 * (2 - lam₀))
    have h2lam : 0 < 2 - lam₀ := by linarith
    have hη_pos : 0 < η := div_pos hη₀ (by positivity)
    have hg00 : Function.uncurry g (0, 0) = 0 := sub_self _
    obtain ⟨δ_c, hδ_c, h_osc⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt η hη_pos
    let c : ℝ := min (δ_c / 2) (1 / 2)
    have hc_pos : 0 < c := lt_min (half_pos hδ_c) (by norm_num)
    have hc_lt_one : c < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hc_small : ∀ s ∈ Icc (0 : ℝ) c, ∀ t ∈ Icc (0 : ℝ) c, |g s t| ≤ η := fun s hs t ht ↦ by
      have hdist : dist (s, t) (0, 0) < δ_c := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
          abs_of_nonneg hs.1, abs_of_nonneg ht.1]
        exact (max_le hs.2 ht.2).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_c))
      have hlt := h_osc hdist
      rw [hg00, Real.dist_eq, sub_zero] at hlt
      exact hlt.le
    have htail_lim : Tendsto
        (fun i ↦ η * ((1 / |Real.log (ε i)|) *
            ∫ s in (r i)..1, ∫ t in (r i)..1, (1 : ℝ) / (s + t) ^ 2) +
          (2 * M' / c ^ 2) / |Real.log (ε i)|)
        l' (𝓝 (η * (1 - lam₀) + 0)) :=
      (hbase.const_mul η).add (tendsto_const_nhds.div_atTop hatTop)
    have hlim_lt : η * (1 - lam₀) + 0 < η₀ := by
      have h1 : η * (1 - lam₀) < η * (2 - lam₀) :=
        mul_lt_mul_of_pos_left (by linarith) hη_pos
      have h2 : η * (2 - lam₀) = η₀ / 2 := by dsimp [η]; field_simp [h2lam.ne']
      linarith
    filter_upwards [hr_nhds (Ioo_mem_nhdsGT hc_pos), hε (Ioo_mem_nhdsGT zero_lt_one),
      htail_lim (Iio_mem_nhds hlim_lt)] with i hri_pre hεi hbi
    have hri : r i ∈ Ioo 0 c := hri_pre
    rw [Real.dist_eq, sub_zero]
    have hri_lt_one : r i < 1 := hri.2.trans hc_lt_one
    have habs_pos : 0 < |Real.log (ε i)| :=
      abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hεi.1 hεi.2.ne)
    have h_abs_int :
        |∫ s in (r i)..1, ∫ t in (r i)..1, g s t / (s + t) ^ 2| ≤
          η * (∫ s in (r i)..1, ∫ t in (r i)..1, (1 : ℝ) / (s + t) ^ 2) +
            2 * M' / c ^ 2 := by
      rw [integral_div_add_sq_split_box hg_cont hri.2.le hc_lt_one.le hri.2.le hc_lt_one.le
        (by linarith [hri.1])]
      have hint_rc_rc : IntervalIntegrable
          (fun s ↦ ∫ t in (r i)..c, g s t / (s + t) ^ 2) volume (r i) c :=
        (continuousOn_inner_div_add_sq hg_cont hri.2.le (by linarith [hri.1])
          hri.2.le).intervalIntegrable_of_Icc hri.2.le
      have hb1 : |∫ s in (r i)..c, ∫ t in (r i)..c, g s t / (s + t) ^ 2| ≤
          η * ∫ s in (r i)..1, ∫ t in (r i)..1, (1 : ℝ) / (s + t) ^ 2 := by
        have h1 : |∫ s in (r i)..c, ∫ t in (r i)..c, g s t / (s + t) ^ 2| ≤
            ∫ s in (r i)..c, ∫ t in (r i)..c, η * ((1 : ℝ) / (s + t) ^ 2) := by
          refine (intervalIntegral.abs_integral_le_integral_abs hri.2.le).trans ?_
          refine intervalIntegral.integral_mono_on hri.2.le hint_rc_rc.abs ?_ fun s hs ↦ ?_
          · exact ((continuousOn_inner_div_add_sq (α := fun _ _ ↦ 1) continuous_const
              hri.2.le (by linarith [hri.1]) hri.2.le).intervalIntegrable_of_Icc (μ := volume)
              hri.2.le).const_mul η |>.congr fun x _ ↦ by
                simp [intervalIntegral.integral_const_mul]
          · refine (intervalIntegral.abs_integral_le_integral_abs hri.2.le).trans ?_
            refine intervalIntegral.integral_mono_on hri.2.le
              (intervalIntegrable_inner_div_add_sq hg_cont s
                (by rw [min_eq_left hri.2.le]; linarith [hs.1, hri.1])).abs
              ((intervalIntegrable_inner_div_add_sq (α := fun _ _ ↦ 1) continuous_const s
                (by rw [min_eq_left hri.2.le]; linarith [hs.1, hri.1])).const_mul η)
              fun t ht ↦ ?_
            have hst_pos : 0 < s + t := by linarith [hs.1, ht.1, hri.1]
            rw [abs_div, abs_of_pos (sq_pos_of_pos hst_pos), mul_one_div]
            exact div_le_div_of_nonneg_right
              (hc_small s ⟨hri.1.le.trans hs.1, hs.2⟩ t ⟨hri.1.le.trans ht.1, ht.2⟩)
              (sq_nonneg _)
        have h2 : (∫ s in (r i)..c, ∫ t in (r i)..c, η * ((1 : ℝ) / (s + t) ^ 2)) =
            η * ∫ s in (r i)..c, ∫ t in (r i)..c, (1 : ℝ) / (s + t) ^ 2 := by
          simp_rw [intervalIntegral.integral_const_mul]
        have h3 := integral_div_add_sq_mono_box (g := fun _ _ ↦ 1) continuous_const
          (fun _ _ ↦ zero_le_one) (by linarith [hri.1]) hri.2.le hc_lt_one.le hri.2.le hc_lt_one.le
        exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_left h3 hη_pos.le))
      have hb2 := abs_integral_div_add_sq_le hg_cont hri.2.le hc_lt_one.le
        (by linarith [hri.1, hc_lt_one]) (by linarith [hc_pos]) hc_pos (by linarith [hri.1]) hM'_nn
        fun s hs t ht ↦ hM'_bound s ⟨hri.1.le.trans hs.1, hs.2.trans hc_lt_one.le⟩
          t ⟨hc_pos.le.trans ht.1, ht.2⟩
      have hb34 : |(∫ s in c..1, ∫ t in (r i)..c, g s t / (s + t) ^ 2) +
          (∫ s in c..1, ∫ t in c..1, g s t / (s + t) ^ 2)| ≤ M' / c ^ 2 := by
        have hsum_c1 :
            (∫ s in c..1, ∫ t in (r i)..c, g s t / (s + t) ^ 2) +
              (∫ s in c..1, ∫ t in c..1, g s t / (s + t) ^ 2) =
              ∫ s in c..1, ∫ t in (r i)..1, g s t / (s + t) ^ 2 := by
          rw [← intervalIntegral.integral_add
            ((continuousOn_inner_div_add_sq hg_cont hc_lt_one.le (by linarith [hri.1, hc_pos])
              hri.2.le).intervalIntegrable_of_Icc hc_lt_one.le)
            ((continuousOn_inner_div_add_sq hg_cont hc_lt_one.le (by linarith [hc_pos])
              hc_lt_one.le).intervalIntegrable_of_Icc hc_lt_one.le)]
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [Set.uIcc_of_le hc_lt_one.le] at hs
          exact intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_inner_div_add_sq hg_cont s
              (by rw [min_eq_left hri.2.le]; linarith [hs.1, hri.1, hc_pos]))
            (intervalIntegrable_inner_div_add_sq hg_cont s
              (by rw [min_eq_left hc_lt_one.le]; linarith [hs.1, hc_pos]))
        rw [hsum_c1]
        exact abs_integral_div_add_sq_le hg_cont hc_lt_one.le hri_lt_one.le
          (by linarith [hc_pos]) (by linarith [hri.1]) hc_pos (by linarith [hri.1]) hM'_nn
          fun s hs t ht ↦ hM'_bound s ⟨hc_pos.le.trans hs.1, hs.2⟩ t ⟨hri.1.le.trans ht.1, ht.2⟩
      calc |(∫ s in (r i)..c, ∫ t in (r i)..c, g s t / (s + t) ^ 2) +
              (∫ s in (r i)..c, ∫ t in c..1, g s t / (s + t) ^ 2) +
              (∫ s in c..1, ∫ t in (r i)..c, g s t / (s + t) ^ 2) +
              (∫ s in c..1, ∫ t in c..1, g s t / (s + t) ^ 2)|
          = |((∫ s in (r i)..c, ∫ t in (r i)..c, g s t / (s + t) ^ 2) +
              (∫ s in (r i)..c, ∫ t in c..1, g s t / (s + t) ^ 2)) +
              ((∫ s in c..1, ∫ t in (r i)..c, g s t / (s + t) ^ 2) +
              (∫ s in c..1, ∫ t in c..1, g s t / (s + t) ^ 2))| := by ring_nf
        _ ≤ |(∫ s in (r i)..c, ∫ t in (r i)..c, g s t / (s + t) ^ 2) +
              (∫ s in (r i)..c, ∫ t in c..1, g s t / (s + t) ^ 2)| +
              |(∫ s in c..1, ∫ t in (r i)..c, g s t / (s + t) ^ 2) +
              (∫ s in c..1, ∫ t in c..1, g s t / (s + t) ^ 2)| := abs_add_le _ _
        _ ≤ (|∫ s in (r i)..c, ∫ t in (r i)..c, g s t / (s + t) ^ 2| +
              |∫ s in (r i)..c, ∫ t in c..1, g s t / (s + t) ^ 2|) +
              M' / c ^ 2 := add_le_add (abs_add_le _ _) hb34
        _ ≤ (η * (∫ s in (r i)..1, ∫ t in (r i)..1, (1 : ℝ) / (s + t) ^ 2) + M' / c ^ 2) +
              M' / c ^ 2 := add_le_add (add_le_add hb1 hb2) le_rfl
        _ = η * (∫ s in (r i)..1, ∫ t in (r i)..1, (1 : ℝ) / (s + t) ^ 2) +
              2 * M' / c ^ 2 := by ring
    rw [abs_mul, abs_of_pos (one_div_pos.mpr habs_pos)]
    have hmul := mul_le_mul_of_nonneg_left h_abs_int (one_div_pos.mpr habs_pos).le
    have hbi' : η * ((1 / |Real.log (ε i)|) *
        ∫ s in (r i)..1, ∫ t in (r i)..1, (1 : ℝ) / (s + t) ^ 2) +
        (2 * M' / c ^ 2) / |Real.log (ε i)| < η₀ := hbi
    refine hmul.trans_lt ?_
    convert hbi' using 1
    ring
  have hsum : Tendsto
      (fun i ↦ α 0 0 * ((1 / |Real.log (ε i)|) *
          ∫ s in (r i)..1, ∫ t in (r i)..1, (1 : ℝ) / (s + t) ^ 2) +
        (1 / |Real.log (ε i)|) *
          ∫ s in (r i)..1, ∫ t in (r i)..1, g s t / (s + t) ^ 2)
      l' (𝓝 (α 0 0 * (1 - lam₀) + 0)) :=
    (hbase.const_mul (α 0 0)).add hrem
  rw [show α 0 0 * (1 - lam₀) + 0 = (1 - lam₀) * α 0 0 by ring] at hsum
  refine hsum.congr' ?_
  filter_upwards [hr_nhds (Ioo_mem_nhdsGT zero_lt_one)] with i hri_pre
  have hri : r i ∈ Ioo 0 1 := hri_pre
  have hint_const : IntervalIntegrable
      (fun s ↦ ∫ t in (r i)..1, α 0 0 * ((1 : ℝ) / (s + t) ^ 2)) volume (r i) 1 := by
    have h1 := ((continuousOn_inner_div_add_sq (α := fun _ _ ↦ 1) continuous_const
      hri.2.le (by linarith [hri.1]) hri.2.le).intervalIntegrable_of_Icc (μ := volume)
      hri.2.le).const_mul (α 0 0)
    exact h1.congr fun s _ ↦ by simp [intervalIntegral.integral_const_mul]
  have hint_g : IntervalIntegrable
      (fun s ↦ ∫ t in (r i)..1, g s t / (s + t) ^ 2) volume (r i) 1 :=
    (continuousOn_inner_div_add_sq hg_cont hri.2.le (by linarith [hri.1])
      hri.2.le).intervalIntegrable_of_Icc hri.2.le
  have hinner_add : ∀ s ∈ uIcc (r i) 1,
      (∫ t in (r i)..1, α s t / (s + t) ^ 2) =
        (∫ t in (r i)..1, α 0 0 * ((1 : ℝ) / (s + t) ^ 2)) +
          (∫ t in (r i)..1, g s t / (s + t) ^ 2) := fun s hs ↦ by
    rw [Set.uIcc_of_le hri.2.le] at hs
    have hi1 := (intervalIntegrable_inner_div_add_sq (α := fun _ _ ↦ 1) continuous_const s
      (by rw [min_eq_left hri.2.le]; linarith [hs.1, hri.1])).const_mul (α 0 0)
    have hi2 := intervalIntegrable_inner_div_add_sq hg_cont s
      (by rw [min_eq_left hri.2.le]; linarith [hs.1, hri.1])
    rw [← intervalIntegral.integral_add hi1 hi2]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp [g]; ring
  rw [intervalIntegral.integral_congr hinner_add,
    intervalIntegral.integral_add hint_const hint_g]
  simp_rw [intervalIntegral.integral_const_mul]
  ring

/-- Small-scale logarithmic limit `(1 / |log ε|) ∫_{ε/δ(ε)}^1 ∫_{ε/δ(ε)}^1 α(s, t) / (s + t)² →
(1 - λ₀) α(0, 0)` as `ε → 0⁺` for any continuous function `α` on `ℝ²` and sub-critical oscillation
scale `δ` (`λ₀ < 1`). -/
theorem tendsto_integral_inv_sq_continuous {α : ℝ → ℝ → ℝ} {δ : ℝ → ℝ} {lam₀ : ℝ}
    (hα : Continuous (Function.uncurry α))
    (hδ : IsCriticalOscillationScale δ lam₀) (hlam₀ : lam₀ < 1) :
    Tendsto
      (fun ε ↦ (1 / |Real.log ε|) *
        ∫ s in (ε / δ ε)..1, ∫ t in (ε / δ ε)..1, α s t / (s + t) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 - lam₀) * α 0 0)) :=
  tendsto_integral_inv_sq_continuous_of_log_ratio hα tendsto_id
    (hδ.tendsto_pos self_mem_nhdsWithin) hδ.tendsto_log_div hlam₀

end ContinuousKernelLemma

/-! ### Harmonic-sum periodic averaging lemma -/

section HarmonicSumLemma

private lemma intervalIntegrable_finset_sum {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ S, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ S, f i x) volume a b := by
  classical
  induction S using Finset.cons_induction with
  | empty => simp
  | cons i S _hi ih =>
    simp_rw [Finset.sum_cons]
    exact (hf i (Finset.mem_cons_self i S)).add
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

private lemma intervalIntegral_finset_sum {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ S, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ S, f i x) = ∑ i ∈ S, ∫ x in a..b, f i x := by
  classical
  induction S using Finset.cons_induction with
  | empty => simp
  | cons i S _hi ih =>
    simp_rw [Finset.sum_cons]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_cons_self i S))
      (intervalIntegrable_finset_sum S fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)]

private lemma integral_unit_cell_periodic {a : ℝ → ℝ → ℝ}
    (hper₁ : ∀ t, Function.Periodic (fun s ↦ a s t) 1)
    (hper₂ : ∀ s, Function.Periodic (fun t ↦ a s t) 1)
    (x₀ y₀ : ℝ) :
    (∫ s in x₀..(x₀ + 1), ∫ t in y₀..(y₀ + 1), a s t) = kernelMean a := by
  have hinner : ∀ s : ℝ, (∫ t in y₀..(y₀ + 1), a s t) = ∫ t in (0 : ℝ)..1, a s t := fun s ↦ by
    simpa only [zero_add] using (hper₂ s).intervalIntegral_add_eq y₀ 0
  have hper_outer : Function.Periodic (fun s ↦ ∫ t in (0 : ℝ)..1, a s t) 1 := fun s ↦ by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    exact hper₁ t s
  simp_rw [hinner]
  rw [kernelMean_def]
  simpa only [zero_add] using hper_outer.intervalIntegral_add_eq x₀ 0

private lemma harmonic_mono {m n : ℕ} (h : m ≤ n) : (harmonic m : ℝ) ≤ (harmonic n : ℝ) := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    rw [harmonic_succ]
    push_cast
    exact ih.trans (le_add_of_nonneg_right (by positivity))

private lemma sum_range_inv_add_one (m : ℕ) :
    ∑ j ∈ Finset.range m, ((1 : ℝ) / ((j : ℝ) + 1)) = (harmonic m : ℝ) := by
  induction m with
  | zero => simp [harmonic_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, harmonic_succ]
    push_cast
    ring

private lemma sum_range_inv_add_four (m : ℕ) :
    ∑ j ∈ Finset.range m, ((1 : ℝ) / ((j : ℝ) + 4)) =
      (harmonic (m + 3) : ℝ) - (harmonic 3 : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsucc : (harmonic (m + 1 + 3) : ℝ) = (harmonic (m + 3) : ℝ) + ((m : ℝ) + 4)⁻¹ := by
      rw [show m + 1 + 3 = (m + 3) + 1 by omega, harmonic_succ (m + 3)]
      push_cast
      ring
    rw [Finset.sum_range_succ, ih, hsucc]
    ring

private lemma integral_periodic_inv_sq_bounds_core {a : ℝ → ℝ → ℝ}
    (ha_cont : Continuous (Function.uncurry a))
    (ha_nn : ∀ s t, 0 ≤ a s t)
    (hper₁ : ∀ t, Function.Periodic (fun s ↦ a s t) 1)
    (hper₂ : ∀ s, Function.Periodic (fun t ↦ a s t) 1)
    {N : ℕ} (hN : 1 ≤ N) (s₀ t₀ : ℝ) :
    kernelMean a * ((harmonic N : ℝ) - 4) ≤
        (∫ s in (1 : ℝ)..(N : ℝ), ∫ t in (1 : ℝ)..(N : ℝ), a (s + s₀) (t + t₀) / (s + t) ^ 2) ∧
      (∫ s in (1 : ℝ)..(N : ℝ), ∫ t in (1 : ℝ)..(N : ℝ), a (s + s₀) (t + t₀) / (s + t) ^ 2) ≤
        kernelMean a * (harmonic N : ℝ) := by
  have hmean_nn : 0 ≤ kernelMean a := by
    rw [kernelMean_def]
    exact intervalIntegral.integral_nonneg zero_le_one fun s _ ↦
      intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ ha_nn s t
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := ⟨N - 1, (Nat.sub_add_cancel hN).symm⟩
  let g : ℝ → ℝ → ℝ := fun s t ↦ a (s + s₀) (t + t₀)
  have hg_cont : Continuous (Function.uncurry g) :=
    ha_cont.comp ((continuous_fst.add continuous_const).prodMk
      (continuous_snd.add continuous_const))
  let x : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hx0 : x 0 = 1 := by simp [x]
  have hxm : x m = ((m + 1 : ℕ) : ℝ) := by simp [x]
  have hsplit_outer :
      (∫ s in (1 : ℝ)..((m + 1 : ℕ) : ℝ),
          ∫ t in (1 : ℝ)..((m + 1 : ℕ) : ℝ), g s t / (s + t) ^ 2) =
        ∑ j ∈ Finset.range m,
          ∫ s in x j..x (j + 1), ∫ t in (1 : ℝ)..((m + 1 : ℕ) : ℝ), g s t / (s + t) ^ 2 := by
    have heq_bounds :
        (∫ s in (1 : ℝ)..((m + 1 : ℕ) : ℝ),
            ∫ t in (1 : ℝ)..((m + 1 : ℕ) : ℝ), g s t / (s + t) ^ 2) =
          ∫ s in x 0..x m, ∫ t in (1 : ℝ)..((m + 1 : ℕ) : ℝ), g s t / (s + t) ^ 2 := by
      rw [hx0, hxm]
    rw [heq_bounds]
    refine (intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦ ?_).symm
    have hxk : x k ≤ x (k + 1) := by dsimp [x]; push_cast; linarith
    have h1m : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    exact (continuousOn_inner_div_add_sq hg_cont hxk (by dsimp [x]; positivity)
      h1m).intervalIntegrable_of_Icc hxk
  have hsplit_both :
      (∫ s in (1 : ℝ)..((m + 1 : ℕ) : ℝ),
          ∫ t in (1 : ℝ)..((m + 1 : ℕ) : ℝ), g s t / (s + t) ^ 2) =
        ∑ j ∈ Finset.range m, ∑ l ∈ Finset.range m,
          ∫ s in x j..x (j + 1), ∫ t in x l..x (l + 1), g s t / (s + t) ^ 2 := by
    rw [hsplit_outer]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hxj : x j ≤ x (j + 1) := by dsimp [x]; push_cast; linarith
    have hinner_sum : ∀ s ∈ uIcc (x j) (x (j + 1)),
        (∫ t in (1 : ℝ)..((m + 1 : ℕ) : ℝ), g s t / (s + t) ^ 2) =
          ∑ l ∈ Finset.range m, ∫ t in x l..x (l + 1), g s t / (s + t) ^ 2 := fun s hs ↦ by
      rw [Set.uIcc_of_le hxj] at hs
      rw [← hx0, ← hxm]
      refine (intervalIntegral.sum_integral_adjacent_intervals fun l _ ↦ ?_).symm
      have hxl : x l ≤ x (l + 1) := by dsimp [x]; push_cast; linarith
      exact intervalIntegrable_inner_div_add_sq hg_cont s
        (by rw [min_eq_left hxl]; dsimp [x] at hs ⊢; linarith [hs.1])
    rw [intervalIntegral.integral_congr hinner_sum, intervalIntegral_finset_sum]
    intro l _
    have hxl : x l ≤ x (l + 1) := by dsimp [x]; push_cast; linarith
    exact (continuousOn_inner_div_add_sq hg_cont hxj (by dsimp [x]; positivity)
      hxl).intervalIntegrable_of_Icc hxj
  have hcell_mean : ∀ j l : ℕ,
      (∫ s in x j..x (j + 1), ∫ t in x l..x (l + 1), g s t) = kernelMean a := fun j l ↦ by
    have h1 : x (j + 1) = x j + 1 := by dsimp [x]; push_cast; ring
    have h2 : x (l + 1) = x l + 1 := by dsimp [x]; push_cast; ring
    rw [h1, h2]
    have hsh_in : ∀ s : ℝ,
        (∫ t in x l..(x l + 1), g s t) = ∫ t in (x l + t₀)..(x l + t₀ + 1), a (s + s₀) t :=
      fun s ↦ by
        simpa only [g, add_right_comm] using
          intervalIntegral.integral_comp_add_right (fun t ↦ a (s + s₀) t) t₀ (a := x l)
            (b := x l + 1)
    simp_rw [hsh_in]
    have hsh_out :
        (∫ s in x j..(x j + 1), ∫ t in (x l + t₀)..(x l + t₀ + 1), a (s + s₀) t) =
          ∫ s in (x j + s₀)..(x j + s₀ + 1), ∫ t in (x l + t₀)..(x l + t₀ + 1), a s t := by
      simpa only [add_right_comm] using
        intervalIntegral.integral_comp_add_right
          (fun s ↦ ∫ t in (x l + t₀)..(x l + t₀ + 1), a s t) s₀ (a := x j) (b := x j + 1)
    rw [hsh_out, integral_unit_cell_periodic hper₁ hper₂]
  have hcell_bounds : ∀ j l : ℕ,
      kernelMean a * ((1 : ℝ) / (((j : ℝ) + l + 4) * ((j : ℝ) + l + 5))) ≤
          (∫ s in x j..x (j + 1), ∫ t in x l..x (l + 1), g s t / (s + t) ^ 2) ∧
        (∫ s in x j..x (j + 1), ∫ t in x l..x (l + 1), g s t / (s + t) ^ 2) ≤
          kernelMean a * ((1 : ℝ) / (((j : ℝ) + l + 1) * ((j : ℝ) + l + 2))) := fun j l ↦ by
    have hxj : x j ≤ x (j + 1) := by dsimp [x]; push_cast; linarith
    have hxl : x l ≤ x (l + 1) := by dsimp [x]; push_cast; linarith
    let c_lo : ℝ := (1 : ℝ) / (((j : ℝ) + l + 4) * ((j : ℝ) + l + 5))
    let c_hi : ℝ := (1 : ℝ) / (((j : ℝ) + l + 1) * ((j : ℝ) + l + 2))
    have hint_g_in : ∀ s, IntervalIntegrable (fun t ↦ g s t) volume (x l) (x (l + 1)) := fun s ↦
      (hg_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hint_g_out :
        IntervalIntegrable (fun s ↦ ∫ t in x l..x (l + 1), g s t) volume (x j) (x (j + 1)) :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) hg_cont (x l) (x (l + 1))).intervalIntegrable _ _
    have hint_div_out : IntervalIntegrable
        (fun s ↦ ∫ t in x l..x (l + 1), g s t / (s + t) ^ 2) volume (x j) (x (j + 1)) :=
      (continuousOn_inner_div_add_sq hg_cont hxj (by dsimp [x]; positivity)
        hxl).intervalIntegrable_of_Icc hxj
    constructor
    · rw [← hcell_mean j l, mul_comm, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hxj (hint_g_out.const_mul c_lo) hint_div_out
        fun s hs ↦ ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hxl ((hint_g_in s).const_mul c_lo)
        (intervalIntegrable_inner_div_add_sq hg_cont s
          (by rw [min_eq_left hxl]; dsimp [x] at hs ⊢; linarith [hs.1]))
        fun t ht ↦ ?_
      dsimp only [c_lo, g]
      have hst_pos : 0 < s + t := by dsimp [x] at hs ht; linarith [hs.1, ht.1]
      have hst_hi : s + t ≤ (j : ℝ) + l + 4 := by
        dsimp [x] at hs ht; push_cast at hs ht; linarith [hs.2, ht.2]
      have hden_le : (s + t) ^ 2 ≤ ((j : ℝ) + l + 4) * ((j : ℝ) + l + 5) := by
        have h1 : (s + t) ^ 2 ≤ ((j : ℝ) + l + 4) ^ 2 := pow_le_pow_left₀ hst_pos.le hst_hi 2
        nlinarith
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (ha_nn _ _) (sq_pos_of_pos hst_pos) hden_le
    · rw [← hcell_mean j l, mul_comm, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hxj hint_div_out (hint_g_out.const_mul c_hi)
        fun s hs ↦ ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hxl
        (intervalIntegrable_inner_div_add_sq hg_cont s
          (by rw [min_eq_left hxl]; dsimp [x] at hs ⊢; linarith [hs.1]))
        ((hint_g_in s).const_mul c_hi) fun t ht ↦ ?_
      dsimp only [c_hi, g]
      have hjl_pos : 0 < ((j : ℝ) + l + 1) * ((j : ℝ) + l + 2) := by positivity
      have hst_lo : (j : ℝ) + l + 2 ≤ s + t := by dsimp [x] at hs ht; linarith [hs.1, ht.1]
      have hden_ge : ((j : ℝ) + l + 1) * ((j : ℝ) + l + 2) ≤ (s + t) ^ 2 := by
        have h1 : ((j : ℝ) + l + 2) ^ 2 ≤ (s + t) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hst_lo 2
        nlinarith
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (ha_nn _ _) hjl_pos hden_ge
  rw [hsplit_both]
  constructor
  · have hsum_lb :
        (harmonic (m + 1) : ℝ) - 4 ≤
          ∑ j ∈ Finset.range m, ∑ l ∈ Finset.range m,
            ((1 : ℝ) / (((j : ℝ) + l + 4) * ((j : ℝ) + l + 5))) := by
      have htel : ∀ j : ℕ,
          ∑ l ∈ Finset.range m, ((1 : ℝ) / (((j : ℝ) + l + 4) * ((j : ℝ) + l + 5))) =
            (1 : ℝ) / ((j : ℝ) + 4) - (1 : ℝ) / ((j : ℝ) + m + 4) := fun j ↦ by
        have hterm : ∀ l : ℕ,
            (1 : ℝ) / (((j : ℝ) + l + 4) * ((j : ℝ) + l + 5)) =
              (1 : ℝ) / ((j : ℝ) + (l : ℝ) + 4) -
                (1 : ℝ) / ((j : ℝ) + ((l + 1 : ℕ) : ℝ) + 4) := fun l ↦ by
          have h1 : (j : ℝ) + l + 4 ≠ 0 := by positivity
          have h2 : (j : ℝ) + l + 5 ≠ 0 := by positivity
          push_cast
          rw [show (j : ℝ) + (l + 1) + 4 = (j : ℝ) + l + 5 by ring]
          field_simp [h1, h2]
          ring
        simp_rw [hterm]
        simpa only [Nat.cast_zero, add_zero] using
          Finset.sum_range_sub' (fun l : ℕ ↦ (1 : ℝ) / ((j : ℝ) + (l : ℝ) + 4)) m
      simp_rw [htel, Finset.sum_sub_distrib, sum_range_inv_add_four]
      have htail_le : ∑ j ∈ Finset.range m, ((1 : ℝ) / ((j : ℝ) + m + 4)) ≤ 1 := by
        calc ∑ j ∈ Finset.range m, ((1 : ℝ) / ((j : ℝ) + m + 4))
            ≤ ∑ _j ∈ Finset.range m, ((1 : ℝ) / ((m : ℝ) + 1)) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              exact one_div_le_one_div_of_le (by positivity)
                (by linarith [Nat.cast_nonneg (α := ℝ) j])
          _ = (m : ℝ) / ((m : ℝ) + 1) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
          _ ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hh3 : (harmonic 3 : ℝ) ≤ 3 := by
        rw [harmonic_succ 2, harmonic_succ 1, harmonic_succ 0, harmonic_zero]
        norm_num
      have hhm : (harmonic (m + 1) : ℝ) ≤ (harmonic (m + 3) : ℝ) :=
        harmonic_mono (by omega)
      linarith
    calc kernelMean a * ((harmonic (m + 1) : ℝ) - 4)
        ≤ kernelMean a *
            ∑ j ∈ Finset.range m, ∑ l ∈ Finset.range m,
              ((1 : ℝ) / (((j : ℝ) + l + 4) * ((j : ℝ) + l + 5))) :=
          mul_le_mul_of_nonneg_left hsum_lb hmean_nn
      _ = ∑ j ∈ Finset.range m, ∑ l ∈ Finset.range m,
            kernelMean a * ((1 : ℝ) / (((j : ℝ) + l + 4) * ((j : ℝ) + l + 5))) := by
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ j ∈ Finset.range m, ∑ l ∈ Finset.range m,
            ∫ s in x j..x (j + 1), ∫ t in x l..x (l + 1), g s t / (s + t) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ (hcell_bounds j l).1
  · have hsum_ub :
        ∑ j ∈ Finset.range m, ∑ l ∈ Finset.range m,
            ((1 : ℝ) / (((j : ℝ) + l + 1) * ((j : ℝ) + l + 2))) ≤
          (harmonic (m + 1) : ℝ) := by
      have htel : ∀ j : ℕ,
          ∑ l ∈ Finset.range m, ((1 : ℝ) / (((j : ℝ) + l + 1) * ((j : ℝ) + l + 2))) =
            (1 : ℝ) / ((j : ℝ) + 1) - (1 : ℝ) / ((j : ℝ) + m + 1) := fun j ↦ by
        have hterm : ∀ l : ℕ,
            (1 : ℝ) / (((j : ℝ) + l + 1) * ((j : ℝ) + l + 2)) =
              (1 : ℝ) / ((j : ℝ) + (l : ℝ) + 1) -
                (1 : ℝ) / ((j : ℝ) + ((l + 1 : ℕ) : ℝ) + 1) := fun l ↦ by
          have h1 : (j : ℝ) + l + 1 ≠ 0 := by positivity
          have h2 : (j : ℝ) + l + 2 ≠ 0 := by positivity
          push_cast
          rw [show (j : ℝ) + (l + 1) + 1 = (j : ℝ) + l + 2 by ring]
          field_simp [h1, h2]
          ring
        simp_rw [hterm]
        simpa only [Nat.cast_zero, add_zero] using
          Finset.sum_range_sub' (fun l : ℕ ↦ (1 : ℝ) / ((j : ℝ) + (l : ℝ) + 1)) m
      simp_rw [htel]
      calc ∑ j ∈ Finset.range m, ((1 : ℝ) / ((j : ℝ) + 1) - (1 : ℝ) / ((j : ℝ) + m + 1))
          ≤ ∑ j ∈ Finset.range m, ((1 : ℝ) / ((j : ℝ) + 1)) :=
            Finset.sum_le_sum fun j _ ↦ sub_le_self _ (by positivity)
        _ = (harmonic m : ℝ) := sum_range_inv_add_one m
        _ ≤ (harmonic (m + 1) : ℝ) := harmonic_mono (Nat.le_succ m)
    calc ∑ j ∈ Finset.range m, ∑ l ∈ Finset.range m,
          ∫ s in x j..x (j + 1), ∫ t in x l..x (l + 1), g s t / (s + t) ^ 2
        ≤ ∑ j ∈ Finset.range m, ∑ l ∈ Finset.range m,
            kernelMean a * ((1 : ℝ) / (((j : ℝ) + l + 1) * ((j : ℝ) + l + 2))) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ (hcell_bounds j l).2
      _ = kernelMean a *
            ∑ j ∈ Finset.range m, ∑ l ∈ Finset.range m,
              ((1 : ℝ) / (((j : ℝ) + l + 1) * ((j : ℝ) + l + 2))) := by
          simp_rw [Finset.mul_sum]
      _ ≤ kernelMean a * (harmonic (m + 1) : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_ub hmean_nn

private lemma exists_abs_harmonic_sub_log_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |(harmonic n : ℝ) - Real.log (n : ℝ)| ≤ B := by
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp Real.tendsto_harmonic_sub_log 1 zero_lt_one
  let S : ℝ := ∑ k ∈ Finset.range N₀, |(harmonic k : ℝ) - Real.log (k : ℝ)|
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨S + (|Real.eulerMascheroniConstant| + 1), by positivity, fun n ↦ ?_⟩
  rcases lt_or_ge n N₀ with hn | hn
  · have hmem : n ∈ Finset.range N₀ := Finset.mem_range.mpr hn
    have hle : |(harmonic n : ℝ) - Real.log (n : ℝ)| ≤ S :=
      Finset.single_le_sum (f := fun k : ℕ ↦ |(harmonic k : ℝ) - Real.log (k : ℝ)|)
        (fun _ _ ↦ abs_nonneg _) hmem
    linarith [abs_nonneg Real.eulerMascheroniConstant]
  · have hd := hN₀ n hn
    rw [Real.dist_eq] at hd
    have hle : |(harmonic n : ℝ) - Real.log (n : ℝ)| ≤ |Real.eulerMascheroniConstant| + 1 := by
      calc |(harmonic n : ℝ) - Real.log (n : ℝ)|
          = |((harmonic n : ℝ) - Real.log (n : ℝ) - Real.eulerMascheroniConstant) +
              Real.eulerMascheroniConstant| := by ring_nf
        _ ≤ |(harmonic n : ℝ) - Real.log (n : ℝ) - Real.eulerMascheroniConstant| +
              |Real.eulerMascheroniConstant| := abs_add_le _ _
        _ ≤ 1 + |Real.eulerMascheroniConstant| := by linarith [hd.le]
        _ = |Real.eulerMascheroniConstant| + 1 := add_comm _ _
    linarith

private lemma harmonic_sum_lemma_core {ι : Type*} {l' : Filter ι} {a : ℝ → ℝ → ℝ}
    {ε : ι → ℝ} {N : ι → ℕ} {s₀ t₀ : ι → ℝ} {mu : ℝ}
    (ha_cont : Continuous (Function.uncurry a))
    (ha_nn : ∀ s t, 0 ≤ a s t)
    (hper₁ : ∀ t, Function.Periodic (fun s ↦ a s t) 1)
    (hper₂ : ∀ s, Function.Periodic (fun t ↦ a s t) 1)
    (hε : Tendsto ε l' (𝓝[>] (0 : ℝ)))
    (hN_pos : ∀ᶠ i in l', 1 ≤ N i)
    (hN : Tendsto (fun i ↦ Real.log (N i : ℝ) / |Real.log (ε i)|) l' (𝓝 mu)) :
    Tendsto
      (fun i ↦ (1 / |Real.log (ε i)|) *
        ∫ s in (1 : ℝ)..(N i : ℝ), ∫ t in (1 : ℝ)..(N i : ℝ),
          a (s + s₀ i) (t + t₀ i) / (s + t) ^ 2)
      l' (𝓝 (mu * kernelMean a)) := by
  have hatTop := tendsto_abs_log_atTop hε
  obtain ⟨B, _hB_nn, hB⟩ := exists_abs_harmonic_sub_log_bound
  have hdiff_zero :
      Tendsto (fun i ↦ ((harmonic (N i) : ℝ) - Real.log (N i : ℝ)) / |Real.log (ε i)|)
        l' (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := B).div_atTop hatTop)
    filter_upwards [hε (Ioo_mem_nhdsGT zero_lt_one)] with i hεi
    rw [Real.norm_eq_abs, abs_div, abs_abs]
    exact div_le_div_of_nonneg_right (hB (N i)) (abs_nonneg _)
  have hharm : Tendsto (fun i ↦ (harmonic (N i) : ℝ) / |Real.log (ε i)|) l' (𝓝 mu) := by
    have h1 := hN.add hdiff_zero
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hε (Ioo_mem_nhdsGT zero_lt_one)] with i hεi
    have hne : |Real.log (ε i)| ≠ 0 :=
      abs_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hεi.1 hεi.2.ne)
    field_simp [hne]; ring
  have hub_lim :
      Tendsto (fun i ↦ kernelMean a * ((harmonic (N i) : ℝ) / |Real.log (ε i)|))
        l' (𝓝 (mu * kernelMean a)) := by
    simpa only [mul_comm] using hharm.const_mul (kernelMean a)
  have hlb_lim :
      Tendsto (fun i ↦ kernelMean a * ((harmonic (N i) : ℝ) / |Real.log (ε i)|) -
          (4 * kernelMean a) / |Real.log (ε i)|)
        l' (𝓝 (mu * kernelMean a)) := by
    simpa only [sub_zero] using hub_lim.sub (tendsto_const_nhds.div_atTop hatTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_lim hub_lim ?_ ?_
  · filter_upwards [hN_pos, hε (Ioo_mem_nhdsGT zero_lt_one)] with i hNi hεi
    have habs : 0 < |Real.log (ε i)| :=
      abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hεi.1 hεi.2.ne)
    have hbd := (integral_periodic_inv_sq_bounds_core ha_cont ha_nn hper₁ hper₂ hNi (s₀ i)
      (t₀ i)).1
    have hmul := mul_le_mul_of_nonneg_left hbd (one_div_pos.mpr habs).le
    refine le_trans ?_ hmul
    field_simp [habs.ne']; ring_nf; exact le_rfl
  · filter_upwards [hN_pos, hε (Ioo_mem_nhdsGT zero_lt_one)] with i hNi hεi
    have habs : 0 < |Real.log (ε i)| :=
      abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hεi.1 hεi.2.ne)
    have hbd := (integral_periodic_inv_sq_bounds_core ha_cont ha_nn hper₁ hper₂ hNi (s₀ i)
      (t₀ i)).2
    have hmul := mul_le_mul_of_nonneg_left hbd (one_div_pos.mpr habs).le
    refine hmul.trans ?_
    field_simp [habs.ne']; ring_nf; exact le_rfl

/-- Periodic averaging limit `(1 / |log ε|) ∫_1^{N(ε)} ∫_1^{N(ε)} a(s + s₀, t + t₀) / (s + t)² →
μ ā` when `N(ε) ≥ 1` eventually and `log N(ε) / |log ε| → μ`. -/
theorem harmonic_sum_lemma {ι : Type*} {l' : Filter ι} {a : ℝ → ℝ → ℝ} {α β : ℝ}
    {ε : ι → ℝ} {N : ι → ℕ} {s₀ t₀ : ι → ℝ} {mu : ℝ}
    (ha : IsPeriodicKernel a α β)
    (hε : Tendsto ε l' (𝓝[>] (0 : ℝ)))
    (hN_pos : ∀ᶠ i in l', 1 ≤ N i)
    (hN : Tendsto (fun i ↦ Real.log (N i : ℝ) / |Real.log (ε i)|) l' (𝓝 mu)) :
    Tendsto
      (fun i ↦ (1 / |Real.log (ε i)|) *
        ∫ s in (1 : ℝ)..(N i : ℝ), ∫ t in (1 : ℝ)..(N i : ℝ),
          a (s + s₀ i) (t + t₀ i) / (s + t) ^ 2)
      l' (𝓝 (mu * kernelMean a)) :=
  harmonic_sum_lemma_core ha.continuous ha.nonneg ha.periodic_fst ha.periodic_snd hε hN_pos hN

/-- Variant of `harmonic_sum_lemma` with opposite sign in the second periodic coordinate
`a(s₀ + s, t₀ - t)`. -/
theorem harmonic_sum_lemma_sub_snd {ι : Type*} {l' : Filter ι} {a : ℝ → ℝ → ℝ} {α β : ℝ}
    {ε : ι → ℝ} {N : ι → ℕ} {s₀ t₀ : ι → ℝ} {mu : ℝ}
    (ha : IsPeriodicKernel a α β)
    (hε : Tendsto ε l' (𝓝[>] (0 : ℝ)))
    (hN_pos : ∀ᶠ i in l', 1 ≤ N i)
    (hN : Tendsto (fun i ↦ Real.log (N i : ℝ) / |Real.log (ε i)|) l' (𝓝 mu)) :
    Tendsto
      (fun i ↦ (1 / |Real.log (ε i)|) *
        ∫ s in (1 : ℝ)..(N i : ℝ), ∫ t in (1 : ℝ)..(N i : ℝ),
          a (s₀ i + s) (t₀ i - t) / (s + t) ^ 2)
      l' (𝓝 (mu * kernelMean a)) := by
  let a' : ℝ → ℝ → ℝ := fun s t ↦ a s (-t)
  have ha'_cont : Continuous (Function.uncurry a') :=
    ha.continuous.comp (continuous_fst.prodMk continuous_snd.neg)
  have ha'_nn : ∀ s t, 0 ≤ a' s t := fun s t ↦ ha.nonneg s (-t)
  have ha'_p1 : ∀ t, Function.Periodic (fun s ↦ a' s t) 1 := fun t ↦ ha.periodic_fst (-t)
  have ha'_p2 : ∀ s, Function.Periodic (fun t ↦ a' s t) 1 := fun s t ↦ by
    dsimp [a']
    rw [show -(t + 1) = -t - 1 by ring]
    exact (ha.periodic_snd s).sub_eq (-t)
  have hmean_eq : kernelMean a' = kernelMean a := by
    rw [kernelMean_def, kernelMean_def]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp [a']
    rw [intervalIntegral.integral_comp_neg (fun t ↦ a s t), neg_zero]
    simpa only [neg_add_cancel, zero_add] using
      (ha.periodic_snd s).intervalIntegral_add_eq (-1) 0
  have hcore := harmonic_sum_lemma_core (s₀ := s₀) (t₀ := fun i ↦ -t₀ i)
    ha'_cont ha'_nn ha'_p1 ha'_p2 hε hN_pos hN
  rw [hmean_eq] at hcore
  refine hcore.congr' <| Filter.Eventually.of_forall fun i ↦ ?_
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ intervalIntegral.integral_congr fun t _ ↦ ?_
  dsimp [a']
  rw [add_comm (s₀ i) s, show -(t + -t₀ i) = t₀ i - t by ring]

/-- Real-upper-limit extension of `harmonic_sum_lemma_sub_snd` on `[1, R₁(i)] × [1, R₂(i)]`
when `R₁(i), R₂(i) ≥ 1` eventually and `log R₁(i) / |log ε_i|, log R₂(i) / |log ε_i| → μ`. -/
theorem tendsto_integral_periodicKernel_inv_sq_real_sub_snd {ι : Type*} {l' : Filter ι}
    {a : ℝ → ℝ → ℝ} {α β : ℝ} {ε R₁ R₂ s₀ t₀ : ι → ℝ} {mu : ℝ}
    (ha : IsPeriodicKernel a α β)
    (hε : Tendsto ε l' (𝓝[>] (0 : ℝ)))
    (hR₁_ge : ∀ᶠ i in l', 1 ≤ R₁ i)
    (hR₂_ge : ∀ᶠ i in l', 1 ≤ R₂ i)
    (hR₁_log : Tendsto (fun i ↦ Real.log (R₁ i) / |Real.log (ε i)|) l' (𝓝 mu))
    (hR₂_log : Tendsto (fun i ↦ Real.log (R₂ i) / |Real.log (ε i)|) l' (𝓝 mu)) :
    Tendsto
      (fun i ↦ (1 / |Real.log (ε i)|) *
        ∫ s in (1 : ℝ)..(R₁ i), ∫ t in (1 : ℝ)..(R₂ i),
          a (s₀ i + s) (t₀ i - t) / (s + t) ^ 2)
      l' (𝓝 (mu * kernelMean a)) := by
  have hatTop := tendsto_abs_log_atTop hε
  let N_lo : ι → ℕ := fun i ↦ ⌊min (R₁ i) (R₂ i)⌋₊
  let N_hi : ι → ℕ := fun i ↦ ⌊max (R₁ i) (R₂ i)⌋₊ + 1
  have hN_lo_pos : ∀ᶠ i in l', 1 ≤ N_lo i := by
    filter_upwards [hR₁_ge, hR₂_ge] with i h1 h2
    exact (Nat.le_floor_iff (by linarith [le_min h1 h2])).mpr (by simpa using le_min h1 h2)
  have hN_hi_pos : ∀ᶠ i in l', 1 ≤ N_hi i :=
    Filter.Eventually.of_forall fun i ↦ Nat.le_add_left 1 _
  have hlog_min :
      Tendsto (fun i ↦ Real.log (min (R₁ i) (R₂ i)) / |Real.log (ε i)|) l' (𝓝 mu) := by
    have h1 : Tendsto
        (fun i ↦ min (Real.log (R₁ i) / |Real.log (ε i)|) (Real.log (R₂ i) / |Real.log (ε i)|))
        l' (𝓝 (min mu mu)) := hR₁_log.min hR₂_log
    rw [min_self] at h1
    refine h1.congr' ?_
    filter_upwards [hR₁_ge, hR₂_ge, hε (Ioo_mem_nhdsGT zero_lt_one)] with i hr1 hr2 hεi
    have habs : 0 < |Real.log (ε i)| :=
      abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hεi.1 hεi.2.ne)
    rcases le_total (R₁ i) (R₂ i) with hle | hle
    · rw [min_eq_left hle, min_eq_left]
      exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hle) habs.le
    · rw [min_eq_right hle, min_eq_right]
      exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hle) habs.le
  have hlog_max :
      Tendsto (fun i ↦ Real.log (max (R₁ i) (R₂ i)) / |Real.log (ε i)|) l' (𝓝 mu) := by
    have h1 : Tendsto
        (fun i ↦ max (Real.log (R₁ i) / |Real.log (ε i)|) (Real.log (R₂ i) / |Real.log (ε i)|))
        l' (𝓝 (max mu mu)) := hR₁_log.max hR₂_log
    rw [max_self] at h1
    refine h1.congr' ?_
    filter_upwards [hR₁_ge, hR₂_ge, hε (Ioo_mem_nhdsGT zero_lt_one)] with i hr1 hr2 hεi
    have habs : 0 < |Real.log (ε i)| :=
      abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hεi.1 hεi.2.ne)
    rcases le_total (R₁ i) (R₂ i) with hle | hle
    · rw [max_eq_right hle, max_eq_right]
      exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hle) habs.le
    · rw [max_eq_left hle, max_eq_left]
      exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hle) habs.le
  have hN_lo_log : Tendsto (fun i ↦ Real.log (N_lo i : ℝ) / |Real.log (ε i)|) l' (𝓝 mu) := by
    have hlb_n :
        Tendsto (fun i ↦ Real.log (min (R₁ i) (R₂ i)) / |Real.log (ε i)| -
            Real.log 2 / |Real.log (ε i)|) l' (𝓝 mu) := by
      simpa only [sub_zero] using hlog_min.sub (tendsto_const_nhds.div_atTop hatTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_n hlog_min ?_ ?_
    · filter_upwards [hR₁_ge, hR₂_ge, hN_lo_pos, hε (Ioo_mem_nhdsGT zero_lt_one)] with
        i hr1 hr2 hni hεi
      have habs : 0 < |Real.log (ε i)| :=
        abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hεi.1 hεi.2.ne)
      have hn1 : (1 : ℝ) ≤ (N_lo i : ℝ) := by exact_mod_cast hni
      have hlt : min (R₁ i) (R₂ i) ≤ 2 * (N_lo i : ℝ) := by
        have hfl := (Nat.lt_floor_add_one (min (R₁ i) (R₂ i))).le
        dsimp [N_lo] at hn1 ⊢
        linarith
      have hlog_le : Real.log (min (R₁ i) (R₂ i)) - Real.log 2 ≤ Real.log (N_lo i : ℝ) := by
        have h := Real.log_le_log (by linarith [le_min hr1 hr2]) hlt
        rw [Real.log_mul (by norm_num) (by linarith)] at h
        linarith
      rw [← sub_div]
      exact div_le_div_of_nonneg_right hlog_le habs.le
    · filter_upwards [hR₁_ge, hR₂_ge, hN_lo_pos, hε (Ioo_mem_nhdsGT zero_lt_one)] with
        i hr1 hr2 hni hεi
      have habs : 0 < |Real.log (ε i)| :=
        abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hεi.1 hεi.2.ne)
      have hn_pos : (0 : ℝ) < (N_lo i : ℝ) := by exact_mod_cast hni
      exact div_le_div_of_nonneg_right
        (Real.log_le_log hn_pos (Nat.floor_le (by linarith [le_min hr1 hr2]))) habs.le
  have hN_hi_log : Tendsto (fun i ↦ Real.log (N_hi i : ℝ) / |Real.log (ε i)|) l' (𝓝 mu) := by
    have hub_n :
        Tendsto (fun i ↦ Real.log (max (R₁ i) (R₂ i)) / |Real.log (ε i)| +
            Real.log 2 / |Real.log (ε i)|) l' (𝓝 mu) := by
      simpa only [add_zero] using hlog_max.add (tendsto_const_nhds.div_atTop hatTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlog_max hub_n ?_ ?_
    · filter_upwards [hR₁_ge, hR₂_ge, hε (Ioo_mem_nhdsGT zero_lt_one)] with i hr1 _hr2 hεi
      have habs : 0 < |Real.log (ε i)| :=
        abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hεi.1 hεi.2.ne)
      have hmax1 : 1 ≤ max (R₁ i) (R₂ i) := hr1.trans (le_max_left _ _)
      have hle : max (R₁ i) (R₂ i) ≤ (N_hi i : ℝ) := by
        dsimp [N_hi]; push_cast
        exact (Nat.lt_floor_add_one _).le
      exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hle) habs.le
    · filter_upwards [hR₁_ge, hR₂_ge, hε (Ioo_mem_nhdsGT zero_lt_one)] with i hr1 _hr2 hεi
      have habs : 0 < |Real.log (ε i)| :=
        abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hεi.1 hεi.2.ne)
      have hmax1 : 1 ≤ max (R₁ i) (R₂ i) := hr1.trans (le_max_left _ _)
      have hle : (N_hi i : ℝ) ≤ 2 * max (R₁ i) (R₂ i) := by
        have hfl : (⌊max (R₁ i) (R₂ i)⌋₊ : ℝ) ≤ max (R₁ i) (R₂ i) := Nat.floor_le (by linarith)
        dsimp [N_hi]; push_cast; linarith
      have hlog_le : Real.log (N_hi i : ℝ) ≤ Real.log (max (R₁ i) (R₂ i)) + Real.log 2 := by
        have h := Real.log_le_log (by exact_mod_cast Nat.succ_pos _) hle
        rw [Real.log_mul (by norm_num) (by linarith)] at h
        linarith
      rw [← add_div]
      exact div_le_div_of_nonneg_right hlog_le habs.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (harmonic_sum_lemma_sub_snd (s₀ := s₀) (t₀ := t₀) ha hε hN_lo_pos hN_lo_log)
    (harmonic_sum_lemma_sub_snd (s₀ := s₀) (t₀ := t₀) ha hε hN_hi_pos hN_hi_log) ?_ ?_
  · filter_upwards [hR₁_ge, hR₂_ge, hN_lo_pos] with i hr1 hr2 hni
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hg_cont : Continuous (Function.uncurry fun s t ↦ a (s₀ i + s) (t₀ i - t)) :=
      ha.continuous.comp ((continuous_const.add continuous_fst).prodMk
        (continuous_const.sub continuous_snd))
    exact integral_div_add_sq_mono_box hg_cont (fun _ _ ↦ ha.nonneg _ _) (by positivity)
      (by exact_mod_cast hni)
      ((Nat.floor_le (by linarith [le_min hr1 hr2])).trans (min_le_left _ _))
      (by exact_mod_cast hni)
      ((Nat.floor_le (by linarith [le_min hr1 hr2])).trans (min_le_right _ _))
  · filter_upwards [hR₁_ge, hR₂_ge] with i hr1 hr2
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hg_cont : Continuous (Function.uncurry fun s t ↦ a (s₀ i + s) (t₀ i - t)) :=
      ha.continuous.comp ((continuous_const.add continuous_fst).prodMk
        (continuous_const.sub continuous_snd))
    have hmax_le : max (R₁ i) (R₂ i) ≤ (N_hi i : ℝ) := by
      dsimp [N_hi]; push_cast; exact (Nat.lt_floor_add_one _).le
    exact integral_div_add_sq_mono_box hg_cont (fun _ _ ↦ ha.nonneg _ _) (by positivity)
      hr1 ((le_max_left _ _).trans hmax_le) hr2 ((le_max_right _ _).trans hmax_le)

end HarmonicSumLemma

end Papers.arxiv_2606_08134

end
