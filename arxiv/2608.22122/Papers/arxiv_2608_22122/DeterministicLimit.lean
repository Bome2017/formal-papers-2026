/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Izyumtseva, Wasiur R. KhudaBukhsh, M.
   Gabriela M. Gomes, Grzegorz A. Rempala, "From Individual-Based Stochastic Epidemics to
   Heterogeneous SIR Equations", arXiv:2608.22122v1, https://arxiv.org/abs/2608.22122v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2608_22122.DeterministicODE

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Deterministic Compartmental ODEs, Closed System, and Asymptotics

This module develops the compartmental ODE representation and asymptotic final-state identities
for the deterministic fluid limit `detPressure` (`A`), `detSusceptible` (`s`), `detInfectious`
(`ι`), and `detRemoved` (`r`) of Section 3 of Izyumtseva, KhudaBukhsh, Gomes, and Rempala
(`arXiv:2608.22122`):

- Section 3.1: the coupled ODEs `s' = -τ λ̄(A) s ι`, `ι' = τ λ̄(A) s ι - γ ι`, `r' = γ ι`,
  `A' = τ ι`, together with strict positivity `ι(t) > 0` and `A(t) = τ ∫₀ᵗ ι(u) du`.
- Section 3.3: inversion `A(t) = G⁻¹(s(t) / s₀)` and the closed three-dimensional compartment
  system using `ψ(s / s₀)`.
- Section 3.4: `initialEffectiveReproNumber`, `basicReproNumber`, `ι'(0)`, and the terminal
  values `finalPressure` (`A_∞`), `finalSusceptible` (`s_∞`), and `finalRemoved` (`r_∞`)
  satisfying `A_∞ = (τ / γ) [1 - r₀ - s₀ G(A_∞)]`.

## Main declarations

- `Papers.«arxiv-2608.22122».hasDerivAt_detSusceptible`,
  `Papers.«arxiv-2608.22122».hasDerivAt_detInfectious`,
  `Papers.«arxiv-2608.22122».hasDerivAt_detRemoved`: compartmental ODE system (Section 3.1).
- `Papers.«arxiv-2608.22122».detPressure_eq_susceptibilityLaplaceInv`,
  `Papers.«arxiv-2608.22122».hasDerivAt_detSusceptible_closed`,
  `Papers.«arxiv-2608.22122».hasDerivAt_detInfectious_closed`:
  closed compartment ODEs (Section 3.3).
- `Papers.«arxiv-2608.22122».initialEffectiveReproNumber`,
  `Papers.«arxiv-2608.22122».basicReproNumber`,
  `Papers.«arxiv-2608.22122».finalPressure`, `Papers.«arxiv-2608.22122».finalSusceptible`,
  `Papers.«arxiv-2608.22122».finalRemoved`, and `Papers.«arxiv-2608.22122».finalPressure_eq`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_22122

/-- Derivative identity `A'(t) = τ ι(t)` for `t > 0`. -/
theorem hasDerivAt_detPressure_eq_tau_mul {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 ≤ γ) (hs₀ : 0 ≤ s₀) (hinit : s₀ + r₀ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (detPressure μ τ γ s₀ r₀)
      (τ * detInfectious μ τ γ s₀ r₀ t) t := by
  refine (hasDerivAt_detPressure hμ hm1 hτ.le hγ hs₀ hinit ht).congr_deriv ?_
  rw [detInfectious_def, detSusceptible_def, detRemoved_def]
  field_simp [hτ.ne']
  ring

/-- Right-derivative identity `A'(t) = τ ι(t)` on `[0, ∞)`. -/
theorem hasDerivWithinAt_detPressure_eq_tau_mul {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 ≤ γ) (hs₀ : 0 ≤ s₀) (hinit : s₀ + r₀ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (detPressure μ τ γ s₀ r₀)
      (τ * detInfectious μ τ γ s₀ r₀ t) (Ici 0) t := by
  refine (hasDerivWithinAt_detPressure_Ici hμ hm1 hτ.le hγ hs₀ hinit ht).congr_deriv ?_
  rw [detInfectious_def, detSusceptible_def, detRemoved_def]
  field_simp [hτ.ne']
  ring

/-- Section 3.1: Differential equation `s'(t) = -τ λ̄(A(t)) s(t) ι(t)` for `t > 0`. -/
theorem hasDerivAt_detSusceptible {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 ≤ γ) (hs₀ : 0 < s₀) (hinit : s₀ + r₀ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (detSusceptible μ τ γ s₀ r₀)
      (-τ * tiltedSusceptibilityMean μ (detPressure μ τ γ s₀ r₀ t) *
        detSusceptible μ τ γ s₀ r₀ t * detInfectious μ τ γ s₀ r₀ t) t := by
  have hA := hasDerivAt_detPressure_eq_tau_mul hμ hm1 hτ hγ hs₀.le hinit ht
  have hAnn := detPressure_nonneg hμ hm1 hτ.le hγ hs₀.le hinit ht.le
  have hG : HasDerivWithinAt (susceptibilityLaplace μ)
      (susceptibilityLaplaceDeriv μ (detPressure μ τ γ s₀ r₀ t)) (Ici 0)
      (detPressure μ τ γ s₀ r₀ t) :=
    hasDerivWithinAt_susceptibilityLaplace_Ici hμ hm1 hAnn
  have hmaps : MapsTo (detPressure μ τ γ s₀ r₀) (Ici 0) (Ici 0) :=
    fun s hs ↦ detPressure_nonneg hμ hm1 hτ.le hγ hs₀.le hinit hs
  have hcomp := (hG.comp t hA.hasDerivWithinAt hmaps).hasDerivAt (Ici_mem_nhds ht)
  have hmul := hcomp.const_mul s₀
  refine hmul.congr_deriv ?_
  have hGpos := susceptibilityLaplace_pos hμ hAnn
  rw [tiltedSusceptibilityMean_eq_neg_deriv_div, detSusceptible_def]
  field_simp [hGpos.ne']

/-- Section 3.1: Differential equation `r'(t) = γ ι(t)` for `t > 0`. -/
theorem hasDerivAt_detRemoved {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 ≤ γ) (hs₀ : 0 ≤ s₀) (hinit : s₀ + r₀ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (detRemoved μ τ γ s₀ r₀) (γ * detInfectious μ τ γ s₀ r₀ t) t := by
  have hA := hasDerivAt_detPressure_eq_tau_mul hμ hm1 hτ hγ hs₀ hinit ht
  have hr := (hA.const_mul (γ / τ)).const_add r₀
  refine hr.congr_deriv ?_
  field_simp [hτ.ne']

/-- Section 3.1: Differential equation `ι'(t) = τ λ̄(A(t)) s(t) ι(t) - γ ι(t)` for `t > 0`. -/
theorem hasDerivAt_detInfectious {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 ≤ γ) (hs₀ : 0 < s₀) (hinit : s₀ + r₀ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (detInfectious μ τ γ s₀ r₀)
      (τ * tiltedSusceptibilityMean μ (detPressure μ τ γ s₀ r₀ t) *
        detSusceptible μ τ γ s₀ r₀ t * detInfectious μ τ γ s₀ r₀ t -
        γ * detInfectious μ τ γ s₀ r₀ t) t := by
  have hs := hasDerivAt_detSusceptible hμ hm1 hτ hγ hs₀ hinit ht
  have hr := hasDerivAt_detRemoved hμ hm1 hτ hγ hs₀.le hinit ht
  have hι := ((hasDerivAt_const t (1 : ℝ)).sub hs).sub hr
  refine hι.congr_deriv ?_
  ring

/-- Continuity of `detInfectious` on `[0, ∞)`. -/
theorem continuousOn_detInfectious {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 ≤ γ) (hs₀ : 0 ≤ s₀) (hinit : s₀ + r₀ ≤ 1) :
    ContinuousOn (detInfectious μ τ γ s₀ r₀) (Ici 0) := by
  have hA_c := continuousOn_detPressure hμ hm1 hτ hγ hs₀ (r₀ := r₀)
  have hG_c := continuousOn_susceptibilityLaplace hμ hm1
  have hmaps : MapsTo (detPressure μ τ γ s₀ r₀) (Ici 0) (Ici 0) :=
    fun s hs ↦ detPressure_nonneg hμ hm1 hτ hγ hs₀ hinit hs
  have hs_c : ContinuousOn (detSusceptible μ τ γ s₀ r₀) (Ici 0) :=
    continuousOn_const.mul (hG_c.comp hA_c hmaps)
  have hr_c : ContinuousOn (detRemoved μ τ γ s₀ r₀) (Ici 0) :=
    continuousOn_const.add (continuousOn_const.mul hA_c)
  exact (continuousOn_const.sub hs_c).sub hr_c

/-- Strict positivity `0 < ι(t)` for all `t ≥ 0` when `ι₀ = 1 - s₀ - r₀ > 0`. -/
theorem detInfectious_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 ≤ γ) (hs₀ : 0 < s₀) (hι₀ : 0 < 1 - s₀ - r₀)
    {t : ℝ} (ht : 0 ≤ t) :
    0 < detInfectious μ τ γ s₀ r₀ t := by
  have hinit : s₀ + r₀ ≤ 1 := by linarith
  by_cases ht0 : t = 0
  · subst ht0
    simpa [detInfectious_zero hμ hm1 hτ.le hγ hs₀.le r₀] using hι₀
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    let q : ℝ → ℝ := fun s ↦ γ - τ * tiltedSusceptibilityMean μ (detPressure μ τ γ s₀ r₀ s) *
      detSusceptible μ τ γ s₀ r₀ s
    have hq_cont : ContinuousOn q (Icc 0 t) := by
      have hA_c : ContinuousOn (detPressure μ τ γ s₀ r₀) (Icc 0 t) :=
        (continuousOn_detPressure hμ hm1 hτ.le hγ hs₀.le (r₀ := r₀)).mono Icc_subset_Ici_self
      have hmaps : MapsTo (detPressure μ τ γ s₀ r₀) (Icc 0 t) (Ici 0) :=
        fun s hs ↦ detPressure_nonneg hμ hm1 hτ.le hγ hs₀.le hinit hs.1
      have hlam_c := (continuousOn_tiltedSusceptibilityMean hμ hm1).comp hA_c hmaps
      have hs_c : ContinuousOn (detSusceptible μ τ γ s₀ r₀) (Icc 0 t) :=
        continuousOn_const.mul ((continuousOn_susceptibilityLaplace hμ hm1).comp hA_c hmaps)
      exact continuousOn_const.sub ((continuousOn_const.mul hlam_c).mul hs_c)
    let f : ℝ → ℝ := fun s ↦ Real.exp (∫ u in (0 : ℝ)..s, q u) * detInfectious μ τ γ s₀ r₀ s
    have hf_cont : ContinuousOn f (Icc 0 t) := by
      have hint_c : ContinuousOn (fun s ↦ ∫ u in (0 : ℝ)..s, q u) (Icc 0 t) :=
        (intervalIntegral.continuousOn_primitive_interval'
          (hq_cont.intervalIntegrable_of_Icc ht) left_mem_uIcc).mono
          (by rw [uIcc_of_le ht])
      exact (Real.continuous_exp.comp_continuousOn hint_c).mul
        ((continuousOn_detInfectious hμ hm1 hτ.le hγ hs₀.le hinit).mono Icc_subset_Ici_self)
    have hf_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt f 0 s := by
      intro s hs
      have hint_d : HasDerivAt (fun r ↦ ∫ u in (0 : ℝ)..r, q u) (q s) s := by
        refine intervalIntegral.integral_hasDerivAt_right
          ((hq_cont.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
          ((hq_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
          (hq_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
      have hι_d := hasDerivAt_detInfectious hμ hm1 hτ hγ hs₀ hinit hs.1
      refine (hint_d.exp.mul hι_d).congr_deriv ?_
      dsimp only [q]
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hf_cont hf_deriv
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    have heq : f t = f 0 := by linarith
    have hf0 : f 0 = 1 - s₀ - r₀ := by
      simp [f, detInfectious_zero hμ hm1 hτ.le hγ hs₀.le r₀]
    rw [hf0] at heq
    have hexp_pos : 0 < Real.exp (∫ u in (0 : ℝ)..t, q u) := Real.exp_pos _
    nlinarith

/-- Strict monotonicity of `A(t)` on `[0, ∞)` when `s₀ > 0` and `ι₀ > 0`. -/
theorem strictMonoOn_detPressure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 ≤ γ) (hs₀ : 0 < s₀) (hι₀ : 0 < 1 - s₀ - r₀) :
    StrictMonoOn (detPressure μ τ γ s₀ r₀) (Ici 0) := by
  have hinit : s₀ + r₀ ≤ 1 := by linarith
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (continuousOn_detPressure hμ hm1 hτ.le hγ hs₀.le (r₀ := r₀))
    (f' := fun t ↦ τ * detInfectious μ τ γ s₀ r₀ t)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Ici] at ht
    exact (hasDerivAt_detPressure_eq_tau_mul hμ hm1 hτ hγ hs₀.le hinit ht).hasDerivWithinAt
  · rw [interior_Ici] at ht
    exact mul_pos hτ (detInfectious_pos hμ hm1 hτ hγ hs₀ hι₀ ht.le)

/-- Integral identity `A(t) = τ ∫₀ᵗ ι(u) du` for `t ≥ 0`. -/
theorem detPressure_eq_integral_infectious {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 ≤ γ) (hs₀ : 0 ≤ s₀) (hinit : s₀ + r₀ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    detPressure μ τ γ s₀ r₀ t = τ * ∫ u in (0 : ℝ)..t, detInfectious μ τ γ s₀ r₀ u := by
  have hcont : ContinuousOn (detPressure μ τ γ s₀ r₀) (Icc 0 t) :=
    (continuousOn_detPressure hμ hm1 hτ.le hγ hs₀).mono Icc_subset_Ici_self
  have hd : ∀ s ∈ Ioo 0 t, HasDerivAt (detPressure μ τ γ s₀ r₀)
      (τ * detInfectious μ τ γ s₀ r₀ s) s :=
    fun s hs ↦ hasDerivAt_detPressure_eq_tau_mul hμ hm1 hτ hγ hs₀ hinit hs.1
  have hint : IntervalIntegrable (fun u ↦ τ * detInfectious μ τ γ s₀ r₀ u) volume 0 t :=
    ((continuousOn_const.mul (continuousOn_detInfectious hμ hm1 hτ.le hγ hs₀ hinit)).mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont hd hint
  rw [detPressure_zero hμ hm1 hτ.le hγ hs₀ r₀, sub_zero,
    intervalIntegral.integral_const_mul] at hftc
  exact hftc.symm

/-- Section 3.3: For `p₀ = μ.real {0} < 1`, `s(t) / s₀ ∈ (p₀, 1]` for all `t ≥ 0`. -/
theorem detSusceptible_div_mem_Ioc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ) (hp0 : μ.real {0} < 1)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 ≤ γ) (hs₀ : 0 < s₀) (hinit : s₀ + r₀ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    detSusceptible μ τ γ s₀ r₀ t / s₀ ∈ Ioc (μ.real {0}) 1 := by
  have hAnn := detPressure_nonneg hμ hm1 hτ hγ hs₀.le hinit ht
  have hdiv : detSusceptible μ τ γ s₀ r₀ t / s₀ =
      susceptibilityLaplace μ (detPressure μ τ γ s₀ r₀ t) := by
    rw [detSusceptible_def]
    field_simp [hs₀.ne']
  rw [hdiv]
  refine ⟨?_, susceptibilityLaplace_le_one hμ hAnn⟩
  have hlim := tendsto_susceptibilityLaplace_atTop hμ
  obtain ⟨b, hb_gt⟩ := (eventually_gt_atTop (detPressure μ τ γ s₀ r₀ t)).exists
  have hb0 : 0 ≤ b := le_trans hAnn hb_gt.le
  have hstrict := susceptibilityLaplace_strictAntiOn hμ hp0 hAnn hb0 hb_gt
  have hge : μ.real {0} ≤ susceptibilityLaplace μ b := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop b] with c hc
    exact susceptibilityLaplace_antitoneOn hμ hb0 (le_trans hb0 hc) hc
  exact lt_of_le_of_lt hge hstrict

/-- Section 3.3 (`main.tex:523`): Cumulative-pressure elimination `A(t) = G⁻¹(s(t) / s₀)` for
`t ≥ 0` when `p₀ = μ.real {0} < 1`. -/
theorem detPressure_eq_susceptibilityLaplaceInv {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ) (hp0 : μ.real {0} < 1)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 ≤ γ) (hs₀ : 0 < s₀) (hinit : s₀ + r₀ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    detPressure μ τ γ s₀ r₀ t =
      susceptibilityLaplaceInv μ (detSusceptible μ τ γ s₀ r₀ t / s₀) := by
  have hAnn := detPressure_nonneg hμ hm1 hτ hγ hs₀.le hinit ht
  have hdiv : detSusceptible μ τ γ s₀ r₀ t / s₀ =
      susceptibilityLaplace μ (detPressure μ τ γ s₀ r₀ t) := by
    rw [detSusceptible_def]
    field_simp [hs₀.ne']
  rw [hdiv, susceptibilityLaplaceInv_susceptibilityLaplace hμ hp0 hAnn]

/-- Section 3.3: Closed compartment equation `s'(t) = -τ ψ(s(t)/s₀) s(t) ι(t)` for `t > 0`. -/
theorem hasDerivAt_detSusceptible_closed {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ) (hp0 : μ.real {0} < 1)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 ≤ γ) (hs₀ : 0 < s₀) (hinit : s₀ + r₀ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (detSusceptible μ τ γ s₀ r₀)
      (-τ * compartmentIncidenceCoeff μ (detSusceptible μ τ γ s₀ r₀ t / s₀) *
        detSusceptible μ τ γ s₀ r₀ t * detInfectious μ τ γ s₀ r₀ t) t := by
  have hAnn := detPressure_nonneg hμ hm1 hτ.le hγ hs₀.le hinit ht.le
  have hdiv : detSusceptible μ τ γ s₀ r₀ t / s₀ =
      susceptibilityLaplace μ (detPressure μ τ γ s₀ r₀ t) := by
    rw [detSusceptible_def]
    field_simp [hs₀.ne']
  rw [hdiv, compartmentIncidenceCoeff_comp_susceptibilityLaplace hμ hp0 hAnn]
  exact hasDerivAt_detSusceptible hμ hm1 hτ hγ hs₀ hinit ht

/-- Section 3.3: Closed compartment equation `ι'(t) = τ ψ(s(t)/s₀) s(t) ι(t) - γ ι(t)`
for `t > 0`. -/
theorem hasDerivAt_detInfectious_closed {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ) (hp0 : μ.real {0} < 1)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 ≤ γ) (hs₀ : 0 < s₀) (hinit : s₀ + r₀ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (detInfectious μ τ γ s₀ r₀)
      (τ * compartmentIncidenceCoeff μ (detSusceptible μ τ γ s₀ r₀ t / s₀) *
        detSusceptible μ τ γ s₀ r₀ t * detInfectious μ τ γ s₀ r₀ t -
        γ * detInfectious μ τ γ s₀ r₀ t) t := by
  have hAnn := detPressure_nonneg hμ hm1 hτ.le hγ hs₀.le hinit ht.le
  have hdiv : detSusceptible μ τ γ s₀ r₀ t / s₀ =
      susceptibilityLaplace μ (detPressure μ τ γ s₀ r₀ t) := by
    rw [detSusceptible_def]
    field_simp [hs₀.ne']
  rw [hdiv, compartmentIncidenceCoeff_comp_susceptibilityLaplace hμ hp0 hAnn]
  exact hasDerivAt_detInfectious hμ hm1 hτ hγ hs₀ hinit ht

/-- Section 3.4: Initial effective reproduction number `R_eff(0) = τ s₀ 𝔼[Λ] / γ`. -/
@[expose] noncomputable def initialEffectiveReproNumber (τ γ s₀ : ℝ) (μ : Measure ℝ) : ℝ :=
  τ * s₀ * (∫ x, x ∂μ) / γ

/-- Definitional unfolding of `initialEffectiveReproNumber`. -/
theorem initialEffectiveReproNumber_def (τ γ s₀ : ℝ) (μ : Measure ℝ) :
    initialEffectiveReproNumber τ γ s₀ μ = τ * s₀ * (∫ x, x ∂μ) / γ :=
  rfl

/-- Section 3.4: Basic reproduction number `R₀ = τ 𝔼[Λ] / γ`. -/
@[expose] noncomputable def basicReproNumber (τ γ : ℝ) (μ : Measure ℝ) : ℝ :=
  τ * (∫ x, x ∂μ) / γ

/-- Definitional unfolding of `basicReproNumber`. -/
theorem basicReproNumber_def (τ γ : ℝ) (μ : Measure ℝ) :
    basicReproNumber τ γ μ = τ * (∫ x, x ∂μ) / γ :=
  rfl

/-- Section 3.4: Initial derivative `ι'(0) = (τ s₀ 𝔼[Λ] - γ) ι₀` on `[0, ∞)`. -/
theorem hasDerivWithinAt_detInfectious_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 ≤ γ) (hs₀ : 0 ≤ s₀) (hinit : s₀ + r₀ ≤ 1) :
    HasDerivWithinAt (detInfectious μ τ γ s₀ r₀)
      ((τ * s₀ * (∫ x, x ∂μ) - γ) * (1 - s₀ - r₀)) (Ici 0) 0 := by
  have hA := hasDerivWithinAt_detPressure_eq_tau_mul hμ hm1 hτ hγ hs₀ hinit le_rfl
  rw [detInfectious_zero hμ hm1 hτ.le hγ hs₀ r₀] at hA
  have hG0 : HasDerivWithinAt (susceptibilityLaplace μ)
      (susceptibilityLaplaceDeriv μ (detPressure μ τ γ s₀ r₀ 0)) (Ici 0)
      (detPressure μ τ γ s₀ r₀ 0) := by
    rw [detPressure_zero hμ hm1 hτ.le hγ hs₀ r₀]
    exact hasDerivWithinAt_susceptibilityLaplace_Ici hμ hm1 le_rfl
  have hmaps : MapsTo (detPressure μ τ γ s₀ r₀) (Ici 0) (Ici 0) :=
    fun s hs ↦ detPressure_nonneg hμ hm1 hτ.le hγ hs₀ hinit hs
  have hs_d := (hG0.comp 0 hA hmaps).const_mul s₀
  rw [detPressure_zero hμ hm1 hτ.le hγ hs₀ r₀, susceptibilityLaplaceDeriv_zero] at hs_d
  have hr_d := (hA.const_mul (γ / τ)).const_add r₀
  have hι_d := ((hasDerivWithinAt_const (0 : ℝ) (Ici 0) (1 : ℝ)).sub hs_d).sub hr_d
  refine hι_d.congr_deriv ?_
  field_simp [hτ.ne']
  ring

/-- Terminal cumulative infection pressure `A_∞ = sup_{t ≥ 0} A(t)`. -/
@[expose] noncomputable def finalPressure (μ : Measure ℝ) (τ γ s₀ r₀ : ℝ) : ℝ :=
  sSup (detPressure μ τ γ s₀ r₀ '' Ici 0)

/-- Definitional unfolding of `finalPressure`. -/
theorem finalPressure_def (μ : Measure ℝ) (τ γ s₀ r₀ : ℝ) :
    finalPressure μ τ γ s₀ r₀ = sSup (detPressure μ τ γ s₀ r₀ '' Ici 0) :=
  rfl

/-- Terminal susceptible fraction `s_∞ = s₀ G(A_∞)`. -/
@[expose] noncomputable def finalSusceptible (μ : Measure ℝ) (τ γ s₀ r₀ : ℝ) : ℝ :=
  s₀ * susceptibilityLaplace μ (finalPressure μ τ γ s₀ r₀)

/-- Definitional unfolding of `finalSusceptible`. -/
theorem finalSusceptible_def (μ : Measure ℝ) (τ γ s₀ r₀ : ℝ) :
    finalSusceptible μ τ γ s₀ r₀ = s₀ * susceptibilityLaplace μ (finalPressure μ τ γ s₀ r₀) :=
  rfl

/-- Terminal removed fraction `r_∞ = r₀ + (γ / τ) A_∞`. -/
@[expose] noncomputable def finalRemoved (μ : Measure ℝ) (τ γ s₀ r₀ : ℝ) : ℝ :=
  r₀ + (γ / τ) * finalPressure μ τ γ s₀ r₀

/-- Definitional unfolding of `finalRemoved`. -/
theorem finalRemoved_def (μ : Measure ℝ) (τ γ s₀ r₀ : ℝ) :
    finalRemoved μ τ γ s₀ r₀ = r₀ + (γ / τ) * finalPressure μ τ γ s₀ r₀ :=
  rfl

/-- Convergence `A(t) → A_∞` as `t → ∞`. -/
theorem tendsto_detPressure_atTop {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hs₀ : 0 < s₀) (hι₀ : 0 < 1 - s₀ - r₀) :
    Tendsto (detPressure μ τ γ s₀ r₀) atTop (𝓝 (finalPressure μ τ γ s₀ r₀)) := by
  have hmonoOn := (strictMonoOn_detPressure hμ hm1 hτ hγ.le hs₀ hι₀).monotoneOn
  let g : ℝ → ℝ := fun t ↦ detPressure μ τ γ s₀ r₀ (max t 0)
  have hg_mono : Monotone g :=
    fun a b hab ↦ hmonoOn (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
  have hrange : Set.range g = detPressure μ τ γ s₀ r₀ '' Ici 0 := by
    ext x
    simp only [Set.mem_range, Set.mem_image, mem_Ici, g]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨max t 0, le_max_right t 0, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, by rw [max_eq_left ht]⟩
  have hbdd : BddAbove (Set.range g) := by
    rw [hrange]
    refine ⟨τ * (1 - r₀) / γ, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact detPressure_le hμ hm1 hτ.le hγ hs₀.le (by linarith) ht
  have hlim_g := tendsto_atTop_ciSup hg_mono hbdd
  rw [iSup, hrange] at hlim_g
  refine hlim_g.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simp [g, max_eq_left ht]

/-- Positivity `0 < A_∞` and upper bound `A_∞ ≤ τ (1 - r₀) / γ`. -/
theorem finalPressure_pos_and_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hs₀ : 0 < s₀) (hι₀ : 0 < 1 - s₀ - r₀) :
    0 < finalPressure μ τ γ s₀ r₀ ∧
      finalPressure μ τ γ s₀ r₀ ≤ τ * (1 - r₀) / γ := by
  have hbdd : BddAbove (detPressure μ τ γ s₀ r₀ '' Ici 0) := by
    refine ⟨τ * (1 - r₀) / γ, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact detPressure_le hμ hm1 hτ.le hγ hs₀.le (by linarith) ht
  have hstrict := strictMonoOn_detPressure hμ hm1 hτ hγ.le hs₀ hι₀
  have hA0 : detPressure μ τ γ s₀ r₀ 0 = 0 := detPressure_zero hμ hm1 hτ.le hγ.le hs₀.le r₀
  have hA1 : 0 < detPressure μ τ γ s₀ r₀ 1 := by
    rw [← hA0]
    exact hstrict (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) zero_lt_one
  refine ⟨lt_of_lt_of_le hA1 (le_csSup hbdd ⟨1, mem_Ici.mpr zero_le_one, rfl⟩), ?_⟩
  refine csSup_le (Set.Nonempty.image _ ⟨0, mem_Ici.mpr le_rfl⟩) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact detPressure_le hμ hm1 hτ.le hγ hs₀.le (by linarith) ht

/-- Convergence `ι(t) → 0` as `t → ∞`. -/
theorem tendsto_detInfectious_atTop {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hs₀ : 0 < s₀) (hι₀ : 0 < 1 - s₀ - r₀) :
    Tendsto (detInfectious μ τ γ s₀ r₀) atTop (𝓝 0) := by
  have hinit : s₀ + r₀ ≤ 1 := by linarith
  have hA_lim := tendsto_detPressure_atTop hμ hm1 hτ hγ hs₀ hι₀
  have hA_pos := (finalPressure_pos_and_le hμ hm1 hτ hγ hs₀ hι₀).1
  have hG_cont : ContinuousAt (susceptibilityLaplace μ) (finalPressure μ τ γ s₀ r₀) :=
    (continuousOn_susceptibilityLaplace hμ hm1).continuousAt (Ici_mem_nhds hA_pos)
  let Lι : ℝ := 1 - s₀ * susceptibilityLaplace μ (finalPressure μ τ γ s₀ r₀) -
    (r₀ + (γ / τ) * finalPressure μ τ γ s₀ r₀)
  have hι_lim : Tendsto (detInfectious μ τ γ s₀ r₀) atTop (𝓝 Lι) := by
    have hs_lim : Tendsto (detSusceptible μ τ γ s₀ r₀) atTop
        (𝓝 (s₀ * susceptibilityLaplace μ (finalPressure μ τ γ s₀ r₀))) :=
      tendsto_const_nhds.mul (hG_cont.tendsto.comp hA_lim)
    have hr_lim : Tendsto (detRemoved μ τ γ s₀ r₀) atTop
        (𝓝 (r₀ + (γ / τ) * finalPressure μ τ γ s₀ r₀)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hA_lim)
    exact (tendsto_const_nhds.sub hs_lim).sub hr_lim
  have hLι_nn : 0 ≤ Lι := by
    refine ge_of_tendsto hι_lim ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (detInfectious_pos hμ hm1 hτ hγ.le hs₀ hι₀ ht).le
  have hLι0 : Lι = 0 := by
    refine le_antisymm ?_ hLι_nn
    by_contra hgt
    push Not at hgt
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hι_lim.eventually (Ioi_mem_nhds (half_lt_self hgt)))
    let t₁ : ℝ := max T₀ 0
    have ht₁0 : 0 ≤ t₁ := le_max_right T₀ 0
    let Δ : ℝ := (2 * (finalPressure μ τ γ s₀ r₀ + 1)) / (τ * Lι)
    have hΔpos : 0 < Δ := div_pos (by linarith) (mul_pos hτ hgt)
    let t₂ : ℝ := t₁ + Δ
    have ht₂0 : 0 ≤ t₂ := by linarith
    have hA_t₁ := detPressure_eq_integral_infectious hμ hm1 hτ hγ.le hs₀.le hinit ht₁0
    have hA_t₂ := detPressure_eq_integral_infectious hμ hm1 hτ hγ.le hs₀.le hinit ht₂0
    have hint_cont : ContinuousOn (detInfectious μ τ γ s₀ r₀) (Icc 0 t₂) :=
      (continuousOn_detInfectious hμ hm1 hτ.le hγ.le hs₀.le hinit).mono Icc_subset_Ici_self
    have hsplit : (∫ u in (0 : ℝ)..t₂, detInfectious μ τ γ s₀ r₀ u) =
        (∫ u in (0 : ℝ)..t₁, detInfectious μ τ γ s₀ r₀ u) +
          (∫ u in t₁..t₂, detInfectious μ τ γ s₀ r₀ u) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hint_cont.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc ht₁0)
        ((hint_cont.mono (Icc_subset_Icc_left ht₁0)).intervalIntegrable_of_Icc
          (by linarith))).symm
    have hlow : (Lι / 2) * Δ ≤ ∫ u in t₁..t₂, detInfectious μ τ γ s₀ r₀ u := by
      have hconst : ∫ _ in t₁..t₂, (Lι / 2) = (Lι / 2) * Δ := by
        simp only [intervalIntegral.integral_const, smul_eq_mul, t₂, add_sub_cancel_left]
        ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        ((hint_cont.mono (Icc_subset_Icc_left ht₁0)).intervalIntegrable_of_Icc (by linarith)) ?_
      intro u hu
      exact (hT₀ u ((le_max_left T₀ 0).trans hu.1)).le
    have hA_t₁_nn : 0 ≤ detPressure μ τ γ s₀ r₀ t₁ :=
      detPressure_nonneg hμ hm1 hτ.le hγ.le hs₀.le hinit ht₁0
    have hA_t₂_le : detPressure μ τ γ s₀ r₀ t₂ ≤ finalPressure μ τ γ s₀ r₀ := by
      have hbdd : BddAbove (detPressure μ τ γ s₀ r₀ '' Ici 0) := by
        refine ⟨τ * (1 - r₀) / γ, ?_⟩
        rintro _ ⟨t, ht, rfl⟩
        exact detPressure_le hμ hm1 hτ.le hγ hs₀.le (by linarith) ht
      exact le_csSup hbdd ⟨t₂, mem_Ici.mpr ht₂0, rfl⟩
    have hprod : τ * ((Lι / 2) * Δ) = finalPressure μ τ γ s₀ r₀ + 1 := by
      dsimp only [Δ]
      field_simp [hτ.ne', hgt.ne']
    nlinarith
  rwa [hLι0] at hι_lim

/-- Terminal susceptible convergence `s(t) → s_∞` as `t → ∞`. -/
theorem tendsto_detSusceptible_atTop {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hs₀ : 0 < s₀) (hι₀ : 0 < 1 - s₀ - r₀) :
    Tendsto (detSusceptible μ τ γ s₀ r₀) atTop (𝓝 (finalSusceptible μ τ γ s₀ r₀)) := by
  have hA_lim := tendsto_detPressure_atTop hμ hm1 hτ hγ hs₀ hι₀
  have hA_pos := (finalPressure_pos_and_le hμ hm1 hτ hγ hs₀ hι₀).1
  have hG_cont : ContinuousAt (susceptibilityLaplace μ) (finalPressure μ τ γ s₀ r₀) :=
    (continuousOn_susceptibilityLaplace hμ hm1).continuousAt (Ici_mem_nhds hA_pos)
  exact tendsto_const_nhds.mul (hG_cont.tendsto.comp hA_lim)

/-- Terminal removed convergence `r(t) → r_∞` as `t → ∞`. -/
theorem tendsto_detRemoved_atTop {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hs₀ : 0 < s₀) (hι₀ : 0 < 1 - s₀ - r₀) :
    Tendsto (detRemoved μ τ γ s₀ r₀) atTop (𝓝 (finalRemoved μ τ γ s₀ r₀)) :=
  tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_detPressure_atTop hμ hm1 hτ hγ hs₀ hι₀))

/-- Final-size equation `A_∞ = (τ / γ) [1 - r₀ - s₀ G(A_∞)]` (Section 3.4). -/
theorem finalPressure_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hs₀ : 0 < s₀) (hι₀ : 0 < 1 - s₀ - r₀) :
    finalPressure μ τ γ s₀ r₀ =
      (τ / γ) * (1 - r₀ - s₀ * susceptibilityLaplace μ (finalPressure μ τ γ s₀ r₀)) := by
  have hA_lim := tendsto_detPressure_atTop hμ hm1 hτ hγ hs₀ hι₀
  have hA_pos := (finalPressure_pos_and_le hμ hm1 hτ hγ hs₀ hι₀).1
  have hG_cont : ContinuousAt (susceptibilityLaplace μ) (finalPressure μ τ γ s₀ r₀) :=
    (continuousOn_susceptibilityLaplace hμ hm1).continuousAt (Ici_mem_nhds hA_pos)
  have hι_lim : Tendsto (detInfectious μ τ γ s₀ r₀) atTop
      (𝓝 (1 - s₀ * susceptibilityLaplace μ (finalPressure μ τ γ s₀ r₀) -
        (r₀ + (γ / τ) * finalPressure μ τ γ s₀ r₀))) := by
    have hs_lim : Tendsto (detSusceptible μ τ γ s₀ r₀) atTop
        (𝓝 (s₀ * susceptibilityLaplace μ (finalPressure μ τ γ s₀ r₀))) :=
      tendsto_const_nhds.mul (hG_cont.tendsto.comp hA_lim)
    have hr_lim : Tendsto (detRemoved μ τ γ s₀ r₀) atTop
        (𝓝 (r₀ + (γ / τ) * finalPressure μ τ γ s₀ r₀)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hA_lim)
    exact (tendsto_const_nhds.sub hs_lim).sub hr_lim
  have heq0 := tendsto_nhds_unique hι_lim (tendsto_detInfectious_atTop hμ hm1 hτ hγ hs₀ hι₀)
  field_simp [hτ.ne', hγ.ne'] at heq0 ⊢
  linarith

end Papers.arxiv_2608_22122
