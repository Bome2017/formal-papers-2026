module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esther D. Gutiérrez, Alexander López, R. K.
   Singh, Sébastien Fumeron, Malte Henkel, Trifce Sandev, "Heterogeneous diffusion with
   recruitment and mortality", arXiv:2610.08022 (v1), https://arxiv.org/abs/2610.08022v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_08022.Defs

import Papers.arxiv_2610_08022.FirstPassage

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Topology.Order.Compact

/-!
# Mean First-Passage Time and Optimal Mortality Rate

Finiteness, lower bounds, asymptotic coercivity, continuity, and existence of an optimal
mortality rate `μ* > 0` minimizing the mean first-passage time `<T>(χ μ, μ)` at fixed
recruitment-to-mortality ratio `χ = λ / μ > 0` ("mortality-assisted search").

## Main declarations

* `integrableOn_drmSurvival`, `drmMfpt_pos`: integrability of `S_{λ,μ}(t)` on `(0, ∞)` and strict
  positivity of `<T>`.
* `drmMfpt_ge_inv_effectiveDecay`: analytical lower bound `<T> ≥ (1 - P_μ) / (λ P_μ)`.
* `tendsto_drmMfpt_fixed_ratio_nhdsGT_zero`, `tendsto_drmMfpt_fixed_ratio_atTop`: divergence of
  `<T>(χ μ, μ)` as `μ → 0⁺` and `μ → ∞` for fixed `χ > 0`.
* `continuousOn_drmMfpt_fixed_ratio`: continuity of `μ ↦ <T>(χ μ, μ)` on `(0, ∞)`.
* `exists_optimal_mortality_rate`, `exists_optimal_mortality_rate_spatial`: existence of an optimal
  mortality rate `μ* > 0` minimizing `<T>(χ μ, μ)` in effective and physical coordinates.

## Source correspondence

* Section 4: Eq. (20) and optimal mortality rate `μ*` at fixed recruitment-to-mortality ratio
  `χ = λ / μ` (Fig. 3).
* Section 5: Epidemiological interpretation in physical coordinates `(x₀, L, α)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_08022

open MeasureTheory Set Filter Topology

private lemma intervalIntegrable_one_sub_mortalSurvival {Dα mu dy t : ℝ}
    (hD : 0 < Dα) (hmu : 0 < mu) (hdy : 0 < dy) (ht : 0 ≤ t) :
    IntervalIntegrable (fun s : ℝ ↦ 1 - mortalSurvival Dα mu dy s) volume 0 t := by
  let g : ℝ → ℝ := fun s ↦ if 0 < s then 1 - mortalSurvival Dα mu dy s else 0
  have hcont : ContinuousOn g (Icc 0 t) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · have hg0 : g 0 = 0 := ite_eq_right (lt_irrefl 0)
      have h0 : Tendsto (fun u : ℝ ↦ 1 - mortalSurvival Dα mu dy u)
          (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_mortalSurvival_nhdsGT_zero hD hmu hdy)
      have hIoi : ContinuousWithinAt g (Ioi 0) 0 := by
        rw [ContinuousWithinAt, hg0]
        exact h0.congr'
          (by filter_upwards [self_mem_nhdsWithin] with u hu; exact (ite_eq_left hu).symm)
      exact (continuousWithinAt_Ioi_iff_Ici.mp hIoi).mono fun u hu ↦ hu.1
    · refine ContinuousAt.continuousWithinAt ?_
      have hev : ∀ᶠ u in 𝓝 s, g u = 1 - mortalSurvival Dα mu dy u := by
        filter_upwards [Ioi_mem_nhds hs_pos] with u hu
        exact ite_eq_left hu
      exact ((hasDerivAt_mortalSurvival hD hmu hs_pos).const_sub 1).continuousAt
        |>.congr_of_eventuallyEq hev
  exact (hcont.intervalIntegrable_of_Icc ht).congr fun s hs ↦ by
    rw [uIoc_of_le ht] at hs
    exact ite_eq_left hs.1

private lemma drmSurvival_le_one {Dα lam mu dy t : ℝ}
    (hD : 0 < Dα) (hlam : 0 ≤ lam) (hmu : 0 < mu) (hdy : 0 < dy) (ht : 0 < t) :
    drmSurvival Dα lam mu dy t ≤ 1 := by
  have h0 : drmSurvival Dα 0 mu dy t = mortalSurvival Dα mu dy t := by
    simp [drmSurvival_def]
  calc
    drmSurvival Dα lam mu dy t ≤ drmSurvival Dα 0 mu dy t :=
      drmSurvival_anti_lam hD hmu hdy ht hlam
    _ = mortalSurvival Dα mu dy t := h0
    _ ≤ 1 := (mortalSurvival_lt_one hD hmu hdy ht).le

private lemma drmSurvival_measurable {Dα lam mu dy : ℝ}
    (hD : 0 < Dα) (hmu : 0 < mu) (hdy : 0 < dy) :
    AEStronglyMeasurable (drmSurvival Dα lam mu dy) (volume.restrict (Ioi (0 : ℝ))) := by
  have hcont : ContinuousOn (drmSurvival Dα lam mu dy) (Ioi (0 : ℝ)) :=
    fun t ht ↦ (hasDerivAt_drmSurvival hD hmu hdy ht).continuousAt.continuousWithinAt
  exact hcont.aestronglyMeasurable measurableSet_Ioi

private lemma exists_exp_tail_bound {Dα lam mu dy : ℝ}
    (hD : 0 < Dα) (hlam : 0 < lam) (hmu : 0 < mu) (hdy : 0 < dy) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
      drmSurvival Dα lam mu dy t ≤ Real.exp (-(effectiveDecayRate Dα lam mu dy / 2) * t) := by
  have hleff_pos : 0 < effectiveDecayRate Dα lam mu dy := by
    rw [effectiveDecayRate_def, mortalArrivalProb_def]; positivity
  have hev := (tendsto_neg_log_drmSurvival_div hD hlam hmu hdy).eventually
    (Ioi_mem_nhds (half_lt_self hleff_pos))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨T₁, hT₁⟩ := hev
  refine ⟨max T₁ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) ht
  have hlt := hT₁ t (le_trans (le_max_left _ _) ht)
  rw [← Real.exp_log (drmSurvival_pos (lam := lam) hD hmu hdy ht_pos)]
  refine Real.exp_le_exp.mpr ?_
  have hmul : (effectiveDecayRate Dα lam mu dy / 2) * t <
      -Real.log (drmSurvival Dα lam mu dy t) :=
    (lt_div_iff₀ ht_pos).mp hlt
  linarith

/-- Full survival `S_{λ,μ}(t)` is integrable on `(0, ∞)` for `D_α, λ, μ, Δy > 0`. -/
theorem integrableOn_drmSurvival {Dα lam mu dy : ℝ}
    (hD : 0 < Dα) (hlam : 0 < lam) (hmu : 0 < mu) (hdy : 0 < dy) :
    IntegrableOn (drmSurvival Dα lam mu dy) (Ioi (0 : ℝ)) := by
  obtain ⟨T₀, hT₀, hbound⟩ := exists_exp_tail_bound hD hlam hmu hdy
  have hsplit : Ioi (0 : ℝ) = Ioc 0 T₀ ∪ Ioi T₀ := (Ioc_union_Ioi_eq_Ioi hT₀.le).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono'
      ((drmSurvival_measurable hD hmu hdy).mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (drmSurvival_pos hD hmu hdy ht.1).le]
    exact drmSurvival_le_one hD hlam.le hmu hdy ht.1
  · have hleff_pos : 0 < effectiveDecayRate Dα lam mu dy := by
      rw [effectiveDecayRate_def, mortalArrivalProb_def]; positivity
    have hexp_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(effectiveDecayRate Dα lam mu dy / 2) * t))
        (Ioi T₀) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hleff_pos)) 0).mono_set
        (Ioi_subset_Ioi hT₀.le)
    refine hexp_int.mono' ((drmSurvival_measurable hD hmu hdy).mono_set (Ioi_subset_Ioi hT₀.le)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (drmSurvival_pos hD hmu hdy (lt_trans hT₀ ht)).le]
    exact hbound t ht.le

/-- Strict positivity `0 < <T>` of the mean first-passage time for `D_α, λ, μ, Δy > 0`. -/
theorem drmMfpt_pos {Dα lam mu dy : ℝ}
    (hD : 0 < Dα) (hlam : 0 < lam) (hmu : 0 < mu) (hdy : 0 < dy) :
    0 < drmMfpt Dα lam mu dy := by
  rw [drmMfpt_def]
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
    (integrableOn_drmSurvival hD hlam hmu hdy)).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (drmSurvival_pos hD hmu hdy ht).le
  · have hsub : Ioi (0 : ℝ) ⊆ Function.support (drmSurvival Dα lam mu dy) ∩ Ioi 0 :=
      fun t ht ↦ ⟨(drmSurvival_pos hD hmu hdy ht).ne', ht⟩
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)

private lemma one_sub_mortalSurvival_le_arrival {Dα mu dy s : ℝ}
    (hD : 0 < Dα) (hmu : 0 < mu) (hdy : 0 < dy) (hs : 0 < s) :
    1 - mortalSurvival Dα mu dy s ≤ mortalArrivalProb Dα mu dy := by
  linarith [mortalSurvival_ge_limit hD hmu hdy hs]

private lemma drmSurvival_ge_plateau_exp {Dα lam mu dy t : ℝ}
    (hD : 0 < Dα) (hlam : 0 ≤ lam) (hmu : 0 < mu) (hdy : 0 < dy) (ht : 0 < t) :
    (1 - mortalArrivalProb Dα mu dy) * Real.exp (-effectiveDecayRate Dα lam mu dy * t) ≤
      drmSurvival Dα lam mu dy t := by
  rw [drmSurvival_def, effectiveDecayRate_def]
  have hint_le : (∫ t' in (0 : ℝ)..t, (1 - mortalSurvival Dα mu dy t')) ≤
      mortalArrivalProb Dα mu dy * t := by
    rw [intervalIntegral.integral_of_le ht.le]
    have h1 : (∫ t' in Ioc (0 : ℝ) t, (1 - mortalSurvival Dα mu dy t')) ≤
        ∫ _ in Ioc (0 : ℝ) t, mortalArrivalProb Dα mu dy := by
      refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        measurableSet_Ioc fun s hs ↦ one_sub_mortalSurvival_le_arrival hD hmu hdy hs.1
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
        (intervalIntegrable_one_sub_mortalSurvival hD hmu hdy ht.le)
    simpa [setIntegral_const, Real.volume_real_Ioc_of_le ht.le, sub_zero, smul_eq_mul, mul_comm]
      using h1
  calc
    (1 - mortalArrivalProb Dα mu dy) * Real.exp (-(lam * mortalArrivalProb Dα mu dy) * t)
      ≤ mortalSurvival Dα mu dy t * Real.exp (-(lam * mortalArrivalProb Dα mu dy) * t) :=
        mul_le_mul_of_nonneg_right (mortalSurvival_ge_limit hD hmu hdy ht) (Real.exp_pos _).le
    _ ≤ mortalSurvival Dα mu dy t *
          Real.exp (-lam * ∫ t' in (0 : ℝ)..t, (1 - mortalSurvival Dα mu dy t')) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
          (mortalSurvival_pos hD hmu hdy ht).le

/-- Analytical lower bound `<T> ≥ (1 - P_μ) / (λ P_μ)` on the mean first-passage time. -/
theorem drmMfpt_ge_inv_effectiveDecay {Dα lam mu dy : ℝ}
    (hD : 0 < Dα) (hlam : 0 < lam) (hmu : 0 < mu) (hdy : 0 < dy) :
    (1 - mortalArrivalProb Dα mu dy) / effectiveDecayRate Dα lam mu dy ≤
      drmMfpt Dα lam mu dy := by
  rw [drmMfpt_def]
  have hleff_pos : 0 < effectiveDecayRate Dα lam mu dy := by
    rw [effectiveDecayRate_def, mortalArrivalProb_def]; positivity
  have hint_exp :
      (∫ t in Ioi (0 : ℝ),
        (1 - mortalArrivalProb Dα mu dy) * Real.exp (-effectiveDecayRate Dα lam mu dy * t)) =
      (1 - mortalArrivalProb Dα mu dy) / effectiveDecayRate Dα lam mu dy := by
    rw [integral_const_mul]
    have hpow : (fun t : ℝ ↦ Real.exp (-effectiveDecayRate Dα lam mu dy * t)) =
        fun t : ℝ ↦ Real.exp (-effectiveDecayRate Dα lam mu dy * t ^ (1 : ℝ)) := by
      ext t; simp
    rw [hpow, integral_exp_neg_mul_rpow one_pos hleff_pos]
    have hexp1 : (-1 / 1 : ℝ) = -1 := by norm_num
    have hgam2 : (1 / 1 + 1 : ℝ) = 2 := by norm_num
    rw [hexp1, hgam2, Real.rpow_neg_one, Real.Gamma_two]
    ring
  rw [← hint_exp]
  refine setIntegral_mono_on ?_ (integrableOn_drmSurvival hD hlam hmu hdy) measurableSet_Ioi ?_
  · exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hleff_pos) 0).const_mul _
  · intro t ht
    exact drmSurvival_ge_plateau_exp hD hlam.le hmu hdy ht

/-- High-mortality divergence: for fixed `χ = λ / μ > 0`, `lim_{μ → ∞} <T>(χ μ, μ) = ∞`. -/
theorem tendsto_drmMfpt_fixed_ratio_atTop {Dα chi dy : ℝ}
    (hD : 0 < Dα) (hchi : 0 < chi) (hdy : 0 < dy) :
    Tendsto (fun mu : ℝ ↦ drmMfpt Dα (chi * mu) mu dy) atTop atTop := by
  set c := dy / Real.sqrt Dα
  have hc : 0 < c := div_pos hdy (Real.sqrt_pos.mpr hD)
  have hlim_aux : Tendsto (fun mu : ℝ ↦ (Real.exp (c * Real.sqrt mu) - 1) / (chi * mu))
      atTop atTop := by
    have hcomp : Tendsto (fun u : ℝ ↦ (Real.exp (c * u) - 1) / (chi * u ^ 2)) atTop atTop := by
      have h1 : Tendsto (fun u : ℝ ↦ Real.exp (c * u) / (c * u) ^ 2) atTop atTop :=
        (Real.tendsto_exp_div_pow_atTop 2).comp (Tendsto.const_mul_atTop hc tendsto_id)
      have h2 : Tendsto (fun u : ℝ ↦ (c ^ 2 / chi) * (Real.exp (c * u) / (c * u) ^ 2) +
          (-(1 / (chi * u ^ 2)))) atTop atTop := by
        refine Tendsto.atTop_add (C := 0) (Tendsto.const_mul_atTop (by positivity) h1) ?_
        have hzero : Tendsto (fun u : ℝ ↦ 1 / (chi * u ^ 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (Tendsto.const_mul_atTop hchi (tendsto_pow_atTop (by decide : 2 ≠ 0)))
        simpa using hzero.neg
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      field_simp [hc.ne', hchi.ne', hu.ne']
      ring
    refine (hcomp.comp Real.tendsto_sqrt_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with mu hmu
    simp [Real.sq_sqrt hmu]
  refine tendsto_atTop_mono' atTop ?_ hlim_aux
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with mu hmu
  have hlb := drmMfpt_ge_inv_effectiveDecay (Dα := Dα) (dy := dy) hD (mul_pos hchi hmu) hmu hdy
  have hrew : (1 - mortalArrivalProb Dα mu dy) / effectiveDecayRate Dα (chi * mu) mu dy =
      (Real.exp (c * Real.sqrt mu) - 1) / (chi * mu) := by
    rw [effectiveDecayRate_def, mortalArrivalProb_def]
    have harg : dy * Real.sqrt (mu / Dα) = c * Real.sqrt mu := by
      dsimp [c]
      rw [Real.sqrt_div hmu.le]
      ring
    have harg_neg : -dy * Real.sqrt (mu / Dα) = -(c * Real.sqrt mu) := by linarith
    rw [harg_neg, Real.exp_neg]
    have hexp_ne : Real.exp (c * Real.sqrt mu) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hchi.ne', hmu.ne', hexp_ne]
  rwa [hrew] at hlb

private lemma integrableOn_freeSurvival_Ioc {Dα dy R : ℝ}
    (hD : 0 < Dα) (hdy : 0 < dy) :
    IntegrableOn (freeSurvival Dα dy) (Ioc 0 R) := by
  refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono' ?_ ?_
  · have hcont : ContinuousOn (freeSurvival Dα dy) (Ioi (0 : ℝ)) :=
      fun t ht ↦ (hasDerivAt_freeSurvival hD ht).continuousAt.continuousWithinAt
    exact (hcont.aestronglyMeasurable measurableSet_Ioi).mono_set Ioc_subset_Ioi_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (freeSurvival_pos hD hdy ht.1).le]
    exact (freeSurvival_lt_one Dα dy t ht.1).le

private lemma tendsto_setIntegral_freeSurvival_atTop {Dα dy : ℝ}
    (hD : 0 < Dα) (hdy : 0 < dy) :
    Tendsto (fun R : ℝ ↦ ∫ t in Ioc (0 : ℝ) R, freeSurvival Dα dy t) atTop atTop := by
  set a := dy ^ 2 / (4 * Dα)
  have ha : 0 < a := by positivity
  set k := (2 / Real.sqrt Real.pi * Real.exp (-1)) * (dy / Real.sqrt (4 * Dα))
  have hk : 0 < k := by positivity
  have hgrow : Tendsto (fun R : ℝ ↦ 2 * k * (Real.sqrt R - Real.sqrt a)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity)
      (Tendsto.atTop_add Real.tendsto_sqrt_atTop tendsto_const_nhds)
  refine tendsto_atTop_mono' atTop ?_ hgrow
  filter_upwards [eventually_ge_atTop a] with R hR
  have hR_pos : 0 < R := lt_of_lt_of_le ha hR
  rw [← intervalIntegral.integral_of_le hR_pos.le]
  have hint_0R : IntervalIntegrable (freeSurvival Dα dy) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR_pos.le).mpr
      (integrableOn_freeSurvival_Ioc hD hdy)
  have hint_0a : IntervalIntegrable (freeSurvival Dα dy) volume 0 a :=
    hint_0R.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hR_pos.le]; exact ⟨ha.le, hR⟩))
  have hint_aR : IntervalIntegrable (freeSurvival Dα dy) volume a R :=
    hint_0R.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hR_pos.le]; exact ⟨ha.le, hR⟩))
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_0a hint_aR]
  have h1_nonneg : 0 ≤ ∫ t in (0 : ℝ)..a, freeSurvival Dα dy t :=
    intervalIntegral.integral_nonneg ha.le fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp
      · exact (freeSurvival_pos hD hdy ht_pos).le
  have h2_ge : 2 * k * (Real.sqrt R - Real.sqrt a) ≤ ∫ t in a..R, freeSurvival Dα dy t := by
    have hftc : (∫ t in a..R, k * t ^ (-(1 / 2 : ℝ))) = 2 * k * (Real.sqrt R - Real.sqrt a) := by
      have hd : ∀ t ∈ uIcc a R, HasDerivAt (fun s : ℝ ↦ 2 * k * s ^ (1 / 2 : ℝ))
          (k * t ^ (-(1 / 2 : ℝ))) t := by
        intro t ht
        rw [uIcc_of_le hR] at ht
        have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
        convert (Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).const_mul (2 * k) using 1
        have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
        rw [hexp]
        ring
      have hcont : ContinuousOn (fun t : ℝ ↦ k * t ^ (-(1 / 2 : ℝ))) (uIcc a R) := by
        intro t ht
        rw [uIcc_of_le hR] at ht
        have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
        exact ((Real.continuousAt_rpow_const t (-(1 / 2 : ℝ))
          (Or.inl ht_pos.ne')).const_mul k).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable,
        Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
      ring
    rw [← hftc]
    refine intervalIntegral.integral_mono_on hR ?_ hint_aR fun t ht ↦ ?_
    · have hcont : ContinuousOn (fun t : ℝ ↦ k * t ^ (-(1 / 2 : ℝ))) (Icc a R) := by
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
        exact ((Real.continuousAt_rpow_const t (-(1 / 2 : ℝ))
          (Or.inl ht_pos.ne')).const_mul k).continuousWithinAt
      exact hcont.intervalIntegrable_of_Icc hR
    · have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
      set z := dy / Real.sqrt (4 * Dα * t)
      have hz_pos : 0 < z := by dsimp [z]; positivity
      have hz_le_one : z ≤ 1 := by
        dsimp [z]
        rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
        have hsq_le : dy ^ 2 ≤ 4 * Dα * t := by
          have : a * (4 * Dα) ≤ t * (4 * Dα) := mul_le_mul_of_nonneg_right ht.1 (by positivity)
          dsimp [a] at this
          have h4D : (4 * Dα) ≠ 0 := by positivity
          field_simp [h4D] at this
          linarith
        calc
          dy = Real.sqrt (dy ^ 2) := (Real.sqrt_sq hdy.le).symm
          _ ≤ Real.sqrt (4 * Dα * t) := Real.sqrt_le_sqrt hsq_le
      have herf_ge : (2 / Real.sqrt Real.pi * Real.exp (-1)) * z ≤ TauCeti.Real.erf z := by
        rw [TauCeti.Real.erf_def]
        have hconst : (2 / Real.sqrt Real.pi * Real.exp (-1)) * z =
            2 / Real.sqrt Real.pi * ∫ _ in (0 : ℝ)..z, Real.exp (-1) := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
        rw [hconst]
        refine mul_le_mul_of_nonneg_left
          (intervalIntegral.integral_mono_on hz_pos.le
            (intervalIntegrable_const (c := Real.exp (-1)))
            ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-s ^ 2)).intervalIntegrable 0 z)
            fun s hs ↦ Real.exp_le_exp.mpr ?_) (by positivity)
        have hs1 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2, hz_le_one]
        linarith
      rw [freeSurvival_of_pos Dα dy ht_pos]
      refine le_trans ?_ herf_ge
      dsimp [k, z]
      rw [Real.sqrt_mul (by positivity) t, Real.rpow_neg ht_pos.le, ← Real.sqrt_eq_rpow]
      have hsqt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
      have hsqD : Real.sqrt (4 * Dα) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hsqt, hsqD]
      exact le_rfl
  linarith

/-- Low-mortality divergence: for fixed `χ = λ / μ > 0`, `lim_{μ → 0⁺} <T>(χ μ, μ) = ∞`. -/
theorem tendsto_drmMfpt_fixed_ratio_nhdsGT_zero {Dα chi dy : ℝ}
    (hD : 0 < Dα) (hchi : 0 < chi) (hdy : 0 < dy) :
    Tendsto (fun mu : ℝ ↦ drmMfpt Dα (chi * mu) mu dy) (nhdsWithin 0 (Ioi 0)) atTop := by
  rw [tendsto_atTop]
  intro M
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp
    ((tendsto_setIntegral_freeSurvival_atTop hD hdy).eventually (eventually_gt_atTop (max M 1)))
  set R₀ := max R 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbase : max M 1 < ∫ t in Ioc (0 : ℝ) R₀, freeSurvival Dα dy t := hR R₀ (le_max_left _ _)
  have hbase_pos : 0 < ∫ t in Ioc (0 : ℝ) R₀, freeSurvival Dα dy t :=
    lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right M 1)) hbase.le
  set I₀ := ∫ t in Ioc (0 : ℝ) R₀, freeSurvival Dα dy t
  set δ := (1 - M / I₀) / (chi * R₀)
  have hδ : 0 < δ := by
    have hlt1 : M / I₀ < 1 := (div_lt_one hbase_pos).mpr (lt_of_le_of_lt (le_max_left M 1) hbase)
    dsimp [δ]
    positivity
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Iio_mem_nhds hδ] with mu hmu_lt hmu_mem
  have hmu : 0 < mu := hmu_mem
  have hlam : 0 < chi * mu := mul_pos hchi hmu
  rw [drmMfpt_def]
  have hsub : Ioc (0 : ℝ) R₀ ⊆ Ioi (0 : ℝ) := Ioc_subset_Ioi_self
  have hge_trunc : (∫ t in Ioc (0 : ℝ) R₀, drmSurvival Dα (chi * mu) mu dy t) ≤
      ∫ t in Ioi (0 : ℝ), drmSurvival Dα (chi * mu) mu dy t := by
    refine setIntegral_mono_set (integrableOn_drmSurvival hD hlam hmu hdy) ?_
      (Eventually.of_forall fun x hx ↦ hsub hx)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (drmSurvival_pos hD hmu hdy ht).le
  have hpointwise : ∀ t ∈ Ioc (0 : ℝ) R₀,
      freeSurvival Dα dy t * Real.exp (-(chi * mu * R₀)) ≤
        drmSurvival Dα (chi * mu) mu dy t := by
    intro t ht
    rw [drmSurvival_def]
    have hint_le : (∫ t' in (0 : ℝ)..t, (1 - mortalSurvival Dα mu dy t')) ≤ R₀ := by
      rw [intervalIntegral.integral_of_le ht.1.le]
      have h1 : (∫ t' in Ioc (0 : ℝ) t, (1 - mortalSurvival Dα mu dy t')) ≤
          ∫ _ in Ioc (0 : ℝ) t, (1 : ℝ) := by
        refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          measurableSet_Ioc fun s hs ↦ by linarith [mortalSurvival_pos hD hmu hdy hs.1]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp
          (intervalIntegrable_one_sub_mortalSurvival hD hmu hdy ht.1.le)
      simp only [setIntegral_const, Real.volume_real_Ioc_of_le ht.1.le, sub_zero, smul_eq_mul,
        mul_one] at h1
      exact le_trans h1 ht.2
    calc
      freeSurvival Dα dy t * Real.exp (-(chi * mu * R₀))
        ≤ mortalSurvival Dα mu dy t * Real.exp (-(chi * mu * R₀)) :=
          mul_le_mul_of_nonneg_right (freeSurvival_le_mortalSurvival hD hmu.le hdy ht.1)
            (Real.exp_pos _).le
      _ ≤ mortalSurvival Dα mu dy t *
            Real.exp (-(chi * mu) * ∫ t' in (0 : ℝ)..t, (1 - mortalSurvival Dα mu dy t')) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
            (mortalSurvival_pos hD hmu hdy ht.1).le
  have hint_lb : I₀ * Real.exp (-(chi * mu * R₀)) ≤
      ∫ t in Ioc (0 : ℝ) R₀, drmSurvival Dα (chi * mu) mu dy t := by
    dsimp [I₀]
    rw [← integral_mul_const]
    exact setIntegral_mono_on ((integrableOn_freeSurvival_Ioc hD hdy).mul_const _)
      ((integrableOn_drmSurvival hD hlam hmu hdy).mono_set hsub) measurableSet_Ioc hpointwise
  have hexp_ge : 1 - chi * mu * R₀ ≤ Real.exp (-(chi * mu * R₀)) := by
    linarith [Real.add_one_le_exp (-(chi * mu * R₀))]
  have hmu_bound : chi * mu * R₀ < 1 - M / I₀ := by
    have h1 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hmu_lt hchi) hR₀_pos
    dsimp [δ] at h1
    have hcr : chi * R₀ ≠ 0 := by positivity
    have hdiv : (1 - M / I₀) / (chi * R₀) * (chi * R₀) = 1 - M / I₀ := by
      field_simp [hcr]
    linarith
  have hM_le : M ≤ I₀ * Real.exp (-(chi * mu * R₀)) := by
    have h1 : M / I₀ ≤ Real.exp (-(chi * mu * R₀)) := by linarith
    have h2 := (div_le_iff₀ hbase_pos).mp h1
    linarith [mul_comm I₀ (Real.exp (-(chi * mu * R₀)))]
  linarith

private lemma tendsto_freeFptDensity_nhdsGT_zero {Dα dy : ℝ}
    (hD : 0 < Dα) (hdy : 0 < dy) :
    Tendsto (freeFptDensity Dα dy) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  have hinv : Tendsto (fun u : ℝ ↦ dy / Real.sqrt (4 * Dα * u)) (nhdsWithin 0 (Ioi 0)) atTop := by
    have hsq : Tendsto (fun u : ℝ ↦ Real.sqrt (4 * Dα * u))
        (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont0 : Continuous (fun u : ℝ ↦ Real.sqrt (4 * Dα * u)) := by fun_prop
        have h0 := (hcont0.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
        simpa using h0
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) hD) hu)
    exact tendsto_const_nhds.pos_mul_atTop hdy hsq.inv_tendsto_nhdsGT_zero
  have hpoly : Tendsto (fun z : ℝ ↦ (4 * Dα * z ^ 3 / (Real.sqrt Real.pi * dy ^ 2)) *
      Real.exp (-(z ^ 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun z : ℝ ↦ Real.exp (z ^ 2) / (z ^ 2) ^ 2) atTop atTop :=
      (Real.tendsto_exp_div_pow_atTop 2).comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
    have h2 : Tendsto (fun z : ℝ ↦ (4 * Dα / (Real.sqrt Real.pi * dy ^ 2)) * (1 / z) /
        (Real.exp (z ^ 2) / (z ^ 2) ^ 2)) atTop (𝓝 0) := by
      have hz : Tendsto (fun z : ℝ ↦ (4 * Dα / (Real.sqrt Real.pi * dy ^ 2)) * (1 / z))
          atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id |>.const_mul
          (4 * Dα / (Real.sqrt Real.pi * dy ^ 2))
      have hdiv := hz.div_atTop h1
      refine hdiv.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      have h3 : z ^ 3 / (z ^ 2) ^ 2 = 1 / z := by field_simp [hz.ne']
      ring
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    rw [Real.exp_neg]
    field_simp [hz.ne', (Real.exp_pos (z ^ 2)).ne', hdy.ne',
      (Real.sqrt_pos.mpr Real.pi_pos).ne']
  refine (hpoly.comp hinv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu_pos : 0 < u := hu
  rw [Function.comp_apply, freeFptDensity_def]
  have hsq4 : Real.sqrt (4 * Dα * u) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq_eq : Real.sqrt (4 * Real.pi * Dα * u ^ 3) =
      Real.sqrt Real.pi * u * Real.sqrt (4 * Dα * u) := by
    have h1 : 4 * Real.pi * Dα * u ^ 3 = Real.pi * u ^ 2 * (4 * Dα * u) := by ring
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_mul Real.pi_pos.le,
      Real.sqrt_sq hu_pos.le]
  have hexp_eq : -((dy / Real.sqrt (4 * Dα * u)) ^ 2) = -(dy ^ 2) / (4 * Dα * u) := by
    rw [div_pow, Real.sq_sqrt (by positivity), neg_div]
  rw [hsq_eq, hexp_eq]
  have hsq4_sq : Real.sqrt (4 * Dα * u) ^ 2 = 4 * Dα * u := Real.sq_sqrt (by positivity)
  calc 4 * Dα * (dy / Real.sqrt (4 * Dα * u)) ^ 3 / (Real.sqrt Real.pi * dy ^ 2) *
        Real.exp (-(dy ^ 2) / (4 * Dα * u))
      = 4 * Dα * dy ^ 3 /
          (Real.sqrt Real.pi * dy ^ 2 * Real.sqrt (4 * Dα * u) ^ 2 * Real.sqrt (4 * Dα * u)) *
          Real.exp (-(dy ^ 2) / (4 * Dα * u)) := by
        rw [div_pow]
        ring
    _ = dy / (Real.sqrt Real.pi * u * Real.sqrt (4 * Dα * u)) *
          Real.exp (-(dy ^ 2) / (4 * Dα * u)) := by
        rw [hsq4_sq]
        field_simp [hu_pos.ne', hsq4, hdy.ne', hD.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']

private lemma mortalSurvival_mono_mu {Dα dy t mu₁ mu₂ : ℝ}
    (hD : 0 < Dα) (hmu₁ : 0 < mu₁) (hmu₁₂ : mu₁ ≤ mu₂) (hdy : 0 < dy) (ht : 0 < t) :
    mortalSurvival Dα mu₁ dy t ≤ mortalSurvival Dα mu₂ dy t := by
  have hmu₂ : 0 < mu₂ := lt_of_lt_of_le hmu₁ hmu₁₂
  rw [mortalSurvival_eq_one_sub_integral hD hmu₁ hdy ht,
    mortalSurvival_eq_one_sub_integral hD hmu₂ hdy ht]
  suffices h : (∫ t' in (0 : ℝ)..t, Real.exp (-mu₂ * t') * freeFptDensity Dα dy t') ≤
      ∫ t' in (0 : ℝ)..t, Real.exp (-mu₁ * t') * freeFptDensity Dα dy t' by linarith
  have hint_fn (m : ℝ) :
      IntervalIntegrable (fun t' : ℝ ↦ Real.exp (-m * t') * freeFptDensity Dα dy t')
        volume 0 t := by
    let g : ℝ → ℝ := fun s ↦ if 0 < s then Real.exp (-m * s) * freeFptDensity Dα dy s else 0
    have hcont : ContinuousOn g (Icc 0 t) := by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · have hg0 : g 0 = 0 := ite_eq_right (lt_irrefl 0)
        have hexp1 : Tendsto (fun u : ℝ ↦ Real.exp (-m * u)) (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
          have hc : Continuous (fun u : ℝ ↦ Real.exp (-m * u)) := by fun_prop
          have h1 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
            (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
          simpa using h1
        have h0 : Tendsto (fun u : ℝ ↦ Real.exp (-m * u) * freeFptDensity Dα dy u)
            (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
          simpa using hexp1.mul (tendsto_freeFptDensity_nhdsGT_zero hD hdy)
        have hIoi : ContinuousWithinAt g (Ioi 0) 0 := by
          rw [ContinuousWithinAt, hg0]
          exact h0.congr'
            (by filter_upwards [self_mem_nhdsWithin] with u hu; exact (ite_eq_left hu).symm)
        exact (continuousWithinAt_Ioi_iff_Ici.mp hIoi).mono fun u hu ↦ hu.1
      · refine ContinuousAt.continuousWithinAt ?_
        have hev : ∀ᶠ u in 𝓝 s, g u = Real.exp (-m * u) * freeFptDensity Dα dy u := by
          filter_upwards [Ioi_mem_nhds hs_pos] with u hu
          exact ite_eq_left hu
        have hfn : (fun u : ℝ ↦ Real.exp (-m * u) * freeFptDensity Dα dy u) =
            fun u : ℝ ↦ Real.exp (-m * u) *
              (dy / Real.sqrt (4 * Real.pi * Dα * u ^ 3) *
                Real.exp (-(dy ^ 2) / (4 * Dα * u))) := by
          ext u; rw [freeFptDensity_def]
        have hcont_at :
            ContinuousAt (fun u : ℝ ↦ Real.exp (-m * u) * freeFptDensity Dα dy u) s := by
          rw [hfn]; fun_prop (disch := positivity)
        exact hcont_at.congr_of_eventuallyEq hev
    exact (hcont.intervalIntegrable_of_Icc ht.le).congr fun s hs ↦ by
      rw [uIoc_of_le ht.le] at hs
      exact ite_eq_left hs.1
  refine intervalIntegral.integral_mono_on ht.le (hint_fn mu₂) (hint_fn mu₁) fun s hs ↦ ?_
  have hf_nonneg : 0 ≤ freeFptDensity Dα dy s := by
    rw [freeFptDensity_def]; positivity
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hs.1])) hf_nonneg

private lemma continuousOn_mortalSurvival_mu {Dα dy t : ℝ} :
    ContinuousOn (fun mu : ℝ ↦ mortalSurvival Dα mu dy t) (Ioi (0 : ℝ)) := by
  rcases le_or_gt t 0 with ht | ht
  · have hfn : (fun m : ℝ ↦ mortalSurvival Dα m dy t) = fun _ : ℝ ↦ (1 : ℝ) := by
      ext m; exact mortalSurvival_of_nonpos Dα m dy ht
    rw [hfn]
    exact continuousOn_const
  · intro mu _
    have hfn : (fun m : ℝ ↦ mortalSurvival Dα m dy t) = fun m : ℝ ↦
        1 - (1 / 2) * Real.exp (-dy * Real.sqrt (m / Dα)) *
            TauCeti.Real.erfc (dy / Real.sqrt (4 * Dα * t) - Real.sqrt (m * t)) -
          (1 / 2) * Real.exp (dy * Real.sqrt (m / Dα)) *
            TauCeti.Real.erfc (dy / Real.sqrt (4 * Dα * t) + Real.sqrt (m * t)) := by
      ext m; exact mortalSurvival_of_pos Dα m dy ht
    rw [hfn]
    have herfc := TauCeti.Real.continuous_erfc
    have h1 : ContinuousAt (fun m : ℝ ↦ Real.sqrt (m / Dα)) mu :=
      (Real.continuous_sqrt.comp (continuous_id.div_const Dα)).continuousAt
    have h2 : ContinuousAt (fun m : ℝ ↦ Real.sqrt (m * t)) mu :=
      (Real.continuous_sqrt.comp (continuous_id.mul_const t)).continuousAt
    refine (((continuousAt_const.sub ((continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
      (continuousAt_const.mul h1))).mul
        (herfc.continuousAt.comp (continuousAt_const.sub h2)))).sub
      ((continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
        (continuousAt_const.mul h1))).mul
          (herfc.continuousAt.comp (continuousAt_const.add h2))))).continuousWithinAt

/-- Continuity of `μ ↦ <T>(χ μ, μ)` on `(0, ∞)` for fixed `χ > 0`. -/
theorem continuousOn_drmMfpt_fixed_ratio {Dα chi dy : ℝ}
    (hD : 0 < Dα) (hchi : 0 < chi) (hdy : 0 < dy) :
    ContinuousOn (fun mu : ℝ ↦ drmMfpt Dα (chi * mu) mu dy) (Ioi (0 : ℝ)) := by
  intro mu₀ hmu₀
  have hmu₀_pos : 0 < mu₀ := hmu₀
  set a := mu₀ / 2
  set b := mu₀ + 1
  have ha : 0 < a := half_pos hmu₀_pos
  have hb : 0 < b := by positivity
  have hmem_nhds : Icc a b ∈ nhdsWithin mu₀ (Ioi (0 : ℝ)) :=
    nhdsWithin_le_nhds (Icc_mem_nhds (by dsimp [a]; linarith) (by dsimp [b]; linarith))
  suffices hcont_Icc : ContinuousOn (fun mu : ℝ ↦ drmMfpt Dα (chi * mu) mu dy) (Icc a b) from
    (hcont_Icc.continuousWithinAt ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩)
      |>.mono_of_mem_nhdsWithin hmem_nhds
  have hfn : (fun mu : ℝ ↦ drmMfpt Dα (chi * mu) mu dy) =
      fun mu : ℝ ↦ ∫ t in Ioi (0 : ℝ), drmSurvival Dα (chi * mu) mu dy t := by
    ext mu; exact drmMfpt_def Dα (chi * mu) mu dy
  rw [hfn]
  refine continuousOn_of_dominated (bound := drmSurvival Dα (chi * a) b dy)
    (fun mu hmu ↦ drmSurvival_measurable hD (lt_of_lt_of_le ha hmu.1) hdy)
    (fun mu hmu ↦ ?_)
    (integrableOn_drmSurvival hD (mul_pos hchi ha) hb hdy)
    ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hmu_pos : 0 < mu := lt_of_lt_of_le ha hmu.1
    rw [Real.norm_of_nonneg (drmSurvival_pos hD hmu_pos hdy ht).le,
      drmSurvival_def, drmSurvival_def]
    have hm_le : mortalSurvival Dα mu dy t ≤ mortalSurvival Dα b dy t :=
      mortalSurvival_mono_mu hD hmu_pos hmu.2 hdy ht
    have hint_le : (∫ t' in (0 : ℝ)..t, (1 - mortalSurvival Dα b dy t')) ≤
        ∫ t' in (0 : ℝ)..t, (1 - mortalSurvival Dα mu dy t') := by
      rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
      refine setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
          (intervalIntegrable_one_sub_mortalSurvival hD hb hdy ht.le))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
          (intervalIntegrable_one_sub_mortalSurvival hD hmu_pos hdy ht.le))
        measurableSet_Ioc fun s hs ↦ ?_
      linarith [mortalSurvival_mono_mu hD hmu_pos hmu.2 hdy hs.1]
    have hint_nonneg : 0 ≤ ∫ t' in (0 : ℝ)..t, (1 - mortalSurvival Dα b dy t') := by
      rw [intervalIntegral.integral_of_le ht.le]
      exact setIntegral_nonneg measurableSet_Ioc fun s hs ↦ by
        linarith [mortalSurvival_lt_one hD hb hdy hs.1]
    have hexp_arg : -(chi * mu) * (∫ t' in (0 : ℝ)..t, (1 - mortalSurvival Dα mu dy t')) ≤
        -(chi * a) * ∫ t' in (0 : ℝ)..t, (1 - mortalSurvival Dα b dy t') := by
      have hmul_le : (chi * a) * (∫ t' in (0 : ℝ)..t, (1 - mortalSurvival Dα b dy t')) ≤
          (chi * mu) * ∫ t' in (0 : ℝ)..t, (1 - mortalSurvival Dα mu dy t') :=
        mul_le_mul (mul_le_mul_of_nonneg_left hmu.1 hchi.le) hint_le hint_nonneg (by positivity)
      linarith
    calc
      mortalSurvival Dα mu dy t *
          Real.exp (-(chi * mu) * ∫ t' in (0 : ℝ)..t, (1 - mortalSurvival Dα mu dy t'))
        ≤ mortalSurvival Dα b dy t *
            Real.exp (-(chi * mu) * ∫ t' in (0 : ℝ)..t, (1 - mortalSurvival Dα mu dy t')) :=
          mul_le_mul_of_nonneg_right hm_le (Real.exp_pos _).le
      _ ≤ mortalSurvival Dα b dy t *
            Real.exp (-(chi * a) * ∫ t' in (0 : ℝ)..t, (1 - mortalSurvival Dα b dy t')) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg)
            (mortalSurvival_pos hD hb hdy ht).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hcont_m := (continuousOn_mortalSurvival_mu (Dα := Dα) (dy := dy) (t := t)).mono
      (fun (m : ℝ) (hm : m ∈ Icc a b) ↦ lt_of_lt_of_le ha hm.1)
    have hcont_int : ContinuousOn
        (fun m : ℝ ↦ ∫ t' in (0 : ℝ)..t, (1 - mortalSurvival Dα m dy t')) (Icc a b) := by
      have hrew : (fun m : ℝ ↦ ∫ t' in (0 : ℝ)..t, (1 - mortalSurvival Dα m dy t')) =
          fun m : ℝ ↦ ∫ t' in Ioc 0 t, (1 - mortalSurvival Dα m dy t') := by
        ext m; exact intervalIntegral.integral_of_le ht.le
      rw [hrew]
      refine continuousOn_of_dominated (bound := fun _ : ℝ ↦ (2 : ℝ))
        (fun m hm ↦ ?_) (fun m hm ↦ ?_)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        ?_
      · have hm_pos : 0 < m := lt_of_lt_of_le ha hm.1
        have hcont : ContinuousOn (fun s : ℝ ↦ 1 - mortalSurvival Dα m dy s) (Ioi (0 : ℝ)) :=
          fun s hs ↦ ((hasDerivAt_mortalSurvival hD hm_pos hs).const_sub 1).continuousAt
            |>.continuousWithinAt
        exact (hcont.aestronglyMeasurable measurableSet_Ioi).mono_set Ioc_subset_Ioi_self
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hm_pos : 0 < m := lt_of_lt_of_le ha hm.1
        have hpos : 0 ≤ 1 - mortalSurvival Dα m dy s :=
          sub_nonneg.mpr (mortalSurvival_lt_one hD hm_pos hdy hs.1).le
        have hle1 : 1 - mortalSurvival Dα m dy s ≤ 1 := by
          linarith [mortalSurvival_pos hD hm_pos hdy hs.1]
        rw [Real.norm_of_nonneg hpos]
        linarith
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact continuousOn_const.sub
          ((continuousOn_mortalSurvival_mu (Dα := Dα) (dy := dy) (t := s)).mono
            (fun (m : ℝ) (hm : m ∈ Icc a b) ↦ lt_of_lt_of_le ha hm.1))
    have hfn_t : (fun m : ℝ ↦ drmSurvival Dα (chi * m) m dy t) =
        fun m : ℝ ↦ mortalSurvival Dα m dy t *
          Real.exp (-(chi * m) * ∫ t' in (0 : ℝ)..t, (1 - mortalSurvival Dα m dy t')) := by
      ext m; exact drmSurvival_def Dα (chi * m) m dy t
    rw [hfn_t]
    exact hcont_m.mul (Real.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul continuousOn_id).neg.mul hcont_int))

/-- Existence of an optimal mortality rate `μ* > 0` minimizing `<T>(χ μ, μ)` for fixed `χ > 0`. -/
theorem exists_optimal_mortality_rate {Dα chi dy : ℝ}
    (hD : 0 < Dα) (hchi : 0 < chi) (hdy : 0 < dy) :
    ∃ muStar : ℝ, 0 < muStar ∧
      ∀ mu : ℝ, 0 < mu →
        drmMfpt Dα (chi * muStar) muStar dy ≤ drmMfpt Dα (chi * mu) mu dy := by
  let f : ℝ → ℝ := fun mu ↦ drmMfpt Dα (chi * mu) mu dy
  set M := f 1 + 1
  have h0_ev := (tendsto_drmMfpt_fixed_ratio_nhdsGT_zero hD hchi hdy).eventually
    (eventually_ge_atTop M)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h0_ev
  obtain ⟨δ, hδ, hδ_prop⟩ := h0_ev
  set a := min (δ / 2) (1 / 2)
  have ha : 0 < a := lt_min (half_pos hδ) (by norm_num)
  have ha_lt_one : a < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have ha_bound : ∀ mu : ℝ, 0 < mu → mu < a → M ≤ f mu := by
    intro mu hmu hmu_a
    apply hδ_prop
    · rw [Real.dist_eq, sub_zero, abs_of_pos hmu]
      linarith [min_le_left (δ / 2) (1 / 2)]
    · exact hmu
  have hinf_ev := (tendsto_drmMfpt_fixed_ratio_atTop hD hchi hdy).eventually
    (eventually_ge_atTop M)
  rw [Filter.eventually_atTop] at hinf_ev
  obtain ⟨B, hB_prop⟩ := hinf_ev
  set b := max B 2
  have hb_gt_one : 1 < b := lt_of_lt_of_le (by norm_num) (le_max_right B 2)
  have hcont_Icc : ContinuousOn f (Icc a b) :=
    (continuousOn_drmMfpt_fixed_ratio hD hchi hdy).mono
      (fun (mu : ℝ) (hmu : mu ∈ Icc a b) ↦ lt_of_lt_of_le ha hmu.1)
  have hne : (Icc a b).Nonempty := ⟨1, ⟨ha_lt_one.le, hb_gt_one.le⟩⟩
  obtain ⟨muStar, hmuStar_mem, hmuStar_min⟩ := isCompact_Icc.exists_isMinOn hne hcont_Icc
  refine ⟨muStar, lt_of_lt_of_le ha hmuStar_mem.1, fun mu hmu ↦ ?_⟩
  have h1_mem : (1 : ℝ) ∈ Icc a b := ⟨ha_lt_one.le, hb_gt_one.le⟩
  have hstar_le_M : f muStar ≤ M := by
    have := isMinOn_iff.mp hmuStar_min 1 h1_mem
    dsimp [M]
    linarith
  by_cases hlt_a : mu < a
  · exact le_trans hstar_le_M (ha_bound mu hmu hlt_a)
  · by_cases hgt_b : b < mu
    · exact le_trans hstar_le_M (hB_prop mu (le_trans (le_max_left B 2) hgt_b.le))
    · push Not at hlt_a hgt_b
      exact isMinOn_iff.mp hmuStar_min mu ⟨hlt_a, hgt_b⟩

/-- Existence of an optimal mortality rate `μ* > 0` in physical spatial coordinates `x₀ ≠ L`. -/
theorem exists_optimal_mortality_rate_spatial {Dα α chi x₀ L : ℝ}
    (hD : 0 < Dα) (hα : α < 2) (hchi : 0 < chi) (hne : x₀ ≠ L) :
    ∃ muStar : ℝ, 0 < muStar ∧
      ∀ mu : ℝ, 0 < mu →
        drmMfpt Dα (chi * muStar) muStar (effDist α x₀ L) ≤
          drmMfpt Dα (chi * mu) mu (effDist α x₀ L) :=
  exists_optimal_mortality_rate hD hchi (effDist_pos hα hne)

end Papers.arxiv_2610_08022
