module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Didier Alain Njamen Njomen, Fidel Djongreba
   Ndikwa, "Property Of The Beta Modified Weibull Distribution With Six Parameters",
   arXiv:2603.27323, https://arxiv.org/abs/2603.27323. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.Basic
public import PaperLib.Statistics.Survival.HazardAging
public import TauCeti.Probability.Distributions.Weibull.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density

/-!
# Jeong (2006) Four-Parameter Modified Weibull Distribution

This module formalizes the four-parameter modified Weibull baseline distribution of Jeong (2006)
used as the baseline distribution $G(x; \gamma, \beta, \lambda, \tau)$ in Njamen Njomen and
Djongreba Ndikwa (2026), together with a reusable density-to-CDF integration engine on $(0, \infty)$
and the key parameter specializations and limits ($\tau = 1$, $\tau \to 0$, $\tau \to \pm\infty$).

## Main declarations

* `setLIntegral_Iic_ofReal_eq_sub_of_hasDerivAt`, `lintegral_ofReal_eq_of_tendsto_atTop`,
  `isProbabilityMeasure_withDensity_ofReal`, `cdf_withDensity_ofReal_eq_of_isProbabilityMeasure`,
  `integrable_of_lintegral_ofReal_eq`, `integral_of_lintegral_ofReal_eq`: reusable engine
  connecting continuous antiderivatives on $(0, \infty)$ to `volume.withDensity` integrals and CDFs.
* `jeongWeibullCumHazard`, `jeongWeibullSurvival`, `jeongWeibullCDF`, `jeongWeibullPDFReal`,
  `jeongWeibullPDF`, `jeongWeibullHazard`, `jeongWeibullMeasure`: the 4-parameter modified Weibull
  cumulative hazard, survival, CDF, PDF, hazard, and Borel measure on `ℝ`.
* `isCdf_jeongWeibullCDF`, `isProbabilityMeasure_jeongWeibullMeasure_iff`,
  `cdf_jeongWeibullMeasure_eq`, `survivalFun_jeongWeibullMeasure_eq`,
  `hazardRate_jeongWeibullMeasure_eq`: probability-measure characterization (`τ > 0`) and exact
  bridges to `ProbabilityTheory.IsCdf`, `cdf`, `survivalFun`, and `hazardRate`.
* `jeongWeibullMeasure_tau_one`, `threeParamWeibullCDF`, `threeParamWeibullMeasure`,
  `tendsto_jeongWeibullCDF_nhds_zero`, `tendsto_jeongWeibullCDF_atTop_tau`,
  `tendsto_jeongWeibullCDF_atBot_tau`: specialization to the 2-parameter Weibull law at `τ = 1`,
  convergence as `τ → 0` to the 3-parameter generalized Weibull law, and limits as `τ → ±∞`.

## Source correspondence

Cited from `Article_2_FD.tex`:
* `\eqref{dnf0}`: `jeongWeibullCumHazard`, `jeongWeibullSurvival`.
* `\eqref{dnf1}`: `jeongWeibullHazard`.
* `\label{prop1}`, `\eqref{dnf3}`, `\eqref{dnf4}`: `jeongWeibullCDF`, `jeongWeibullPDFReal`,
  `jeongWeibullPDFReal_eq_div`, `jeongWeibullPDFReal_eq_hazard_mul_survival`,
  `hasDerivAt_jeongWeibullCDF`, `isCdf_jeongWeibullCDF`, `cdf_jeongWeibullMeasure_eq`.
* Section 2 & Table 1 (`τ → 0`, `τ = 1`): `jeongWeibullMeasure_tau_one`,
  `threeParamWeibullCDF`, `tendsto_jeongWeibullCDF_nhds_zero`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2603_27323

/-! ### Reusable density-to-CDF integration engine -/

section IntegrationEngine

private lemma tendsto_div_add_two_zero (y : ℝ) :
    Tendsto (fun n : ℕ ↦ y / ((n : ℝ) + 2)) atTop (𝓝 0) := by
  simpa using (tendsto_const_nhds (x := y)).div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- Any continuous function `F` vanishing on `(-∞, 0]` whose derivative `f` on `(0, ∞)` is
nonnegative and continuous on `(0, ∞)` is everywhere nonnegative. -/
theorem nonneg_of_hasDerivAt_of_nonpos {F f : ℝ → ℝ}
    (hF_cont : Continuous F) (hF_nonpos : ∀ x ≤ 0, F x = 0)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hderiv : ∀ x > 0, HasDerivAt F (f x) x) (y : ℝ) : 0 ≤ F y := by
  rcases le_or_gt y 0 with hy | hy
  · rw [hF_nonpos y hy]
  · let a : ℕ → ℝ := fun n ↦ y / ((n : ℝ) + 2)
    have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ div_pos hy (by positivity)
    have ha_le : ∀ n : ℕ, a n ≤ y := fun n ↦
      div_le_self hy.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have hsub : ∀ n : ℕ, F (a n) ≤ F y := fun n ↦ by
      have hIcc : Set.uIcc (a n) y ⊆ Set.Ioi 0 := by
        rw [Set.uIcc_of_le (ha_le n)]
        exact fun t ht ↦ (ha_pos n).trans_le ht.1
      have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hderiv t (hIcc ht)) (hf_cont.mono hIcc).intervalIntegrable
      have hnn : 0 ≤ ∫ t in (a n)..y, f t :=
        intervalIntegral.integral_nonneg (ha_le n) fun t _ ↦ hf_nonneg t
      linarith
    have hF_lim : Tendsto (fun n ↦ F (a n)) atTop (𝓝 0) := by
      rw [← hF_nonpos 0 le_rfl]
      exact (hF_cont.continuousAt.tendsto.comp (tendsto_div_add_two_zero y)).congr fun _ ↦ rfl
    exact le_of_tendsto hF_lim (Eventually.of_forall hsub)

/-- If `F : ℝ → ℝ` is continuous and vanishes on `(-∞, 0]`, and `f : ℝ → ℝ` is nonnegative,
measurable, vanishes on `(-∞, 0]`, is continuous on `(0, ∞)`, and satisfies `HasDerivAt F (f x) x`
for all `x > 0`, then `∫⁻ t in Set.Iic y, ENNReal.ofReal (f t) = ENNReal.ofReal (F y)` for all
`y ≥ 0`. -/
theorem setLIntegral_Iic_ofReal_eq_sub_of_hasDerivAt {F f : ℝ → ℝ}
    (hF_cont : Continuous F) (hF_nonpos : ∀ x ≤ 0, F x = 0)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_nonpos : ∀ x ≤ 0, f x = 0)
    (hf_meas : Measurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hderiv : ∀ x > 0, HasDerivAt F (f x) x) {y : ℝ} (hy : 0 ≤ y) :
    ∫⁻ t in Set.Iic y, ENNReal.ofReal (f t) = ENNReal.ofReal (F y) := by
  rcases hy.eq_or_lt with rfl | hy_pos
  · have hzero : ∫⁻ t in Set.Iic (0 : ℝ), ENNReal.ofReal (f t) = 0 := by
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
      simp only [Pi.zero_apply, hf_nonpos t ht, ENNReal.ofReal_zero]
    rw [hzero, hF_nonpos 0 le_rfl, ENNReal.ofReal_zero]
  · have hIic_eq : ∫⁻ t in Set.Iic y, ENNReal.ofReal (f t) =
        ∫⁻ t in Set.Ioc 0 y, ENNReal.ofReal (f t) := by
      rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht0 : t ≤ 0
      · have hnot : t ∉ Set.Ioc 0 y := fun h ↦ h.1.not_ge ht0
        by_cases hty : t ≤ y <;> simp [hty, hnot, hf_nonpos t ht0]
      · have ht_pos : 0 < t := not_le.mp ht0
        by_cases hty : t ≤ y <;> simp [hty, ht_pos]
    let a : ℕ → ℝ := fun n ↦ y / ((n : ℝ) + 2)
    have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ div_pos hy_pos (by positivity)
    have ha_le : ∀ n : ℕ, a n ≤ y := fun n ↦
      div_le_self hy_pos.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have ha_anti : Antitone a := fun _ _ hmn ↦
      div_le_div_of_nonneg_left hy_pos.le (by positivity) (by gcongr)
    have ha_lim : Tendsto a atTop (𝓝 0) := tendsto_div_add_two_zero y
    let g : ℕ → ℝ → ℝ≥0∞ :=
      fun n t ↦ (Set.Ioc (a n) y).indicator (fun t ↦ ENNReal.ofReal (f t)) t
    have hg_meas : ∀ n : ℕ, Measurable (g n) :=
      fun n ↦ hf_meas.ennreal_ofReal.indicator measurableSet_Ioc
    have hg_mono : Monotone g := fun m n hmn t ↦ by
      dsimp only [g]
      by_cases htm : t ∈ Set.Ioc (a m) y
      · have htn : t ∈ Set.Ioc (a n) y := ⟨(ha_anti hmn).trans_lt htm.1, htm.2⟩
        rw [Set.indicator_of_mem htm, Set.indicator_of_mem htn]
      · rw [Set.indicator_of_notMem htm]; exact bot_le
    have hg_sup : ∀ t, (⨆ n : ℕ, g n t) =
        (Set.Ioc 0 y).indicator (fun t ↦ ENNReal.ofReal (f t)) t := fun t ↦ by
      by_cases ht : t ∈ Set.Ioc 0 y
      · obtain ⟨n, hn⟩ := (ha_lim.eventually (gt_mem_nhds ht.1)).exists
        have htn : t ∈ Set.Ioc (a n) y := ⟨hn, ht.2⟩
        refine le_antisymm (iSup_le fun k ↦ ?_) (le_iSup_of_le n (by simp [g, htn, ht]))
        by_cases htk : t ∈ Set.Ioc (a k) y <;> simp [g, htk, ht]
      · have hzero : ∀ k : ℕ, g k t = 0 := fun k ↦ by
          have htk : t ∉ Set.Ioc (a k) y := fun h ↦ ht ⟨(ha_pos k).trans h.1, h.2⟩
          simp [g, htk]
        simp [hzero, ht]
    have hterm : ∀ n : ℕ,
        ∫⁻ t in Set.Ioc (a n) y, ENNReal.ofReal (f t) = ENNReal.ofReal (F y - F (a n)) := fun n ↦ by
      have hIcc : Set.uIcc (a n) y ⊆ Set.Ioi 0 := by
        rw [Set.uIcc_of_le (ha_le n)]; exact fun t ht ↦ (ha_pos n).trans_le ht.1
      have hint_iv : IntervalIntegrable f volume (a n) y := (hf_cont.mono hIcc).intervalIntegrable
      have hftc : ∫ t in (a n)..y, f t = F y - F (a n) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hderiv t (hIcc ht)) hint_iv
      rw [intervalIntegral.integral_of_le (ha_le n)] at hftc
      have hint_on : IntegrableOn f (Set.Ioc (a n) y) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (ha_le n)).mp hint_iv
      rw [← ofReal_integral_eq_lintegral_ofReal hint_on (ae_of_all _ hf_nonneg), hftc]
    have hlim_seq : Tendsto (fun n ↦ ENNReal.ofReal (F y - F (a n))) atTop
        (𝓝 (ENNReal.ofReal (F y))) := by
      have hF0 : Tendsto (fun n ↦ F (a n)) atTop (𝓝 0) := by
        rw [← hF_nonpos 0 le_rfl]
        exact (hF_cont.continuousAt.tendsto.comp ha_lim).congr fun _ ↦ rfl
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (by simpa using tendsto_const_nhds.sub hF0)
    have hsup_eq : ∫⁻ t in Set.Ioc 0 y, ENNReal.ofReal (f t) =
        ⨆ n : ℕ, ENNReal.ofReal (F y - F (a n)) := by
      rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_congr hg_sup,
        lintegral_iSup hg_meas hg_mono]
      exact iSup_congr fun n ↦ by rw [lintegral_indicator measurableSet_Ioc, hterm n]
    have hmono_seq : Monotone (fun n ↦ ENNReal.ofReal (F y - F (a n))) := fun m n hmn ↦ by
      dsimp only
      rw [← hterm m, ← hterm n, ← lintegral_indicator measurableSet_Ioc,
        ← lintegral_indicator measurableSet_Ioc]
      exact lintegral_mono (hg_mono hmn)
    rw [hIic_eq, hsup_eq]
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_seq) hlim_seq

/-- Total Lebesgue integral of `ENNReal.ofReal ∘ f` equals `ENNReal.ofReal L` when `F → L` at
`+∞`. -/
theorem lintegral_ofReal_eq_of_tendsto_atTop {F f : ℝ → ℝ} {L : ℝ}
    (hF_cont : Continuous F) (hF_nonpos : ∀ x ≤ 0, F x = 0)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_nonpos : ∀ x ≤ 0, f x = 0)
    (hf_meas : Measurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hderiv : ∀ x > 0, HasDerivAt F (f x) x) (hF_top : Tendsto F atTop (𝓝 L)) :
    ∫⁻ t, ENNReal.ofReal (f t) = ENNReal.ofReal L := by
  let g : ℕ → ℝ → ℝ≥0∞ :=
    fun n t ↦ (Set.Iic (n : ℝ)).indicator (fun t ↦ ENNReal.ofReal (f t)) t
  have hg_meas : ∀ n : ℕ, Measurable (g n) :=
    fun n ↦ hf_meas.ennreal_ofReal.indicator measurableSet_Iic
  have hg_mono : Monotone g := fun m n hmn t ↦ by
    dsimp only [g]
    by_cases htm : t ∈ Set.Iic (m : ℝ)
    · rw [Set.indicator_of_mem htm, Set.indicator_of_mem (htm.trans (Nat.cast_le.mpr hmn))]
    · rw [Set.indicator_of_notMem htm]; exact bot_le
  have hg_sup : ∀ t, (⨆ n : ℕ, g n t) = ENNReal.ofReal (f t) := fun t ↦ by
    obtain ⟨n, hn⟩ := exists_nat_ge t
    refine le_antisymm (iSup_le fun k ↦ ?_) (le_iSup_of_le n (by simp [g, hn]))
    by_cases htk : t ∈ Set.Iic (k : ℝ) <;> simp [g, htk]
  have hterm : ∀ n : ℕ,
      ∫⁻ t in Set.Iic (n : ℝ), ENNReal.ofReal (f t) = ENNReal.ofReal (F (n : ℝ)) := fun n ↦
    setLIntegral_Iic_ofReal_eq_sub_of_hasDerivAt hF_cont hF_nonpos hf_nonneg hf_nonpos
      hf_meas hf_cont hderiv (Nat.cast_nonneg n)
  have hsup_eq : ∫⁻ t, ENNReal.ofReal (f t) = ⨆ n : ℕ, ENNReal.ofReal (F (n : ℝ)) := by
    rw [← lintegral_congr hg_sup, lintegral_iSup hg_meas hg_mono]
    exact iSup_congr fun n ↦ by rw [lintegral_indicator measurableSet_Iic, hterm n]
  have hmono_seq : Monotone (fun n : ℕ ↦ ENNReal.ofReal (F (n : ℝ))) := fun m n hmn ↦ by
    dsimp only
    rw [← hterm m, ← hterm n, ← lintegral_indicator measurableSet_Iic,
      ← lintegral_indicator measurableSet_Iic]
    exact lintegral_mono (hg_mono hmn)
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (F (n : ℝ))) atTop (𝓝 (ENNReal.ofReal L)) :=
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (hF_top.comp tendsto_natCast_atTop_atTop)).congr fun _ ↦ rfl
  rw [hsup_eq]
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_seq) hlim

/-- A density `f` whose antiderivative `F` tends to `1` at `+∞` induces a probability measure via
`volume.withDensity`. -/
theorem isProbabilityMeasure_withDensity_ofReal {F f : ℝ → ℝ}
    (hF_cont : Continuous F) (hF_nonpos : ∀ x ≤ 0, F x = 0)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_nonpos : ∀ x ≤ 0, f x = 0)
    (hf_meas : Measurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hderiv : ∀ x > 0, HasDerivAt F (f x) x) (hF_top : Tendsto F atTop (𝓝 1)) :
    IsProbabilityMeasure (volume.withDensity fun t ↦ ENNReal.ofReal (f t)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_ofReal_eq_of_tendsto_atTop hF_cont hF_nonpos hf_nonneg hf_nonpos hf_meas hf_cont
      hderiv hF_top, ENNReal.ofReal_one]

/-- When `volume.withDensity (fun t ↦ ENNReal.ofReal (f t))` is a probability measure, its
cumulative distribution function equals `F` everywhere on `ℝ`. -/
theorem cdf_withDensity_ofReal_eq_of_isProbabilityMeasure {F f : ℝ → ℝ}
    (hF_cont : Continuous F) (hF_nonpos : ∀ x ≤ 0, F x = 0)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_nonpos : ∀ x ≤ 0, f x = 0)
    (hf_meas : Measurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hderiv : ∀ x > 0, HasDerivAt F (f x) x)
    [IsProbabilityMeasure (volume.withDensity fun t ↦ ENNReal.ofReal (f t))] (x : ℝ) :
    cdf (volume.withDensity fun t ↦ ENNReal.ofReal (f t)) x = F x := by
  rw [cdf_eq_real, measureReal_def, withDensity_apply _ measurableSet_Iic]
  rcases le_or_gt x 0 with hx | hx
  · have hzero : ∫⁻ t in Set.Iic x, ENNReal.ofReal (f t) = 0 := by
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
      simp only [Pi.zero_apply, hf_nonpos t (ht.trans hx), ENNReal.ofReal_zero]
    rw [hzero, ENNReal.toReal_zero, hF_nonpos x hx]
  · rw [setLIntegral_Iic_ofReal_eq_sub_of_hasDerivAt hF_cont hF_nonpos hf_nonneg hf_nonpos
      hf_meas hf_cont hderiv hx.le]
    exact ENNReal.toReal_ofReal
      (nonneg_of_hasDerivAt_of_nonpos hF_cont hF_nonpos hf_nonneg hf_cont hderiv x)

/-- Convenience wrapper computing `cdf (volume.withDensity ...)` directly from `F → 1` at `+∞`. -/
theorem cdf_withDensity_ofReal_eq_of_tendsto {F f : ℝ → ℝ}
    (hF_cont : Continuous F) (hF_nonpos : ∀ x ≤ 0, F x = 0)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_nonpos : ∀ x ≤ 0, f x = 0)
    (hf_meas : Measurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hderiv : ∀ x > 0, HasDerivAt F (f x) x) (hF_top : Tendsto F atTop (𝓝 1)) (x : ℝ) :
    cdf (volume.withDensity fun t ↦ ENNReal.ofReal (f t)) x = F x := by
  let _ := isProbabilityMeasure_withDensity_ofReal hF_cont hF_nonpos hf_nonneg hf_nonpos
    hf_meas hf_cont hderiv hF_top
  exact cdf_withDensity_ofReal_eq_of_isProbabilityMeasure hF_cont hF_nonpos hf_nonneg hf_nonpos
    hf_meas hf_cont hderiv x

/-- A nonnegative measurable function `f` whose `ENNReal.ofReal` Lebesgue integral equals
`ENNReal.ofReal L` is Lebesgue integrable. -/
theorem integrable_of_lintegral_ofReal_eq {f : ℝ → ℝ} {L : ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (h_lint : ∫⁻ t, ENNReal.ofReal (f t) = ENNReal.ofReal L) : Integrable f volume := by
  rw [← lintegral_ofReal_ne_top_iff_integrable hf_meas.aestronglyMeasurable
    (ae_of_all _ hf_nonneg), h_lint]
  exact ENNReal.ofReal_ne_top

/-- A nonnegative measurable function `f` whose `ENNReal.ofReal` Lebesgue integral equals
`ENNReal.ofReal L` with `0 ≤ L` has Lebesgue integral `L`. -/
theorem integral_of_lintegral_ofReal_eq {f : ℝ → ℝ} {L : ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (h_lint : ∫⁻ t, ENNReal.ofReal (f t) = ENNReal.ofReal L) (hL : 0 ≤ L) :
    ∫ t, f t = L := by
  have hint := integrable_of_lintegral_ofReal_eq hf_meas hf_nonneg h_lint
  have h_eq := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf_nonneg)
  rw [h_lint] at h_eq
  simpa [ENNReal.toReal_ofReal (integral_nonneg hf_nonneg), ENNReal.toReal_ofReal hL] using
    congrArg ENNReal.toReal h_eq

end IntegrationEngine

/-! ### Jeong (2006) 4-parameter modified Weibull definitions and evaluation API -/

section JeongDefs

/-- Cumulative hazard function of the Jeong (2006) four-parameter modified Weibull distribution,
extended by `0` on `(-∞, 0]`. At `τ = 0`, Lean division by zero yields `0`. -/
def jeongWeibullCumHazard (γ β lam τ x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else (lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ

/-- Definitional unfolding of `jeongWeibullCumHazard`. -/
theorem jeongWeibullCumHazard_def (γ β lam τ x : ℝ) :
    jeongWeibullCumHazard γ β lam τ x =
      if x ≤ 0 then 0 else (lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ := (rfl)

/-- On `(-∞, 0]`, the Jeong cumulative hazard vanishes. -/
@[simp]
theorem jeongWeibullCumHazard_of_nonpos (γ β lam τ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    jeongWeibullCumHazard γ β lam τ x = 0 := by simp [jeongWeibullCumHazard, hx]

/-- On `(0, ∞)`, the Jeong cumulative hazard evaluates to the closed-form power expression. -/
theorem jeongWeibullCumHazard_of_pos (γ β lam τ : ℝ) {x : ℝ} (hx : 0 < x) :
    jeongWeibullCumHazard γ β lam τ x =
      (lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ := by
  rw [jeongWeibullCumHazard, ite_eq_right (not_le.mpr hx)]

/-- Under totalized division by zero, `jeongWeibullCumHazard` at `τ = 0` vanishes everywhere. -/
@[simp]
theorem jeongWeibullCumHazard_tau_zero (γ β lam x : ℝ) :
    jeongWeibullCumHazard γ β lam 0 x = 0 := by simp [jeongWeibullCumHazard]

/-- Equivalent factored form `lam * ((1 + (x / β) ^ γ / lam) ^ τ - 1) / τ` of the Jeong
cumulative hazard on `(0, ∞)` when `0 < β` and `0 < lam`. -/
theorem jeongWeibullCumHazard_eq_of_pos {γ β lam x : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (τ : ℝ) (hx : 0 < x) :
    jeongWeibullCumHazard γ β lam τ x = lam * ((1 + (x / β) ^ γ / lam) ^ τ - 1) / τ := by
  rw [jeongWeibullCumHazard_of_pos γ β lam τ hx]
  have h1 : 1 + (x / β) ^ γ / lam = ((x / β) ^ γ + lam) / lam := by field_simp [hlam.ne']; ring
  have h2 : 0 ≤ (x / β) ^ γ + lam := add_nonneg (Real.rpow_nonneg (div_pos hx hβ).le γ) hlam.le
  have hlam_eq : lam ^ (1 - τ) = lam / lam ^ τ := by rw [Real.rpow_sub hlam, Real.rpow_one]
  rw [h1, Real.div_rpow h2 hlam.le, hlam_eq]
  ring

/-- The Jeong cumulative hazard is strictly positive on `(0, ∞)` when `0 < β`, `0 < lam`, and
`τ ≠ 0`. -/
theorem jeongWeibullCumHazard_pos {γ β lam τ x : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (hτ : τ ≠ 0) (hx : 0 < x) : 0 < jeongWeibullCumHazard γ β lam τ x := by
  rw [jeongWeibullCumHazard_eq_of_pos hβ hlam τ hx]
  have hu : 1 < 1 + (x / β) ^ γ / lam := by
    have : 0 < (x / β) ^ γ / lam := div_pos (Real.rpow_pos_of_pos (div_pos hx hβ) γ) hlam
    linarith
  rcases hτ.lt_or_gt with hneg | hpos
  · exact div_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg hlam (sub_neg.mpr (Real.rpow_lt_one_of_one_lt_of_neg hu hneg))) hneg
  · exact div_pos (mul_pos hlam (sub_pos.mpr (Real.one_lt_rpow hu hpos))) hpos

/-- The Jeong cumulative hazard is nonnegative everywhere when `0 < β`, `0 < lam`, and `τ ≠ 0`. -/
theorem jeongWeibullCumHazard_nonneg {γ β lam τ : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (hτ : τ ≠ 0) (x : ℝ) : 0 ≤ jeongWeibullCumHazard γ β lam τ x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [jeongWeibullCumHazard_of_nonpos _ _ _ _ hx]
  · exact (jeongWeibullCumHazard_pos hβ hlam hτ hx).le

/-- Survival function `exp (-jeongWeibullCumHazard γ β lam τ x)` of the Jeong (2006)
four-parameter modified Weibull model. -/
def jeongWeibullSurvival (γ β lam τ x : ℝ) : ℝ :=
  Real.exp (-jeongWeibullCumHazard γ β lam τ x)

/-- Definitional unfolding of `jeongWeibullSurvival`. -/
theorem jeongWeibullSurvival_def (γ β lam τ x : ℝ) :
    jeongWeibullSurvival γ β lam τ x = Real.exp (-jeongWeibullCumHazard γ β lam τ x) := (rfl)

/-- On `(-∞, 0]`, the Jeong survival function equals `1`. -/
@[simp]
theorem jeongWeibullSurvival_of_nonpos (γ β lam τ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    jeongWeibullSurvival γ β lam τ x = 1 := by simp [jeongWeibullSurvival, hx]

/-- The Jeong survival function is strictly positive everywhere on `ℝ`. -/
theorem jeongWeibullSurvival_pos (γ β lam τ x : ℝ) :
    0 < jeongWeibullSurvival γ β lam τ x := Real.exp_pos _

/-- For `0 < β`, `0 < lam`, and `τ ≠ 0`, `jeongWeibullSurvival` is bounded above by `1`. -/
theorem jeongWeibullSurvival_le_one {γ β lam τ : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (hτ : τ ≠ 0) (x : ℝ) : jeongWeibullSurvival γ β lam τ x ≤ 1 := by
  rw [jeongWeibullSurvival_def, Real.exp_le_one_iff, neg_nonpos]
  exact jeongWeibullCumHazard_nonneg hβ hlam hτ x

/-- For `0 < β`, `0 < lam`, `τ ≠ 0`, and `0 < x`, `jeongWeibullSurvival` is strictly less than
`1`. -/
theorem jeongWeibullSurvival_lt_one {γ β lam τ x : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (hτ : τ ≠ 0) (hx : 0 < x) : jeongWeibullSurvival γ β lam τ x < 1 := by
  rw [jeongWeibullSurvival_def, Real.exp_lt_one_iff, neg_lt_zero]
  exact jeongWeibullCumHazard_pos hβ hlam hτ hx

/-- Cumulative distribution function `1 - jeongWeibullSurvival γ β lam τ x` of the Jeong (2006)
four-parameter modified Weibull model. -/
def jeongWeibullCDF (γ β lam τ x : ℝ) : ℝ := 1 - jeongWeibullSurvival γ β lam τ x

/-- Definitional unfolding of `jeongWeibullCDF`. -/
theorem jeongWeibullCDF_def (γ β lam τ x : ℝ) :
    jeongWeibullCDF γ β lam τ x = 1 - jeongWeibullSurvival γ β lam τ x := (rfl)

/-- On `(-∞, 0]`, the Jeong CDF vanishes. -/
@[simp]
theorem jeongWeibullCDF_of_nonpos (γ β lam τ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    jeongWeibullCDF γ β lam τ x = 0 := by simp [jeongWeibullCDF, hx]

/-- On `(0, ∞)`, the Jeong CDF matches `1 - exp (-((lam^(1-τ) * ((x/β)^γ + lam)^τ - lam) / τ))`.
-/
theorem jeongWeibullCDF_of_pos (γ β lam τ : ℝ) {x : ℝ} (hx : 0 < x) :
    jeongWeibullCDF γ β lam τ x =
      1 - Real.exp (-((lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ)) := by
  rw [jeongWeibullCDF_def, jeongWeibullSurvival_def, jeongWeibullCumHazard_of_pos γ β lam τ hx]

/-- Real-valued probability density function of the Jeong (2006) four-parameter modified Weibull
distribution, guarded by `0 < γ ∧ 0 < β ∧ 0 < lam ∧ τ ≠ 0 ∧ 0 < x`. -/
def jeongWeibullPDFReal (γ β lam τ x : ℝ) : ℝ :=
  if 0 < γ ∧ 0 < β ∧ 0 < lam ∧ τ ≠ 0 ∧ 0 < x then
    (γ / β) * (x / β) ^ (γ - 1) * lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ (τ - 1) *
      jeongWeibullSurvival γ β lam τ x
  else 0

/-- Definitional unfolding of `jeongWeibullPDFReal`. -/
theorem jeongWeibullPDFReal_def (γ β lam τ x : ℝ) :
    jeongWeibullPDFReal γ β lam τ x =
      if 0 < γ ∧ 0 < β ∧ 0 < lam ∧ τ ≠ 0 ∧ 0 < x then
        (γ / β) * (x / β) ^ (γ - 1) * lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ (τ - 1) *
          jeongWeibullSurvival γ β lam τ x
      else 0 := (rfl)

/-- Pointwise evaluation of `jeongWeibullPDFReal` at valid parameters and positive `x`. -/
@[simp]
theorem jeongWeibullPDFReal_of_pos {γ β lam τ x : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ ≠ 0) (hx : 0 < x) :
    jeongWeibullPDFReal γ β lam τ x =
      (γ / β) * (x / β) ^ (γ - 1) * lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ (τ - 1) *
        jeongWeibullSurvival γ β lam τ x := by
  simp [jeongWeibullPDFReal, hγ, hβ, hlam, hτ, hx]

/-- On `(-∞, 0]`, `jeongWeibullPDFReal` vanishes. -/
@[simp]
theorem jeongWeibullPDFReal_of_nonpos (γ β lam τ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    jeongWeibullPDFReal γ β lam τ x = 0 := by simp [jeongWeibullPDFReal, not_lt.mpr hx]

/-- At `τ = 0`, `jeongWeibullPDFReal` vanishes everywhere by the division-by-zero guard. -/
@[simp]
theorem jeongWeibullPDFReal_of_tau_zero (γ β lam x : ℝ) :
    jeongWeibullPDFReal γ β lam 0 x = 0 := by simp [jeongWeibullPDFReal]

/-- Quotient form of `jeongWeibullPDFReal` matching the source formula with
`((x / β) ^ γ + lam) ^ (1 - τ)` in the denominator. -/
theorem jeongWeibullPDFReal_eq_div {γ β lam τ x : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ ≠ 0) (hx : 0 < x) :
    jeongWeibullPDFReal γ β lam τ x =
      (γ / β) * (x / β) ^ (γ - 1) * lam ^ (1 - τ) / ((x / β) ^ γ + lam) ^ (1 - τ) *
        jeongWeibullSurvival γ β lam τ x := by
  rw [jeongWeibullPDFReal_of_pos hγ hβ hlam hτ hx]
  have hbase : 0 ≤ (x / β) ^ γ + lam :=
    add_nonneg (Real.rpow_nonneg (div_pos hx hβ).le _) hlam.le
  rw [show τ - 1 = -(1 - τ) by ring, Real.rpow_neg hbase, ← div_eq_mul_inv]

/-- `jeongWeibullPDFReal` is everywhere nonnegative. -/
theorem jeongWeibullPDFReal_nonneg (γ β lam τ x : ℝ) : 0 ≤ jeongWeibullPDFReal γ β lam τ x := by
  rw [jeongWeibullPDFReal]
  split_ifs with h
  · rcases h with ⟨hγ, hβ, hlam, _, hx⟩
    have h1 : 0 ≤ (x / β) ^ (γ - 1) := Real.rpow_nonneg (div_pos hx hβ).le _
    have h2 : 0 ≤ lam ^ (1 - τ) := Real.rpow_nonneg hlam.le _
    have h3 : 0 ≤ ((x / β) ^ γ + lam) ^ (τ - 1) :=
      Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg (div_pos hx hβ).le _) hlam.le) _
    have h4 : 0 < jeongWeibullSurvival γ β lam τ x := jeongWeibullSurvival_pos _ _ _ _ _
    positivity
  · exact le_rfl

/-- `jeongWeibullPDFReal` is strictly positive on `(0, ∞)` at valid parameters. -/
theorem jeongWeibullPDFReal_pos {γ β lam τ x : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ ≠ 0) (hx : 0 < x) :
    0 < jeongWeibullPDFReal γ β lam τ x := by
  rw [jeongWeibullPDFReal_of_pos hγ hβ hlam hτ hx]
  have h1 : 0 < (x / β) ^ (γ - 1) := Real.rpow_pos_of_pos (div_pos hx hβ) _
  have h2 : 0 < lam ^ (1 - τ) := Real.rpow_pos_of_pos hlam _
  have h3 : 0 < ((x / β) ^ γ + lam) ^ (τ - 1) :=
    Real.rpow_pos_of_pos (add_pos (Real.rpow_pos_of_pos (div_pos hx hβ) _) hlam) _
  have h4 : 0 < jeongWeibullSurvival γ β lam τ x := jeongWeibullSurvival_pos _ _ _ _ _
  positivity

/-- At valid parameters, `jeongWeibullPDFReal` is positive if and only if `0 < x`. -/
theorem jeongWeibullPDFReal_pos_iff {γ β lam τ x : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ ≠ 0) :
    0 < jeongWeibullPDFReal γ β lam τ x ↔ 0 < x := by
  refine ⟨fun h ↦ ?_, fun hx ↦ jeongWeibullPDFReal_pos hγ hβ hlam hτ hx⟩
  by_contra! hx
  rw [jeongWeibullPDFReal_of_nonpos γ β lam τ hx] at h
  exact lt_irrefl 0 h

/-- Measurability of `jeongWeibullCumHazard` in `x`. -/
@[fun_prop]
theorem measurable_jeongWeibullCumHazard (γ β lam τ : ℝ) :
    Measurable (jeongWeibullCumHazard γ β lam τ) := by
  unfold jeongWeibullCumHazard
  exact Measurable.ite measurableSet_Iic measurable_const (by fun_prop)

/-- Measurability of `jeongWeibullSurvival` in `x`. -/
@[fun_prop]
theorem measurable_jeongWeibullSurvival (γ β lam τ : ℝ) :
    Measurable (jeongWeibullSurvival γ β lam τ) := by
  unfold jeongWeibullSurvival; exact (measurable_jeongWeibullCumHazard γ β lam τ).neg.exp

/-- Measurability of `jeongWeibullPDFReal` in `x`. -/
@[fun_prop]
theorem measurable_jeongWeibullPDFReal (γ β lam τ : ℝ) :
    Measurable (jeongWeibullPDFReal γ β lam τ) := by
  unfold jeongWeibullPDFReal; exact Measurable.ite (by measurability) (by fun_prop) measurable_const

/-- Hazard rate function of the Jeong (2006) four-parameter modified Weibull model. -/
def jeongWeibullHazard (γ β lam τ x : ℝ) : ℝ :=
  if 0 < γ ∧ 0 < β ∧ 0 < lam ∧ 0 < x then
    γ * (x / β) ^ γ * lam ^ (1 - τ) / (x * ((x / β) ^ γ + lam) ^ (1 - τ))
  else 0

/-- Definitional unfolding of `jeongWeibullHazard`. -/
theorem jeongWeibullHazard_def (γ β lam τ x : ℝ) :
    jeongWeibullHazard γ β lam τ x =
      if 0 < γ ∧ 0 < β ∧ 0 < lam ∧ 0 < x then
        γ * (x / β) ^ γ * lam ^ (1 - τ) / (x * ((x / β) ^ γ + lam) ^ (1 - τ))
      else 0 := (rfl)

/-- Pointwise evaluation of `jeongWeibullHazard` at positive parameters and `0 < x`. -/
@[simp]
theorem jeongWeibullHazard_of_pos {γ β lam τ x : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hx : 0 < x) :
    jeongWeibullHazard γ β lam τ x =
      γ * (x / β) ^ γ * lam ^ (1 - τ) / (x * ((x / β) ^ γ + lam) ^ (1 - τ)) := by
  simp [jeongWeibullHazard, hγ, hβ, hlam, hx]

/-- On `(-∞, 0]`, `jeongWeibullHazard` vanishes. -/
@[simp]
theorem jeongWeibullHazard_of_nonpos (γ β lam τ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    jeongWeibullHazard γ β lam τ x = 0 := by simp [jeongWeibullHazard, not_lt.mpr hx]

/-- `jeongWeibullHazard` is everywhere nonnegative. -/
theorem jeongWeibullHazard_nonneg (γ β lam τ x : ℝ) : 0 ≤ jeongWeibullHazard γ β lam τ x := by
  rw [jeongWeibullHazard]
  split_ifs with h
  · rcases h with ⟨_, hβ, hlam, hx⟩
    have h1 : 0 ≤ (x / β) ^ γ := Real.rpow_nonneg (div_pos hx hβ).le _
    have h2 : 0 ≤ lam ^ (1 - τ) := Real.rpow_nonneg hlam.le _
    have h3 : 0 ≤ ((x / β) ^ γ + lam) ^ (1 - τ) := Real.rpow_nonneg (add_nonneg h1 hlam.le) _
    positivity
  · exact le_rfl

/-- `jeongWeibullHazard` is strictly positive on `(0, ∞)` when `0 < γ, β, lam`. -/
theorem jeongWeibullHazard_pos {γ β lam τ x : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hx : 0 < x) :
    0 < jeongWeibullHazard γ β lam τ x := by
  rw [jeongWeibullHazard_of_pos hγ hβ hlam hx]
  have h1 : 0 < (x / β) ^ γ := Real.rpow_pos_of_pos (div_pos hx hβ) _
  have h2 : 0 < lam ^ (1 - τ) := Real.rpow_pos_of_pos hlam _
  have h3 : 0 < ((x / β) ^ γ + lam) ^ (1 - τ) := Real.rpow_pos_of_pos (add_pos h1 hlam) _
  positivity

/-- Density-hazard-survival factorization `g = h * S` for the Jeong model (`τ ≠ 0`). -/
theorem jeongWeibullPDFReal_eq_hazard_mul_survival (γ β lam : ℝ) {τ : ℝ} (hτ : τ ≠ 0) (x : ℝ) :
    jeongWeibullPDFReal γ β lam τ x =
      jeongWeibullHazard γ β lam τ x * jeongWeibullSurvival γ β lam τ x := by
  by_cases hvalid : 0 < γ ∧ 0 < β ∧ 0 < lam ∧ 0 < x
  · rcases hvalid with ⟨hγ, hβ, hlam, hx⟩
    rw [jeongWeibullPDFReal_eq_div hγ hβ hlam hτ hx, jeongWeibullHazard_of_pos hγ hβ hlam hx]
    congr 1
    have hxb : 0 < x / β := div_pos hx hβ
    have hden : ((x / β) ^ γ + lam) ^ (1 - τ) ≠ 0 :=
      (Real.rpow_pos_of_pos (add_pos (Real.rpow_pos_of_pos hxb γ) hlam) _).ne'
    rw [Real.rpow_sub_one hxb.ne']
    field_simp [hβ.ne', hx.ne', hden]
  · have h1 : ¬ (0 < γ ∧ 0 < β ∧ 0 < lam ∧ τ ≠ 0 ∧ 0 < x) :=
      fun ⟨hγ, hβ, hlam, _, hx⟩ ↦ hvalid ⟨hγ, hβ, hlam, hx⟩
    rw [jeongWeibullPDFReal_def, ite_eq_right h1, jeongWeibullHazard_def,
      ite_eq_right hvalid, zero_mul]

/-- Hazard-ratio identity `g / S = h` for the Jeong model (`τ ≠ 0`). -/
theorem jeongWeibullPDFReal_div_survival_eq_hazard (γ β lam : ℝ) {τ : ℝ} (hτ : τ ≠ 0) (x : ℝ) :
    jeongWeibullPDFReal γ β lam τ x / jeongWeibullSurvival γ β lam τ x =
      jeongWeibullHazard γ β lam τ x := by
  rw [jeongWeibullPDFReal_eq_hazard_mul_survival γ β lam hτ x,
    mul_div_cancel_right₀ _ (jeongWeibullSurvival_pos γ β lam τ x).ne']

/-- `ℝ≥0∞`-valued density of the Jeong (2006) four-parameter modified Weibull distribution. -/
def jeongWeibullPDF (γ β lam τ x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (jeongWeibullPDFReal γ β lam τ x)

/-- Definitional unfolding of `jeongWeibullPDF`. -/
theorem jeongWeibullPDF_def (γ β lam τ x : ℝ) :
    jeongWeibullPDF γ β lam τ x = ENNReal.ofReal (jeongWeibullPDFReal γ β lam τ x) := (rfl)

/-- Coercion identity for `jeongWeibullPDF`. -/
theorem jeongWeibullPDF_eq_ofReal (γ β lam τ x : ℝ) :
    jeongWeibullPDF γ β lam τ x = ENNReal.ofReal (jeongWeibullPDFReal γ β lam τ x) := (rfl)

/-- On `(-∞, 0]`, `jeongWeibullPDF` vanishes. -/
@[simp]
theorem jeongWeibullPDF_of_nonpos (γ β lam τ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    jeongWeibullPDF γ β lam τ x = 0 := by
  rw [jeongWeibullPDF_def, jeongWeibullPDFReal_of_nonpos γ β lam τ hx, ENNReal.ofReal_zero]

/-- `ENNReal.toReal` of `jeongWeibullPDF` recovers `jeongWeibullPDFReal`. -/
@[simp]
theorem toReal_jeongWeibullPDF (γ β lam τ x : ℝ) :
    (jeongWeibullPDF γ β lam τ x).toReal = jeongWeibullPDFReal γ β lam τ x :=
  ENNReal.toReal_ofReal (jeongWeibullPDFReal_nonneg γ β lam τ x)

/-- Measurability of `jeongWeibullPDF` in `x`. -/
@[fun_prop]
theorem measurable_jeongWeibullPDF (γ β lam τ : ℝ) : Measurable (jeongWeibullPDF γ β lam τ) :=
  (measurable_jeongWeibullPDFReal γ β lam τ).ennreal_ofReal

/-- Borel measure on `ℝ` induced by the Jeong (2006) density `jeongWeibullPDF`. -/
def jeongWeibullMeasure (γ β lam τ : ℝ) : Measure ℝ :=
  volume.withDensity (jeongWeibullPDF γ β lam τ)

/-- Definitional unfolding of `jeongWeibullMeasure`. -/
theorem jeongWeibullMeasure_def (γ β lam τ : ℝ) :
    jeongWeibullMeasure γ β lam τ = volume.withDensity (jeongWeibullPDF γ β lam τ) := (rfl)

/-- For invalid parameters `¬ (0 < γ ∧ 0 < β ∧ 0 < lam ∧ τ ≠ 0)`, `jeongWeibullMeasure` is zero.
-/
@[simp]
theorem jeongWeibullMeasure_of_not_valid {γ β lam τ : ℝ}
    (h : ¬ (0 < γ ∧ 0 < β ∧ 0 < lam ∧ τ ≠ 0)) : jeongWeibullMeasure γ β lam τ = 0 := by
  have hpdf : jeongWeibullPDF γ β lam τ = 0 := by
    funext x
    simp only [jeongWeibullPDF, jeongWeibullPDFReal]
    rw [ite_eq_right (fun hx ↦ h ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩), ENNReal.ofReal_zero]
    rfl
  rw [jeongWeibullMeasure, hpdf, withDensity_zero]

/-- `jeongWeibullMeasure` assigns zero mass to `(-∞, 0]`. -/
@[simp]
theorem jeongWeibullMeasure_Iic_zero (γ β lam τ : ℝ) :
    jeongWeibullMeasure γ β lam τ (Set.Iic 0) = 0 := by
  rw [jeongWeibullMeasure, withDensity_apply _ measurableSet_Iic]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
  simpa only [Pi.zero_apply] using jeongWeibullPDF_of_nonpos γ β lam τ hx

/-- A random variable distributed according to `jeongWeibullMeasure` is almost surely positive. -/
theorem ae_pos_jeongWeibullMeasure (γ β lam τ : ℝ) :
    ∀ᵐ x ∂jeongWeibullMeasure γ β lam τ, 0 < x := by
  rw [ae_iff]; simpa only [not_lt, ← Set.Iic_def] using jeongWeibullMeasure_Iic_zero γ β lam τ

end JeongDefs

/-! ### Analytic properties, Proposition 1, and probability measure theory -/

section AnalyticProperties

/-- Global continuity of `jeongWeibullCumHazard` when `0 < γ`, `0 < β`, and `0 < lam`. -/
theorem continuous_jeongWeibullCumHazard {γ β lam : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (τ : ℝ) :
    Continuous (jeongWeibullCumHazard γ β lam τ) := by
  have heq : jeongWeibullCumHazard γ β lam τ =
      fun x ↦ (lam ^ (1 - τ) * ((max x 0 / β) ^ γ + lam) ^ τ - lam) / τ := by
    ext x
    rcases le_or_gt x 0 with hx | hx
    · rw [jeongWeibullCumHazard_of_nonpos γ β lam τ hx, max_eq_right hx, zero_div,
        Real.zero_rpow hγ.ne', zero_add, ← Real.rpow_add hlam, sub_add_cancel, Real.rpow_one,
        sub_self, zero_div]
    · rw [jeongWeibullCumHazard_of_pos γ β lam τ hx, max_eq_left hx.le]
  rw [heq]
  have h1 : Continuous fun x : ℝ ↦ (max x 0 / β) ^ γ :=
    ((continuous_id.max continuous_const).div_const β).rpow_const fun _ ↦ Or.inr hγ.le
  have h2 : Continuous fun x : ℝ ↦ ((max x 0 / β) ^ γ + lam) ^ τ :=
    (h1.add continuous_const).rpow_const fun x ↦ Or.inl <| ne_of_gt <|
      add_pos_of_nonneg_of_pos (Real.rpow_nonneg (div_nonneg (le_max_right x 0) hβ.le) γ) hlam
  exact ((continuous_const.mul h2).sub continuous_const).div_const τ

/-- Global continuity of `jeongWeibullSurvival` when `0 < γ`, `0 < β`, and `0 < lam`. -/
theorem continuous_jeongWeibullSurvival {γ β lam : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (τ : ℝ) :
    Continuous (jeongWeibullSurvival γ β lam τ) :=
  Real.continuous_exp.comp (continuous_jeongWeibullCumHazard hγ hβ hlam τ).neg

/-- Global continuity of `jeongWeibullCDF` when `0 < γ`, `0 < β`, and `0 < lam`. -/
theorem continuous_jeongWeibullCDF {γ β lam : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (τ : ℝ) :
    Continuous (jeongWeibullCDF γ β lam τ) :=
  continuous_const.sub (continuous_jeongWeibullSurvival hγ hβ hlam τ)

/-- Continuity of `jeongWeibullPDFReal` on `(0, ∞)` at valid parameters. -/
theorem continuousOn_jeongWeibullPDFReal_Ioi {γ β lam τ : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ ≠ 0) :
    ContinuousOn (jeongWeibullPDFReal γ β lam τ) (Set.Ioi 0) := by
  have heq : Set.EqOn (jeongWeibullPDFReal γ β lam τ)
      (fun x ↦ (γ / β) * (x / β) ^ (γ - 1) * lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ (τ - 1) *
        jeongWeibullSurvival γ β lam τ x) (Set.Ioi 0) :=
    fun _ hx ↦ jeongWeibullPDFReal_of_pos hγ hβ hlam hτ hx
  refine ContinuousOn.congr ?_ heq
  have h1 : ContinuousOn (fun x : ℝ ↦ (x / β) ^ (γ - 1)) (Set.Ioi 0) :=
    (continuous_id.div_const β).continuousOn.rpow_const fun _ hx ↦ Or.inl (div_pos hx hβ).ne'
  have h2 : ContinuousOn (fun x : ℝ ↦ (x / β) ^ γ + lam) (Set.Ioi 0) :=
    ((continuous_id.div_const β).continuousOn.rpow_const fun _ hx ↦
      Or.inl (div_pos hx hβ).ne').add continuousOn_const
  have h3 : ContinuousOn (fun x : ℝ ↦ ((x / β) ^ γ + lam) ^ (τ - 1)) (Set.Ioi 0) :=
    h2.rpow_const fun _ hx ↦ Or.inl (add_pos (Real.rpow_pos_of_pos (div_pos hx hβ) γ) hlam).ne'
  exact ((((continuousOn_const.mul h1).mul continuousOn_const).mul h3).mul
    (continuous_jeongWeibullSurvival hγ hβ hlam τ).continuousOn)

/-- Derivative of `jeongWeibullCumHazard` at every `x > 0` when `0 < γ, β, lam` and `τ ≠ 0`. -/
theorem hasDerivAt_jeongWeibullCumHazard {γ β lam τ x : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ ≠ 0) (hx : 0 < x) :
    HasDerivAt (jeongWeibullCumHazard γ β lam τ)
      ((γ / β) * (x / β) ^ (γ - 1) * lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ (τ - 1)) x := by
  have hxb : x / β ≠ 0 := (div_pos hx hβ).ne'
  have hbase : (x / β) ^ γ + lam ≠ 0 :=
    (add_pos (Real.rpow_pos_of_pos (div_pos hx hβ) γ) hlam).ne'
  have h1 : HasDerivAt (fun t : ℝ ↦ t / β) (1 / β) x := by
    simpa using (hasDerivAt_id x).div_const β
  have h2 : HasDerivAt (fun t : ℝ ↦ (t / β) ^ γ) ((1 / β) * γ * (x / β) ^ (γ - 1)) x :=
    h1.rpow_const (Or.inl hxb)
  have h3 : HasDerivAt (fun t : ℝ ↦ (t / β) ^ γ + lam) ((1 / β) * γ * (x / β) ^ (γ - 1)) x :=
    h2.add_const lam
  have h4 : HasDerivAt (fun t : ℝ ↦ ((t / β) ^ γ + lam) ^ τ)
      (((1 / β) * γ * (x / β) ^ (γ - 1)) * τ * ((x / β) ^ γ + lam) ^ (τ - 1)) x :=
    h3.rpow_const (Or.inl hbase)
  have h5 : HasDerivAt (fun t : ℝ ↦ (lam ^ (1 - τ) * ((t / β) ^ γ + lam) ^ τ - lam) / τ)
      ((γ / β) * (x / β) ^ (γ - 1) * lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ (τ - 1)) x := by
    refine (((h4.const_mul (lam ^ (1 - τ))).sub_const lam).div_const τ).congr_deriv ?_
    field_simp [hτ, hβ.ne']
  refine h5.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hx] with t ht
  exact jeongWeibullCumHazard_of_pos γ β lam τ ht

/-- Derivative of `jeongWeibullCDF` at every `x > 0` equals `jeongWeibullPDFReal`. -/
theorem hasDerivAt_jeongWeibullCDF {γ β lam τ x : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ ≠ 0) (hx : 0 < x) :
    HasDerivAt (jeongWeibullCDF γ β lam τ) (jeongWeibullPDFReal γ β lam τ x) x := by
  have hd := ((hasDerivAt_jeongWeibullCumHazard hγ hβ hlam hτ hx).neg.exp).const_sub 1
  rw [jeongWeibullPDFReal_of_pos hγ hβ hlam hτ hx]
  refine hd.congr_deriv ?_
  have hS : Real.exp (-jeongWeibullCumHazard γ β lam τ x) = jeongWeibullSurvival γ β lam τ x := rfl
  simp only [Pi.neg_apply, hS]
  ring

/-- `jeongWeibullCumHazard` is strictly increasing on `[0, ∞)` for `0 < γ, β, lam` and `τ ≠ 0`. -/
theorem strictMonoOn_jeongWeibullCumHazard_Ici {γ β lam τ : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ ≠ 0) :
    StrictMonoOn (jeongWeibullCumHazard γ β lam τ) (Set.Ici 0) := by
  intro x hx y _ hxy
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [jeongWeibullCumHazard_of_nonpos γ β lam τ le_rfl]
    exact jeongWeibullCumHazard_pos hβ hlam hτ hxy
  · have hy_pos : 0 < y := hx_pos.trans hxy
    rw [jeongWeibullCumHazard_eq_of_pos hβ hlam τ hx_pos,
      jeongWeibullCumHazard_eq_of_pos hβ hlam τ hy_pos]
    have hpow : (x / β) ^ γ < (y / β) ^ γ :=
      Real.rpow_lt_rpow (div_pos hx_pos hβ).le (div_lt_div_of_pos_right hxy hβ) hγ
    have hu_lt : 1 + (x / β) ^ γ / lam < 1 + (y / β) ^ γ / lam := by gcongr
    have hu1_pos : 0 < 1 + (x / β) ^ γ / lam := by
      have : 0 < (x / β) ^ γ := Real.rpow_pos_of_pos (div_pos hx_pos hβ) γ
      positivity
    rcases hτ.lt_or_gt with hneg | hpos
    · have hrpow : (1 + (y / β) ^ γ / lam) ^ τ < (1 + (x / β) ^ γ / lam) ^ τ := by
        rw [← neg_neg τ, Real.rpow_neg (hu1_pos.le.trans hu_lt.le), Real.rpow_neg hu1_pos.le]
        exact inv_strictAnti₀ (Real.rpow_pos_of_pos hu1_pos _)
          (Real.rpow_lt_rpow hu1_pos.le hu_lt (neg_pos.mpr hneg))
      have hnum : lam * ((1 + (y / β) ^ γ / lam) ^ τ - 1) <
          lam * ((1 + (x / β) ^ γ / lam) ^ τ - 1) := by gcongr
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_lt_mul_of_neg_right hnum (inv_lt_zero.mpr hneg)
    · have hrpow : (1 + (x / β) ^ γ / lam) ^ τ < (1 + (y / β) ^ γ / lam) ^ τ :=
        Real.rpow_lt_rpow hu1_pos.le hu_lt hpos
      have hnum : lam * ((1 + (x / β) ^ γ / lam) ^ τ - 1) <
          lam * ((1 + (y / β) ^ γ / lam) ^ τ - 1) := by gcongr
      exact div_lt_div_of_pos_right hnum hpos

/-- `jeongWeibullCDF` is strictly increasing on `[0, ∞)` when `0 < γ, β, lam` and `τ ≠ 0`. -/
theorem strictMonoOn_jeongWeibullCDF_Ici {γ β lam τ : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ ≠ 0) :
    StrictMonoOn (jeongWeibullCDF γ β lam τ) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [jeongWeibullCDF_def, jeongWeibullCDF_def, jeongWeibullSurvival_def, jeongWeibullSurvival_def]
  linarith [Real.exp_lt_exp.mpr
    (neg_lt_neg (strictMonoOn_jeongWeibullCumHazard_Ici hγ hβ hlam hτ hx hy hxy))]

/-- `jeongWeibullCDF` takes values in `[0, 1)` everywhere on `ℝ` for `0 < β`, `0 < lam`,
`τ ≠ 0`. -/
theorem jeongWeibullCDF_mem_Ico {γ β lam τ : ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ ≠ 0) (x : ℝ) :
    jeongWeibullCDF γ β lam τ x ∈ Set.Ico 0 1 := by
  rw [Set.mem_Ico, jeongWeibullCDF_def]
  exact ⟨sub_nonneg.mpr (jeongWeibullSurvival_le_one hβ hlam hτ x),
    sub_lt_self 1 (jeongWeibullSurvival_pos γ β lam τ x)⟩

/-- `jeongWeibullCDF` is nonnegative everywhere on `ℝ` for `0 < β`, `0 < lam`, `τ ≠ 0`. -/
theorem jeongWeibullCDF_nonneg {γ β lam τ : ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ ≠ 0) (x : ℝ) :
    0 ≤ jeongWeibullCDF γ β lam τ x := (jeongWeibullCDF_mem_Ico hβ hlam hτ x).1

/-- `jeongWeibullCDF` is strictly less than `1` everywhere on `ℝ`. -/
theorem jeongWeibullCDF_lt_one (γ β lam τ x : ℝ) : jeongWeibullCDF γ β lam τ x < 1 := by
  rw [jeongWeibullCDF_def]; exact sub_lt_self 1 (jeongWeibullSurvival_pos γ β lam τ x)

/-- `jeongWeibullCDF` is strictly positive on `(0, ∞)` for `0 < β`, `0 < lam`, `τ ≠ 0`. -/
theorem jeongWeibullCDF_pos {γ β lam τ x : ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ ≠ 0) (hx : 0 < x) :
    0 < jeongWeibullCDF γ β lam τ x := by
  rw [jeongWeibullCDF_def]; exact sub_pos.mpr (jeongWeibullSurvival_lt_one hβ hlam hτ hx)

/-- `jeongWeibullCDF` is monotone on `ℝ` for `0 < γ, β, lam` and `τ ≠ 0`. -/
theorem monotone_jeongWeibullCDF {γ β lam τ : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ ≠ 0) :
    Monotone (jeongWeibullCDF γ β lam τ) := by
  intro x y hxy
  rcases le_or_gt y 0 with hy | hy
  · rw [jeongWeibullCDF_of_nonpos _ _ _ _ (hxy.trans hy), jeongWeibullCDF_of_nonpos _ _ _ _ hy]
  · rcases le_or_gt x 0 with hx | hx
    · rw [jeongWeibullCDF_of_nonpos _ _ _ _ hx]; exact jeongWeibullCDF_nonneg hβ hlam hτ y
    · exact (strictMonoOn_jeongWeibullCDF_Ici hγ hβ hlam hτ).monotoneOn hx.le hy.le hxy

/-- As `x → -∞`, `jeongWeibullCDF` tends to `0`. -/
theorem tendsto_jeongWeibullCDF_atBot (γ β lam τ : ℝ) :
    Tendsto (jeongWeibullCDF γ β lam τ) atBot (𝓝 0) :=
  tendsto_const_nhds.congr' <| (eventually_le_atBot (0 : ℝ)).mono fun _ hx ↦
    (jeongWeibullCDF_of_nonpos γ β lam τ hx).symm

/-- As `x → +∞` with `τ > 0`, `jeongWeibullCDF` tends to `1`. -/
theorem tendsto_jeongWeibullCDF_atTop_of_pos {γ β lam τ : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : 0 < τ) :
    Tendsto (jeongWeibullCDF γ β lam τ) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ ↦ (x / β) ^ γ + lam) atTop atTop :=
    ((tendsto_rpow_atTop hγ).comp (tendsto_id.atTop_div_const hβ)).atTop_add tendsto_const_nhds
  have h2 : Tendsto (fun x : ℝ ↦ (lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ)
      atTop atTop :=
    (((tendsto_rpow_atTop hτ).comp h1).const_mul_atTop
      (Real.rpow_pos_of_pos hlam _)).atTop_add tendsto_const_nhds |>.atTop_div_const hτ
  have hH : Tendsto (jeongWeibullCumHazard γ β lam τ) atTop atTop :=
    h2.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦
      (jeongWeibullCumHazard_of_pos γ β lam τ hx).symm)
  have hS : Tendsto (jeongWeibullSurvival γ β lam τ) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hH
  simpa only [sub_zero] using
    (tendsto_const_nhds.sub hS).congr fun x ↦ (jeongWeibullCDF_def γ β lam τ x).symm

/-- As `x → +∞` with `τ < 0`, `jeongWeibullCDF` tends to `1 - Real.exp (lam / τ)` (which is
strictly less than `1`, and in `(0, 1)` when `0 < lam`). -/
theorem tendsto_jeongWeibullCDF_atTop_of_neg {γ β : ℝ} (lam : ℝ) {τ : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hτ : τ < 0) :
    Tendsto (jeongWeibullCDF γ β lam τ) atTop (𝓝 (1 - Real.exp (lam / τ))) := by
  have h1 : Tendsto (fun x : ℝ ↦ (x / β) ^ γ + lam) atTop atTop :=
    ((tendsto_rpow_atTop hγ).comp (tendsto_id.atTop_div_const hβ)).atTop_add tendsto_const_nhds
  have h2 : Tendsto (fun x : ℝ ↦ ((x / β) ^ γ + lam) ^ τ) atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop (neg_pos.mpr hτ)).comp h1).congr fun x ↦ ?_
    simp only [Function.comp_apply, neg_neg]
  have h3 : Tendsto (fun x : ℝ ↦ (lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ)
      atTop (𝓝 (-lam / τ)) := by
    simpa only [mul_zero, zero_sub] using
      (((tendsto_const_nhds.mul h2).sub tendsto_const_nhds).div_const τ)
  have hH : Tendsto (jeongWeibullCumHazard γ β lam τ) atTop (𝓝 (-lam / τ)) :=
    h3.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦
      (jeongWeibullCumHazard_of_pos γ β lam τ hx).symm)
  have hS : Tendsto (jeongWeibullSurvival γ β lam τ) atTop (𝓝 (Real.exp (lam / τ))) := by
    have hexp := (Real.continuous_exp.continuousAt.tendsto.comp hH.neg).congr
      fun x ↦ (jeongWeibullSurvival_def γ β lam τ x).symm
    simpa only [Function.comp_apply, neg_div, neg_neg] using hexp
  exact (tendsto_const_nhds.sub hS).congr fun x ↦ (jeongWeibullCDF_def γ β lam τ x).symm

/-- For `0 < γ, β, lam, τ`, `jeongWeibullCDF γ β lam τ` satisfies `ProbabilityTheory.IsCdf`. -/
theorem isCdf_jeongWeibullCDF {γ β lam τ : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : 0 < τ) :
    ProbabilityTheory.IsCdf (jeongWeibullCDF γ β lam τ) where
  monotone := monotone_jeongWeibullCDF hγ hβ hlam hτ.ne'
  continuousWithinAt_Ici _ := (continuous_jeongWeibullCDF hγ hβ hlam τ).continuousWithinAt
  tendsto_atBot := tendsto_jeongWeibullCDF_atBot γ β lam τ
  tendsto_atTop := tendsto_jeongWeibullCDF_atTop_of_pos hγ hβ hlam hτ

private theorem lintegral_jeongWeibullPDF_eq_of_tendsto {γ β lam τ L : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ ≠ 0)
    (htop : Tendsto (jeongWeibullCDF γ β lam τ) atTop (𝓝 L)) :
    ∫⁻ x, jeongWeibullPDF γ β lam τ x = ENNReal.ofReal L := by
  simp_rw [jeongWeibullPDF_eq_ofReal]
  exact lintegral_ofReal_eq_of_tendsto_atTop (continuous_jeongWeibullCDF hγ hβ hlam τ)
    (fun _ hx ↦ jeongWeibullCDF_of_nonpos γ β lam τ hx) (jeongWeibullPDFReal_nonneg γ β lam τ)
    (fun _ hx ↦ jeongWeibullPDFReal_of_nonpos γ β lam τ hx)
    (measurable_jeongWeibullPDFReal γ β lam τ) (continuousOn_jeongWeibullPDFReal_Ioi hγ hβ hlam hτ)
    (fun _ hx ↦ hasDerivAt_jeongWeibullCDF hγ hβ hlam hτ hx) htop

/-- For `0 < γ, β, lam, τ`, the `ℝ≥0∞`-valued Jeong density integrates to `1`. -/
theorem lintegral_jeongWeibullPDF_eq_one {γ β lam τ : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : 0 < τ) :
    ∫⁻ x, jeongWeibullPDF γ β lam τ x = 1 := by
  rw [lintegral_jeongWeibullPDF_eq_of_tendsto hγ hβ hlam hτ.ne'
    (tendsto_jeongWeibullCDF_atTop_of_pos hγ hβ hlam hτ), ENNReal.ofReal_one]

/-- For `0 < γ, β, lam` and `τ < 0`, the Jeong density integrates to the defective mass
`ENNReal.ofReal (1 - Real.exp (lam / τ))`. -/
theorem lintegral_jeongWeibullPDF_of_neg {γ β lam τ : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ < 0) :
    ∫⁻ x, jeongWeibullPDF γ β lam τ x = ENNReal.ofReal (1 - Real.exp (lam / τ)) :=
  lintegral_jeongWeibullPDF_eq_of_tendsto hγ hβ hlam hτ.ne
    (tendsto_jeongWeibullCDF_atTop_of_neg lam hγ hβ hτ)

/-- For `0 < γ, β, lam` and `τ < 0`, the total mass of `jeongWeibullPDF` is strictly less than
`1`. -/
theorem lintegral_jeongWeibullPDF_lt_one_of_neg {γ β lam τ : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ < 0) :
    ∫⁻ x, jeongWeibullPDF γ β lam τ x < 1 := by
  rw [lintegral_jeongWeibullPDF_of_neg hγ hβ hlam hτ, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (sub_lt_self 1 (Real.exp_pos (lam / τ)))

/-- For `0 < γ, β, lam, τ`, `jeongWeibullMeasure γ β lam τ` is a probability measure. -/
theorem isProbabilityMeasure_jeongWeibullMeasure {γ β lam τ : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : 0 < τ) :
    IsProbabilityMeasure (jeongWeibullMeasure γ β lam τ) := by
  constructor
  rw [jeongWeibullMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_jeongWeibullPDF_eq_one hγ hβ hlam hτ]

/-- `jeongWeibullMeasure γ β lam τ` is a probability measure if and only if all four parameters
`γ, β, lam, τ` are strictly positive. -/
@[simp]
theorem isProbabilityMeasure_jeongWeibullMeasure_iff {γ β lam τ : ℝ} :
    IsProbabilityMeasure (jeongWeibullMeasure γ β lam τ) ↔
      0 < γ ∧ 0 < β ∧ 0 < lam ∧ 0 < τ := by
  constructor
  · intro hp
    by_cases hvalid : 0 < γ ∧ 0 < β ∧ 0 < lam ∧ τ ≠ 0
    · rcases hvalid with ⟨hγ, hβ, hlam, hτ⟩
      rcases hτ.lt_or_gt with hneg | hpos
      · have h1 : jeongWeibullMeasure γ β lam τ Set.univ = 1 :=
          @IsProbabilityMeasure.measure_univ ℝ _ _ hp
        rw [jeongWeibullMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
          at h1
        exact absurd h1 (lintegral_jeongWeibullPDF_lt_one_of_neg hγ hβ hlam hneg).ne
      · exact ⟨hγ, hβ, hlam, hpos⟩
    · rw [jeongWeibullMeasure_of_not_valid hvalid] at hp
      have h1 : (0 : Measure ℝ) Set.univ = 1 := @IsProbabilityMeasure.measure_univ ℝ _ _ hp
      exact absurd (h1 : (0 : ℝ≥0∞) = 1) zero_ne_one
  · rintro ⟨hγ, hβ, hlam, hτ⟩
    exact isProbabilityMeasure_jeongWeibullMeasure hγ hβ hlam hτ

/-- Every `jeongWeibullMeasure` is a finite measure, including for `τ ≤ 0` and invalid parameters.
-/
instance instIsFiniteMeasureJeongWeibullMeasure (γ β lam τ : ℝ) :
    IsFiniteMeasure (jeongWeibullMeasure γ β lam τ) := by
  by_cases hvalid : 0 < γ ∧ 0 < β ∧ 0 < lam ∧ τ ≠ 0
  · rcases hvalid with ⟨hγ, hβ, hlam, hτ⟩
    rcases hτ.lt_or_gt with hneg | hpos
    · refine ⟨?_⟩
      rw [jeongWeibullMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact (lintegral_jeongWeibullPDF_lt_one_of_neg hγ hβ hlam hneg).trans ENNReal.one_lt_top
    · let _ := isProbabilityMeasure_jeongWeibullMeasure hγ hβ hlam hpos; infer_instance
  · rw [jeongWeibullMeasure_of_not_valid hvalid]; infer_instance

/-- The CDF of `jeongWeibullMeasure γ β lam τ` equals `jeongWeibullCDF γ β lam τ` for
`0 < γ, β, lam, τ`. -/
theorem cdf_jeongWeibullMeasure_eq {γ β lam τ : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : 0 < τ) (x : ℝ) :
    cdf (jeongWeibullMeasure γ β lam τ) x = jeongWeibullCDF γ β lam τ x := by
  rw [jeongWeibullMeasure_def, funext (jeongWeibullPDF_eq_ofReal γ β lam τ)]
  exact cdf_withDensity_ofReal_eq_of_tendsto (continuous_jeongWeibullCDF hγ hβ hlam τ)
    (fun _ hx ↦ jeongWeibullCDF_of_nonpos γ β lam τ hx) (jeongWeibullPDFReal_nonneg γ β lam τ)
    (fun _ hx ↦ jeongWeibullPDFReal_of_nonpos γ β lam τ hx)
    (measurable_jeongWeibullPDFReal γ β lam τ)
    (continuousOn_jeongWeibullPDFReal_Ioi hγ hβ hlam hτ.ne')
    (fun _ hx ↦ hasDerivAt_jeongWeibullCDF hγ hβ hlam hτ.ne' hx)
    (tendsto_jeongWeibullCDF_atTop_of_pos hγ hβ hlam hτ) x

/-- Bridge from `ProbabilityTheory.survivalFun` of `jeongWeibullMeasure` to
`jeongWeibullSurvival`. -/
theorem survivalFun_jeongWeibullMeasure_eq {γ β lam τ : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : 0 < τ) (x : ℝ) :
    survivalFun (jeongWeibullMeasure γ β lam τ) x = jeongWeibullSurvival γ β lam τ x := by
  rw [survivalFun_def, cdf_jeongWeibullMeasure_eq hγ hβ hlam hτ x, jeongWeibullCDF_def,
    sub_sub_cancel]

/-- Bridge from `ProbabilityTheory.hazardRate` of `jeongWeibullMeasure` to `jeongWeibullHazard`
on `(0, ∞)`. -/
theorem hazardRate_jeongWeibullMeasure_eq {γ β lam τ x : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : 0 < τ) (hx : 0 < x) :
    hazardRate (jeongWeibullMeasure γ β lam τ) x = jeongWeibullHazard γ β lam τ x := by
  have hcdf_eq : (cdf (jeongWeibullMeasure γ β lam τ) : ℝ → ℝ) = jeongWeibullCDF γ β lam τ :=
    funext (cdf_jeongWeibullMeasure_eq hγ hβ hlam hτ)
  have hd : HasDerivAt (cdf (jeongWeibullMeasure γ β lam τ)) (jeongWeibullPDFReal γ β lam τ x) x :=
    hcdf_eq ▸ hasDerivAt_jeongWeibullCDF hγ hβ hlam hτ.ne' hx
  have hS : 0 < survivalFun (jeongWeibullMeasure γ β lam τ) x := by
    rw [survivalFun_jeongWeibullMeasure_eq hγ hβ hlam hτ x]
    exact jeongWeibullSurvival_pos γ β lam τ x
  rw [hazardRate_eq_div_of_hasDerivAt hd hS, survivalFun_jeongWeibullMeasure_eq hγ hβ hlam hτ x,
    jeongWeibullPDFReal_div_survival_eq_hazard γ β lam hτ.ne' x]

/-- Integrability of `jeongWeibullPDFReal` for all parameter values. -/
theorem integrable_jeongWeibullPDFReal (γ β lam τ : ℝ) :
    Integrable (jeongWeibullPDFReal γ β lam τ) := by
  by_cases hvalid : 0 < γ ∧ 0 < β ∧ 0 < lam ∧ τ ≠ 0
  · rcases hvalid with ⟨hγ, hβ, hlam, hτ⟩
    rcases hτ.lt_or_gt with hneg | hpos
    · have h := lintegral_jeongWeibullPDF_of_neg hγ hβ hlam hneg
      simp_rw [jeongWeibullPDF_eq_ofReal] at h
      exact integrable_of_lintegral_ofReal_eq (measurable_jeongWeibullPDFReal γ β lam τ)
        (jeongWeibullPDFReal_nonneg γ β lam τ) h
    · have h := lintegral_jeongWeibullPDF_eq_one hγ hβ hlam hpos
      simp_rw [jeongWeibullPDF_eq_ofReal, ← ENNReal.ofReal_one] at h
      exact integrable_of_lintegral_ofReal_eq (measurable_jeongWeibullPDFReal γ β lam τ)
        (jeongWeibullPDFReal_nonneg γ β lam τ) h
  · have hzero : jeongWeibullPDFReal γ β lam τ = fun _ ↦ 0 := by
      funext x; simp only [jeongWeibullPDFReal]
      rw [ite_eq_right (fun hx ↦ hvalid ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩)]
    rw [hzero]; exact integrable_zero ℝ ℝ volume

/-- For `0 < γ, β, lam, τ`, the real Jeong density integrates to `1`. -/
theorem integral_jeongWeibullPDFReal_of_pos {γ β lam τ : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : 0 < τ) :
    ∫ x, jeongWeibullPDFReal γ β lam τ x = 1 := by
  have h := lintegral_jeongWeibullPDF_eq_one hγ hβ hlam hτ
  simp_rw [jeongWeibullPDF_eq_ofReal, ← ENNReal.ofReal_one] at h
  exact integral_of_lintegral_ofReal_eq (measurable_jeongWeibullPDFReal γ β lam τ)
    (jeongWeibullPDFReal_nonneg γ β lam τ) h zero_le_one

/-- For `0 < γ, β, lam` and `τ < 0`, the real Jeong density integrates to the defective total
mass `1 - Real.exp (lam / τ) < 1`. -/
theorem integral_jeongWeibullPDFReal_of_neg {γ β lam τ : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ < 0) :
    ∫ x, jeongWeibullPDFReal γ β lam τ x = 1 - Real.exp (lam / τ) := by
  have h := lintegral_jeongWeibullPDF_of_neg hγ hβ hlam hτ
  simp_rw [jeongWeibullPDF_eq_ofReal] at h
  exact integral_of_lintegral_ofReal_eq (measurable_jeongWeibullPDFReal γ β lam τ)
    (jeongWeibullPDFReal_nonneg γ β lam τ) h
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (div_nonpos_of_nonneg_of_nonpos hlam.le hτ.le)))

end AnalyticProperties

/-! ### Specializations and parameter limits (`τ = 1`, `τ → 0`, `τ → ±∞`) -/

section SpecializationsAndLimits

/-- At `τ = 1`, `jeongWeibullCDF` reduces to the two-parameter Weibull CDF, independently of
`lam`. Holds for all real `γ, β, lam` and in particular on the positive parameter domain. -/
theorem jeongWeibullCDF_tau_one (γ β lam x : ℝ) :
    jeongWeibullCDF γ β lam 1 x = if x ≤ 0 then 0 else 1 - Real.exp (-(x / β) ^ γ) := by
  by_cases hx : x ≤ 0
  · rw [jeongWeibullCDF_of_nonpos γ β lam 1 hx, ite_eq_left hx]
  · rw [jeongWeibullCDF_of_pos γ β lam 1 (not_le.mp hx), ite_eq_right hx]
    simp [sub_self, Real.rpow_zero, Real.rpow_one]

/-- At `τ = 1`, `jeongWeibullPDFReal` coincides everywhere with
`TauCeti.Probability.weibullPDFReal`. -/
theorem jeongWeibullPDFReal_tau_one {γ β lam : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (x : ℝ) :
    jeongWeibullPDFReal γ β lam 1 x = TauCeti.Probability.weibullPDFReal γ β x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [jeongWeibullPDFReal_of_nonpos γ β lam 1 hx, TauCeti.Probability.weibullPDFReal_of_nonpos hx]
  · rw [jeongWeibullPDFReal_of_pos hγ hβ hlam one_ne_zero hx,
      TauCeti.Probability.weibullPDFReal_of_pos hγ hβ hx, jeongWeibullSurvival_def,
      jeongWeibullCumHazard_of_pos γ β lam 1 hx]
    simp [sub_self, Real.rpow_zero, Real.rpow_one]

/-- At `τ = 1`, `jeongWeibullMeasure` coincides with `TauCeti.Probability.weibullMeasure`. -/
theorem jeongWeibullMeasure_tau_one {γ β lam : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) :
    jeongWeibullMeasure γ β lam 1 = TauCeti.Probability.weibullMeasure γ β := by
  rw [jeongWeibullMeasure_def, TauCeti.Probability.weibullMeasure_def]
  congr 1; ext x
  rw [jeongWeibullPDF_eq_ofReal, TauCeti.Probability.weibullPDF_eq_ofReal,
    jeongWeibullPDFReal_tau_one hγ hβ hlam x]

/-- Cumulative distribution function of the three-parameter generalized Weibull limit as `τ → 0`:
`1 - (1 + (x / β) ^ γ / lam) ^ (-lam)` for `x > 0` and `0` for `x ≤ 0`. -/
def threeParamWeibullCDF (γ β lam x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else 1 - (1 + (x / β) ^ γ / lam) ^ (-lam)

/-- Definitional unfolding of `threeParamWeibullCDF`. -/
theorem threeParamWeibullCDF_def (γ β lam x : ℝ) :
    threeParamWeibullCDF γ β lam x =
      if x ≤ 0 then 0 else 1 - (1 + (x / β) ^ γ / lam) ^ (-lam) := (rfl)

/-- On `(-∞, 0]`, `threeParamWeibullCDF` vanishes. -/
@[simp]
theorem threeParamWeibullCDF_of_nonpos (γ β lam : ℝ) {x : ℝ} (hx : x ≤ 0) :
    threeParamWeibullCDF γ β lam x = 0 := by simp [threeParamWeibullCDF, hx]

/-- On `(0, ∞)`, `threeParamWeibullCDF` evaluates to `1 - (1 + (x / β) ^ γ / lam) ^ (-lam)`. -/
theorem threeParamWeibullCDF_of_pos (γ β lam : ℝ) {x : ℝ} (hx : 0 < x) :
    threeParamWeibullCDF γ β lam x = 1 - (1 + (x / β) ^ γ / lam) ^ (-lam) := by
  rw [threeParamWeibullCDF, ite_eq_right (not_le.mpr hx)]

/-- Real-valued probability density function of the three-parameter generalized Weibull
distribution (`τ → 0` limit). -/
def threeParamWeibullPDFReal (γ β lam x : ℝ) : ℝ :=
  if 0 < γ ∧ 0 < β ∧ 0 < lam ∧ 0 < x then
    (γ / β) * (x / β) ^ (γ - 1) * (1 + (x / β) ^ γ / lam) ^ (-lam - 1)
  else 0

/-- Definitional unfolding of `threeParamWeibullPDFReal`. -/
theorem threeParamWeibullPDFReal_def (γ β lam x : ℝ) :
    threeParamWeibullPDFReal γ β lam x =
      if 0 < γ ∧ 0 < β ∧ 0 < lam ∧ 0 < x then
        (γ / β) * (x / β) ^ (γ - 1) * (1 + (x / β) ^ γ / lam) ^ (-lam - 1)
      else 0 := (rfl)

/-- On `(-∞, 0]`, `threeParamWeibullPDFReal` vanishes. -/
@[simp]
theorem threeParamWeibullPDFReal_of_nonpos (γ β lam : ℝ) {x : ℝ} (hx : x ≤ 0) :
    threeParamWeibullPDFReal γ β lam x = 0 := by simp [threeParamWeibullPDFReal, not_lt.mpr hx]

/-- Pointwise evaluation of `threeParamWeibullPDFReal` at positive parameters and `0 < x`. -/
@[simp]
theorem threeParamWeibullPDFReal_of_pos {γ β lam x : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hx : 0 < x) :
    threeParamWeibullPDFReal γ β lam x =
      (γ / β) * (x / β) ^ (γ - 1) * (1 + (x / β) ^ γ / lam) ^ (-lam - 1) := by
  simp [threeParamWeibullPDFReal, hγ, hβ, hlam, hx]

/-- `threeParamWeibullPDFReal` is everywhere nonnegative. -/
theorem threeParamWeibullPDFReal_nonneg (γ β lam x : ℝ) :
    0 ≤ threeParamWeibullPDFReal γ β lam x := by
  rw [threeParamWeibullPDFReal]
  split_ifs with h
  · rcases h with ⟨_, hβ, hlam, hx⟩
    have h1 : 0 ≤ (x / β) ^ (γ - 1) := Real.rpow_nonneg (div_pos hx hβ).le _
    have h2 : 0 ≤ (1 + (x / β) ^ γ / lam) ^ (-lam - 1) := Real.rpow_nonneg (by positivity) _
    positivity
  · exact le_rfl

/-- Measurability of `threeParamWeibullPDFReal` in `x`. -/
@[fun_prop]
theorem measurable_threeParamWeibullPDFReal (γ β lam : ℝ) :
    Measurable (threeParamWeibullPDFReal γ β lam) := by
  unfold threeParamWeibullPDFReal
  exact Measurable.ite (by measurability) (by fun_prop) measurable_const

/-- `ℝ≥0∞`-valued density of the three-parameter generalized Weibull distribution. -/
def threeParamWeibullPDF (γ β lam x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (threeParamWeibullPDFReal γ β lam x)

/-- Definitional unfolding of `threeParamWeibullPDF`. -/
theorem threeParamWeibullPDF_def (γ β lam x : ℝ) :
    threeParamWeibullPDF γ β lam x = ENNReal.ofReal (threeParamWeibullPDFReal γ β lam x) := (rfl)

/-- Coercion identity for `threeParamWeibullPDF`. -/
theorem threeParamWeibullPDF_eq_ofReal (γ β lam x : ℝ) :
    threeParamWeibullPDF γ β lam x = ENNReal.ofReal (threeParamWeibullPDFReal γ β lam x) := (rfl)

/-- On `(-∞, 0]`, `threeParamWeibullPDF` vanishes. -/
@[simp]
theorem threeParamWeibullPDF_of_nonpos (γ β lam : ℝ) {x : ℝ} (hx : x ≤ 0) :
    threeParamWeibullPDF γ β lam x = 0 := by
  rw [threeParamWeibullPDF_def, threeParamWeibullPDFReal_of_nonpos γ β lam hx, ENNReal.ofReal_zero]

/-- Measurability of `threeParamWeibullPDF` in `x`. -/
@[fun_prop]
theorem measurable_threeParamWeibullPDF (γ β lam : ℝ) :
    Measurable (threeParamWeibullPDF γ β lam) :=
  (measurable_threeParamWeibullPDFReal γ β lam).ennreal_ofReal

/-- Borel measure on `ℝ` induced by `threeParamWeibullPDF`. -/
def threeParamWeibullMeasure (γ β lam : ℝ) : Measure ℝ :=
  volume.withDensity (threeParamWeibullPDF γ β lam)

/-- Definitional unfolding of `threeParamWeibullMeasure`. -/
theorem threeParamWeibullMeasure_def (γ β lam : ℝ) :
    threeParamWeibullMeasure γ β lam = volume.withDensity (threeParamWeibullPDF γ β lam) := (rfl)

/-- `threeParamWeibullMeasure` assigns zero mass to `(-∞, 0]`. -/
@[simp]
theorem threeParamWeibullMeasure_Iic_zero (γ β lam : ℝ) :
    threeParamWeibullMeasure γ β lam (Set.Iic 0) = 0 := by
  rw [threeParamWeibullMeasure, withDensity_apply _ measurableSet_Iic]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
  simpa only [Pi.zero_apply] using threeParamWeibullPDF_of_nonpos γ β lam hx

/-- Global continuity of `threeParamWeibullCDF` for `0 < γ, β, lam`. -/
theorem continuous_threeParamWeibullCDF {γ β lam : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) : Continuous (threeParamWeibullCDF γ β lam) := by
  have heq : threeParamWeibullCDF γ β lam =
      fun x ↦ 1 - (1 + (max x 0 / β) ^ γ / lam) ^ (-lam) := by
    ext x
    rcases le_or_gt x 0 with hx | hx
    · rw [threeParamWeibullCDF_of_nonpos γ β lam hx, max_eq_right hx, zero_div,
        Real.zero_rpow hγ.ne', zero_div, add_zero, Real.one_rpow, sub_self]
    · rw [threeParamWeibullCDF_of_pos γ β lam hx, max_eq_left hx.le]
  rw [heq]
  have h1 : Continuous fun x : ℝ ↦ (max x 0 / β) ^ γ :=
    ((continuous_id.max continuous_const).div_const β).rpow_const fun _ ↦ Or.inr hγ.le
  have h2 : Continuous fun x : ℝ ↦ (1 + (max x 0 / β) ^ γ / lam) ^ (-lam) :=
    (continuous_const.add (h1.div_const lam)).rpow_const fun x ↦ Or.inl <| ne_of_gt <|
      add_pos_of_pos_of_nonneg one_pos
        (div_nonneg (Real.rpow_nonneg (div_nonneg (le_max_right x 0) hβ.le) γ) hlam.le)
  exact continuous_const.sub h2

/-- Continuity of `threeParamWeibullPDFReal` on `(0, ∞)` at valid parameters. -/
theorem continuousOn_threeParamWeibullPDFReal_Ioi {γ β lam : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) :
    ContinuousOn (threeParamWeibullPDFReal γ β lam) (Set.Ioi 0) := by
  have heq : Set.EqOn (threeParamWeibullPDFReal γ β lam)
      (fun x ↦ (γ / β) * (x / β) ^ (γ - 1) * (1 + (x / β) ^ γ / lam) ^ (-lam - 1))
      (Set.Ioi 0) := fun _ hx ↦ threeParamWeibullPDFReal_of_pos hγ hβ hlam hx
  refine ContinuousOn.congr ?_ heq
  have h1 : ContinuousOn (fun x : ℝ ↦ (x / β) ^ (γ - 1)) (Set.Ioi 0) :=
    (continuous_id.div_const β).continuousOn.rpow_const fun _ hx ↦ Or.inl (div_pos hx hβ).ne'
  have h2 : ContinuousOn (fun x : ℝ ↦ 1 + (x / β) ^ γ / lam) (Set.Ioi 0) :=
    continuousOn_const.add (((continuous_id.div_const β).continuousOn.rpow_const fun _ hx ↦
      Or.inl (div_pos hx hβ).ne').div_const lam)
  have h3 : ContinuousOn (fun x : ℝ ↦ (1 + (x / β) ^ γ / lam) ^ (-lam - 1)) (Set.Ioi 0) :=
    h2.rpow_const fun _ hx ↦ Or.inl <| ne_of_gt <|
      add_pos_of_pos_of_nonneg one_pos
        (div_nonneg (Real.rpow_nonneg (div_pos hx hβ).le γ) hlam.le)
  exact (continuousOn_const.mul h1).mul h3

/-- Derivative of `threeParamWeibullCDF` at every `x > 0` equals `threeParamWeibullPDFReal`. -/
theorem hasDerivAt_threeParamWeibullCDF {γ β lam x : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hx : 0 < x) :
    HasDerivAt (threeParamWeibullCDF γ β lam) (threeParamWeibullPDFReal γ β lam x) x := by
  have hu_pos : 0 < 1 + (x / β) ^ γ / lam := by
    have : 0 < (x / β) ^ γ / lam := div_pos (Real.rpow_pos_of_pos (div_pos hx hβ) γ) hlam
    linarith
  have h1 : HasDerivAt (fun t : ℝ ↦ t / β) (1 / β) x := by
    simpa using (hasDerivAt_id x).div_const β
  have h2 : HasDerivAt (fun t : ℝ ↦ (t / β) ^ γ) ((1 / β) * γ * (x / β) ^ (γ - 1)) x :=
    h1.rpow_const (Or.inl (div_pos hx hβ).ne')
  have h3 : HasDerivAt (fun t : ℝ ↦ 1 + (t / β) ^ γ / lam)
      (((1 / β) * γ * (x / β) ^ (γ - 1)) / lam) x := (h2.div_const lam).const_add 1
  have h4 : HasDerivAt (fun t : ℝ ↦ (1 + (t / β) ^ γ / lam) ^ (-lam))
      ((((1 / β) * γ * (x / β) ^ (γ - 1)) / lam) * (-lam) *
        (1 + (x / β) ^ γ / lam) ^ (-lam - 1)) x := h3.rpow_const (Or.inl hu_pos.ne')
  have h5 : HasDerivAt (fun t : ℝ ↦ 1 - (1 + (t / β) ^ γ / lam) ^ (-lam))
      (threeParamWeibullPDFReal γ β lam x) x := by
    rw [threeParamWeibullPDFReal_of_pos hγ hβ hlam hx]
    refine (h4.const_sub 1).congr_deriv ?_
    field_simp [hβ.ne', hlam.ne']
  refine h5.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hx] with t ht
  exact threeParamWeibullCDF_of_pos γ β lam ht

/-- `threeParamWeibullCDF` is monotone on `ℝ` for `0 < γ, β, lam`. -/
theorem monotone_threeParamWeibullCDF {γ β lam : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) : Monotone (threeParamWeibullCDF γ β lam) := by
  intro x y hxy
  rcases le_or_gt y 0 with hy | hy
  · rw [threeParamWeibullCDF_of_nonpos γ β lam (hxy.trans hy),
      threeParamWeibullCDF_of_nonpos γ β lam hy]
  · rcases le_or_gt x 0 with hx | hx
    · rw [threeParamWeibullCDF_of_nonpos γ β lam hx, threeParamWeibullCDF_of_pos γ β lam hy]
      have hu : 1 ≤ 1 + (y / β) ^ γ / lam := by
        have : 0 ≤ (y / β) ^ γ / lam := div_nonneg (Real.rpow_nonneg (div_pos hy hβ).le γ) hlam.le
        linarith
      exact sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos hu (neg_nonpos.mpr hlam.le))
    · rw [threeParamWeibullCDF_of_pos γ β lam hx, threeParamWeibullCDF_of_pos γ β lam hy]
      have hpow : (x / β) ^ γ ≤ (y / β) ^ γ :=
        Real.rpow_le_rpow (div_pos hx hβ).le (div_le_div_of_nonneg_right hxy hβ.le) hγ.le
      have hu1_pos : 0 < 1 + (x / β) ^ γ / lam := by
        have : 0 < (x / β) ^ γ / lam := div_pos (Real.rpow_pos_of_pos (div_pos hx hβ) γ) hlam
        linarith
      have hu_le : 1 + (x / β) ^ γ / lam ≤ 1 + (y / β) ^ γ / lam := by gcongr
      have hrpow : (1 + (y / β) ^ γ / lam) ^ (-lam) ≤ (1 + (x / β) ^ γ / lam) ^ (-lam) := by
        rw [Real.rpow_neg (hu1_pos.le.trans hu_le), Real.rpow_neg hu1_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hu1_pos lam)
          (Real.rpow_le_rpow hu1_pos.le hu_le hlam.le)
      linarith

/-- For `0 < γ, β, lam`, `threeParamWeibullCDF` satisfies `ProbabilityTheory.IsCdf`. -/
theorem isCdf_threeParamWeibullCDF {γ β lam : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) :
    ProbabilityTheory.IsCdf (threeParamWeibullCDF γ β lam) where
  monotone := monotone_threeParamWeibullCDF hγ hβ hlam
  continuousWithinAt_Ici _ := (continuous_threeParamWeibullCDF hγ hβ hlam).continuousWithinAt
  tendsto_atBot := tendsto_const_nhds.congr' <| (eventually_le_atBot (0 : ℝ)).mono fun _ hx ↦
    (threeParamWeibullCDF_of_nonpos γ β lam hx).symm
  tendsto_atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 + (x / β) ^ γ / lam) atTop atTop :=
      tendsto_const_nhds.add_atTop
        (((tendsto_rpow_atTop hγ).comp (tendsto_id.atTop_div_const hβ)).atTop_div_const hlam)
    have h2 : Tendsto (fun x : ℝ ↦ (1 + (x / β) ^ γ / lam) ^ (-lam)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop hlam).comp h1).congr fun _ ↦ rfl
    have h3 : Tendsto (fun x : ℝ ↦ 1 - (1 + (x / β) ^ γ / lam) ^ (-lam)) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub h2
    exact h3.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦
      (threeParamWeibullCDF_of_pos γ β lam hx).symm)

/-- For `0 < γ, β, lam`, `threeParamWeibullMeasure` is a probability measure. -/
theorem isProbabilityMeasure_threeParamWeibullMeasure {γ β lam : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) :
    IsProbabilityMeasure (threeParamWeibullMeasure γ β lam) := by
  rw [threeParamWeibullMeasure_def, funext (threeParamWeibullPDF_eq_ofReal γ β lam)]
  exact isProbabilityMeasure_withDensity_ofReal (continuous_threeParamWeibullCDF hγ hβ hlam)
    (fun _ hx ↦ threeParamWeibullCDF_of_nonpos γ β lam hx)
    (threeParamWeibullPDFReal_nonneg γ β lam)
    (fun _ hx ↦ threeParamWeibullPDFReal_of_nonpos γ β lam hx)
    (measurable_threeParamWeibullPDFReal γ β lam)
    (continuousOn_threeParamWeibullPDFReal_Ioi hγ hβ hlam)
    (fun _ hx ↦ hasDerivAt_threeParamWeibullCDF hγ hβ hlam hx)
    (isCdf_threeParamWeibullCDF hγ hβ hlam).tendsto_atTop

/-- The CDF of `threeParamWeibullMeasure` coincides everywhere with `threeParamWeibullCDF`. -/
theorem cdf_threeParamWeibullMeasure_eq {γ β lam : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (x : ℝ) :
    cdf (threeParamWeibullMeasure γ β lam) x = threeParamWeibullCDF γ β lam x := by
  rw [threeParamWeibullMeasure_def, funext (threeParamWeibullPDF_eq_ofReal γ β lam)]
  exact cdf_withDensity_ofReal_eq_of_tendsto (continuous_threeParamWeibullCDF hγ hβ hlam)
    (fun _ hx ↦ threeParamWeibullCDF_of_nonpos γ β lam hx)
    (threeParamWeibullPDFReal_nonneg γ β lam)
    (fun _ hx ↦ threeParamWeibullPDFReal_of_nonpos γ β lam hx)
    (measurable_threeParamWeibullPDFReal γ β lam)
    (continuousOn_threeParamWeibullPDFReal_Ioi hγ hβ hlam)
    (fun _ hx ↦ hasDerivAt_threeParamWeibullCDF hγ hβ hlam hx)
    (isCdf_threeParamWeibullCDF hγ hβ hlam).tendsto_atTop x

/-- Pointwise limit as `τ → 0` (`τ ≠ 0`): `jeongWeibullCDF γ β lam τ x` converges to
`threeParamWeibullCDF γ β lam x` for `0 < β, lam` and all real `γ` (in particular `γ > 0`). -/
theorem tendsto_jeongWeibullCDF_nhds_zero (γ : ℝ) {β lam : ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (x : ℝ) :
    Tendsto (fun τ ↦ jeongWeibullCDF γ β lam τ x) (𝓝[≠] 0)
      (𝓝 (threeParamWeibullCDF γ β lam x)) := by
  rcases le_or_gt x 0 with hx | hx
  · simp_rw [jeongWeibullCDF_of_nonpos γ β lam _ hx, threeParamWeibullCDF_of_nonpos γ β lam hx]
    exact tendsto_const_nhds
  · set u : ℝ := 1 + (x / β) ^ γ / lam
    have hu_pos : 0 < u := by
      have : 0 < (x / β) ^ γ / lam := div_pos (Real.rpow_pos_of_pos (div_pos hx hβ) γ) hlam
      linarith
    have hd_u : HasDerivAt (fun τ : ℝ ↦ u ^ τ) (Real.log u) 0 := by
      simpa only [id_eq, Real.rpow_zero, mul_one] using (hasDerivAt_id (0 : ℝ)).const_rpow hu_pos
    have hslope : Tendsto (fun τ : ℝ ↦ τ⁻¹ • (lam * u ^ τ - lam * u ^ (0 : ℝ))) (𝓝[≠] 0)
        (𝓝 (lam * Real.log u)) := by
      simpa only [zero_add] using (hd_u.const_mul lam).tendsto_slope_zero
    have hH : Tendsto (fun τ : ℝ ↦ jeongWeibullCumHazard γ β lam τ x) (𝓝[≠] 0)
        (𝓝 (lam * Real.log u)) := by
      refine hslope.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with τ _
      rw [jeongWeibullCumHazard_eq_of_pos hβ hlam τ hx, Real.rpow_zero, mul_one, smul_eq_mul,
        ← div_eq_inv_mul]
      congr 1; ring
    have hS : Tendsto (fun τ : ℝ ↦ jeongWeibullSurvival γ β lam τ x) (𝓝[≠] 0)
        (𝓝 (u ^ (-lam))) := by
      have hexp := (Real.continuous_exp.continuousAt.tendsto.comp hH.neg).congr
        fun τ ↦ (jeongWeibullSurvival_def γ β lam τ x).symm
      have hrpow : Real.exp (-(lam * Real.log u)) = u ^ (-lam) := by
        rw [Real.rpow_def_of_pos hu_pos]; congr 1; ring
      simpa only [Function.comp_apply, hrpow] using hexp
    rw [threeParamWeibullCDF_of_pos γ β lam hx]
    exact (tendsto_const_nhds.sub hS).congr fun τ ↦ (jeongWeibullCDF_def γ β lam τ x).symm

/-- Pointwise limit as `τ → +∞`: for `0 < β, lam`, `0 < x`, and all real `γ` (in particular
`γ > 0`), `jeongWeibullCDF γ β lam τ x` converges to `1`. -/
theorem tendsto_jeongWeibullCDF_atTop_tau (γ : ℝ) {β lam x : ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hx : 0 < x) :
    Tendsto (fun τ ↦ jeongWeibullCDF γ β lam τ x) atTop (𝓝 1) := by
  set u : ℝ := 1 + (x / β) ^ γ / lam
  have hu_gt : 1 < u := by
    have : 0 < (x / β) ^ γ / lam := div_pos (Real.rpow_pos_of_pos (div_pos hx hβ) γ) hlam
    linarith
  have hr_pos : 0 < Real.log u := Real.log_pos hu_gt
  have h_lower : ∀ᶠ τ : ℝ in atTop,
      lam * (Real.log u ^ 2 / 4 * τ - τ⁻¹) ≤ jeongWeibullCumHazard γ β lam τ x := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with τ hτ
    have hτ_pos : 0 < τ := zero_lt_one.trans_le hτ
    have h_exp_half : Real.log u * τ / 2 ≤ Real.exp (Real.log u * τ / 2) := by
      linarith [Real.add_one_le_exp (Real.log u * τ / 2)]
    have h_sq : (Real.log u * τ / 2) ^ 2 ≤ u ^ τ := by
      have h_pow : (Real.log u * τ / 2) ^ 2 ≤ (Real.exp (Real.log u * τ / 2)) ^ 2 :=
        sq_le_sq' (by linarith [show 0 ≤ Real.log u * τ / 2 by positivity]) h_exp_half
      rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (Real.log u * τ / 2) = Real.log u * τ by
        push_cast; ring, ← Real.rpow_def_of_pos (zero_lt_one.trans hu_gt)] at h_pow
      exact h_pow
    rw [jeongWeibullCumHazard_eq_of_pos hβ hlam τ hx, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hlam.le
    rw [show Real.log u ^ 2 / 4 * τ - τ⁻¹ = ((Real.log u * τ / 2) ^ 2 - 1) / τ by
      field_simp [hτ_pos.ne']; ring]
    exact div_le_div_of_nonneg_right (sub_le_sub_right h_sq 1) hτ_pos.le
  have h_rhs : Tendsto (fun τ : ℝ ↦ lam * (Real.log u ^ 2 / 4 * τ - τ⁻¹)) atTop atTop :=
    ((tendsto_id.const_mul_atTop (by positivity)).atTop_add
      (tendsto_inv_atTop_zero.neg.comp tendsto_id)).const_mul_atTop hlam
  have hH : Tendsto (fun τ ↦ jeongWeibullCumHazard γ β lam τ x) atTop atTop :=
    tendsto_atTop_mono' atTop h_lower h_rhs
  have hS : Tendsto (fun τ ↦ jeongWeibullSurvival γ β lam τ x) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hH
  simpa only [sub_zero] using
    (tendsto_const_nhds.sub hS).congr fun τ ↦ (jeongWeibullCDF_def γ β lam τ x).symm

/-- Pointwise limit as `τ → -∞`: for `0 < β, lam`, all real `γ` (in particular `γ > 0`), and all
`x : ℝ`, `jeongWeibullCDF γ β lam τ x` converges to `0`. -/
theorem tendsto_jeongWeibullCDF_atBot_tau (γ : ℝ) {β lam : ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (x : ℝ) :
    Tendsto (fun τ ↦ jeongWeibullCDF γ β lam τ x) atBot (𝓝 0) := by
  rcases le_or_gt x 0 with hx | hx
  · simp_rw [jeongWeibullCDF_of_nonpos γ β lam _ hx]; exact tendsto_const_nhds
  · set u : ℝ := 1 + (x / β) ^ γ / lam
    have hu_gt : 1 < u := by
      have : 0 < (x / β) ^ γ / lam := div_pos (Real.rpow_pos_of_pos (div_pos hx hβ) γ) hlam
      linarith
    have h_pow : Tendsto (fun τ : ℝ ↦ u ^ τ) atBot (𝓝 0) :=
      tendsto_rpow_atBot_of_base_gt_one u hu_gt
    have hH_expr : Tendsto (fun τ : ℝ ↦ lam * (u ^ τ - 1) * τ⁻¹) atBot (𝓝 0) := by
      have h_num : Tendsto (fun τ : ℝ ↦ lam * (u ^ τ - 1)) atBot (𝓝 (-lam)) := by
        simpa only [zero_sub, mul_neg, mul_one] using
          (tendsto_const_nhds (x := lam)).mul (h_pow.sub (tendsto_const_nhds (x := (1 : ℝ))))
      simpa only [mul_zero] using h_num.mul tendsto_inv_atBot_zero
    have hH : Tendsto (fun τ ↦ jeongWeibullCumHazard γ β lam τ x) atBot (𝓝 0) :=
      hH_expr.congr fun τ ↦ by rw [jeongWeibullCumHazard_eq_of_pos hβ hlam τ hx, div_eq_mul_inv]
    have hS : Tendsto (fun τ ↦ jeongWeibullSurvival γ β lam τ x) atBot (𝓝 1) := by
      have hexp := (Real.continuous_exp.continuousAt.tendsto.comp hH.neg).congr
        fun τ ↦ (jeongWeibullSurvival_def γ β lam τ x).symm
      simpa only [Function.comp_apply, neg_zero, Real.exp_zero] using hexp
    simpa only [sub_self] using
      (tendsto_const_nhds.sub hS).congr fun τ ↦ (jeongWeibullCDF_def γ β lam τ x).symm

end SpecializationsAndLimits

end Papers.arxiv_2603_27323
