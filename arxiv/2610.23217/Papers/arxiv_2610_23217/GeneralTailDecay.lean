module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satya N. Majumdar, Sanjib Sabhapandit,
   Gregory Schehr, "Emergence of Correlations Between Records and Maximum in Random Time
   Series", arXiv:2610.23217 (v1), https://arxiv.org/abs/2610.23217. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23217.Defs
public import Papers.arxiv_2610_23217.ShapeTransition
public import Papers.arxiv_2610_23217.RandomRecordLimit
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# General Pareto-Tail Decay and Shared Survival Asymptotics

This module formalizes shared survival-function, `covTermSum`, and `einFunc` kernel bounds together
with the large-`n` (`C_q(n) ~ n^{-ν}`) and large-`t` (`C(t) ~ t^{-ν}`) asymptotic power-law decay
`ν = 1 - 1 / μ` for general Pareto-tailed wet-day densities `f(x) ~ c / x^{μ + 1}` (`μ > 1`,
`c > 0`) in Majumdar, Sabhapandit, and Schehr (`arXiv:2610.23217v1`). General
stretched-exponential decay (`ν = 1`) is formalized in the companion module
`Papers.«arxiv-2610.23217».StretchedExpTailDecay`.

## Main declarations

- `Papers.«arxiv-2610.23217».wetSurvival_paretoTail_equiv`,
  `Papers.«arxiv-2610.23217».integrableOn_wetSurvival_of_paretoTail`: survival equivalence
  `F̄(M) M^μ → c / μ` and integrability for general Pareto-tailed densities.
- `Papers.«arxiv-2610.23217».integrableOn_wetSurvival_of_stretchedExpTail`,
  `Papers.«arxiv-2610.23217».wetSurvival_le_exp_of_density_le`: survival integrability and
  exponential tail upper bounds for general stretched-exponential densities.
- `Papers.«arxiv-2610.23217».tendsto_log_of_rpow_sandwich`,
  `Papers.«arxiv-2610.23217».tendsto_log_div_log_of_rpow_sandwich`: discrete and continuous
  logarithmic exponent extraction from `(log x)^p / x^ν` sandwiches.
- `Papers.«arxiv-2610.23217».covTermSum`, `Papers.«arxiv-2610.23217».recordCovKernel_bounds`,
  `Papers.«arxiv-2610.23217».integrableOn_randomRecordCov_integrand`: shared discrete series and
  continuous kernel bounds for record-maximum covariance integrals.
- `Papers.«arxiv-2610.23217».tendsto_rpow_mul_explicitRecordMaxCov_paretoTail`,
  `Papers.«arxiv-2610.23217».tendsto_log_explicitRecordMaxCov_paretoTail_div_log`,
  `Papers.«arxiv-2610.23217».tendsto_rpow_mul_randomRecordCov_paretoTail`,
  `Papers.«arxiv-2610.23217».tendsto_log_randomRecordCov_paretoTail_div_log`: exact scaling and
  exponent `ν = 1 - 1 / μ` for general Pareto-tailed densities.

## Source correspondence

- `Draft_prl_sub.tex`, Main Text (lines 63–64, 122, 165–167, 187, 228): universal large-`n` and
  large-`t` asymptotic decay `C_q(n) ~ n^{-ν}` and `C(t) ~ t^{-ν}` for Pareto-tailed
  (`ν = 1 - 1 / μ`) wet-day densities.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_23217

/-! ### 1. Shared Analytic, Survival, and Asymptotic Lemmas -/

/-- Nonnegativity of `wetSurvival f M` for `M ≥ 0` from a.e. nonnegativity of `f` on `(0, ∞)`. -/
theorem wetSurvival_nonneg_of_ae {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ wetSurvival f M :=
  wetSurvival_def f M ▸ integral_nonneg_of_ae
    (ae_mono (Measure.restrict_mono (Set.Ioi_subset_Ioi hM) le_rfl) hf_nonneg)

/-- Partition identity `F(M) + F̄(M) = 1` for `M ≥ 0` and normalized densities. -/
theorem wetCdf_add_wetSurvival_eq_one {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    {M : ℝ} (hM : 0 ≤ M) :
    wetCdf f M + wetSurvival f M = 1 := by
  rw [wetCdf_def, wetSurvival_def, ← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hf_int.mono_set Set.Ioc_subset_Ioi_self) (hf_int.mono_set (Set.Ioi_subset_Ioi hM)),
    Set.Ioc_union_Ioi_eq_Ioi hM, hf_norm]

/-- Upper bound `F̄(M) ≤ 1` for `M ≥ 0` and normalized nonnegative densities. -/
theorem wetSurvival_le_one {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    {M : ℝ} (hM : 0 ≤ M) :
    wetSurvival f M ≤ 1 := by
  have hcdf : 0 ≤ wetCdf f M := wetCdf_def f M ▸ integral_nonneg_of_ae
    (ae_mono (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl) hf_nonneg)
  linarith [wetCdf_add_wetSurvival_eq_one hf_int hf_norm hM]

private lemma wetSurvival_le_integral {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) {M : ℝ} (hM : 0 ≤ M) :
    wetSurvival f M ≤ ∫ x in Set.Ioi 0, f x :=
  wetSurvival_def f M ▸
    setIntegral_mono_set hf_int hf_nonneg (Eventually.of_forall fun _ hx ↦ lt_of_le_of_lt hM hx)

/-- Difference identity `F̄(M₁) - F̄(M₂) = ∫_{(M₁, M₂]} f` for `0 ≤ M₁ ≤ M₂`. -/
theorem wetSurvival_sub_wetSurvival {f : ℝ → ℝ} (hf_int : IntegrableOn f (Set.Ioi 0))
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₁₂ : M₁ ≤ M₂) :
    wetSurvival f M₁ - wetSurvival f M₂ = ∫ x in Set.Ioc M₁ M₂, f x := by
  rw [wetSurvival_def, wetSurvival_def, (Set.Ioc_union_Ioi_eq_Ioi hM₁₂).symm,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hf_int.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hM₁)))
      (hf_int.mono_set (Set.Ioi_subset_Ioi (hM₁.trans hM₁₂)))]
  ring

/-- Antitonicity of `wetSurvival f` on `[0, ∞)`. -/
theorem wetSurvival_antitoneOn {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) :
    AntitoneOn (wetSurvival f) (Set.Ici 0) := fun M₁ hM₁ M₂ _ hM₁₂ ↦ by
  have hnn : 0 ≤ ∫ x in Set.Ioc M₁ M₂, f x := integral_nonneg_of_ae
    (ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hM₁))
      le_rfl) hf_nonneg)
  linarith [wetSurvival_sub_wetSurvival hf_int hM₁ hM₁₂]

private lemma wetSurvival_eq_indicator {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) :
    wetSurvival f M = ∫ x in Set.Ioi 0, Set.indicator (Set.Ioi M) f x := by
  rw [wetSurvival_def, MeasureTheory.setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hM)]

/-- Continuity of `wetSurvival f` on `[0, ∞)` for any `IntegrableOn f (Set.Ioi 0)`. -/
theorem continuousOn_wetSurvival {f : ℝ → ℝ} (hf_int : IntegrableOn f (Set.Ioi 0)) :
    ContinuousOn (wetSurvival f) (Set.Ici 0) := by
  intro M₀ (hM₀ : 0 ≤ M₀)
  rw [ContinuousWithinAt, wetSurvival_eq_indicator hM₀]
  refine Tendsto.congr' (eventually_mem_nhdsWithin.mono fun _ hM ↦
    (wetSurvival_eq_indicator hM).symm) ?_
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (G := ℝ)
    (l := 𝓝[Set.Ici (0 : ℝ)] M₀) (fun x : ℝ ↦ ‖f x‖)
    (Eventually.of_forall fun _ ↦ hf_int.aestronglyMeasurable.indicator measurableSet_Ioi)
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self f _)
    hf_int.norm ?_
  have hne : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), x ≠ M₀ := by
    refine ae_restrict_of_ae ?_; rw [ae_iff]; simp
  filter_upwards [hne] with x hx
  rcases lt_or_gt_of_ne hx with hx_lt | hx_gt
  · rw [Set.indicator_of_notMem (not_lt.mpr hx_lt.le)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hx_lt)] with M hM
    exact (Set.indicator_of_notMem (not_lt.mpr hM.le) f).symm
  · rw [Set.indicator_of_mem hx_gt]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hx_gt)] with M hM
    exact (Set.indicator_of_mem (show x ∈ Set.Ioi M from hM) f).symm

/-- Vanishing `wetSurvival f M → 0` as `M → ∞`. -/
theorem tendsto_wetSurvival_atTop {f : ℝ → ℝ} (hf_int : IntegrableOn f (Set.Ioi 0)) :
    Tendsto (wetSurvival f) atTop (nhds 0) := by
  have heq : ∀ᶠ M in atTop, wetSurvival f M = ∫ x in Set.Ioi 0, Set.indicator (Set.Ioi M) f x :=
    (eventually_ge_atTop (0 : ℝ)).mono fun _ hM ↦ wetSurvival_eq_indicator hM
  have hlim : Tendsto (fun M : ℝ ↦ ∫ x in Set.Ioi 0, Set.indicator (Set.Ioi M) f x)
      atTop (nhds (∫ _ in Set.Ioi (0 : ℝ), (0 : ℝ))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (G := ℝ)
      (l := (atTop : Filter ℝ)) (fun x : ℝ ↦ ‖f x‖)
      (Eventually.of_forall fun _ ↦ hf_int.aestronglyMeasurable.indicator measurableSet_Ioi)
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self f _)
      hf_int.norm (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop x] with M hM
    exact (Set.indicator_of_notMem (not_lt.mpr hM) f).symm
  simp only [integral_zero] at hlim
  exact hlim.congr' (EventuallyEq.symm heq)

/-- Strict positivity `0 < wetSurvival f M` for `M ≥ 0` when `f` is eventually positive. -/
theorem wetSurvival_pos_of_pos_eventually {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_pos : ∀ᶠ x in atTop, 0 < f x)
    {M : ℝ} (hM : 0 ≤ M) :
    0 < wetSurvival f M := by
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hf_pos
  let B : ℝ := max M X₁
  have hsub : Set.Ioc B (B + 1) ⊆ Set.Ioi M := fun _ hx ↦ lt_of_le_of_lt (le_max_left M X₁) hx.1
  have hpos_on : ∀ x ∈ Set.Ioc B (B + 1), 0 < f x := fun _ hx ↦
    hX₁ _ (le_trans (le_max_right M X₁) hx.1.le)
  have hint_pos : 0 < ∫ x in Set.Ioc B (B + 1), f x := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ (hpos_on x hx).le)
      (hf_int.mono_set (hsub.trans (Set.Ioi_subset_Ioi hM)))]
    refine lt_of_lt_of_le (by rw [Real.volume_Ioc, ENNReal.ofReal_pos]; linarith)
      (measure_mono fun x hx ↦ ⟨ne_of_gt (hpos_on x hx), hx⟩)
  exact lt_of_lt_of_le hint_pos (wetSurvival_def f M ▸ setIntegral_mono_set
    (hf_int.mono_set (Set.Ioi_subset_Ioi hM))
    (ae_mono (Measure.restrict_mono (Set.Ioi_subset_Ioi hM) le_rfl) hf_nonneg)
    (Eventually.of_forall hsub))

/-- Asymptotic tail equivalence `F̄(M) * M^μ → c / μ` for a density with Pareto tail
`f(x) * x^{μ + 1} → c` (`μ > 0`, `c > 0`). -/
theorem wetSurvival_paretoTail_equiv {f : ℝ → ℝ} (hf_int : IntegrableOn f (Set.Ioi 0))
    {μ c : ℝ} (hμ : 0 < μ) (hc : 0 < c)
    (hf_tail : Tendsto (fun x : ℝ ↦ f x * x ^ (μ + 1)) atTop (nhds c)) :
    Tendsto (fun M : ℝ ↦ wetSurvival f M * M ^ μ) atTop (nhds (c / μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := min (c / 2) (μ * ε / 2)
  have hη : 0 < η := lt_min (half_pos hc) (by positivity)
  have hη_ε : η / μ < ε := (div_lt_iff₀ hμ).mpr (by linarith [min_le_right (c / 2) (μ * ε / 2)])
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    (hf_tail.eventually (Ioo_mem_nhds (by linarith : c - η < c) (by linarith : c < c + η)))
  refine eventually_atTop.mpr ⟨max X₀ 1, fun M hM ↦ ?_⟩
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hM)
  have hint_rpow : IntegrableOn (fun x : ℝ ↦ x ^ (-(μ + 1))) (Set.Ioi M) :=
    integrableOn_Ioi_rpow_of_lt (by linarith : -(μ + 1) < -1) hM0
  have hint_f : IntegrableOn f (Set.Ioi M) := hf_int.mono_set (Set.Ioi_subset_Ioi hM0.le)
  have hval_rpow : ∫ x in Set.Ioi M, x ^ (-(μ + 1)) = M ^ (-μ) / μ := by
    rw [integral_Ioi_rpow_of_lt (by linarith : -(μ + 1) < -1) hM0,
      show -(μ + 1) + 1 = -μ by ring]; ring
  have hbounds : ∀ x ∈ Set.Ioi M,
      (c - η) * x ^ (-(μ + 1)) ≤ f x ∧ f x ≤ (c + η) * x ^ (-(μ + 1)) := fun x hx ↦ by
    have hx0 : 0 < x := lt_trans hM0 hx
    obtain ⟨hlo, hhi⟩ := hX₀ x (le_trans (le_max_left _ _) (le_trans hM hx.out.le))
    have hpow : 0 < x ^ (μ + 1) := Real.rpow_pos_of_pos hx0 _
    rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv]
    exact ⟨(div_le_iff₀ hpow).mpr hlo.le, (le_div_iff₀ hpow).mpr hhi.le⟩
  have hlo_int : (c - η) * (M ^ (-μ) / μ) ≤ wetSurvival f M := by
    rw [← hval_rpow, ← MeasureTheory.integral_const_mul, wetSurvival_def]
    exact setIntegral_mono_on (hint_rpow.const_mul _) hint_f measurableSet_Ioi
      fun x hx ↦ (hbounds x hx).1
  have hhi_int : wetSurvival f M ≤ (c + η) * (M ^ (-μ) / μ) := by
    rw [← hval_rpow, ← MeasureTheory.integral_const_mul, wetSurvival_def]
    exact setIntegral_mono_on hint_f (hint_rpow.const_mul _) measurableSet_Ioi
      fun x hx ↦ (hbounds x hx).2
  have hM_mul : M ^ (-μ) * M ^ μ = 1 := by
    rw [← Real.rpow_add hM0, neg_add_cancel, Real.rpow_zero]
  have hlo_s : (c - η) / μ ≤ wetSurvival f M * M ^ μ := by
    have h1 := mul_le_mul_of_nonneg_right hlo_int (Real.rpow_nonneg hM0.le μ)
    rwa [show (c - η) * (M ^ (-μ) / μ) * M ^ μ = (c - η) / μ * (M ^ (-μ) * M ^ μ) by ring,
      hM_mul, mul_one] at h1
  have hhi_s : wetSurvival f M * M ^ μ ≤ (c + η) / μ := by
    have h1 := mul_le_mul_of_nonneg_right hhi_int (Real.rpow_nonneg hM0.le μ)
    rwa [show (c + η) * (M ^ (-μ) / μ) * M ^ μ = (c + η) / μ * (M ^ (-μ) * M ^ μ) by ring,
      hM_mul, mul_one] at h1
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [show c / μ - η / μ = (c - η) / μ by ring,
    show c / μ + η / μ = (c + η) / μ by ring]

/-- Integrability of `wetSurvival f` on `(0, ∞)` for a nonnegative integrable density with
Pareto tail `f(x) * x^{μ + 1} → c` (`μ > 1`, `c > 0`). -/
theorem integrableOn_wetSurvival_of_paretoTail {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) {μ c : ℝ} (hμ : 1 < μ) (hc : 0 < c)
    (hf_tail : Tendsto (fun x : ℝ ↦ f x * x ^ (μ + 1)) atTop (nhds c)) :
    IntegrableOn (wetSurvival f) (Set.Ioi 0) := by
  have hμ0 : 0 < μ := lt_trans zero_lt_one hμ
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    ((wetSurvival_paretoTail_equiv hf_int hμ0 hc hf_tail).eventually
      (gt_mem_nhds (by linarith [div_pos hc hμ0] : c / μ < 2 * (c / μ))))
  let B : ℝ := max X₀ 1
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have haes : AEStronglyMeasurable (wetSurvival f) (volume.restrict (Set.Ioi 0)) :=
    ((continuousOn_wetSurvival hf_int).mono Set.Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi
  rw [(Set.Ioc_union_Ioi_eq_Ioi hB0.le).symm]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (C := ∫ x in Set.Ioi 0, f x) (hs := measure_Ioc_lt_top.ne)).mono'
      (haes.mono_set Set.Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with M hM
    rw [Real.norm_of_nonneg (wetSurvival_nonneg_of_ae hf_nonneg hM.1.le)]
    exact wetSurvival_le_integral hf_nonneg hf_int hM.1.le
  · refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -μ < -1) hB0).const_mul
      (2 * (c / μ))).mono' (haes.mono_set (Set.Ioi_subset_Ioi hB0.le)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
    have hM0 : 0 < M := lt_trans hB0 hM
    rw [Real.norm_of_nonneg (wetSurvival_nonneg_of_ae hf_nonneg hM0.le),
      Real.rpow_neg hM0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hM0 μ)]
    exact (hX₀ M (le_trans (le_max_left _ _) hM.out.le)).le.trans_eq (by ring)

/-- Integrability on `(0, ∞)` of `exp (-c * M ^ γ)` for `c > 0` and `γ > 0`. -/
theorem integrableOn_exp_neg_mul_rpow {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    IntegrableOn (fun M : ℝ ↦ Real.exp (-c * M ^ γ)) (Set.Ioi 0) := by
  rw [(Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  have haes : AEStronglyMeasurable (fun M : ℝ ↦ Real.exp (-c * M ^ γ))
      (volume.restrict (Set.Ioi 0)) :=
    (Real.measurable_exp.comp ((measurable_id.pow_const γ).const_mul (-c))).aestronglyMeasurable
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      (haes.mono_set Set.Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with M hM
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Real.rpow_nonneg hM.1.le γ)
  · let m : ℕ := ⌈2 / γ⌉₊
    have hm : 2 ≤ γ * (m : ℝ) := by have := Nat.le_ceil (2 / γ); rwa [div_le_iff₀' hγ] at this
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -(γ * (m : ℝ)) < -1) zero_lt_one).const_mul
      ((m.factorial : ℝ) / c ^ m)).mono' (haes.mono_set (Set.Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
    have hM0 : 0 < M := lt_trans zero_lt_one hM
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have h1 := Real.pow_div_factorial_le_exp (c * M ^ γ)
      (mul_nonneg hc.le (Real.rpow_nonneg hM0.le γ)) m
    rw [div_le_iff₀ hfac, mul_pow, ← Real.rpow_natCast (M ^ γ) m, ← Real.rpow_mul hM0.le] at h1
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul, Real.exp_neg, Real.rpow_neg hM0.le,
      ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hM0 _), inv_mul_le_iff₀ (Real.exp_pos _)]
    have h1' : M ^ (γ * (m : ℝ)) ≤ Real.exp (c * M ^ γ) * ((m.factorial : ℝ) / c ^ m) := by
      rw [← mul_div_assoc, le_div_iff₀ (pow_pos hc m)]; linarith
    exact h1'.trans_eq (by ring)

/-- Exponential tail bound on `wetSurvival f` from an eventual upper bound `f x ≤ exp (-b₁ x^γ)`. -/
theorem wetSurvival_le_exp_of_density_le {f : ℝ → ℝ} (hf_int : IntegrableOn f (Set.Ioi 0))
    {γ b₁' b₁ X : ℝ} (hγ : 0 < γ) (hb₁' : 0 < b₁') (hb₁ : b₁' < b₁) (hX : 0 < X)
    (hf_le : ∀ x : ℝ, X ≤ x → f x ≤ Real.exp (-b₁ * x ^ γ)) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(b₁ - b₁') * x ^ γ)) (Set.Ioi 0) ∧
      ∀ M : ℝ, X ≤ M →
        wetSurvival f M ≤
          (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(b₁ - b₁') * x ^ γ)) * Real.exp (-b₁' * M ^ γ) := by
  have hint_diff := integrableOn_exp_neg_mul_rpow (sub_pos.mpr hb₁) hγ
  refine ⟨hint_diff, fun M hM ↦ ?_⟩
  have hM0 : 0 < M := lt_of_lt_of_le hX hM
  have h1 : wetSurvival f M ≤
      Real.exp (-b₁' * M ^ γ) * ∫ x in Set.Ioi M, Real.exp (-(b₁ - b₁') * x ^ γ) := by
    rw [wetSurvival_def, ← MeasureTheory.integral_const_mul]
    refine setIntegral_mono_on (hf_int.mono_set (Set.Ioi_subset_Ioi hM0.le))
      ((hint_diff.mono_set (Set.Ioi_subset_Ioi hM0.le)).const_mul _) measurableSet_Ioi
      fun x hx ↦ (hf_le x (le_trans hM hx.out.le)).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr
      (by nlinarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hM0.le hx.out.le hγ.le) hb₁'.le])
  have h2 : ∫ x in Set.Ioi M, Real.exp (-(b₁ - b₁') * x ^ γ) ≤
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(b₁ - b₁') * x ^ γ) :=
    setIntegral_mono_set hint_diff (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (Eventually.of_forall fun _ hx ↦ lt_of_le_of_lt hM0.le hx)
  exact (le_trans h1 (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)).trans_eq (mul_comm _ _)

/-- Integrability of `wetSurvival f` on `(0, ∞)` for a nonnegative integrable density with
stretched-exponential tail `-log f(x) / x^γ → a` (`γ > 0`, `a > 0`). -/
theorem integrableOn_wetSurvival_of_stretchedExpTail {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) {γ a : ℝ} (hγ : 0 < γ) (ha : 0 < a)
    (hf_pos : ∀ᶠ x in atTop, 0 < f x)
    (hf_tail : Tendsto (fun x : ℝ ↦ -Real.log (f x) / x ^ γ) atTop (nhds a)) :
    IntegrableOn (wetSurvival f) (Set.Ioi 0) := by
  let b₁ : ℝ := a / 2; let b₁' : ℝ := a / 4
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    (hf_pos.and (hf_tail.eventually (lt_mem_nhds (half_lt_self ha))))
  let B : ℝ := max X₀ 1
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hfx_le : ∀ x : ℝ, B ≤ x → f x ≤ Real.exp (-b₁ * x ^ γ) := fun x hx ↦ by
    obtain ⟨hfx, htail⟩ := hX₀ x (le_trans (le_max_left _ _) hx)
    rw [← Real.exp_log hfx]
    exact Real.exp_le_exp.mpr (by
      dsimp only [b₁]
      linarith [(le_div_iff₀ (Real.rpow_pos_of_pos (lt_of_lt_of_le hB0 hx) γ)).mp htail.le])
  obtain ⟨_, hsurv_le⟩ := wetSurvival_le_exp_of_density_le hf_int hγ
    (by positivity : 0 < b₁') (by dsimp [b₁, b₁']; linarith) hB0 hfx_le
  have haes : AEStronglyMeasurable (wetSurvival f) (volume.restrict (Set.Ioi 0)) :=
    ((continuousOn_wetSurvival hf_int).mono Set.Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi
  rw [(Set.Ioc_union_Ioi_eq_Ioi hB0.le).symm]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (C := ∫ x in Set.Ioi 0, f x) (hs := measure_Ioc_lt_top.ne)).mono'
      (haes.mono_set Set.Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with M hM
    rw [Real.norm_of_nonneg (wetSurvival_nonneg_of_ae hf_nonneg hM.1.le)]
    exact wetSurvival_le_integral hf_nonneg hf_int hM.1.le
  · refine ((integrableOn_exp_neg_mul_rpow (by positivity : 0 < b₁') hγ).mono_set
      (Set.Ioi_subset_Ioi hB0.le) |>.const_mul
        (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(b₁ - b₁') * x ^ γ))).mono'
      (haes.mono_set (Set.Ioi_subset_Ioi hB0.le)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
    rw [Real.norm_of_nonneg (wetSurvival_nonneg_of_ae hf_nonneg (lt_trans hB0 hM).le)]
    exact hsurv_le M hM.out.le

private lemma tendsto_log_sandwich_bound_real {c p ν : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Real.log (c * (Real.log t) ^ p / t ^ ν) / Real.log t)
      atTop (nhds (-ν)) := by
  have hlog_inv : Tendsto (fun t : ℝ ↦ (Real.log t)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hll : Tendsto (fun t : ℝ ↦ Real.log (Real.log t) / Real.log t) atTop (nhds 0) :=
    (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero :
      Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0)).comp Real.tendsto_log_atTop
  have hlim : Tendsto (fun t : ℝ ↦
      Real.log c * (Real.log t)⁻¹ + p * (Real.log (Real.log t) / Real.log t) - ν)
      atTop (nhds (-ν)) := by
    simpa using ((hlog_inv.const_mul (Real.log c)).add (hll.const_mul p)).sub_const ν
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (3 : ℝ)] with t ht3
  have hl0 : 0 < Real.log t := Real.log_pos (by linarith)
  rw [Real.log_div (mul_pos hc (Real.rpow_pos_of_pos hl0 p)).ne'
    (Real.rpow_pos_of_pos (by linarith) ν).ne',
    Real.log_mul hc.ne' (Real.rpow_pos_of_pos hl0 p).ne',
    Real.log_rpow hl0, Real.log_rpow (by linarith)]
  field_simp [hl0.ne']

private lemma tendsto_log_sandwich_bound_nat {c p ν : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ Real.log (c * (Real.log (n : ℝ)) ^ p / (n : ℝ) ^ ν) / Real.log (n : ℝ))
      atTop (nhds (-ν)) :=
  (tendsto_log_sandwich_bound_real hc).comp tendsto_natCast_atTop_atTop

/-- Extraction of the discrete logarithmic decay exponent `log (a n) / log n → -ν` from a
polynomial-logarithmic sandwich `c₁ (log n)^{p₁} / n^ν ≤ a n ≤ c₂ (log n)^{p₂} / n^ν`. -/
theorem tendsto_log_of_rpow_sandwich {a : ℕ → ℝ} {ν p₁ p₂ c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hlo : ∀ᶠ n : ℕ in atTop, c₁ * (Real.log (n : ℝ)) ^ p₁ / (n : ℝ) ^ ν ≤ a n)
    (hhi : ∀ᶠ n : ℕ in atTop, a n ≤ c₂ * (Real.log (n : ℝ)) ^ p₂ / (n : ℝ) ^ ν) :
    Tendsto (fun n : ℕ ↦ Real.log (a n) / Real.log (n : ℝ)) atTop (nhds (-ν)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_log_sandwich_bound_nat (p := p₁) hc₁)
    (tendsto_log_sandwich_bound_nat (p := p₂) hc₂) ?_ ?_
  · filter_upwards [hlo, eventually_ge_atTop 3] with n hn_lo hn3
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hl0 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hmin := div_pos (mul_pos hc₁ (Real.rpow_pos_of_pos hl0 p₁))
      (Real.rpow_pos_of_pos hn_pos ν)
    exact div_le_div_of_nonneg_right (Real.log_le_log hmin hn_lo) hl0.le
  · filter_upwards [hlo, hhi, eventually_ge_atTop 3] with n hn_lo hn_hi hn3
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hl0 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hmin := div_pos (mul_pos hc₁ (Real.rpow_pos_of_pos hl0 p₁))
      (Real.rpow_pos_of_pos hn_pos ν)
    exact div_le_div_of_nonneg_right (Real.log_le_log (lt_of_lt_of_le hmin hn_lo) hn_hi) hl0.le

/-- Extraction of the continuous logarithmic decay exponent `log (a t) / log t → -ν` from a
polynomial-logarithmic sandwich `c₁ (log t)^{p₁} / t^ν ≤ a t ≤ c₂ (log t)^{p₂} / t^ν`. -/
theorem tendsto_log_div_log_of_rpow_sandwich {a : ℝ → ℝ} {ν p₁ p₂ c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hlo : ∀ᶠ t : ℝ in atTop, c₁ * (Real.log t) ^ p₁ / t ^ ν ≤ a t)
    (hhi : ∀ᶠ t : ℝ in atTop, a t ≤ c₂ * (Real.log t) ^ p₂ / t ^ ν) :
    Tendsto (fun t : ℝ ↦ Real.log (a t) / Real.log t) atTop (nhds (-ν)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_log_sandwich_bound_real (p := p₁) hc₁)
    (tendsto_log_sandwich_bound_real (p := p₂) hc₂) ?_ ?_
  · filter_upwards [hlo, Filter.eventually_ge_atTop (3 : ℝ)] with t ht_lo ht3
    have hl0 : 0 < Real.log t := Real.log_pos (by linarith)
    have hmin := div_pos (mul_pos hc₁ (Real.rpow_pos_of_pos hl0 p₁))
      (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < t) ν)
    exact div_le_div_of_nonneg_right (Real.log_le_log hmin ht_lo) hl0.le
  · filter_upwards [hlo, hhi, Filter.eventually_ge_atTop (3 : ℝ)] with t ht_lo ht_hi ht3
    have hl0 : 0 < Real.log t := Real.log_pos (by linarith)
    have hmin := div_pos (mul_pos hc₁ (Real.rpow_pos_of_pos hl0 p₁))
      (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < t) ν)
    exact div_le_div_of_nonneg_right (Real.log_le_log (lt_of_lt_of_le hmin ht_lo) ht_hi) hl0.le

/-- Discrete logarithmic exponent `δ`-neighborhood bound around `-1` from a sandwich. -/
theorem eventually_dist_log_div_log_neg_one_lt_nat {a : ℕ → ℝ} {δ ν_lo ν_hi p_lo p_hi
    c_lo c_hi : ℝ} (hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi)
    (hν_lo : ν_lo < 1 + δ) (hν_hi : 1 - δ < ν_hi)
    (hlo : ∀ᶠ n : ℕ in atTop, c_lo * (Real.log (n : ℝ)) ^ p_lo / (n : ℝ) ^ ν_lo ≤ a n)
    (hhi : ∀ᶠ n : ℕ in atTop, a n ≤ c_hi * (Real.log (n : ℝ)) ^ p_hi / (n : ℝ) ^ ν_hi) :
    ∀ᶠ n : ℕ in atTop, dist (Real.log (a n) / Real.log (n : ℝ)) (-1) < δ := by
  filter_upwards [hlo, hhi, eventually_ge_atTop (3 : ℕ),
    (tendsto_log_sandwich_bound_nat hc_lo (p := p_lo) (ν := ν_lo)).eventually
      (lt_mem_nhds (by linarith : -1 - δ < -ν_lo)),
    (tendsto_log_sandwich_bound_nat hc_hi (p := p_hi) (ν := ν_hi)).eventually
      (gt_mem_nhds (by linarith : -ν_hi < -1 + δ))]
    with n hn_lo hn_hi hn3 hlt_lo hlt_hi
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hl0 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hmin := div_pos (mul_pos hc_lo (Real.rpow_pos_of_pos hl0 p_lo))
    (Real.rpow_pos_of_pos hn_pos ν_lo)
  have h1 := div_le_div_of_nonneg_right (Real.log_le_log hmin hn_lo) hl0.le
  have h2 := div_le_div_of_nonneg_right (Real.log_le_log (lt_of_lt_of_le hmin hn_lo) hn_hi) hl0.le
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Continuous logarithmic exponent `δ`-neighborhood bound around `-1` from a sandwich. -/
theorem eventually_dist_log_div_log_neg_one_lt_real {a : ℝ → ℝ} {δ ν_lo ν_hi p_lo p_hi
    c_lo c_hi : ℝ} (hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi)
    (hν_lo : ν_lo < 1 + δ) (hν_hi : 1 - δ < ν_hi)
    (hlo : ∀ᶠ t : ℝ in atTop, c_lo * (Real.log t) ^ p_lo / t ^ ν_lo ≤ a t)
    (hhi : ∀ᶠ t : ℝ in atTop, a t ≤ c_hi * (Real.log t) ^ p_hi / t ^ ν_hi) :
    ∀ᶠ t : ℝ in atTop, dist (Real.log (a t) / Real.log t) (-1) < δ := by
  filter_upwards [hlo, hhi, Filter.eventually_ge_atTop (3 : ℝ),
    (tendsto_log_sandwich_bound_real hc_lo (p := p_lo) (ν := ν_lo)).eventually
      (lt_mem_nhds (by linarith : -1 - δ < -ν_lo)),
    (tendsto_log_sandwich_bound_real hc_hi (p := p_hi) (ν := ν_hi)).eventually
      (gt_mem_nhds (by linarith : -ν_hi < -1 + δ))]
    with t ht_lo ht_hi ht3 hlt_lo hlt_hi
  have hl0 : 0 < Real.log t := Real.log_pos (by linarith)
  have hmin := div_pos (mul_pos hc_lo (Real.rpow_pos_of_pos hl0 p_lo))
    (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < t) ν_lo)
  have h1 := div_le_div_of_nonneg_right (Real.log_le_log hmin ht_lo) hl0.le
  have h2 := div_le_div_of_nonneg_right (Real.log_le_log (lt_of_lt_of_le hmin ht_lo) ht_hi) hl0.le
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-! ### 2. Private Discrete `covTermSum` and Continuous `einFunc` Helpers -/

private lemma one_sub_mul_le_pow_real {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    calc
      1 - ((m + 1 : ℕ) : ℝ) * x ≤ (1 - (m : ℝ) * x) * (1 - x) := by
        push_cast; nlinarith [sq_nonneg x]
      _ ≤ (1 - x) ^ m * (1 - x) := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx1)
      _ = (1 - x) ^ (m + 1) := (pow_succ _ _).symm

private lemma pow_sub_pow_bounds {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) {n k : ℕ} (hkn : k ≤ n) :
    0 ≤ g ^ (n - k) - g ^ n ∧ g ^ (n - k) - g ^ n ≤ (k : ℝ) * (1 - g) := by
  have hdiff : g ^ (n - k) - g ^ n = g ^ (n - k) * (1 - g ^ k) := by
    rw [show g ^ n = g ^ (n - k) * g ^ k by rw [← pow_add, Nat.sub_add_cancel hkn]]; ring
  have h1gk : 0 ≤ 1 - g ^ k := sub_nonneg.mpr (pow_le_one₀ hg0 hg1)
  have hber := one_sub_mul_le_pow_real (x := 1 - g) (by linarith) k
  rw [sub_sub_cancel] at hber
  refine ⟨by rw [hdiff]; exact mul_nonneg (pow_nonneg hg0 _) h1gk, ?_⟩
  rw [hdiff]; exact le_trans (mul_le_mul_of_nonneg_right (pow_le_one₀ hg0 hg1) h1gk) (by linarith)

/-- Mixed CDF identity `g(M) = 1 - (1 - q) F̄(M)` and unit-interval bounds `[0, 1]`. -/
theorem mixedCdf_mem_Icc_of_survival {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f : ℝ → ℝ} {M : ℝ}
    (hsum : wetCdf f M + wetSurvival f M = 1)
    (hs0 : 0 ≤ wetSurvival f M) (hs1 : wetSurvival f M ≤ 1) :
    mixedCdf q f M = 1 - (1 - q) * wetSurvival f M ∧ 0 ≤ mixedCdf q f M ∧ mixedCdf q f M ≤ 1 := by
  have hg_eq := mixedCdf_eq_one_sub (q := q) hsum
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  exact ⟨hg_eq, by rw [hg_eq]; nlinarith, by rw [hg_eq]; nlinarith⟩

private lemma integrableOn_mixedCdf_pow_diff {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f : ℝ → ℝ}
    (hsum : ∀ M ∈ Set.Ioi (0 : ℝ), wetCdf f M + wetSurvival f M = 1)
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0)) {n k : ℕ} (hkn : k ≤ n) :
    IntegrableOn (fun M ↦ mixedCdf q f M ^ (n - k) - mixedCdf q f M ^ n) (Set.Ioi 0) := by
  have heq : ∀ᵐ M ∂(volume.restrict (Set.Ioi 0)),
      mixedCdf q f M = 1 - (1 - q) * wetSurvival f M :=
    (ae_restrict_mem measurableSet_Ioi).mono fun M hM ↦ mixedCdf_eq_one_sub (hsum M hM)
  have hmix := (aestronglyMeasurable_const.sub (hint.aestronglyMeasurable.const_mul _)).congr
    (EventuallyEq.symm heq)
  refine (hint.const_mul ((k : ℝ) * (1 - q))).mono' ((hmix.pow _).sub (hmix.pow _)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
  obtain ⟨hg_eq, hg0, hg1⟩ :=
    mixedCdf_mem_Icc_of_survival hq0 hq1 (hsum M hM) (hnonneg M hM) (hle1 M hM)
  obtain ⟨hlo, hhi⟩ := pow_sub_pow_bounds hg0 hg1 hkn
  rw [Real.norm_of_nonneg hlo]; exact hhi.trans_eq (by rw [hg_eq]; ring)

private lemma integrableOn_finset_sum_mem {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hint : ∀ i ∈ s, IntegrableOn (g i) (Set.Ioi 0)) :
    IntegrableOn (fun M ↦ ∑ i ∈ s, g i M) (Set.Ioi 0) ∧
      ∫ M in Set.Ioi (0 : ℝ), ∑ i ∈ s, g i M = ∑ i ∈ s, ∫ M in Set.Ioi (0 : ℝ), g i M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    obtain ⟨h1, h2⟩ := ih fun i hi ↦ hint i (Finset.mem_insert.mpr (Or.inr hi))
    exact ⟨(hint a (Finset.mem_insert_self a s)).add h1,
      by rw [integral_add (hint a (Finset.mem_insert_self a s)) h1, h2]⟩

private lemma sum_geom_Icc_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, q ^ k ≤ q / (1 - q) := by
  have hid : (1 - q) * ∑ k ∈ Finset.Icc 1 n, q ^ k = q - q ^ (n + 1) := by
    induction n with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), mul_add, ih, pow_succ]; ring
  rw [le_div_iff₀' (sub_pos.mpr hq1)]; linarith [pow_nonneg hq0 (n + 1)]

/-- Finite covariance integrand `∑_{k=1}^n (q^k / k) (g(M)^{n - k} - g(M)^n)`. -/
def covTermSum (q : ℝ) (f : ℝ → ℝ) (n : ℕ) (M : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (q ^ k / (k : ℝ)) * (mixedCdf q f M ^ (n - k) - mixedCdf q f M ^ n)

/-- Definitional unfolding of `covTermSum`. -/
theorem covTermSum_def (q : ℝ) (f : ℝ → ℝ) (n : ℕ) (M : ℝ) :
    covTermSum q f n M = ∑ k ∈ Finset.Icc 1 n,
      (q ^ k / (k : ℝ)) * (mixedCdf q f M ^ (n - k) - mixedCdf q f M ^ n) := by
  rw [covTermSum]

/-- Integrability of `covTermSum q f n` on `(0, ∞)` and representation of `explicitRecordMaxCov`. -/
theorem explicitRecordMaxCov_eq_integral_covTermSum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {f : ℝ → ℝ} (hsum : ∀ M ∈ Set.Ioi (0 : ℝ), wetCdf f M + wetSurvival f M = 1)
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0)) (n : ℕ) :
    IntegrableOn (covTermSum q f n) (Set.Ioi 0) ∧
      explicitRecordMaxCov q f n = ∫ M in Set.Ioi 0, covTermSum q f n M := by
  obtain ⟨hi1, hi2⟩ := integrableOn_finset_sum_mem (Finset.Icc 1 n) _ fun k hk ↦
    (integrableOn_mixedCdf_pow_diff hq0 hq1 hsum hnonneg hle1 hint
      (Finset.mem_Icc.mp hk).2).const_mul _
  refine ⟨hi1, ?_⟩
  rw [explicitRecordMaxCov_def]; dsimp only [covTermSum]; rw [hi2]
  exact Finset.sum_congr rfl fun _ _ ↦ (MeasureTheory.integral_const_mul _ _).symm

/-- Pointwise bounds `0 ≤ covTermSum q f n M ≤ q * F̄(M)`. -/
theorem covTermSum_nonneg_and_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {f : ℝ → ℝ} {M : ℝ}
    (hsum : wetCdf f M + wetSurvival f M = 1)
    (hs0 : 0 ≤ wetSurvival f M) (hs1 : wetSurvival f M ≤ 1) (n : ℕ) :
    0 ≤ covTermSum q f n M ∧ covTermSum q f n M ≤ q * wetSurvival f M := by
  obtain ⟨hg_eq, hg0, hg1⟩ := mixedCdf_mem_Icc_of_survival hq0 hq1.le hsum hs0 hs1
  refine ⟨Finset.sum_nonneg fun k hk ↦ mul_nonneg (by positivity)
    (pow_sub_pow_bounds hg0 hg1 (Finset.mem_Icc.mp hk).2).1, ?_⟩
  calc
    covTermSum q f n M
      ≤ ∑ k ∈ Finset.Icc 1 n, (q ^ k / (k : ℝ)) * ((k : ℝ) * (1 - mixedCdf q f M)) :=
        Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
          (pow_sub_pow_bounds hg0 hg1 (Finset.mem_Icc.mp hk).2).2 (by positivity)
    _ = (1 - q) * wetSurvival f M * ∑ k ∈ Finset.Icc 1 n, q ^ k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
        rw [hg_eq]; field_simp [hkne]; ring
    _ ≤ (1 - q) * wetSurvival f M * (q / (1 - q)) :=
        mul_le_mul_of_nonneg_left (sum_geom_Icc_le hq0 hq1 n)
          (mul_nonneg (sub_nonneg.mpr hq1.le) hs0)
    _ = q * wetSurvival f M := by field_simp [sub_ne_zero.mpr hq1.ne']

/-- Exponential upper bound on `covTermSum q f n M` from an upper bound `g(M) ≤ b`. -/
theorem covTermSum_le_of_mixedCdf_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {f : ℝ → ℝ}
    {M : ℝ} (hsum : wetCdf f M + wetSurvival f M = 1)
    (hs0 : 0 ≤ wetSurvival f M) (hs1 : wetSurvival f M ≤ 1)
    {n : ℕ} {b : ℝ} (hgb : mixedCdf q f M ≤ b) :
    covTermSum q f n M ≤ (n : ℝ) * q ^ (n / 2) + (q / (1 - q)) * b ^ (n - n / 2) := by
  obtain ⟨_, hg0, hg1⟩ := mixedCdf_mem_Icc_of_survival hq0 hq1.le hsum hs0 hs1
  have hb0 : 0 ≤ b := le_trans hg0 hgb
  have hsum_le : covTermSum q f n M ≤
      ∑ k ∈ Finset.Icc 1 n, (q ^ (n / 2) + q ^ k * b ^ (n - n / 2)) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    have hterm : (q ^ k / (k : ℝ)) * (mixedCdf q f M ^ (n - k) - mixedCdf q f M ^ n) ≤
        q ^ k * mixedCdf q f M ^ (n - k) :=
      mul_le_mul (div_le_self (pow_nonneg hq0 _) (Nat.one_le_cast.mpr hk1))
        (sub_le_self _ (pow_nonneg hg0 _)) (pow_sub_pow_bounds hg0 hg1 hkn).1 (pow_nonneg hq0 _)
    by_cases hkhalf : n / 2 < k
    · have := pow_le_pow_of_le_one hq0 hq1.le (by omega : n / 2 ≤ k)
      nlinarith [pow_le_one₀ (n := n - k) hg0 hg1, pow_nonneg hq0 k, pow_nonneg hb0 (n - n / 2)]
    · push Not at hkhalf
      have := le_trans (pow_le_pow_of_le_one hg0 hg1 (by omega : n - n / 2 ≤ n - k))
        (pow_le_pow_left₀ hg0 hgb _)
      nlinarith [pow_nonneg hq0 k, pow_nonneg hq0 (n / 2)]
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    ← Finset.sum_mul] at hsum_le
  nlinarith [sum_geom_Icc_le hq0 hq1 n, pow_nonneg hb0 (n - n / 2)]

/-- Geometric decay `n^2 * q^{n / 2} → 0` for `0 ≤ q < 1`. -/
theorem tendsto_sq_mul_pow_half {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * q ^ (n / 2)) atTop (nhds 0) := by
  have hdiv2 : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
  have hlim : Tendsto (fun n : ℕ ↦ 8 * (((n / 2 : ℕ) : ℝ) ^ 2 * q ^ (n / 2)) + 2 * q ^ (n / 2))
      atTop (nhds 0) := by
    simpa using (((tendsto_pow_const_mul_const_pow_of_lt_one 2 hq0 hq1).comp hdiv2).const_mul 8).add
      (((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp hdiv2).const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ by positivity) fun n ↦ ?_
  have hn_le : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
  have hsq : (n : ℝ) ^ 2 ≤ 8 * ((n / 2 : ℕ) : ℝ) ^ 2 + 2 := by
    nlinarith [sq_nonneg (2 * ((n / 2 : ℕ) : ℝ) - 1), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  nlinarith [pow_nonneg hq0 (n / 2)]

private lemma tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι) (g : ι → ℕ → ℝ) (c : ι → ℝ)
    (ht : ∀ i ∈ s, Tendsto (g i) atTop (nhds (c i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, g i n) atTop (nhds (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (ht a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ ht i (Finset.mem_insert.mpr (Or.inr hi)))

private lemma nat_mul_covTermSum_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {f : ℝ → ℝ} {M : ℝ}
    (hsum : wetCdf f M + wetSurvival f M = 1) (hs0 : 0 ≤ wetSurvival f M)
    (hs1 : wetSurvival f M ≤ 1) {n : ℕ} (hn1 : 1 ≤ n) (hqn : (n : ℝ) ^ 2 * q ^ (n / 2) ≤ 1) :
    (n : ℝ) * covTermSum q f n M ≤ 1 + 2 * (q / (1 - q)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let u : ℝ := (1 - q) * (n : ℝ) * wetSurvival f M
  have hu : 0 ≤ u := mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) hn0.le) hs0
  obtain ⟨hg_eq, hg0, hg1⟩ := mixedCdf_mem_Icc_of_survival hq0.le hq1.le hsum hs0 hs1
  have h1g : 1 - mixedCdf q f M = u / (n : ℝ) := by
    rw [hg_eq, sub_sub_cancel]; dsimp only [u]; field_simp [hn0.ne']
  have hg_exp : mixedCdf q f M ≤ Real.exp (-u / (n : ℝ)) := by
    linarith [Real.add_one_le_exp (-u / (n : ℝ)), show -u / (n : ℝ) = -(u / (n : ℝ)) by ring]
  have hsum_le : covTermSum q f n M ≤
      ∑ k ∈ Finset.Icc 1 n, (q ^ (n / 2) + 2 * q ^ k / (n : ℝ)) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    obtain ⟨hd0, _⟩ := pow_sub_pow_bounds hg0 hg1 hkn
    by_cases hkhalf : n / 2 < k
    · have hqk : q ^ k ≤ q ^ (n / 2) := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
      have h1 := le_trans (mul_le_mul (div_le_self (pow_nonneg hq0.le _) (Nat.one_le_cast.mpr hk1))
        (le_trans (sub_le_self _ (pow_nonneg hg0 _)) (pow_le_one₀ hg0 hg1))
        hd0 (pow_nonneg hq0.le _)) (by linarith)
      linarith [div_nonneg (mul_nonneg zero_le_two (pow_nonneg hq0.le k)) hn0.le]
    · push Not at hkhalf
      have hexp_half : mixedCdf q f M ^ (n - k) ≤ Real.exp (-u / 2) := by
        have hnk_ge : (n : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) := by
          have : (n : ℝ) ≤ 2 * ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - k))
          linarith
        calc
          mixedCdf q f M ^ (n - k) ≤ (Real.exp (-u / (n : ℝ))) ^ (n - k) :=
            pow_le_pow_left₀ hg0 hg_exp _
          _ = Real.exp (((n - k : ℕ) : ℝ) * (-u / (n : ℝ))) := (Real.exp_nat_mul _ _).symm
          _ ≤ Real.exp (-u / 2) := Real.exp_le_exp.mpr <| by
            have := mul_le_mul_of_nonneg_right hnk_ge (div_nonneg hu hn0.le)
            have hid : ((n : ℝ) / 2) * (u / (n : ℝ)) = u / 2 := by field_simp [hn0.ne']
            linarith [show ((n - k : ℕ) : ℝ) * (-u / (n : ℝ)) =
              -(((n - k : ℕ) : ℝ) * (u / (n : ℝ))) by ring]
      have hu_exp : u * Real.exp (-u / 2) ≤ 2 := by
        rw [show -u / 2 = -(u / 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
          div_le_iff₀ (Real.exp_pos _)]
        linarith [Real.add_one_le_exp (u / 2)]
      have h1gk : 1 - mixedCdf q f M ^ k ≤ (k : ℝ) * (u / (n : ℝ)) := by
        have h := one_sub_mul_le_pow_real (x := 1 - mixedCdf q f M) (by linarith) k
        rw [sub_sub_cancel, h1g] at h; linarith
      have hpow_n : mixedCdf q f M ^ n = mixedCdf q f M ^ (n - k) * mixedCdf q f M ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkn]
      have hdiff : mixedCdf q f M ^ (n - k) - mixedCdf q f M ^ n ≤ (k : ℝ) * (2 / (n : ℝ)) := by
        rw [hpow_n, ← mul_one_sub]
        calc
          mixedCdf q f M ^ (n - k) * (1 - mixedCdf q f M ^ k)
            ≤ Real.exp (-u / 2) * ((k : ℝ) * (u / (n : ℝ))) :=
              mul_le_mul hexp_half h1gk (sub_nonneg.mpr (pow_le_one₀ hg0 hg1)) (Real.exp_pos _).le
          _ = (k : ℝ) * ((u * Real.exp (-u / 2)) / (n : ℝ)) := by ring
          _ ≤ (k : ℝ) * (2 / (n : ℝ)) := by gcongr
      have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 : (q ^ k / (k : ℝ)) * (mixedCdf q f M ^ (n - k) - mixedCdf q f M ^ n) ≤
          2 * q ^ k / (n : ℝ) :=
        (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq (by field_simp [hkne])
      linarith [pow_nonneg hq0.le (n / 2)]
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum] at hsum_le
  have hgeom := mul_le_mul_of_nonneg_left (sum_geom_Icc_le hq0.le hq1 n) zero_le_two
  have h1 := mul_le_mul_of_nonneg_left hsum_le hn0.le
  have hid : (n : ℝ) * ((n : ℝ) * q ^ (n / 2) + (2 * ∑ k ∈ Finset.Icc 1 n, q ^ k) / (n : ℝ)) =
      (n : ℝ) ^ 2 * q ^ (n / 2) + 2 * ∑ k ∈ Finset.Icc 1 n, q ^ k := by
    field_simp [hn0.ne']
  linarith

private lemma tendsto_nat_mul_covTermSum_of_tendsto {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {g w : ℕ → ℝ} {L : ℝ} (hg0 : ∀ n, 0 ≤ g n) (hg1 : ∀ n, g n ≤ 1)
    (h1g : ∀ {n}, 1 ≤ n → 1 - g n = w n / (n : ℝ)) (hw_lim : Tendsto w atTop (nhds L)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, (q ^ k / (k : ℝ)) *
        (g n ^ (n - k) - g n ^ n))
      atTop (nhds ((q / (1 - q)) * (L * Real.exp (-L)))) := by
  have hg_lim : Tendsto g atTop (nhds 1) := by
    refine tendsto_congr' ((eventually_ge_atTop 1).mono fun n hn ↦
      (by linarith [h1g hn] : 1 - w n / (n : ℝ) = g n)) |>.mp ?_
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (hw_lim.div_atTop tendsto_natCast_atTop_atTop)
  have hgn_lim : Tendsto (fun n : ℕ ↦ g n ^ n) atTop (nhds (Real.exp (-L))) := by
    have hδ : Tendsto (fun n : ℕ ↦ (n : ℝ) * (g n - 1)) atTop (nhds (-L)) := by
      refine (tendsto_congr' ?_).mpr hw_lim.neg
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [show g n - 1 = -(1 - g n) by ring, h1g hn]; field_simp [hn0]
    simpa using Real.tendsto_one_add_pow_exp_of_tendsto hδ
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 1).and (hw_lim.eventually (gt_mem_nhds (by linarith : L < L + 1))))
  let U : ℝ := L + 1
  let T : ℕ → ℕ → ℝ := fun n k ↦
    if k ∈ Finset.Icc 1 n ∧ N₂ ≤ n then
      (n : ℝ) * ((q ^ k / (k : ℝ)) * (g n ^ (n - k) - g n ^ n)) else 0
  let T_lim : ℕ → ℝ := fun k ↦ if 1 ≤ k then q ^ k * (L * Real.exp (-L)) else 0
  have heq_tsum : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, (q ^ k / (k : ℝ)) * (g n ^ (n - k) - g n ^ n) =
        ∑' k : ℕ, T n k := by
    filter_upwards [eventually_ge_atTop N₂] with n hn
    rw [Finset.mul_sum, tsum_eq_sum (s := Finset.Icc 1 n) fun k hk ↦ by
      simp only [T, hk, hn, and_true, ↓reduceIte]]
    exact Finset.sum_congr rfl fun k hk ↦ by simp only [T, hk, hn, and_self, ↓reduceIte]
  have hT_sum : ∑' k : ℕ, T_lim k = (q / (1 - q)) * (L * Real.exp (-L)) := by
    have hgeom : HasSum (fun k : ℕ ↦ q * q ^ k) (q / (1 - q)) := by
      simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hq0.le hq1).mul_left q
    refine HasSum.tsum_eq ?_
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, show T_lim 0 = 0 by simp [T_lim], sub_zero]
    convert hgeom.mul_right (L * Real.exp (-L)) using 1; ext k; simp [T_lim, pow_succ']
  rw [tendsto_congr' heq_tsum, ← hT_sum]
  refine tendsto_tsum_of_dominated_convergence (bound := fun k : ℕ ↦ U * q ^ k)
    ((summable_geometric_of_lt_one hq0.le hq1).mul_left U) ?_ ?_
  · intro k
    by_cases hk0 : k = 0
    · subst hk0; simp [T, T_lim]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      rw [show T_lim k = q ^ k * (L * Real.exp (-L)) by simp [T_lim, hk1]]
      have hgnk : Tendsto (fun n : ℕ ↦ g n ^ (n - k)) atTop (nhds (Real.exp (-L))) := by
        have hev : ∀ᶠ n : ℕ in atTop, g n ^ (n - k) = g n ^ n / g n ^ k := by
          filter_upwards [eventually_ge_atTop k,
            hg_lim.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))] with n hkn hg_gt
          have hpow_n : g n ^ n = g n ^ (n - k) * g n ^ k := by
            rw [← pow_add, Nat.sub_add_cancel hkn]
          rw [hpow_n, mul_div_cancel_right₀ _ (pow_ne_zero k (by linarith))]
        simpa [Pi.div_def] using (tendsto_congr' hev).mpr
          (hgn_lim.div (hg_lim.pow k) (by norm_num : (1 : ℝ) ^ k ≠ 0))
      have hndiff : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - g n ^ k)) atTop (nhds (L * (k : ℝ))) := by
        have hev2 : ∀ᶠ n : ℕ in atTop,
            (n : ℝ) * (1 - g n ^ k) = w n * ∑ j ∈ Finset.range k, g n ^ j := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hgeom := mul_geom_sum (g n) k
          have hsub : 1 - g n ^ k = (1 - g n) * ∑ j ∈ Finset.range k, g n ^ j := by
            linear_combination hgeom
          rw [hsub, h1g hn]; field_simp [hn0]
        rw [tendsto_congr' hev2]
        have hsum_j : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range k, g n ^ j)
            atTop (nhds (∑ _j ∈ Finset.range k, (1 : ℝ))) :=
          tendsto_finset_sum_nhds _ _ _ fun j _ ↦ by simpa using hg_lim.pow j
        simpa using hw_lim.mul hsum_j
      have hev_T : ∀ᶠ n : ℕ in atTop,
          T n k = (q ^ k / (k : ℝ)) * g n ^ (n - k) * ((n : ℝ) * (1 - g n ^ k)) := by
        filter_upwards [eventually_ge_atTop (max N₂ k)] with n hn
        have hmem : k ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hk1, le_of_max_le_right hn⟩
        have hpow_n : g n ^ n = g n ^ (n - k) * g n ^ k := by
          rw [← pow_add, Nat.sub_add_cancel (le_of_max_le_right hn)]
        simp only [T, hmem, le_of_max_le_left hn, and_self, ↓reduceIte, hpow_n]; ring
      rw [tendsto_congr' hev_T]
      convert (hgnk.const_mul (q ^ k / (k : ℝ))).mul hndiff using 1
      field_simp [Nat.cast_ne_zero.mpr hk0]
  · refine Eventually.of_forall fun n k ↦ ?_
    by_cases hcond : k ∈ Finset.Icc 1 n ∧ N₂ ≤ n
    · obtain ⟨hk_mem, hn⟩ := hcond; obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk_mem
      obtain ⟨hn1, hwn⟩ := hN₂ n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      obtain ⟨hd0, _⟩ := pow_sub_pow_bounds (hg0 n) (hg1 n) hkn
      simp only [T, hk_mem, hn, and_self, ↓reduceIte]
      rw [Real.norm_of_nonneg (mul_nonneg hn0.le (mul_nonneg (by positivity) hd0))]
      calc
        (n : ℝ) * ((q ^ k / (k : ℝ)) * (g n ^ (n - k) - g n ^ n))
          ≤ (n : ℝ) * ((q ^ k / (k : ℝ)) * ((k : ℝ) * (1 - g n))) := by gcongr
        _ = w n * q ^ k := by rw [h1g hn1]; field_simp [hkne, hn0.ne']
        _ ≤ U * q ^ k := mul_le_mul_of_nonneg_right hwn.le (pow_nonneg hq0.le _)
    · simp only [T, hcond, ↓reduceIte, norm_zero]
      obtain ⟨hnN, hwN⟩ := hN₂ N₂ le_rfl
      have hN0 : (0 : ℝ) < (N₂ : ℝ) := Nat.cast_pos.mpr hnN
      have h0 : 0 ≤ w N₂ := by
        have h := mul_nonneg hN0.le (sub_nonneg.mpr (hg1 N₂))
        rwa [h1g hnN, mul_div_cancel₀ _ hN0.ne'] at h
      exact mul_nonneg (le_trans h0 hwN.le) (pow_nonneg hq0.le k)

private lemma integral_rpow_mul_exp_neg_rpow {μ : ℝ} (hμ : 1 < μ) :
    ∫ y in Set.Ioi (0 : ℝ), y ^ (-μ) * Real.exp (-y ^ (-μ)) =
      (1 / μ) * Real.Gamma (1 - 1 / μ) := by
  have hμ0 : 0 < μ := lt_trans zero_lt_one hμ
  have hsub := MeasureTheory.integral_comp_rpow_Ioi
    (fun u : ℝ ↦ u ^ (-1 / μ) * Real.exp (-u)) (by linarith : -μ ≠ 0)
  simp only [smul_eq_mul, abs_neg, abs_of_pos hμ0] at hsub
  have hcongr : μ * ∫ y in Set.Ioi (0 : ℝ), y ^ (-μ) * Real.exp (-y ^ (-μ)) =
      ∫ y in Set.Ioi (0 : ℝ),
        μ * y ^ (-μ - 1) * ((y ^ (-μ)) ^ (-1 / μ) * Real.exp (-y ^ (-μ))) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [← Real.rpow_mul hy.out.le, show (-μ) * (-1 / μ) = 1 by field_simp [hμ0.ne'],
      Real.rpow_one, sub_eq_add_neg, Real.rpow_add hy.out, Real.rpow_neg_one]
    field_simp [hy.out.ne']
  have h1μ : 0 < 1 - 1 / μ := by rw [sub_pos, div_lt_one hμ0]; exact hμ
  refine (mul_left_cancel_iff_of_pos hμ0).mp ?_
  rw [hcongr, hsub, Real.Gamma_eq_integral h1μ,
    show ∫ u in Set.Ioi (0 : ℝ), u ^ (-1 / μ) * Real.exp (-u) =
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (1 - 1 / μ - 1) from
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
        rw [show (1 - 1 / μ - 1 : ℝ) = -1 / μ by ring]; ring]
  field_simp [hμ0.ne']

private lemma one_sub_exp_neg_div_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (1 - Real.exp (-u)) / u :=
  div_nonneg (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)]) hu

private lemma one_sub_exp_neg_div_le_one {u : ℝ} (hu : 0 < u) :
    (1 - Real.exp (-u)) / u ≤ 1 := by
  rw [div_le_one hu]; linarith [Real.add_one_le_exp (-u)]

private lemma integrableOn_einKernel (x : ℝ) :
    IntegrableOn (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) (Set.Ioc 0 x) := by
  by_cases hx : x ≤ 0
  · simp [Set.Ioc_eq_empty_of_le hx]
  · push Not at hx
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_of_nonneg (one_sub_exp_neg_div_nonneg hu.1.le)]
    exact one_sub_exp_neg_div_le_one hu.1

private lemma einFunc_sub_einFunc_eq {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    einFunc y - einFunc x = ∫ u in Set.Ioc x y, (1 - Real.exp (-u)) / u := by
  rw [einFunc_def, einFunc_def, ← Set.Ioc_union_Ioc_eq_Ioc hx hxy,
    setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (integrableOn_einKernel x) ((integrableOn_einKernel y).mono_set (Set.Ioc_subset_Ioc_left hx))]
  ring

private lemma einFunc_sub_einFunc_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ einFunc y - einFunc x :=
  (einFunc_sub_einFunc_eq hx hxy).symm ▸ setIntegral_nonneg measurableSet_Ioc fun _ hu ↦
    one_sub_exp_neg_div_nonneg (hx.trans hu.1.le)

private lemma einFunc_sub_einFunc_le_sub {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    einFunc y - einFunc x ≤ y - x := by
  rw [einFunc_sub_einFunc_eq hx hxy]
  calc
    ∫ u in Set.Ioc x y, (1 - Real.exp (-u)) / u ≤ ∫ _ in Set.Ioc x y, (1 : ℝ) :=
      setIntegral_mono_on ((integrableOn_einKernel y).mono_set (Set.Ioc_subset_Ioc_left hx))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun _ hu ↦
          one_sub_exp_neg_div_le_one (hx.trans_lt hu.1)
    _ = y - x := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hxy), smul_eq_mul, mul_one]

private lemma einFunc_sub_einFunc_le_div {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    einFunc y - einFunc x ≤ (y - x) / x := by
  rw [einFunc_sub_einFunc_eq hx.le hxy]
  calc
    ∫ u in Set.Ioc x y, (1 - Real.exp (-u)) / u ≤ ∫ _ in Set.Ioc x y, x⁻¹ := by
      refine setIntegral_mono_on
        ((integrableOn_einKernel y).mono_set (Set.Ioc_subset_Ioc_left hx.le))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun u hu ↦ ?_
      exact (div_le_div_of_nonneg_right
        (show 1 - Real.exp (-u) ≤ 1 by linarith [Real.exp_pos (-u)])
        (hx.trans hu.1).le).trans (by rw [one_div]; exact inv_anti₀ hx hu.1.le)
    _ = (y - x) / x := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hxy), smul_eq_mul, div_eq_mul_inv]

private lemma continuous_einFunc : Continuous einFunc := by
  rw [continuous_iff_continuousAt]; intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [ContinuousAt, einFunc_of_nonpos hx.le]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact (einFunc_of_nonpos hy.le).symm
  · rw [ContinuousAt, einFunc_of_nonpos le_rfl]
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [Ioo_mem_nhds (by linarith : -ε < 0) hε] with y hy
    rw [Real.dist_eq, sub_zero]
    by_cases hy0 : y ≤ 0
    · rw [einFunc_of_nonpos hy0, abs_zero]; exact hε
    · push Not at hy0
      have hpos := einFunc_sub_einFunc_nonneg le_rfl hy0.le
      have hle := einFunc_sub_einFunc_le_sub le_rfl hy0.le
      rw [einFunc_of_nonpos le_rfl, sub_zero] at hpos hle
      rw [abs_of_nonneg hpos]; linarith [hy.2]
  · have hint : IntervalIntegrable (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) volume 0 x :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mpr (integrableOn_einKernel x)
    have hev : (fun y : ℝ ↦ ∫ u in (0 : ℝ)..y, (1 - Real.exp (-u)) / u) =ᶠ[𝓝 x] einFunc := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [einFunc_def, intervalIntegral.integral_of_le hy.le]
    have hcont : ContinuousAt (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) x := by
      have hne : x ≠ 0 := hx.ne'; fun_prop (disch := assumption)
    have hsm : StronglyMeasurableAtFilter (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) (𝓝 x) volume :=
      (by fun_prop : Measurable fun u : ℝ ↦ (1 - Real.exp (-u)) / u).stronglyMeasurable
        |>.stronglyMeasurableAtFilter
    exact ((intervalIntegral.integral_hasDerivAt_right hint hsm hcont).congr_of_eventuallyEq
      hev.symm).continuousAt

private lemma continuous_recordCovKernel (t : ℝ) :
    Continuous fun s : ℝ ↦ Real.exp (-t * s) * (einFunc t - einFunc ((1 - s) * t)) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (continuous_const.sub (continuous_einFunc.comp
      ((continuous_const.sub continuous_id).mul continuous_const)))

/-- Pointwise bounds `0 ≤ K(t, s) ≤ t * s` on the random-record covariance kernel. -/
theorem recordCovKernel_bounds {t s : ℝ} (ht : 0 ≤ t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ Real.exp (-t * s) * (einFunc t - einFunc ((1 - s) * t)) ∧
      Real.exp (-t * s) * (einFunc t - einFunc ((1 - s) * t)) ≤ t * s := by
  have hlo0 : 0 ≤ (1 - s) * t := mul_nonneg (sub_nonneg.mpr hs1) ht
  have hlot : (1 - s) * t ≤ t := mul_le_of_le_one_left ht (sub_le_self 1 hs0)
  have h1 := einFunc_sub_einFunc_nonneg hlo0 hlot
  exact ⟨mul_nonneg (Real.exp_pos _).le h1,
    (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith))
      (einFunc_sub_einFunc_le_sub hlo0 hlot) h1 zero_le_one).trans_eq (by ring)⟩

private lemma einFunc_sub_one_sub_mul_le_two_mul {t s : ℝ} (ht : 0 < t)
    (hs0 : 0 ≤ s) (hs_half : s ≤ 1 / 2) :
    einFunc t - einFunc ((1 - s) * t) ≤ 2 * s := by
  refine (einFunc_sub_einFunc_le_div (mul_pos (by linarith) ht)
    (mul_le_of_le_one_left ht.le (sub_le_self 1 hs0))).trans ?_
  rw [show t - (1 - s) * t = s * t by ring, mul_div_mul_right _ _ ht.ne',
    div_le_iff₀ (by linarith : 0 < 1 - s)]
  nlinarith

/-- Uniform linear upper bound `e^{-ts} (ℋ(t) - ℋ((1 - s) t)) ≤ 2 * s` for `t > 0`,
`s ∈ [0, 1]`. -/
theorem einFunc_sub_einFunc_le_two_mul {t s : ℝ} (ht : 0 < t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.exp (-t * s) * (einFunc t - einFunc ((1 - s) * t)) ≤ 2 * s := by
  have hlo0 : 0 ≤ (1 - s) * t := mul_nonneg (sub_nonneg.mpr hs1) ht.le
  have hlot : (1 - s) * t ≤ t := mul_le_of_le_one_left ht.le (sub_le_self 1 hs0)
  by_cases hs_half : s ≤ 1 / 2
  · exact ((mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith))
      (einFunc_sub_einFunc_nonneg hlo0 hlot)).trans_eq (one_mul _)).trans
      (einFunc_sub_one_sub_mul_le_two_mul ht hs0 hs_half)
  · push Not at hs_half
    have ht_exp : t * Real.exp (-t / 2) ≤ 2 := by
      have hmul := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (t / 2)] : t / 2 ≤ Real.exp (t / 2))
        (Real.exp_pos (-t / 2)).le
      rw [← Real.exp_add, show t / 2 + -t / 2 = 0 by ring, Real.exp_zero] at hmul; linarith
    calc
      Real.exp (-t * s) * (einFunc t - einFunc ((1 - s) * t))
        ≤ Real.exp (-t / 2) * (t - (1 - s) * t) :=
          mul_le_mul (Real.exp_le_exp.mpr (by nlinarith))
            (einFunc_sub_einFunc_le_sub hlo0 hlot)
            (einFunc_sub_einFunc_nonneg hlo0 hlot) (Real.exp_pos _).le
      _ = (t * Real.exp (-t / 2)) * s := by ring
      _ ≤ 2 * s := mul_le_mul_of_nonneg_right ht_exp hs0

/-- Uniform pointwise bound `t * K(t, s) ≤ 4` for `t > 0` and `s ∈ [0, 1]`. -/
theorem mul_recordCovKernel_le_four {t s : ℝ} (ht : 0 < t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    t * (Real.exp (-t * s) * (einFunc t - einFunc ((1 - s) * t))) ≤ 4 := by
  have hlo0 : 0 ≤ (1 - s) * t := mul_nonneg (sub_nonneg.mpr hs1) ht.le
  have hlot : (1 - s) * t ≤ t := mul_le_of_le_one_left ht.le (sub_le_self 1 hs0)
  rw [show -t * s = -(t * s) by ring]
  by_cases hs_half : s ≤ 1 / 2
  · have hdiff := einFunc_sub_one_sub_mul_le_two_mul ht hs0 hs_half
    have hw_exp : (t * s) * Real.exp (-(t * s)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (t * s), mul_nonneg ht.le hs0]
    calc
      t * (Real.exp (-(t * s)) * (einFunc t - einFunc ((1 - s) * t)))
        ≤ t * (Real.exp (-(t * s)) * (2 * s)) := by gcongr
      _ = 2 * ((t * s) * Real.exp (-(t * s))) := by ring
      _ ≤ 4 := by linarith
  · push Not at hs_half
    have hts : t < 2 * (t * s) := by nlinarith
    have hw2_exp : (t * s) ^ 2 * Real.exp (-(t * s)) ≤ 2 := by
      have h := Real.sum_le_exp_of_nonneg (mul_nonneg ht.le hs0) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
      norm_num at h
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith [mul_nonneg ht.le hs0]
    have hker_exp : Real.exp (-(t * s)) * (einFunc t - einFunc ((1 - s) * t)) ≤
        Real.exp (-(t * s)) * (t * s) :=
      (mul_le_mul_of_nonneg_left (einFunc_sub_einFunc_le_sub hlo0 hlot)
        (Real.exp_pos _).le).trans_eq (by ring)
    calc
      t * (Real.exp (-(t * s)) * (einFunc t - einFunc ((1 - s) * t)))
        ≤ (2 * (t * s)) * (Real.exp (-(t * s)) * (t * s)) := by
          gcongr; exact mul_nonneg (Real.exp_pos _).le (einFunc_sub_einFunc_nonneg hlo0 hlot)
      _ = 2 * ((t * s) ^ 2 * Real.exp (-(t * s))) := by ring
      _ ≤ 4 := by linarith

/-- Integrability on `(0, ∞)` of the `randomRecordCov f t` integrand when `wetSurvival f` is
integrable on `(0, ∞)`. -/
theorem integrableOn_randomRecordCov_integrand {f : ℝ → ℝ}
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0)) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun M : ℝ ↦ Real.exp (-t * wetSurvival f M) *
      (einFunc t - einFunc ((1 - wetSurvival f M) * t))) (Set.Ioi 0) := by
  refine (hint.const_mul t).mono'
    ((continuous_recordCovKernel t).comp_aestronglyMeasurable hint.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
  obtain ⟨hlo, hhi⟩ := recordCovKernel_bounds ht (hnonneg M hM) (hle1 M hM)
  rw [Real.norm_of_nonneg hlo]; exact hhi

private lemma tendsto_mul_einFunc_sub_atTop {w : ℝ → ℝ} {w₀ : ℝ}
    (hw : Tendsto w atTop (nhds w₀)) (hw_nn : ∀ᶠ t : ℝ in atTop, 0 ≤ w t) :
    Tendsto (fun t : ℝ ↦ t * (einFunc t - einFunc (t - w t))) atTop (nhds w₀) := by
  have hwt_lim : Tendsto (fun t : ℝ ↦ t - w t) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hw.eventually
      (Ioo_mem_nhds (by linarith : w₀ - 1 < w₀) (by linarith : w₀ < w₀ + 1)))
    exact ⟨max M₁ (B + w₀ + 1), fun t ht ↦ by
      linarith [(hM₁ t (le_trans (le_max_left _ _) ht)).2, le_max_right M₁ (B + w₀ + 1)]⟩
  have hlo : Tendsto (fun t : ℝ ↦ w t * (1 - Real.exp (-(t - w t)))) atTop (nhds w₀) := by
    simpa using hw.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hwt_lim)))
  have hhi : Tendsto (fun t : ℝ ↦ w t * (t / (t - w t))) atTop (nhds w₀) := by
    have h1 : Tendsto (fun t : ℝ ↦ (1 - w t / t)⁻¹) atTop (nhds 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (hw.div_atTop tendsto_id)).inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
    have hmul : Tendsto (fun t : ℝ ↦ w t * (1 - w t / t)⁻¹) atTop (nhds w₀) := by
      simpa using hw.mul h1
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hwt_lim.eventually (eventually_gt_atTop (0 : ℝ))] with t ht htw
    field_simp [ht.ne', htw.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hw_nn, hwt_lim.eventually (eventually_gt_atTop (0 : ℝ))] with t hwt htw
    have hlt : t - w t ≤ t := by linarith
    rw [einFunc_sub_einFunc_eq htw.le hlt]
    have h1 : ∫ _u in Set.Ioc (t - w t) t, (1 - Real.exp (-(t - w t))) / t ≤
        ∫ u in Set.Ioc (t - w t) t, (1 - Real.exp (-u)) / u := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        ((integrableOn_einKernel t).mono_set (Set.Ioc_subset_Ioc_left htw.le))
        measurableSet_Ioc fun u hu ↦ ?_
      exact div_le_div₀
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (htw.trans hu.1).le)))
        (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hu.1.le)) 1) (lt_trans htw hu.1) hu.2
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at h1
    have ht0 : 0 < t := lt_of_lt_of_le htw hlt
    calc
      w t * (1 - Real.exp (-(t - w t)))
        = t * ((t - (t - w t)) * ((1 - Real.exp (-(t - w t))) / t)) := by
          field_simp [ht0.ne']; ring
      _ ≤ t * ∫ u in Set.Ioc (t - w t) t, (1 - Real.exp (-u)) / u :=
          mul_le_mul_of_nonneg_left h1 ht0.le
  · filter_upwards [hw_nn, hwt_lim.eventually (eventually_gt_atTop (0 : ℝ))] with t hwt htw
    have hlt : t - w t ≤ t := by linarith
    calc
      t * (einFunc t - einFunc (t - w t))
        ≤ t * ((t - (t - w t)) / (t - w t)) :=
          mul_le_mul_of_nonneg_left (einFunc_sub_einFunc_le_div htw hlt) (lt_of_lt_of_le htw hlt).le
      _ = w t * (t / (t - w t)) := by field_simp [htw.ne']; ring

/-! ### 3. General Pareto-Tail Decay (`ν = 1 - 1 / μ`, `μ > 1`) -/

/-- Large-`n` asymptotic scaling
`n^{1 - 1 / μ} C_q(n) → (q / (1 - q)^{1 - 1 / μ}) (c / μ)^{1 / μ} (1 / μ) Γ(1 - 1 / μ)`
for general Pareto-tailed wet-day densities `f(x) * x^{μ + 1} → c` (`μ > 1`, `c > 0`, `0 < q < 1`,
line 122). -/
theorem tendsto_rpow_mul_explicitRecordMaxCov_paretoTail {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    {μ c : ℝ} (hμ : 1 < μ) (hc : 0 < c)
    (hf_tail : Tendsto (fun x : ℝ ↦ f x * x ^ (μ + 1)) atTop (nhds c))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - 1 / μ) * explicitRecordMaxCov q f n)
      atTop (nhds ((q / (1 - q) ^ (1 - 1 / μ)) * (c / μ) ^ (1 / μ) *
        ((1 / μ) * Real.Gamma (1 - 1 / μ)))) := by
  have hμ0 : 0 < μ := lt_trans zero_lt_one hμ
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  let A : ℝ := c / μ
  have hA0 : 0 < A := div_pos hc hμ0
  have hsum : ∀ M ∈ Set.Ioi (0 : ℝ), wetCdf f M + wetSurvival f M = 1 := fun _ hM ↦
    wetCdf_add_wetSurvival_eq_one hf_int hf_norm hM.out.le
  have hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M := fun _ hM ↦
    wetSurvival_nonneg_of_ae hf_nonneg hM.out.le
  have hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1 := fun _ hM ↦
    wetSurvival_le_one hf_nonneg hf_int hf_norm hM.out.le
  have hint_eq := fun n ↦ explicitRecordMaxCov_eq_integral_covTermSum hq0.le hq1.le
    hsum hnonneg hle1 (integrableOn_wetSurvival_of_paretoTail hf_nonneg hf_int hμ hc hf_tail) n
  have hequiv := wetSurvival_paretoTail_equiv hf_int hμ0 hc hf_tail
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (hequiv.eventually (gt_mem_nhds (by linarith : A < 2 * A)))
  let s : ℕ → ℝ := fun n ↦ ((1 - q) * A * (n : ℝ)) ^ (1 / μ)
  have hs_pos : ∀ {n : ℕ}, 1 ≤ n → 0 < s n := fun hn ↦
    Real.rpow_pos_of_pos (mul_pos (mul_pos h1q hA0) (Nat.cast_pos.mpr hn)) _
  have hs_pow : ∀ {n : ℕ}, 1 ≤ n → (s n) ^ μ = (1 - q) * A * (n : ℝ) := fun _ ↦ by
    dsimp only [s]; rw [one_div, Real.rpow_inv_rpow (by positivity) hμ0.ne']
  have hs_atTop : Tendsto s atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / μ)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos h1q hA0))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 1).and (hs_atTop.eventually (eventually_ge_atTop (max M₀ 1))))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((tendsto_sq_mul_pow_half hq0.le hq1).eventually (gt_mem_nhds zero_lt_one))
  let N : ℕ := max N₀ N₁
  let pref : ℝ := ((1 - q) * A) ^ (1 / μ)
  have hpref0 : 0 < pref := Real.rpow_pos_of_pos (mul_pos h1q hA0) _
  let F : ℕ → ℝ → ℝ := fun n y ↦
    if N ≤ n then pref * (n : ℝ) * covTermSum q f n (s n * y) else 0
  let G : ℝ → ℝ := fun y ↦ pref * (q / (1 - q)) * (y ^ (-μ) * Real.exp (-y ^ (-μ)))
  have htarget : ∫ y in Set.Ioi (0 : ℝ), G y =
      (q / (1 - q) ^ (1 - 1 / μ)) * A ^ (1 / μ) * ((1 / μ) * Real.Gamma (1 - 1 / μ)) := by
    rw [MeasureTheory.integral_const_mul, integral_rpow_mul_exp_neg_rpow hμ]
    dsimp only [pref]; rw [Real.mul_rpow h1q.le hA0.le, Real.rpow_sub h1q, Real.rpow_one]
    have h1q_r : (1 - q) ^ (1 / μ) ≠ 0 := (Real.rpow_pos_of_pos h1q _).ne'
    field_simp [h1q.ne', h1q_r]
  have hev_int : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (1 - 1 / μ) * explicitRecordMaxCov q f n = ∫ y in Set.Ioi (0 : ℝ), F n y := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn1 : 1 ≤ n := (hN₀ n (le_trans (le_max_left _ _) hn)).1
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi (covTermSum q f n) 0 (hs_pos hn1)
    rw [mul_zero, smul_eq_mul] at hcomp
    have hint_s : ∫ M in Set.Ioi (0 : ℝ), covTermSum q f n M =
        s n * ∫ y in Set.Ioi (0 : ℝ), covTermSum q f n (s n * y) := by
      rw [hcomp, ← mul_assoc, mul_inv_cancel₀ (hs_pos hn1).ne', one_mul]
    have hpref_n : (n : ℝ) ^ (1 - 1 / μ) * s n = pref * (n : ℝ) := by
      dsimp only [s, pref]
      rw [Real.mul_rpow (by positivity) hn0.le,
        show (n : ℝ) ^ (1 - 1 / μ) * (((1 - q) * A) ^ (1 / μ) * (n : ℝ) ^ (1 / μ)) =
          ((1 - q) * A) ^ (1 / μ) * ((n : ℝ) ^ (1 - 1 / μ) * (n : ℝ) ^ (1 / μ)) by ring,
        ← Real.rpow_add hn0, show 1 - 1 / μ + 1 / μ = (1 : ℝ) by ring, Real.rpow_one]
    rw [(hint_eq n).2, hint_s, ← mul_assoc, hpref_n, (MeasureTheory.integral_const_mul _ _).symm]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp only [F, hn, ↓reduceIte]
  rw [← htarget, tendsto_congr' hev_int]
  let B : ℝ → ℝ := fun y ↦
    if y ≤ 1 then pref * (1 + 2 * (q / (1 - q))) else pref * (2 * (q / (1 - q))) * y ^ (-μ)
  have hB_int : IntegrableOn B (Set.Ioi 0) := by
    rw [(Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
    refine IntegrableOn.union ?_ ?_
    · exact (integrableOn_const (C := pref * (1 + 2 * (q / (1 - q))))
        (hs := measure_Ioc_lt_top.ne)).congr_fun (fun y hy ↦ by simp [B, hy.2]) measurableSet_Ioc
    · exact IntegrableOn.congr_fun
        ((integrableOn_Ioi_rpow_of_lt (by linarith : -μ < -1) zero_lt_one).const_mul
          (pref * (2 * (q / (1 - q))))) (fun y hy ↦ by simp [B, not_le.mpr hy.out])
        measurableSet_Ioi
  have hcont_surv := continuousOn_wetSurvival hf_int
  refine tendsto_integral_of_dominated_convergence (F := F) B ?_ hB_int ?_ ?_
  · intro n
    by_cases hn : N ≤ n
    · have hn1 : 1 ≤ n := (hN₀ n (le_trans (le_max_left _ _) hn)).1
      have hbase : ContinuousOn (fun y : ℝ ↦ 1 - (1 - q) * wetSurvival f (s n * y))
          (Set.Ioi 0) :=
        continuousOn_const.sub (continuousOn_const.mul
          (hcont_surv.comp (continuousOn_const.mul continuousOn_id)
            fun y hy ↦ (mul_pos (hs_pos hn1) hy.out).le))
      have hsum_cont : ContinuousOn (fun y : ℝ ↦ ∑ k ∈ Finset.Icc 1 n, (q ^ k / (k : ℝ)) *
          ((1 - (1 - q) * wetSurvival f (s n * y)) ^ (n - k) -
           (1 - (1 - q) * wetSurvival f (s n * y)) ^ n)) (Set.Ioi 0) := by
        induction Finset.Icc 1 n using Finset.induction_on with
        | empty => simpa using continuousOn_const
        | insert a t ha ih =>
          simp only [Finset.sum_insert ha]
          exact (continuousOn_const.mul ((hbase.pow _).sub (hbase.pow _))).add ih
      refine (((continuousOn_const (c := pref * (n : ℝ))).mul
        hsum_cont).aestronglyMeasurable measurableSet_Ioi).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      simp only [Pi.mul_apply, F, hn, ↓reduceIte, covTermSum,
        mixedCdf_eq_one_sub (hsum _ (mul_pos (hs_pos hn1) hy.out))]
    · exact aestronglyMeasurable_zero.congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ by simp [F, hn])
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := hy.out
    by_cases hn : N ≤ n
    · obtain ⟨hn1, hsM₀⟩ := hN₀ n (le_trans (le_max_left _ _) hn)
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hsy0 : 0 < s n * y := mul_pos (hs_pos hn1) hy0
      obtain ⟨_, hcov_le⟩ := covTermSum_nonneg_and_le hq0.le hq1
        (hsum _ hsy0) (hnonneg _ hsy0) (hle1 _ hsy0) n
      rw [Real.norm_of_nonneg (by simp only [F, hn, ↓reduceIte]; positivity)]
      simp only [F, hn, ↓reduceIte]
      by_cases hy1 : y ≤ 1
      · simp only [B, hy1, ↓reduceIte]; rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (nat_mul_covTermSum_le hq0 hq1 (hsum _ hsy0)
          (hnonneg _ hsy0) (hle1 _ hsy0) hn1
          (le_of_lt (hN₁ n (le_trans (le_max_right _ _) hn)))) hpref0.le
      · push Not at hy1
        simp only [B, not_le.mpr hy1, ↓reduceIte]
        have hsM : M₀ ≤ s n * y :=
          le_trans (le_trans (le_max_left _ _) hsM₀) (le_mul_of_one_le_right (hs_pos hn1).le hy1.le)
        have hsurv_le : wetSurvival f (s n * y) ≤ 2 * ((1 - q) * (n : ℝ))⁻¹ * y ^ (-μ) := by
          have h1 := (le_div_iff₀ (Real.rpow_pos_of_pos hsy0 μ)).mpr (hM₀ (s n * y) hsM).le
          calc
            wetSurvival f (s n * y) ≤ (2 * A) / (s n * y) ^ μ := h1
            _ = (2 * A) * ((s n) ^ μ)⁻¹ * y ^ (-μ) := by
              rw [Real.mul_rpow (hs_pos hn1).le hy0.le, Real.rpow_neg hy0.le]; ring
            _ = 2 * ((1 - q) * (n : ℝ))⁻¹ * y ^ (-μ) := by
              rw [hs_pow hn1]; field_simp [hA0.ne', h1q.ne', hn0.ne']
        have hcov_b : (n : ℝ) * covTermSum q f n (s n * y) ≤ 2 * (q / (1 - q)) * y ^ (-μ) := by
          calc
            (n : ℝ) * covTermSum q f n (s n * y)
              ≤ (n : ℝ) * (q * (2 * ((1 - q) * (n : ℝ))⁻¹ * y ^ (-μ))) :=
                mul_le_mul_of_nonneg_left
                  (le_trans hcov_le (mul_le_mul_of_nonneg_left hsurv_le hq0.le)) hn0.le
            _ = 2 * (q / (1 - q)) * y ^ (-μ) := by field_simp [hn0.ne', h1q.ne']
        rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hcov_b hpref0.le
    · simp only [F, hn, ↓reduceIte, norm_zero]
      by_cases hy1 : y ≤ 1 <;> simp only [B, hy1, ↓reduceIte] <;> positivity
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := hy.out
    let g : ℕ → ℝ := fun n ↦ if 1 ≤ n then mixedCdf q f (s n * y) else 1
    let w : ℕ → ℝ := fun n ↦ if 1 ≤ n then (1 - q) * (n : ℝ) * wetSurvival f (s n * y) else 0
    have hg0 : ∀ n, 0 ≤ g n := fun n ↦ by
      by_cases hn1 : 1 ≤ n
      · simpa [g, hn1] using (mixedCdf_mem_Icc_of_survival hq0.le hq1.le
          (hsum _ (mul_pos (hs_pos hn1) hy0)) (hnonneg _ (mul_pos (hs_pos hn1) hy0))
          (hle1 _ (mul_pos (hs_pos hn1) hy0))).2.1
      · simp [g, hn1]
    have hg1 : ∀ n, g n ≤ 1 := fun n ↦ by
      by_cases hn1 : 1 ≤ n
      · simpa [g, hn1] using (mixedCdf_mem_Icc_of_survival hq0.le hq1.le
          (hsum _ (mul_pos (hs_pos hn1) hy0)) (hnonneg _ (mul_pos (hs_pos hn1) hy0))
          (hle1 _ (mul_pos (hs_pos hn1) hy0))).2.2
      · simp [g, hn1]
    have h1g : ∀ {n}, 1 ≤ n → 1 - g n = w n / (n : ℝ) := fun {n} hn1 ↦ by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [g, w, hn1, ↓reduceIte]
      rw [mixedCdf_eq_one_sub (hsum _ (mul_pos (hs_pos hn1) hy0)), sub_sub_cancel]; field_simp [hn0]
    have hw_lim : Tendsto w atTop (nhds (y ^ (-μ))) := by
      have hrew : ∀ᶠ n : ℕ in atTop,
          w n = ((wetSurvival f (s n * y) * (s n * y) ^ μ) / A) * y ^ (-μ) := by
        filter_upwards [eventually_ge_atTop 1] with n hn1
        simp only [w, hn1, ↓reduceIte]
        rw [Real.mul_rpow (hs_pos hn1).le hy0.le, hs_pow hn1, Real.rpow_neg hy0.le]
        field_simp [hA0.ne', (Real.rpow_pos_of_pos hy0 μ).ne']
      rw [tendsto_congr' hrew]
      simpa [A, div_self hA0.ne'] using
        ((hequiv.comp (hs_atTop.atTop_mul_const hy0)).div_const A).mul_const (y ^ (-μ))
    have hcov_lim :=
      (tendsto_nat_mul_covTermSum_of_tendsto hq0 hq1 hg0 hg1 h1g hw_lim).const_mul pref
    have hev_F : ∀ᶠ n : ℕ in atTop,
        F n y = pref * ((n : ℝ) * ∑ k ∈ Finset.Icc 1 n, (q ^ k / (k : ℝ)) *
          (g n ^ (n - k) - g n ^ n)) := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn1 : 1 ≤ n := (hN₀ n (le_trans (le_max_left _ _) hn)).1
      simp only [F, hn, g, hn1, ↓reduceIte, covTermSum, mul_assoc]
    rw [tendsto_congr' hev_F]
    convert hcov_lim using 1; dsimp only [G]; ring

/-- Large-`n` logarithmic power-law decay exponent `log C_q(n) / log n → -(1 - 1 / μ)`
(`ν = 1 - 1 / μ`) for general Pareto-tailed wet-day densities `f(x) * x^{μ + 1} → c`
(`μ > 1`, `c > 0`, `0 < q < 1`, line 122). -/
theorem tendsto_log_explicitRecordMaxCov_paretoTail_div_log {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    {μ c : ℝ} (hμ : 1 < μ) (hc : 0 < c)
    (hf_tail : Tendsto (fun x : ℝ ↦ f x * x ^ (μ + 1)) atTop (nhds c))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ ↦ Real.log (explicitRecordMaxCov q f n) / Real.log (n : ℝ))
      atTop (nhds (-(1 - 1 / μ))) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h1μ : 0 < 1 - 1 / μ := by rw [sub_pos, div_lt_one (lt_trans zero_lt_one hμ)]; exact hμ
  let L : ℝ := (q / (1 - q) ^ (1 - 1 / μ)) * (c / μ) ^ (1 / μ) *
    ((1 / μ) * Real.Gamma (1 - 1 / μ))
  have hL_pos : 0 < L := mul_pos (mul_pos (div_pos hq0 (Real.rpow_pos_of_pos h1q _))
    (Real.rpow_pos_of_pos (div_pos hc (lt_trans zero_lt_one hμ)) _))
    (mul_pos (by positivity) (Real.Gamma_pos_of_pos h1μ))
  have hlim := tendsto_rpow_mul_explicitRecordMaxCov_paretoTail hf_nonneg hf_int hf_norm
    hμ hc hf_tail hq0 hq1
  refine tendsto_log_of_rpow_sandwich (p₁ := 0) (p₂ := 0)
    (half_pos hL_pos) (by linarith : 0 < 2 * L) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hlim.eventually (lt_mem_nhds (by linarith : L / 2 < L))]
      with n hn1 hgt
    rw [Real.rpow_zero, mul_one, div_le_iff₀' (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _)]
    exact hgt.le
  · filter_upwards [eventually_ge_atTop 1, hlim.eventually (gt_mem_nhds (by linarith : L < 2 * L))]
      with n hn1 hlt
    rw [Real.rpow_zero, mul_one, le_div_iff₀' (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _)]
    exact hlt.le

/-- Large-`t` exact asymptotic scaling
`t^{1 - 1 / μ} C(t) → (c / μ)^{1 / μ} (1 / μ) Γ(1 - 1 / μ)` (`ν = 1 - 1 / μ`) for general
Pareto-tailed wet-day densities `f(x) * x^{μ + 1} → c` (`μ > 1`, `c > 0`, line 187). -/
theorem tendsto_rpow_mul_randomRecordCov_paretoTail {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    {μ c : ℝ} (hμ : 1 < μ) (hc : 0 < c)
    (hf_tail : Tendsto (fun x : ℝ ↦ f x * x ^ (μ + 1)) atTop (nhds c)) :
    Tendsto (fun t : ℝ ↦ t ^ (1 - 1 / μ) * randomRecordCov f t)
      atTop (nhds ((c / μ) ^ (1 / μ) * ((1 / μ) * Real.Gamma (1 - 1 / μ)))) := by
  have hμ0 : 0 < μ := lt_trans zero_lt_one hμ
  let A : ℝ := c / μ
  have hA0 : 0 < A := div_pos hc hμ0
  have hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M := fun _ hM ↦
    wetSurvival_nonneg_of_ae hf_nonneg hM.out.le
  have hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1 := fun _ hM ↦
    wetSurvival_le_one hf_nonneg hf_int hf_norm hM.out.le
  have hequiv := wetSurvival_paretoTail_equiv hf_int hμ0 hc hf_tail
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (hequiv.eventually (gt_mem_nhds (by linarith : A < 2 * A)))
  let sc : ℝ → ℝ := fun t ↦ (A * t) ^ (1 / μ)
  have hsc_pos : ∀ {t : ℝ}, 0 < t → 0 < sc t := fun ht ↦ Real.rpow_pos_of_pos (mul_pos hA0 ht) _
  have hsc_pow : ∀ {t : ℝ}, 0 < t → (sc t) ^ μ = A * t := fun _ ↦ by
    dsimp only [sc]; rw [one_div, Real.rpow_inv_rpow (by positivity) hμ0.ne']
  have hsc_atTop : Tendsto sc atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / μ)).comp (tendsto_id.const_mul_atTop hA0)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    ((eventually_gt_atTop (0 : ℝ)).and (hsc_atTop.eventually (eventually_ge_atTop (max M₀ 1))))
  let pref : ℝ := A ^ (1 / μ)
  have hpref0 : 0 < pref := Real.rpow_pos_of_pos hA0 _
  let F : ℝ → ℝ → ℝ := fun t y ↦
    if T₀ ≤ t then pref * t * (Real.exp (-t * wetSurvival f (sc t * y)) *
      (einFunc t - einFunc ((1 - wetSurvival f (sc t * y)) * t))) else 0
  let B : ℝ → ℝ := fun y ↦ if y ≤ 1 then pref * 4 else pref * (4 * y ^ (-μ))
  have hB_int : IntegrableOn B (Set.Ioi 0) := by
    rw [(Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
    refine IntegrableOn.union ?_ ?_
    · exact (integrableOn_const (C := pref * 4) (hs := measure_Ioc_lt_top.ne)).congr_fun
        (fun y hy ↦ by simp [B, hy.2]) measurableSet_Ioc
    · exact IntegrableOn.congr_fun
        ((integrableOn_Ioi_rpow_of_lt (by linarith : -μ < -1) zero_lt_one).const_mul (pref * 4))
        (fun y hy ↦ by simp [B, not_le.mpr hy.out, mul_assoc]) measurableSet_Ioi
  have heq : ∀ᶠ t : ℝ in atTop,
      t ^ (1 - 1 / μ) * randomRecordCov f t = ∫ y in Set.Ioi 0, F t y := by
    filter_upwards [eventually_ge_atTop T₀] with t ht
    have ht0 : 0 < t := (hT₀ t ht).1
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi (fun M : ℝ ↦
      Real.exp (-t * wetSurvival f M) * (einFunc t - einFunc ((1 - wetSurvival f M) * t)))
      0 (hsc_pos ht0)
    rw [mul_zero, smul_eq_mul] at hcomp
    have hint_s : randomRecordCov f t =
        sc t * ∫ y in Set.Ioi 0, Real.exp (-t * wetSurvival f (sc t * y)) *
          (einFunc t - einFunc ((1 - wetSurvival f (sc t * y)) * t)) := by
      rw [randomRecordCov_def]
      have hmul := congrArg (sc t * ·) hcomp
      rw [← mul_assoc, mul_inv_cancel₀ (hsc_pos ht0).ne', one_mul] at hmul; exact hmul.symm
    have hpref_t : t ^ (1 - 1 / μ) * sc t = pref * t := by
      dsimp only [sc, pref]
      rw [Real.mul_rpow hA0.le ht0.le,
        show t ^ (1 - 1 / μ) * (A ^ (1 / μ) * t ^ (1 / μ)) =
          A ^ (1 / μ) * (t ^ (1 - 1 / μ) * t ^ (1 / μ)) by ring,
        ← Real.rpow_add ht0, show 1 - 1 / μ + 1 / μ = (1 : ℝ) by ring, Real.rpow_one]
    rw [hint_s, ← mul_assoc, hpref_t, ← MeasureTheory.integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      simp only [F, ht, ↓reduceIte, mul_assoc]
  have htarget : ∫ y in Set.Ioi (0 : ℝ), pref * (y ^ (-μ) * Real.exp (-y ^ (-μ))) =
      (c / μ) ^ (1 / μ) * ((1 / μ) * Real.Gamma (1 - 1 / μ)) := by
    rw [MeasureTheory.integral_const_mul, integral_rpow_mul_exp_neg_rpow hμ]
  rw [← htarget, tendsto_congr' heq]
  have hcont_surv := continuousOn_wetSurvival hf_int
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB_int ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t (ht0 : 0 < t)
    by_cases ht : T₀ ≤ t
    · have hsurv_cont : ContinuousOn (fun y : ℝ ↦ wetSurvival f (sc t * y)) (Set.Ioi 0) :=
        hcont_surv.comp (continuousOn_const.mul continuousOn_id)
          fun y hy ↦ (mul_pos (hsc_pos ht0) hy.out).le
      have hker : ContinuousOn (fun y : ℝ ↦ Real.exp (-t * wetSurvival f (sc t * y)) *
          (einFunc t - einFunc ((1 - wetSurvival f (sc t * y)) * t))) (Set.Ioi 0) :=
        (continuous_recordCovKernel t).continuousOn.comp hsurv_cont (Set.mapsTo_univ _ _)
      exact (((continuousOn_const (c := pref * t)).mul hker).congr fun _ _ ↦ by
        simp only [F, ht, ↓reduceIte, Pi.mul_apply]).aestronglyMeasurable measurableSet_Ioi
    · exact aestronglyMeasurable_zero.congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ by simp [F, ht])
  · filter_upwards [eventually_ge_atTop T₀] with t ht
    have ht0 : 0 < t := (hT₀ t ht).1
    have hscM₀ : M₀ ≤ sc t := le_trans (le_max_left _ _) (hT₀ t ht).2
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := hy.out
    have hsy0 : 0 < sc t * y := mul_pos (hsc_pos ht0) hy0
    have hs0 := hnonneg _ hsy0; have hs1 := hle1 _ hsy0
    simp only [F, ht, ↓reduceIte]
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hpref0.le ht0.le)
      (recordCovKernel_bounds ht0.le hs0 hs1).1)]
    by_cases hy1 : y ≤ 1
    · simp only [B, hy1, ↓reduceIte]; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_recordCovKernel_le_four ht0 hs0 hs1) hpref0.le
    · push Not at hy1
      simp only [B, not_le.mpr hy1, ↓reduceIte]
      have hker := einFunc_sub_einFunc_le_two_mul ht0 hs0 hs1
      have hsc_sy : M₀ ≤ sc t * y :=
        le_trans hscM₀ (le_mul_of_one_le_right (hsc_pos ht0).le hy1.le)
      have hsurv_le : wetSurvival f (sc t * y) ≤ (2 / t) * y ^ (-μ) := by
        have h1 := (le_div_iff₀ (Real.rpow_pos_of_pos hsy0 μ)).mpr (hM₀ (sc t * y) hsc_sy).le
        calc
          wetSurvival f (sc t * y) ≤ (2 * A) / (sc t * y) ^ μ := h1
          _ = (2 * A) * ((sc t) ^ μ)⁻¹ * y ^ (-μ) := by
            rw [Real.mul_rpow (hsc_pos ht0).le hy0.le, Real.rpow_neg hy0.le]; ring
          _ = (2 / t) * y ^ (-μ) := by rw [hsc_pow ht0]; field_simp [hA0.ne', ht0.ne']
      calc
        pref * t * (Real.exp (-t * wetSurvival f (sc t * y)) *
            (einFunc t - einFunc ((1 - wetSurvival f (sc t * y)) * t)))
          ≤ pref * t * (2 * wetSurvival f (sc t * y)) := by gcongr
        _ ≤ pref * t * (2 * ((2 / t) * y ^ (-μ))) := by gcongr
        _ = pref * (4 * y ^ (-μ)) := by field_simp [ht0.ne']; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := hy.out
    let w : ℝ → ℝ := fun t ↦ t * wetSurvival f (sc t * y)
    have hw_lim : Tendsto w atTop (nhds (y ^ (-μ))) := by
      have hrew : ∀ᶠ t : ℝ in atTop,
          w t = ((wetSurvival f (sc t * y) * (sc t * y) ^ μ) / A) * y ^ (-μ) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t (ht0 : 0 < t)
        dsimp only [w]
        rw [Real.mul_rpow (hsc_pos ht0).le hy0.le, hsc_pow ht0, Real.rpow_neg hy0.le]
        field_simp [hA0.ne', (Real.rpow_pos_of_pos hy0 μ).ne']
      rw [tendsto_congr' hrew]
      simpa [A, div_self hA0.ne'] using
        ((hequiv.comp (hsc_atTop.atTop_mul_const hy0)).div_const A).mul_const (y ^ (-μ))
    have hw_nn : ∀ᶠ t : ℝ in atTop, 0 ≤ w t :=
      (eventually_gt_atTop (0 : ℝ)).mono fun t ht0 ↦
        mul_nonneg ht0.le (hnonneg _ (mul_pos (hsc_pos ht0) hy0))
    have hdiff_lim := tendsto_mul_einFunc_sub_atTop hw_lim hw_nn
    have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-w t)) atTop (nhds (Real.exp (-y ^ (-μ)))) :=
      (Real.continuous_exp.tendsto _).comp hw_lim.neg
    rw [mul_comm (y ^ (-μ))]
    refine ((hexp_lim.mul hdiff_lim).const_mul pref).congr' ?_
    filter_upwards [eventually_ge_atTop T₀] with t ht
    dsimp only [F, w]; simp only [ht, ↓reduceIte]
    rw [show -t * wetSurvival f (sc t * y) = -(t * wetSurvival f (sc t * y)) by ring,
      show (1 - wetSurvival f (sc t * y)) * t = t - t * wetSurvival f (sc t * y) by ring]
    ring

/-- Large-`t` logarithmic power-law decay exponent `log C(t) / log t → -(1 - 1 / μ)`
(`ν = 1 - 1 / μ`) for general Pareto-tailed wet-day densities `f(x) * x^{μ + 1} → c`
(`μ > 1`, `c > 0`, line 187). -/
theorem tendsto_log_randomRecordCov_paretoTail_div_log {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    {μ c : ℝ} (hμ : 1 < μ) (hc : 0 < c)
    (hf_tail : Tendsto (fun x : ℝ ↦ f x * x ^ (μ + 1)) atTop (nhds c)) :
    Tendsto (fun t : ℝ ↦ Real.log (randomRecordCov f t) / Real.log t)
      atTop (nhds (-(1 - 1 / μ))) := by
  have h1μ : 0 < 1 - 1 / μ := by rw [sub_pos, div_lt_one (lt_trans zero_lt_one hμ)]; exact hμ
  let L : ℝ := (c / μ) ^ (1 / μ) * ((1 / μ) * Real.Gamma (1 - 1 / μ))
  have hL_pos : 0 < L := mul_pos (Real.rpow_pos_of_pos (div_pos hc (lt_trans zero_lt_one hμ)) _)
    (mul_pos (by positivity) (Real.Gamma_pos_of_pos h1μ))
  have hlim := tendsto_rpow_mul_randomRecordCov_paretoTail hf_nonneg hf_int hf_norm hμ hc hf_tail
  refine tendsto_log_div_log_of_rpow_sandwich (p₁ := 0) (p₂ := 0)
    (half_pos hL_pos) (by linarith : 0 < 2 * L) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ),
      hlim.eventually (lt_mem_nhds (by linarith : L / 2 < L))] with t (ht : 0 < t) hgt
    rw [Real.rpow_zero, mul_one, div_le_iff₀' (Real.rpow_pos_of_pos ht _)]; exact hgt.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ),
      hlim.eventually (gt_mem_nhds (by linarith : L < 2 * L))] with t (ht : 0 < t) hlt
    rw [Real.rpow_zero, mul_one, le_div_iff₀' (Real.rpow_pos_of_pos ht _)]; exact hlt.le

end Papers.arxiv_2610_23217
