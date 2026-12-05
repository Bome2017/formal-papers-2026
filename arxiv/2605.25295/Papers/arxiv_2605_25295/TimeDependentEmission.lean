module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Akame Mfoumou, David Holcman,
   "Accelerated Simulation Algorithms for Extreme First-Passage Problems with General Emission
   Profiles", arXiv:2605.25295, https://arxiv.org/abs/2605.25295v1, DOI:
   https://doi.org/10.1098/rspa.2025.0990. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2605_25295.OrderStatisticRecursion
public import Papers.arxiv_2605_25295.ShortTimeSurvival
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Gamma.Cdf
public import TauCeti.Probability.Distributions.Levy.Cdf

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Time-Dependent Gamma(2, α) Emission Profiles and MFAT Asymptotics

Time-dependent Gamma(2, α) particle emission convolution, exact MFAT tail-integral identity,
slow/fast/intermediate asymptotic regimes, repaired Algorithm 3 sequential root-finding, and
compiled source-errata counterexamples under standard Lean axioms for *Accelerated Simulation
Algorithms for Extreme First-Passage Problems with General Emission Profiles*
(`arXiv:2605.25295`, Emmanuel Akame Mfoumou and David Holcman).

## Source correspondence (`ProcRoyalrevision2026FINALnoredArxiv.tex`, `arXiv:2605.25295`)

* Section 5.1 (eq. 512–529): `gammaEmissionPdf`, `diffusiveTimescale`, `effectiveExit`,
  `effectiveSurvival`, `cdf_gammaMeasure_two_conv`, `cdf_gammaMeasure_two_conv_levyMeasure`,
  `lintegral_fastestArrival_gammaMeasure_conv`, `integral_fastestArrival_gammaMeasure_conv`.
* Section 5.2 (eq. 534–591): `slowEmissionConvolution_eq_intervalIntegral`,
  `integral_mul_sqrt_one_sub`, `slowExitApprox`, `slowEmissionParam`,
  `integral_exp_neg_mul_slowExitApprox_eq`, `integral_exp_neg_rpow_five_halves`,
  `tendsto_integral_slowEmissionScaled_nhdsGT_zero`, `slowEmissionAsympMfat_eq_original`,
  `tendsto_integral_exp_neg_mul_slowExitApprox_div_asymp`.
* Section 5.3 (eq. 612–708): `integral_gammaEmissionPdf_Ioi`,
  `integral_mul_gammaEmissionPdf_Ioi`, `shortTimeExit1D_sub_fast_correction`,
  `fastThresholdLinearization`, `fastMfat_firstOrder_eq`, `fastRegimeParameter_subst`,
  `slowExitApprox_eq_log_two_div_iff`, `intermediateMfat_eq_original`.
* Section 5.4 (eq. 715, Algorithm 3): `continuous_effectiveExit_gammaEmissionPdf`,
  `strictMonoOn_effectiveExit_gammaEmissionPdf`,
  `existsUnique_effectiveExit_eq_recursiveExitLevel`, `strictMonoOn_cdf_levyMeasure`,
  `strictMono_effectiveExit_recursiveExitLevel_step`, and `erratum_eq_560_564_counterexample`,
  `erratum_eq_612_counterexample`, `erratum_eq_715_algo3_counterexample`.
-/

public section

namespace Papers.arxiv_2605_25295

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped ENNReal

/-! ### 1. Model Setup, Gamma(2, α) Convolution & MFAT (Section 5.1) -/

/-- Gamma(2, α) emission profile `φ(t) = α² t exp(-α t)` on `[0, ∞)` (eq. 512). -/
noncomputable def gammaEmissionPdf (α t : ℝ) : ℝ :=
  if 0 ≤ t then α ^ 2 * t * Real.exp (-α * t) else 0
theorem gammaEmissionPdf_def (α : ℝ) : gammaEmissionPdf α =
    fun t ↦ if 0 ≤ t then α ^ 2 * t * Real.exp (-α * t) else 0 := (rfl)
@[simp] theorem gammaEmissionPdf_apply (α t : ℝ) : gammaEmissionPdf α t =
    if 0 ≤ t then α ^ 2 * t * Real.exp (-α * t) else 0 := (rfl)
theorem gammaEmissionPdf_of_nonneg {α t : ℝ} (ht : 0 ≤ t) :
    gammaEmissionPdf α t = α ^ 2 * t * Real.exp (-α * t) :=
  by rw [gammaEmissionPdf_apply, ite_eq_left_iff]; exact fun h ↦ absurd ht h
theorem gammaEmissionPdf_of_neg {α t : ℝ} (ht : t < 0) : gammaEmissionPdf α t = 0 := by
  rw [gammaEmissionPdf_apply, ite_eq_right_iff]; exact fun h ↦ absurd h (not_le.mpr ht)
theorem gammaEmissionPdf_nonneg (α t : ℝ) : 0 ≤ gammaEmissionPdf α t := by
  rw [gammaEmissionPdf_apply]; split_ifs <;> positivity
/-- `gammaEmissionPdf α` equals the Gamma(2, α) Lebesgue density `gammaPDFReal 2 α`. -/
theorem gammaEmissionPdf_eq_gammaPDFReal (α t : ℝ) :
    gammaEmissionPdf α t = gammaPDFReal 2 α t := by
  rw [gammaEmissionPdf_apply, gammaPDFReal]
  split_ifs with ht
  · rw [Real.rpow_two α, Real.Gamma_two, div_one,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, neg_mul]
  · rfl

/-- Diffusive timescale `τ_d = y² / (4 D)` (eq. 528). -/
noncomputable def diffusiveTimescale (D y : ℝ) : ℝ := y ^ 2 / (4 * D)
theorem diffusiveTimescale_def (D y : ℝ) : diffusiveTimescale D y = y ^ 2 / (4 * D) := (rfl)
@[simp] theorem diffusiveTimescale_apply (D y : ℝ) :
    diffusiveTimescale D y = y ^ 2 / (4 * D) := (rfl)
theorem diffusiveTimescale_pos {D y : ℝ} (hD : 0 < D) (hy : 0 < y) :
    0 < diffusiveTimescale D y := by rw [diffusiveTimescale_apply]; positivity

/-- Effective exit probability `1 - S_φ(t) = ∫_0^t F(t - s) φ(s) ds` (eq. 520). -/
noncomputable def effectiveExit (φ F : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in Set.Ioc 0 t, F (t - s) * φ s
theorem effectiveExit_def (φ F : ℝ → ℝ) :
    effectiveExit φ F = fun t ↦ ∫ s in Set.Ioc 0 t, F (t - s) * φ s := (rfl)
@[simp] theorem effectiveExit_apply (φ F : ℝ → ℝ) (t : ℝ) :
    effectiveExit φ F t = ∫ s in Set.Ioc 0 t, F (t - s) * φ s := (rfl)
theorem effectiveExit_of_nonpos (φ F : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) : effectiveExit φ F t = 0 := by
  rw [effectiveExit_apply, Set.Ioc_eq_empty (not_lt.mpr ht), setIntegral_empty]
theorem effectiveExit_nonneg {φ F : ℝ → ℝ} (hφ : ∀ x, 0 ≤ φ x) (hF : ∀ x, 0 ≤ F x) (t : ℝ) :
    0 ≤ effectiveExit φ F t :=
  setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ mul_nonneg (hF _) (hφ _)

/-- Effective survival probability `S_φ(t) = 1 - ∫_0^t F(t - s) φ(s) ds` (eq. 520). -/
noncomputable def effectiveSurvival (φ F : ℝ → ℝ) (t : ℝ) : ℝ := 1 - effectiveExit φ F t
theorem effectiveSurvival_def (φ F : ℝ → ℝ) :
    effectiveSurvival φ F = fun t ↦ 1 - effectiveExit φ F t := (rfl)
@[simp] theorem effectiveSurvival_apply (φ F : ℝ → ℝ) (t : ℝ) :
    effectiveSurvival φ F t = 1 - effectiveExit φ F t := (rfl)
theorem effectiveSurvival_of_nonpos (φ F : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    effectiveSurvival φ F t = 1 := by
  rw [effectiveSurvival_apply, effectiveExit_of_nonpos φ F ht, sub_zero]

/-- **Convolution law for Gamma(2, α) emission**: for any probability measure `μ` supported on
`[0, ∞)` and `α > 0`,
`cdf (gammaMeasure 2 α ∗ μ) t = effectiveExit (gammaEmissionPdf α) (cdf μ) t`. -/
theorem cdf_gammaMeasure_two_conv {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) {α : ℝ} (hα : 0 < α) (t : ℝ) :
    cdf (gammaMeasure 2 α ∗ μ) t = effectiveExit (gammaEmissionPdf α) (cdf μ) t := by
  let _ := isProbabilityMeasure_gammaMeasure two_pos hα
  rw [Measure.cdf_conv (gammaMeasure 2 α) μ t, integral_gammaMeasure_eq_integral_Ioi two_pos hα]
  simp only [smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
    rw [← gammaPDFReal_of_nonneg hs.out.le, ← gammaEmissionPdf_eq_gammaPDFReal, mul_comm]]
  have hint_Ioi : IntegrableOn (fun s ↦ cdf μ (t - s) * gammaEmissionPdf α s) (Set.Ioi 0) :=
    ((integrable_gammaMeasure_iff_integrableOn_Ioi two_pos hα (fun s ↦ cdf μ (t - s))).mp
      (Integrable.of_bound ((monotone_cdf μ).measurable.comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable 1 (ae_of_all _ fun s ↦ by
          rw [Real.norm_of_nonneg (cdf_nonneg μ _)]; exact cdf_le_one μ _))).congr_fun
      (fun s hs ↦ by simp only [smul_eq_mul]; rw [← gammaPDFReal_of_nonneg hs.out.le,
        ← gammaEmissionPdf_eq_gammaPDFReal, mul_comm]) measurableSet_Ioi
  rcases le_or_gt t 0 with ht | ht
  · rw [effectiveExit_of_nonpos _ _ ht]
    exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
      rw [Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero μ hμ0
        (sub_neg.mpr (lt_of_le_of_lt ht hs.out)), zero_mul]
  · rw [← Set.Ioc_union_Ioi_eq_Ioi ht.le, setIntegral_union Set.Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hint_Ioi.mono_set Set.Ioc_subset_Ioi_self)
      (hint_Ioi.mono_set (Set.Ioi_subset_Ioi ht.le))]
    have htail : ∫ s in Set.Ioi t, cdf μ (t - s) * gammaEmissionPdf α s = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
        rw [Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero μ hμ0 (sub_neg.mpr hs.out), zero_mul]
    rw [htail, add_zero, effectiveExit_apply]

/-- Effective survival equals `1 - cdf (gammaMeasure 2 α ∗ μ) t`. -/
theorem one_sub_cdf_gammaMeasure_two_conv {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) {α : ℝ} (hα : 0 < α) (t : ℝ) :
    1 - cdf (gammaMeasure 2 α ∗ μ) t = effectiveSurvival (gammaEmissionPdf α) (cdf μ) t := by
  rw [cdf_gammaMeasure_two_conv hμ0 hα t, effectiveSurvival_apply]

/-- Instantiation on the true 1D Brownian first-passage law `levyMeasure 0 (y² / (2 D))`. -/
theorem cdf_gammaMeasure_two_conv_levyMeasure {D y α : ℝ} (hD : 0 < D) (hy : 0 < y)
    (hα : 0 < α) (t : ℝ) :
    cdf (gammaMeasure 2 α ∗ levyMeasure 0 (y ^ 2 / (2 * D))) t =
      ∫ s in Set.Ioc 0 t,
        TauCeti.Real.erfc (y / Real.sqrt (4 * D * (t - s))) * gammaEmissionPdf α s := by
  have hc : 0 < y ^ 2 / (2 * D) := by positivity
  let _ := isProbabilityMeasure_levyMeasure hc 0
  rw [cdf_gammaMeasure_two_conv
      (measure_mono_null Set.Iio_subset_Iic_self (levyMeasure_Iic_self 0 _)) hα t,
    effectiveExit_apply, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  rw [cdf_levyMeasure_eq hc 0 (t - s),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (sub_pos.mpr hs.2))), sub_zero]
  congr 2; rw [div_div, show 2 * D * (2 * (t - s)) = 4 * D * (t - s) by ring,
    Real.sqrt_div (sq_nonneg y), Real.sqrt_sq hy.le]

private lemma isProbabilityMeasure_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {Y : Ω → ℝ} (hY : HasLaw Y ν P) :
    IsProbabilityMeasure P :=
  ⟨by rw [← Set.preimage_univ (f := Y),
    ← Measure.map_apply_of_aemeasurable hY.aemeasurable MeasurableSet.univ,
    hY.map_eq, measure_univ]⟩

private lemma ae_nonneg_fastestArrival_conv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ0 : μ (Set.Iio 0) = 0) {α : ℝ} (hα : 0 < α)
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gammaMeasure 2 α ∗ μ) P) :
    0 ≤ᵐ[P] fun ω ↦ orderStatistic ⟨0, hn⟩ (fun i ↦ X i ω) := by
  let _ := isProbabilityMeasure_gammaMeasure two_pos hα
  let _ := Measure.probabilitymeasure_of_probabilitymeasures_conv (gammaMeasure 2 α) μ
  let _ := isProbabilityMeasure_of_hasLaw (hlaw ⟨0, hn⟩)
  let T₁ : Ω → ℝ := fun ω ↦ orderStatistic ⟨0, hn⟩ (fun i ↦ X i ω)
  have hP_pos : P {ω | 0 < T₁ ω} = 1 := by
    rw [← ENNReal.toReal_eq_one_iff, ← measureReal_def,
      measureReal_lt_fastestArrival_iid hn hindep hlaw 0,
      one_sub_cdf_gammaMeasure_two_conv hμ0 hα 0, effectiveSurvival_of_nonpos _ _ le_rfl, one_pow]
  have hc : P ({ω | 0 < T₁ ω}ᶜ) = 0 := by
    have hnm : NullMeasurableSet {ω | 0 < T₁ ω} P :=
      aestronglyMeasurable_const.nullMeasurableSet_lt
        ((measurable_orderStatistic (α := ℝ) ⟨0, hn⟩).comp_aemeasurable
          (hindep.hasLaw_pi hlaw).aemeasurable).aestronglyMeasurable
    rw [measure_compl₀ hnm (measure_ne_top P _), hP_pos, measure_univ, tsub_self]
  exact (ae_iff.mpr hc : ∀ᵐ ω ∂P, 0 < T₁ ω).mono fun _ h ↦ h.le

/-- **MFAT `lintegral` formula (eq. 524)**: expected value of the fastest arrival among `n ≥ 1`
i.i.d. draws from `gammaMeasure 2 α ∗ μ` equals `∫⁻ t in (0, ∞), effectiveSurvival ... t ^ n`. -/
theorem lintegral_fastestArrival_gammaMeasure_conv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ0 : μ (Set.Iio 0) = 0) {α : ℝ} (hα : 0 < α)
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gammaMeasure 2 α ∗ μ) P) :
    ∫⁻ ω, ENNReal.ofReal (orderStatistic ⟨0, hn⟩ (fun i ↦ X i ω)) ∂P =
      ∫⁻ t in Set.Ioi 0,
        ENNReal.ofReal (effectiveSurvival (gammaEmissionPdf α) (cdf μ) t ^ n) := by
  let _ := isProbabilityMeasure_gammaMeasure two_pos hα
  let _ := Measure.probabilitymeasure_of_probabilitymeasures_conv (gammaMeasure 2 α) μ
  let _ := isProbabilityMeasure_of_hasLaw (hlaw ⟨0, hn⟩)
  rw [lintegral_eq_lintegral_meas_lt P (ae_nonneg_fastestArrival_conv hμ0 hα hn hindep hlaw)
    ((measurable_orderStatistic (α := ℝ) ⟨0, hn⟩).comp_aemeasurable
      (hindep.hasLaw_pi hlaw).aemeasurable)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [← one_sub_cdf_gammaMeasure_two_conv hμ0 hα t,
    ← measureReal_lt_fastestArrival_iid hn hindep hlaw t, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top P _)]

/-- **MFAT Bochner integral formula (eq. 524)**: when `orderStatistic ⟨0, hn⟩` is integrable,
`∫ ω, orderStatistic ⟨0, hn⟩ (fun i ↦ X i ω) ∂P = ∫ t in (0, ∞), effectiveSurvival ... t ^ n`. -/
theorem integral_fastestArrival_gammaMeasure_conv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ0 : μ (Set.Iio 0) = 0) {α : ℝ} (hα : 0 < α)
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gammaMeasure 2 α ∗ μ) P)
    (hint : Integrable (fun ω ↦ orderStatistic ⟨0, hn⟩ (fun i ↦ X i ω)) P) :
    ∫ ω, orderStatistic ⟨0, hn⟩ (fun i ↦ X i ω) ∂P =
      ∫ t in Set.Ioi 0, effectiveSurvival (gammaEmissionPdf α) (cdf μ) t ^ n := by
  let _ := isProbabilityMeasure_gammaMeasure two_pos hα
  let _ := Measure.probabilitymeasure_of_probabilitymeasures_conv (gammaMeasure 2 α) μ
  let _ := isProbabilityMeasure_of_hasLaw (hlaw ⟨0, hn⟩)
  rw [hint.integral_eq_integral_meas_lt (ae_nonneg_fastestArrival_conv hμ0 hα hn hindep hlaw)]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
    rw [measureReal_lt_fastestArrival_iid hn hindep hlaw t,
      one_sub_cdf_gammaMeasure_two_conv hμ0 hα t]

/-! ### 2. Slow Emission Regime (Section 5.2, Eq. 534–591) -/

/-- Exact change-of-variable `s = t * u` in the slow-emission convolution integral
(eq. 535–540). -/
theorem slowEmissionConvolution_eq_intervalIntegral {D y α t : ℝ} (hD : 0 < D) (hy : 0 < y)
    (ht : 0 < t) :
    ∫ s in Set.Ioc 0 t, α ^ 2 * s * shortTimeExit1D D y (t - s) =
      (α ^ 2 * t ^ ((5 : ℝ) / 2) / Real.sqrt (Real.pi * diffusiveTimescale D y)) *
        ∫ u in (0 : ℝ)..1,
          u * Real.sqrt (1 - u) * Real.exp (-diffusiveTimescale D y / (t * (1 - u))) := by
  let τd := diffusiveTimescale D y
  have hτd : 0 < τd := diffusiveTimescale_pos hD hy
  have hsub := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1) (c := t)
    (f := fun s ↦ α ^ 2 * s * shortTimeExit1D D y (t - s))
  simp only [mul_zero, mul_one] at hsub
  rw [← intervalIntegral.integral_of_le ht.le, ← hsub,
    ← intervalIntegral.integral_const_mul (a := (0 : ℝ)) (b := 1) (μ := volume) t]
  change _ = _ * _
  rw [← intervalIntegral.integral_const_mul (a := (0 : ℝ)) (b := 1) (μ := volume)]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne 1] with u hu1 hu_mem
  rw [Set.uIoc_of_le zero_le_one] at hu_mem
  have h1u : 0 < 1 - u := sub_pos.mpr (lt_of_le_of_ne hu_mem.2 hu1)
  rw [shortTimeExit1D_of_pos (by nlinarith : 0 < t - t * u), show t - t * u = t * (1 - u) by ring]
  have hy4D : y = 2 * Real.sqrt (D * τd) := by
    dsimp [τd, diffusiveTimescale]
    rw [show D * (y ^ 2 / (4 * D)) = (y / 2) ^ 2 by field_simp [hD.ne']; norm_num,
      Real.sqrt_sq (by positivity)]; ring
  have hsqrt_eq : Real.sqrt (4 * D * (t * (1 - u))) / (y * Real.sqrt Real.pi) =
      Real.sqrt t * Real.sqrt (1 - u) / Real.sqrt (Real.pi * τd) := by
    rw [show 4 * D * (t * (1 - u)) = (2 ^ 2 * D) * (t * (1 - u)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two,
      Real.sqrt_mul ht.le, hy4D, Real.sqrt_mul hD.le, Real.sqrt_mul Real.pi_pos.le]
    field_simp [hD.ne', hτd.ne', Real.pi_pos.ne']
  rw [hsqrt_eq, show -y ^ 2 / (4 * D * (t * (1 - u))) = -τd / (t * (1 - u)) by
      dsimp [τd, diffusiveTimescale]; field_simp [hD.ne', ht.ne', h1u.ne'],
    show t ^ ((5 : ℝ) / 2) = t ^ 2 * Real.sqrt t by
      rw [show (5 : ℝ) / 2 = (2 : ℝ) + 1 / 2 by norm_num, Real.rpow_add ht,
        Real.rpow_two, Real.sqrt_eq_rpow]]; ring

/-- Exact Beta integral `∫_0^1 u √(1 - u) du = 4 / 15` (eq. 548). -/
theorem integral_mul_sqrt_one_sub : ∫ u in (0 : ℝ)..1, u * Real.sqrt (1 - u) = 4 / 15 := by
  have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun v ↦ (1 - v) * Real.sqrt v) 1
  simp only [sub_zero, sub_self, sub_sub_cancel] at hsub
  rw [hsub, show ∫ v in (0 : ℝ)..1, (1 - v) * Real.sqrt v =
      ∫ v in (0 : ℝ)..1, (v ^ ((1 : ℝ) / 2) - v ^ ((3 : ℝ) / 2)) from
    intervalIntegral.integral_congr fun v hv ↦ by
      have hv0 : 0 ≤ v := (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hv).1
      rw [Real.sqrt_eq_rpow, sub_mul, one_mul, mul_comm v (v ^ ((1 : ℝ) / 2)),
        show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.rpow_add_one' hv0 (by norm_num)],
    intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)),
    integral_rpow (Or.inl (by norm_num)), integral_rpow (Or.inl (by norm_num))]
  norm_num

/-- Slow-emission exit approximation `(4 α² τd² / (15 √π)) (t / τd)^(5/2) exp(-τd / t)`
(eq. 552). -/
noncomputable def slowExitApprox (α τd t : ℝ) : ℝ :=
  if 0 < t then (4 * α ^ 2 * τd ^ 2 / (15 * Real.sqrt Real.pi)) *
    (t / τd) ^ ((5 : ℝ) / 2) * Real.exp (-τd / t) else 0
theorem slowExitApprox_def (α τd : ℝ) : slowExitApprox α τd = fun t ↦
    if 0 < t then (4 * α ^ 2 * τd ^ 2 / (15 * Real.sqrt Real.pi)) *
      (t / τd) ^ ((5 : ℝ) / 2) * Real.exp (-τd / t) else 0 := (rfl)
@[simp] theorem slowExitApprox_apply (α τd t : ℝ) : slowExitApprox α τd t =
    if 0 < t then (4 * α ^ 2 * τd ^ 2 / (15 * Real.sqrt Real.pi)) *
      (t / τd) ^ ((5 : ℝ) / 2) * Real.exp (-τd / t) else 0 := (rfl)
theorem slowExitApprox_of_pos {α τd t : ℝ} (ht : 0 < t) :
    slowExitApprox α τd t = (4 * α ^ 2 * τd ^ 2 / (15 * Real.sqrt Real.pi)) *
      (t / τd) ^ ((5 : ℝ) / 2) * Real.exp (-τd / t) := by
  rw [slowExitApprox_apply, ite_eq_left_iff]; exact fun h ↦ absurd ht h
theorem slowExitApprox_of_nonpos {α τd t : ℝ} (ht : t ≤ 0) : slowExitApprox α τd t = 0 := by
  rw [slowExitApprox_apply, ite_eq_right_iff]; exact fun h ↦ absurd h (not_lt.mpr ht)
theorem slowExitApprox_nonneg {α τd : ℝ} (hτ : 0 ≤ τd) (t : ℝ) :
    0 ≤ slowExitApprox α τd t := by
  rw [slowExitApprox_apply]; split_ifs <;> positivity

/-- Repaired dimensionless slow-emission parameter `4 n α² τd² / (15 √π)` (eq. 560). -/
noncomputable def slowEmissionParam (n : ℕ) (α τd : ℝ) : ℝ :=
  4 * (n : ℝ) * α ^ 2 * τd ^ 2 / (15 * Real.sqrt Real.pi)
theorem slowEmissionParam_def (n : ℕ) (α τd : ℝ) :
    slowEmissionParam n α τd = 4 * (n : ℝ) * α ^ 2 * τd ^ 2 / (15 * Real.sqrt Real.pi) := (rfl)
@[simp] theorem slowEmissionParam_apply (n : ℕ) (α τd : ℝ) :
    slowEmissionParam n α τd = 4 * (n : ℝ) * α ^ 2 * τd ^ 2 / (15 * Real.sqrt Real.pi) := (rfl)
theorem slowEmissionParam_pos {n : ℕ} (hn : 0 < n) {α τd : ℝ} (hα : 0 < α) (hτ : 0 < τd) :
    0 < slowEmissionParam n α τd := by rw [slowEmissionParam_apply]; positivity

/-- Exact scaling `t = τd v / A^(2/5)` in the slow-emission MFAT integral (eq. 556, 568). -/
theorem integral_exp_neg_mul_slowExitApprox_eq {n : ℕ} (hn : 0 < n) {α τd : ℝ}
    (hα : 0 < α) (hτ : 0 < τd) :
    ∫ t in Set.Ioi 0, Real.exp (-((n : ℝ) * slowExitApprox α τd t)) =
      (τd / slowEmissionParam n α τd ^ ((2 : ℝ) / 5)) *
        ∫ v in Set.Ioi 0, Real.exp (-(v ^ ((5 : ℝ) / 2) *
          Real.exp (-(slowEmissionParam n α τd ^ ((2 : ℝ) / 5) / v)))) := by
  let A := slowEmissionParam n α τd
  have hA : 0 < A := slowEmissionParam_pos hn hα hτ
  let c := τd / A ^ ((2 : ℝ) / 5)
  have hc : 0 < c := by positivity
  have hscale := MeasureTheory.integral_comp_mul_left_Ioi'
    (fun t ↦ Real.exp (-((n : ℝ) * slowExitApprox α τd t))) 0 hc
  rw [mul_zero] at hscale; rw [← hscale, smul_eq_mul]; congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
  have hv_pos : 0 < v := hv.out
  rw [slowExitApprox_of_pos (mul_pos hc hv_pos),
    show c * v / τd = v / A ^ ((2 : ℝ) / 5) by dsimp [c]; field_simp [hτ.ne'],
    Real.div_rpow hv_pos.le (by positivity), ← Real.rpow_mul hA.le,
    show (2 : ℝ) / 5 * (5 / 2) = 1 by norm_num, Real.rpow_one,
    show -τd / (c * v) = -(A ^ ((2 : ℝ) / 5) / v) by dsimp [c]; field_simp [hτ.ne', hv_pos.ne']]
  congr 1; dsimp [A, slowEmissionParam]; field_simp [Real.pi_pos.ne', hA.ne']

/-- Euler Gamma evaluation `∫_0^∞ exp(-v^(5/2)) dv = (2 / 5) Γ(2 / 5)` (eq. 572). -/
theorem integral_exp_neg_rpow_five_halves :
    ∫ v in Set.Ioi 0, Real.exp (-(v ^ ((5 : ℝ) / 2))) = (2 / 5 : ℝ) * Real.Gamma (2 / 5) := by
  simpa using integral_rpow_mul_exp_neg_rpow (p := (5 : ℝ) / 2) (q := (0 : ℝ))
    (by norm_num) (by norm_num)

private lemma exp_neg_mul_rpow_exp_div_le {c d v : ℝ} (hc : 0 ≤ c) (hd : d ≤ 1) (hv : 1 ≤ v) :
    Real.exp (-(c * v ^ ((5 : ℝ) / 2) * Real.exp (-d / v))) ≤
      Real.exp (-(c * Real.exp (-1) * v)) := by
  have hv0 : 0 < v := zero_lt_one.trans_le hv
  have hinv : Real.exp (-1) ≤ Real.exp (-d / v) := Real.exp_le_exp.mpr
    (by rw [neg_div, neg_le_neg_iff]; exact (div_le_one hv0).mpr (hd.trans hv))
  have hrpow : v ≤ v ^ ((5 : ℝ) / 2) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hv (by norm_num : (1 : ℝ) ≤ 5 / 2)
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  calc c * Real.exp (-1) * v ≤ c * Real.exp (-1) * v ^ ((5 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hrpow (mul_nonneg hc (Real.exp_pos _).le)
    _ ≤ c * v ^ ((5 : ℝ) / 2) * Real.exp (-d / v) := by
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_left hinv (mul_nonneg hc (Real.rpow_nonneg hv0.le _))

private lemma integrableOn_exp_neg_mul_rpow_exp_div {c d : ℝ} (hc : 0 < c) (hd : d ≤ 1) :
    IntegrableOn (fun v : ℝ ↦ Real.exp (-(c * v ^ ((5 : ℝ) / 2) * Real.exp (-d / v))))
      (Set.Ioi 0) := by
  have hm : Measurable (fun v : ℝ ↦ Real.exp (-(c * v ^ ((5 : ℝ) / 2) * Real.exp (-d / v)))) :=
    ((measurable_const.mul (measurable_id.pow_const _)).mul
      ((measurable_const.div measurable_id).exp)).neg.exp
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
  refine ⟨(integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
    hm.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ ?_),
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (mul_pos hc (Real.exp_pos (-1)))) 1).mono'
      hm.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ ?_)⟩
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg (mul_nonneg hc.le (Real.rpow_nonneg hv.1.le _)) (Real.exp_pos _).le))
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul]
    exact exp_neg_mul_rpow_exp_div_le hc.le hd hv.out.le

/-- Dominated convergence limit as `A → 0⁺` in the slow-emission scaled MFAT integral
(eq. 571). -/
theorem tendsto_integral_slowEmissionScaled_nhdsGT_zero :
    Tendsto (fun A : ℝ ↦ ∫ v in Set.Ioi 0,
        Real.exp (-(v ^ ((5 : ℝ) / 2) * Real.exp (-(A ^ ((2 : ℝ) / 5) / v)))))
      (𝓝[>] 0) (𝓝 ((2 / 5 : ℝ) * Real.Gamma (2 / 5))) := by
  rw [← integral_exp_neg_rpow_five_halves]
  let bound : ℝ → ℝ := fun v ↦ if v ≤ 1 then 1 else Real.exp (-(Real.exp (-1) * v))
  have hbound_int : IntegrableOn bound (Set.Ioi 0) volume := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
    exact ⟨(integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).congr_fun
      (fun v hv ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hv.2 h).symm) measurableSet_Ioc,
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (Real.exp_pos _)) 1).congr_fun
        (fun v hv ↦ by dsimp [bound]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h
          (not_le.mpr hv.out), neg_mul]) measurableSet_Ioi⟩
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · filter_upwards [self_mem_nhdsWithin] with A _
    exact ((measurable_id.pow_const _).mul
      ((measurable_const.div measurable_id).neg.exp)).neg.exp.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with A hA0 hA1
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv0 : 0 < v := hv.out
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; dsimp [bound]
    split_ifs with hv1
    · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    · have hle := exp_neg_mul_rpow_exp_div_le (c := 1) (d := A ^ ((2 : ℝ) / 5))
        zero_le_one (Real.rpow_le_one (Set.mem_Ioi.mp hA0).le (Set.mem_Iio.mp hA1).le
          (by norm_num)) (lt_of_not_ge hv1).le
      simpa only [one_mul, neg_div] using hle
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
    have hA25 : Tendsto (fun A : ℝ ↦ A ^ ((2 : ℝ) / 5)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 5)).tendsto
        0).mono_left nhdsWithin_le_nhds
    exact (Real.continuous_exp.tendsto _).comp (by
      simpa [Function.comp_def] using (((Real.continuous_exp.tendsto (-(0 / v))).comp
        (hA25.div_const v).neg).const_mul (v ^ ((5 : ℝ) / 2))).neg)

/-- Simplification of the slow-emission asymptotic MFAT to original parameters (eq. 580). -/
theorem slowEmissionAsympMfat_eq_original {n : ℕ} (hn : 0 < n) {D y α : ℝ}
    (hD : 0 < D) (hy : 0 < y) (hα : 0 < α) :
    (2 * diffusiveTimescale D y /
        (5 * slowEmissionParam n α (diffusiveTimescale D y) ^ ((2 : ℝ) / 5))) *
        Real.Gamma (2 / 5) =
      (9 * Real.pi / 250) ^ ((1 : ℝ) / 5) *
        (y ^ ((2 : ℝ) / 5) /
          (D ^ ((1 : ℝ) / 5) * α ^ ((4 : ℝ) / 5) * (n : ℝ) ^ ((2 : ℝ) / 5))) *
        Real.Gamma (2 / 5) := by
  congr 1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hτ : 0 < diffusiveTimescale D y := diffusiveTimescale_pos hD hy
  have hA : 0 < slowEmissionParam n α (diffusiveTimescale D y) := slowEmissionParam_pos hn hα hτ
  refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 5 ≠ 0)).mp ?_
  have rp5 {x p : ℝ} (hx : 0 ≤ x) : (x ^ p) ^ (5 : ℕ) = x ^ (p * 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  simp only [div_pow, mul_pow, rp5 hA.le, rp5 (by positivity : 0 ≤ 9 * Real.pi / 250),
    rp5 hy.le, rp5 hD.le, rp5 hα.le, rp5 hn_pos.le, show ((2 : ℝ) / 5) * 5 = 2 by norm_num,
    show ((1 : ℝ) / 5) * 5 = 1 by norm_num, show ((4 : ℝ) / 5) * 5 = 4 by norm_num,
    Real.rpow_one, Real.rpow_two, show ∀ x : ℝ, x ^ (4 : ℝ) = x ^ (4 : ℕ) from
      fun x ↦ by rw [← Real.rpow_natCast]; norm_num]
  rw [slowEmissionParam_apply, diffusiveTimescale_apply]
  simp only [div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
  field_simp [hD.ne', hn_pos.ne', hα.ne', hy.ne', Real.pi_pos.ne']; ring

/-- Slow-emission regime characterization `ᾱ = (4 / (15 √π)) (α τd √n)²` (eq. 586–591). -/
theorem slowEmissionParam_eq_mul_sq (n : ℕ) (α τd : ℝ) :
    slowEmissionParam n α τd =
      (4 / (15 * Real.sqrt Real.pi)) * (α * τd * Real.sqrt (n : ℝ)) ^ 2 := by
  rw [slowEmissionParam_apply, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring

/-- When `α * τd * √n → 0`, `slowEmissionParam n α τd → 0`. -/
theorem tendsto_slowEmissionParam_zero {ι : Type*} {l : Filter ι} {n : ι → ℕ} {α τd : ι → ℝ}
    (h : Tendsto (fun i ↦ α i * τd i * Real.sqrt (n i : ℝ)) l (𝓝 0)) :
    Tendsto (fun i ↦ slowEmissionParam (n i) (α i) (τd i)) l (𝓝 0) := by
  simp_rw [slowEmissionParam_eq_mul_sq]
  simpa using (h.pow 2).const_mul (4 / (15 * Real.sqrt Real.pi))

/-- As `A → 0⁺`, the ratio of the slow-emission asymptotic MFAT to `τd` diverges to `∞`. -/
theorem tendsto_slowEmissionAsympRatio_atTop :
    Tendsto (fun A : ℝ ↦ ((2 : ℝ) / (5 * A ^ ((2 : ℝ) / 5))) * Real.Gamma (2 / 5))
      (𝓝[>] 0) atTop := by
  have hA : Tendsto (fun A : ℝ ↦ A ^ ((2 : ℝ) / 5)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using ((Real.continuous_rpow_const
      (by norm_num : (0 : ℝ) ≤ 2 / 5)).tendsto 0).mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with A (hA : 0 < A) using Real.rpow_pos_of_pos hA _⟩
  refine ((tendsto_inv_nhdsGT_zero.comp hA).const_mul_atTop
    (by positivity : 0 < ((2 : ℝ) / 5) * Real.Gamma (2 / 5))).congr fun A ↦ ?_
  simp only [Function.comp_apply]; ring

/-- **Combined slow-emission MFAT asymptotic equivalence (eq. 580)**: whenever `0 < n i`,
`0 < α i`, and `α i * diffusiveTimescale D y * √(n i) → 0`, the ratio of the slow-emission
MFAT integral to the closed-form asymptotic formula `(9 π / 250)^(1/5) (y^(2/5) /
(D^(1/5) α_i^(4/5) n_i^(2/5))) Γ(2/5)` converges to `1`. -/
theorem tendsto_integral_exp_neg_mul_slowExitApprox_div_asymp {ι : Type*} {l : Filter ι}
    {n : ι → ℕ} {α : ι → ℝ} {D y : ℝ} (hD : 0 < D) (hy : 0 < y)
    (hn : ∀ᶠ i in l, 0 < n i) (hα : ∀ᶠ i in l, 0 < α i)
    (hreg : Tendsto (fun i ↦ α i * diffusiveTimescale D y * Real.sqrt (n i : ℝ)) l (𝓝 0)) :
    Tendsto (fun i ↦ (∫ t in Set.Ioi 0,
        Real.exp (-((n i : ℝ) * slowExitApprox (α i) (diffusiveTimescale D y) t))) /
      ((9 * Real.pi / 250) ^ ((1 : ℝ) / 5) *
        (y ^ ((2 : ℝ) / 5) /
          (D ^ ((1 : ℝ) / 5) * (α i) ^ ((4 : ℝ) / 5) * (n i : ℝ) ^ ((2 : ℝ) / 5))) *
        Real.Gamma (2 / 5))) l (𝓝 1) := by
  let τd := diffusiveTimescale D y
  have hτ : 0 < τd := diffusiveTimescale_pos hD hy
  let A : ι → ℝ := fun i ↦ slowEmissionParam (n i) (α i) τd
  have hA_within : Tendsto A l (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_slowEmissionParam_zero hreg,
      (hn.and hα).mono fun _ ⟨hni, hαi⟩ ↦ slowEmissionParam_pos hni hαi hτ⟩
  have hG_ne : (2 / 5 : ℝ) * Real.Gamma (2 / 5) ≠ 0 := by positivity
  have hlim := ((tendsto_integral_slowEmissionScaled_nhdsGT_zero.comp hA_within).div_const
    ((2 / 5 : ℝ) * Real.Gamma (2 / 5)))
  rw [div_self hG_ne] at hlim
  refine hlim.congr' ((hn.and hα).mono fun i ⟨hni, hαi⟩ ↦ ?_)
  have hAi : 0 < A i := slowEmissionParam_pos hni hαi hτ
  have hfac_ne : τd / A i ^ ((2 : ℝ) / 5) ≠ 0 := by positivity
  dsimp only [Function.comp_apply]
  rw [integral_exp_neg_mul_slowExitApprox_eq hni hαi hτ, ← slowEmissionAsympMfat_eq_original hni hD
    hy hαi, show (2 * τd / (5 * slowEmissionParam (n i) (α i) τd ^ ((2 : ℝ) / 5))) *
      Real.Gamma (2 / 5) = (τd / A i ^ ((2 : ℝ) / 5)) * ((2 / 5 : ℝ) * Real.Gamma (2 / 5)) by
        dsimp [A, τd]; ring,
    mul_div_mul_left _ _ hfac_ne]

/-! ### 3. Fast & Intermediate Emission Regimes (Section 5.3, Eq. 612–708) -/

/-- Zeroth moment of `gammaEmissionPdf α` on `(0, ∞)` (eq. 630). -/
theorem integral_gammaEmissionPdf_Ioi {α : ℝ} (hα : 0 < α) :
    ∫ s in Set.Ioi 0, α ^ 2 * s * Real.exp (-α * s) = 1 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := α) two_pos hα
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.Gamma_two, mul_one,
    one_div, Real.inv_rpow hα.le, Real.rpow_two] at h
  rw [← (by rw [h]; field_simp [hα.ne'] :
      α ^ 2 * ∫ s in Set.Ioi 0, s * Real.exp (-(α * s)) = 1), ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by rw [neg_mul, mul_assoc]

/-- First moment `∫_0^∞ α² s² exp(-α s) ds = 2 / α` (eq. 630). -/
theorem integral_mul_gammaEmissionPdf_Ioi {α : ℝ} (hα : 0 < α) :
    ∫ s in Set.Ioi 0, α ^ 2 * s ^ 2 * Real.exp (-α * s) = 2 / α := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (r := α) (by norm_num) hα
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 2]
    norm_num [Nat.factorial]
  simp only [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, hG3,
    one_div, Real.inv_rpow hα.le] at h
  rw [← (by rw [h]; field_simp [hα.ne']; norm_num :
      α ^ 2 * ∫ s in Set.Ioi 0, s ^ 2 * Real.exp (-(α * s)) = 2 / α), ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by rw [neg_mul, mul_assoc]

/-- Fast-emission derivative expansion `f(t) - (2 / α) f'(t)` of `shortTimeExit1D`
(eq. 632–634). -/
theorem shortTimeExit1D_sub_fast_correction {D y α t : ℝ} (hD : 0 < D) (ht : 0 < t)
    (hα : α ≠ 0) :
    shortTimeExit1D D y t - (2 / α) * deriv (shortTimeExit1D D y) t =
      shortTimeExit1D D y t * (1 - 2 * diffusiveTimescale D y / (α * t ^ 2) - 1 / (α * t)) := by
  rw [(hasDerivAt_shortTimeExit1D hD ht).deriv, diffusiveTimescale_apply]
  field_simp [hD.ne', ht.ne', hα]; ring

/-- First-order threshold linearization for fast-emission MFAT perturbation (eq. 664–666). -/
theorem fastThresholdLinearization {α τbar τd X : ℝ} (hα : α ≠ 0) (hτbar : τbar ≠ 0)
    (hτd : τd ≠ 0) :
    1 + X * (τd / τbar) = 1 + 2 * τd / (α * τbar ^ 2) ↔ X = 2 / (α * τbar) :=
  ⟨fun h ↦ by
    rw [eq_div_of_mul_eq (div_ne_zero hτd hτbar) (add_left_cancel h)]
    field_simp [hα, hτbar, hτd],
   fun h ↦ by rw [h]; field_simp [hα, hτbar, hτd]⟩

/-- Corrected fast-emission MFAT `τbar (1 + 2 / (α τbar)) = τbar + 2 / α` (eq. 670). -/
theorem fastMfat_firstOrder_eq {α τbar : ℝ} (hα : α ≠ 0) (hτbar : τbar ≠ 0) :
    τbar * (1 + 2 / (α * τbar)) = τbar + 2 / α := by field_simp [hα, hτbar]

/-- Fast-emission regime condition substitution `τbar = τd / log n` (eq. 674–678). -/
theorem fastRegimeParameter_subst {α τd : ℝ} {n : ℕ} (hα : α ≠ 0) (hτd : τd ≠ 0)
    (hn : Real.log (n : ℝ) ≠ 0) :
    2 * τd / (α * (τd / Real.log (n : ℝ)) ^ 2) = 2 * (Real.log (n : ℝ)) ^ 2 / (α * τd) := by
  field_simp [hα, hτd, hn]

/-- Exact Lambert `W₀` inversion in the intermediate emission regime (eq. 695–703). -/
theorem slowExitApprox_eq_log_two_div_iff {α τd t : ℝ} {n : ℕ} (hα : 0 < α) (hτ : 0 < τd)
    (ht : 0 < t) (hn : 0 < n) :
    slowExitApprox α τd t = Real.log 2 / (n : ℝ) ↔
      t = (2 * τd) / (5 * Real.lambertW (2 / 5 *
        (4 * (n : ℝ) * α ^ 2 * τd ^ 2 /
          (15 * Real.sqrt Real.pi * Real.log 2)) ^ ((2 : ℝ) / 5))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C := 4 * (n : ℝ) * α ^ 2 * τd ^ 2 / (15 * Real.sqrt Real.pi * Real.log 2)
  have hC : 0 < C := by positivity
  let arg := 2 / 5 * C ^ ((2 : ℝ) / 5)
  have harg : 0 < arg := by positivity
  have hw_pos : 0 < Real.lambertW arg := Real.lambertW_pos harg
  let z := 2 * τd / (5 * t)
  have hz : 0 < z := by positivity
  have hC_eq : slowExitApprox α τd t / (Real.log 2 / (n : ℝ)) =
      C * (t / τd) ^ ((5 : ℝ) / 2) * Real.exp (-τd / t) := by
    rw [slowExitApprox_of_pos ht]; dsimp [C]; field_simp [hlog2.ne', hn_pos.ne', Real.pi_pos.ne']
  have hpow25 : ((t / τd) ^ ((5 : ℝ) / 2) * Real.exp (-τd / t))⁻¹ =
      (5 / 2 * z) ^ ((5 : ℝ) / 2) * Real.exp (5 / 2 * z) := by
    have hz_eq : τd / t = 5 / 2 * z := by dsimp [z]; ring
    rw [mul_inv, ← Real.inv_rpow (by positivity), inv_div, neg_div, Real.exp_neg, inv_inv, hz_eq]
  have hiff1 : slowExitApprox α τd t = Real.log 2 / (n : ℝ) ↔ z * Real.exp z = arg := by
    rw [← div_eq_one_iff_eq (div_pos hlog2 hn_pos).ne', hC_eq, mul_assoc C,
      show C * ((t / τd) ^ ((5 : ℝ) / 2) * Real.exp (-τd / t)) = 1 ↔
        ((t / τd) ^ ((5 : ℝ) / 2) * Real.exp (-τd / t))⁻¹ = C from
        ⟨fun h ↦ inv_eq_of_mul_eq_one_right (mul_comm C _ ▸ h),
          fun h ↦ by rw [← h, inv_mul_cancel₀ (by positivity)]⟩,
      hpow25,
      ← Real.rpow_left_inj (by positivity) (by positivity) (by norm_num : (2 : ℝ) / 5 ≠ 0),
      Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.rpow_mul (by positivity),
      show (5 : ℝ) / 2 * (2 / 5) = 1 by norm_num, Real.rpow_one, ← Real.exp_mul,
      show (5 : ℝ) / 2 * z * (2 / 5) = z by ring]
    dsimp [arg]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have ht_iff : Real.lambertW arg = z ↔ t = 2 * τd / (5 * Real.lambertW arg) :=
    ⟨fun h ↦ by dsimp [z] at h; rw [h]; field_simp [ht.ne'],
     fun h ↦ by dsimp [z]; rw [h]; field_simp [hw_pos.ne']⟩
  exact hiff1.trans ((Real.lambertW_eq_iff (by linarith [Real.exp_pos (-1), harg])
    (by linarith)).symm.trans ht_iff)

/-- Original-variable form of the intermediate-regime Lambert `W₀` estimate (eq. 707). -/
theorem intermediateMfat_eq_original {D y α : ℝ} {n : ℕ} (hD : D ≠ 0) :
    (2 * diffusiveTimescale D y) / (5 * Real.lambertW (2 / 5 *
        (4 * (n : ℝ) * α ^ 2 * diffusiveTimescale D y ^ 2 /
          (15 * Real.sqrt Real.pi * Real.log 2)) ^ ((2 : ℝ) / 5))) =
      (y ^ 2 / (10 * D)) / Real.lambertW (2 / 5 *
        ((n : ℝ) * α ^ 2 * y ^ 4 /
          (60 * D ^ 2 * Real.sqrt Real.pi * Real.log 2)) ^ ((2 : ℝ) / 5)) := by
  rw [diffusiveTimescale_apply, show 4 * (n : ℝ) * α ^ 2 * (y ^ 2 / (4 * D)) ^ 2 /
      (15 * Real.sqrt Real.pi * Real.log 2) = (n : ℝ) * α ^ 2 * y ^ 4 /
      (60 * D ^ 2 * Real.sqrt Real.pi * Real.log 2) by field_simp [hD]; ring]
  field_simp [hD]; ring

/-! ### 4. Repaired Algorithm 3 & Compiled Source-Errata Counterexamples -/

/-- Continuity of `effectiveExit (gammaEmissionPdf α) (cdf μ)` for any probability measure `μ`
supported on `[0, ∞)` and `α > 0`. -/
theorem continuous_effectiveExit_gammaEmissionPdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) {α : ℝ} (hα : 0 < α) :
    Continuous (effectiveExit (gammaEmissionPdf α) (cdf μ)) := by
  let _ := isProbabilityMeasure_gammaMeasure two_pos hα
  rw [show effectiveExit (gammaEmissionPdf α) (cdf μ) = cdf (gammaMeasure 2 α ∗ μ) from
    funext fun t ↦ (cdf_gammaMeasure_two_conv hμ0 hα t).symm, Measure.conv_comm]
  have hac : μ ∗ gammaMeasure 2 α ≪ volume :=
    Measure.conv_absolutelyContinuous (withDensity_absolutelyContinuous _ _)
  let _ : NullSingletonClass (μ ∗ gammaMeasure 2 α) := ⟨fun x ↦ hac (measure_singleton x)⟩
  exact Measure.continuous_cdf_of_noAtoms _

/-- Limit `effectiveExit (gammaEmissionPdf α) (cdf μ) t → 1` as `t → ∞`. -/
theorem tendsto_effectiveExit_gammaEmissionPdf_atTop {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) {α : ℝ} (hα : 0 < α) :
    Tendsto (effectiveExit (gammaEmissionPdf α) (cdf μ)) atTop (𝓝 1) := by
  let _ := isProbabilityMeasure_gammaMeasure two_pos hα
  rw [show effectiveExit (gammaEmissionPdf α) (cdf μ) = cdf (gammaMeasure 2 α ∗ μ) from
    funext fun t ↦ (cdf_gammaMeasure_two_conv hμ0 hα t).symm]
  exact tendsto_cdf_atTop _

private lemma measurable_gammaEmissionPdf (α : ℝ) : Measurable (gammaEmissionPdf α) := by
  rw [gammaEmissionPdf_def]; exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

/-- Strict monotonicity of `effectiveExit (gammaEmissionPdf α) (cdf μ)` on `[0, ∞)` when
`cdf μ` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_effectiveExit_gammaEmissionPdf {μ : Measure ℝ}
    (hμ_mono : StrictMonoOn (cdf μ) (Set.Ici 0)) {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (effectiveExit (gammaEmissionPdf α) (cdf μ)) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ _ hlt
  have hint (t : ℝ) : IntegrableOn (fun s ↦ cdf μ (t - s) * gammaEmissionPdf α s)
      (Set.Ioc 0 t) := by
    refine ((integrable_gammaPDFReal (a := 2) (r := α) two_pos hα).congr
      (ae_of_all _ fun s ↦ (gammaEmissionPdf_eq_gammaPDFReal α s).symm)).integrableOn.mono'
      (((monotone_cdf μ).measurable.comp (measurable_const.sub measurable_id)).mul
        (measurable_gammaEmissionPdf α) |>.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
    rw [Real.norm_of_nonneg (mul_nonneg (cdf_nonneg μ _) (gammaEmissionPdf_nonneg α s))]
    exact mul_le_of_le_one_left (gammaEmissionPdf_nonneg α s) (cdf_le_one μ _)
  rw [effectiveExit_apply, effectiveExit_apply]
  rcases eq_or_lt_of_le ht₁.out with rfl | ht₁_pos
  · rw [Set.Ioc_self, setIntegral_empty,
      MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
        (ae_of_all _ fun s ↦ mul_nonneg (cdf_nonneg μ _) (gammaEmissionPdf_nonneg α s)) (hint t₂)]
    refine lt_of_lt_of_le
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt))
      (measure_mono fun s hs ↦ ?_)
    have hF : 0 < cdf μ (t₂ - s) :=
      lt_of_le_of_lt (cdf_nonneg μ 0) (hμ_mono le_rfl (sub_pos.mpr hs.2).le (sub_pos.mpr hs.2))
    have hφ : 0 < gammaEmissionPdf α s := by
      rw [gammaEmissionPdf_of_nonneg hs.1.le]
      exact mul_pos (mul_pos (sq_pos_of_pos hα) hs.1) (Real.exp_pos _)
    exact ⟨(mul_pos hF hφ).ne', ⟨hs.1, hs.2.le⟩⟩
  · rw [(Set.Ioc_union_Ioc_eq_Ioc ht₁_pos.le hlt.le).symm,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        ((hint t₂).mono_set (Set.Ioc_subset_Ioc_right hlt.le))
        ((hint t₂).mono_set (Set.Ioc_subset_Ioc_left ht₁_pos.le))]
    have hdiff_pos : 0 < ∫ s in Set.Ioc 0 t₁,
        (cdf μ (t₂ - s) * gammaEmissionPdf α s - cdf μ (t₁ - s) * gammaEmissionPdf α s) := by
      rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ sub_nonneg.mpr
          (mul_le_mul_of_nonneg_right (monotone_cdf μ (sub_le_sub_right hlt.le s))
            (gammaEmissionPdf_nonneg α s)))
        ((hint t₂).mono_set (Set.Ioc_subset_Ioc_right hlt.le) |>.sub (hint t₁))]
      refine lt_of_lt_of_le
        (by rw [Real.volume_Ioo, sub_zero]; exact ENNReal.ofReal_pos.mpr ht₁_pos)
        (measure_mono fun s hs ↦ ?_)
      have h1 : 0 ≤ t₁ - s := sub_nonneg.mpr hs.2.le
      have hF : cdf μ (t₁ - s) < cdf μ (t₂ - s) :=
        hμ_mono h1 (h1.trans (sub_lt_sub_right hlt s).le) (sub_lt_sub_right hlt s)
      have hφ : 0 < gammaEmissionPdf α s := by
        rw [gammaEmissionPdf_of_nonneg hs.1.le]
        exact mul_pos (mul_pos (sq_pos_of_pos hα) hs.1) (Real.exp_pos _)
      exact ⟨sub_ne_zero.mpr (mul_lt_mul_of_pos_right hF hφ).ne', ⟨hs.1, hs.2.le⟩⟩
    rw [integral_sub ((hint t₂).mono_set (Set.Ioc_subset_Ioc_right hlt.le)) (hint t₁),
      sub_pos] at hdiff_pos
    linarith [setIntegral_nonneg (μ := volume) (s := Set.Ioc t₁ t₂) measurableSet_Ioc
      fun s _ ↦ mul_nonneg (cdf_nonneg μ (t₂ - s)) (gammaEmissionPdf_nonneg α s)]

/-- `cdf (levyMeasure 0 c)` is strictly increasing on `[0, ∞)` when `0 < c`. -/
theorem strictMonoOn_cdf_levyMeasure {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (cdf (levyMeasure 0 c)) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ _ hlt
  rcases eq_or_lt_of_le ht₁.out with rfl | ht₁_pos
  · rw [cdf_levyMeasure_eq hc 0 0, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
      cdf_levyMeasure_eq hc 0 t₂, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hlt))]
    exact TauCeti.Real.erfc_pos _
  · have ht₂_pos : 0 < t₂ := ht₁_pos.trans hlt
    rw [cdf_levyMeasure_eq hc 0 t₁, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht₁_pos)),
      cdf_levyMeasure_eq hc 0 t₂, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht₂_pos)),
      sub_zero]
    exact TauCeti.Real.strictAnti_erfc (Real.sqrt_lt_sqrt (by positivity)
      (div_lt_div_of_pos_left hc (mul_pos two_pos ht₁_pos) (by linarith)))

/-- **Repaired Algorithm 3**: for `0 < k ≤ n`, `u j ∈ (0, 1)`, and `recursiveExitLevel n u k < 1`,
there exists a unique `t > 0` solving `effectiveExit (gammaEmissionPdf α) (cdf μ) t =
recursiveExitLevel n u k`. -/
theorem existsUnique_effectiveExit_eq_recursiveExitLevel {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) (hμ_mono : StrictMonoOn (cdf μ) (Set.Ici 0))
    {α : ℝ} (hα : 0 < α) {n k : ℕ} (hk0 : 0 < k) (hkn : k ≤ n) {u : ℕ → ℝ}
    (hu : ∀ j < k, u j ∈ Set.Ioo (0 : ℝ) 1) (hlt : recursiveExitLevel n u k < 1) :
    ∃! t : ℝ, 0 < t ∧
      effectiveExit (gammaEmissionPdf α) (cdf μ) t = recursiveExitLevel n u k := by
  have hf0 : effectiveExit (gammaEmissionPdf α) (cdf μ) 0 = 0 :=
    effectiveExit_of_nonpos _ _ le_rfl
  have hval_pos : 0 < recursiveExitLevel n u k := recursiveExitLevel_pos hk0 hkn hu
  obtain ⟨t, ht0, hft⟩ := isPreconnected_Ici.intermediate_value_Ico (Set.mem_Ici.mpr le_rfl)
    (Filter.le_principal_iff.mpr (Filter.eventually_ge_atTop (0 : ℝ)))
    (continuous_effectiveExit_gammaEmissionPdf hμ0 hα).continuousOn
    (tendsto_effectiveExit_gammaEmissionPdf_atTop hμ0 hα)
    (by rw [hf0]; exact ⟨hval_pos.le, hlt⟩)
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 fun h0 ↦ by
    rw [← h0, hf0] at hft; exact hval_pos.ne' hft.symm
  exact ⟨t, ⟨ht_pos, hft⟩, fun t' ⟨ht'_pos, hft'⟩ ↦
    (strictMonoOn_effectiveExit_gammaEmissionPdf hμ_mono hα).injOn
      (Set.mem_Ici.mpr ht'_pos.le) (Set.mem_Ici.mpr ht_pos.le) (hft'.trans hft.symm)⟩

/-- One-step strict monotonicity of the sequential arrival times generated by Algorithm 3. -/
theorem strictMono_effectiveExit_recursiveExitLevel_step {μ : Measure ℝ}
    (hμ_mono : StrictMonoOn (cdf μ) (Set.Ici 0)) {α : ℝ} (hα : 0 < α)
    {n k : ℕ} (hk : k < n) {u : ℕ → ℝ} (huk : u k ∈ Set.Ioo (0 : ℝ) 1)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (heq₁ : effectiveExit (gammaEmissionPdf α) (cdf μ) t₁ = recursiveExitLevel n u k)
    (heq₂ : effectiveExit (gammaEmissionPdf α) (cdf μ) t₂ = recursiveExitLevel n u (k + 1)) :
    t₁ < t₂ := by
  by_contra! hle
  have hmono := (strictMonoOn_effectiveExit_gammaEmissionPdf hμ_mono hα).monotoneOn ht₂ ht₁ hle
  rw [heq₁, heq₂] at hmono; exact (recursiveExitLevel_lt_succ hk huk).not_ge hmono

/-- **Source Erratum 1 (eq. 560, 564, 568, 576)**: eq. (560) defines `ᾱ = 4 n α² τd² / (15 √π)`,
while eq. (564) writes `ᾱ²` inside the exponent instead of `ᾱ`, giving a strictly larger integral
and an incompatible power of `ᾱ` at `n = 1, α = 1, τd = 1` (since `0 < ᾱ < 1`). -/
theorem erratum_eq_560_564_counterexample :
    let αbar := slowEmissionParam 1 1 1
    0 < αbar ∧ αbar < 1 ∧
      (∫ t in Set.Ioi 0, Real.exp (-((1 : ℕ) * slowExitApprox 1 1 t))) <
        1 * ∫ u in Set.Ioi 0, Real.exp (-(αbar ^ 2 * u ^ ((5 : ℝ) / 2) * Real.exp (-1 / u))) ∧
      (2 * 1 / (5 * αbar ^ ((2 : ℝ) / 5))) * Real.Gamma (2 / 5) ≠
        (2 * 1 / (5 * αbar ^ ((4 : ℝ) / 5))) * Real.Gamma (2 / 5) := by
  intro αbar
  have hpos : 0 < αbar := slowEmissionParam_pos one_pos one_pos one_pos
  have hlt1 : αbar < 1 := by
    rw [show αbar = 4 / (15 * Real.sqrt Real.pi) by dsimp [αbar, slowEmissionParam]; norm_num,
      div_lt_one (by positivity)]
    linarith [(Real.lt_sqrt zero_le_one).mpr
      (by linarith [Real.two_le_pi] : (1 : ℝ) ^ 2 < Real.pi)]
  have hint_lt : (∫ t in Set.Ioi 0, Real.exp (-((1 : ℕ) * slowExitApprox 1 1 t))) <
      1 * ∫ u in Set.Ioi 0, Real.exp (-(αbar ^ 2 * u ^ ((5 : ℝ) / 2) * Real.exp (-1 / u))) := by
    rw [one_mul, show (∫ t in Set.Ioi 0, Real.exp (-((1 : ℕ) * slowExitApprox 1 1 t))) =
        ∫ u in Set.Ioi 0, Real.exp (-(αbar * u ^ ((5 : ℝ) / 2) * Real.exp (-1 / u))) from
      setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
        rw [Nat.cast_one, one_mul, slowExitApprox_of_pos hu.out, div_one]
        congr 2; dsimp [αbar, slowEmissionParam]; ring]
    have hint1 := integrableOn_exp_neg_mul_rpow_exp_div hpos le_rfl
    have hint2 := integrableOn_exp_neg_mul_rpow_exp_div (sq_pos_of_pos hpos) le_rfl
    have hlt_sq : αbar ^ 2 < αbar := by nlinarith
    rw [← sub_pos, ← integral_sub hint2 hint1,
      MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ sub_nonneg.mpr
          (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hlt_sq.le (Real.rpow_nonneg hu.out.le _))
            (Real.exp_pos _).le)))) (hint2.sub hint1)]
    refine lt_of_lt_of_le (by rw [Real.volume_Ioi (a := (0 : ℝ))]; exact bot_lt_top)
      (measure_mono fun u hu ↦ ⟨sub_ne_zero.mpr (Real.exp_lt_exp.mpr ?_).ne', hu⟩)
    have hfac := mul_pos (Real.rpow_pos_of_pos hu.out ((5 : ℝ) / 2)) (Real.exp_pos (-1 / u))
    nlinarith
  refine ⟨hpos, hlt1, hint_lt, fun heq ↦ ?_⟩
  have heq1 : αbar ^ ((2 : ℝ) / 5) = αbar ^ ((4 : ℝ) / 5) := by
    have := congrArg Inv.inv (mul_right_cancel₀ (Real.Gamma_pos_of_pos (by norm_num)).ne' heq)
    norm_num at this; linarith
  exact (Real.rpow_lt_rpow_of_exponent_gt hpos hlt1 (by norm_num : (2 : ℝ) / 5 < 4 / 5)).ne' heq1

/-- **Source Erratum 2 (eq. 612 vs eq. 516)**: eq. (612) defines `f(t) = (y / √π) √(4D / t)
exp(-y² / (4Dt))`, which differs from `1 - S(t) = shortTimeExit1D D y t` in eq. (516) at
`D = 1, y = 2, t = 1` by a factor of `4`. -/
theorem erratum_eq_612_counterexample :
    (2 / Real.sqrt Real.pi) * Real.sqrt (4 * 1 / 1) * Real.exp (-(2 ^ 2 / (4 * 1 * 1))) =
      4 * shortTimeExit1D 1 2 1 ∧
    (2 / Real.sqrt Real.pi) * Real.sqrt (4 * 1 / 1) * Real.exp (-(2 ^ 2 / (4 * 1 * 1))) ≠
      shortTimeExit1D 1 2 1 := by
  rw [shortTimeExit1D_of_pos one_pos, show 4 * (1 : ℝ) * 1 = 4 by norm_num,
    show 4 * (1 : ℝ) / 1 = 4 by norm_num,
    show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
    show -(2 ^ 2 / 4 : ℝ) = -1 by norm_num, show -(2 : ℝ) ^ 2 / 4 = -1 by norm_num]
  refine ⟨by ring, fun heq ↦ ?_⟩
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.exp_pos (-1)).ne'] at heq
  norm_num at heq

/-- **Source Erratum 3 (eq. 715 & Algorithm 3 line 731)**: subtracting `log(1/U) / (n - k)` yields
negative target levels `C₁ = -log 2 / 10 < 0` at `U = 1/2, n = 10, k = 0, C₀ = 0`, for which
`effectiveExit φ F t = C₁` has no solution `t : ℝ` whenever `φ, F ≥ 0`. -/
theorem erratum_eq_715_algo3_counterexample {φ F : ℝ → ℝ} (hφ : ∀ s, 0 ≤ φ s)
    (hF : ∀ s, 0 ≤ F s) :
    let C₁ : ℝ := 0 - Real.log (1 / (1 / 2 : ℝ)) / ((10 - 0 : ℕ) : ℝ)
    C₁ < 0 ∧ ¬ ∃ t : ℝ, effectiveExit φ F t = C₁ := by
  intro C₁
  have hC₁ : C₁ < 0 := by dsimp [C₁]; norm_num; linarith [Real.log_pos one_lt_two]
  exact ⟨hC₁, fun ⟨t, ht⟩ ↦ by linarith [effectiveExit_nonneg hφ hF t]⟩

end Papers.arxiv_2605_25295
