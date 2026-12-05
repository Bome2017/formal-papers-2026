module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shumin Ma, Daniel Zhuoyu Long, Lijian Lu,
   "From Optimization to Satisficing: Robust Screening under Distributional Ambiguity",
   arXiv:2605.17741, https://arxiv.org/abs/2605.17741. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_17741/README.md.
-/

public import PaperLib.Optimization.WassersteinDRO.Basic
public import PaperLib.Probability.Copula.Measure
public import PaperLib.Statistics.Survival.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Model Setup and Myerson Characterization for Robust Satisficing Screening

Foundational model setup, type-1 Wasserstein ambiguity geometry, direct selling mechanisms,
Myerson's incentive-compatibility characterization, and robust optimization / robust satisficing
objectives formalized under standard Lean axioms.

## Main declarations

- **Distributions on `[0, 1]`**: `IsUnitDist`, `unitDistSet`, `isUnitDist_dirac`, `isUnitDist_mix`,
  `isUnitDist_finset_sum`, `convex_unitDistSet`, `uniformUnitDist`,
  `uniformUnitDist_eq_tauCeti_uniformMeasure`, `isUnitDist_uniformUnitDist`.
- **CCDF, mean, and monopoly revenue**: `ccdf`, `ccdf_eq_survivalFun`, `leftCcdf`,
  `leftLim_ccdf_eq_leftCcdf`, `distMean`, `distMean_eq_integral_ccdf`, `postedRevenue`,
  `maxPostedRevenue`, `exists_isGreatest_postedRevenue`, `maxPostedRevenue_uniformUnitDist`.
- **Wasserstein geometry**: `wassersteinDist`, `ofReal_wassersteinDist_eq_wassersteinEDist`,
  `toReal_wassersteinEDist_eq_wassersteinDist`, `wassersteinDist_dirac_left`,
  `wassersteinDist_dirac_right`, `wassersteinBall`, `wassersteinBall_eq_transportAmbiguityBall`.
- **Direct mechanisms and Myerson theory**: `DirectMechanism`,
  `DirectMechanism.isIC_iff_monotoneOn_and_envelope`, `DirectMechanism.zeroNormalize`,
  `postedPriceMech`, `randomizedPriceMech`, `expectedRevenue_randomizedPriceMech`,
  `exists_isUnitDist_randomizedPriceMech_ge`, `DirectMechanism.expectedRevenue_le_maxPostedRevenue`,
  `isGreatest_expectedRevenue_feasible`.
- **RO and RS objectives**: `roWorstCaseRev`, `roOptimalRev`, `IsRSFeasible`, `rsOptimalFragility`,
  `IsRSPPFeasible`, `rsPPOptimalFragility`.

## Source correspondence

`robust-mechanism.tex`: Section 2 notation (line 324), Section 3
(`\label{Sec_Setup}`, lines 326–405: `\eqref{Prob_PP}`, `\eqref{Prob_RP}`, Endnote 1,
`\eqref{Prob_RO}`, `\eqref{Prob_RS}`, line 386 feasibility bound, Myerson characterization lines
395–405), and Section 4.2.1 (`\eqref{Prob_PP_RS}`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_17741

/-! ### 1. Probability distributions supported on `[0, 1]` -/

/-- A Borel measure `P` on `ℝ` is a valuation distribution supported on `[0, 1]` if `P` is a
probability measure assigning zero mass outside `[0, 1]`. -/
def IsUnitDist (P : Measure ℝ) : Prop := IsProbabilityMeasure P ∧ P (Icc (0 : ℝ) 1)ᶜ = 0

/-- Definitional unfolding of `IsUnitDist`. -/
theorem isUnitDist_def (P : Measure ℝ) :
    IsUnitDist P = (IsProbabilityMeasure P ∧ P (Icc (0 : ℝ) 1)ᶜ = 0) := rfl

/-- Characterization of `IsUnitDist`. -/
@[simp, grind =]
theorem isUnitDist_iff {P : Measure ℝ} :
    IsUnitDist P ↔ IsProbabilityMeasure P ∧ P (Icc (0 : ℝ) 1)ᶜ = 0 := Iff.rfl

/-- The set of all Borel probability distributions on `ℝ` supported on `[0, 1]`. -/
def unitDistSet : Set (Measure ℝ) := {P | IsUnitDist P}

/-- Definitional unfolding of `unitDistSet`. -/
theorem unitDistSet_def : unitDistSet = {P | IsUnitDist P} := rfl

/-- Membership characterization for `unitDistSet`. -/
@[simp, grind =]
theorem mem_unitDistSet_iff {P : Measure ℝ} : P ∈ unitDistSet ↔ IsUnitDist P := Iff.rfl

/-- Every `IsUnitDist` measure is a probability measure. -/
theorem IsUnitDist.isProbabilityMeasure {P : Measure ℝ} (hP : IsUnitDist P) :
    IsProbabilityMeasure P := hP.1

/-- Under an `IsUnitDist` measure, almost every valuation lies in `[0, 1]`. -/
theorem IsUnitDist.ae_mem_Icc {P : Measure ℝ} (hP : IsUnitDist P) :
    ∀ᵐ v ∂P, v ∈ Icc (0 : ℝ) 1 := ae_iff.mpr hP.2

/-- Every `IsUnitDist` measure assigns zero mass to `(-∞, 0)`. -/
theorem IsUnitDist.measure_Iio_zero {P : Measure ℝ} (hP : IsUnitDist P) :
    P (Iio (0 : ℝ)) = 0 := by
  refine measure_mono_null (fun _ hx ↦ ?_) hP.2; exact fun h ↦ hx.not_ge h.1

/-- Every `IsUnitDist` measure assigns zero mass to `(1, ∞)`. -/
theorem IsUnitDist.measure_Ioi_one {P : Measure ℝ} (hP : IsUnitDist P) :
    P (Ioi (1 : ℝ)) = 0 := by
  refine measure_mono_null (fun _ hx ↦ ?_) hP.2; exact fun h ↦ hx.not_ge h.2

/-- The Dirac measure at any point `x ∈ [0, 1]` is supported on `[0, 1]`. -/
theorem isUnitDist_dirac {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : IsUnitDist (Measure.dirac x) :=
  ⟨inferInstance, by simp [Measure.dirac_apply' _ measurableSet_Icc.compl, hx]⟩

/-- Binary convex mixtures of distributions supported on `[0, 1]` remain supported on `[0, 1]`. -/
theorem isUnitDist_mix {P Q : Measure ℝ} (hP : IsUnitDist P) (hQ : IsUnitDist Q)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    IsUnitDist (ENNReal.ofReal α • P + ENNReal.ofReal β • Q) := by
  have := hP.isProbabilityMeasure; have := hQ.isProbabilityMeasure
  exact ⟨⟨by simp [← ENNReal.ofReal_add hα hβ, hαβ]⟩, by simp [hP.2, hQ.2]⟩

private theorem finset_sum_measure_apply {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    (E : Set ℝ) : (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Finite probability mixtures of distributions supported on `[0, 1]` remain supported on
`[0, 1]`. -/
theorem isUnitDist_finset_sum {ι : Type*} (s : Finset ι) {w : ι → ℝ} {P : ι → Measure ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (hP : ∀ i ∈ s, IsUnitDist (P i)) :
    IsUnitDist (∑ i ∈ s, ENNReal.ofReal (w i) • P i) := by
  refine ⟨⟨?_⟩, ?_⟩
  · rw [finset_sum_measure_apply]
    have hterm : ∀ i ∈ s, (ENNReal.ofReal (w i) • P i) univ = ENNReal.ofReal (w i) := fun i hi ↦ by
      have := (hP i hi).isProbabilityMeasure; simp
    rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg hw, hsum, ENNReal.ofReal_one]
  · rw [finset_sum_measure_apply]
    exact Finset.sum_eq_zero fun i hi ↦ by simp [(hP i hi).2]

/-- `unitDistSet` is convex over `ℝ≥0`. -/
theorem convex_unitDistSet : Convex ℝ≥0 unitDistSet := by
  intro P hP Q hQ a b ha hb hab
  have hsmul (c : ℝ≥0) (μ : Measure ℝ) : c • μ = ENNReal.ofReal (c : ℝ) • μ := by
    ext s _; simp [ENNReal.ofReal_coe_nnreal]
  rw [mem_unitDistSet_iff, hsmul a P, hsmul b Q]
  exact isUnitDist_mix hP hQ ha hb (by exact_mod_cast hab)

/-- The uniform reference distribution on `[0, 1]`, reusing
`ProbabilityTheory.unitUniformMeasure` (`volume.restrict (Icc (0 : ℝ) 1)`). -/
noncomputable abbrev uniformUnitDist : Measure ℝ := ProbabilityTheory.unitUniformMeasure

/-- `uniformUnitDist` coincides definitionally with `ProbabilityTheory.unitUniformMeasure`. -/
theorem uniformUnitDist_eq_unitUniformMeasure :
    uniformUnitDist = ProbabilityTheory.unitUniformMeasure := rfl

/-- Definitional unfolding of `uniformUnitDist`. -/
theorem uniformUnitDist_def : uniformUnitDist = volume.restrict (Icc (0 : ℝ) 1) :=
  ProbabilityTheory.unitUniformMeasure_def

/-- `uniformUnitDist` coincides with `TauCeti.Probability.uniformMeasure 0 1`. -/
theorem uniformUnitDist_eq_tauCeti_uniformMeasure :
    uniformUnitDist = TauCeti.Probability.uniformMeasure 0 1 := by
  rw [uniformUnitDist_def, TauCeti.Probability.uniformMeasure_eq_smul, sub_zero,
    ENNReal.ofReal_one, inv_one, one_smul]
  exact Measure.restrict_congr_set Ioc_ae_eq_Icc.symm

/-- `uniformUnitDist` belongs to the class of valuation distributions supported on `[0, 1]`. -/
theorem isUnitDist_uniformUnitDist : IsUnitDist uniformUnitDist :=
  ⟨inferInstance, by
    rw [uniformUnitDist_def, Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self,
      measure_empty]⟩

/-! ### 2. CCDF, left-limit CCDF, mean, and monopoly posted-price revenue -/

/-- The complementary cumulative distribution function (CCDF) $\bar{P}(x) = 1 - P(x)$ of `P`,
reusing `ProbabilityTheory.survivalFun`. -/
noncomputable abbrev ccdf (P : Measure ℝ) (x : ℝ) : ℝ := ProbabilityTheory.survivalFun P x

/-- `ccdf` coincides definitionally with `ProbabilityTheory.survivalFun`. -/
theorem ccdf_eq_survivalFun (P : Measure ℝ) (x : ℝ) :
    ccdf P x = ProbabilityTheory.survivalFun P x := rfl

/-- Definitional unfolding of `ccdf`. -/
theorem ccdf_def (P : Measure ℝ) (x : ℝ) : ccdf P x = 1 - ProbabilityTheory.cdf P x :=
  ProbabilityTheory.survivalFun_def P x

/-- The left-limit CCDF $\bar{P}_-(x) = P([x, \infty))$ of a Borel measure `P` on `ℝ`. -/
noncomputable def leftCcdf (P : Measure ℝ) (x : ℝ) : ℝ := P.real (Ici x)

/-- Definitional unfolding of `leftCcdf`. -/
theorem leftCcdf_def (P : Measure ℝ) (x : ℝ) : leftCcdf P x = P.real (Ici x) := rfl

/-- For a probability measure `P`, `ccdf P x` equals `P.real (Ioi x)`. -/
theorem ccdf_eq_measureReal_Ioi (P : Measure ℝ) [IsProbabilityMeasure P] (x : ℝ) :
    ccdf P x = P.real (Ioi x) := by
  rw [ccdf_def]; exact (Measure.measureReal_Ioi_eq_one_sub_cdf P x).symm

/-- As `v` approaches `x` strictly from the left, `ccdf P v` converges to `leftCcdf P x`. -/
theorem tendsto_ccdf_nhdsLT (P : Measure ℝ) [IsProbabilityMeasure P] (x : ℝ) :
    Tendsto (ccdf P) (𝓝[<] x) (𝓝 (leftCcdf P x)) := by
  rw [show ccdf P = fun y ↦ 1 - ProbabilityTheory.cdf P y from funext (ccdf_def P),
    leftCcdf, ← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio, ← Measure.leftLim_cdf P x]
  exact tendsto_const_nhds.sub ((ProbabilityTheory.cdf P).mono.tendsto_leftLim x)

/-- The strict left limit `Function.leftLim (ccdf P) x` coincides with `leftCcdf P x`. -/
theorem leftLim_ccdf_eq_leftCcdf (P : Measure ℝ) [IsProbabilityMeasure P] (x : ℝ) :
    Function.leftLim (ccdf P) x = leftCcdf P x := leftLim_eq_of_tendsto (tendsto_ccdf_nhdsLT P x)

/-- `leftCcdf P` is continuous from the left at every point `x : ℝ`. -/
theorem continuousWithinAt_leftCcdf_Iic (P : Measure ℝ) [IsProbabilityMeasure P] (x : ℝ) :
    ContinuousWithinAt (leftCcdf P) (Iic x) x := by
  rw [show leftCcdf P = Function.leftLim (ccdf P) from
    funext fun y ↦ (leftLim_ccdf_eq_leftCcdf P y).symm]
  exact continuousWithinAt_leftLim_Iic
    (by rw [leftLim_ccdf_eq_leftCcdf]; exact tendsto_ccdf_nhdsLT P x)

/-- For a probability measure `P`, `ccdf P x ≤ leftCcdf P x`. -/
theorem ccdf_le_leftCcdf (P : Measure ℝ) [IsProbabilityMeasure P] (x : ℝ) :
    ccdf P x ≤ leftCcdf P x := by
  rw [ccdf_eq_measureReal_Ioi, leftCcdf]; exact measureReal_mono Ioi_subset_Ici_self

/-- When `P` has no atom at `x`, `leftCcdf P x` agrees with `ccdf P x`. -/
theorem leftCcdf_eq_ccdf_of_measure_singleton_eq_zero {P : Measure ℝ} [IsProbabilityMeasure P]
    {x : ℝ} (hx : P {x} = 0) : leftCcdf P x = ccdf P x := by
  rw [leftCcdf, ccdf_eq_measureReal_Ioi]; exact measureReal_congr (Ioi_ae_eq_Ici' hx).symm

/-- For an atomless probability measure `P`, `leftCcdf P` coincides pointwise with `ccdf P`. -/
theorem leftCcdf_eq_ccdf_of_noAtoms (P : Measure ℝ) [IsProbabilityMeasure P]
    [NullSingletonClass P] (x : ℝ) : leftCcdf P x = ccdf P x :=
  leftCcdf_eq_ccdf_of_measure_singleton_eq_zero (measure_singleton x)

/-- `ccdf P` is antitone on `ℝ`. -/
theorem antitone_ccdf (P : Measure ℝ) : Antitone (ccdf P) :=
  fun _ _ h ↦ by simp only [ccdf_def]; exact sub_le_sub_left (monotone_cdf P h) 1

/-- For a finite measure `P`, `leftCcdf P` is antitone on `ℝ`. -/
theorem antitone_leftCcdf (P : Measure ℝ) [IsFiniteMeasure P] : Antitone (leftCcdf P) :=
  fun _ _ h ↦ measureReal_mono (Ici_subset_Ici.mpr h)

/-- `ccdf P x` is nonnegative. -/
theorem ccdf_nonneg (P : Measure ℝ) (x : ℝ) : 0 ≤ ccdf P x := by
  rw [ccdf_def]; exact sub_nonneg.mpr (cdf_le_one P x)

/-- `ccdf P x` is at most `1`. -/
theorem ccdf_le_one (P : Measure ℝ) (x : ℝ) : ccdf P x ≤ 1 := by
  rw [ccdf_def]; exact sub_le_self 1 (cdf_nonneg P x)

/-- `leftCcdf P x` is nonnegative. -/
theorem leftCcdf_nonneg (P : Measure ℝ) (x : ℝ) : 0 ≤ leftCcdf P x := measureReal_nonneg

/-- For a probability measure `P`, `leftCcdf P x` is at most `1`. -/
theorem leftCcdf_le_one (P : Measure ℝ) [IsProbabilityMeasure P] (x : ℝ) : leftCcdf P x ≤ 1 :=
  (measureReal_mono (subset_univ (Ici x))).trans_eq probReal_univ

/-- If `P` is supported on `[0, 1]`, its CDF vanishes strictly below `0`. -/
theorem cdf_eq_zero_of_lt_zero {P : Measure ℝ} (hP : IsUnitDist P) {x : ℝ} (hx : x < 0) :
    ProbabilityTheory.cdf P x = 0 := by
  have := hP.isProbabilityMeasure
  exact Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero P hP.measure_Iio_zero hx

/-- If `P` is supported on `[0, 1]`, its CDF equals `1` on `[1, ∞)`. -/
theorem cdf_eq_one_of_one_le {P : Measure ℝ} (hP : IsUnitDist P) {x : ℝ} (hx : 1 ≤ x) :
    ProbabilityTheory.cdf P x = 1 := by
  have := hP.isProbabilityMeasure
  exact Measure.cdf_eq_one_of_ae_le P (hP.ae_mem_Icc.mono fun _ hy ↦ hy.2.trans hx)

/-- If `P` is supported on `[0, 1]`, its CCDF equals `1` strictly below `0`. -/
theorem ccdf_eq_one_of_lt_zero {P : Measure ℝ} (hP : IsUnitDist P) {x : ℝ} (hx : x < 0) :
    ccdf P x = 1 := by rw [ccdf_def, cdf_eq_zero_of_lt_zero hP hx, sub_zero]

/-- If `P` is supported on `[0, 1]`, its CCDF vanishes on `[1, ∞)`. -/
theorem ccdf_eq_zero_of_one_le {P : Measure ℝ} (hP : IsUnitDist P) {x : ℝ} (hx : 1 ≤ x) :
    ccdf P x = 0 := by rw [ccdf_def, cdf_eq_one_of_one_le hP hx, sub_self]

/-- If `P` is supported on `[0, 1]`, `leftCcdf P x = 1` for all `x ≤ 0`. -/
theorem leftCcdf_eq_one_of_nonpos {P : Measure ℝ} (hP : IsUnitDist P) {x : ℝ} (hx : x ≤ 0) :
    leftCcdf P x = 1 := by
  have := hP.isProbabilityMeasure
  have h1 : P.real (Icc (0 : ℝ) 1) = 1 := by
    rw [measureReal_def, (prob_compl_eq_zero_iff measurableSet_Icc).mp hP.2, ENNReal.toReal_one]
  exact le_antisymm (leftCcdf_le_one P x) (h1 ▸ measureReal_mono fun _ hy ↦ hx.trans hy.1)

/-- If `P` is supported on `[0, 1]`, `leftCcdf P x = 0` for all `1 < x`. -/
theorem leftCcdf_eq_zero_of_one_lt {P : Measure ℝ} (hP : IsUnitDist P) {x : ℝ} (hx : 1 < x) :
    leftCcdf P x = 0 := by
  rw [leftCcdf, measureReal_def, measure_mono_null (Ici_subset_Ioi.mpr hx) hP.measure_Ioi_one,
    ENNReal.toReal_zero]

/-- The mean valuation $\mu(P) = \int v \, dP(v)$ of a Borel measure `P` on `ℝ`. -/
noncomputable def distMean (P : Measure ℝ) : ℝ := ∫ v, v ∂P

/-- Definitional unfolding of `distMean`. -/
theorem distMean_def (P : Measure ℝ) : distMean P = ∫ v, v ∂P := rfl

/-- Every distribution supported on `[0, 1]` has integrable identity map. -/
theorem IsUnitDist.integrable_id {P : Measure ℝ} (hP : IsUnitDist P) :
    Integrable (id : ℝ → ℝ) P := by
  have := hP.isProbabilityMeasure
  exact (integrable_const (1 : ℝ)).mono' aestronglyMeasurable_id
    (hP.ae_mem_Icc.mono fun v hv ↦ by simp [Real.norm_eq_abs, abs_of_nonneg hv.1, hv.2])

/-- The mean of any distribution supported on `[0, 1]` is nonnegative. -/
theorem distMean_nonneg {P : Measure ℝ} (hP : IsUnitDist P) : 0 ≤ distMean P :=
  integral_nonneg_of_ae (hP.ae_mem_Icc.mono fun _ hv ↦ hv.1)

/-- The mean of any distribution supported on `[0, 1]` is at most `1`. -/
theorem distMean_le_one {P : Measure ℝ} (hP : IsUnitDist P) : distMean P ≤ 1 := by
  have := hP.isProbabilityMeasure
  exact (integral_mono_ae hP.integrable_id (integrable_const 1)
    (hP.ae_mem_Icc.mono fun _ hv ↦ hv.2)).trans_eq (by simp)

/-- Layer-cake representation of the mean: $\mu(P) = \int_0^1 \bar{P}(x) \, dx$. -/
theorem distMean_eq_integral_ccdf {P : Measure ℝ} (hP : IsUnitDist P) :
    distMean P = ∫ x in (0 : ℝ)..1, ccdf P x := by
  have := hP.isProbabilityMeasure
  have hlc := hP.integrable_id.integral_eq_integral_Ioc_meas_le
    (hP.ae_mem_Icc.mono fun _ hv ↦ hv.1) (hP.ae_mem_Icc.mono fun _ hv ↦ hv.2)
  rw [distMean, show (∫ v, v ∂P) = ∫ v, id v ∂P from rfl, hlc,
    intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae ?_
  filter_upwards [meas_le_ae_eq_meas_lt P (volume.restrict (Ioc (0 : ℝ) 1)) id] with x hx
  rw [ccdf_eq_measureReal_Ioi]; exact congrArg ENNReal.toReal hx

/-- On `[0, 1]`, the CDF of `uniformUnitDist` is the identity `x`. -/
theorem cdf_uniformUnitDist_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ProbabilityTheory.cdf uniformUnitDist x = x := by
  have hset : Iic x ∩ Icc (0 : ℝ) 1 = Icc 0 x :=
    Subset.antisymm (fun y hy ↦ ⟨hy.2.1, hy.1⟩) (fun y hy ↦ ⟨hy.2, hy.1, hy.2.trans hx.2⟩)
  rw [cdf_eq_real, uniformUnitDist_def, measureReal_restrict_apply measurableSet_Iic, hset,
    measureReal_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hx.1]

/-- CDF of the uniform distribution on `[0, 1]` at an arbitrary real point `x`. -/
theorem cdf_uniformUnitDist (x : ℝ) :
    ProbabilityTheory.cdf uniformUnitDist x = min 1 (max 0 x) := by
  rcases lt_or_ge x 0 with hx | hx
  · rw [cdf_eq_zero_of_lt_zero isUnitDist_uniformUnitDist hx, max_eq_left hx.le,
      min_eq_right zero_le_one]
  · rcases le_or_gt x 1 with hx1 | hx1
    · rw [cdf_uniformUnitDist_of_mem_Icc ⟨hx, hx1⟩, max_eq_right hx, min_eq_right hx1]
    · rw [cdf_eq_one_of_one_le isUnitDist_uniformUnitDist hx1.le, max_eq_right hx,
        min_eq_left hx1.le]

/-- On `[0, 1]`, the CCDF of `uniformUnitDist` is `1 - x`. -/
theorem ccdf_uniformUnitDist_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ccdf uniformUnitDist x = 1 - x := by rw [ccdf_def, cdf_uniformUnitDist_of_mem_Icc hx]

/-- On `[0, 1]`, the left-limit CCDF of `uniformUnitDist` is `1 - x`. -/
theorem leftCcdf_uniformUnitDist_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    leftCcdf uniformUnitDist x = 1 - x := by
  rw [leftCcdf_eq_ccdf_of_noAtoms uniformUnitDist x, ccdf_uniformUnitDist_of_mem_Icc hx]

/-- The mean of `uniformUnitDist` is `1 / 2`. -/
theorem distMean_uniformUnitDist : distMean uniformUnitDist = 1 / 2 := by
  rw [distMean_eq_integral_ccdf isUnitDist_uniformUnitDist]
  have hcongr : EqOn (ccdf uniformUnitDist) (fun x : ℝ ↦ 1 - x) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]; exact fun _ hx ↦ ccdf_uniformUnitDist_of_mem_Icc hx
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_sub intervalIntegrable_const (continuous_id'.intervalIntegrable 0 1),
    intervalIntegral.integral_const, integral_id]
  norm_num

/-- Expected selling revenue $\mathcal{R}_P(x) = x \bar{P}_-(x)$ at deterministic posted price
`x`. -/
noncomputable def postedRevenue (P : Measure ℝ) (x : ℝ) : ℝ := x * leftCcdf P x

/-- Definitional unfolding of `postedRevenue`. -/
theorem postedRevenue_def (P : Measure ℝ) (x : ℝ) : postedRevenue P x = x * leftCcdf P x := rfl

/-- Integral representation $\mathcal{R}_P(x) = \int x \mathbf{1}_{[x, \infty)}(v) \, dP(v)$. -/
theorem postedRevenue_eq_integral_indicator (P : Measure ℝ) (x : ℝ) :
    postedRevenue P x = ∫ v, x * (Ici x).indicator 1 v ∂P := by
  rw [integral_const_mul, integral_indicator_one measurableSet_Ici, ← leftCcdf, postedRevenue]

/-- Posted-price revenue at any nonnegative price is nonnegative. -/
theorem postedRevenue_nonneg (P : Measure ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ postedRevenue P x :=
  mul_nonneg hx (leftCcdf_nonneg P x)

/-- For a probability measure `P` and `x ∈ [0, 1]`, posted-price revenue is at most `1`. -/
theorem postedRevenue_le_one (P : Measure ℝ) [IsProbabilityMeasure P] {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : postedRevenue P x ≤ 1 := by
  rw [postedRevenue]; nlinarith [hx.1, hx.2, leftCcdf_nonneg P x, leftCcdf_le_one P x]

/-- For `P` supported on `[0, 1]`, `postedRevenue P x ≤ distMean P` for every `x : ℝ`. -/
theorem postedRevenue_le_distMean {P : Measure ℝ} (hP : IsUnitDist P) (x : ℝ) :
    postedRevenue P x ≤ distMean P := by
  have := hP.isProbabilityMeasure
  rw [postedRevenue_eq_integral_indicator, distMean]
  refine integral_mono_ae (((integrable_const (1 : ℝ)).indicator measurableSet_Ici).const_mul x)
    hP.integrable_id (hP.ae_mem_Icc.mono fun v hv ↦ ?_)
  dsimp only
  by_cases hxv : x ≤ v
  · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hxv), Pi.one_apply, mul_one]; exact hxv
  · rw [Set.indicator_of_notMem (Set.mem_Ici.mp.mt hxv), mul_zero]; exact hv.1

private theorem integrable_postedRevenue {Q : Measure ℝ} (hQ : IsUnitDist Q)
    (P : Measure ℝ) [IsProbabilityMeasure P] : Integrable (postedRevenue P) Q := by
  have := hQ.isProbabilityMeasure
  exact (integrable_const (1 : ℝ)).mono'
    (measurable_id.mul (antitone_leftCcdf P).measurable).aestronglyMeasurable
    (hQ.ae_mem_Icc.mono fun p hp ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (postedRevenue_nonneg P hp.1)]
      exact postedRevenue_le_one P hp)

/-- Optimal monopoly posted-price revenue $\Pi_0(P) = \sup_{x \in [0, 1]} \mathcal{R}_P(x)$. -/
noncomputable def maxPostedRevenue (P : Measure ℝ) : ℝ := sSup (postedRevenue P '' Icc (0 : ℝ) 1)

/-- Definitional unfolding of `maxPostedRevenue`. -/
theorem maxPostedRevenue_def (P : Measure ℝ) :
    maxPostedRevenue P = sSup (postedRevenue P '' Icc (0 : ℝ) 1) := rfl

/-- `postedRevenue P '' Icc 0 1` is bounded above for every finite measure `P`. -/
theorem bddAbove_postedRevenue_image_Icc (P : Measure ℝ) [IsFiniteMeasure P] :
    BddAbove (postedRevenue P '' Icc (0 : ℝ) 1) :=
  ⟨leftCcdf P 0, by
    rintro _ ⟨x, hx, rfl⟩
    exact (mul_le_mul hx.2 (antitone_leftCcdf P hx.1) (leftCcdf_nonneg P x) zero_le_one).trans_eq
      (one_mul _)⟩

/-- Every posted price `x ∈ [0, 1]` achieves at most `maxPostedRevenue P`. -/
theorem le_maxPostedRevenue (P : Measure ℝ) [IsFiniteMeasure P] {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : postedRevenue P x ≤ maxPostedRevenue P :=
  le_csSup (bddAbove_postedRevenue_image_Icc P) (mem_image_of_mem _ hx)

/-- `maxPostedRevenue P` is nonnegative for every finite measure `P`. -/
theorem maxPostedRevenue_nonneg (P : Measure ℝ) [IsFiniteMeasure P] : 0 ≤ maxPostedRevenue P := by
  simpa [postedRevenue] using le_maxPostedRevenue P ⟨le_rfl, zero_le_one⟩

/-- For `P` supported on `[0, 1]`, `maxPostedRevenue P ≤ distMean P`. -/
theorem maxPostedRevenue_le_distMean {P : Measure ℝ} (hP : IsUnitDist P) :
    maxPostedRevenue P ≤ distMean P := by
  refine csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_
  rintro _ ⟨x, _, rfl⟩; exact postedRevenue_le_distMean hP x

/-- For a probability measure `P`, `postedRevenue P` is upper semicontinuous on `[0, 1]`. -/
theorem upperSemicontinuousOn_postedRevenue (P : Measure ℝ) [IsProbabilityMeasure P] :
    UpperSemicontinuousOn (postedRevenue P) (Icc (0 : ℝ) 1) := by
  intro x hx y hy
  have hnhds : ∀ᶠ x' in 𝓝 x, postedRevenue P x' < y := by
    rw [← nhdsWithin_univ, ← Iic_union_Ici (a := x), nhdsWithin_union, Filter.eventually_sup]
    refine ⟨(continuousWithinAt_id.mul (continuousWithinAt_leftCcdf_Iic P x)).eventually
      (Iio_mem_nhds hy), ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      (continuousWithinAt_id.mul continuousWithinAt_const).eventually (Iio_mem_nhds hy)]
      with x' hx' hlt
    exact (mul_le_mul_of_nonneg_left (antitone_leftCcdf P hx') (hx.1.trans hx')).trans_lt hlt
  exact hnhds.filter_mono nhdsWithin_le_nhds

/-- Attainment of maximum monopoly posted-price revenue on `[0, 1]`. -/
theorem exists_isGreatest_postedRevenue (P : Measure ℝ) [IsProbabilityMeasure P] :
    ∃ x ∈ Icc (0 : ℝ) 1, IsGreatest (postedRevenue P '' Icc (0 : ℝ) 1) (postedRevenue P x) := by
  obtain ⟨x, hx, hmax⟩ := (upperSemicontinuousOn_postedRevenue P).exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) isCompact_Icc
  exact ⟨x, hx, mem_image_of_mem _ hx, by rintro _ ⟨x', hx', rfl⟩; exact hmax hx'⟩

/-- For `uniformUnitDist`, maximum posted-price revenue equals `1 / 4`. -/
theorem maxPostedRevenue_uniformUnitDist : maxPostedRevenue uniformUnitDist = 1 / 4 := by
  refine le_antisymm (csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [postedRevenue, leftCcdf_uniformUnitDist_of_mem_Icc hx]; nlinarith [sq_nonneg (x - 1 / 2)]
  · have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    exact (le_maxPostedRevenue uniformUnitDist hhalf).trans'
      (by rw [postedRevenue, leftCcdf_uniformUnitDist_of_mem_Icc hhalf]; norm_num)

/-! ### 3. Type-1 Wasserstein distance and ambiguity balls on `[0, 1]` -/

/-- Type-1 Wasserstein distance $d(P, P_0) = \int_0^1 |\bar{P}(x) - \bar{P}_0(x)| \, dx$ on
distributions supported on `[0, 1]`. -/
noncomputable def wassersteinDist (P P₀ : Measure ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, |ccdf P x - ccdf P₀ x|

/-- Definitional unfolding of `wassersteinDist`. -/
theorem wassersteinDist_def (P P₀ : Measure ℝ) :
    wassersteinDist P P₀ = ∫ x in (0 : ℝ)..1, |ccdf P x - ccdf P₀ x| := rfl

private theorem intervalIntegrable_abs_ccdf_sub (P P₀ : Measure ℝ) :
    IntervalIntegrable (fun x ↦ |ccdf P x - ccdf P₀ x|) volume (0 : ℝ) 1 :=
  ((antitone_ccdf P).intervalIntegrable.sub (antitone_ccdf P₀).intervalIntegrable).norm

/-- `wassersteinDist` vanishes on the diagonal. -/
@[simp]
theorem wassersteinDist_self (P : Measure ℝ) : wassersteinDist P P = 0 := by simp [wassersteinDist]

/-- `wassersteinDist` is symmetric. -/
theorem wassersteinDist_comm (P P₀ : Measure ℝ) :
    wassersteinDist P P₀ = wassersteinDist P₀ P := by simp_rw [wassersteinDist, abs_sub_comm]

/-- `wassersteinDist` is nonnegative. -/
theorem wassersteinDist_nonneg (P P₀ : Measure ℝ) : 0 ≤ wassersteinDist P P₀ :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _

/-- Triangle inequality for `wassersteinDist`. -/
theorem wassersteinDist_triangle (P Q R : Measure ℝ) :
    wassersteinDist P R ≤ wassersteinDist P Q + wassersteinDist Q R := by
  rw [wassersteinDist, wassersteinDist, wassersteinDist, ← intervalIntegral.integral_add
    (intervalIntegrable_abs_ccdf_sub P Q) (intervalIntegrable_abs_ccdf_sub Q R)]
  refine intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_abs_ccdf_sub P R)
    ((intervalIntegrable_abs_ccdf_sub P Q).add (intervalIntegrable_abs_ccdf_sub Q R)) fun x _ ↦ ?_
  simpa [sub_add_sub_cancel] using abs_add_le (ccdf P x - ccdf Q x) (ccdf Q x - ccdf R x)

/-- **Exact bridge to `TauCeti.wassersteinEDist`**: for `P` and `P₀` supported on `[0, 1]`,
`ENNReal.ofReal (wassersteinDist P P₀) = TauCeti.wassersteinEDist 1 P P₀`. -/
theorem ofReal_wassersteinDist_eq_wassersteinEDist {P P₀ : Measure ℝ}
    (hP : IsUnitDist P) (hP₀ : IsUnitDist P₀) :
    ENNReal.ofReal (wassersteinDist P P₀) = TauCeti.wassersteinEDist 1 P P₀ := by
  have := hP.isProbabilityMeasure; have := hP₀.isProbabilityMeasure
  have hint : IntegrableOn (fun s ↦ |ccdf P s - ccdf P₀ s|) (Ioc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_abs_ccdf_sub P P₀)
  rw [TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub P P₀, wassersteinDist,
    intervalIntegral.integral_of_le zero_le_one,
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ abs_nonneg _),
    ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr_ae ?_
  filter_upwards [show ∀ᵐ s : ℝ ∂volume, s ≠ 0 by rw [ae_iff]; simp] with s hs0
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · rw [Set.indicator_of_mem hs, Real.eNorm_eq_ofReal_abs, ccdf_def, ccdf_def,
      sub_sub_sub_cancel_left, abs_sub_comm]
  · rw [Set.indicator_of_notMem hs]
    rcases lt_or_ge s 0 with hlt | hge
    · simp [cdf_eq_zero_of_lt_zero hP hlt, cdf_eq_zero_of_lt_zero hP₀ hlt]
    · have hs1 : 1 ≤ s := le_of_not_ge fun hle1 ↦ hs ⟨lt_of_le_of_ne hge hs0.symm, hle1⟩
      simp [cdf_eq_one_of_one_le hP hs1, cdf_eq_one_of_one_le hP₀ hs1]

/-- Real-valued form of `ofReal_wassersteinDist_eq_wassersteinEDist`. -/
theorem toReal_wassersteinEDist_eq_wassersteinDist {P P₀ : Measure ℝ}
    (hP : IsUnitDist P) (hP₀ : IsUnitDist P₀) :
    (TauCeti.wassersteinEDist 1 P P₀).toReal = wassersteinDist P P₀ := by
  rw [← ofReal_wassersteinDist_eq_wassersteinEDist hP hP₀,
    ENNReal.toReal_ofReal (wassersteinDist_nonneg P P₀)]

/-- On `unitDistSet`, `wassersteinDist P P₀ = 0` if and only if `P = P₀`. -/
theorem wassersteinDist_eq_zero_iff {P P₀ : Measure ℝ}
    (hP : IsUnitDist P) (hP₀ : IsUnitDist P₀) : wassersteinDist P P₀ = 0 ↔ P = P₀ := by
  have := hP.isProbabilityMeasure
  have h0 : wassersteinDist P P₀ = 0 ↔ ENNReal.ofReal (wassersteinDist P P₀) = 0 := by
    rw [ENNReal.ofReal_eq_zero]
    exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (wassersteinDist_nonneg P P₀)⟩
  rw [h0, ofReal_wassersteinDist_eq_wassersteinEDist hP hP₀,
    TauCeti.wassersteinEDist_eq_zero_iff one_ne_zero ENNReal.one_ne_top P P₀]

/-- Wasserstein distance from `Measure.dirac x` (`x ∈ [0, 1]`) to `P₀` equals `∫ v, |x - v| ∂P₀`. -/
theorem wassersteinDist_dirac_left {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    wassersteinDist (Measure.dirac x) P₀ = ∫ v, |x - v| ∂P₀ := by
  have := hP₀.isProbabilityMeasure
  have hmeas : Measurable (fun v : ℝ ↦ |x - v|) :=
    ((continuous_const.sub continuous_id).abs).measurable
  rw [← toReal_wassersteinEDist_eq_wassersteinDist (isUnitDist_dirac hx) hP₀,
    TauCeti.wassersteinEDist_dirac_left measurable_edist 1 x P₀,
    eLpNorm_one_eq_lintegral_eNorm measurable_edist_right.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ abs_nonneg _) hmeas.aestronglyMeasurable]
  exact congrArg ENNReal.toReal
    (lintegral_congr fun v ↦ by rw [eNorm_eq_self, edist_dist, Real.dist_eq])

/-- Wasserstein distance from `P₀` to `Measure.dirac x` (`x ∈ [0, 1]`) equals `∫ v, |v - x| ∂P₀`. -/
theorem wassersteinDist_dirac_right {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    wassersteinDist P₀ (Measure.dirac x) = ∫ v, |v - x| ∂P₀ := by
  rw [wassersteinDist_comm, wassersteinDist_dirac_left hP₀ hx]; simp_rw [abs_sub_comm]

/-- Wasserstein distance from `Measure.dirac 0` to `P₀` equals `distMean P₀`. -/
theorem wassersteinDist_dirac_zero_left {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) :
    wassersteinDist (Measure.dirac 0) P₀ = distMean P₀ := by
  rw [wassersteinDist_dirac_left hP₀ ⟨le_rfl, zero_le_one⟩, distMean]
  exact integral_congr_ae (hP₀.ae_mem_Icc.mono fun _ hv ↦ by simp [abs_of_nonneg hv.1])

/-- The type-1 Wasserstein ambiguity ball $\mathcal{W}(P_0, r)$ of radius `r` centered at `P₀`. -/
def wassersteinBall (P₀ : Measure ℝ) (r : ℝ) : Set (Measure ℝ) :=
  {P | IsUnitDist P ∧ wassersteinDist P P₀ ≤ r}

/-- Definitional unfolding of `wassersteinBall`. -/
theorem wassersteinBall_def (P₀ : Measure ℝ) (r : ℝ) :
    wassersteinBall P₀ r = {P | IsUnitDist P ∧ wassersteinDist P P₀ ≤ r} := rfl

/-- Membership characterization for `wassersteinBall`. -/
@[simp, grind =]
theorem mem_wassersteinBall_iff {P₀ : Measure ℝ} {r : ℝ} {P : Measure ℝ} :
    P ∈ wassersteinBall P₀ r ↔ IsUnitDist P ∧ wassersteinDist P P₀ ≤ r := Iff.rfl

/-- The center `P₀` belongs to `wassersteinBall P₀ r` whenever `IsUnitDist P₀` and `0 ≤ r`. -/
theorem self_mem_wassersteinBall {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) {r : ℝ} (hr : 0 ≤ r) :
    P₀ ∈ wassersteinBall P₀ r := ⟨hP₀, (wassersteinDist_self P₀).trans_le hr⟩

/-- `wassersteinBall` is monotone with respect to the ambiguity radius `r`. -/
theorem wassersteinBall_mono {P₀ : Measure ℝ} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    wassersteinBall P₀ r₁ ⊆ wassersteinBall P₀ r₂ := fun _ hP ↦ ⟨hP.1, hP.2.trans hr⟩

/-- Equivalence of `wassersteinBall P₀ r` with the `TauCeti.wassersteinEDist 1` sublevel ball for
`0 ≤ r`. -/
theorem mem_wassersteinBall_iff_wassersteinEDist_le {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    {r : ℝ} (hr : 0 ≤ r) {P : Measure ℝ} :
    P ∈ wassersteinBall P₀ r ↔
      IsUnitDist P ∧ TauCeti.wassersteinEDist 1 P P₀ ≤ ENNReal.ofReal r := by
  rw [mem_wassersteinBall_iff]
  refine and_congr_right fun hP ↦ ?_
  rw [← ofReal_wassersteinDist_eq_wassersteinEDist hP hP₀, ENNReal.ofReal_le_ofReal_iff hr]

/-- Exact bridge between `wassersteinBall P₀ r` and `Optimization.transportAmbiguityBall` for
ground distance `edist` on `[0, 1]` when `0 ≤ r`. -/
theorem wassersteinBall_eq_transportAmbiguityBall {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    {r : ℝ} (hr : 0 ≤ r) :
    wassersteinBall P₀ r =
      Optimization.transportAmbiguityBall (fun z : ℝ × ℝ ↦ edist z.1 z.2) (Icc (0 : ℝ) 1) P₀ r := by
  ext P
  rw [mem_wassersteinBall_iff_wassersteinEDist_le hP₀ hr,
    Optimization.mem_transportAmbiguityBall_iff, isUnitDist_iff, and_assoc,
    TauCeti.transportCost_comm (fun x y ↦ edist_comm x y) P₀ P,
    ← TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist P P₀]

/-! ### 4. Direct mechanisms, Myerson's characterization, and PP / RP mechanisms -/

/-- A direct selling mechanism `(q, m)` with allocation rule `q` and payment rule `m`. -/
@[ext]
structure DirectMechanism where
  /-- Allocation probability as a function of reported valuation. -/
  q : ℝ → ℝ
  /-- Monetary payment as a function of reported valuation. -/
  m : ℝ → ℝ

/-- Utility `q(ω) * v - m(ω)` of a risk-neutral buyer with true valuation `v` reporting `ω`. -/
def DirectMechanism.buyerUtility (M : DirectMechanism) (v ω : ℝ) : ℝ := M.q ω * v - M.m ω

/-- Definitional unfolding of `DirectMechanism.buyerUtility`. -/
theorem DirectMechanism.buyerUtility_def (M : DirectMechanism) (v ω : ℝ) :
    M.buyerUtility v ω = M.q ω * v - M.m ω := rfl

/-- Truthful buyer surplus `q(v) * v - m(v)` of a buyer with valuation `v`. -/
def DirectMechanism.buyerSurplus (M : DirectMechanism) (v : ℝ) : ℝ := M.q v * v - M.m v

/-- Definitional unfolding of `DirectMechanism.buyerSurplus`. -/
theorem DirectMechanism.buyerSurplus_def (M : DirectMechanism) (v : ℝ) :
    M.buyerSurplus v = M.q v * v - M.m v := rfl

/-- Individual rationality (IR) on `[0, 1]`. -/
def DirectMechanism.IsIR (M : DirectMechanism) : Prop := ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ M.q v * v - M.m v

/-- Definitional unfolding of `DirectMechanism.IsIR`. -/
theorem DirectMechanism.isIR_def (M : DirectMechanism) :
    M.IsIR = (∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ M.q v * v - M.m v) := rfl

/-- Incentive compatibility (IC) on `[0, 1]`. -/
def DirectMechanism.IsIC (M : DirectMechanism) : Prop :=
  ∀ v ∈ Icc (0 : ℝ) 1, ∀ ω ∈ Icc (0 : ℝ) 1, M.q ω * v - M.m ω ≤ M.q v * v - M.m v

/-- Definitional unfolding of `DirectMechanism.IsIC`. -/
theorem DirectMechanism.isIC_def (M : DirectMechanism) :
    M.IsIC =
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ ω ∈ Icc (0 : ℝ) 1, M.q ω * v - M.m ω ≤ M.q v * v - M.m v) := rfl

/-- Feasibility of a direct mechanism `(q, m)` on `[0, 1]`: `q(v) ∈ [0, 1]`, IR, and IC. -/
def DirectMechanism.IsFeasible (M : DirectMechanism) : Prop :=
  (∀ v ∈ Icc (0 : ℝ) 1, M.q v ∈ Icc (0 : ℝ) 1) ∧ M.IsIR ∧ M.IsIC

/-- Definitional unfolding of `DirectMechanism.IsFeasible`. -/
theorem DirectMechanism.isFeasible_def (M : DirectMechanism) :
    M.IsFeasible = ((∀ v ∈ Icc (0 : ℝ) 1, M.q v ∈ Icc (0 : ℝ) 1) ∧ M.IsIR ∧ M.IsIC) := rfl

/-- A zero-normalized feasible direct mechanism satisfies `M.IsFeasible` and `M.m 0 = 0`. -/
def DirectMechanism.IsZeroNormalized (M : DirectMechanism) : Prop := M.IsFeasible ∧ M.m 0 = 0

/-- Definitional unfolding of `DirectMechanism.IsZeroNormalized`. -/
theorem DirectMechanism.isZeroNormalized_def (M : DirectMechanism) :
    M.IsZeroNormalized = (M.IsFeasible ∧ M.m 0 = 0) := rfl

/-- Expected seller revenue $\mathbb{E}_P[m(\tilde{v})] = \int m(v) \, dP(v)$ under `P`. -/
noncomputable def DirectMechanism.expectedRevenue (M : DirectMechanism) (P : Measure ℝ) : ℝ :=
  ∫ v, M.m v ∂P

/-- Definitional unfolding of `DirectMechanism.expectedRevenue`. -/
theorem DirectMechanism.expectedRevenue_def (M : DirectMechanism) (P : Measure ℝ) :
    M.expectedRevenue P = ∫ v, M.m v ∂P := rfl

private theorem isIC_monotoneOn {M : DirectMechanism} (hIC : M.IsIC) :
    MonotoneOn M.q (Icc (0 : ℝ) 1) := by
  intro u hu w hw huw
  rcases eq_or_lt_of_le huw with rfl | hlt
  · exact le_rfl
  · have hprod : 0 ≤ (M.q w - M.q u) * (w - u) := by linarith [hIC w hw u hu, hIC u hu w hw]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hprod (sub_pos.mpr hlt))

private theorem isIC_surplus_eq_integral {M : DirectMechanism} (hIC : M.IsIC)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    M.buyerSurplus v - M.buyerSurplus 0 = ∫ x in (0 : ℝ)..v, M.q x := by
  have hmono : MonotoneOn M.q (Icc (0 : ℝ) 1) := isIC_monotoneOn hIC
  suffices hzero : |(M.buyerSurplus v - M.buyerSurplus 0) - ∫ x in (0 : ℝ)..v, M.q x| ≤ 0 by
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  obtain ⟨N, hN⟩ := exists_nat_gt (((M.q v - M.q 0) * v) / ε)
  set n : ℕ := N + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let t : ℕ → ℝ := fun k ↦ (k : ℝ) / (n : ℝ) * v
  have ht0 : t 0 = 0 := by simp [t]
  have htn : t n = v := by simp [t, hn_pos.ne']
  have ht_le : ∀ k ≤ n, t k ∈ Icc (0 : ℝ) 1 := fun k hk ↦
    ⟨by positivity [hv.1], (mul_le_of_le_one_left hv.1
      ((div_le_one hn_pos).mpr (by exact_mod_cast hk))).trans hv.2⟩
  have ht_step : ∀ k, t (k + 1) - t k = v / (n : ℝ) := fun k ↦ by simp only [t]; push_cast; ring
  have ht_mono : ∀ k, t k ≤ t (k + 1) := fun k ↦ by linarith [ht_step k, div_nonneg hv.1 hn_pos.le]
  have hint_seg : ∀ k < n, IntervalIntegrable M.q volume (t k) (t (k + 1)) := fun k hk ↦ by
    refine (hmono.mono ?_).intervalIntegrable
    rw [uIcc_of_le (ht_mono k)]
    exact Icc_subset_Icc (ht_le k hk.le).1 (ht_le (k + 1) (Nat.succ_le_of_lt hk)).2
  have hterm_bound : ∀ k ∈ Finset.range n,
      |(M.buyerSurplus (t (k + 1)) - M.buyerSurplus (t k)) - ∫ x in t k..t (k + 1), M.q x| ≤
        (M.q (t (k + 1)) - M.q (t k)) * (v / (n : ℝ)) := by
    intro k hk
    have hk_lt : k < n := Finset.mem_range.mp hk
    have htk := ht_le k hk_lt.le; have htk1 := ht_le (k + 1) (Nat.succ_le_of_lt hk_lt)
    have hU_lo : M.q (t k) * (v / (n : ℝ)) ≤ M.buyerSurplus (t (k + 1)) - M.buyerSurplus (t k) := by
      linarith [hIC (t (k + 1)) htk1 (t k) htk, congrArg (M.q (t k) * ·) (ht_step k),
        M.buyerSurplus_def (t k), M.buyerSurplus_def (t (k + 1))]
    have hU_hi : M.buyerSurplus (t (k + 1)) - M.buyerSurplus (t k) ≤
        M.q (t (k + 1)) * (v / (n : ℝ)) := by
      linarith [hIC (t k) htk (t (k + 1)) htk1, congrArg (M.q (t (k + 1)) * ·) (ht_step k),
        M.buyerSurplus_def (t k), M.buyerSurplus_def (t (k + 1))]
    have hI_lo : M.q (t k) * (v / (n : ℝ)) ≤ ∫ x in t k..t (k + 1), M.q x :=
      (intervalIntegral.integral_mono_on (ht_mono k) intervalIntegrable_const (hint_seg k hk_lt)
        fun x hx ↦ hmono htk ⟨htk.1.trans hx.1, hx.2.trans htk1.2⟩ hx.1).trans'
        (by simp [ht_step k, mul_comm])
    have hI_hi : ∫ x in t k..t (k + 1), M.q x ≤ M.q (t (k + 1)) * (v / (n : ℝ)) :=
      (intervalIntegral.integral_mono_on (ht_mono k) (hint_seg k hk_lt) intervalIntegrable_const
        fun x hx ↦ hmono ⟨htk.1.trans hx.1, hx.2.trans htk1.2⟩ htk1 hx.2).trans_eq
        (by simp [ht_step k, mul_comm])
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hsum : (M.buyerSurplus v - M.buyerSurplus 0) - ∫ x in (0 : ℝ)..v, M.q x =
      ∑ k ∈ Finset.range n, ((M.buyerSurplus (t (k + 1)) - M.buyerSurplus (t k)) -
        ∫ x in t k..t (k + 1), M.q x) := by
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun k ↦ M.buyerSurplus (t k)) n,
      intervalIntegral.sum_integral_adjacent_intervals hint_seg, htn, ht0]
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm_bound).trans ?_)
  rw [← Finset.sum_mul, Finset.sum_range_sub (fun k ↦ M.q (t k)) n, htn, ht0, ← mul_div_assoc,
    div_le_iff₀ hn_pos]
  have hN_lt : (N : ℝ) < (n : ℝ) := by simp only [n]; push_cast; linarith
  nlinarith [(div_lt_iff₀ hε).mp hN]

/-- **Myerson's incentive-compatibility characterization**: `(q, m)` is incentive compatible on
`[0, 1]` iff `q` is non-decreasing on `[0, 1]` and $m(v) = m(0) + q(v)v - \int_0^v q(x) \, dx$ for
all $v \in [0, 1]$. -/
theorem DirectMechanism.isIC_iff_monotoneOn_and_envelope (M : DirectMechanism) :
    M.IsIC ↔
      MonotoneOn M.q (Icc (0 : ℝ) 1) ∧
        ∀ v ∈ Icc (0 : ℝ) 1, M.m v = M.m 0 + M.q v * v - ∫ x in (0 : ℝ)..v, M.q x := by
  constructor
  · intro hIC
    refine ⟨isIC_monotoneOn hIC, fun v hv ↦ ?_⟩
    have hsurp := isIC_surplus_eq_integral hIC hv
    simp only [DirectMechanism.buyerSurplus, mul_zero, zero_sub] at hsurp; linarith
  · rintro ⟨hmono, henv⟩ v hv ω hω
    have hint_0w : IntervalIntegrable M.q volume 0 ω := by
      refine (hmono.mono ?_).intervalIntegrable
      rw [uIcc_of_le hω.1]; exact Icc_subset_Icc le_rfl hω.2
    have hint_wv : IntervalIntegrable M.q volume ω v :=
      (hmono.mono (uIcc_subset_Icc hω hv)).intervalIntegrable
    have hadj : (∫ x in (0 : ℝ)..v, M.q x) - (∫ x in (0 : ℝ)..ω, M.q x) =
        ∫ x in ω..v, M.q x := by
      linarith [intervalIntegral.integral_add_adjacent_intervals hint_0w hint_wv]
    have hdiff : (M.q v * v - M.m v) - (M.q ω * v - M.m ω) = ∫ x in ω..v, (M.q x - M.q ω) := by
      rw [intervalIntegral.integral_sub hint_wv intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, ← hadj, henv v hv, henv ω hω]; ring
    suffices hnonneg : 0 ≤ ∫ x in ω..v, (M.q x - M.q ω) by linarith
    rcases le_total ω v with hwv | hvw
    · exact intervalIntegral.integral_nonneg hwv fun x hx ↦
        sub_nonneg.mpr (hmono hω ⟨hω.1.trans hx.1, hx.2.trans hv.2⟩ hx.1)
    · rw [intervalIntegral.integral_symm v ω, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg hvw fun x hx ↦ ?_
      simp only [neg_sub, sub_nonneg]; exact hmono ⟨hv.1.trans hx.1, hx.2.trans hω.2⟩ hω hx.2

/-- Every feasible mechanism has non-decreasing allocation rule on `[0, 1]`. -/
theorem DirectMechanism.IsFeasible.monotoneOn_q {M : DirectMechanism} (hM : M.IsFeasible) :
    MonotoneOn M.q (Icc (0 : ℝ) 1) := ((M.isIC_iff_monotoneOn_and_envelope).mp hM.2.2).1

/-- Envelope identity for feasible mechanisms on `[0, 1]`. -/
theorem DirectMechanism.IsFeasible.envelope {M : DirectMechanism} (hM : M.IsFeasible)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    M.m v = M.m 0 + M.q v * v - ∫ x in (0 : ℝ)..v, M.q x :=
  ((M.isIC_iff_monotoneOn_and_envelope).mp hM.2.2).2 v hv

/-- Individual rationality forces `M.m 0 ≤ 0` for every feasible mechanism. -/
theorem DirectMechanism.IsFeasible.m_zero_nonpos {M : DirectMechanism} (hM : M.IsFeasible) :
    M.m 0 ≤ 0 := by linarith [hM.2.1 0 ⟨le_rfl, zero_le_one⟩]

/-- Every feasible mechanism has non-decreasing payment rule on `[0, 1]`. -/
theorem DirectMechanism.IsFeasible.monotoneOn_m {M : DirectMechanism} (hM : M.IsFeasible) :
    MonotoneOn M.m (Icc (0 : ℝ) 1) := fun u hu w hw huw ↦ by
  linarith [hM.2.2 u hu w hw, mul_nonneg (sub_nonneg.mpr (hM.monotoneOn_q hu hw huw)) hu.1]

/-- For any feasible mechanism and `v ∈ [0, 1]`, `M.m v ≤ v`. -/
theorem DirectMechanism.IsFeasible.m_le_self {M : DirectMechanism} (hM : M.IsFeasible)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : M.m v ≤ v := by
  nlinarith [hM.2.1 v hv, (hM.1 v hv).2, hv.1]

/-- For any feasible mechanism and `v ∈ [0, 1]`, `M.m v ≤ 1`. -/
theorem DirectMechanism.IsFeasible.m_le_one {M : DirectMechanism} (hM : M.IsFeasible)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : M.m v ≤ 1 := (hM.m_le_self hv).trans hv.2

private theorem monotone_clampIco {f : ℝ → ℝ} (hf : MonotoneOn f (Icc (0 : ℝ) 1))
    {a b : ℝ} (ha : ∀ x ∈ Ico (0 : ℝ) 1, a ≤ f x) (hb : ∀ x ∈ Ico (0 : ℝ) 1, f x ≤ b)
    (hab : a ≤ b) : Monotone (fun x ↦ if x < 0 then a else if x < 1 then f x else b) := by
  intro x y hxy
  by_cases hx0 : x < 0
  · by_cases hy0 : y < 0
    · simp [hx0, hy0]
    · by_cases hy1 : y < 1
      · simp only [hx0, hy0, hy1, ↓reduceIte]; exact ha y ⟨not_lt.mp hy0, hy1⟩
      · simp [hx0, hy0, hy1, hab]
  · have hy0 : ¬ y < 0 := not_lt.mpr ((not_lt.mp hx0).trans hxy)
    by_cases hx1 : x < 1
    · by_cases hy1 : y < 1
      · simp only [hx0, hx1, hy0, hy1, ↓reduceIte]
        exact hf ⟨not_lt.mp hx0, hx1.le⟩ ⟨not_lt.mp hy0, hy1.le⟩ hxy
      · simp only [hx0, hx1, hy0, hy1, ↓reduceIte]; exact hb x ⟨not_lt.mp hx0, hx1⟩
    · simp [hx0, hx1, hy0, not_lt.mpr ((not_lt.mp hx1).trans hxy)]

/-- Every feasible mechanism has integrable payment rule under any `IsUnitDist` measure `P`. -/
theorem DirectMechanism.IsFeasible.integrable_m {M : DirectMechanism} (hM : M.IsFeasible)
    {P : Measure ℝ} (hP : IsUnitDist P) : Integrable M.m P := by
  have := hP.isProbabilityMeasure
  let m0 : ℝ → ℝ := fun v ↦ if v < 0 then M.m 0 else if v < 1 then M.m v else M.m 1
  have hm0_mono : Monotone m0 := monotone_clampIco hM.monotoneOn_m
    (fun x hx ↦ hM.monotoneOn_m ⟨le_rfl, zero_le_one⟩ ⟨hx.1, hx.2.le⟩ hx.1)
    (fun x hx ↦ hM.monotoneOn_m ⟨hx.1, hx.2.le⟩ ⟨zero_le_one, le_rfl⟩ hx.2.le)
    (hM.monotoneOn_m ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one)
  let mExt : ℝ → ℝ := fun v ↦ if v = 1 then M.m 1 else m0 v
  have hmExt_meas : Measurable mExt :=
    measurable_const.piecewise (measurableSet_singleton 1) hm0_mono.measurable
  have hmExt_int : Integrable mExt P := by
    refine (integrable_const (max |M.m 0| |M.m 1|)).mono' hmExt_meas.aestronglyMeasurable
      (.of_forall fun v ↦ ?_)
    by_cases hv1 : v = 1
    · simp [mExt, hv1, Real.norm_eq_abs]
    · simp only [mExt, hv1, ↓reduceIte]
      have hlo : M.m 0 ≤ m0 v := (hm0_mono (min_le_left v (-1))).trans'
        (by simp [m0, show min v (-1) < 0 by linarith [min_le_right v (-1)]])
      have hhi : m0 v ≤ M.m 1 := (hm0_mono (le_max_left v 1)).trans_eq
        (by simp [m0, show ¬ max v 1 < 0 by linarith [le_max_right v 1],
          show ¬ max v 1 < 1 by linarith [le_max_right v 1]])
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [le_abs_self (-M.m 0), abs_neg (M.m 0), le_max_left |M.m 0| |M.m 1|],
        by linarith [le_abs_self (M.m 1), le_max_right |M.m 0| |M.m 1|]⟩
  refine hmExt_int.congr (hP.ae_mem_Icc.mono fun v hv ↦ ?_)
  rcases eq_or_lt_of_le hv.2 with rfl | hv1
  · simp [mExt]
  · simp [mExt, hv1.ne, m0, not_lt.mpr hv.1, hv1]

/-- Zero-normalized version of a direct mechanism `M`, setting
$m_0(v) = q(v)v - \int_0^v q(x) \, dx$ so that $m_0(0) = 0$. -/
noncomputable def DirectMechanism.zeroNormalize (M : DirectMechanism) : DirectMechanism where
  q := M.q
  m v := M.q v * v - ∫ x in (0 : ℝ)..v, M.q x

/-- Definitional unfolding of `DirectMechanism.zeroNormalize`. -/
theorem DirectMechanism.zeroNormalize_def (M : DirectMechanism) :
    M.zeroNormalize = ⟨M.q, fun v ↦ M.q v * v - ∫ x in (0 : ℝ)..v, M.q x⟩ := rfl

/-- Normalizing a feasible mechanism yields a zero-normalized feasible mechanism. -/
theorem DirectMechanism.IsFeasible.isZeroNormalized_zeroNormalize {M : DirectMechanism}
    (hM : M.IsFeasible) : M.zeroNormalize.IsZeroNormalized := by
  refine ⟨⟨hM.1, fun v hv ↦ ?_, ?_⟩, by simp [DirectMechanism.zeroNormalize]⟩
  · simp only [DirectMechanism.zeroNormalize]
    linarith [intervalIntegral.integral_nonneg (μ := volume) hv.1
      fun x hx ↦ (hM.1 x ⟨hx.1, hx.2.trans hv.2⟩).1]
  · rw [DirectMechanism.isIC_iff_monotoneOn_and_envelope]
    exact ⟨hM.monotoneOn_q, fun _ _ ↦ by simp [DirectMechanism.zeroNormalize]⟩

/-- Setting `m(0) = 0` weakly increases payment pointwise on `[0, 1]`. -/
theorem DirectMechanism.IsFeasible.m_le_zeroNormalize {M : DirectMechanism} (hM : M.IsFeasible)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : M.m v ≤ M.zeroNormalize.m v := by
  rw [hM.envelope hv]; simp only [DirectMechanism.zeroNormalize]; linarith [hM.m_zero_nonpos]

/-- Setting `m(0) = 0` weakly increases expected seller revenue under every `IsUnitDist` `P`. -/
theorem DirectMechanism.IsFeasible.expectedRevenue_le_zeroNormalize {M : DirectMechanism}
    (hM : M.IsFeasible) {P : Measure ℝ} (hP : IsUnitDist P) :
    M.expectedRevenue P ≤ M.zeroNormalize.expectedRevenue P :=
  integral_mono_ae (hM.integrable_m hP) (hM.isZeroNormalized_zeroNormalize.1.integrable_m hP)
    (hP.ae_mem_Icc.mono fun _ hv ↦ hM.m_le_zeroNormalize hv)

/-- For a zero-normalized feasible mechanism, buyer surplus equals $\int_0^v q(x) \, dx$ on
`[0, 1]`. -/
theorem DirectMechanism.IsZeroNormalized.buyerSurplus_eq_integral {M : DirectMechanism}
    (hM : M.IsZeroNormalized) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    M.buyerSurplus v = ∫ x in (0 : ℝ)..v, M.q x := by
  have henv := hM.1.envelope hv
  rw [hM.2, zero_add] at henv; rw [DirectMechanism.buyerSurplus]; linarith

/-- For a zero-normalized feasible mechanism and `v ∈ [0, 1]`, `0 ≤ M.m v`. -/
theorem DirectMechanism.IsZeroNormalized.m_nonneg {M : DirectMechanism}
    (hM : M.IsZeroNormalized) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : 0 ≤ M.m v := by
  rw [← hM.2]; exact hM.1.monotoneOn_m ⟨le_rfl, zero_le_one⟩ hv hv.1

/-- For a zero-normalized feasible mechanism and `v ∈ [0, 1]`, `M.m v ∈ [0, v]`. -/
theorem DirectMechanism.IsZeroNormalized.m_mem_Icc {M : DirectMechanism}
    (hM : M.IsZeroNormalized) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : M.m v ∈ Icc 0 v :=
  ⟨hM.m_nonneg hv, hM.1.m_le_self hv⟩

/-- Deterministic posted-price mechanism at price `p`. -/
noncomputable def postedPriceMech (p : ℝ) : DirectMechanism where
  q v := if p ≤ v then 1 else 0
  m v := if p ≤ v then p else 0

/-- Allocation rule of `postedPriceMech`. -/
@[simp]
theorem postedPriceMech_q (p v : ℝ) : (postedPriceMech p).q v = if p ≤ v then 1 else 0 := rfl

/-- Payment rule of `postedPriceMech`. -/
@[simp]
theorem postedPriceMech_m (p v : ℝ) : (postedPriceMech p).m v = if p ≤ v then p else 0 := rfl

/-- Buyer surplus under `postedPriceMech p` is `max (v - p) 0`. -/
theorem buyerSurplus_postedPriceMech (p v : ℝ) :
    (postedPriceMech p).buyerSurplus v = max (v - p) 0 := by
  simp only [DirectMechanism.buyerSurplus, postedPriceMech]
  split_ifs with hpv
  · rw [one_mul, max_eq_left (sub_nonneg.mpr hpv)]
  · rw [zero_mul, sub_zero, max_eq_right (sub_nonpos.mpr (le_of_not_ge hpv))]

/-- For every `p ∈ [0, 1]`, `postedPriceMech p` is a zero-normalized feasible direct mechanism. -/
theorem isZeroNormalized_postedPriceMech {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    (postedPriceMech p).IsZeroNormalized := by
  refine ⟨⟨fun v _ ↦ by simp only [postedPriceMech]; split_ifs <;> simp, fun v _ ↦ ?_,
    fun v _ ω _ ↦ ?_⟩, ?_⟩
  · have hsurp := buyerSurplus_postedPriceMech p v
    rw [DirectMechanism.buyerSurplus] at hsurp; linarith [le_max_right (v - p) 0]
  · have hsurp := buyerSurplus_postedPriceMech p v
    rw [DirectMechanism.buyerSurplus] at hsurp; rw [hsurp]; simp only [postedPriceMech]
    split_ifs
    · rw [one_mul]; exact le_max_left (v - p) 0
    · simp [le_max_right (v - p) 0]
  · simp only [postedPriceMech]; split_ifs with hp0
    · exact le_antisymm hp0 hp.1
    · rfl

/-- Expected revenue of `postedPriceMech p` under `P` equals `postedRevenue P p`. -/
theorem expectedRevenue_postedPriceMech (p : ℝ) (P : Measure ℝ) :
    (postedPriceMech p).expectedRevenue P = postedRevenue P p := by
  rw [DirectMechanism.expectedRevenue, postedRevenue_eq_integral_indicator]
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  simp only [postedPriceMech]; split_ifs with hpv
  · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hpv), Pi.one_apply, mul_one]
  · rw [Set.indicator_of_notMem (Set.mem_Ici.mp.mt hpv), mul_zero]

/-- Randomized-price mechanism induced by a price distribution `Q` on `ℝ`. -/
noncomputable def randomizedPriceMech (Q : Measure ℝ) : DirectMechanism where
  q v := Q.real (Iic v)
  m v := ∫ p in Iic v, p ∂Q

/-- Allocation rule of `randomizedPriceMech`. -/
@[simp]
theorem randomizedPriceMech_q (Q : Measure ℝ) (v : ℝ) :
    (randomizedPriceMech Q).q v = Q.real (Iic v) := rfl

/-- Payment rule of `randomizedPriceMech`. -/
@[simp]
theorem randomizedPriceMech_m (Q : Measure ℝ) (v : ℝ) :
    (randomizedPriceMech Q).m v = ∫ p in Iic v, p ∂Q := rfl

private theorem buyerUtility_randomizedPriceMech {Q : Measure ℝ} (hQ : IsUnitDist Q) (v ω : ℝ) :
    (randomizedPriceMech Q).buyerUtility v ω = ∫ p, (Iic ω).indicator (fun p ↦ v - p) p ∂Q := by
  have := hQ.isProbabilityMeasure
  have hp_int : Integrable (fun p : ℝ ↦ p) Q := hQ.integrable_id
  have h1 : Q.real (Iic ω) * v = ∫ p, (Iic ω).indicator (fun _ ↦ v) p ∂Q := by
    rw [integral_indicator measurableSet_Iic]; simp [mul_comm]
  rw [DirectMechanism.buyerUtility, randomizedPriceMech_q, randomizedPriceMech_m, h1,
    ← integral_indicator measurableSet_Iic,
    ← integral_sub ((integrable_const v).indicator measurableSet_Iic)
      (hp_int.indicator measurableSet_Iic)]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  by_cases hpw : p ≤ ω
  · simp [Set.indicator_of_mem (Set.mem_Iic.mpr hpw)]
  · simp [Set.indicator_of_notMem (Set.mem_Iic.mp.mt hpw)]

/-- Buyer surplus under `randomizedPriceMech Q` equals $\int \max(v - p, 0) \, dQ(p)$. -/
theorem buyerSurplus_randomizedPriceMech {Q : Measure ℝ} (hQ : IsUnitDist Q) (v : ℝ) :
    (randomizedPriceMech Q).buyerSurplus v = ∫ p, max (v - p) 0 ∂Q := by
  have h := buyerUtility_randomizedPriceMech hQ v v
  rw [DirectMechanism.buyerUtility] at h; rw [DirectMechanism.buyerSurplus, h]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  by_cases hpv : p ≤ v
  · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hpv), max_eq_left (sub_nonneg.mpr hpv)]
  · rw [Set.indicator_of_notMem (Set.mem_Iic.mp.mt hpv),
      max_eq_right (sub_nonpos.mpr (le_of_not_ge hpv))]

/-- Every distribution `Q` supported on `[0, 1]` induces a zero-normalized feasible
randomized-price mechanism. -/
theorem isZeroNormalized_randomizedPriceMech {Q : Measure ℝ} (hQ : IsUnitDist Q) :
    (randomizedPriceMech Q).IsZeroNormalized := by
  have := hQ.isProbabilityMeasure
  refine ⟨⟨fun v _ ↦ ⟨measureReal_nonneg,
    (measureReal_mono (subset_univ (Iic v))).trans_eq probReal_univ⟩, fun v _ ↦ ?_,
    fun v _ ω _ ↦ ?_⟩, ?_⟩
  · have hsurp := buyerSurplus_randomizedPriceMech hQ v
    rw [DirectMechanism.buyerSurplus] at hsurp; rw [hsurp]
    exact integral_nonneg fun p ↦ le_max_right (v - p) 0
  · have hu_w := buyerUtility_randomizedPriceMech hQ v ω
    have hu_v := buyerSurplus_randomizedPriceMech hQ v
    rw [DirectMechanism.buyerUtility] at hu_w; rw [DirectMechanism.buyerSurplus] at hu_v
    rw [hu_w, hu_v]
    refine integral_mono (((integrable_const v).sub hQ.integrable_id).indicator measurableSet_Iic)
      (((integrable_const v).sub hQ.integrable_id).sup (integrable_const 0)) fun p ↦ ?_
    by_cases hpw : p ≤ ω
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hpw)]; exact le_max_left (v - p) 0
    · rw [Set.indicator_of_notMem (Set.mem_Iic.mp.mt hpw)]; exact le_max_right (v - p) 0
  · rw [randomizedPriceMech_m, ← integral_indicator measurableSet_Iic]
    have hae : ∀ᵐ p ∂Q, (Iic (0 : ℝ)).indicator (fun p ↦ p) p = 0 := by
      filter_upwards [hQ.ae_mem_Icc] with p hp
      by_cases hp0 : p ≤ 0
      · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hp0), le_antisymm hp0 hp.1]
      · rw [Set.indicator_of_notMem (Set.mem_Iic.mp.mt hp0)]
    simpa using integral_congr_ae hae

/-- **Fubini revenue identity for randomized pricing**: for `Q` and `P` supported on `[0, 1]`,
the expected seller revenue of `randomizedPriceMech Q` equals $\int \mathcal{R}_P(p) \, dQ(p)$. -/
theorem expectedRevenue_randomizedPriceMech {Q P : Measure ℝ}
    (hQ : IsUnitDist Q) (hP : IsUnitDist P) :
    (randomizedPriceMech Q).expectedRevenue P = ∫ p, postedRevenue P p ∂Q := by
  have := hQ.isProbabilityMeasure; have := hP.isProbabilityMeasure
  let g : ℝ → ℝ → ℝ := fun v p ↦ if p ≤ v then p else 0
  have hg_eq : uncurry g = {z : ℝ × ℝ | z.2 ≤ z.1}.indicator (fun z ↦ z.2) := by
    funext ⟨v, p⟩
    by_cases hpv : p ≤ v
    · simp only [uncurry_apply_pair, g, hpv, ↓reduceIte]
      rw [Set.indicator_of_mem (show (v, p) ∈ {z : ℝ × ℝ | z.2 ≤ z.1} from hpv)]
    · simp only [uncurry_apply_pair, g, hpv, ↓reduceIte]
      rw [Set.indicator_of_notMem (show (v, p) ∉ {z : ℝ × ℝ | z.2 ≤ z.1} from hpv)]
  have hg_int : Integrable (uncurry g) (P.prod Q) := by
    refine (integrable_const (1 : ℝ)).mono'
      (hg_eq ▸ measurable_snd.indicator
        (measurableSet_le measurable_snd measurable_fst)).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hQ.ae_mem_Icc] with ⟨v, p⟩ hp
    simp only [uncurry_apply_pair, g]; split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg hp.1]; exact hp.2
    · simp
  have hlhs : (∫ v, (∫ p, g v p ∂Q) ∂P) = (randomizedPriceMech Q).expectedRevenue P := by
    rw [DirectMechanism.expectedRevenue]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    rw [randomizedPriceMech_m, ← integral_indicator measurableSet_Iic]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [g]; split_ifs with hpv
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hpv)]
    · rw [Set.indicator_of_notMem (Set.mem_Iic.mp.mt hpv)]
  have hrhs : (∫ p, (∫ v, g v p ∂P) ∂Q) = ∫ p, postedRevenue P p ∂Q := by
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    rw [postedRevenue_eq_integral_indicator]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    simp only [g]; split_ifs with hpv
    · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hpv), Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem (Set.mem_Ici.mp.mt hpv), mul_zero]
  exact hlhs.symm.trans ((MeasureTheory.integral_integral_swap hg_int).trans hrhs)

/-- **Randomized-pricing dominance via Stieltjes regularization**: every feasible direct mechanism
`M` is dominated pointwise in allocation and payment on `[0, 1]` by `randomizedPriceMech Q` for
some distribution `Q` supported on `[0, 1]`. -/
theorem exists_isUnitDist_randomizedPriceMech_ge {M : DirectMechanism} (hM : M.IsFeasible) :
    ∃ Q, IsUnitDist Q ∧
      (∀ v ∈ Icc (0 : ℝ) 1, M.q v ≤ (randomizedPriceMech Q).q v) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, M.m v ≤ (randomizedPriceMech Q).m v) ∧
      (∀ P, IsUnitDist P → M.expectedRevenue P ≤ (randomizedPriceMech Q).expectedRevenue P) := by
  let qExt : ℝ → ℝ := fun x ↦ if x < 0 then 0 else if x < 1 then M.q x else 1
  have hqExt_mono : Monotone qExt := monotone_clampIco hM.monotoneOn_q
    (fun x hx ↦ (hM.1 x ⟨hx.1, hx.2.le⟩).1) (fun x hx ↦ (hM.1 x ⟨hx.1, hx.2.le⟩).2) zero_le_one
  let F : StieltjesFunction ℝ := hqExt_mono.stieltjesFunction
  have hF_apply : ∀ x, F x = Function.rightLim qExt x := fun _ ↦ rfl
  have hF_lt_zero : ∀ x < 0, F x = 0 := fun x hx ↦ by
    rw [hF_apply]; refine rightLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hx] with y hy; simp [qExt, hy.2]
  have hF_one_le : ∀ x, 1 ≤ x → F x = 1 := fun x hx ↦ by
    rw [hF_apply]; refine rightLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp [qExt, not_lt.mpr (zero_le_one.trans (hx.trans hy.le)), not_lt.mpr (hx.trans hy.le)]
  have hF_bot : Tendsto F atBot (𝓝 0) := tendsto_const_nhds.congr'
    (by filter_upwards [Iio_mem_atBot (0 : ℝ)] with x hx using (hF_lt_zero x hx).symm)
  have hF_top : Tendsto F atTop (𝓝 1) := tendsto_const_nhds.congr'
    (by filter_upwards [Ici_mem_atTop (1 : ℝ)] with x hx using (hF_one_le x hx).symm)
  have hF_nonneg : ∀ x, 0 ≤ F x := fun x ↦
    (by simp only [qExt]; split_ifs with h0 h1
        · exact le_rfl
        · exact (hM.1 x ⟨not_lt.mp h0, h1.le⟩).1
        · exact zero_le_one : 0 ≤ qExt x).trans (hqExt_mono.le_rightLim le_rfl)
  let Q : Measure ℝ := F.measure
  have hQ_Iio : Q (Iio 0) = 0 := by
    have hleft0 : Function.leftLim F 0 = 0 := leftLim_eq_of_tendsto (tendsto_const_nhds.congr'
      (by filter_upwards [self_mem_nhdsWithin] with x hx using (hF_lt_zero x hx).symm))
    rw [StieltjesFunction.measure_Iio F hF_bot 0, hleft0, sub_zero, ENNReal.ofReal_zero]
  have hQ_Ioi : Q (Ioi 1) = 0 := by
    rw [StieltjesFunction.measure_Ioi F hF_top 1, hF_one_le 1 le_rfl, sub_self, ENNReal.ofReal_zero]
  have hQ_unit : IsUnitDist Q :=
    ⟨F.isProbabilityMeasure hF_bot hF_top, measure_mono_null
      (fun x hx ↦ by rwa [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hx)
      (measure_union_null hQ_Iio hQ_Ioi)⟩
  have hQ_Iic : ∀ v, (randomizedPriceMech Q).q v = F v := fun v ↦ by
    rw [randomizedPriceMech_q, measureReal_def, StieltjesFunction.measure_Iic F hF_bot v,
      sub_zero, ENNReal.toReal_ofReal (hF_nonneg v)]
  have hq_le : ∀ v ∈ Icc (0 : ℝ) 1, M.q v ≤ (randomizedPriceMech Q).q v := fun v hv ↦ by
    rw [hQ_Iic]
    rcases lt_or_eq_of_le hv.2 with hv1 | rfl
    · rw [show M.q v = qExt v by simp [qExt, not_lt.mpr hv.1, hv1], hF_apply]
      exact hqExt_mono.le_rightLim le_rfl
    · rw [hF_one_le 1 le_rfl]; exact (hM.1 1 hv).2
  have hint_eq : ∀ v ∈ Icc (0 : ℝ) 1,
      ∫ x in (0 : ℝ)..v, (randomizedPriceMech Q).q x = ∫ x in (0 : ℝ)..v, M.q x := fun v hv ↦ by
    rw [intervalIntegral.integral_of_le hv.1, intervalIntegral.integral_of_le hv.1]
    have hae : ∀ᵐ x ∂volume, x ∉ ({x : ℝ | ¬ ContinuousAt qExt x} ∪ {1}) :=
      measure_eq_zero_iff_ae_notMem.mp
        ((hqExt_mono.countable_not_continuousAt.union (countable_singleton 1)).measure_zero volume)
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioc] with x hx_cont hx_Ioc
    rw [mem_union, not_or, Set.mem_ofPred_eq, not_not, mem_singleton_iff] at hx_cont
    rw [hQ_Iic, hF_apply, hx_cont.1.continuousWithinAt.rightLim_eq]
    simp [qExt, not_lt.mpr hx_Ioc.1.le, lt_of_le_of_ne (hx_Ioc.2.trans hv.2) hx_cont.2]
  have hm_le : ∀ v ∈ Icc (0 : ℝ) 1, M.m v ≤ (randomizedPriceMech Q).m v := fun v hv ↦ by
    have hQ_zn := isZeroNormalized_randomizedPriceMech hQ_unit
    have henv_Q := hQ_zn.1.envelope hv
    rw [hQ_zn.2, zero_add, hint_eq v hv] at henv_Q; rw [hM.envelope hv, henv_Q]
    linarith [mul_le_mul_of_nonneg_right (hq_le v hv) hv.1, hM.m_zero_nonpos]
  exact ⟨Q, hQ_unit, hq_le, hm_le, fun P hP ↦
    integral_mono_ae (hM.integrable_m hP)
      ((isZeroNormalized_randomizedPriceMech hQ_unit).1.integrable_m hP)
      (hP.ae_mem_Icc.mono hm_le)⟩

/-- **Monopoly pricing bound**: for every feasible direct mechanism `M` and every valuation
distribution `P` supported on `[0, 1]`, `M.expectedRevenue P ≤ maxPostedRevenue P`. -/
theorem DirectMechanism.expectedRevenue_le_maxPostedRevenue {M : DirectMechanism}
    (hM : M.IsFeasible) {P : Measure ℝ} (hP : IsUnitDist P) :
    M.expectedRevenue P ≤ maxPostedRevenue P := by
  have := hP.isProbabilityMeasure
  obtain ⟨Q, hQ, -, -, hrev⟩ := exists_isUnitDist_randomizedPriceMech_ge hM
  have := hQ.isProbabilityMeasure
  calc
    M.expectedRevenue P ≤ (randomizedPriceMech Q).expectedRevenue P := hrev P hP
    _ = ∫ p, postedRevenue P p ∂Q := expectedRevenue_randomizedPriceMech hQ hP
    _ ≤ ∫ _, maxPostedRevenue P ∂Q :=
        integral_mono_ae (integrable_postedRevenue hQ P) (integrable_const _)
          (hQ.ae_mem_Icc.mono fun _ hp ↦ le_maxPostedRevenue P hp)
    _ = maxPostedRevenue P := by simp

/-- Under a known valuation distribution `P` supported on `[0, 1]`, `maxPostedRevenue P` is the
attained maximum of `M.expectedRevenue P` over all feasible direct mechanisms `M`. -/
theorem isGreatest_expectedRevenue_feasible {P : Measure ℝ} (hP : IsUnitDist P) :
    IsGreatest ((fun M : DirectMechanism ↦ M.expectedRevenue P) '' {M | M.IsFeasible})
      (maxPostedRevenue P) := by
  have := hP.isProbabilityMeasure
  obtain ⟨p, hp, hgr⟩ := exists_isGreatest_postedRevenue P
  refine ⟨⟨postedPriceMech p, (isZeroNormalized_postedPriceMech hp).1, ?_⟩, ?_⟩
  · dsimp only; rw [expectedRevenue_postedPriceMech, hgr.csSup_eq.symm]; rfl
  · rintro _ ⟨M, hM, rfl⟩; exact DirectMechanism.expectedRevenue_le_maxPostedRevenue hM hP

/-! ### 5. Robust optimization (RO) and robust satisficing (RS) objectives -/

/-- Worst-case expected seller revenue of `M` over `wassersteinBall P₀ r`. -/
noncomputable def roWorstCaseRev (P₀ : Measure ℝ) (r : ℝ) (M : DirectMechanism) : ℝ :=
  sInf ((fun P ↦ M.expectedRevenue P) '' wassersteinBall P₀ r)

/-- Definitional unfolding of `roWorstCaseRev`. -/
theorem roWorstCaseRev_def (P₀ : Measure ℝ) (r : ℝ) (M : DirectMechanism) :
    roWorstCaseRev P₀ r M = sInf ((fun P ↦ M.expectedRevenue P) '' wassersteinBall P₀ r) := rfl

/-- Optimal worst-case expected revenue $\Pi_{RO}^*(r)$ in the robust optimization problem. -/
noncomputable def roOptimalRev (P₀ : Measure ℝ) (r : ℝ) : ℝ :=
  sSup (roWorstCaseRev P₀ r '' {M | M.IsFeasible})

/-- Definitional unfolding of `roOptimalRev`. -/
theorem roOptimalRev_def (P₀ : Measure ℝ) (r : ℝ) :
    roOptimalRev P₀ r = sSup (roWorstCaseRev P₀ r '' {M | M.IsFeasible}) := rfl

/-- Feasibility of `(M, k)` in the robust satisficing problem with reference `P₀` and target `τ`. -/
def IsRSFeasible (P₀ : Measure ℝ) (τ : ℝ) (M : DirectMechanism) (k : ℝ) : Prop :=
  M.IsFeasible ∧ 0 < k ∧
    ∀ P, IsUnitDist P → τ - M.expectedRevenue P ≤ k * wassersteinDist P P₀

/-- Definitional unfolding of `IsRSFeasible`. -/
theorem isRSFeasible_def (P₀ : Measure ℝ) (τ : ℝ) (M : DirectMechanism) (k : ℝ) :
    IsRSFeasible P₀ τ M k =
      (M.IsFeasible ∧ 0 < k ∧
        ∀ P, IsUnitDist P → τ - M.expectedRevenue P ≤ k * wassersteinDist P P₀) := rfl

/-- Characterization of `IsRSFeasible`. -/
@[simp, grind =]
theorem isRSFeasible_iff {P₀ : Measure ℝ} {τ : ℝ} {M : DirectMechanism} {k : ℝ} :
    IsRSFeasible P₀ τ M k ↔
      M.IsFeasible ∧ 0 < k ∧
        ∀ P, IsUnitDist P → τ - M.expectedRevenue P ≤ k * wassersteinDist P P₀ := Iff.rfl

/-- Optimal fragility $k_{RS}^*$ in the robust satisficing problem across feasible mechanisms. -/
noncomputable def rsOptimalFragility (P₀ : Measure ℝ) (τ : ℝ) : ℝ :=
  sInf {k : ℝ | ∃ M, IsRSFeasible P₀ τ M k}

/-- Definitional unfolding of `rsOptimalFragility`. -/
theorem rsOptimalFragility_def (P₀ : Measure ℝ) (τ : ℝ) :
    rsOptimalFragility P₀ τ = sInf {k : ℝ | ∃ M, IsRSFeasible P₀ τ M k} := rfl

/-- Feasibility of deterministic posted price `p ∈ [0, 1]` and fragility `k > 0` in the
posted-price robust satisficing problem. -/
def IsRSPPFeasible (P₀ : Measure ℝ) (τ p k : ℝ) : Prop :=
  p ∈ Icc (0 : ℝ) 1 ∧ 0 < k ∧
    ∀ P, IsUnitDist P → τ - postedRevenue P p ≤ k * wassersteinDist P P₀

/-- Definitional unfolding of `IsRSPPFeasible`. -/
theorem isRSPPFeasible_def (P₀ : Measure ℝ) (τ p k : ℝ) :
    IsRSPPFeasible P₀ τ p k =
      (p ∈ Icc (0 : ℝ) 1 ∧ 0 < k ∧
        ∀ P, IsUnitDist P → τ - postedRevenue P p ≤ k * wassersteinDist P P₀) := rfl

/-- Characterization of `IsRSPPFeasible`. -/
@[simp, grind =]
theorem isRSPPFeasible_iff {P₀ : Measure ℝ} {τ p k : ℝ} :
    IsRSPPFeasible P₀ τ p k ↔
      p ∈ Icc (0 : ℝ) 1 ∧ 0 < k ∧
        ∀ P, IsUnitDist P → τ - postedRevenue P p ≤ k * wassersteinDist P P₀ := Iff.rfl

/-- Optimal fragility $k_{RS}^{PP}$ in the deterministic posted-price robust satisficing problem. -/
noncomputable def rsPPOptimalFragility (P₀ : Measure ℝ) (τ : ℝ) : ℝ :=
  sInf {k : ℝ | ∃ p, IsRSPPFeasible P₀ τ p k}

/-- Definitional unfolding of `rsPPOptimalFragility`. -/
theorem rsPPOptimalFragility_def (P₀ : Measure ℝ) (τ : ℝ) :
    rsPPOptimalFragility P₀ τ = sInf {k : ℝ | ∃ p, IsRSPPFeasible P₀ τ p k} := rfl

/-- For `p ∈ [0, 1]`, `(postedPriceMech p, k)` is RS-feasible iff `(p, k)` is RS-PP-feasible. -/
theorem isRSFeasible_postedPriceMech_iff {P₀ : Measure ℝ} {τ p k : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    IsRSFeasible P₀ τ (postedPriceMech p) k ↔ IsRSPPFeasible P₀ τ p k := by
  simp only [isRSFeasible_iff, isRSPPFeasible_iff, hp, (isZeroNormalized_postedPriceMech hp).1,
    true_and]
  refine and_congr_right fun _ ↦ forall₂_congr fun P hP ↦ ?_
  have := hP.isProbabilityMeasure; rw [expectedRevenue_postedPriceMech]

/-- Every RS-PP-feasible pair `(p, k)` yields an RS-feasible `(postedPriceMech p, k)`. -/
theorem IsRSPPFeasible.isRSFeasible {P₀ : Measure ℝ} {τ p k : ℝ} (h : IsRSPPFeasible P₀ τ p k) :
    IsRSFeasible P₀ τ (postedPriceMech p) k := (isRSFeasible_postedPriceMech_iff h.1).mpr h

/-- Zero-normalizing an RS-feasible mechanism preserves RS-feasibility at fragility `k`. -/
theorem IsRSFeasible.zeroNormalize {P₀ : Measure ℝ} {τ : ℝ} {M : DirectMechanism} {k : ℝ}
    (h : IsRSFeasible P₀ τ M k) : IsRSFeasible P₀ τ M.zeroNormalize k := by
  refine ⟨DirectMechanism.IsFeasible.isZeroNormalized_zeroNormalize h.1 |>.1, h.2.1, fun P hP ↦ ?_⟩
  linarith [h.2.2 P hP, DirectMechanism.IsFeasible.expectedRevenue_le_zeroNormalize h.1 hP]

/-- **Necessary reference-revenue condition for RS feasibility**: `τ ≤ M.expectedRevenue P₀`. -/
theorem IsRSFeasible.le_expectedRevenue_ref {P₀ : Measure ℝ} {τ : ℝ} {M : DirectMechanism} {k : ℝ}
    (h : IsRSFeasible P₀ τ M k) (hP₀ : IsUnitDist P₀) : τ ≤ M.expectedRevenue P₀ := by
  have h0 := h.2.2 P₀ hP₀
  rw [wassersteinDist_self, mul_zero] at h0; linarith

/-- **Necessary monopoly-revenue condition for RS feasibility**: `τ ≤ maxPostedRevenue P₀`. -/
theorem IsRSFeasible.le_maxPostedRevenue_ref {P₀ : Measure ℝ} {τ : ℝ} {M : DirectMechanism} {k : ℝ}
    (h : IsRSFeasible P₀ τ M k) (hP₀ : IsUnitDist P₀) : τ ≤ maxPostedRevenue P₀ :=
  (h.le_expectedRevenue_ref hP₀).trans (DirectMechanism.expectedRevenue_le_maxPostedRevenue h.1 hP₀)

/-- Necessary monopoly-revenue condition for deterministic posted-price RS feasibility. -/
theorem IsRSPPFeasible.le_maxPostedRevenue_ref {P₀ : Measure ℝ} {τ p k : ℝ}
    (h : IsRSPPFeasible P₀ τ p k) (hP₀ : IsUnitDist P₀) : τ ≤ maxPostedRevenue P₀ :=
  h.isRSFeasible.le_maxPostedRevenue_ref hP₀

/-- Whenever an RS-PP solution exists, `rsOptimalFragility P₀ τ ≤ rsPPOptimalFragility P₀ τ`. -/
theorem rsOptimalFragility_le_rsPPOptimalFragility {P₀ : Measure ℝ} {τ : ℝ}
    (hne : {k : ℝ | ∃ p, IsRSPPFeasible P₀ τ p k}.Nonempty) :
    rsOptimalFragility P₀ τ ≤ rsPPOptimalFragility P₀ τ := by
  refine csInf_le_csInf ⟨0, ?_⟩ hne ?_
  · rintro k ⟨_, h⟩; exact h.2.1.le
  · rintro k ⟨p, hp⟩; exact ⟨postedPriceMech p, hp.isRSFeasible⟩

end Papers.arxiv_2605_17741
