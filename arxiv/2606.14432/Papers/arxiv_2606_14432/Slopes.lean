module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Cyril Aubin-Frankowski, Giacomo
   Enrico Sodini, Ulisse Stefanelli, "The Brezis-Ekeland-Nayroles principle in metric spaces:
   time-continuous setting", arXiv:2606.14432, https://arxiv.org/abs/2606.14432v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Connected.PathConnected
public import TauCeti.Analysis.GradientFlow.Slope
public import TauCeti.Analysis.GradientFlow.UpperGradient
public import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
public import TauCeti.MeasureTheory.Function.CurveAction.Basic
public import TauCeti.MeasureTheory.Function.MetricDerivative.Basic

import PaperLib.Analysis.GradientFlow.MetricCurveLSC
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.MetricDerivative.ConstantSpeed
import TauCeti.MeasureTheory.Function.MetricDerivative.Reparameterization
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Affine
import TauCeti.Topology.MetricSpace.Arclength.Basic

/-!
# Section 2: Driving Energies, `AC^p` Curves, Slopes, and Strong Upper Gradients

This module formalizes the functional-analytic setting of Section 2 (`\label{sec:setting}`) of
Aubin-Frankowski, Sodini, and Stefanelli (`arXiv:2606.14432`), in Lean with standard axioms.

## Main declarations

* `Papers.«arxiv-2606.14432».effectiveDomain`,
  `Papers.«arxiv-2606.14432».lowerSemicontinuous_of_isCompact_sublevel`,
  `Papers.«arxiv-2606.14432».exists_isMinOn_of_proper_isCompact_sublevel`,
  `Papers.«arxiv-2606.14432».IsDrivingEnergy`: effective domain, pre-normalization consequences of
  compact sublevels, and normalized driving energy predicate.
* `Papers.«arxiv-2606.14432».timeMeasure`, `Papers.«arxiv-2606.14432».MemACp`,
  `Papers.«arxiv-2606.14432».memACp_iff_ac_and_curveAction_ne_top`: `p`-absolutely continuous
  curves, equivalence with `AbsolutelyContinuousOnInterval` plus finite `p`-action, and
  Ambrosio-Gigli-Savaré metric-derivative properties.
* `Papers.«arxiv-2606.14432».localSlope`, `Papers.«arxiv-2606.14432».globalSlope`,
  `Papers.«arxiv-2606.14432».muSlope`, `Papers.«arxiv-2606.14432».domLocalSlope`,
  `Papers.«arxiv-2606.14432».domGlobalSlope`: local, global, and `μ`-slopes, raw `EReal` supremum
  representation on nontrivial path-connected metric spaces, and lower semicontinuity of `muSlope`
  and `globalSlope`.
* `Papers.«arxiv-2606.14432».isStrongUpperGradient_of_global_rpow_slope_le`,
  `Papers.«arxiv-2606.14432».isStrongUpperGradient_muSlope`,
  `Papers.«arxiv-2606.14432».isStrongUpperGradient_globalSlope`: strong upper gradients for
  exponent `q > 1`.
* `Papers.«arxiv-2606.14432».memW11_comp_of_isStrongUpperGradient`,
  `Papers.«arxiv-2606.14432».memW11_comp_of_isStrongUpperGradient_enorm`: `W^{1,1}(0, T)`
  regularity and chain-rule inequality along `AC^p([0, T]; U)` curves.

## Source correspondence

* `(2.2)`-`(2.3)`: `effectiveDomain`, `lowerSemicontinuous_of_isCompact_sublevel`,
  `exists_isMinOn_of_proper_isCompact_sublevel`, `IsDrivingEnergy`.
* `AC^p([0, T]; U)` and AGS Thm. 1.1.2 (lines 369-385): `timeMeasure`, `MemACp`,
  `memACp_iff_ac_and_curveAction_ne_top`, `MemACp.ae_tendsto_metricDerivative`,
  `MemACp.memLp_metricDerivative`, `MemACp.dist_le_integral_metricDerivative`,
  `ae_metricDerivative_le`.
* Local, global, and `μ`-slopes `(2.4)` (lines 388-408): `localSlope`, `globalSlope`, `muSlope`,
  `domLocalSlope`, `domGlobalSlope`, `muSlope_zero_eq_globalSlope`, `muSlope_coe_ereal_eq_iSup`,
  `lowerSemicontinuous_muSlope`, `lowerSemicontinuous_globalSlope`.
* Strong upper gradients, `(2.5)`, and `W^{1,1}(0, T)` regularity (lines 409-433):
  `isStrongUpperGradient_of_global_rpow_slope_le`, `isStrongUpperGradient_muSlope`,
  `isStrongUpperGradient_globalSlope`, `lowerSemicontinuous_localSlope_of_eq_muSlope`,
  `isStrongUpperGradient_localSlope_of_eq_muSlope`,
  `memW11_comp_of_isStrongUpperGradient_enorm`, `memW11_comp_of_isStrongUpperGradient`,
  `memW11_comp_of_isStrongUpperGradient_of_lowerSemicontinuous`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_14432

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Interval

section DrivingEnergy

/-- The effective domain of an extended-real functional `φ : U → EReal`, consisting of all points
where `φ u ≠ ⊤`. -/
def effectiveDomain {U : Type*} (φ : U → EReal) : Set U :=
  {u : U | φ u ≠ ⊤}

/-- Defining equation for `effectiveDomain`. -/
theorem effectiveDomain_def {U : Type*} (φ : U → EReal) :
    effectiveDomain φ = {u : U | φ u ≠ ⊤} := by
  rfl

/-- Membership in `effectiveDomain φ` holds iff `φ u ≠ ⊤`. -/
@[simp, grind =]
theorem mem_effectiveDomain_iff {U : Type*} (φ : U → EReal) (u : U) :
    u ∈ effectiveDomain φ ↔ φ u ≠ ⊤ :=
  Iff.rfl

/-- The effective domain is the countable union of the integer sublevel sets `{u | φ u ≤ n}`. -/
theorem effectiveDomain_eq_iUnion_nat {U : Type*} (φ : U → EReal) :
    effectiveDomain φ = ⋃ n : ℕ, {u : U | φ u ≤ (n : ℝ)} := by
  ext u
  simp only [mem_effectiveDomain_iff, mem_iUnion, mem_ofPred_eq]
  constructor
  · intro htop
    cases h : φ u with
    | bot => exact ⟨0, by simp⟩
    | top => exact absurd h htop
    | coe r =>
      obtain ⟨n, hn⟩ := exists_nat_ge r
      exact ⟨n, by simpa only [EReal.coe_le_coe_iff] using hn⟩
  · rintro ⟨n, hn⟩ htop
    rw [htop] at hn
    exact not_le_of_gt (EReal.coe_lt_top (n : ℝ)) hn

/-- On a Hausdorff space, an `EReal`-valued functional taking no value `⊥` whose real sublevels
`{u | φ u ≤ c}` are all compact is lower semicontinuous. -/
theorem lowerSemicontinuous_of_isCompact_sublevel {U : Type*} [TopologicalSpace U] [T2Space U]
    {φ : U → EReal} (hbot : ∀ u, φ u ≠ ⊥) (hcomp : ∀ c : ℝ, IsCompact {u : U | φ u ≤ c}) :
    LowerSemicontinuous φ := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  change IsClosed {u : U | φ u ≤ y}
  induction y with
  | bot =>
    have hbot' : {u : U | φ u ≤ (⊥ : EReal)} = ∅ := by ext u; simp [hbot u]
    exact hbot' ▸ isClosed_empty
  | coe c => exact (hcomp c).isClosed
  | top =>
    have htop' : {u : U | φ u ≤ (⊤ : EReal)} = univ := by ext u; simp
    exact htop' ▸ isClosed_univ

/-- A proper functional taking no value `⊥` with compact real sublevels on a Hausdorff space
attains its global minimum on `effectiveDomain φ`. -/
theorem exists_isMinOn_of_proper_isCompact_sublevel {U : Type*} [TopologicalSpace U] [T2Space U]
    {φ : U → EReal} (hbot : ∀ u, φ u ≠ ⊥) (hproper : (effectiveDomain φ).Nonempty)
    (hcomp : ∀ c : ℝ, IsCompact {u : U | φ u ≤ c}) :
    ∃ u_min : U, u_min ∈ effectiveDomain φ ∧ ∀ u : U, φ u_min ≤ φ u := by
  have hlsc : LowerSemicontinuous φ := lowerSemicontinuous_of_isCompact_sublevel hbot hcomp
  obtain ⟨u₀, hu₀⟩ := hproper
  let c₀ : ℝ := (φ u₀).toReal
  have hφ₀ : φ u₀ = (c₀ : EReal) := (EReal.coe_toReal hu₀ (hbot u₀)).symm
  let K : Set U := {u : U | φ u ≤ (c₀ : EReal)}
  obtain ⟨u_min, hu_minK, hmin⟩ :=
    (hlsc.lowerSemicontinuousOn K).exists_isMinOn ⟨u₀, le_of_eq hφ₀⟩ (hcomp c₀)
  refine ⟨u_min, ?_, fun u ↦ ?_⟩
  · intro htop
    have hle : φ u_min ≤ (c₀ : EReal) := hu_minK
    rw [htop] at hle
    exact not_le_of_gt (EReal.coe_lt_top c₀) hle
  · by_cases huK : u ∈ K
    · exact hmin huK
    · exact (hu_minK : φ u_min ≤ (c₀ : EReal)).trans (lt_of_not_ge huK).le

/-- Normalized driving energy predicate: all real sublevel sets `{u | φ u ≤ c}` are compact,
`φ` is nonnegative everywhere, and `φ` attains the value `0` at some point. -/
def IsDrivingEnergy {U : Type*} [TopologicalSpace U] (φ : U → EReal) : Prop :=
  (∀ c : ℝ, IsCompact {u : U | φ u ≤ c}) ∧ (∀ u : U, 0 ≤ φ u) ∧ ∃ u : U, φ u = 0

/-- Defining formula for `IsDrivingEnergy`. -/
theorem isDrivingEnergy_def {U : Type*} [TopologicalSpace U] (φ : U → EReal) :
    IsDrivingEnergy φ ↔
      (∀ c : ℝ, IsCompact {u : U | φ u ≤ c}) ∧ (∀ u : U, 0 ≤ φ u) ∧ ∃ u : U, φ u = 0 :=
  Iff.rfl

/-- Characterization of `IsDrivingEnergy`. -/
@[simp, grind =]
theorem isDrivingEnergy_iff {U : Type*} [TopologicalSpace U] (φ : U → EReal) :
    IsDrivingEnergy φ ↔
      (∀ c : ℝ, IsCompact {u : U | φ u ≤ c}) ∧ (∀ u : U, 0 ≤ φ u) ∧ ∃ u : U, φ u = 0 :=
  Iff.rfl

/-- Every real sublevel of a driving energy is compact. -/
theorem IsDrivingEnergy.isCompact_sublevel {U : Type*} [TopologicalSpace U] {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (c : ℝ) : IsCompact {u : U | φ u ≤ c} :=
  hφ.1 c

/-- A driving energy is nonnegative everywhere. -/
theorem IsDrivingEnergy.nonneg {U : Type*} [TopologicalSpace U] {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (u : U) : 0 ≤ φ u :=
  hφ.2.1 u

/-- A driving energy never takes the value `⊥`. -/
theorem IsDrivingEnergy.ne_bot {U : Type*} [TopologicalSpace U] {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (u : U) : φ u ≠ ⊥ :=
  ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (hφ.nonneg u))

/-- A driving energy attains the value `0` at some point. -/
theorem IsDrivingEnergy.exists_eq_zero {U : Type*} [TopologicalSpace U] {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) : ∃ u : U, φ u = 0 :=
  hφ.2.2

/-- The effective domain of a driving energy is nonempty. -/
theorem IsDrivingEnergy.effectiveDomain_nonempty {U : Type*} [TopologicalSpace U] {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) : (effectiveDomain φ).Nonempty := by
  obtain ⟨u, hu⟩ := hφ.exists_eq_zero
  exact ⟨u, by simp [hu]⟩

/-- On a Hausdorff space, every driving energy is lower semicontinuous. -/
theorem IsDrivingEnergy.lowerSemicontinuous {U : Type*} [TopologicalSpace U] [T2Space U]
    {φ : U → EReal} (hφ : IsDrivingEnergy φ) : LowerSemicontinuous φ :=
  lowerSemicontinuous_of_isCompact_sublevel hφ.ne_bot hφ.isCompact_sublevel

/-- On a Hausdorff measurable space where open sets are measurable, the effective domain of a
driving energy is measurable. -/
theorem IsDrivingEnergy.measurableSet_effectiveDomain {U : Type*} [TopologicalSpace U] [T2Space U]
    [MeasurableSpace U] [OpensMeasurableSpace U] {φ : U → EReal} (hφ : IsDrivingEnergy φ) :
    MeasurableSet (effectiveDomain φ) := by
  rw [effectiveDomain_eq_iUnion_nat]
  exact MeasurableSet.iUnion fun n ↦ (hφ.isCompact_sublevel n).isClosed.measurableSet

/-- On a Hausdorff measurable space where open sets are measurable, a driving energy is
measurable. -/
theorem IsDrivingEnergy.measurable {U : Type*} [TopologicalSpace U] [T2Space U]
    [MeasurableSpace U] [OpensMeasurableSpace U] {φ : U → EReal} (hφ : IsDrivingEnergy φ) :
    Measurable φ :=
  hφ.lowerSemicontinuous.measurable

end DrivingEnergy

section ACpCurves

/-- Lebesgue measure restricted to the open time interval `(0, T)`. -/
abbrev timeMeasure (T : ℝ) : Measure ℝ :=
  volume.restrict (Ioo 0 T)

/-- `timeMeasure T` equals `volume.restrict (Ioc 0 T)`. -/
theorem timeMeasure_eq_restrict_Ioc (T : ℝ) :
    timeMeasure T = volume.restrict (Ioc 0 T) :=
  Measure.restrict_congr_set Ioo_ae_eq_Ioc

/-- For `0 ≤ T`, `timeMeasure T` equals `volume.restrict (Ι 0 T)`. -/
theorem timeMeasure_eq_restrict_uIoc {T : ℝ} (hT : 0 ≤ T) :
    timeMeasure T = volume.restrict (Ι 0 T) := by
  rw [uIoc_of_le hT, timeMeasure_eq_restrict_Ioc T]

/-- `timeMeasure T` equals `volume.restrict (Icc 0 T)`. -/
theorem timeMeasure_eq_restrict_Icc (T : ℝ) :
    timeMeasure T = volume.restrict (Icc 0 T) :=
  Measure.restrict_congr_set Ioo_ae_eq_Icc

/-- A curve `u : ℝ → U` belongs to `AC^p([0, T]; U)` if there exists `η ∈ L^p(0, T)` such that
`dist (u s) (u t) ≤ ∫ r in s..t, η r` for all `0 ≤ s ≤ t ≤ T`. -/
def MemACp {U : Type*} [PseudoMetricSpace U] (p T : ℝ) (u : ℝ → U) : Prop :=
  ∃ η : ℝ → ℝ, MemLp η (ENNReal.ofReal p) (timeMeasure T) ∧
    ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ T → dist (u s) (u t) ≤ ∫ r in s..t, η r

/-- Defining formula for `MemACp`. -/
theorem memACp_def {U : Type*} [PseudoMetricSpace U] (p T : ℝ) (u : ℝ → U) :
    MemACp p T u ↔ ∃ η : ℝ → ℝ, MemLp η (ENNReal.ofReal p) (timeMeasure T) ∧
      ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ T → dist (u s) (u t) ≤ ∫ r in s..t, η r :=
  Iff.rfl

/-- Characterization of `MemACp`. -/
@[simp, grind =]
theorem memACp_iff {U : Type*} [PseudoMetricSpace U] (p T : ℝ) (u : ℝ → U) :
    MemACp p T u ↔ ∃ η : ℝ → ℝ, MemLp η (ENNReal.ofReal p) (timeMeasure T) ∧
      ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ T → dist (u s) (u t) ≤ ∫ r in s..t, η r :=
  Iff.rfl

private lemma isFiniteMeasure_timeMeasure (T : ℝ) : IsFiniteMeasure (timeMeasure T) :=
  ⟨by simp [timeMeasure]⟩

private lemma integrable_of_memLp_timeMeasure {p T : ℝ} (hp : 1 ≤ p) {η : ℝ → ℝ}
    (hη : MemLp η (ENNReal.ofReal p) (timeMeasure T)) :
    Integrable η (timeMeasure T) := by
  have : IsFiniteMeasure (timeMeasure T) := isFiniteMeasure_timeMeasure T
  exact hη.integrable (by simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)

private lemma intervalIntegrable_of_memLp_timeMeasure {p T : ℝ} (hp : 1 ≤ p) (hT : 0 ≤ T)
    {η : ℝ → ℝ} (hη : MemLp η (ENNReal.ofReal p) (timeMeasure T)) :
    IntervalIntegrable η volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  exact (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).1 (integrable_of_memLp_timeMeasure hp hη)

private lemma ae_nonneg_of_memACp_witness {p T : ℝ} (hp : 1 ≤ p) (hT : 0 ≤ T) {U : Type*}
    [PseudoMetricSpace U] {u : ℝ → U} {η : ℝ → ℝ}
    (hη : MemLp η (ENNReal.ofReal p) (timeMeasure T))
    (hbd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ T → dist (u s) (u t) ≤ ∫ r in s..t, η r) :
    0 ≤ᵐ[timeMeasure T] η := by
  have hint : IntervalIntegrable η volume 0 T :=
    intervalIntegrable_of_memLp_timeMeasure hp hT hη
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hint] with r hr hr_mem
  have hr_uIcc : r ∈ uIcc 0 T := uIcc_of_le hT ▸ Ioo_subset_Icc_self hr_mem
  have hslope : Tendsto (slope (fun x ↦ ∫ τ in (0 : ℝ)..x, η τ) r) (𝓝[>] r) (𝓝 (η r)) :=
    (hr hr_uIcc 0 left_mem_uIcc).tendsto_slope.mono_left
      (nhdsWithin_mono _ fun _ hy ↦ (mem_Ioi.1 hy).ne')
  refine ge_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsGT hr_mem.2] with y hy
  have hint_0r : IntervalIntegrable η volume 0 r :=
    hint.mono_set (uIcc_subset_uIcc left_mem_uIcc hr_uIcc)
  have hint_ry : IntervalIntegrable η volume r y :=
    hint.mono_set (uIcc_subset_uIcc hr_uIcc
      (uIcc_of_le hT ▸ ⟨hr_mem.1.le.trans hy.1.le, hy.2.le⟩))
  have hsub : (∫ τ in (0 : ℝ)..y, η τ) - (∫ τ in (0 : ℝ)..r, η τ) = ∫ τ in r..y, η τ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_0r hint_ry]
    ring
  rw [slope_def_field, hsub]
  exact div_nonneg (dist_nonneg.trans (hbd hr_mem.1.le hy.1.le hy.2.le)) (sub_pos.2 hy.1).le

private lemma edist_le_lintegral_of_memLp_bound {p T : ℝ} (hp : 1 ≤ p) (hT : 0 ≤ T)
    {U : Type*} [PseudoMetricSpace U] {u : ℝ → U} {η : ℝ → ℝ}
    (hη : MemLp η (ENNReal.ofReal p) (timeMeasure T))
    (hbd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ T → dist (u s) (u t) ≤ ∫ r in s..t, η r) :
    AEMeasurable (fun r ↦ ENNReal.ofReal (η r)) (volume.restrict (Ι 0 T)) ∧
      ∫⁻ r in Ι 0 T, ENNReal.ofReal (η r) ≠ ∞ ∧
      ∀ s ∈ uIcc 0 T, ∀ t ∈ uIcc 0 T, edist (u s) (u t) ≤ ∫⁻ r in Ι s t, ENNReal.ofReal (η r) := by
  have hnn : 0 ≤ᵐ[timeMeasure T] η := ae_nonneg_of_memACp_witness hp hT hη hbd
  have hint_all : Integrable η (timeMeasure T) := integrable_of_memLp_timeMeasure hp hη
  refine ⟨?_, ?_, fun s hs t ht ↦ ?_⟩
  · rw [← timeMeasure_eq_restrict_uIoc hT]
    exact ENNReal.measurable_ofReal.comp_aemeasurable hη.aestronglyMeasurable.aemeasurable
  · rw [← timeMeasure_eq_restrict_uIoc hT]
    refine ne_top_of_le_ne_top hint_all.2.ne (lintegral_mono fun r ↦ ?_)
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  · rw [uIcc_of_le hT] at hs ht
    wlog hst : s ≤ t generalizing s t
    · rw [edist_comm, uIoc_comm]
      exact this t ht s hs (le_of_not_ge hst)
    have hsub_u : Ι s t ⊆ Ι 0 T := uIoc_subset_uIoc_of_uIcc_subset_uIcc
      (by simpa [uIcc_of_le hT] using uIcc_subset_Icc hs ht)
    have hnn_st : 0 ≤ᵐ[volume.restrict (Ioc s t)] η := by
      have hnn' : 0 ≤ᵐ[volume.restrict (Ι 0 T)] η := timeMeasure_eq_restrict_uIoc hT ▸ hnn
      rw [← uIoc_of_le hst]
      exact ae_mono (Measure.restrict_mono hsub_u le_rfl) hnn'
    have hint_st : IntegrableOn η (Ioc s t) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1
        ((intervalIntegrable_of_memLp_timeMeasure hp hT hη).mono_set
          (uIcc_of_le hT ▸ uIcc_subset_Icc hs ht))
    have hle : dist (u s) (u t) ≤ ∫ r in s..t, η r := hbd hs.1 hst ht.2
    rw [intervalIntegral.integral_of_le hst] at hle
    rw [edist_dist, uIoc_of_le hst, ← ofReal_integral_eq_lintegral_ofReal hint_st hnn_st]
    exact ENNReal.ofReal_le_ofReal hle

private lemma dist_le_integral_metricDerivative_of_ac {U : Type*} [PseudoMetricSpace U] {T : ℝ}
    (hT : 0 ≤ T) {u : ℝ → U} (hAC : AbsolutelyContinuousOnInterval u 0 T)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    dist (u s) (u t) ≤ ∫ r in s..t, (TauCeti.metricDerivative u r).toReal := by
  have hs' : s ∈ uIcc 0 T := uIcc_of_le hT ▸ ⟨hs, hst.trans ht⟩
  have ht' : t ∈ uIcc 0 T := uIcc_of_le hT ▸ ⟨hs.trans hst, ht⟩
  have hsub : Ι s t ⊆ Ι 0 T := uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc hs' ht')
  have hsub_oc : Ioc s t ⊆ Ι 0 T := uIoc_of_le hst ▸ hsub
  have hfin_st : ∫⁻ r in Ι s t, TauCeti.metricDerivative u r ≠ ∞ :=
    ne_top_of_le_ne_top hAC.lintegral_metricDerivative_lt_top.ne (lintegral_mono_set hsub)
  have hae_fin : ∀ᵐ r ∂volume.restrict (Ioc s t), TauCeti.metricDerivative u r < ∞ :=
    ae_lt_top' (hAC.aemeasurable_metricDerivative.mono_set hsub_oc) (uIoc_of_le hst ▸ hfin_st)
  have hae_eq : (fun r ↦ ENNReal.ofReal (TauCeti.metricDerivative u r).toReal) =ᵐ[
      volume.restrict (Ioc s t)] TauCeti.metricDerivative u :=
    hae_fin.mono fun _ hr ↦ ENNReal.ofReal_toReal hr.ne
  have hint_st : IntegrableOn (fun r ↦ (TauCeti.metricDerivative u r).toReal) (Ioc s t) volume := by
    have hm : AEMeasurable (fun r ↦ (TauCeti.metricDerivative u r).toReal)
        (volume.restrict (Ioc s t)) :=
      ENNReal.measurable_toReal.comp_aemeasurable
        (hAC.aemeasurable_metricDerivative.mono_set hsub_oc)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_congr_ae ?_]
    · exact lt_of_le_of_lt (lintegral_mono_set hsub_oc) hAC.lintegral_metricDerivative_lt_top
    · filter_upwards [hae_fin] with r hr
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hr.ne]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc s t)] fun r ↦ (TauCeti.metricDerivative u r).toReal :=
    Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg
  rw [intervalIntegral.integral_of_le hst, dist_edist]
  refine (ENNReal.toReal_mono hfin_st (hAC.edist_le_lintegral_metricDerivative hs' ht')).trans_eq ?_
  rw [uIoc_of_le hst, ← lintegral_congr_ae hae_eq,
    ← ofReal_integral_eq_lintegral_ofReal hint_st hnn,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)]

/-- Every curve in `AC^p([0, T]; U)` (`1 ≤ p`, `0 ≤ T`) is `AbsolutelyContinuousOnInterval`
on `[0, T]`. -/
theorem MemACp.absolutelyContinuousOnInterval {U : Type*} [PseudoMetricSpace U] {p T : ℝ}
    (hp : 1 ≤ p) (hT : 0 ≤ T) {u : ℝ → U} (hu : MemACp p T u) :
    AbsolutelyContinuousOnInterval u 0 T := by
  obtain ⟨η, hη, hbd⟩ := hu
  obtain ⟨_, hm_fin, hbound⟩ := edist_le_lintegral_of_memLp_bound hp hT hη hbd
  exact TauCeti.absolutelyContinuousOnInterval_of_edist_le_lintegral hm_fin hbound

/-- Every curve in `AC^p([0, T]; U)` (`1 ≤ p`, `0 ≤ T`) is continuous on `[0, T]`. -/
theorem MemACp.continuousOn {U : Type*} [PseudoMetricSpace U] {p T : ℝ} (hp : 1 ≤ p) (hT : 0 ≤ T)
    {u : ℝ → U} (hu : MemACp p T u) :
    ContinuousOn u (Icc 0 T) :=
  uIcc_of_le hT ▸ (hu.absolutelyContinuousOnInterval hp hT).continuousOn'

/-- At almost every time `t ∈ (0, T)`, the metric difference quotients of an `AC^p` curve
converge to `(TauCeti.metricDerivative u t).toReal`. -/
theorem MemACp.ae_tendsto_metricDerivative {U : Type*} [PseudoMetricSpace U] {p T : ℝ}
    (hp : 1 ≤ p) (hT : 0 ≤ T) {u : ℝ → U} (hu : MemACp p T u) :
    ∀ᵐ t ∂timeMeasure T,
      Tendsto (fun s ↦ dist (u s) (u t) / |t - s|) (𝓝[≠] t)
        (𝓝 (TauCeti.metricDerivative u t).toReal) := by
  have hAC := hu.absolutelyContinuousOnInterval hp hT
  have hae_fin : ∀ᵐ t ∂timeMeasure T, TauCeti.metricDerivative u t < ∞ := by
    rw [timeMeasure_eq_restrict_uIoc hT]
    exact ae_lt_top' hAC.aemeasurable_metricDerivative hAC.lintegral_metricDerivative_lt_top.ne
  have hae_tend : ∀ᵐ t ∂timeMeasure T,
      Tendsto (fun s ↦ edist (u s) (u t) / edist s t) (𝓝[≠] t)
        (𝓝 (TauCeti.metricDerivative u t)) := by
    rw [timeMeasure_eq_restrict_Icc T, ae_restrict_iff' measurableSet_Icc]
    exact hAC.ae_tendsto_metricDerivative.mono fun t ht htm ↦ ht (uIcc_of_le hT ▸ htm)
  filter_upwards [hae_fin, hae_tend] with t hfin htend
  refine ((ENNReal.continuousAt_toReal hfin.ne).tendsto.comp htend).congr'
    (eventually_nhdsWithin_of_forall fun s _ ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [ENNReal.toReal_div, ← dist_edist, edist_dist s t,
    ENNReal.toReal_ofReal dist_nonneg, Real.dist_eq, abs_sub_comm t s]

/-- Minimality of the metric derivative among `L^p(0, T)` distance-bounding densities, in
`ℝ≥0∞` form. -/
theorem ae_metricDerivative_le_ofReal {U : Type*} [PseudoMetricSpace U] {p T : ℝ}
    (hp : 1 ≤ p) (hT : 0 ≤ T) {u : ℝ → U} {η : ℝ → ℝ}
    (hη : MemLp η (ENNReal.ofReal p) (timeMeasure T))
    (hbd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ T → dist (u s) (u t) ≤ ∫ r in s..t, η r) :
    ∀ᵐ t ∂timeMeasure T, TauCeti.metricDerivative u t ≤ ENNReal.ofReal (η t) := by
  obtain ⟨hm_ae, hm_fin, hbound⟩ := edist_le_lintegral_of_memLp_bound hp hT hη hbd
  rw [timeMeasure_eq_restrict_Icc T, ae_restrict_iff' measurableSet_Icc]
  exact (TauCeti.ae_metricDerivative_le hm_ae hm_fin hbound).mono fun t ht htm ↦
    ht (uIcc_of_le hT ▸ htm)

/-- Minimality of the metric derivative: any `η ∈ L^p(0, T)` bounding `dist (u s) (u t)` by
`∫ r in s..t, η r` satisfies `(TauCeti.metricDerivative u t).toReal ≤ η t` almost everywhere
in `(0, T)`. -/
theorem ae_metricDerivative_le {U : Type*} [PseudoMetricSpace U] {p T : ℝ}
    (hp : 1 ≤ p) (hT : 0 ≤ T) {u : ℝ → U} {η : ℝ → ℝ}
    (hη : MemLp η (ENNReal.ofReal p) (timeMeasure T))
    (hbd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ T → dist (u s) (u t) ≤ ∫ r in s..t, η r) :
    ∀ᵐ t ∂timeMeasure T, (TauCeti.metricDerivative u t).toReal ≤ η t := by
  have hnn : 0 ≤ᵐ[timeMeasure T] η := ae_nonneg_of_memACp_witness hp hT hη hbd
  filter_upwards [ae_metricDerivative_le_ofReal hp hT hη hbd, hnn] with t ht htnn
  exact ENNReal.toReal_le_of_le_ofReal htnn ht

/-- The real-valued metric derivative `r ↦ (TauCeti.metricDerivative u r).toReal` of an `AC^p`
curve belongs to `L^p(0, T)`. -/
theorem MemACp.memLp_metricDerivative {U : Type*} [PseudoMetricSpace U] {p T : ℝ}
    (hp : 1 ≤ p) (hT : 0 ≤ T) {u : ℝ → U} (hu : MemACp p T u) :
    MemLp (fun r ↦ (TauCeti.metricDerivative u r).toReal) (ENNReal.ofReal p) (timeMeasure T) := by
  have hAC := hu.absolutelyContinuousOnInterval hp hT
  obtain ⟨η, hη, hbd⟩ := hu
  have hae_meas : AEMeasurable (fun r ↦ (TauCeti.metricDerivative u r).toReal) (timeMeasure T) :=
    timeMeasure_eq_restrict_uIoc hT ▸
      ENNReal.measurable_toReal.comp_aemeasurable hAC.aemeasurable_metricDerivative
  refine hη.mono' hae_meas.aestronglyMeasurable ?_
  filter_upwards [ae_metricDerivative_le hp hT hη hbd] with r hr
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact hr

/-- Along an `AC^p` curve (`1 ≤ p`, `0 ≤ T`), the distance between `u s` and `u t` is bounded
by the integral of the metric derivative over `[s, t]`. -/
theorem MemACp.dist_le_integral_metricDerivative {U : Type*} [PseudoMetricSpace U] {p T : ℝ}
    (hp : 1 ≤ p) (hT : 0 ≤ T) {u : ℝ → U} (hu : MemACp p T u) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ T) :
    dist (u s) (u t) ≤ ∫ r in s..t, (TauCeti.metricDerivative u r).toReal :=
  dist_le_integral_metricDerivative_of_ac hT (hu.absolutelyContinuousOnInterval hp hT) hs hst ht

/-- Equivalence between `MemACp p T u` and absolute continuity on `[0, T]` with finite
`p`-action (`1 < p`, `0 < T`). -/
theorem memACp_iff_ac_and_curveAction_ne_top {U : Type*} [PseudoMetricSpace U] {p T : ℝ}
    (hp : 1 < p) (hT : 0 < T) {u : ℝ → U} :
    MemACp p T u ↔ AbsolutelyContinuousOnInterval u 0 T ∧ TauCeti.curveAction p u 0 T ≠ ∞ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 (zero_lt_one.trans hp)).ne'
  have hp_real : 0 < (ENNReal.ofReal p).toReal := ENNReal.toReal_pos hp0 ENNReal.ofReal_ne_top
  constructor
  · intro hu
    have hAC := hu.absolutelyContinuousOnInterval hp.le hT.le
    refine ⟨hAC, ?_⟩
    have hm := hu.memLp_metricDerivative hp.le hT.le
    have hae_fin : ∀ᵐ r ∂timeMeasure T, TauCeti.metricDerivative u r < ∞ := by
      rw [timeMeasure_eq_restrict_uIoc hT.le]
      exact ae_lt_top' hAC.aemeasurable_metricDerivative hAC.lintegral_metricDerivative_lt_top.ne
    have h_eq : TauCeti.curveAction p u 0 T =
        ∫⁻ r, ‖(TauCeti.metricDerivative u r).toReal‖ₑ ^ (ENNReal.ofReal p).toReal
          ∂timeMeasure T := by
      rw [TauCeti.curveAction_def, ← timeMeasure_eq_restrict_uIoc hT.le,
        ENNReal.toReal_ofReal (by linarith)]
      refine lintegral_congr_ae (hae_fin.mono fun r hr ↦ ?_)
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hr.ne]
    rw [h_eq, lintegral_rpow_eNorm_eq_rpow_eLpNorm' hp_real,
      ← eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hm.aestronglyMeasurable]
    exact (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hm.eLpNorm_lt_top.ne).ne
  · rintro ⟨hAC, hact⟩
    let η : ℝ → ℝ := fun r ↦ (TauCeti.metricDerivative u r).toReal
    have hae_meas : AEMeasurable η (timeMeasure T) :=
      timeMeasure_eq_restrict_uIoc hT.le ▸
        ENNReal.measurable_toReal.comp_aemeasurable hAC.aemeasurable_metricDerivative
    have h_lp : MemLp η (ENNReal.ofReal p) (timeMeasure T) := by
      rw [memLp_iff, eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hae_meas.aestronglyMeasurable]
      have hpow_fin : eLpNorm' η (ENNReal.ofReal p).toReal (timeMeasure T) ^
          (ENNReal.ofReal p).toReal < ∞ := by
        rw [← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hp_real, ENNReal.toReal_ofReal (by linarith)]
        refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.2 hact)
        rw [TauCeti.curveAction_def, ← timeMeasure_eq_restrict_uIoc hT.le]
        refine lintegral_mono fun r ↦ ENNReal.rpow_le_rpow ?_ (by linarith)
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_toReal_le
      by_contra! htop
      rw [top_le_iff.1 htop, ENNReal.top_rpow_of_pos hp_real] at hpow_fin
      exact (lt_irrefl ∞) hpow_fin
    exact ⟨η, h_lp, fun _ _ hs hst ht ↦ dist_le_integral_metricDerivative_of_ac hT.le hAC hs hst ht⟩

end ACpCurves

section Slopes

/-- The local descending slope of `φ` at `u`, set to `∞` outside `effectiveDomain φ`. -/
def localSlope {U : Type*} [EMetricSpace U] (φ : U → EReal) (u : U) : ℝ≥0∞ :=
  if φ u = ⊤ then ∞ else TauCeti.descendingSlope φ u

/-- Defining formula for `localSlope`. -/
theorem localSlope_def {U : Type*} [EMetricSpace U] (φ : U → EReal) (u : U) :
    localSlope φ u = if φ u = ⊤ then ∞ else TauCeti.descendingSlope φ u := by
  rfl

/-- Outside `effectiveDomain φ`, `localSlope φ u` equals `∞`. -/
@[simp, grind =]
theorem localSlope_of_eq_top {U : Type*} [EMetricSpace U] {φ : U → EReal} {u : U}
    (hu : φ u = ⊤) : localSlope φ u = ∞ := by
  simp [localSlope_def, hu]

/-- On `effectiveDomain φ`, `localSlope φ u` agrees with `TauCeti.descendingSlope φ u`. -/
@[simp, grind =]
theorem localSlope_of_ne_top {U : Type*} [EMetricSpace U] {φ : U → EReal} {u : U}
    (hu : φ u ≠ ⊤) : localSlope φ u = TauCeti.descendingSlope φ u := by
  simp [localSlope_def, hu]

/-- The global slope of `φ` at `u`, set to `∞` outside `effectiveDomain φ`. -/
def globalSlope {U : Type*} [MetricSpace U] (φ : U → EReal) (u : U) : ℝ≥0∞ :=
  if φ u = ⊤ then ∞ else ⨆ (v : U) (_ : v ≠ u), (φ u - φ v).toENNReal / edist u v

/-- Defining formula for `globalSlope`. -/
theorem globalSlope_def {U : Type*} [MetricSpace U] (φ : U → EReal) (u : U) :
    globalSlope φ u = if φ u = ⊤ then ∞ else
      ⨆ (v : U) (_ : v ≠ u), (φ u - φ v).toENNReal / edist u v := by
  rfl

/-- Outside `effectiveDomain φ`, `globalSlope φ u` equals `∞`. -/
@[simp, grind =]
theorem globalSlope_of_eq_top {U : Type*} [MetricSpace U] {φ : U → EReal} {u : U}
    (hu : φ u = ⊤) : globalSlope φ u = ∞ := by
  simp [globalSlope_def, hu]

/-- On `effectiveDomain φ`, `globalSlope φ u` equals the global supremum of decrease rates. -/
@[simp, grind =]
theorem globalSlope_of_ne_top {U : Type*} [MetricSpace U] {φ : U → EReal} {u : U}
    (hu : φ u ≠ ⊤) :
    globalSlope φ u = ⨆ (v : U) (_ : v ≠ u), (φ u - φ v).toENNReal / edist u v := by
  simp [globalSlope_def, hu]

/-- The penalized `μ`-slope of order `q` of `φ` at `u`, set to `∞` outside
`effectiveDomain φ`. -/
def muSlope {U : Type*} [MetricSpace U] (q μ : ℝ) (φ : U → EReal) (u : U) : ℝ≥0∞ :=
  if φ u = ⊤ then ∞ else
    ⨆ (v : U) (_ : v ≠ u),
      ENNReal.ofReal ((if φ v = ⊤ then 0 else max ((φ u).toReal - (φ v).toReal) 0) / dist u v -
        μ * dist u v ^ (q - 1))

/-- Defining formula for `muSlope`. -/
theorem muSlope_def {U : Type*} [MetricSpace U] (q μ : ℝ) (φ : U → EReal) (u : U) :
    muSlope q μ φ u = if φ u = ⊤ then ∞ else
      ⨆ (v : U) (_ : v ≠ u),
        ENNReal.ofReal ((if φ v = ⊤ then 0 else max ((φ u).toReal - (φ v).toReal) 0) / dist u v -
          μ * dist u v ^ (q - 1)) := by
  rfl

/-- Outside `effectiveDomain φ`, `muSlope q μ φ u` equals `∞`. -/
@[simp, grind =]
theorem muSlope_of_eq_top {U : Type*} [MetricSpace U] (q μ : ℝ) {φ : U → EReal} {u : U}
    (hu : φ u = ⊤) : muSlope q μ φ u = ∞ := by
  simp [muSlope_def, hu]

/-- On `effectiveDomain φ`, `muSlope q μ φ u` equals the penalized supremum over `v ≠ u`. -/
theorem muSlope_of_ne_top {U : Type*} [MetricSpace U] (q μ : ℝ) {φ : U → EReal} {u : U}
    (hu : φ u ≠ ⊤) :
    muSlope q μ φ u =
      ⨆ (v : U) (_ : v ≠ u),
        ENNReal.ofReal ((if φ v = ⊤ then 0 else max ((φ u).toReal - (φ v).toReal) 0) / dist u v -
          μ * dist u v ^ (q - 1)) := by
  simp [muSlope_def, hu]

/-- The domain of finiteness of the local slope within `effectiveDomain φ`. -/
def domLocalSlope {U : Type*} [EMetricSpace U] (φ : U → EReal) : Set U :=
  {u ∈ effectiveDomain φ | localSlope φ u < ∞}

/-- Defining formula for `domLocalSlope`. -/
theorem domLocalSlope_def {U : Type*} [EMetricSpace U] (φ : U → EReal) :
    domLocalSlope φ = {u ∈ effectiveDomain φ | localSlope φ u < ∞} := by
  rfl

/-- Inclusion of `domLocalSlope φ` in `effectiveDomain φ`. -/
theorem domLocalSlope_subset_effectiveDomain {U : Type*} [EMetricSpace U] (φ : U → EReal) :
    domLocalSlope φ ⊆ effectiveDomain φ :=
  fun _ hu ↦ hu.1

/-- Membership in `domLocalSlope φ` is equivalent to `localSlope φ u < ∞`. -/
@[simp, grind =]
theorem mem_domLocalSlope_iff {U : Type*} [EMetricSpace U] (φ : U → EReal) (u : U) :
    u ∈ domLocalSlope φ ↔ localSlope φ u < ∞ := by
  refine ⟨fun hu ↦ hu.2, fun hu ↦ ⟨?_, hu⟩⟩
  intro htop
  rw [localSlope_of_eq_top htop] at hu
  exact (lt_irrefl ∞) hu

/-- The domain of finiteness of the global slope within `effectiveDomain φ`. -/
def domGlobalSlope {U : Type*} [MetricSpace U] (φ : U → EReal) : Set U :=
  {u ∈ effectiveDomain φ | globalSlope φ u < ∞}

/-- Defining formula for `domGlobalSlope`. -/
theorem domGlobalSlope_def {U : Type*} [MetricSpace U] (φ : U → EReal) :
    domGlobalSlope φ = {u ∈ effectiveDomain φ | globalSlope φ u < ∞} := by
  rfl

/-- Inclusion of `domGlobalSlope φ` in `effectiveDomain φ`. -/
theorem domGlobalSlope_subset_effectiveDomain {U : Type*} [MetricSpace U] (φ : U → EReal) :
    domGlobalSlope φ ⊆ effectiveDomain φ :=
  fun _ hu ↦ hu.1

/-- Membership in `domGlobalSlope φ` is equivalent to `globalSlope φ u < ∞`. -/
@[simp, grind =]
theorem mem_domGlobalSlope_iff {U : Type*} [MetricSpace U] (φ : U → EReal) (u : U) :
    u ∈ domGlobalSlope φ ↔ globalSlope φ u < ∞ := by
  refine ⟨fun hu ↦ hu.2, fun hu ↦ ⟨?_, hu⟩⟩
  intro htop
  rw [globalSlope_of_eq_top htop] at hu
  exact (lt_irrefl ∞) hu

/-- When `μ = 0` and `φ` never takes `⊥`, `muSlope q 0 φ` coincides with `globalSlope φ`. -/
theorem muSlope_zero_eq_globalSlope {U : Type*} [MetricSpace U] (q : ℝ) {φ : U → EReal}
    (hbot : ∀ w, φ w ≠ ⊥) (u : U) : muSlope q 0 φ u = globalSlope φ u := by
  by_cases hu : φ u = ⊤
  · rw [muSlope_of_eq_top _ _ hu, globalSlope_of_eq_top hu]
  rw [muSlope_of_ne_top q 0 hu, globalSlope_of_ne_top hu]
  refine iSup_congr fun v ↦ iSup_congr fun hvu ↦ ?_
  have hd : 0 < dist u v := dist_pos.2 hvu.symm
  have hφu : φ u = ((φ u).toReal : EReal) := (EReal.coe_toReal hu (hbot u)).symm
  simp only [zero_mul, sub_zero, edist_dist]
  by_cases hv : φ v = ⊤
  · simp [hv]
  · have hφv : φ v = ((φ v).toReal : EReal) := (EReal.coe_toReal hv (hbot v)).symm
    have hsub : (φ u - φ v).toENNReal = ENNReal.ofReal ((φ u).toReal - (φ v).toReal) := by
      conv_lhs => rw [hφu, hφv]
      rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
    simp only [hv, ↓reduceIte]
    rw [ENNReal.ofReal_div_of_pos hd, hsub]
    congr 1
    by_cases hnonneg : 0 ≤ (φ u).toReal - (φ v).toReal
    · rw [max_eq_left hnonneg]
    · have hle : (φ u).toReal - (φ v).toReal ≤ 0 := le_of_not_ge hnonneg
      rw [max_eq_right hle, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hle]

/-- On a nontrivial path-connected metric space, `(muSlope q μ φ u : EReal)` for `1 < q` equals
the raw `EReal` supremum without truncating at `0`, because points `v ≠ u` can be chosen
arbitrarily close to `u` along a path so the supremum is automatically `≥ 0`. -/
theorem muSlope_coe_ereal_eq_iSup {U : Type*} [MetricSpace U] [PathConnectedSpace U]
    [Nontrivial U] {q μ : ℝ} (hq : 1 < q) (φ : U → EReal) (u : U) :
    (muSlope q μ φ u : EReal) =
      ⨆ (v : U) (_ : v ≠ u),
        if φ u = ⊤ then ⊤
        else if φ v = ⊤ then ((- (μ * dist u v ^ (q - 1)) : ℝ) : EReal)
        else (((max ((φ u).toReal - (φ v).toReal) 0 / dist u v -
          μ * dist u v ^ (q - 1) : ℝ) : EReal)) := by
  let rawTerm : U → EReal := fun v ↦
    if φ u = ⊤ then ⊤
    else if φ v = ⊤ then ((- (μ * dist u v ^ (q - 1)) : ℝ) : EReal)
    else (((max ((φ u).toReal - (φ v).toReal) 0 / dist u v -
      μ * dist u v ^ (q - 1) : ℝ) : EReal))
  change (muSlope q μ φ u : EReal) = ⨆ (v : U) (_ : v ≠ u), rawTerm v
  obtain ⟨w, hwu⟩ := exists_ne u
  by_cases hu : φ u = ⊤
  · rw [muSlope_of_eq_top _ _ hu, EReal.coe_ennreal_top]
    refine le_antisymm (le_iSup₂_of_le w hwu ?_) le_top
    dsimp [rawTerm]; split_ifs; exact le_rfl
  have hraw_ge_zero : (0 : EReal) ≤ ⨆ (v : U) (_ : v ≠ u), rawTerm v := by
    have h_eps : ∀ ε : ℝ, 0 < ε → ((-ε : ℝ) : EReal) ≤ ⨆ (v : U) (_ : v ≠ u), rawTerm v := by
      intro ε hε
      let γ : Path u w := PathConnectedSpace.somePath u w
      let d : ℝ → ℝ := fun t ↦ dist u (γ (projIcc 0 1 zero_le_one t))
      have hd_cont : ContinuousOn d (Icc 0 1) :=
        (continuous_const.dist (γ.continuous.comp continuous_projIcc)).continuousOn
      have hd0 : d 0 = 0 := by simp [d, projIcc_left]
      have hd1 : d 1 = dist u w := by simp [d, projIcc_right]
      have hdw : 0 < dist u w := dist_pos.2 hwu.symm
      have hδ_exists : ∃ δ : ℝ, 0 < δ ∧ δ ≤ dist u w ∧ μ * δ ^ (q - 1) ≤ ε := by
        by_cases hμ0 : μ = 0
        · exact ⟨dist u w, hdw, le_rfl, by simp [hμ0, hε.le]⟩
        · have hq1 : 0 < q - 1 := sub_pos.2 hq
          have htend : Tendsto (fun δ : ℝ ↦ μ * δ ^ (q - 1)) (𝓝[>] 0) (𝓝 0) := by
            have hc : Continuous fun δ : ℝ ↦ δ ^ (q - 1) :=
              continuous_id.rpow_const fun _ ↦ Or.inr hq1.le
            have h0 : Tendsto (fun δ : ℝ ↦ δ ^ (q - 1)) (𝓝[>] 0) (𝓝 0) := by
              simpa [Real.zero_rpow hq1.ne'] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
            simpa using tendsto_const_nhds.mul h0
          have hev : ∀ᶠ δ in 𝓝[>] 0, (δ < dist u w ∧ 0 < δ) ∧ μ * δ ^ (q - 1) < ε :=
            (((tendsto_nhdsWithin_of_tendsto_nhds continuousAt_id.tendsto).eventually
              (gt_mem_nhds hdw)).and self_mem_nhdsWithin).and
              (htend.eventually (gt_mem_nhds hε))
          obtain ⟨δ, ⟨hδ_lt, hδ_pos⟩, hδ_eps⟩ := hev.exists
          exact ⟨δ, hδ_pos, hδ_lt.le, hδ_eps.le⟩
      obtain ⟨δ, hδ0, hδw, hδε⟩ := hδ_exists
      obtain ⟨t, _, hdt⟩ := intermediate_value_Icc zero_le_one hd_cont ⟨hd0 ▸ hδ0.le, hd1 ▸ hδw⟩
      let v : U := γ (projIcc 0 1 zero_le_one t)
      have hdv : dist u v = δ := hdt
      have hvu : v ≠ u := fun heq ↦ hδ0.ne (by rwa [heq, dist_self] at hdv)
      have hlow : -ε ≤ -(μ * dist u v ^ (q - 1)) := by rw [hdv]; linarith
      have hcoe : ((-ε : ℝ) : EReal) ≤ rawTerm v := by
        dsimp [rawTerm]
        split_ifs
        · exact_mod_cast hlow
        · have hquot_nn : 0 ≤ max ((φ u).toReal - (φ v).toReal) 0 / dist u v :=
            div_nonneg (le_max_right _ _) dist_nonneg
          exact_mod_cast (by linarith : -ε ≤ max ((φ u).toReal - (φ v).toReal) 0 / dist u v -
            μ * dist u v ^ (q - 1))
      exact hcoe.trans (le_iSup₂ (f := fun v (_ : v ≠ u) ↦ rawTerm v) v hvu)
    by_contra! hlt
    have hnbot : ⨆ (v : U) (_ : v ≠ u), rawTerm v ≠ ⊥ :=
      ne_bot_of_gt ((EReal.bot_lt_coe (-1)).trans_le (h_eps 1 one_pos))
    let S : ℝ := (⨆ (v : U) (_ : v ≠ u), rawTerm v).toReal
    have hSeq : ⨆ (v : U) (_ : v ≠ u), rawTerm v = (S : EReal) :=
      (EReal.coe_toReal (ne_top_of_lt hlt) hnbot).symm
    have hS_neg : S < 0 := EReal.coe_lt_coe_iff.1 (hSeq ▸ hlt)
    have h_eps_S := h_eps (-S / 2) (by linarith)
    rw [hSeq, EReal.coe_le_coe_iff] at h_eps_S
    linarith
  let r : U → ℝ := fun v ↦
    (if φ v = ⊤ then 0 else max ((φ u).toReal - (φ v).toReal) 0) / dist u v -
      μ * dist u v ^ (q - 1)
  have hraw_eq : ∀ v, rawTerm v = (r v : EReal) := fun v ↦ by
    by_cases hv : φ v = ⊤ <;> simp [rawTerm, r, hu, hv]
  refine le_antisymm ?_ ?_
  · rw [muSlope_of_ne_top q μ hu]
    by_cases htop : (⨆ (v : U) (_ : v ≠ u), rawTerm v) = ⊤
    · rw [htop]
      exact le_top
    have hcoe : ⨆ (v : U) (_ : v ≠ u), rawTerm v =
        (((⨆ (v : U) (_ : v ≠ u), rawTerm v).toENNReal : ℝ≥0∞) : EReal) :=
      (EReal.coe_toENNReal hraw_ge_zero).symm
    rw [hcoe, EReal.coe_ennreal_le_coe_ennreal_iff]
    refine iSup₂_le fun v hvu ↦ ?_
    change ENNReal.ofReal (r v) ≤ _
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, ← hcoe, EReal.coe_ennreal_ofReal]
    have hmax : ((max (r v) 0 : ℝ) : EReal) = max ((r v : ℝ) : EReal) 0 := by norm_cast
    rw [hmax, ← hraw_eq v]
    exact max_le (le_iSup₂ (f := fun v (_ : v ≠ u) ↦ rawTerm v) v hvu) hraw_ge_zero
  · rw [muSlope_of_ne_top q μ hu]
    refine iSup₂_le fun v hvu ↦ ?_
    calc rawTerm v = (r v : EReal) := hraw_eq v
      _ ≤ ((max (r v) 0 : ℝ) : EReal) := EReal.coe_le_coe_iff.2 (le_max_left _ _)
      _ = (ENNReal.ofReal (r v) : EReal) := (EReal.coe_ennreal_ofReal).symm
      _ ≤ ((⨆ (v : U) (_ : v ≠ u), ENNReal.ofReal (r v) : ℝ≥0∞) : EReal) :=
        EReal.coe_ennreal_le_coe_ennreal_iff.2
          (le_iSup₂ (f := fun v (_ : v ≠ u) ↦ ENNReal.ofReal (r v)) v hvu)

/-- Under `IsDrivingEnergy φ` and `0 ≤ μ`, the `μ`-slope `muSlope q μ φ` is lower
semicontinuous on `U` for any exponent `q : ℝ`. -/
theorem lowerSemicontinuous_muSlope {U : Type*} [MetricSpace U] {φ : U → EReal} {q μ : ℝ}
    (hφ : IsDrivingEnergy φ) (hμ : 0 ≤ μ) :
    LowerSemicontinuous (muSlope q μ φ) := by
  have hlsc : LowerSemicontinuous φ := hφ.lowerSemicontinuous
  rw [lowerSemicontinuous_iff]
  intro u b hb
  by_cases hu : φ u = ⊤
  · obtain ⟨u₀, hu₀⟩ := hφ.exists_eq_zero
    have hu₀_ne : u₀ ≠ u := fun heq ↦ by subst heq; rw [hu] at hu₀; exact EReal.top_ne_zero hu₀
    have hd_pos : 0 < dist u u₀ := dist_pos.2 hu₀_ne.symm
    have hcont_dist : ContinuousAt (fun w : U ↦ dist w u₀) u :=
      continuousAt_id.dist continuousAt_const
    have hcont_pen : ContinuousAt (fun w : U ↦ μ * dist w u₀ ^ (q - 1)) u :=
      continuousAt_const.mul (hcont_dist.rpow_const (Or.inl hd_pos.ne'))
    let M : ℝ := (b.toReal + 1 + μ * (dist u u₀ ^ (q - 1) + 1)) * (dist u u₀ + 1)
    have hM_open : ∀ᶠ w in 𝓝 u, ((M : ℝ) : EReal) < φ w :=
      (hlsc.isOpen_preimage (M : EReal)).mem_nhds
        (show ((M : ℝ) : EReal) < φ u by rw [hu]; exact EReal.coe_lt_top M)
    have hne : ∀ᶠ w in 𝓝 u, w ≠ u₀ := isOpen_ne.mem_nhds hu₀_ne.symm
    have hdist_ub : ∀ᶠ w in 𝓝 u, dist w u₀ < dist u u₀ + 1 :=
      hcont_dist.eventually (gt_mem_nhds (lt_add_one _))
    have hpen_ub : ∀ᶠ w in 𝓝 u, μ * dist w u₀ ^ (q - 1) < μ * dist u u₀ ^ (q - 1) + 1 :=
      hcont_pen.eventually (gt_mem_nhds (lt_add_one _))
    filter_upwards [hM_open, hne, hdist_ub, hpen_ub] with w hw_φ hwu hw_dist hw_pen
    by_cases hw_top : φ w = ⊤
    · rw [muSlope_of_eq_top _ _ hw_top]
      exact hb.trans_le le_top
    · have hw_real : M < (φ w).toReal :=
        EReal.coe_lt_coe_iff.1 ((EReal.coe_toReal hw_top (hφ.ne_bot w)).symm ▸ hw_φ)
      have hb_top : b ≠ ∞ := (hb.trans_le (by rw [muSlope_of_eq_top _ _ hu])).ne
      have hφu₀ : (φ u₀).toReal = 0 := by simp [hu₀]
      have hdw_pos : 0 < dist w u₀ := dist_pos.2 hwu
      have hnum : M < max ((φ w).toReal - (φ u₀).toReal) 0 := by
        rw [hφu₀, sub_zero]; exact hw_real.trans_le (le_max_left _ _)
      have hdiv : b.toReal + 1 + μ * (dist u u₀ ^ (q - 1) + 1) <
          max ((φ w).toReal - (φ u₀).toReal) 0 / dist w u₀ := by
        rw [lt_div_iff₀ hdw_pos]
        have hb_nn : 0 ≤ b.toReal := ENNReal.toReal_nonneg
        have hpen_nn : 0 ≤ μ * dist u u₀ ^ (q - 1) := mul_nonneg hμ (by positivity)
        exact (mul_le_mul_of_nonneg_left hw_dist.le (by positivity)).trans_lt hnum
      have hterm : b.toReal < max ((φ w).toReal - (φ u₀).toReal) 0 / dist w u₀ -
          μ * dist w u₀ ^ (q - 1) := by linarith
      have hlt_enn : b < ENNReal.ofReal (max ((φ w).toReal - (φ u₀).toReal) 0 / dist w u₀ -
          μ * dist w u₀ ^ (q - 1)) := by
        rw [← ENNReal.ofReal_toReal hb_top]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := b)])).2 hterm
      rw [muSlope_of_ne_top q μ hw_top]
      exact hlt_enn.trans_le (le_iSup₂_of_le u₀ hwu.symm (by simp [hu₀]))
  · have hb_top : b ≠ ∞ := hb.ne_top
    rw [muSlope_of_ne_top q μ hu] at hb
    obtain ⟨v, hv⟩ := lt_iSup_iff.1 hb
    obtain ⟨hvu, hv_gt⟩ := lt_iSup_iff.1 hv
    have hv_pos : 0 < ENNReal.ofReal
        ((if φ v = ⊤ then 0 else max ((φ u).toReal - (φ v).toReal) 0) / dist u v -
          μ * dist u v ^ (q - 1)) := lt_of_le_of_lt zero_le hv_gt
    have hv_ne_top : φ v ≠ ⊤ := fun hv_top ↦ by
      rw [hv_top] at hv_pos
      simp only [↓reduceIte, zero_div, zero_sub] at hv_pos
      have hneg : -(μ * dist u v ^ (q - 1)) ≤ 0 :=
        neg_nonpos.2 (mul_nonneg hμ (Real.rpow_nonneg dist_nonneg _))
      simp [ENNReal.ofReal_of_nonpos hneg] at hv_pos
    simp only [hv_ne_top, ↓reduceIte] at hv_gt
    have hb_lt_real : b.toReal < max ((φ u).toReal - (φ v).toReal) 0 / dist u v -
        μ * dist u v ^ (q - 1) := by
      rw [← ENNReal.ofReal_toReal hb_top] at hv_gt
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).1 hv_gt
    have hdiff_pos : 0 < (φ u).toReal - (φ v).toReal := by
      by_contra! hle
      rw [max_eq_right hle, zero_div, zero_sub] at hb_lt_real
      have hpen_nn : 0 ≤ μ * dist u v ^ (q - 1) := mul_nonneg hμ (Real.rpow_nonneg dist_nonneg _)
      linarith [ENNReal.toReal_nonneg (a := b)]
    let val : ℝ := ((φ u).toReal - (φ v).toReal) / dist u v - μ * dist u v ^ (q - 1)
    let δ : ℝ := (val - b.toReal) / 2
    have hval_lt : b.toReal < val := by
      dsimp [val]; rwa [max_eq_left hdiff_pos.le] at hb_lt_real
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hduv : 0 < dist u v := dist_pos.2 hvu.symm
    have hcont_dist : ContinuousAt (fun w : U ↦ dist w v) u :=
      continuousAt_id.dist continuousAt_const
    have hcont_quot : ContinuousAt (fun w : U ↦
        ((φ u).toReal - (φ v).toReal) / dist w v - μ * dist w v ^ (q - 1)) u :=
      (continuousAt_const.div hcont_dist hduv.ne').sub
        (continuousAt_const.mul (hcont_dist.rpow_const (Or.inl hduv.ne')))
    have hquot_gt : ∀ᶠ w in 𝓝 u, b.toReal + δ <
        ((φ u).toReal - (φ v).toReal) / dist w v - μ * dist w v ^ (q - 1) :=
      hcont_quot.eventually (lt_mem_nhds (by change b.toReal + δ < val; dsimp [δ]; linarith))
    have hdist_gt : ∀ᶠ w in 𝓝 u, dist u v / 2 < dist w v :=
      hcont_dist.eventually (lt_mem_nhds (by linarith))
    have hne_v : ∀ᶠ w in 𝓝 u, w ≠ v := isOpen_ne.mem_nhds hvu.symm
    let ε : ℝ := δ * (dist u v / 2)
    have hε : 0 < ε := mul_pos hδ (by linarith)
    have hφu : φ u = ((φ u).toReal : EReal) := (EReal.coe_toReal hu (hφ.ne_bot u)).symm
    have hlsc_φ : ∀ᶠ w in 𝓝 u, (((φ u).toReal - ε : ℝ) : EReal) < φ w := by
      have hlt : (((φ u).toReal - ε : ℝ) : EReal) < φ u := by
        conv_rhs => rw [hφu]
        rw [EReal.coe_lt_coe_iff]
        linarith
      exact (hlsc.isOpen_preimage ((φ u).toReal - ε : ℝ)).mem_nhds hlt
    filter_upwards [hquot_gt, hdist_gt, hne_v, hlsc_φ] with w hw_q hw_d hwv hw_φ
    by_cases hw_top : φ w = ⊤
    · rw [muSlope_of_eq_top _ _ hw_top]
      exact hb_top.lt_top
    · have hw_real : (φ u).toReal - ε < (φ w).toReal :=
        EReal.coe_lt_coe_iff.1 ((EReal.coe_toReal hw_top (hφ.ne_bot w)).symm ▸ hw_φ)
      have hdw_pos : 0 < dist w v := by linarith
      have h1 : ((φ u).toReal - (φ v).toReal) / dist w v - ε / dist w v ≤
          max ((φ w).toReal - (φ v).toReal) 0 / dist w v := by
        rw [← sub_div]
        exact div_le_div_of_nonneg_right (le_trans (by linarith) (le_max_left _ _)) hdw_pos.le
      have h2 : ε / dist w v < δ := by
        rw [div_lt_iff₀ hdw_pos]
        exact mul_lt_mul_of_pos_left hw_d hδ
      have hterm : b.toReal < max ((φ w).toReal - (φ v).toReal) 0 / dist w v -
          μ * dist w v ^ (q - 1) := by linarith
      have hlt_enn : b < ENNReal.ofReal (max ((φ w).toReal - (φ v).toReal) 0 / dist w v -
          μ * dist w v ^ (q - 1)) := by
        rw [← ENNReal.ofReal_toReal hb_top]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := b)])).2 hterm
      rw [muSlope_of_ne_top q μ hw_top]
      exact hlt_enn.trans_le (le_iSup₂_of_le v hwv.symm (by simp [hv_ne_top]))

/-- Under `IsDrivingEnergy φ`, the global slope `globalSlope φ` is lower semicontinuous on `U`. -/
theorem lowerSemicontinuous_globalSlope {U : Type*} [MetricSpace U] {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) : LowerSemicontinuous (globalSlope φ) := by
  have heq : globalSlope φ = muSlope 2 0 φ := by
    ext u
    exact (muSlope_zero_eq_globalSlope 2 hφ.ne_bot u).symm
  rw [heq]
  exact lowerSemicontinuous_muSlope hφ le_rfl

end Slopes

section StrongUpperGradients

private lemma lipschitzOnWith_naturalParameterization {X : Type*} [PseudoMetricSpace X]
    {γ : ℝ → X} {a b : ℝ} (hγ : AbsolutelyContinuousOnInterval γ a b) (hab : a ≤ b) :
    LipschitzOnWith 1 (naturalParameterization γ (Icc a b) a)
      (Icc 0 (eVariationOn γ (Icc a b)).toReal) := by
  have hBV := hγ.boundedVariationOn'
  rw [uIcc_of_le hab] at hBV
  have hs := hγ.absolutelyContinuousOnInterval_variationOnFromTo
  rw [uIcc_of_le hab] at hs
  have hs_cont : ContinuousOn (variationOnFromTo γ (Icc a b) a) (Icc a b) :=
    uIcc_of_le hab ▸ hs.continuousOn'
  have himg : variationOnFromTo γ (Icc a b) a '' Icc a b =
      Icc 0 (eVariationOn γ (Icc a b)).toReal := by
    rw [hs_cont.image_Icc_of_monotoneOn hab
        (variationOnFromTo.monotoneOn hBV.locallyBoundedVariationOn (left_mem_Icc.2 hab)),
      variationOnFromTo.self, variationOnFromTo.eq_of_le _ _ hab, inter_self]
  rw [← himg]
  exact (has_unit_speed_naturalParameterization γ hBV.locallyBoundedVariationOn
    (left_mem_Icc.2 hab)).lipschitzOnWith

private lemma aemeasurable_restrict_Ioc_of_lowerSemicontinuousOn
    {f : ℝ → ℝ≥0∞} {c d : ℝ} (hf : LowerSemicontinuousOn f (Icc c d)) :
    AEMeasurable f (volume.restrict (Ioc c d)) := by
  have hmeas : Measurable ((Ioc c d).indicator f) := by
    refine measurable_of_Ioi fun y ↦ ?_
    obtain ⟨u, hu_open, hu_eq⟩ := lowerSemicontinuousOn_iff_preimage_Ioi.1 hf y
    have hpre : (Ioc c d).indicator f ⁻¹' Ioi y = Ioc c d ∩ u := by
      ext t
      by_cases ht : t ∈ Ioc c d
      · have hiff : f t ∈ Ioi y ↔ t ∈ u := by
          simpa [ht, Ioc_subset_Icc_self ht] using congrArg (t ∈ ·) hu_eq
        simp [ht, hiff]
      · simp [ht]
    exact hpre ▸ measurableSet_Ioc.inter hu_open.measurableSet
  exact hmeas.aemeasurable.congr ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ by simp [ht])

private lemma setLIntegral_Ioc_eq_sum_translate {f : ℝ → ℝ≥0∞} {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 0 < N)
    (hf : ∀ k ∈ Finset.range N,
      AEMeasurable (fun τ ↦ f (τ + k * (L / N))) (volume.restrict (Ioc 0 (L / N)))) :
    ∫⁻ τ in Ioc 0 (L / N), ∑ k ∈ Finset.range N, f (τ + k * (L / N)) =
      ∫⁻ σ in Ioc 0 L, f σ := by
  have hh : 0 < L / N := div_pos hL (Nat.cast_pos.2 hN)
  have hcell (k : ℕ) :
      ∫⁻ τ in Ioc 0 (L / N), f (τ + k * (L / N)) =
        ∫⁻ σ in Ioc (k * (L / N)) ((k + 1) * (L / N)), f σ := by
    have heq :=
      TauCeti.setLIntegral_comp_mul_add_uIoc f (c := 1) one_ne_zero (k * (L / N)) 0 (L / N)
    simp only [one_mul, abs_one, inv_one, ENNReal.ofReal_one, zero_add,
      uIoc_of_le hh.le] at heq
    rw [uIoc_of_le (by linarith : (k : ℝ) * (L / N) ≤ L / N + k * (L / N))] at heq
    rwa [show L / N + (k : ℝ) * (L / N) = ((k : ℝ) + 1) * (L / N) by ring] at heq
  have hcollapse (n : ℕ) :
      ∑ k ∈ Finset.range n, ∫⁻ σ in Ioc (k * (L / N)) ((k + 1) * (L / N)), f σ =
        ∫⁻ σ in Ioc 0 (n * (L / N)), f σ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, ← lintegral_union measurableSet_Ioc
          (Ioc_disjoint_Ioc_of_le le_rfl),
        Ioc_union_Ioc_eq_Ioc (mul_nonneg (Nat.cast_nonneg n) hh.le)
          (by linarith : (n : ℝ) * (L / N) ≤ (n + 1) * (L / N)),
        Nat.cast_succ]
  rw [lintegral_finsetSum' _ hf]
  simp_rw [hcell]
  rw [hcollapse N, mul_div_cancel₀ L (Nat.cast_pos.2 hN).ne']

private lemma exists_grid_shift_lintegral_lt {f : ℝ → ℝ≥0∞} {L I : ℝ≥0∞} {N : ℕ}
    (hL0 : 0 < L) (hLtop : L ≠ ∞) (hI : I ≠ ∞) (hN : 0 < N)
    (hint : ∫⁻ τ in Ioc 0 (L.toReal / N),
      ∑ k ∈ Finset.range N, f (τ + k * (L.toReal / N)) = I) :
    ∃ τ ∈ Ioc 0 (L.toReal / N),
      ENNReal.ofReal (L.toReal / N) * ∑ k ∈ Finset.range N, f (τ + k * (L.toReal / N)) <
        I + (N : ℝ≥0∞)⁻¹ := by
  let h : ℝ := L.toReal / N
  let H : ℝ≥0∞ := ENNReal.ofReal h
  let F : ℝ → ℝ≥0∞ := fun τ ↦ H * ∑ k ∈ Finset.range N, f (τ + k * h)
  have hh : 0 < h := div_pos (ENNReal.toReal_pos hL0.ne' hLtop) (Nat.cast_pos.2 hN)
  have hF_int : ∫⁻ τ in Ioc 0 h, F τ = H * I := by
    simp only [F]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hint]
  by_contra! hge
  have h_le : H * (I + (N : ℝ≥0∞)⁻¹) ≤ H * I := by
    calc H * (I + (N : ℝ≥0∞)⁻¹) = ∫⁻ _ in Ioc 0 h, (I + (N : ℝ≥0∞)⁻¹) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
      _ ≤ ∫⁻ τ in Ioc 0 h, F τ :=
          setLIntegral_mono' measurableSet_Ioc fun τ hτ ↦ hge τ hτ
      _ = H * I := hF_int
  have h_lt : H * I < H * (I + (N : ℝ≥0∞)⁻¹) := by
    rw [mul_add]
    refine ENNReal.lt_add_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI) ?_
    exact (ENNReal.mul_pos (ENNReal.ofReal_pos.2 hh).ne'
      (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top N))).ne'
  exact (h_lt.trans_le h_le).false

private lemma isStrongUpperGradient_rpow_grid_step {U : Type*} [MetricSpace U] {φ : U → EReal}
    {g : U → ℝ≥0∞} {q C : ℝ} (hq : 1 < q) (hC : 0 ≤ C) (hbot : ∀ x, φ x ≠ ⊥)
    (hg : LowerSemicontinuous g) (hdom : ∀ x, g x ≠ ∞ → φ x ≠ ⊤)
    (hglobal : ∀ x y : U, g x ≠ ∞ → φ y ≠ ⊤ →
      (φ x).toReal - (φ y).toReal ≤ (g x).toReal * dist x y + C * dist x y ^ q)
    {η : ℝ → U} {L : ℝ} {I : ℝ≥0∞} {N : ℕ}
    (hL_pos : 0 < L) (hI : I ≠ ∞) (hN : 0 < N)
    (hη_lip : LipschitzOnWith 1 η (Icc 0 L)) (hηL_top : φ (η L) ≠ ⊤)
    (hI_nat : ∫⁻ σ in Ioc 0 L, (g ∘ η) σ = I) :
    ∃ τ ∈ Ioc 0 (L / N), φ (η τ) ≤ φ (η L) + (I : EReal) +
      (((N : ℝ)⁻¹ + C * L ^ q * ((N : ℝ) ^ (q - 1))⁻¹ : ℝ) : EReal) := by
  let h : ℝ := L / N
  have hh : 0 < h := div_pos hL_pos (Nat.cast_pos.2 hN)
  have hNL : (N : ℝ) * h = L := mul_div_cancel₀ L (Nat.cast_pos.2 hN).ne'
  have h_lsc_η : LowerSemicontinuousOn (g ∘ η) (Icc 0 L) :=
    (hg.lowerSemicontinuousOn univ).comp hη_lip.continuousOn (mapsTo_univ _ _)
  have hmaps_shift {k : ℕ} (hk : k < N) {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτh : τ ≤ h) :
      τ + k * h ∈ Icc 0 L := by
    refine ⟨add_nonneg hτ₀ (mul_nonneg (Nat.cast_nonneg k) hh.le), ?_⟩
    have hk1 : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
    nlinarith
  have hae_k : ∀ k ∈ Finset.range N,
      AEMeasurable (fun τ ↦ (g ∘ η) (τ + k * h)) (volume.restrict (Ioc 0 h)) := fun k hk ↦
    aemeasurable_restrict_Ioc_of_lowerSemicontinuousOn
      (h_lsc_η.comp (continuous_id.add continuous_const).continuousOn
        fun τ hτ ↦ hmaps_shift (Finset.mem_range.1 hk) hτ.1 hτ.2)
  have hsum_I : ∫⁻ τ in Ioc 0 h, ∑ k ∈ Finset.range N, (g ∘ η) (τ + k * h) = I := by
    rw [setLIntegral_Ioc_eq_sum_translate hL_pos hN hae_k, hI_nat]
  obtain ⟨τ, hτ, hF_lt⟩ := exists_grid_shift_lintegral_lt (f := g ∘ η)
    (L := ENNReal.ofReal L) (I := I) (ENNReal.ofReal_pos.2 hL_pos) ENNReal.ofReal_ne_top hI hN
    (by simpa [ENNReal.toReal_ofReal hL_pos.le] using hsum_I)
  rw [ENNReal.toReal_ofReal hL_pos.le] at hτ hF_lt
  have hg_ne_top : ∀ k ∈ Finset.range N, g (η (τ + k * h)) ≠ ∞ := fun k hk htop ↦ by
    have hF_ne_top : ENNReal.ofReal h * ∑ j ∈ Finset.range N, g (η (τ + j * h)) ≠ ∞ :=
      (lt_trans hF_lt (ENNReal.add_lt_top.2
        ⟨lt_top_iff_ne_top.2 hI, ENNReal.inv_lt_top.2 (Nat.cast_pos.2 hN)⟩)).ne
    exact hF_ne_top (by
      rw [ENNReal.sum_eq_top.2 ⟨k, hk, htop⟩, ENNReal.mul_top (ENNReal.ofReal_pos.2 hh).ne'])
  let p : ℕ → ℝ := fun k ↦ if k < N then τ + k * h else L
  have hp_mem : ∀ k ≤ N, p k ∈ Icc 0 L := fun k _ ↦ by
    by_cases hkn : k < N
    · simpa [p, hkn] using hmaps_shift hkn hτ.1.le hτ.2
    · simpa [p, hkn] using right_mem_Icc.2 hL_pos.le
  have hp_dist : ∀ k ∈ Finset.range N, dist (η (p k)) (η (p (k + 1))) ≤ h := fun k hk ↦ by
    have hk_lt : k < N := Finset.mem_range.1 hk
    have hed := hη_lip (hp_mem k hk_lt.le) (hp_mem (k + 1) hk_lt)
    rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, Real.dist_eq] at hed
    refine ((ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).1 hed).trans ?_
    by_cases hk1 : k + 1 < N
    · simp only [p, hk_lt, hk1, ↓reduceIte, Nat.cast_succ]
      rw [show τ + k * h - (τ + (k + 1) * h) = -h by ring, abs_neg, abs_of_pos hh]
    · have hkN : (k : ℝ) + 1 = N := by exact_mod_cast le_antisymm hk_lt (Nat.le_of_not_lt hk1)
      simp only [p, hk_lt, hk1, ↓reduceIte]
      have hsub : L - (τ + k * h) = h - τ := by rw [← hNL, ← hkN]; ring
      rw [abs_sub_comm, hsub, abs_of_nonneg (by linarith [hτ.2])]
      linarith [hτ.1]
  have hp_top : ∀ k ≤ N, φ (η (p k)) ≠ ⊤ := fun k _ ↦ by
    by_cases hkn : k < N
    · simpa [p, hkn] using hdom _ (hg_ne_top k (Finset.mem_range.2 hkn))
    · simpa [p, hkn] using hηL_top
  have htele : (φ (η (p 0))).toReal - (φ (η (p N))).toReal ≤
      ∑ k ∈ Finset.range N, ((g (η (p k))).toReal * h + C * h ^ q) := by
    calc (φ (η (p 0))).toReal - (φ (η (p N))).toReal
        = ∑ k ∈ Finset.range N, ((φ (η (p k))).toReal - (φ (η (p (k + 1)))).toReal) := by
          rw [Finset.sum_range_sub' (fun k ↦ (φ (η (p k))).toReal) N]
      _ ≤ ∑ k ∈ Finset.range N, ((g (η (p k))).toReal * dist (η (p k)) (η (p (k + 1))) +
            C * dist (η (p k)) (η (p (k + 1))) ^ q) := Finset.sum_le_sum fun k hk ↦
          hglobal _ _ (by simpa [p, Finset.mem_range.1 hk] using hg_ne_top k hk)
            (hp_top (k + 1) (Finset.mem_range.1 hk))
      _ ≤ ∑ k ∈ Finset.range N, ((g (η (p k))).toReal * h + C * h ^ q) :=
          Finset.sum_le_sum fun k hk ↦ by
            have hrpow : dist (η (p k)) (η (p (k + 1))) ^ q ≤ h ^ q :=
              Real.rpow_le_rpow dist_nonneg (hp_dist k hk) (by linarith)
            gcongr; exact hp_dist k hk
  have hF_real : (ENNReal.ofReal h * ∑ k ∈ Finset.range N, g (η (τ + k * h))).toReal ≤
      I.toReal + (N : ℝ)⁻¹ := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨hI, (ENNReal.inv_lt_top.2 (Nat.cast_pos.2 hN)).ne⟩) hF_lt.le
    rwa [ENNReal.toReal_add hI (ENNReal.inv_lt_top.2 (Nat.cast_pos.2 hN)).ne,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hN),
      ENNReal.toReal_ofReal (inv_nonneg.2 (Nat.cast_nonneg N))] at h1
  have hsum_g : ∑ k ∈ Finset.range N, (g (η (p k))).toReal * h =
      (ENNReal.ofReal h * ∑ k ∈ Finset.range N, g (η (τ + k * h))).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hh.le, ENNReal.toReal_sum hg_ne_top,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk ↦ by simp only [p, Finset.mem_range.1 hk, ↓reduceIte]; ring
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hC_term : ∑ _k ∈ Finset.range N, C * h ^ q = C * L ^ q * ((N : ℝ) ^ (q - 1))⁻¹ := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, show h = L / N from rfl,
      Real.div_rpow hL_pos.le (Nat.cast_nonneg N) q]
    have hrpow_sub : (N : ℝ) / (N : ℝ) ^ q = ((N : ℝ) ^ (q - 1))⁻¹ := by
      rw [← Real.rpow_neg hN_pos.le, neg_sub, Real.rpow_sub hN_pos, Real.rpow_one]
    calc (N : ℝ) * (C * (L ^ q / (N : ℝ) ^ q)) = C * L ^ q * ((N : ℝ) / (N : ℝ) ^ q) := by ring
      _ = C * L ^ q * ((N : ℝ) ^ (q - 1))⁻¹ := by rw [hrpow_sub]
  have hreal_ineq : (φ (η τ)).toReal ≤
      (φ (η L)).toReal + I.toReal + ((N : ℝ)⁻¹ + C * L ^ q * ((N : ℝ) ^ (q - 1))⁻¹) := by
    have hp0 : p 0 = τ := by simp [p, hN]
    have hpN : p N = L := by simp [p]
    rw [Finset.sum_add_distrib, hsum_g, hC_term, hp0, hpN] at htele
    linarith
  refine ⟨τ, hτ, ?_⟩
  have hτ_top : φ (η τ) ≠ ⊤ := (show p 0 = τ by simp [p, hN]) ▸ hp_top 0 hN.le
  rw [← EReal.coe_toReal hτ_top (hbot _), ← EReal.coe_toReal hηL_top (hbot _),
    ← EReal.coe_ennreal_toReal hI, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact hreal_ineq

/-- If `φ : U → EReal` and `g : U → ℝ≥0∞` are lower semicontinuous, `φ` never takes `⊥`, `φ`
is finite wherever `g` is finite, and for some `1 < q` and `0 ≤ C` the global `q`-order slope
inequality `(φ x).toReal - (φ y).toReal ≤ (g x).toReal * dist x y + C * dist x y ^ q` holds
whenever `g x ≠ ∞` and `φ y ≠ ⊤`, then `g` is a strong upper gradient of `φ`. -/
theorem isStrongUpperGradient_of_global_rpow_slope_le {U : Type*} [MetricSpace U]
    {φ : U → EReal} {g : U → ℝ≥0∞} {q C : ℝ} (hq : 1 < q) (hC : 0 ≤ C)
    (hφ : LowerSemicontinuous φ) (hbot : ∀ x, φ x ≠ ⊥) (hg : LowerSemicontinuous g)
    (hdom : ∀ x, g x ≠ ∞ → φ x ≠ ⊤)
    (hglobal : ∀ x y : U, g x ≠ ∞ → φ y ≠ ⊤ →
      (φ x).toReal - (φ y).toReal ≤ (g x).toReal * dist x y + C * dist x y ^ q) :
    TauCeti.IsStrongUpperGradient φ g := by
  rw [TauCeti.isStrongUpperGradient_iff]
  intro γ a b hγ
  wlog hab : a ≤ b generalizing γ a b
  · have h_int_eq : ∀ s t : ℝ,
        ∫⁻ r in Ι s t, TauCeti.metricDerivative γ (-r) =
          ∫⁻ r in Ι (-s) (-t), TauCeti.metricDerivative γ r := fun s t ↦ by
      have heq := TauCeti.setLIntegral_comp_mul_add_uIoc
        (TauCeti.metricDerivative γ) (c := -1) (by norm_num) 0 s t
      simpa only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, ENNReal.ofReal_one, add_zero,
        one_mul] using heq
    have hm_fin : ∫⁻ r in Ι (-a) (-b), TauCeti.metricDerivative γ (-r) ≠ ∞ := by
      rw [h_int_eq, neg_neg, neg_neg]
      exact hγ.lintegral_metricDerivative_lt_top.ne
    have hmem_neg : ∀ {s : ℝ}, s ∈ uIcc (-a) (-b) → -s ∈ uIcc a b := fun {s} hs ↦ by
      rw [mem_uIcc] at hs ⊢
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
    have hγ_neg : AbsolutelyContinuousOnInterval (fun t ↦ γ (-t)) (-a) (-b) :=
      TauCeti.absolutelyContinuousOnInterval_of_edist_le_lintegral hm_fin fun s hs t ht ↦ by
        rw [h_int_eq s t]
        exact hγ.edist_le_lintegral_metricDerivative (hmem_neg hs) (hmem_neg ht)
    have hneg := this (a := -a) (b := -b) (γ := fun t ↦ γ (-t)) hγ_neg (by linarith)
    have heq := TauCeti.setLIntegral_comp_mul_add_uIoc
      (fun t ↦ g (γ t) * TauCeti.metricDerivative γ t) (c := -1) (by norm_num) 0 (-a) (-b)
    simp only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, ENNReal.ofReal_one, add_zero,
      one_mul, neg_neg] at heq
    have hmd : (fun t ↦ g (γ (-t)) * TauCeti.metricDerivative (fun s ↦ γ (-s)) t) =
        fun t ↦ g (γ (-t)) * TauCeti.metricDerivative γ (-t) := by
      ext t
      have := TauCeti.metricDerivative_comp_mul_add γ (-1) 0 t
      simp only [neg_one_mul, abs_neg, abs_one, ENNReal.ofReal_one, add_zero, one_mul] at this
      rw [this]
    simpa only [neg_neg, hmd, heq, uIoc_comm a b] using hneg
  set I := ∫⁻ r in Ι a b, g (γ r) * TauCeti.metricDerivative γ r
  by_cases hI : I = ∞
  · rw [hI, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (hbot _)]
    exact le_top
  by_cases hb_top : φ (γ b) = ⊤
  · rw [hb_top, EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)]
    exact le_top
  let L : ℝ := (eVariationOn γ (Icc a b)).toReal
  let η : ℝ → U := naturalParameterization γ (Icc a b) a
  have hBV := hγ.boundedVariationOn'
  rw [uIcc_of_le hab] at hBV
  have hη0 : η 0 = γ a :=
    hBV.locallyBoundedVariationOn.naturalParameterization_zero (left_mem_Icc.2 hab)
  have hηL : η L = γ b := hBV.naturalParameterization_toReal_eVariationOn hab
  by_cases hL0 : L = 0
  · have h_eq : γ a = γ b := by rw [← hη0, ← hηL, hL0]
    rw [h_eq]
    exact le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)
  have hL_pos : 0 < L := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hL0)
  have hη_lip : LipschitzOnWith 1 η (Icc 0 L) := lipschitzOnWith_naturalParameterization hγ hab
  have hI_nat : ∫⁻ σ in Ioc 0 L, (g ∘ η) σ = I := by
    simpa [I, uIoc_of_le hab] using hg.lintegral_comp_naturalParameterization hγ hab
  choose τ hτ_mem hτ_le using fun n : ℕ ↦
    isStrongUpperGradient_rpow_grid_step hq hC hbot hg hdom hglobal hL_pos hI (Nat.succ_pos n)
      hη_lip (hηL.symm ▸ hb_top) hI_nat
  have hτ_tendsto : Tendsto τ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
      (fun n ↦ (hτ_mem n).1.le) (fun n ↦ (hτ_mem n).2)
  have hτ_nhds : Tendsto τ atTop (𝓝[Icc 0 L] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hτ_tendsto <|
      Eventually.of_forall fun n ↦ ⟨(hτ_mem n).1.le, (hτ_mem n).2.trans
        (div_le_self hL_pos.le (by exact_mod_cast Nat.succ_pos n))⟩
  have hη_tendsto : Tendsto (fun n ↦ η (τ n)) atTop (𝓝 (γ a)) := by
    rw [← hη0]
    exact (hη_lip.continuousOn 0 (left_mem_Icc.2 hL_pos.le)).tendsto.comp hτ_nhds
  have hlsc_lim : φ (γ a) ≤ liminf (fun n ↦ φ (η (τ n))) atTop :=
    (hφ.le_liminf (γ a)).trans (liminf_le_liminf_of_le hη_tendsto)
  have h_err_tendsto : Tendsto (fun n : ℕ ↦ φ (γ b) + (I : EReal) +
      ((((n + 1 : ℕ) : ℝ)⁻¹ + C * L ^ q * (((n + 1 : ℕ) : ℝ) ^ (q - 1))⁻¹ : ℝ) : EReal))
      atTop (𝓝 (φ (γ b) + (I : EReal))) := by
    have hinv : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hrpow_top : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (q - 1))) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.2 hq)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hpow_inv : Tendsto (fun n : ℕ ↦ C * L ^ q * (((n + 1 : ℕ) : ℝ) ^ (q - 1))⁻¹)
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C * L ^ q)).mul (tendsto_inv_atTop_zero.comp hrpow_top)
    have hcoe := (continuous_coe_real_ereal.tendsto ((φ (γ b)).toReal + I.toReal)).comp
      (by simpa using tendsto_const_nhds.add (hinv.add hpow_inv))
    rw [← EReal.coe_toReal hb_top (hbot _), ← EReal.coe_ennreal_toReal hI, ← EReal.coe_add]
    refine hcoe.congr fun n ↦ ?_
    simp [← EReal.coe_add, add_assoc]
  exact hlsc_lim.trans
    ((liminf_le_liminf (Eventually.of_forall fun n ↦ by simpa [hηL] using hτ_le n)).trans_eq
      h_err_tendsto.liminf_eq)

/-- Under `IsDrivingEnergy φ`, `1 < q`, and `0 ≤ μ`, the `μ`-slope `muSlope q μ φ` is a strong
upper gradient for `φ`. -/
theorem isStrongUpperGradient_muSlope {U : Type*} [MetricSpace U] {φ : U → EReal} {q μ : ℝ}
    (hφ : IsDrivingEnergy φ) (hq : 1 < q) (hμ : 0 ≤ μ) :
    TauCeti.IsStrongUpperGradient φ (muSlope q μ φ) := by
  refine isStrongUpperGradient_of_global_rpow_slope_le hq hμ hφ.lowerSemicontinuous hφ.ne_bot
    (lowerSemicontinuous_muSlope hφ hμ) (fun x hx htop ↦ hx (muSlope_of_eq_top q μ htop))
    (fun x y hx hy ↦ ?_)
  have hx_top : φ x ≠ ⊤ := fun htop ↦ hx (muSlope_of_eq_top q μ htop)
  by_cases hyx : y = x
  · subst hyx
    simp [Real.zero_rpow (by linarith : q ≠ 0)]
  have hle_mu : ENNReal.ofReal (max ((φ x).toReal - (φ y).toReal) 0 / dist x y -
      μ * dist x y ^ (q - 1)) ≤ muSlope q μ φ x := by
    rw [muSlope_of_ne_top q μ hx_top]
    exact le_iSup₂_of_le y hyx (by simp [hy])
  have hreal : max ((φ x).toReal - (φ y).toReal) 0 / dist x y - μ * dist x y ^ (q - 1) ≤
      (muSlope q μ φ x).toReal :=
    (le_max_left _ 0).trans ((ENNReal.toReal_ofReal' (r := max ((φ x).toReal - (φ y).toReal) 0 /
      dist x y - μ * dist x y ^ (q - 1))).symm.trans_le (ENNReal.toReal_mono hx hle_mu))
  have hd : 0 < dist x y := dist_pos.2 (Ne.symm hyx)
  have h1 : ((φ x).toReal - (φ y).toReal) / dist x y - μ * dist x y ^ (q - 1) ≤
      (muSlope q μ φ x).toReal :=
    le_trans (sub_le_sub_right (div_le_div_of_nonneg_right (le_max_left _ _) hd.le) _) hreal
  have hmul : ((φ x).toReal - (φ y).toReal) - μ * dist x y ^ (q - 1) * dist x y ≤
      (muSlope q μ φ x).toReal * dist x y := by
    calc ((φ x).toReal - (φ y).toReal) - μ * dist x y ^ (q - 1) * dist x y
        = (((φ x).toReal - (φ y).toReal) / dist x y - μ * dist x y ^ (q - 1)) * dist x y := by
          field_simp [hd.ne']
      _ ≤ (muSlope q μ φ x).toReal * dist x y := mul_le_mul_of_nonneg_right h1 hd.le
  rw [mul_assoc, ← Real.rpow_add_one hd.ne', sub_add_cancel] at hmul
  linarith

/-- Under `IsDrivingEnergy φ`, the global slope `globalSlope φ` is a strong upper gradient
for `φ`. -/
theorem isStrongUpperGradient_globalSlope {U : Type*} [MetricSpace U] {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) :
    TauCeti.IsStrongUpperGradient φ (globalSlope φ) := by
  have heq : globalSlope φ = muSlope 2 0 φ := by
    ext u
    exact (muSlope_zero_eq_globalSlope 2 hφ.ne_bot u).symm
  rw [heq]
  exact isStrongUpperGradient_muSlope hφ one_lt_two le_rfl

/-- Under `IsDrivingEnergy φ` and the slope-approximation identity `localSlope φ = muSlope q μ₀ φ`
for some `0 ≤ μ₀`, `localSlope φ` is lower semicontinuous. -/
theorem lowerSemicontinuous_localSlope_of_eq_muSlope {U : Type*} [MetricSpace U] {φ : U → EReal}
    {q μ₀ : ℝ} (hφ : IsDrivingEnergy φ) (hμ₀ : 0 ≤ μ₀)
    (hA20 : localSlope φ = muSlope q μ₀ φ) :
    LowerSemicontinuous (localSlope φ) :=
  hA20 ▸ lowerSemicontinuous_muSlope hφ hμ₀

/-- Under `IsDrivingEnergy φ` and the slope-approximation identity `localSlope φ = muSlope q μ₀ φ`
for some `1 < q`, `0 ≤ μ₀`, `localSlope φ` is a strong upper gradient for `φ`. -/
theorem isStrongUpperGradient_localSlope_of_eq_muSlope {U : Type*} [MetricSpace U] {φ : U → EReal}
    {q μ₀ : ℝ} (hφ : IsDrivingEnergy φ) (hq : 1 < q) (hμ₀ : 0 ≤ μ₀)
    (hA20 : localSlope φ = muSlope q μ₀ φ) :
    TauCeti.IsStrongUpperGradient φ (localSlope φ) :=
  hA20 ▸ isStrongUpperGradient_muSlope hφ hq hμ₀

private lemma setLIntegral_measurable_minorant_eq {m : ℝ → ℝ≥0∞} {T : ℝ}
    (hint : ∫⁻ r in Ioo 0 T, m r ≠ ∞) :
    ∃ k : ℝ → ℝ≥0∞, Measurable k ∧ (∀ r, k r ≤ m r) ∧
      ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ T →
        ∫⁻ r in Ι s t, k r = ∫⁻ r in Ι s t, m r := by
  obtain ⟨k, hk_meas, hk_le, hk_eq⟩ :=
    exists_measurable_le_lintegral_eq (volume.restrict (Ioo 0 T)) m
  refine ⟨k, hk_meas, hk_le, fun s t hs hst ht ↦ ?_⟩
  have hsub : Ioo s t ⊆ Ioo 0 T := Ioo_subset_Ioo hs ht
  have heq_Ioo : ∫⁻ r in Ioo s t, k r = ∫⁻ r in Ioo s t, m r := by
    refine le_antisymm (setLIntegral_mono' measurableSet_Ioo fun r _ ↦ hk_le r) ?_
    by_contra! hlt
    obtain ⟨h, hh_meas, hh_le, hh_eq⟩ :=
      exists_measurable_le_lintegral_eq (volume.restrict (Ioo s t)) m
    let k' : ℝ → ℝ≥0∞ := fun r ↦ if r ∈ Ioo s t then max (k r) (h r) else k r
    have hk'_meas : Measurable k' := Measurable.ite measurableSet_Ioo (hk_meas.max hh_meas) hk_meas
    have hk'_le : ∀ r, k' r ≤ m r := fun r ↦ by
      dsimp only [k']
      split_ifs
      · exact max_le (hk_le r) (hh_le r)
      · exact hk_le r
    have hk_fin : ∫⁻ r in Ioo 0 T, k r ≠ ∞ := hk_eq ▸ hint
    have h1 : ∫⁻ r in Ioo s t, k r < ∫⁻ r in Ioo s t, k' r := by
      refine lt_of_lt_of_le (hh_eq ▸ hlt) (setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_)
      dsimp only [k']; split_ifs; exact le_max_right _ _
    have h2 : ∫⁻ r in Ioo 0 T \ Ioo s t, k r ≤ ∫⁻ r in Ioo 0 T \ Ioo s t, k' r :=
      setLIntegral_mono' (measurableSet_Ioo.diff measurableSet_Ioo) fun r hr ↦ by
        dsimp only [k']; split_ifs with h_mem
        · exact absurd h_mem hr.2
        · exact le_rfl
    have hu : Ioo s t ∪ (Ioo 0 T \ Ioo s t) = Ioo 0 T := Set.union_sdiff_cancel hsub
    have hk_split : ∫⁻ r in Ioo 0 T, k r =
        (∫⁻ r in Ioo s t, k r) + ∫⁻ r in Ioo 0 T \ Ioo s t, k r := by
      conv_lhs => rw [← hu]
      exact lintegral_union (measurableSet_Ioo.diff measurableSet_Ioo) disjoint_sdiff_self_right
    have hk'_split : ∫⁻ r in Ioo 0 T, k' r =
        (∫⁻ r in Ioo s t, k' r) + ∫⁻ r in Ioo 0 T \ Ioo s t, k' r := by
      conv_lhs => rw [← hu]
      exact lintegral_union (measurableSet_Ioo.diff measurableSet_Ioo) disjoint_sdiff_self_right
    have hfin2 : ∫⁻ r in Ioo 0 T \ Ioo s t, k r ≠ ∞ :=
      ne_top_of_le_ne_top hk_fin (lintegral_mono_set Set.sdiff_subset)
    have hstrict : ∫⁻ r in Ioo 0 T, k r < ∫⁻ r in Ioo 0 T, k' r := by
      rw [hk_split, hk'_split]
      exact ENNReal.add_lt_add_of_lt_of_le hfin2 h1 h2
    have hcontra : ∫⁻ r in Ioo 0 T, k' r ≤ ∫⁻ r in Ioo 0 T, k r := by
      rw [← hk_eq]
      exact setLIntegral_mono' measurableSet_Ioo fun r _ ↦ hk'_le r
    exact (hstrict.trans_le hcontra).false
  rwa [uIoc_of_le hst, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]

/-- `W^{1,1}(0, T)` regularity and extended-real chain-rule bound along an `AC^p([0, T]; U)`
curve for any strong upper gradient `g` with `g (u ·) |u'| ∈ L¹(0, T)`, without requiring
measurability of `g ∘ u`. -/
theorem memW11_comp_of_isStrongUpperGradient_enorm {U : Type*} [MetricSpace U] {φ : U → EReal}
    {g : U → ℝ≥0∞} {p T : ℝ} {u : ℝ → U}
    (hbot : ∀ x, φ x ≠ ⊥) (hg : TauCeti.IsStrongUpperGradient φ g)
    (hp : 1 < p) (hT : 0 < T) (hu : MemACp p T u) (hu0 : u 0 ∈ effectiveDomain φ)
    (hint : ∫⁻ r in Ioo 0 T, g (u r) * TauCeti.metricDerivative u r ≠ ∞) :
    (∀ t ∈ Icc 0 T, u t ∈ effectiveDomain φ) ∧
    (∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ T →
      |(φ (u t)).toReal - (φ (u s)).toReal| ≤
        (∫⁻ r in Ioo s t, g (u r) * TauCeti.metricDerivative u r).toReal) ∧
    AbsolutelyContinuousOnInterval (fun t ↦ (φ (u t)).toReal) 0 T ∧
    (∃ w : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 1,
      ∀ t : Icc 0 T, TauCeti.W1p.intervalRepresentativeL hT w t = (φ (u t)).toReal) ∧
    (∀ᵐ r ∂timeMeasure T,
      ‖deriv (fun t ↦ (φ (u t)).toReal) r‖ₑ ≤ g (u r) * TauCeti.metricDerivative u r) := by
  have hAC := hu.absolutelyContinuousOnInterval hp.le hT.le
  have hint_uIoc : ∫⁻ r in Ι 0 T, g (u r) * TauCeti.metricDerivative u r ≠ ∞ := by
    rwa [uIoc_of_le hT.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hdom : ∀ t ∈ Icc 0 T, u t ∈ effectiveDomain φ := by
    intro t ht
    have hsub : uIcc t 0 ⊆ uIcc 0 T := uIcc_of_le hT.le ▸ uIcc_subset_Icc ht ⟨le_rfl, hT.le⟩
    have hle := hg.le_add_lintegral (hAC.mono hsub)
    have hint_t0 : ∫⁻ r in Ι t 0, g (u r) * TauCeti.metricDerivative u r ≠ ∞ :=
      ne_top_of_le_ne_top hint_uIoc (lintegral_mono_set (uIoc_subset_uIoc_of_uIcc_subset_uIcc hsub))
    intro htop
    have hsum_top : φ (u 0) + (∫⁻ r in Ι t 0, g (u r) * TauCeti.metricDerivative u r : ℝ≥0∞) ≠
        ⊤ :=
      EReal.add_ne_top hu0 (mt EReal.coe_ennreal_eq_top_iff.1 hint_t0)
    rw [htop] at hle
    exact hsum_top (top_le_iff.1 hle)
  have hbound : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ T →
      |(φ (u t)).toReal - (φ (u s)).toReal| ≤
        (∫⁻ r in Ioo s t, g (u r) * TauCeti.metricDerivative u r).toReal := by
    intro s t hs hst ht
    have hs_mem : s ∈ Icc 0 T := ⟨hs, hst.trans ht⟩
    have ht_mem : t ∈ Icc 0 T := ⟨hs.trans hst, ht⟩
    have hφs : φ (u s) = ((φ (u s)).toReal : EReal) :=
      (EReal.coe_toReal (hdom s hs_mem) (hbot _)).symm
    have hφt : φ (u t) = ((φ (u t)).toReal : EReal) :=
      (EReal.coe_toReal (hdom t ht_mem) (hbot _)).symm
    have hsub_st : uIcc s t ⊆ uIcc 0 T := uIcc_of_le hT.le ▸ uIcc_subset_Icc hs_mem ht_mem
    have hAC_st : AbsolutelyContinuousOnInterval u s t := hAC.mono hsub_st
    have hfin_st : ∫⁻ r in Ι s t, g (u r) * TauCeti.metricDerivative u r ≠ ∞ :=
      ne_top_of_le_ne_top hint_uIoc
        (lintegral_mono_set (uIoc_subset_uIoc_of_uIcc_subset_uIcc hsub_st))
    have h1 := hg.le_add_lintegral hAC_st
    have h2 := hg.le_add_lintegral hAC_st.symm
    rw [hφs, hφt, EReal.coe_le_coe_add_coe_ennreal_iff hfin_st] at h1
    rw [hφs, hφt, uIoc_comm, EReal.coe_le_coe_add_coe_ennreal_iff hfin_st] at h2
    have h_eq : ∫⁻ r in Ι s t, g (u r) * TauCeti.metricDerivative u r =
        ∫⁻ r in Ioo s t, g (u r) * TauCeti.metricDerivative u r := by
      rw [uIoc_of_le hst, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    rw [← h_eq]
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have hAC_comp : AbsolutelyContinuousOnInterval (fun t ↦ (φ (u t)).toReal) 0 T := by
    refine TauCeti.absolutelyContinuousOnInterval_of_edist_le_lintegral hint_uIoc
      fun s hs t ht ↦ ?_
    rw [uIcc_of_le hT.le] at hs ht
    wlog hst : s ≤ t generalizing s t
    · rw [edist_comm, uIoc_comm]
      exact this t ht s hs (le_of_not_ge hst)
    have hsub : Ι s t ⊆ Ι 0 T := uIoc_subset_uIoc_of_uIcc_subset_uIcc
      (uIcc_of_le hT.le ▸ uIcc_subset_Icc hs ht)
    have hfin_st : ∫⁻ r in Ι s t, g (u r) * TauCeti.metricDerivative u r ≠ ∞ :=
      ne_top_of_le_ne_top hint_uIoc (lintegral_mono_set hsub)
    have h_eq : ∫⁻ r in Ι s t, g (u r) * TauCeti.metricDerivative u r =
        ∫⁻ r in Ioo s t, g (u r) * TauCeti.metricDerivative u r := by
      rw [uIoc_of_le hst, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    rw [edist_dist, Real.dist_eq, abs_sub_comm]
    refine (ENNReal.ofReal_le_ofReal (hbound hs.1 hst ht.2)).trans ?_
    rw [← h_eq, ENNReal.ofReal_toReal hfin_st]
  have hw11 : ∃ w : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 1,
      ∀ t : Icc 0 T, TauCeti.W1p.intervalRepresentativeL hT w t = (φ (u t)).toReal := by
    have hint_deriv : Integrable (deriv fun t ↦ (φ (u t)).toReal) (volume.restrict (Ioo 0 T)) :=
      (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).2
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).1
          hAC_comp.intervalIntegrable_deriv)
    obtain ⟨w, hw, -⟩ := TauCeti.W1p.existsUnique_intervalRepresentativeL_eq (p := (1 : ℝ≥0∞))
      hT hAC_comp ((memLp_one_iff_integrable).2 hint_deriv)
    exact ⟨w, hw⟩
  have hchain : ∀ᵐ r ∂timeMeasure T,
      ‖deriv (fun t ↦ (φ (u t)).toReal) r‖ₑ ≤ g (u r) * TauCeti.metricDerivative u r := by
    let m : ℝ → ℝ≥0∞ := fun r ↦ g (u r) * TauCeti.metricDerivative u r
    obtain ⟨k, hk_meas, hk_le, hk_eq⟩ := setLIntegral_measurable_minorant_eq hint
    have hk_fin : ∫⁻ r in Ι 0 T, k r ≠ ∞ := (hk_eq le_rfl hT.le le_rfl).symm ▸ hint_uIoc
    have hldt := TauCeti.ae_tendsto_setLIntegral_uIoc_div hk_meas.aemeasurable hk_fin
    have h_uIoc_le : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T →
        edist ((φ (u b)).toReal) ((φ (u a)).toReal) ≤ ∫⁻ τ in Ι a b, k τ := by
      intro a b ha hab hb
      have hsub : Ι a b ⊆ Ι 0 T := uIoc_subset_uIoc_of_uIcc_subset_uIcc
        (uIcc_of_le hT.le ▸ uIcc_subset_Icc ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩)
      have hfin : ∫⁻ τ in Ι a b, m τ ≠ ∞ := ne_top_of_le_ne_top hint_uIoc (lintegral_mono_set hsub)
      rw [edist_dist, Real.dist_eq, hk_eq ha hab hb]
      refine (ENNReal.ofReal_le_ofReal (hbound ha hab hb)).trans ?_
      rw [uIoc_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hfin ⊢
      rw [ENNReal.ofReal_toReal hfin]
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hldt, hAC_comp.ae_differentiableAt] with r hr_ldt hr_diff hr_mem
    have hr_uIcc : r ∈ uIcc 0 T := uIcc_of_le hT.le ▸ Ioo_subset_Icc_self hr_mem
    have h1 : Tendsto (fun s ↦ edist ((φ (u s)).toReal) ((φ (u r)).toReal) / edist s r)
        (𝓝[≠] r) (𝓝 ‖deriv (fun t ↦ (φ (u t)).toReal) r‖ₑ) :=
      (hr_diff hr_uIcc).hasDerivAt.tendsto_edist_div
    have h2 : Tendsto (fun s ↦ (∫⁻ τ in Ι r s, k τ) / edist s r) (𝓝[≠] r) (𝓝 (k r)) :=
      hr_ldt hr_uIcc
    have hle_ev : ∀ᶠ s in 𝓝[≠] r,
        edist ((φ (u s)).toReal) ((φ (u r)).toReal) / edist s r ≤
          (∫⁻ τ in Ι r s, k τ) / edist s r := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hr_mem)] with s hs
      refine ENNReal.div_le_div_right ?_ _
      rcases le_total r s with hrs | hsr
      · exact h_uIoc_le hr_mem.1.le hrs hs.2.le
      · rw [edist_comm, uIoc_comm]; exact h_uIoc_le hs.1.le hsr hr_mem.2.le
    exact (le_of_tendsto_of_tendsto h1 h2 hle_ev).trans (hk_le r)
  exact ⟨hdom, hbound, hAC_comp, hw11, hchain⟩

/-- `W^{1,1}(0, T)` regularity and real-valued chain-rule inequality along an `AC^p([0, T]; U)`
curve for any strong upper gradient `g` whose composition `r ↦ g (u r)` is almost everywhere
measurable and satisfies `g (u ·) |u'| ∈ L¹(0, T)`. -/
theorem memW11_comp_of_isStrongUpperGradient {U : Type*} [MetricSpace U] {φ : U → EReal}
    {g : U → ℝ≥0∞} {p T : ℝ} {u : ℝ → U}
    (hbot : ∀ x, φ x ≠ ⊥) (hg : TauCeti.IsStrongUpperGradient φ g)
    (hg_ae : AEMeasurable (fun r ↦ g (u r)) (timeMeasure T))
    (hp : 1 < p) (hT : 0 < T) (hu : MemACp p T u) (hu0 : u 0 ∈ effectiveDomain φ)
    (hint : ∫⁻ r in Ioo 0 T, g (u r) * TauCeti.metricDerivative u r ≠ ∞) :
    (∀ t ∈ Icc 0 T, u t ∈ effectiveDomain φ) ∧
    (∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ T →
      |(φ (u t)).toReal - (φ (u s)).toReal| ≤
        (∫⁻ r in Ioo s t, g (u r) * TauCeti.metricDerivative u r).toReal) ∧
    AbsolutelyContinuousOnInterval (fun t ↦ (φ (u t)).toReal) 0 T ∧
    (∃ w : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 1,
      ∀ t : Icc 0 T, TauCeti.W1p.intervalRepresentativeL hT w t = (φ (u t)).toReal) ∧
    (∀ᵐ r ∂timeMeasure T,
      |deriv (fun t ↦ (φ (u t)).toReal) r| ≤ (g (u r) * TauCeti.metricDerivative u r).toReal) := by
  obtain ⟨hdom, hbound, hAC_comp, hw11, hchain⟩ :=
    memW11_comp_of_isStrongUpperGradient_enorm hbot hg hp hT hu hu0 hint
  refine ⟨hdom, hbound, hAC_comp, hw11, ?_⟩
  have hAC := hu.absolutelyContinuousOnInterval hp.le hT.le
  have hm_ae : AEMeasurable (fun r ↦ g (u r) * TauCeti.metricDerivative u r) (timeMeasure T) :=
    hg_ae.mul (timeMeasure_eq_restrict_uIoc hT.le ▸ hAC.aemeasurable_metricDerivative)
  have hm_fin : ∀ᵐ r ∂timeMeasure T, g (u r) * TauCeti.metricDerivative u r < ∞ :=
    ae_lt_top' hm_ae hint
  filter_upwards [hchain, hm_fin] with r hr hfin
  rw [Real.eNorm_eq_ofReal_abs] at hr
  exact (ENNReal.ofReal_le_iff_le_toReal hfin.ne).1 hr

/-- Specialization of `memW11_comp_of_isStrongUpperGradient` to any lower semicontinuous
strong upper gradient `g`, where measurability of `r ↦ g (u r)` holds automatically from
continuity of `u`. -/
theorem memW11_comp_of_isStrongUpperGradient_of_lowerSemicontinuous {U : Type*} [MetricSpace U]
    {φ : U → EReal} {g : U → ℝ≥0∞} {p T : ℝ} {u : ℝ → U}
    (hbot : ∀ x, φ x ≠ ⊥) (hg : TauCeti.IsStrongUpperGradient φ g)
    (hg_lsc : LowerSemicontinuous g)
    (hp : 1 < p) (hT : 0 < T) (hu : MemACp p T u) (hu0 : u 0 ∈ effectiveDomain φ)
    (hint : ∫⁻ r in Ioo 0 T, g (u r) * TauCeti.metricDerivative u r ≠ ∞) :
    (∀ t ∈ Icc 0 T, u t ∈ effectiveDomain φ) ∧
    (∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ T →
      |(φ (u t)).toReal - (φ (u s)).toReal| ≤
        (∫⁻ r in Ioo s t, g (u r) * TauCeti.metricDerivative u r).toReal) ∧
    AbsolutelyContinuousOnInterval (fun t ↦ (φ (u t)).toReal) 0 T ∧
    (∃ w : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 1,
      ∀ t : Icc 0 T, TauCeti.W1p.intervalRepresentativeL hT w t = (φ (u t)).toReal) ∧
    (∀ᵐ r ∂timeMeasure T,
      |deriv (fun t ↦ (φ (u t)).toReal) r| ≤ (g (u r) * TauCeti.metricDerivative u r).toReal) := by
  have hg_ae : AEMeasurable (fun r ↦ g (u r)) (timeMeasure T) := by
    have h_lsc_on : LowerSemicontinuousOn (fun r ↦ g (u r)) (Icc 0 T) :=
      (hg_lsc.lowerSemicontinuousOn univ).comp (hu.continuousOn hp.le hT.le) (mapsTo_univ _ _)
    rw [timeMeasure_eq_restrict_Ioc T]
    exact aemeasurable_restrict_Ioc_of_lowerSemicontinuousOn h_lsc_on
  exact memW11_comp_of_isStrongUpperGradient hbot hg hg_ae hp hT hu hu0 hint

end StrongUpperGradients

end Papers.arxiv_2606_14432

end

end
