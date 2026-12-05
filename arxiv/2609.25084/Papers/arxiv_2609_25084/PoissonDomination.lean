/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yitzchak Shmalo, "Finite-state
   counterexamples to Ross's second queueing conjecture", arXiv:2609.25084 (v1),
   https://arxiv.org/abs/2609.25084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25084.ReichWorkload
public import Papers.arxiv_2609_25084.WorkloadExcess
public import Papers.arxiv_2609_25084.StationaryMarkovChain
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.PointProcess.Poisson.Acceptance
public import TauCeti.Probability.PointProcess.Poisson.Construction
public import TauCeti.Probability.PointProcess.Poisson.IntegerValued
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
public import PaperLib.Probability.PointProcess.StationaryPalm.PalmMeasure

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Distributions.Poisson.SmallRate
import TauCeti.Probability.Independence.InfinitePi

/-!
# Coupled Cox Thinning, Workload Processes, and Coupling Bounds

This module constructs the canonical coupled Cox arrival process (`\eqref{eq:arrival}`) via
acceptance thinning of a homogeneous marked Poisson process of intensity `ρ = ε M`, defines the
full and retained workload processes `fullWorkload`, `retainedWorkload`, `fullParallelWorkload`,
`retainedParallelWorkload`, and `meanWorkload`, proves stationarity of `fullWorkload`, and
establishes coupled thinning total-variation bounds `coupling_thinProfile_bound`.

## Main declarations

- `Papers.«arxiv-2609.25084».coxRawIntensity`, `Papers.«arxiv-2609.25084».coxMeasure`,
  `Papers.«arxiv-2609.25084».fullMarkedConfig`, `Papers.«arxiv-2609.25084».retainedMarkedConfig`:
  coupled marked Poisson and Cox arrival configurations on `Ω_F × Measure ((ℝ × ℝ) × ℝ≥0)`.
- `Papers.«arxiv-2609.25084».retainedMarkedConfig_le_fullMarkedConfig`,
  `Papers.«arxiv-2609.25084».isPoissonRandomMeasure_fullMarkedConfig`,
  `Papers.«arxiv-2609.25084».isPoissonRandomMeasure_retainedMarkedConfig_cond`,
  `Papers.«arxiv-2609.25084».ae_fullMarkedConfig_isIntegerValued`,
  `Papers.«arxiv-2609.25084».ae_fullMarkedConfig_simple_Ioc`,
  `Papers.«arxiv-2609.25084».ae_fullMarkedConfig_marks_mem`:
  pathwise thinning domination, conditional Cox Poisson law, and almost-sure regularity.
- `Papers.«arxiv-2609.25084».retainedWorkload`, `Papers.«arxiv-2609.25084».fullWorkload`,
  `Papers.«arxiv-2609.25084».fullParallelWorkload`,
  `Papers.«arxiv-2609.25084».retainedParallelWorkload`,
  `Papers.«arxiv-2609.25084».meanWorkload`,
  `Papers.«arxiv-2609.25084».fullWorkload_identDistrib_shift`:
  stationary workload processes, mean workload `w_ε(c)`, and stationarity of the dominating
  homogeneous workload process.

## Source correspondence

- `main.tex`:
  - Section 2 (`\eqref{eq:arrival}`, `\eqref{eq:reich}`, `\eqref{eq:shot}`):
    `coxRawIntensity`, `coxMeasure`, `fullMarkedConfig`, `retainedMarkedConfig`,
    `retainedMarkedConfig_le_fullMarkedConfig`, `isPoissonRandomMeasure_fullMarkedConfig`,
    `isPoissonRandomMeasure_retainedMarkedConfig_cond`, `retainedWorkload`, `fullWorkload`,
    `fullParallelWorkload`, `retainedParallelWorkload`, `meanWorkload`,
    `fullWorkload_identDistrib_shift`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_25084

/-! ### 1. Coupled Cox thinning construction (`\eqref{eq:arrival}`) -/

section CoxThinning

/-- Base product intensity `(ρ • (Lebesgue × ν_B)) × Lebesgue_ℝ≥0` on `(ℝ × ℝ) × ℝ≥0`
used to couple the dominating homogeneous Poisson process and thinned Cox process. -/
@[expose] def coxRawIntensity (ν_B : Measure ℝ) (ρ : ℝ) : Measure ((ℝ × ℝ) × ℝ≥0) :=
  (ENNReal.ofReal ρ • (volume.prod ν_B)).prod nnvolume

theorem coxRawIntensity_def (ν_B : Measure ℝ) (ρ : ℝ) :
    coxRawIntensity ν_B ρ = (ENNReal.ofReal ρ • (volume.prod ν_B)).prod nnvolume := rfl

private lemma sigmaFinite_smul_prod (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B] (ρ : ℝ) :
    SigmaFinite (ENNReal.ofReal ρ • ((volume : Measure ℝ).prod ν_B)) := by
  refine ⟨⟨{
    set := fun n : ℕ ↦ Set.Ioc (-(n : ℝ)) (n : ℝ) ×ˢ Set.univ
    set_mem := fun _ ↦ Set.mem_univ _
    finite := fun n ↦ by
      rw [smul_apply, smul_eq_mul, Measure.prod_prod, measure_univ, mul_one, Real.volume_Ioc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    spanning := by
      ext ⟨t, b⟩
      simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_Ioc, Set.mem_univ, and_true, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_ge (|t| + 1)
      exact ⟨n, by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  }⟩⟩

instance sigmaFinite_coxRawIntensity {ν_B : Measure ℝ} [IsProbabilityMeasure ν_B] {ρ : ℝ} :
    SigmaFinite (coxRawIntensity ν_B ρ) := by
  unfold coxRawIntensity
  exact @Measure.prod.instSigmaFinite (ℝ × ℝ) ℝ≥0 _ _
    (sigmaFinite_smul_prod ν_B ρ) inferInstance (ν := nnvolume) inferInstance

/-- Canonical sample space `Ω_F × Measure ((ℝ × ℝ) × ℝ≥0)` for the coupled environment and
marked Poisson driver. -/
abbrev CoxSampleSpace (Ω_F : Type*) := Ω_F × Measure ((ℝ × ℝ) × ℝ≥0)

/-- Product probability measure `P_F × (coxRawIntensity ν_B ρ).poissonLaw` on
`CoxSampleSpace Ω_F`. -/
@[expose] def coxMeasure {Ω_F : Type*} [MeasurableSpace Ω_F] (P_F : Measure Ω_F)
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B] (ρ : ℝ) : Measure (CoxSampleSpace Ω_F) :=
  P_F.prod (coxRawIntensity ν_B ρ).poissonLaw

theorem coxMeasure_def {Ω_F : Type*} [MeasurableSpace Ω_F] (P_F : Measure Ω_F)
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B] (ρ : ℝ) :
    coxMeasure P_F ν_B ρ = P_F.prod (coxRawIntensity ν_B ρ).poissonLaw := rfl

instance isProbabilityMeasure_coxMeasure {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B] (ρ : ℝ) :
    IsProbabilityMeasure (coxMeasure P_F ν_B ρ) := by
  unfold coxMeasure
  infer_instance

/-- Unthinned marked Poisson arrival configuration `Â` before acceptance thinning
(retaining uniform marks `u ≤ 1`). -/
@[expose] def fullMarkedConfig {Ω_F : Type*} (ω : CoxSampleSpace Ω_F) : Measure (ℝ × ℝ) :=
  (ω.2.restrict {p : (ℝ × ℝ) × ℝ≥0 | (p.2 : ℝ≥0∞) ≤ 1}).map Prod.fst

theorem fullMarkedConfig_def {Ω_F : Type*} (ω : CoxSampleSpace Ω_F) :
    fullMarkedConfig ω =
      (ω.2.restrict {p : (ℝ × ℝ) × ℝ≥0 | (p.2 : ℝ≥0∞) ≤ 1}).map Prod.fst := rfl

/-- Thinned Cox marked arrival configuration `A` retaining points `(t, b, u)` with
`u ≤ F(ct)/M`. -/
@[expose] def retainedMarkedConfig {Ω_F : Type*} (F : ℝ → Ω_F → ℝ) (M c : ℝ)
    (ω : CoxSampleSpace Ω_F) : Measure (ℝ × ℝ) :=
  (ω.2.restrict
    {p : (ℝ × ℝ) × ℝ≥0 | (p.2 : ℝ≥0∞) ≤ ENNReal.ofReal (F (c * p.1.1) ω.1 / M)}).map Prod.fst

theorem retainedMarkedConfig_def {Ω_F : Type*} (F : ℝ → Ω_F → ℝ) (M c : ℝ)
    (ω : CoxSampleSpace Ω_F) :
    retainedMarkedConfig F M c ω =
      (ω.2.restrict
        {p : (ℝ × ℝ) × ℝ≥0 | (p.2 : ℝ≥0∞) ≤ ENNReal.ofReal (F (c * p.1.1) ω.1 / M)}).map
        Prod.fst := rfl

/-- Pathwise inclusion `A(ω) ≤ Â(ω)` whenever `0 < M` and `F(ct) ≤ M`. -/
theorem retainedMarkedConfig_le_fullMarkedConfig {Ω_F : Type*}
    {F : ℝ → Ω_F → ℝ} {M c : ℝ} (hM : 0 < M)
    (hF_le : ∀ t ω_F, F t ω_F ≤ M) (ω : CoxSampleSpace Ω_F) :
    retainedMarkedConfig F M c ω ≤ fullMarkedConfig ω := by
  refine Measure.map_mono (ω.2.restrict_mono_set fun p hp ↦ ?_) measurable_fst
  simp only [Set.mem_ofPred_eq] at hp ⊢
  have hdiv : F (c * p.1.1) ω.1 / M ≤ 1 := (div_le_one hM).mpr (hF_le _ _)
  exact le_trans hp (by simpa using ENNReal.ofReal_le_ofReal hdiv)

/-- Giry measurability of `fullMarkedConfig`. -/
@[fun_prop] theorem measurable_fullMarkedConfig {Ω_F : Type*} [MeasurableSpace Ω_F] :
    Measurable (fullMarkedConfig : CoxSampleSpace Ω_F → Measure (ℝ × ℝ)) := by
  have hA : MeasurableSet {p : (ℝ × ℝ) × ℝ≥0 | (p.2 : ℝ≥0∞) ≤ 1} :=
    measurableSet_le measurable_snd.coe_nnreal_ennreal measurable_const
  have hres : Measurable fun ω : CoxSampleSpace Ω_F ↦
      ω.2.restrict {p : (ℝ × ℝ) × ℝ≥0 | (p.2 : ℝ≥0∞) ≤ 1} := by
    refine Measure.measurable_measure.mpr fun E hE ↦ ?_
    simpa only [Measure.restrict_apply hE, Function.comp_def] using
      (Measure.measurable_coe (hE.inter hA)).comp measurable_snd
  exact (Measure.measurable_map Prod.fst measurable_fst).comp hres

/-- Giry measurability of `ξ ↦ retainedMarkedConfig F M c (ω_F, ξ)` for fixed `ω_F`. -/
@[fun_prop] theorem measurable_retainedMarkedConfig_snd {Ω_F : Type*} [MeasurableSpace Ω_F]
    {F : ℝ → Ω_F → ℝ} (hF : Measurable (Function.uncurry F)) (M c : ℝ) (ω_F : Ω_F) :
    Measurable fun ξ : Measure ((ℝ × ℝ) × ℝ≥0) ↦ retainedMarkedConfig F M c (ω_F, ξ) := by
  let S : Set ((ℝ × ℝ) × ℝ≥0) :=
    {p | (p.2 : ℝ≥0∞) ≤ ENNReal.ofReal (F (c * p.1.1) ω_F / M)}
  have hS : MeasurableSet S := by
    refine measurableSet_le measurable_snd.coe_nnreal_ennreal ?_
    refine ENNReal.measurable_ofReal.comp (Measurable.div_const ?_ M)
    exact hF.comp
      ((measurable_const.mul (measurable_fst.comp measurable_fst)).prodMk measurable_const)
  have hres : Measurable fun ξ : Measure ((ℝ × ℝ) × ℝ≥0) ↦ ξ.restrict S := by
    refine Measure.measurable_measure.mpr fun E hE ↦ ?_
    simpa only [Measure.restrict_apply hE, Function.comp_def] using
      Measure.measurable_coe (hE.inter hS)
  exact (Measure.measurable_map Prod.fst measurable_fst).comp hres

/-- Under `coxMeasure P_F ν_B ρ`, `fullMarkedConfig` is a homogeneous marked Poisson random
measure with intensity `ρ • (volume × ν_B)`. -/
theorem isPoissonRandomMeasure_fullMarkedConfig {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B] (ρ : ℝ) :
    TauCeti.Probability.IsPoissonRandomMeasure (coxMeasure P_F ν_B ρ)
      (fullMarkedConfig : CoxSampleSpace Ω_F → Measure (ℝ × ℝ))
      (ENNReal.ofReal ρ • (volume.prod ν_B)) := by
  have hraw : TauCeti.Probability.IsPoissonRandomMeasure (coxRawIntensity ν_B ρ).poissonLaw
      (id : Measure ((ℝ × ℝ) × ℝ≥0) → Measure ((ℝ × ℝ) × ℝ≥0))
      (coxRawIntensity ν_B ρ) :=
    TauCeti.Probability.isPoissonRandomMeasure_poissonLaw _
  have hacc0 : TauCeti.Probability.IsPoissonRandomMeasure (coxRawIntensity ν_B ρ).poissonLaw
      (fun ξ : Measure ((ℝ × ℝ) × ℝ≥0) ↦
        (ξ.restrict {p : (ℝ × ℝ) × ℝ≥0 | (p.2 : ℝ≥0∞) ≤ 1}).map Prod.fst)
      ((ENNReal.ofReal ρ • (volume.prod ν_B)).withDensity (fun _ : ℝ × ℝ ↦ (1 : ℝ≥0∞))) :=
    hraw.acceptance_le (f := fun _ : ℝ × ℝ ↦ (1 : ℝ≥0∞)) measurable_const
  have hden1 : (ENNReal.ofReal ρ • (volume.prod ν_B)).withDensity (fun _ : ℝ × ℝ ↦ (1 : ℝ≥0∞)) =
      ENNReal.ofReal ρ • (volume.prod ν_B) := by
    ext E hE; simp
  rw [hden1] at hacc0
  have hlaw : ProbabilityTheory.IdentDistrib
      (fun ξ : Measure ((ℝ × ℝ) × ℝ≥0) ↦
        (ξ.restrict {p : (ℝ × ℝ) × ℝ≥0 | (p.2 : ℝ≥0∞) ≤ 1}).map Prod.fst)
      (fullMarkedConfig : CoxSampleSpace Ω_F → Measure (ℝ × ℝ))
      (coxRawIntensity ν_B ρ).poissonLaw (coxMeasure P_F ν_B ρ) := by
    have hmp : MeasurePreserving (Prod.snd : CoxSampleSpace Ω_F → Measure ((ℝ × ℝ) × ℝ≥0))
        (coxMeasure P_F ν_B ρ) (coxRawIntensity ν_B ρ).poissonLaw :=
      MeasureTheory.measurePreserving_snd
    have hA : MeasurableSet {p : (ℝ × ℝ) × ℝ≥0 | (p.2 : ℝ≥0∞) ≤ 1} :=
      measurableSet_le measurable_snd.coe_nnreal_ennreal measurable_const
    have hmeas0 : Measurable fun ξ : Measure ((ℝ × ℝ) × ℝ≥0) ↦
        (ξ.restrict {p : (ℝ × ℝ) × ℝ≥0 | (p.2 : ℝ≥0∞) ≤ 1}).map Prod.fst :=
      (Measure.measurable_map Prod.fst measurable_fst).comp
        (Measure.measurable_measure.mpr fun E hE ↦ by
          simpa only [Measure.restrict_apply hE, Function.comp_def] using
            Measure.measurable_coe (hE.inter hA))
    exact {
      aemeasurable_fst := hmeas0.aemeasurable
      aemeasurable_snd := measurable_fullMarkedConfig.aemeasurable
      map_eq := by
        rw [← hmp.map_eq, Measure.map_map hmeas0 measurable_snd]
        rfl
    }
  exact hacc0.of_identDistrib measurable_fullMarkedConfig hlaw

/-- Conditional on any environment path `ω_F`, the thinned configuration
`ξ ↦ retainedMarkedConfig F M c (ω_F, ξ)` is a Poisson random measure on `ℝ × ℝ` with
intensity `(volume.withDensity (fun t ↦ ENNReal.ofReal (ε * F (c * t) ω_F))).prod ν_B`. -/
theorem isPoissonRandomMeasure_retainedMarkedConfig_cond {Ω_F : Type*} [MeasurableSpace Ω_F]
    {F : ℝ → Ω_F → ℝ} (hF : Measurable (Function.uncurry F))
    {M ε c : ℝ} (hM : 0 < M) (hε : 0 ≤ ε)
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B] (ω_F : Ω_F) :
    TauCeti.Probability.IsPoissonRandomMeasure (coxRawIntensity ν_B (ε * M)).poissonLaw
      (fun ξ ↦ retainedMarkedConfig F M c (ω_F, ξ))
      ((volume.withDensity fun t ↦ ENNReal.ofReal (ε * F (c * t) ω_F)).prod ν_B) := by
  have hraw : TauCeti.Probability.IsPoissonRandomMeasure (coxRawIntensity ν_B (ε * M)).poissonLaw
      (id : Measure ((ℝ × ℝ) × ℝ≥0) → Measure ((ℝ × ℝ) × ℝ≥0))
      ((ENNReal.ofReal (ε * M) • (volume.prod ν_B)).prod nnvolume) :=
    TauCeti.Probability.isPoissonRandomMeasure_poissonLaw _
  let f : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (F (c * p.1) ω_F / M)
  have hf : Measurable f := by
    refine ENNReal.measurable_ofReal.comp (Measurable.div_const ?_ M)
    exact hF.comp ((measurable_const.mul measurable_fst).prodMk measurable_const)
  have hacc := hraw.acceptance_le hf
  have hden : (ENNReal.ofReal (ε * M) • (volume.prod ν_B)).withDensity f =
      (volume.withDensity fun t ↦ ENNReal.ofReal (ε * F (c * t) ω_F)).prod ν_B := by
    ext E hE
    rw [withDensity_apply _ hE, ← lintegral_indicator hE, Measure.prod_apply hE,
      lintegral_smul_measure, smul_eq_mul,
      lintegral_prod _ (hf.indicator hE).aemeasurable]
    refine Eq.trans
      (b := ∫⁻ t : ℝ, ∫⁻ b : ℝ,
        ENNReal.ofReal (ε * F (c * t) ω_F) * E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, b) ∂ν_B ∂volume)
      ?_ ?_
    · rw [← lintegral_const_mul _ (Measurable.lintegral_prod_right' (hf.indicator hE))]
      refine lintegral_congr fun t ↦ ?_
      have hm_t : Measurable fun b : ℝ ↦ E.indicator f (t, b) :=
        (hf.indicator hE).comp (measurable_const.prodMk measurable_id)
      rw [← lintegral_const_mul (ENNReal.ofReal (ε * M)) hm_t]
      refine lintegral_congr fun b ↦ ?_
      by_cases htb : (t, b) ∈ E
      · simp only [Set.indicator_of_mem htb, f]
        rw [← ENNReal.ofReal_mul (mul_nonneg hε hM.le), mul_one]
        congr 1; field_simp [hM.ne']
      · simp [htb]
    · have hw : Measurable fun t : ℝ ↦ ENNReal.ofReal (ε * F (c * t) ω_F) :=
        ENNReal.measurable_ofReal.comp (measurable_const.mul
          (hF.comp ((measurable_const.mul measurable_id).prodMk measurable_const)))
      have h1_meas : Measurable (E.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ≥0∞))) :=
        measurable_const.indicator hE
      have hsec_fun : (fun t : ℝ ↦ ν_B (Prod.mk t ⁻¹' E)) =
          fun t : ℝ ↦ ∫⁻ b : ℝ, E.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ≥0∞)) (t, b) ∂ν_B := by
        ext t
        rw [← one_mul (ν_B _), ← lintegral_indicator_const (measurable_prodMk_left hE) 1]
        refine lintegral_congr fun b ↦ ?_
        by_cases htb : (t, b) ∈ E <;> simp [htb]
      rw [hsec_fun, lintegral_withDensity_eq_lintegral_mul volume hw
        (Measurable.lintegral_prod_right' h1_meas)]
      refine lintegral_congr fun t ↦ ?_
      dsimp only [Pi.mul_apply]
      have hm_ind_t : Measurable fun b : ℝ ↦ E.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ≥0∞)) (t, b) :=
        h1_meas.comp (measurable_const.prodMk measurable_id)
      rw [← lintegral_const_mul (ENNReal.ofReal (ε * F (c * t) ω_F)) hm_ind_t]
  rwa [hden] at hacc

/-- Almost surely under `coxMeasure P_F ν_B ρ`, `fullMarkedConfig` is integer-valued and locally
finite on bounded time intervals. -/
theorem ae_fullMarkedConfig_isIntegerValued {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B] (ρ : ℝ) :
    ∀ᵐ ω ∂(coxMeasure P_F ν_B ρ),
      (fullMarkedConfig ω).IsIntegerValued ∧
        ∀ a b : ℝ, fullMarkedConfig ω (Set.Ioc a b ×ˢ Set.univ) < ∞ := by
  have hP := isPoissonRandomMeasure_fullMarkedConfig P_F ν_B ρ
  have hInt : ∀ᵐ ω ∂(coxMeasure P_F ν_B ρ), (fullMarkedConfig ω).IsIntegerValued :=
    @TauCeti.Probability.IsPoissonRandomMeasure.ae_isIntegerValued
      _ _ _ _ _ _ _ hP inferInstance (sigmaFinite_smul_prod ν_B ρ)
  have hfin_int : ∀ᵐ ω ∂(coxMeasure P_F ν_B ρ),
      ∀ n : ℕ, fullMarkedConfig ω (Set.Ioc (-(n : ℝ)) (n : ℝ) ×ˢ Set.univ) < ∞ := by
    refine ae_all_iff.mpr fun n ↦ hP.ae_lt_top (measurableSet_Ioc.prod MeasurableSet.univ) ?_
    rw [smul_apply, smul_eq_mul, Measure.prod_prod, measure_univ, mul_one, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  filter_upwards [hInt, hfin_int] with ω hωInt hωFin
  refine ⟨hωInt, fun a b ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (max |a| |b|)
  have ha : -(n : ℝ) ≤ a := by
    have := (le_max_left |a| |b|).trans hn; linarith [neg_abs_le a]
  have hb : b ≤ (n : ℝ) := (le_abs_self b).trans ((le_max_right |a| |b|).trans hn)
  exact (measure_mono (Set.prod_mono (Set.Ioc_subset_Ioc ha hb) Subset.rfl)).trans_lt (hωFin n)

/-- Almost surely under `coxMeasure P_F ν_B ρ`, `fullMarkedConfig` has no duplicate arrival
times in `(0, 1] × ℝ`, so every atom in `(0, 1] × ℝ` has mass `1` and distinct first
coordinates. -/
theorem ae_fullMarkedConfig_simple_Ioc {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B] {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∀ᵐ ω ∂(coxMeasure P_F ν_B ρ),
      ∀ t : ℝ, t ∈ Set.Ioc (0 : ℝ) 1 → fullMarkedConfig ω ({t} ×ˢ Set.univ) ≤ 1 := by
  have hP := isPoissonRandomMeasure_fullMarkedConfig P_F ν_B ρ
  let N_t : CoxSampleSpace Ω_F → Measure ℝ := fun ω ↦ (fullMarkedConfig ω).map Prod.fst
  have hNt : TauCeti.Probability.IsPoissonRandomMeasure (coxMeasure P_F ν_B ρ) N_t
      (ENNReal.ofReal ρ • (volume : Measure ℝ)) := by
    have hm := hP.map (X := ℝ × ℝ) (Y := ℝ) measurable_fst
    have hpush : (ENNReal.ofReal ρ • ((volume : Measure ℝ).prod ν_B)).map Prod.fst =
        ENNReal.ofReal ρ • (volume : Measure ℝ) := by
      ext s hs
      have hpre_s : MeasurableSet (Prod.fst ⁻¹' s : Set (ℝ × ℝ)) :=
        measurable_fst (α := ℝ) (β := ℝ) hs
      rw [Measure.map_apply measurable_fst hs]
      change (ENNReal.ofReal ρ • ((volume : Measure ℝ).prod ν_B)) (Prod.fst ⁻¹' s) =
        ENNReal.ofReal ρ * volume s
      rw [smul_apply, smul_eq_mul,
        Measure.prod_apply (μ := volume) (ν := ν_B) (s := Prod.fst ⁻¹' s) hpre_s]
      congr 1
      have hsec : (fun t : ℝ ↦ ν_B (Prod.mk t ⁻¹' (Prod.fst ⁻¹' s))) =
          s.indicator (fun _ ↦ 1) := by
        ext t
        by_cases ht : t ∈ s
        · have hpre : (Prod.mk t ⁻¹' (Prod.fst ⁻¹' s) : Set ℝ) = Set.univ := by ext b; simp [ht]
          rw [Set.indicator_of_mem ht, hpre, measure_univ]
        · have hpre : (Prod.mk t ⁻¹' (Prod.fst ⁻¹' s) : Set ℝ) = ∅ := by ext b; simp [ht]
          rw [Set.indicator_of_notMem ht, hpre, measure_empty]
      rw [hsec, lintegral_indicator_const hs 1, one_mul]
    rwa [hpush] at hm
  -- Partition `(0, 1]` into `2^k` intervals of length `1 / 2^k` and bound the probability
  -- that any subinterval contains `≥ 2` points by `ρ^2 / 2^k`.
  let Bad (k : ℕ) : Set (CoxSampleSpace Ω_F) :=
    ⋃ j : Fin (2 ^ k), {ω | 2 ≤ N_t ω (Set.Ioc ((j : ℝ) / 2 ^ k) (((j : ℕ) + 1 : ℝ) / 2 ^ k))}
  have hBad_meas (k : ℕ) : MeasurableSet (Bad k) :=
    MeasurableSet.iUnion fun _ ↦ measurableSet_le measurable_const
      ((Measure.measurable_coe measurableSet_Ioc).comp hNt.measurable)
  have hBad_le (k : ℕ) : coxMeasure P_F ν_B ρ (Bad k) ≤ ENNReal.ofReal (ρ ^ 2 / 2 ^ k) := by
    calc coxMeasure P_F ν_B ρ (Bad k)
        ≤ ∑ j : Fin (2 ^ k), coxMeasure P_F ν_B ρ
            {ω | 2 ≤ N_t ω (Set.Ioc ((j : ℝ) / 2 ^ k) (((j : ℕ) + 1 : ℝ) / 2 ^ k))} :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _ : Fin (2 ^ k), ENNReal.ofReal ((ρ / 2 ^ k) ^ 2) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          let I_j := Set.Ioc ((j : ℝ) / 2 ^ k) (((j : ℕ) + 1 : ℝ) / 2 ^ k)
          have hI_fin : (ENNReal.ofReal ρ • volume) I_j < ∞ := by
            rw [smul_apply, smul_eq_mul, Real.volume_Ioc]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
          have hlaw := hNt.hasLaw measurableSet_Ioc hI_fin
          let r_j : ℝ≥0 := ⟨ρ / 2 ^ k, by positivity⟩
          have hmass : ((ENNReal.ofReal ρ • volume) I_j).toNNReal = r_j := by
            apply NNReal.eq
            change (((ENNReal.ofReal ρ • volume) I_j).toNNReal : ℝ) = ρ / 2 ^ k
            have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
            have hnum_nn : (0 : ℝ) ≤ ((j : ℕ) + 1 : ℝ) - (j : ℝ) := by simp
            have hdiff_nn : 0 ≤ (((j : ℕ) + 1 : ℝ) / 2 ^ k - (j : ℝ) / 2 ^ k) := by
              rw [← sub_div]; exact div_nonneg hnum_nn h2k_pos.le
            rw [← ENNReal.coe_toReal, ENNReal.coe_toNNReal hI_fin.ne,
              smul_apply, smul_eq_mul, Real.volume_Ioc,
              ENNReal.toReal_mul, ENNReal.toReal_ofReal hρ, ENNReal.toReal_ofReal hdiff_nn]
            ring
          have hm_eval : Measurable fun ω : CoxSampleSpace Ω_F ↦
              N_t ω (Set.Ioc ((j : ℝ) / 2 ^ k) (((j : ℕ) + 1 : ℝ) / 2 ^ k)) :=
            (Measure.measurable_coe measurableSet_Ioc).comp hNt.measurable
          change (coxMeasure P_F ν_B ρ)
            ((fun ω ↦ N_t ω (Set.Ioc ((j : ℝ) / 2 ^ k) (((j : ℕ) + 1 : ℝ) / 2 ^ k))) ⁻¹'
              Set.Ici 2) ≤ _
          rw [← Measure.map_apply hm_eval measurableSet_Ici, hlaw.map_eq,
            Measure.map_apply measurable_from_top measurableSet_Ici, hmass]
          have hpre : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' Set.Ici 2 = Set.Ici (2 : ℕ) := by
            ext n; simp
          rw [hpre, ← ENNReal.ofReal_toReal
            (measure_ne_top (ProbabilityTheory.poissonMeasure r_j) (Set.Ici 2))]
          refine ENNReal.ofReal_le_ofReal ?_
          exact (TauCeti.Probability.poissonMeasure_real_Ici_two_le r_j).trans (by
            change (ρ / 2 ^ k) ^ 2 / 2 ≤ (ρ / 2 ^ k) ^ 2
            nlinarith [sq_nonneg (ρ / 2 ^ k)])
      _ = ENNReal.ofReal (ρ ^ 2 / 2 ^ k) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          push_cast
          field_simp
  have hBad_tendsto : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (ρ ^ 2 / 2 ^ k)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ ρ ^ 2 * ((1 / 2 : ℝ) ^ k)) atTop (𝓝 (ρ ^ 2 * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (ρ ^ 2)
    rw [mul_zero] at h0
    have heq : (fun k : ℕ ↦ ENNReal.ofReal (ρ ^ 2 / 2 ^ k)) =
        fun k : ℕ ↦ ENNReal.ofReal (ρ ^ 2 * ((1 / 2 : ℝ) ^ k)) := by
      ext k; congr 1; rw [one_div, inv_pow, div_eq_mul_inv]
    rw [heq]
    simpa using ENNReal.tendsto_ofReal h0
  have hsub (k : ℕ) (ω : CoxSampleSpace Ω_F) (hInt : (fullMarkedConfig ω).IsIntegerValued)
      (hnot : ¬ ∀ t : ℝ, t ∈ Set.Ioc (0 : ℝ) 1 → fullMarkedConfig ω ({t} ×ˢ Set.univ) ≤ 1) :
      ω ∈ Bad k := by
    push Not at hnot
    obtain ⟨t, ht, hgt⟩ := hnot
    have ht0 : 0 < t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hmul_pos : 0 < t * (2 : ℝ) ^ k := mul_pos ht0 h2k_pos
    have hmul_le : t * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k := by
      simpa using mul_le_mul_of_nonneg_right ht1 h2k_pos.le
    let c : ℕ := Nat.ceil (t * (2 : ℝ) ^ k)
    have hc_pos : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hmul_pos).ne'
    have hc_le : c ≤ 2 ^ k := by
      rw [Nat.ceil_le]
      exact_mod_cast hmul_le
    let j : ℕ := c - 1
    have hj_lt : j < 2 ^ k := by omega
    have hj_succ : (j + 1 : ℕ) = c := Nat.sub_add_cancel hc_pos
    have hlt_left : (j : ℝ) / 2 ^ k < t := by
      rw [div_lt_iff₀ h2k_pos]
      by_contra hle
      push Not at hle
      have hceil : c ≤ j := Nat.ceil_le.mpr hle
      omega
    have hle_right : t ≤ ((j : ℕ) + 1 : ℝ) / 2 ^ k := by
      rw [le_div_iff₀ h2k_pos]
      have h1 : t * (2 : ℝ) ^ k ≤ (c : ℝ) := Nat.le_ceil _
      have h2 : (c : ℝ) = ((j : ℕ) + 1 : ℝ) := by exact_mod_cast hj_succ.symm
      linarith
    refine mem_iUnion.mpr ⟨⟨j, hj_lt⟩, ?_⟩
    change 2 ≤ N_t ω (Set.Ioc ((j : ℝ) / 2 ^ k) (((j : ℕ) + 1 : ℝ) / 2 ^ k))
    have hsingleton : N_t ω {t} = fullMarkedConfig ω ({t} ×ˢ Set.univ) := by
      dsimp [N_t]
      rw [Measure.map_apply measurable_fst (measurableSet_singleton t)]
      congr 1
      ext ⟨x, b⟩
      simp
    have hsub_I : ({t} : Set ℝ) ⊆ Set.Ioc ((j : ℝ) / 2 ^ k) (((j : ℕ) + 1 : ℝ) / 2 ^ k) :=
      Set.singleton_subset_iff.mpr ⟨hlt_left, hle_right⟩
    have htwo : (2 : ℝ≥0∞) ≤ fullMarkedConfig ω ({t} ×ˢ Set.univ) := by
      by_cases hfin : fullMarkedConfig ω ({t} ×ˢ Set.univ) < ∞
      · obtain ⟨n, hn⟩ :=
          hInt.exists_eq_natCast ((measurableSet_singleton t).prod MeasurableSet.univ) hfin
        rw [hn] at hgt ⊢
        have hn1 : 1 < n := by exact_mod_cast hgt
        exact_mod_cast (show 2 ≤ n by omega)
      · rw [top_unique (not_lt.mp hfin)]
        exact le_top
    calc (2 : ℝ≥0∞) ≤ fullMarkedConfig ω ({t} ×ˢ Set.univ) := htwo
      _ = N_t ω {t} := hsingleton.symm
      _ ≤ N_t ω (Set.Ioc ((j : ℝ) / 2 ^ k) (((j : ℕ) + 1 : ℝ) / 2 ^ k)) := measure_mono hsub_I
  have hzero : coxMeasure P_F ν_B ρ
      {ω : CoxSampleSpace Ω_F |
        ¬ ∀ t : ℝ, t ∈ Set.Ioc (0 : ℝ) 1 → fullMarkedConfig ω ({t} ×ˢ Set.univ) ≤ 1} = 0 := by
    refine le_antisymm ?_ bot_le
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds hBad_tendsto fun k ↦ ?_
    have hae_sub : {ω : CoxSampleSpace Ω_F |
        ¬ ∀ t : ℝ, t ∈ Set.Ioc (0 : ℝ) 1 → fullMarkedConfig ω ({t} ×ˢ Set.univ) ≤ 1}
        ≤ᵐ[coxMeasure P_F ν_B ρ] Bad k := by
      filter_upwards [ae_fullMarkedConfig_isIntegerValued P_F ν_B ρ] with ω hω hnot
      exact hsub k ω hω.1 hnot
    exact (measure_mono_ae hae_sub).trans (hBad_le k)
  exact ae_iff.mpr hzero

/-- Almost surely under `coxMeasure P_F ν_B ρ`, every point `(t, b)` in `fullMarkedConfig ω`
has mark `b` in the `ν_B`-full-measure support `[0, B_max]`. -/
theorem ae_fullMarkedConfig_marks_mem {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B] (ρ B_max : ℝ)
    (hB : ∀ᵐ b ∂ν_B, 0 ≤ b ∧ b ≤ B_max) :
    ∀ᵐ ω ∂(coxMeasure P_F ν_B ρ),
      ∀ᵐ p ∂(fullMarkedConfig ω), 0 ≤ p.2 ∧ p.2 ≤ B_max := by
  have hP := isPoissonRandomMeasure_fullMarkedConfig P_F ν_B ρ
  let E : Set (ℝ × ℝ) := {p | ¬ (0 ≤ p.2 ∧ p.2 ≤ B_max)}
  have hE : MeasurableSet E :=
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)).compl
  have h0 : ∫⁻ ω, ∫⁻ p, E.indicator 1 p ∂(fullMarkedConfig ω) ∂(coxMeasure P_F ν_B ρ) = 0 := by
    rw [hP.lintegral_lintegral_eq (measurable_one.indicator hE), lintegral_smul_measure,
      smul_eq_mul, lintegral_indicator_one hE]
    have hprod0 : (volume.prod ν_B) E = 0 := by
      have hE_eq : E = Set.univ ×ˢ {b : ℝ | ¬ (0 ≤ b ∧ b ≤ B_max)} := by
        ext ⟨t, b⟩; simp [E]
      rw [hE_eq, Measure.prod_prod, ae_iff.mp hB, mul_zero]
    rw [hprod0, mul_zero]
  have hmeas : Measurable fun ω : CoxSampleSpace Ω_F ↦
      ∫⁻ p, E.indicator 1 p ∂(fullMarkedConfig ω) :=
    (Measure.measurable_lintegral (measurable_one.indicator hE)).comp measurable_fullMarkedConfig
  have hae := lintegral_eq_zero_iff hmeas |>.mp h0
  filter_upwards [hae] with ω hω
  rw [lintegral_indicator_one hE] at hω
  exact ae_iff.mpr hω

end CoxThinning

/-! ### 2. Stationary workload processes and mean workload `w_ε(c)` -/

section WorkloadProcesses

/-- Stationary retained Cox workload process `V(t) = V(A.markedShift t)` at time `t`. -/
@[expose] def retainedWorkload {Ω_F : Type*} (F : ℝ → Ω_F → ℝ) (M c t : ℝ)
    (ω : CoxSampleSpace Ω_F) : ℝ :=
  reichWorkloadAt (retainedMarkedConfig F M c ω) t

theorem retainedWorkload_def {Ω_F : Type*} (F : ℝ → Ω_F → ℝ) (M c t : ℝ)
    (ω : CoxSampleSpace Ω_F) :
    retainedWorkload F M c t ω = reichWorkloadAt (retainedMarkedConfig F M c ω) t := rfl

/-- Dominating homogeneous Poisson workload process `V̂(t) = V(Â.markedShift t)` at time `t`. -/
@[expose] def fullWorkload {Ω_F : Type*} (t : ℝ) (ω : CoxSampleSpace Ω_F) : ℝ :=
  reichWorkloadAt (fullMarkedConfig ω) t

theorem fullWorkload_def {Ω_F : Type*} (t : ℝ) (ω : CoxSampleSpace Ω_F) :
    fullWorkload t ω = reichWorkloadAt (fullMarkedConfig ω) t := rfl

/-- Parallel-service workload `S(Â.markedShift t)` of the dominating homogeneous queue. -/
@[expose] def fullParallelWorkload {Ω_F : Type*} (t : ℝ) (ω : CoxSampleSpace Ω_F) : ℝ :=
  parallelWorkload ((fullMarkedConfig ω).markedShift t)

theorem fullParallelWorkload_def {Ω_F : Type*} (t : ℝ) (ω : CoxSampleSpace Ω_F) :
    fullParallelWorkload t ω = parallelWorkload ((fullMarkedConfig ω).markedShift t) := rfl

/-- Parallel-service workload `S(A.markedShift t)` of the retained Cox queue. -/
@[expose] def retainedParallelWorkload {Ω_F : Type*} (F : ℝ → Ω_F → ℝ) (M c t : ℝ)
    (ω : CoxSampleSpace Ω_F) : ℝ :=
  parallelWorkload ((retainedMarkedConfig F M c ω).markedShift t)

theorem retainedParallelWorkload_def {Ω_F : Type*} (F : ℝ → Ω_F → ℝ) (M c t : ℝ)
    (ω : CoxSampleSpace Ω_F) :
    retainedParallelWorkload F M c t ω =
      parallelWorkload ((retainedMarkedConfig F M c ω).markedShift t) := rfl

/-- Mean stationary workload `w_ε(c) = E[V(0)]` under `coxMeasure P_F ν_B (ε * M)`. -/
@[expose] def meanWorkload {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    (F : ℝ → Ω_F → ℝ) (M ε c : ℝ) : ℝ :=
  ∫ ω, retainedWorkload F M c 0 ω ∂(coxMeasure P_F ν_B (ε * M))

theorem meanWorkload_def {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    (F : ℝ → Ω_F → ℝ) (M ε c : ℝ) :
    meanWorkload P_F ν_B F M ε c =
      ∫ ω, retainedWorkload F M c 0 ω ∂(coxMeasure P_F ν_B (ε * M)) := rfl

@[simp]
theorem retainedWorkload_zero {Ω_F : Type*} (F : ℝ → Ω_F → ℝ) (M c : ℝ)
    (ω : CoxSampleSpace Ω_F) :
    retainedWorkload F M c 0 ω = reichWorkload (retainedMarkedConfig F M c ω) := by
  simp [retainedWorkload]

@[simp]
theorem fullWorkload_zero {Ω_F : Type*} (ω : CoxSampleSpace Ω_F) :
    fullWorkload 0 ω = reichWorkload (fullMarkedConfig ω) := by
  simp [fullWorkload]

theorem retainedWorkload_nonneg {Ω_F : Type*} (F : ℝ → Ω_F → ℝ) (M c t : ℝ)
    (ω : CoxSampleSpace Ω_F) :
    0 ≤ retainedWorkload F M c t ω :=
  reichWorkloadAt_nonneg _ _

theorem fullWorkload_nonneg {Ω_F : Type*} (t : ℝ) (ω : CoxSampleSpace Ω_F) :
    0 ≤ fullWorkload t ω :=
  reichWorkloadAt_nonneg _ _

theorem retainedWorkload_le_fullWorkload {Ω_F : Type*}
    {F : ℝ → Ω_F → ℝ} {M : ℝ} (hM : 0 < M)
    (hF_le : ∀ t ω_F, F t ω_F ≤ M) (c t : ℝ) (ω : CoxSampleSpace Ω_F)
    (hfin : reichWorkloadENN ((fullMarkedConfig ω).markedShift t) < ⊤) :
    retainedWorkload F M c t ω ≤ fullWorkload t ω := by
  rw [retainedWorkload, fullWorkload, reichWorkloadAt_apply, reichWorkloadAt_apply]
  have hshift_le : (retainedMarkedConfig F M c ω).markedShift t ≤
      (fullMarkedConfig ω).markedShift t := by
    rw [Measure.markedShift_def, Measure.markedShift_def]
    exact Measure.map_mono (retainedMarkedConfig_le_fullMarkedConfig hM hF_le ω)
      (((measurable_sub_const' t).comp measurable_fst).prodMk measurable_snd)
  exact reichWorkload_mono hshift_le hfin

/-! ### 3. Stationarity of the full and retained workload processes -/

section Stationarity

theorem measurable_reichWorkload_markedShift (t : ℝ) :
    Measurable fun A : Measure (ℝ × ℝ) ↦ reichWorkload (A.markedShift t) :=
  measurable_reichWorkload.comp (Measure.measurable_markedShift t)

/-- Time-shift invariance in distribution of the dominating homogeneous workload process
`t ↦ fullWorkload t ω` under `coxMeasure P_F ν_B ρ`. -/
theorem fullWorkload_identDistrib_shift {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B] (ρ h : ℝ) :
    IdentDistrib (fun ω t ↦ fullWorkload (t + h) ω) (fun ω t ↦ fullWorkload t ω)
      (coxMeasure P_F ν_B ρ) (coxMeasure P_F ν_B ρ) := by
  have hP := isPoissonRandomMeasure_fullMarkedConfig P_F ν_B ρ
  have hP_shift : TauCeti.Probability.IsPoissonRandomMeasure (coxMeasure P_F ν_B ρ)
      (fun ω : CoxSampleSpace Ω_F ↦ (fullMarkedConfig ω).markedShift h)
      (ENNReal.ofReal ρ • (volume.prod ν_B)) := by
    have hm := hP.map (f := fun p : ℝ × ℝ ↦ (p.1 - h, p.2))
      ((measurable_sub_const' h).comp measurable_fst |>.prodMk measurable_snd)
    have hInt : ((ENNReal.ofReal ρ • (volume.prod ν_B)).markedShift h) =
        ENNReal.ofReal ρ • (volume.prod ν_B) := by
      rw [Measure.markedShift_smul, Measure.markedShift_prod,
        Measure.shift_eq_self_of_isAddRightInvariant]
    simp_rw [Measure.markedShift_def] at hInt ⊢
    rwa [hInt] at hm
  have hidA : IdentDistrib (fun ω : CoxSampleSpace Ω_F ↦ (fullMarkedConfig ω).markedShift h)
      fullMarkedConfig (coxMeasure P_F ν_B ρ) (coxMeasure P_F ν_B ρ) :=
    hP_shift.identDistrib hP
  let Φ : Measure (ℝ × ℝ) → ℝ → ℝ := fun A t ↦ reichWorkload (A.markedShift t)
  have hΦ : Measurable Φ := Measurable.of_eval fun t ↦ measurable_reichWorkload_markedShift t
  have hcomp := hidA.comp hΦ
  have heq1 : (Φ ∘ fun ω : CoxSampleSpace Ω_F ↦ (fullMarkedConfig ω).markedShift h) =
      fun ω t ↦ fullWorkload (t + h) ω := by
    ext ω t
    dsimp [Φ]
    rw [fullWorkload, reichWorkloadAt_apply, Measure.markedShift_markedShift, add_comm h t]
  have heq2 : (Φ ∘ fullMarkedConfig) = fun ω : CoxSampleSpace Ω_F ↦ fun t ↦ fullWorkload t ω := by
    ext ω t
    dsimp [Φ]
    rw [fullWorkload, reichWorkloadAt_apply]
  rwa [heq1, heq2] at hcomp

/-- Coupled acceptance-thinning map on the raw marked Poisson driver `ξ_raw` for an arbitrary
intensity profile `g : ℝ → ℝ`. -/
@[expose] def thinProfile (M : ℝ) (g : ℝ → ℝ) (ξ_raw : Measure ((ℝ × ℝ) × ℝ≥0)) : Measure (ℝ × ℝ) :=
  (ξ_raw.restrict {p : (ℝ × ℝ) × ℝ≥0 | (p.2 : ℝ≥0∞) ≤ ENNReal.ofReal (g p.1.1 / M)}).map Prod.fst

theorem thinProfile_def (M : ℝ) (g : ℝ → ℝ) (ξ_raw : Measure ((ℝ × ℝ) × ℝ≥0)) :
    thinProfile M g ξ_raw =
      (ξ_raw.restrict {p : (ℝ × ℝ) × ℝ≥0 | (p.2 : ℝ≥0∞) ≤ ENNReal.ofReal (g p.1.1 / M)}).map
        Prod.fst := rfl

theorem retainedMarkedConfig_eq_thinProfile {Ω_F : Type*} (F : ℝ → Ω_F → ℝ) (M c : ℝ)
    (ω : CoxSampleSpace Ω_F) :
    retainedMarkedConfig F M c ω = thinProfile M (fun s ↦ F (c * s) ω.1) ω.2 := by
  rfl

theorem coupling_thinProfile_bound {ν_B : Measure ℝ} [IsProbabilityMeasure ν_B]
    {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε)
    {g₁ g₂ : ℝ → ℝ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hg₁_nn : ∀ s, 0 ≤ g₁ s) (hg₁_le : ∀ s, g₁ s ≤ M)
    (hg₂_nn : ∀ s, 0 ≤ g₂ s) (hg₂_le : ∀ s, g₂ s ≤ M)
    {a b : ℝ}
    {Φ : Measure (ℝ × ℝ) → ℝ} (hΦ_meas : Measurable Φ)
    {C : ℝ} (hC : 0 ≤ C) (hΦ_bound : ∀ A, |Φ A| ≤ C)
    (hΦ_loc : ∀ A, Φ (A.restrict (Set.Ioc a b ×ˢ Set.univ)) = Φ A) :
    |∫ ξ_raw, Φ (thinProfile M g₁ ξ_raw) ∂(coxRawIntensity ν_B (ε * M)).poissonLaw -
      ∫ ξ_raw, Φ (thinProfile M g₂ ξ_raw) ∂(coxRawIntensity ν_B (ε * M)).poissonLaw| ≤
      2 * C * ε * ∫ s in Set.Ioc a b, |g₁ s - g₂ s| := by
  have hSigma : SigmaFinite (coxRawIntensity ν_B (ε * M)) := inferInstance
  let P_raw := (coxRawIntensity ν_B (ε * M)).poissonLaw
  let Λ_raw := coxRawIntensity ν_B (ε * M)
  have hraw : TauCeti.Probability.IsPoissonRandomMeasure P_raw id Λ_raw :=
    TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ_raw
  have hProb_raw : IsProbabilityMeasure P_raw := by
    dsimp [P_raw]; infer_instance
  let S₁ : Set ((ℝ × ℝ) × ℝ≥0) := {p | (p.2 : ℝ≥0∞) ≤ ENNReal.ofReal (g₁ p.1.1 / M)}
  let S₂ : Set ((ℝ × ℝ) × ℝ≥0) := {p | (p.2 : ℝ≥0∞) ≤ ENNReal.ofReal (g₂ p.1.1 / M)}
  let D : Set ((ℝ × ℝ) × ℝ≥0) :=
    {p | p.1.1 ∈ Set.Ioc a b ∧
      ENNReal.ofReal (min (g₁ p.1.1) (g₂ p.1.1) / M) < (p.2 : ℝ≥0∞) ∧
      (p.2 : ℝ≥0∞) ≤ ENNReal.ofReal (max (g₁ p.1.1) (g₂ p.1.1) / M)}
  have hD_meas : MeasurableSet D :=
    (measurableSet_Ioc.preimage (measurable_fst.comp measurable_fst)).inter
      ((measurableSet_lt (ENNReal.measurable_ofReal.comp
        (((hg₁.min hg₂).comp (measurable_fst.comp measurable_fst)).div_const M))
        measurable_snd.coe_nnreal_ennreal).inter
      (measurableSet_le measurable_snd.coe_nnreal_ennreal
        (ENNReal.measurable_ofReal.comp
          (((hg₁.max hg₂).comp (measurable_fst.comp measurable_fst)).div_const M))))
  have hagree : ∀ ξ_raw : Measure ((ℝ × ℝ) × ℝ≥0), ξ_raw D = 0 →
      Φ (thinProfile M g₁ ξ_raw) = Φ (thinProfile M g₂ ξ_raw) := by
    intro ξ_raw hD0
    rw [← hΦ_loc (thinProfile M g₁ ξ_raw), ← hΦ_loc (thinProfile M g₂ ξ_raw)]
    congr 1
    dsimp [thinProfile]
    ext E hE
    rw [Measure.restrict_apply hE,
      Measure.map_apply measurable_fst (hE.inter (measurableSet_Ioc.prod MeasurableSet.univ)),
      Measure.restrict_apply hE,
      Measure.map_apply measurable_fst (hE.inter (measurableSet_Ioc.prod MeasurableSet.univ))]
    let W : Set ((ℝ × ℝ) × ℝ≥0) := Prod.fst ⁻¹' (E ∩ Set.Ioc a b ×ˢ Set.univ)
    have hW : MeasurableSet W :=
      measurable_fst (hE.inter (measurableSet_Ioc.prod MeasurableSet.univ))
    rw [Measure.restrict_apply hW, Measure.restrict_apply hW]
    have hsub₁ : (W ∩ S₁) \ (W ∩ S₂) ⊆ D := by
      intro p ⟨⟨hpW, hp1⟩, hp2⟩
      have hpa : p.1.1 ∈ Set.Ioc a b := (hpW.2).1
      have hp2' : ¬ (p.2 : ℝ≥0∞) ≤ ENNReal.ofReal (g₂ p.1.1 / M) := fun h ↦ hp2 ⟨hpW, h⟩
      push Not at hp2'
      refine ⟨hpa, ?_, ?_⟩
      · have hmin : min (g₁ p.1.1) (g₂ p.1.1) / M ≤ g₂ p.1.1 / M :=
          div_le_div_of_nonneg_right (min_le_right _ _) hM.le
        exact (ENNReal.ofReal_le_ofReal hmin).trans_lt hp2'
      · have hmax : g₁ p.1.1 / M ≤ max (g₁ p.1.1) (g₂ p.1.1) / M :=
          div_le_div_of_nonneg_right (le_max_left _ _) hM.le
        exact hp1.trans (ENNReal.ofReal_le_ofReal hmax)
    have hsub₂ : (W ∩ S₂) \ (W ∩ S₁) ⊆ D := by
      intro p ⟨⟨hpW, hp2⟩, hp1⟩
      have hpa : p.1.1 ∈ Set.Ioc a b := (hpW.2).1
      have hp1' : ¬ (p.2 : ℝ≥0∞) ≤ ENNReal.ofReal (g₁ p.1.1 / M) := fun h ↦ hp1 ⟨hpW, h⟩
      push Not at hp1'
      refine ⟨hpa, ?_, ?_⟩
      · have hmin : min (g₁ p.1.1) (g₂ p.1.1) / M ≤ g₁ p.1.1 / M :=
          div_le_div_of_nonneg_right (min_le_left _ _) hM.le
        exact (ENNReal.ofReal_le_ofReal hmin).trans_lt hp1'
      · have hmax : g₂ p.1.1 / M ≤ max (g₁ p.1.1) (g₂ p.1.1) / M :=
          div_le_div_of_nonneg_right (le_max_right _ _) hM.le
        exact hp2.trans (ENNReal.ofReal_le_ofReal hmax)
    have hle₁ : ξ_raw (W ∩ S₁) ≤ ξ_raw (W ∩ S₂) := by
      calc ξ_raw (W ∩ S₁) ≤ ξ_raw ((W ∩ S₂) ∪ D) :=
            measure_mono fun p hp ↦ by
              by_cases h2 : p ∈ W ∩ S₂
              · exact Or.inl h2
              · exact Or.inr (hsub₁ ⟨hp, h2⟩)
        _ ≤ ξ_raw (W ∩ S₂) + ξ_raw D := measure_union_le _ _
        _ = ξ_raw (W ∩ S₂) := by rw [hD0, add_zero]
    have hle₂ : ξ_raw (W ∩ S₂) ≤ ξ_raw (W ∩ S₁) := by
      calc ξ_raw (W ∩ S₂) ≤ ξ_raw ((W ∩ S₁) ∪ D) :=
            measure_mono fun p hp ↦ by
              by_cases h1 : p ∈ W ∩ S₁
              · exact Or.inl h1
              · exact Or.inr (hsub₂ ⟨hp, h1⟩)
        _ ≤ ξ_raw (W ∩ S₁) + ξ_raw D := measure_union_le _ _
        _ = ξ_raw (W ∩ S₁) := by rw [hD0, add_zero]
    exact le_antisymm hle₁ hle₂
  have hmeas_thin (g : ℝ → ℝ) (hg : Measurable g) : Measurable (thinProfile M g) := by
    let S : Set ((ℝ × ℝ) × ℝ≥0) := {p | (p.2 : ℝ≥0∞) ≤ ENNReal.ofReal (g p.1.1 / M)}
    have hS : MeasurableSet S :=
      measurableSet_le measurable_snd.coe_nnreal_ennreal
        (ENNReal.measurable_ofReal.comp
          ((hg.comp (measurable_fst.comp measurable_fst)).div_const M))
    have hres : Measurable fun ξ : Measure ((ℝ × ℝ) × ℝ≥0) ↦ ξ.restrict S := by
      refine Measure.measurable_measure.mpr fun E hE ↦ ?_
      simpa only [Measure.restrict_apply hE, Function.comp_def] using
        Measure.measurable_coe (hE.inter hS)
    exact (Measure.measurable_map Prod.fst measurable_fst).comp hres
  have hint₁ : Integrable (fun ξ_raw ↦ Φ (thinProfile M g₁ ξ_raw)) P_raw :=
    Integrable.of_bound (hΦ_meas.comp (hmeas_thin g₁ hg₁)).aestronglyMeasurable C
      (ae_of_all _ fun ξ ↦ by simpa [Real.norm_eq_abs] using hΦ_bound _)
  have hint₂ : Integrable (fun ξ_raw ↦ Φ (thinProfile M g₂ ξ_raw)) P_raw :=
    Integrable.of_bound (hΦ_meas.comp (hmeas_thin g₂ hg₂)).aestronglyMeasurable C
      (ae_of_all _ fun ξ ↦ by simpa [Real.norm_eq_abs] using hΦ_bound _)
  rw [← integral_sub hint₁ hint₂]
  have hdiff_bound (ξ_raw : Measure ((ℝ × ℝ) × ℝ≥0)) :
      ‖Φ (thinProfile M g₁ ξ_raw) - Φ (thinProfile M g₂ ξ_raw)‖ ≤
        {ξ_raw | ξ_raw D ≠ 0}.indicator (fun _ ↦ 2 * C) ξ_raw := by
    by_cases hD0 : ξ_raw D = 0
    · simp [hD0, hagree ξ_raw hD0]
    · rw [Set.indicator_of_mem hD0, Real.norm_eq_abs]
      calc |Φ (thinProfile M g₁ ξ_raw) - Φ (thinProfile M g₂ ξ_raw)|
          ≤ |Φ (thinProfile M g₁ ξ_raw)| + |Φ (thinProfile M g₂ ξ_raw)| := abs_sub _ _
        _ ≤ C + C := add_le_add (hΦ_bound _) (hΦ_bound _)
        _ = 2 * C := by ring
  have hsetD : MeasurableSet {ξ_raw : Measure ((ℝ × ℝ) × ℝ≥0) | ξ_raw D ≠ 0} :=
    (measurableSet_eq_fun (Measure.measurable_coe hD_meas) measurable_const).compl
  have hint_ind : Integrable
      ({ξ_raw : Measure ((ℝ × ℝ) × ℝ≥0) | ξ_raw D ≠ 0}.indicator (fun _ ↦ 2 * C)) P_raw :=
    (integrable_const (2 * C)).indicator hsetD
  have hΛD : Λ_raw D = ENNReal.ofReal (ε * ∫ s in Set.Ioc a b, |g₁ s - g₂ s|) := by
    dsimp [Λ_raw, coxRawIntensity]
    rw [Measure.prod_apply hD_meas, lintegral_smul_measure, smul_eq_mul]
    have hslice (p : ℝ × ℝ) :
        nnvolume (Prod.mk p ⁻¹' D) =
          (Set.Ioc a b).indicator (fun s ↦ ENNReal.ofReal (|g₁ s - g₂ s| / M)) p.1 := by
      by_cases hpa : p.1 ∈ Set.Ioc a b
      · rw [Set.indicator_of_mem hpa]
        have hpre : Prod.mk p ⁻¹' D =
            Set.Ioc (ENNReal.ofReal (min (g₁ p.1) (g₂ p.1) / M)).toNNReal
              (ENNReal.ofReal (max (g₁ p.1) (g₂ p.1) / M)).toNNReal := by
          ext u
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, D, Set.mem_Ioc]
          have hpa' : a < p.1 ∧ p.1 ≤ b := hpa
          rw [and_iff_right hpa']
          refine and_congr ?_ ?_
          · constructor
            · intro h1
              exact (ENNReal.toNNReal_lt_toNNReal ENNReal.ofReal_ne_top ENNReal.coe_ne_top).mpr h1
            · intro h1
              simpa [ENNReal.coe_toNNReal ENNReal.ofReal_ne_top] using ENNReal.coe_lt_coe.mpr h1
          · constructor
            · intro h2
              simpa using ENNReal.toNNReal_mono ENNReal.ofReal_ne_top h2
            · intro h2
              simpa [ENNReal.coe_toNNReal ENNReal.ofReal_ne_top] using ENNReal.coe_le_coe.mpr h2
        rw [hpre, nnvolume_Ioc, ENNReal.coe_sub,
          ENNReal.coe_toNNReal ENNReal.ofReal_ne_top,
          ENNReal.coe_toNNReal ENNReal.ofReal_ne_top,
          ← ENNReal.ofReal_sub _ (div_nonneg (le_min (hg₁_nn _) (hg₂_nn _)) hM.le)]
        congr 1
        rw [← sub_div, max_sub_min_eq_abs, abs_sub_comm]
      · rw [Set.indicator_of_notMem hpa]
        have hemp : Prod.mk p ⁻¹' D = ∅ := by
          ext u
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, D, Set.mem_empty_iff_false,
            iff_false, not_and]
          intro hmem
          exact False.elim (hpa hmem)
        rw [hemp, measure_empty]
    simp_rw [hslice]
    let ind_fn : ℝ → ℝ≥0∞ :=
      (Set.Ioc a b).indicator (fun s ↦ ENNReal.ofReal (|g₁ s - g₂ s| / M))
    have hm_ind : Measurable ind_fn :=
      (ENNReal.measurable_ofReal.comp
        ((continuous_abs.measurable.comp (hg₁.sub hg₂)).div_const M)).indicator measurableSet_Ioc
    change ENNReal.ofReal (ε * M) *
      ∫⁻ z : ℝ × ℝ, (ind_fn ∘ Prod.fst) z ∂(volume.prod ν_B) = _
    rw [lintegral_prod _ (hm_ind.comp measurable_fst).aemeasurable]
    simp_rw [Function.comp_apply, lintegral_const, measure_univ, mul_one]
    have hm_abs : Measurable fun s ↦ ENNReal.ofReal (|g₁ s - g₂ s| / M) :=
      ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp (hg₁.sub hg₂)).div_const M)
    rw [lintegral_indicator measurableSet_Ioc,
      ← lintegral_const_mul (ENNReal.ofReal (ε * M)) hm_abs]
    have hnonneg : ∀ s, 0 ≤ ε * |g₁ s - g₂ s| := fun s ↦ mul_nonneg hε (abs_nonneg _)
    have hint_raw : Integrable (fun s ↦ |g₁ s - g₂ s|) (volume.restrict (Set.Ioc a b)) := by
      refine Integrable.of_bound
        (continuous_abs.measurable.comp (hg₁.sub hg₂)).aestronglyMeasurable M ?_
      filter_upwards with s
      rw [Real.norm_eq_abs, abs_abs, abs_le]
      constructor <;> linarith [hg₁_nn s, hg₁_le s, hg₂_nn s, hg₂_le s]
    have hint_abs : Integrable (fun s ↦ ε * |g₁ s - g₂ s|) (volume.restrict (Set.Ioc a b)) :=
      hint_raw.const_mul ε
    rw [← integral_const_mul ε (fun s ↦ |g₁ s - g₂ s|),
      ofReal_integral_eq_lintegral_ofReal hint_abs (ae_of_all _ hnonneg)]
    refine lintegral_congr fun s ↦ ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg hε hM.le)]
    congr 1
    field_simp [hM.ne']
  have hprobD : P_raw {ξ_raw : Measure ((ℝ × ℝ) × ℝ≥0) | ξ_raw D ≠ 0} ≤ Λ_raw D := by
    have hae_int : ∀ᵐ ξ_raw ∂P_raw, ξ_raw D ≠ 0 → 1 ≤ ξ_raw D := by
      filter_upwards [hraw.ae_isIntegerValued] with ξ_raw hInt hne
      by_cases hfin : ξ_raw D < ∞
      · obtain ⟨n, hn⟩ := hInt.exists_eq_natCast hD_meas hfin
        dsimp only [id_eq] at hn
        rw [hn] at hne ⊢
        have hn0 : n ≠ 0 := fun h0 ↦ hne (by simp [h0])
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
      · rw [top_unique (not_lt.mp hfin)]
        exact le_top
    calc P_raw {ξ_raw : Measure ((ℝ × ℝ) × ℝ≥0) | ξ_raw D ≠ 0}
        ≤ P_raw {ξ_raw : Measure ((ℝ × ℝ) × ℝ≥0) | 1 ≤ ξ_raw D} :=
          measure_mono_ae hae_int
      _ = 1 * P_raw {ξ_raw : Measure ((ℝ × ℝ) × ℝ≥0) | 1 ≤ ξ_raw D} := (one_mul _).symm
      _ ≤ ∫⁻ ξ_raw, ξ_raw D ∂P_raw :=
          mul_meas_ge_le_lintegral (Measure.measurable_coe hD_meas) 1
      _ = Λ_raw D := by
          have heq_l : (∫⁻ ξ_raw, ξ_raw D ∂P_raw) =
              ∫⁻ ξ_raw, ∫⁻ x, D.indicator 1 x ∂ξ_raw ∂P_raw :=
            lintegral_congr fun ξ_raw ↦ (lintegral_indicator_one hD_meas).symm
          rw [heq_l]
          simpa only [id_eq, lintegral_indicator_one hD_meas] using
            hraw.lintegral_lintegral_eq (measurable_one.indicator hD_meas)
  calc |∫ ξ_raw, (Φ (thinProfile M g₁ ξ_raw) - Φ (thinProfile M g₂ ξ_raw)) ∂P_raw|
      = ‖∫ ξ_raw, (Φ (thinProfile M g₁ ξ_raw) - Φ (thinProfile M g₂ ξ_raw)) ∂P_raw‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ ξ_raw, ‖Φ (thinProfile M g₁ ξ_raw) - Φ (thinProfile M g₂ ξ_raw)‖ ∂P_raw :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ξ_raw, {ξ_raw | ξ_raw D ≠ 0}.indicator (fun _ ↦ 2 * C) ξ_raw ∂P_raw :=
        integral_mono (hint₁.sub hint₂).norm hint_ind hdiff_bound
    _ = (2 * C) * P_raw.real {ξ_raw | ξ_raw D ≠ 0} := by
        rw [integral_indicator hsetD, setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ (2 * C) * (ε * ∫ s in Set.Ioc a b, |g₁ s - g₂ s|) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hfinD : Λ_raw D ≠ ⊤ := by rw [hΛD]; exact ENNReal.ofReal_ne_top
        have hreal : P_raw.real {ξ_raw | ξ_raw D ≠ 0} ≤ (Λ_raw D).toReal :=
          ENNReal.toReal_mono hfinD hprobD
        rw [hΛD, ENNReal.toReal_ofReal] at hreal
        · exact hreal
        · refine mul_nonneg hε (setIntegral_nonneg measurableSet_Ioc fun s _ ↦ abs_nonneg _)
    _ = 2 * C * ε * ∫ s in Set.Ioc a b, |g₁ s - g₂ s| := by ring

end Stationarity

end WorkloadProcesses

end Papers.arxiv_2609_25084
