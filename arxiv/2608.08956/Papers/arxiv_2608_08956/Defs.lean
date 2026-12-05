module

/- Source paper attribution (adapted work):
   Adapted from: George Adu-Boahen, Troy Day, Michael J. Plank, and Amy Hurford,
   "Regional factors determine the feasibility of an elimination strategy",
   arXiv:2608.08956v1, https://arxiv.org/abs/2608.08956v1. Copyright (c) 2026
   George Adu-Boahen, Troy Day, Michael J. Plank, and Amy Hurford, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Epidemic Importation Control Model, Public Health Strategies, and Pontryagin System

Core mathematical definitions and foundational APIs under standard Lean axioms for
George Adu-Boahen, Troy Day, Michael J. Plank, and Amy Hurford, *"Regional factors determine
the feasibility of an elimination strategy"* (`arXiv:2608.08956v1`,
`BMB-draft.tex`).

This module formalizes:
- piecewise-continuous and measurable bounded controls on compact intervals, together with
  single-switch bang-bang controls;
- the five-compartment deterministic epidemic and control-resource ODE system (both piecewise-$C^1$
  and Carathéodory formulations), terminal resource-budget constraints, and cumulative community
  infection cost functional;
- the basic and control reproduction numbers, community isolation and transmission thresholds, and
  the four public health outcome categories (elimination/suppression, mitigation, and their
  resurgent counterparts);
- the Pontryagin Hamiltonian, full six-variable adjoint system (including constancy of the resource
  and objective multipliers), reduced switching functions, and Karush–Kuhn–Tucker extremal system.

## Main declarations

- **Piecewise-continuous & admissible controls**:
  `Papers.arxiv_2608_08956.IsPiecewiseContinuousOn`,
  `Papers.arxiv_2608_08956.IsPiecewiseContinuousOn.of_continuousOn`,
  `Papers.arxiv_2608_08956.isPiecewiseContinuousOn_const`,
  `Papers.arxiv_2608_08956.IsPiecewiseContinuousOn.aestronglyMeasurable`,
  `Papers.arxiv_2608_08956.bangBangControl`, `Papers.arxiv_2608_08956.bangBangControl_mem_Icc`,
  `Papers.arxiv_2608_08956.continuousAt_bangBangControl_of_ne`,
  `Papers.arxiv_2608_08956.isPiecewiseContinuousOn_bangBangControl`,
  `Papers.arxiv_2608_08956.IsAdmissibleControl`,
  `Papers.arxiv_2608_08956.IsMeasurableAdmissibleControl`,
  `Papers.arxiv_2608_08956.IsAdmissibleControl.isMeasurableAdmissibleControl`,
  `Papers.arxiv_2608_08956.isAdmissibleControl_zero`,
  `Papers.arxiv_2608_08956.isAdmissibleControl_bangBangControl`.
- **Epidemic & resource dynamics, constraints, and cost**:
  `Papers.arxiv_2608_08956.susceptibleRate`, `Papers.arxiv_2608_08956.communityInfectedRate`,
  `Papers.arxiv_2608_08956.travellerInfectedRate`,
  `Papers.arxiv_2608_08956.communityResourceRate`,
  `Papers.arxiv_2608_08956.travellerResourceRate`,
  `Papers.arxiv_2608_08956.IsEpidemicTrajectory`,
  `Papers.arxiv_2608_08956.IsCaratheodoryEpidemicTrajectory`,
  `Papers.arxiv_2608_08956.IsResourceFeasible`, `Papers.arxiv_2608_08956.outbreakCost`.
- **Reproduction numbers, thresholds, & public health strategies**:
  `Papers.arxiv_2608_08956.basicReproductionNumber`,
  `Papers.arxiv_2608_08956.controlReproductionNumber`,
  `Papers.arxiv_2608_08956.communityIsolationThreshold`,
  `Papers.arxiv_2608_08956.transmissionThreshold`,
  `Papers.arxiv_2608_08956.IsEliminationOrSuppression`, `Papers.arxiv_2608_08956.IsMitigation`,
  `Papers.arxiv_2608_08956.IsResurgenceAfterEliminationOrSuppression`,
  `Papers.arxiv_2608_08956.IsResurgenceAfterMitigation`.
- **Pontryagin Hamiltonian, adjoint equations, switching functions, & extremals**:
  `Papers.arxiv_2608_08956.costatePsi`, `Papers.arxiv_2608_08956.epidemicHamiltonian`,
  `Papers.arxiv_2608_08956.switchingFunction1`, `Papers.arxiv_2608_08956.switchingFunction2`,
  `Papers.arxiv_2608_08956.IsFullAdjointTrajectory`,
  `Papers.arxiv_2608_08956.const_of_isFullAdjointTrajectory`,
  `Papers.arxiv_2608_08956.IsPontryaginExtremal`.

## Source correspondence

Anchored to `BMB-draft.tex`:
- Section 2.1 (`\label{sec:epi}`, Equations `\label{mm1}`, `\label{mm2}`, `\label{mm}`, line 162,
  `\label{eq:U2-}`): `Papers.arxiv_2608_08956.susceptibleRate`,
  `Papers.arxiv_2608_08956.communityInfectedRate`,
  `Papers.arxiv_2608_08956.travellerInfectedRate`,
  `Papers.arxiv_2608_08956.communityResourceRate`,
  `Papers.arxiv_2608_08956.travellerResourceRate`,
  `Papers.arxiv_2608_08956.IsEpidemicTrajectory`,
  `Papers.arxiv_2608_08956.IsCaratheodoryEpidemicTrajectory`.
- Section 2.2 (`\label{sec:constraints}`, lines 175–187, Equation `\label{rc2}`):
  `Papers.arxiv_2608_08956.IsPiecewiseContinuousOn`,
  `Papers.arxiv_2608_08956.IsAdmissibleControl`,
  `Papers.arxiv_2608_08956.IsMeasurableAdmissibleControl`,
  `Papers.arxiv_2608_08956.IsResourceFeasible`.
- Section 2.3 (`\label{sec:cost}`, Equation `\label{obj}`):
  `Papers.arxiv_2608_08956.outbreakCost`.
- Section 2.7 (`\label{sec:PH_strategies}`, line 219, Table 1 `\label{tab:strategy-defns}`),
  Table 2 (`\label{tab:params}`, line 260), and Section 3.2 (lines 539, 545):
  `Papers.arxiv_2608_08956.basicReproductionNumber`,
  `Papers.arxiv_2608_08956.controlReproductionNumber`,
  `Papers.arxiv_2608_08956.communityIsolationThreshold`,
  `Papers.arxiv_2608_08956.transmissionThreshold`,
  `Papers.arxiv_2608_08956.IsEliminationOrSuppression`, `Papers.arxiv_2608_08956.IsMitigation`,
  `Papers.arxiv_2608_08956.IsResurgenceAfterEliminationOrSuppression`,
  `Papers.arxiv_2608_08956.IsResurgenceAfterMitigation`.
- Section 3.1 (lines 286–336, Equations `\label{eq:ad1}`–`\label{eq:adend}`):
  `Papers.arxiv_2608_08956.bangBangControl`, `Papers.arxiv_2608_08956.costatePsi`,
  `Papers.arxiv_2608_08956.epidemicHamiltonian`, `Papers.arxiv_2608_08956.switchingFunction1`,
  `Papers.arxiv_2608_08956.switchingFunction2`,
  `Papers.arxiv_2608_08956.IsFullAdjointTrajectory`,
  `Papers.arxiv_2608_08956.const_of_isFullAdjointTrajectory`,
  `Papers.arxiv_2608_08956.IsPontryaginExtremal`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2608_08956

/-! ### 1. Piecewise-continuous controls -/

/-- A function `u : ℝ → ℝ` is piecewise continuous on `[a, b]` if it is continuous on `(a, b) \ F`
for some finite exception set `F : Finset ℝ`, has finite right-hand limits at every `t ∈ [a, b)`,
and has finite left-hand limits at every `t ∈ (a, b]`. -/
def IsPiecewiseContinuousOn (u : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ F : Finset ℝ,
    ContinuousOn u (Ioo a b \ (F : Set ℝ)) ∧
    (∀ t ∈ Ico a b, ∃ L : ℝ, Tendsto u (𝓝[>] t) (𝓝 L)) ∧
    (∀ t ∈ Ioc a b, ∃ L : ℝ, Tendsto u (𝓝[<] t) (𝓝 L))

/-- Definitional unfolding of `Papers.arxiv_2608_08956.IsPiecewiseContinuousOn`. -/
theorem isPiecewiseContinuousOn_def (u : ℝ → ℝ) (a b : ℝ) :
    IsPiecewiseContinuousOn u a b =
      (∃ F : Finset ℝ,
        ContinuousOn u (Ioo a b \ (F : Set ℝ)) ∧
        (∀ t ∈ Ico a b, ∃ L : ℝ, Tendsto u (𝓝[>] t) (𝓝 L)) ∧
        (∀ t ∈ Ioc a b, ∃ L : ℝ, Tendsto u (𝓝[<] t) (𝓝 L))) := rfl

@[simp, grind =]
theorem isPiecewiseContinuousOn_iff (u : ℝ → ℝ) (a b : ℝ) :
    IsPiecewiseContinuousOn u a b ↔
      ∃ F : Finset ℝ,
        ContinuousOn u (Ioo a b \ (F : Set ℝ)) ∧
        (∀ t ∈ Ico a b, ∃ L : ℝ, Tendsto u (𝓝[>] t) (𝓝 L)) ∧
        (∀ t ∈ Ioc a b, ∃ L : ℝ, Tendsto u (𝓝[<] t) (𝓝 L)) := Iff.rfl

/-- Every function continuous on `[a, b]` is piecewise continuous on `[a, b]`. -/
theorem IsPiecewiseContinuousOn.of_continuousOn {u : ℝ → ℝ} {a b : ℝ}
    (hu : ContinuousOn u (Icc a b)) : IsPiecewiseContinuousOn u a b := by
  refine ⟨∅, hu.mono (sdiff_subset.trans Ioo_subset_Icc_self), ?_, ?_⟩
  · intro t ht
    refine ⟨u t, (hu t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin ?_⟩
    exact mem_of_superset (Ioc_mem_nhdsGT ht.2) fun s hs ↦ ⟨ht.1.trans hs.1.le, hs.2⟩
  · intro t ht
    refine ⟨u t, (hu t ⟨ht.1.le, ht.2⟩).mono_of_mem_nhdsWithin ?_⟩
    exact mem_of_superset (Ico_mem_nhdsLT ht.1) fun s hs ↦ ⟨hs.1, hs.2.le.trans ht.2⟩

/-- Every constant function is piecewise continuous on `[a, b]`. -/
theorem isPiecewiseContinuousOn_const (c a b : ℝ) :
    IsPiecewiseContinuousOn (fun _ ↦ c) a b :=
  IsPiecewiseContinuousOn.of_continuousOn continuousOn_const

/-- Every piecewise-continuous function on `[a, b]` (with `a ≤ b`) is a.e. strongly measurable with
respect to Lebesgue measure restricted to `[a, b]`. -/
theorem IsPiecewiseContinuousOn.aestronglyMeasurable {u : ℝ → ℝ} {a b : ℝ}
    (hu : IsPiecewiseContinuousOn u a b) (hab : a ≤ b) :
    AEStronglyMeasurable u (volume.restrict (Icc a b)) := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · rw [Icc_self, Measure.restrict_eq_zero.mpr (measure_singleton a)]
    exact aestronglyMeasurable_zero_measure u
  · obtain ⟨F, hcont, _, _⟩ := hu
    have hs_meas : MeasurableSet (Ioo a b \ (F : Set ℝ)) :=
      (isOpen_Ioo.sdiff F.finite_toSet.isClosed).measurableSet
    have hu_s : AEStronglyMeasurable u (volume.restrict (Ioo a b \ (F : Set ℝ))) :=
      hcont.aestronglyMeasurable hs_meas
    let E : Finset ℝ := insert a (insert b F)
    have hE_ae : ∀ᵐ t ∂volume, t ∉ (E : Set ℝ) :=
      compl_mem_ae_iff.mpr (E.finite_toSet.measure_zero volume)
    have hae_set : (Ioo a b \ (F : Set ℝ) : Set ℝ) =ᵐ[volume] Icc a b := by
      filter_upwards [hE_ae] with t ht
      simp only [E, Finset.coe_insert, mem_insert_iff, not_or] at ht
      rcases ht with ⟨hta, htb, htF⟩
      exact ⟨fun h ↦ Ioo_subset_Icc_self h.1,
        fun h ↦ ⟨⟨h.1.lt_of_ne' hta, h.2.lt_of_ne htb⟩, htF⟩⟩
    rwa [Measure.restrict_congr_set hae_set] at hu_s

/-! ### 2. Bang-bang single-switch control -/

/-- Single-switch bang-bang control equal to `uMax` on `(-∞, τ)` and `0` on `[τ, ∞)`. -/
noncomputable def bangBangControl (uMax τ t : ℝ) : ℝ :=
  if t < τ then uMax else 0

/-- Definitional unfolding of `Papers.arxiv_2608_08956.bangBangControl`. -/
theorem bangBangControl_def (uMax τ t : ℝ) :
    bangBangControl uMax τ t = if t < τ then uMax else 0 := rfl

@[simp, grind =]
theorem bangBangControl_of_lt {uMax τ t : ℝ} (h : t < τ) :
    bangBangControl uMax τ t = uMax := by
  simp [bangBangControl, h]

@[simp, grind =]
theorem bangBangControl_of_ge {uMax τ t : ℝ} (h : τ ≤ t) :
    bangBangControl uMax τ t = 0 := by
  simp [bangBangControl, not_lt.mpr h]

/-- For `0 ≤ uMax`, `bangBangControl uMax τ` takes values in `[0, uMax]` everywhere. -/
theorem bangBangControl_mem_Icc {uMax τ t : ℝ} (hu : 0 ≤ uMax) :
    bangBangControl uMax τ t ∈ Icc 0 uMax := by
  by_cases h : t < τ
  · simp [h, hu]
  · simp [le_of_not_gt h, hu]

/-- `bangBangControl uMax τ` is continuous at every point `t ≠ τ`. -/
theorem continuousAt_bangBangControl_of_ne {uMax τ t : ℝ} (h : t ≠ τ) :
    ContinuousAt (bangBangControl uMax τ) t := by
  rcases h.lt_or_gt with hlt | hgt
  · refine (continuousAt_const (y := uMax)).congr ?_
    filter_upwards [Iio_mem_nhds hlt] with s hs
    exact (bangBangControl_of_lt hs).symm
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Ioi_mem_nhds hgt] with s (hs : τ < s)
    exact (bangBangControl_of_ge hs.le).symm

/-- Every single-switch bang-bang control `bangBangControl uMax τ` is piecewise continuous on any
interval `[a, b]`. -/
theorem isPiecewiseContinuousOn_bangBangControl (uMax τ a b : ℝ) :
    IsPiecewiseContinuousOn (bangBangControl uMax τ) a b := by
  refine ⟨{τ}, ?_, ?_, ?_⟩
  · intro t ht
    have hne : t ≠ τ := by simpa using ht.2
    exact (continuousAt_bangBangControl_of_ne hne).continuousWithinAt
  · intro t _
    by_cases h : t < τ
    · refine ⟨uMax, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsGT h] with s hs
      exact (bangBangControl_of_lt hs.2).symm
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      have hge : τ ≤ t := le_of_not_gt h
      filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
      exact (bangBangControl_of_ge (hge.trans hs.le)).symm
  · intro t _
    by_cases h : t ≤ τ
    · refine ⟨uMax, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
      exact (bangBangControl_of_lt (hs.trans_le h)).symm
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      have hgt : τ < t := lt_of_not_ge h
      filter_upwards [Ioo_mem_nhdsLT hgt] with s hs
      exact (bangBangControl_of_ge hs.1.le).symm

/-! ### 3. Admissible controls -/

/-- A control pair `(u₁, u₂)` is admissible on `[0, T]` with bounds `(u₁max, u₂max)` if both
controls are piecewise continuous on `[0, T]` and satisfy `u₁(t) ∈ [0, u₁max]` and
`u₂(t) ∈ [0, u₂max]` for all `t ∈ [0, T]`. -/
def IsAdmissibleControl (u₁max u₂max T : ℝ) (u₁ u₂ : ℝ → ℝ) : Prop :=
  IsPiecewiseContinuousOn u₁ 0 T ∧
    IsPiecewiseContinuousOn u₂ 0 T ∧
    (∀ t ∈ Icc 0 T, u₁ t ∈ Icc 0 u₁max) ∧
    (∀ t ∈ Icc 0 T, u₂ t ∈ Icc 0 u₂max)

/-- Definitional unfolding of `Papers.arxiv_2608_08956.IsAdmissibleControl`. -/
theorem isAdmissibleControl_def (u₁max u₂max T : ℝ) (u₁ u₂ : ℝ → ℝ) :
    IsAdmissibleControl u₁max u₂max T u₁ u₂ =
      (IsPiecewiseContinuousOn u₁ 0 T ∧
        IsPiecewiseContinuousOn u₂ 0 T ∧
        (∀ t ∈ Icc 0 T, u₁ t ∈ Icc 0 u₁max) ∧
        (∀ t ∈ Icc 0 T, u₂ t ∈ Icc 0 u₂max)) := rfl

@[simp, grind =]
theorem isAdmissibleControl_iff (u₁max u₂max T : ℝ) (u₁ u₂ : ℝ → ℝ) :
    IsAdmissibleControl u₁max u₂max T u₁ u₂ ↔
      IsPiecewiseContinuousOn u₁ 0 T ∧
        IsPiecewiseContinuousOn u₂ 0 T ∧
        (∀ t ∈ Icc 0 T, u₁ t ∈ Icc 0 u₁max) ∧
        (∀ t ∈ Icc 0 T, u₂ t ∈ Icc 0 u₂max) := Iff.rfl

/-- Measurable control admissibility on `[0, T]`: both `u₁` and `u₂` are a.e. strongly measurable
on `[0, T]` and satisfy `u₁(t) ∈ [0, u₁max]` and `u₂(t) ∈ [0, u₂max]` for a.e. `t ∈ [0, T]`. -/
def IsMeasurableAdmissibleControl (u₁max u₂max T : ℝ) (u₁ u₂ : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable u₁ (volume.restrict (Icc 0 T)) ∧
    AEStronglyMeasurable u₂ (volume.restrict (Icc 0 T)) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T), u₁ t ∈ Icc 0 u₁max) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T), u₂ t ∈ Icc 0 u₂max)

/-- Definitional unfolding of `Papers.arxiv_2608_08956.IsMeasurableAdmissibleControl`. -/
theorem isMeasurableAdmissibleControl_def (u₁max u₂max T : ℝ) (u₁ u₂ : ℝ → ℝ) :
    IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂ =
      (AEStronglyMeasurable u₁ (volume.restrict (Icc 0 T)) ∧
        AEStronglyMeasurable u₂ (volume.restrict (Icc 0 T)) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T), u₁ t ∈ Icc 0 u₁max) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T), u₂ t ∈ Icc 0 u₂max)) := rfl

@[simp, grind =]
theorem isMeasurableAdmissibleControl_iff (u₁max u₂max T : ℝ) (u₁ u₂ : ℝ → ℝ) :
    IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂ ↔
      AEStronglyMeasurable u₁ (volume.restrict (Icc 0 T)) ∧
        AEStronglyMeasurable u₂ (volume.restrict (Icc 0 T)) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T), u₁ t ∈ Icc 0 u₁max) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T), u₂ t ∈ Icc 0 u₂max) := Iff.rfl

/-- Every piecewise-continuous admissible control pair on `[0, T]` (with `0 ≤ T`) is a measurable
admissible control pair. -/
theorem IsAdmissibleControl.isMeasurableAdmissibleControl {u₁max u₂max T : ℝ} {u₁ u₂ : ℝ → ℝ}
    (h : IsAdmissibleControl u₁max u₂max T u₁ u₂) (hT : 0 ≤ T) :
    IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂ := by
  rcases h with ⟨hu₁, hu₂, hb₁, hb₂⟩
  refine ⟨hu₁.aestronglyMeasurable hT, hu₂.aestronglyMeasurable hT, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using hb₁ t ht
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using hb₂ t ht

/-- The zero control pair `(0, 0)` is admissible whenever `0 ≤ u₁max` and `0 ≤ u₂max`. -/
theorem isAdmissibleControl_zero {u₁max u₂max T : ℝ} (hu₁ : 0 ≤ u₁max) (hu₂ : 0 ≤ u₂max) :
    IsAdmissibleControl u₁max u₂max T 0 0 :=
  ⟨isPiecewiseContinuousOn_const 0 0 T, isPiecewiseContinuousOn_const 0 0 T,
    fun _ _ ↦ ⟨le_rfl, hu₁⟩, fun _ _ ↦ ⟨le_rfl, hu₂⟩⟩

/-- Any pair of single-switch bang-bang controls
`(bangBangControl u₁max τ₁, bangBangControl u₂max τ₂)` is admissible whenever `0 ≤ u₁max` and
`0 ≤ u₂max`. -/
theorem isAdmissibleControl_bangBangControl {u₁max u₂max T τ₁ τ₂ : ℝ}
    (hu₁ : 0 ≤ u₁max) (hu₂ : 0 ≤ u₂max) :
    IsAdmissibleControl u₁max u₂max T
      (bangBangControl u₁max τ₁) (bangBangControl u₂max τ₂) :=
  ⟨isPiecewiseContinuousOn_bangBangControl u₁max τ₁ 0 T,
    isPiecewiseContinuousOn_bangBangControl u₂max τ₂ 0 T,
    fun _ _ ↦ bangBangControl_mem_Icc hu₁,
    fun _ _ ↦ bangBangControl_mem_Icc hu₂⟩

/-! ### 4. Epidemic and resource consumption dynamics -/

/-- Rate of change `-β * S * (I₁ + I₂)` of susceptible community members `S`. -/
def susceptibleRate (β S I₁ I₂ : ℝ) : ℝ :=
  -β * S * (I₁ + I₂)

/-- Definitional unfolding of `Papers.arxiv_2608_08956.susceptibleRate`. -/
theorem susceptibleRate_def (β S I₁ I₂ : ℝ) :
    susceptibleRate β S I₁ I₂ = -β * S * (I₁ + I₂) := rfl

@[simp, grind =]
theorem susceptibleRate_apply (β S I₁ I₂ : ℝ) :
    susceptibleRate β S I₁ I₂ = -β * S * (I₁ + I₂) := rfl

/-- Rate of change `β * S * (I₁ + I₂) - (μ + u₁) * I₁` of infectious community members `I₁`. -/
def communityInfectedRate (β μ S I₁ I₂ u₁ : ℝ) : ℝ :=
  β * S * (I₁ + I₂) - (μ + u₁) * I₁

/-- Definitional unfolding of `Papers.arxiv_2608_08956.communityInfectedRate`. -/
theorem communityInfectedRate_def (β μ S I₁ I₂ u₁ : ℝ) :
    communityInfectedRate β μ S I₁ I₂ u₁ = β * S * (I₁ + I₂) - (μ + u₁) * I₁ := rfl

@[simp, grind =]
theorem communityInfectedRate_apply (β μ S I₁ I₂ u₁ : ℝ) :
    communityInfectedRate β μ S I₁ I₂ u₁ = β * S * (I₁ + I₂) - (μ + u₁) * I₁ := rfl

/-- Rate of change `p * θ * (1 - u₂) - γ * I₂` of non-isolating infectious travellers `I₂`. -/
def travellerInfectedRate (θ p γ I₂ u₂ : ℝ) : ℝ :=
  p * θ * (1 - u₂) - γ * I₂

/-- Definitional unfolding of `Papers.arxiv_2608_08956.travellerInfectedRate`. -/
theorem travellerInfectedRate_def (θ p γ I₂ u₂ : ℝ) :
    travellerInfectedRate θ p γ I₂ u₂ = p * θ * (1 - u₂) - γ * I₂ := rfl

@[simp, grind =]
theorem travellerInfectedRate_apply (θ p γ I₂ u₂ : ℝ) :
    travellerInfectedRate θ p γ I₂ u₂ = p * θ * (1 - u₂) - γ * I₂ := rfl

/-- Rate of consumption `u₁ * I₁` of community test-trace-isolate resources `U₁`. -/
def communityResourceRate (I₁ u₁ : ℝ) : ℝ :=
  u₁ * I₁

/-- Definitional unfolding of `Papers.arxiv_2608_08956.communityResourceRate`. -/
theorem communityResourceRate_def (I₁ u₁ : ℝ) :
    communityResourceRate I₁ u₁ = u₁ * I₁ := rfl

@[simp, grind =]
theorem communityResourceRate_apply (I₁ u₁ : ℝ) :
    communityResourceRate I₁ u₁ = u₁ * I₁ := rfl

/-- Rate of consumption `θ * u₂` of traveller quarantine/isolation resources `U₂`. -/
def travellerResourceRate (θ u₂ : ℝ) : ℝ :=
  θ * u₂

/-- Definitional unfolding of `Papers.arxiv_2608_08956.travellerResourceRate`. -/
theorem travellerResourceRate_def (θ u₂ : ℝ) :
    travellerResourceRate θ u₂ = θ * u₂ := rfl

@[simp, grind =]
theorem travellerResourceRate_apply (θ u₂ : ℝ) :
    travellerResourceRate θ u₂ = θ * u₂ := rfl

/-- Piecewise-differentiable trajectory of the five-compartment epidemic and control-resource ODE
system on `[0, T]` with initial state `(S₀, I₁₀, I₂₀, 0, 0)`: all five state curves are continuous
on `[0, T]` and satisfy the differential equations outside a finite exception set `F`. -/
def IsEpidemicTrajectory (β μ θ p γ T S₀ I₁₀ I₂₀ : ℝ)
    (u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ) : Prop :=
  S 0 = S₀ ∧ I₁ 0 = I₁₀ ∧ I₂ 0 = I₂₀ ∧ U₁ 0 = 0 ∧ U₂ 0 = 0 ∧
    ContinuousOn S (Icc 0 T) ∧ ContinuousOn I₁ (Icc 0 T) ∧ ContinuousOn I₂ (Icc 0 T) ∧
    ContinuousOn U₁ (Icc 0 T) ∧ ContinuousOn U₂ (Icc 0 T) ∧
    ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 T \ (F : Set ℝ),
      HasDerivAt S (susceptibleRate β (S t) (I₁ t) (I₂ t)) t ∧
      HasDerivAt I₁ (communityInfectedRate β μ (S t) (I₁ t) (I₂ t) (u₁ t)) t ∧
      HasDerivAt I₂ (travellerInfectedRate θ p γ (I₂ t) (u₂ t)) t ∧
      HasDerivAt U₁ (communityResourceRate (I₁ t) (u₁ t)) t ∧
      HasDerivAt U₂ (travellerResourceRate θ (u₂ t)) t

/-- Definitional unfolding of `Papers.arxiv_2608_08956.IsEpidemicTrajectory`. -/
theorem isEpidemicTrajectory_def (β μ θ p γ T S₀ I₁₀ I₂₀ : ℝ)
    (u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ) :
    IsEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂ =
      (S 0 = S₀ ∧ I₁ 0 = I₁₀ ∧ I₂ 0 = I₂₀ ∧ U₁ 0 = 0 ∧ U₂ 0 = 0 ∧
        ContinuousOn S (Icc 0 T) ∧ ContinuousOn I₁ (Icc 0 T) ∧ ContinuousOn I₂ (Icc 0 T) ∧
        ContinuousOn U₁ (Icc 0 T) ∧ ContinuousOn U₂ (Icc 0 T) ∧
        ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 T \ (F : Set ℝ),
          HasDerivAt S (susceptibleRate β (S t) (I₁ t) (I₂ t)) t ∧
          HasDerivAt I₁ (communityInfectedRate β μ (S t) (I₁ t) (I₂ t) (u₁ t)) t ∧
          HasDerivAt I₂ (travellerInfectedRate θ p γ (I₂ t) (u₂ t)) t ∧
          HasDerivAt U₁ (communityResourceRate (I₁ t) (u₁ t)) t ∧
          HasDerivAt U₂ (travellerResourceRate θ (u₂ t)) t) := rfl

@[simp, grind =]
theorem isEpidemicTrajectory_iff (β μ θ p γ T S₀ I₁₀ I₂₀ : ℝ)
    (u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ) :
    IsEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂ ↔
      S 0 = S₀ ∧ I₁ 0 = I₁₀ ∧ I₂ 0 = I₂₀ ∧ U₁ 0 = 0 ∧ U₂ 0 = 0 ∧
        ContinuousOn S (Icc 0 T) ∧ ContinuousOn I₁ (Icc 0 T) ∧ ContinuousOn I₂ (Icc 0 T) ∧
        ContinuousOn U₁ (Icc 0 T) ∧ ContinuousOn U₂ (Icc 0 T) ∧
        ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 T \ (F : Set ℝ),
          HasDerivAt S (susceptibleRate β (S t) (I₁ t) (I₂ t)) t ∧
          HasDerivAt I₁ (communityInfectedRate β μ (S t) (I₁ t) (I₂ t) (u₁ t)) t ∧
          HasDerivAt I₂ (travellerInfectedRate θ p γ (I₂ t) (u₂ t)) t ∧
          HasDerivAt U₁ (communityResourceRate (I₁ t) (u₁ t)) t ∧
          HasDerivAt U₂ (travellerResourceRate θ (u₂ t)) t := Iff.rfl

/-- Carathéodory trajectory of the five-compartment epidemic and control-resource ODE system on
`[0, T]` with initial state `(S₀, I₁₀, I₂₀, 0, 0)`: all five state curves are absolutely continuous
on `[0, T]` and satisfy the differential equations almost everywhere on `[0, T]`. -/
def IsCaratheodoryEpidemicTrajectory (β μ θ p γ T S₀ I₁₀ I₂₀ : ℝ)
    (u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ) : Prop :=
  S 0 = S₀ ∧ I₁ 0 = I₁₀ ∧ I₂ 0 = I₂₀ ∧ U₁ 0 = 0 ∧ U₂ 0 = 0 ∧
    AbsolutelyContinuousOnInterval S 0 T ∧
    AbsolutelyContinuousOnInterval I₁ 0 T ∧
    AbsolutelyContinuousOnInterval I₂ 0 T ∧
    AbsolutelyContinuousOnInterval U₁ 0 T ∧
    AbsolutelyContinuousOnInterval U₂ 0 T ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt S (susceptibleRate β (S t) (I₁ t) (I₂ t)) t ∧
      HasDerivAt I₁ (communityInfectedRate β μ (S t) (I₁ t) (I₂ t) (u₁ t)) t ∧
      HasDerivAt I₂ (travellerInfectedRate θ p γ (I₂ t) (u₂ t)) t ∧
      HasDerivAt U₁ (communityResourceRate (I₁ t) (u₁ t)) t ∧
      HasDerivAt U₂ (travellerResourceRate θ (u₂ t)) t

/-- Definitional unfolding of `Papers.arxiv_2608_08956.IsCaratheodoryEpidemicTrajectory`. -/
theorem isCaratheodoryEpidemicTrajectory_def (β μ θ p γ T S₀ I₁₀ I₂₀ : ℝ)
    (u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ) :
    IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂ =
      (S 0 = S₀ ∧ I₁ 0 = I₁₀ ∧ I₂ 0 = I₂₀ ∧ U₁ 0 = 0 ∧ U₂ 0 = 0 ∧
        AbsolutelyContinuousOnInterval S 0 T ∧
        AbsolutelyContinuousOnInterval I₁ 0 T ∧
        AbsolutelyContinuousOnInterval I₂ 0 T ∧
        AbsolutelyContinuousOnInterval U₁ 0 T ∧
        AbsolutelyContinuousOnInterval U₂ 0 T ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt S (susceptibleRate β (S t) (I₁ t) (I₂ t)) t ∧
          HasDerivAt I₁ (communityInfectedRate β μ (S t) (I₁ t) (I₂ t) (u₁ t)) t ∧
          HasDerivAt I₂ (travellerInfectedRate θ p γ (I₂ t) (u₂ t)) t ∧
          HasDerivAt U₁ (communityResourceRate (I₁ t) (u₁ t)) t ∧
          HasDerivAt U₂ (travellerResourceRate θ (u₂ t)) t) := rfl

@[simp, grind =]
theorem isCaratheodoryEpidemicTrajectory_iff (β μ θ p γ T S₀ I₁₀ I₂₀ : ℝ)
    (u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ) :
    IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂ ↔
      S 0 = S₀ ∧ I₁ 0 = I₁₀ ∧ I₂ 0 = I₂₀ ∧ U₁ 0 = 0 ∧ U₂ 0 = 0 ∧
        AbsolutelyContinuousOnInterval S 0 T ∧
        AbsolutelyContinuousOnInterval I₁ 0 T ∧
        AbsolutelyContinuousOnInterval I₂ 0 T ∧
        AbsolutelyContinuousOnInterval U₁ 0 T ∧
        AbsolutelyContinuousOnInterval U₂ 0 T ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt S (susceptibleRate β (S t) (I₁ t) (I₂ t)) t ∧
          HasDerivAt I₁ (communityInfectedRate β μ (S t) (I₁ t) (I₂ t) (u₁ t)) t ∧
          HasDerivAt I₂ (travellerInfectedRate θ p γ (I₂ t) (u₂ t)) t ∧
          HasDerivAt U₁ (communityResourceRate (I₁ t) (u₁ t)) t ∧
          HasDerivAt U₂ (travellerResourceRate θ (u₂ t)) t := Iff.rfl

/-! ### 5. Resource constraints and cumulative infection cost functional -/

/-- Terminal public health resource budget constraint `U₁(T) ≤ U₁max ∧ U₂(T) ≤ U₂max`. -/
def IsResourceFeasible (U₁max U₂max T : ℝ) (U₁ U₂ : ℝ → ℝ) : Prop :=
  U₁ T ≤ U₁max ∧ U₂ T ≤ U₂max

/-- Definitional unfolding of `Papers.arxiv_2608_08956.IsResourceFeasible`. -/
theorem isResourceFeasible_def (U₁max U₂max T : ℝ) (U₁ U₂ : ℝ → ℝ) :
    IsResourceFeasible U₁max U₂max T U₁ U₂ = (U₁ T ≤ U₁max ∧ U₂ T ≤ U₂max) := rfl

@[simp, grind =]
theorem isResourceFeasible_iff (U₁max U₂max T : ℝ) (U₁ U₂ : ℝ → ℝ) :
    IsResourceFeasible U₁max U₂max T U₁ U₂ ↔ U₁ T ≤ U₁max ∧ U₂ T ≤ U₂max := Iff.rfl

/-- Cumulative community infections `J = ∫ t in 0..T, β * S(t) * (I₁(t) + I₂(t))` over `[0, T]`. -/
noncomputable def outbreakCost (β T : ℝ) (S I₁ I₂ : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, β * S t * (I₁ t + I₂ t)

/-- Definitional unfolding of `Papers.arxiv_2608_08956.outbreakCost`. -/
theorem outbreakCost_def (β T : ℝ) (S I₁ I₂ : ℝ → ℝ) :
    outbreakCost β T S I₁ I₂ = ∫ t in (0 : ℝ)..T, β * S t * (I₁ t + I₂ t) := rfl

@[simp, grind =]
theorem outbreakCost_apply (β T : ℝ) (S I₁ I₂ : ℝ → ℝ) :
    outbreakCost β T S I₁ I₂ = ∫ t in (0 : ℝ)..T, β * S t * (I₁ t + I₂ t) := rfl

/-! ### 6. Reproduction numbers, thresholds, and public health strategies -/

/-- Basic reproduction number `R₀ = β * S₀ / μ` in the absence of community control measures
(for recovery/removal rate `μ > 0`). -/
noncomputable def basicReproductionNumber (β μ S₀ : ℝ) : ℝ :=
  β * S₀ / μ

/-- Definitional unfolding of `Papers.arxiv_2608_08956.basicReproductionNumber`. -/
theorem basicReproductionNumber_def (β μ S₀ : ℝ) :
    basicReproductionNumber β μ S₀ = β * S₀ / μ := rfl

@[simp, grind =]
theorem basicReproductionNumber_apply (β μ S₀ : ℝ) :
    basicReproductionNumber β μ S₀ = β * S₀ / μ := rfl

/-- Control reproduction number `R₀^C = β * S₀ / (μ + u₁max)` when community isolation is
implemented at maximum rate `u₁max` (for `μ + u₁max > 0`). -/
noncomputable def controlReproductionNumber (β μ u₁max S₀ : ℝ) : ℝ :=
  β * S₀ / (μ + u₁max)

/-- Definitional unfolding of `Papers.arxiv_2608_08956.controlReproductionNumber`. -/
theorem controlReproductionNumber_def (β μ u₁max S₀ : ℝ) :
    controlReproductionNumber β μ u₁max S₀ = β * S₀ / (μ + u₁max) := rfl

@[simp, grind =]
theorem controlReproductionNumber_apply (β μ u₁max S₀ : ℝ) :
    controlReproductionNumber β μ u₁max S₀ = β * S₀ / (μ + u₁max) := rfl

/-- Threshold maximum community isolation rate `u₁max^thres = β * S₀ - μ` corresponding to
`R₀^C = 1`. -/
def communityIsolationThreshold (β μ S₀ : ℝ) : ℝ :=
  β * S₀ - μ

/-- Definitional unfolding of `Papers.arxiv_2608_08956.communityIsolationThreshold`. -/
theorem communityIsolationThreshold_def (β μ S₀ : ℝ) :
    communityIsolationThreshold β μ S₀ = β * S₀ - μ := rfl

@[simp, grind =]
theorem communityIsolationThreshold_apply (β μ S₀ : ℝ) :
    communityIsolationThreshold β μ S₀ = β * S₀ - μ := rfl

/-- Threshold community transmission rate `β^thres = (μ + u₁max) / S₀` corresponding to
`R₀^C = 1` (for `S₀ > 0`). -/
noncomputable def transmissionThreshold (μ u₁max S₀ : ℝ) : ℝ :=
  (μ + u₁max) / S₀

/-- Definitional unfolding of `Papers.arxiv_2608_08956.transmissionThreshold`. -/
theorem transmissionThreshold_def (μ u₁max S₀ : ℝ) :
    transmissionThreshold μ u₁max S₀ = (μ + u₁max) / S₀ := rfl

@[simp, grind =]
theorem transmissionThreshold_apply (μ u₁max S₀ : ℝ) :
    transmissionThreshold μ u₁max S₀ = (μ + u₁max) / S₀ := rfl

/-- Elimination or suppression without resurgence on `[0, T]`: `R₀^C < 1`, cumulative community
resource usage stays within `U₁max` throughout `[0, T]`, and `U₁` never reaches `U₁max` strictly
before time `T`. -/
def IsEliminationOrSuppression (β μ u₁max U₁max T S₀ : ℝ) (U₁ : ℝ → ℝ) : Prop :=
  controlReproductionNumber β μ u₁max S₀ < 1 ∧
    (∀ t ∈ Icc 0 T, U₁ t ≤ U₁max) ∧
    ¬ ∃ t ∈ Ico 0 T, U₁ t = U₁max

/-- Definitional unfolding of `Papers.arxiv_2608_08956.IsEliminationOrSuppression`. -/
theorem isEliminationOrSuppression_def (β μ u₁max U₁max T S₀ : ℝ) (U₁ : ℝ → ℝ) :
    IsEliminationOrSuppression β μ u₁max U₁max T S₀ U₁ =
      (controlReproductionNumber β μ u₁max S₀ < 1 ∧
        (∀ t ∈ Icc 0 T, U₁ t ≤ U₁max) ∧
        ¬ ∃ t ∈ Ico 0 T, U₁ t = U₁max) := rfl

@[simp, grind =]
theorem isEliminationOrSuppression_iff (β μ u₁max U₁max T S₀ : ℝ) (U₁ : ℝ → ℝ) :
    IsEliminationOrSuppression β μ u₁max U₁max T S₀ U₁ ↔
      controlReproductionNumber β μ u₁max S₀ < 1 ∧
        (∀ t ∈ Icc 0 T, U₁ t ≤ U₁max) ∧
        ¬ ∃ t ∈ Ico 0 T, U₁ t = U₁max := Iff.rfl

/-- Mitigation without resurgence on `[0, T]`: `1 ≤ R₀^C`, cumulative community resource usage
stays within `U₁max` throughout `[0, T]`, and `U₁` never reaches `U₁max` strictly before time
`T`. -/
def IsMitigation (β μ u₁max U₁max T S₀ : ℝ) (U₁ : ℝ → ℝ) : Prop :=
  1 ≤ controlReproductionNumber β μ u₁max S₀ ∧
    (∀ t ∈ Icc 0 T, U₁ t ≤ U₁max) ∧
    ¬ ∃ t ∈ Ico 0 T, U₁ t = U₁max

/-- Definitional unfolding of `Papers.arxiv_2608_08956.IsMitigation`. -/
theorem isMitigation_def (β μ u₁max U₁max T S₀ : ℝ) (U₁ : ℝ → ℝ) :
    IsMitigation β μ u₁max U₁max T S₀ U₁ =
      (1 ≤ controlReproductionNumber β μ u₁max S₀ ∧
        (∀ t ∈ Icc 0 T, U₁ t ≤ U₁max) ∧
        ¬ ∃ t ∈ Ico 0 T, U₁ t = U₁max) := rfl

@[simp, grind =]
theorem isMitigation_iff (β μ u₁max U₁max T S₀ : ℝ) (U₁ : ℝ → ℝ) :
    IsMitigation β μ u₁max U₁max T S₀ U₁ ↔
      1 ≤ controlReproductionNumber β μ u₁max S₀ ∧
        (∀ t ∈ Icc 0 T, U₁ t ≤ U₁max) ∧
        ¬ ∃ t ∈ Ico 0 T, U₁ t = U₁max := Iff.rfl

/-- Resurgence after elimination or suppression on `[0, T]`: `R₀^C < 1`, and cumulative community
isolation resources hit the budget `U₁max` at some time `t ∈ [0, T)`. -/
def IsResurgenceAfterEliminationOrSuppression (β μ u₁max U₁max T S₀ : ℝ) (U₁ : ℝ → ℝ) : Prop :=
  controlReproductionNumber β μ u₁max S₀ < 1 ∧ ∃ t ∈ Ico 0 T, U₁ t = U₁max

/-- Definitional unfolding of `IsResurgenceAfterEliminationOrSuppression`. -/
theorem isResurgenceAfterEliminationOrSuppression_def
    (β μ u₁max U₁max T S₀ : ℝ) (U₁ : ℝ → ℝ) :
    IsResurgenceAfterEliminationOrSuppression β μ u₁max U₁max T S₀ U₁ =
      (controlReproductionNumber β μ u₁max S₀ < 1 ∧ ∃ t ∈ Ico 0 T, U₁ t = U₁max) := rfl

@[simp, grind =]
theorem isResurgenceAfterEliminationOrSuppression_iff
    (β μ u₁max U₁max T S₀ : ℝ) (U₁ : ℝ → ℝ) :
    IsResurgenceAfterEliminationOrSuppression β μ u₁max U₁max T S₀ U₁ ↔
      controlReproductionNumber β μ u₁max S₀ < 1 ∧ ∃ t ∈ Ico 0 T, U₁ t = U₁max := Iff.rfl

/-- Resurgence after mitigation on `[0, T]`: `1 ≤ R₀^C`, and cumulative community isolation
resources hit the budget `U₁max` at some time `t ∈ [0, T)`. -/
def IsResurgenceAfterMitigation (β μ u₁max U₁max T S₀ : ℝ) (U₁ : ℝ → ℝ) : Prop :=
  1 ≤ controlReproductionNumber β μ u₁max S₀ ∧ ∃ t ∈ Ico 0 T, U₁ t = U₁max

/-- Definitional unfolding of `Papers.arxiv_2608_08956.IsResurgenceAfterMitigation`. -/
theorem isResurgenceAfterMitigation_def (β μ u₁max U₁max T S₀ : ℝ) (U₁ : ℝ → ℝ) :
    IsResurgenceAfterMitigation β μ u₁max U₁max T S₀ U₁ =
      (1 ≤ controlReproductionNumber β μ u₁max S₀ ∧ ∃ t ∈ Ico 0 T, U₁ t = U₁max) := rfl

@[simp, grind =]
theorem isResurgenceAfterMitigation_iff (β μ u₁max U₁max T S₀ : ℝ) (U₁ : ℝ → ℝ) :
    IsResurgenceAfterMitigation β μ u₁max U₁max T S₀ U₁ ↔
      1 ≤ controlReproductionNumber β μ u₁max S₀ ∧ ∃ t ∈ Ico 0 T, U₁ t = U₁max := Iff.rfl

/-! ### 7. Pontryagin Hamiltonian, adjoint equations, KKT conditions, and switching functions -/

/-- Auxiliary costate combination `Ψ = lam₀ + lamS - lamI₁` entering the Hamiltonian and adjoint
ODEs. -/
def costatePsi (lam₀ lamS lamI₁ : ℝ) : ℝ :=
  lam₀ + lamS - lamI₁

/-- Definitional unfolding of `Papers.arxiv_2608_08956.costatePsi`. -/
theorem costatePsi_def (lam₀ lamS lamI₁ : ℝ) :
    costatePsi lam₀ lamS lamI₁ = lam₀ + lamS - lamI₁ := rfl

@[simp, grind =]
theorem costatePsi_apply (lam₀ lamS lamI₁ : ℝ) :
    costatePsi lam₀ lamS lamI₁ = lam₀ + lamS - lamI₁ := rfl

/-- Pontryagin Hamiltonian for maximizing `-J` subject to the five-compartment epidemic and
resource consumption dynamics:
`H = -β S (I₁ + I₂) Ψ - (μ + u₁) I₁ lamI₁ + (p θ (1 - u₂) - γ I₂) lamI₂ + u₁ I₁ lamU₁ + θ u₂ lamU₂`.
-/
def epidemicHamiltonian
    (β μ θ p γ S I₁ I₂ u₁ u₂ lam₀ lamS lamI₁ lamI₂ lamU₁ lamU₂ : ℝ) : ℝ :=
  -β * S * (I₁ + I₂) * costatePsi lam₀ lamS lamI₁ - (μ + u₁) * I₁ * lamI₁ +
    (p * θ * (1 - u₂) - γ * I₂) * lamI₂ + u₁ * I₁ * lamU₁ + θ * u₂ * lamU₂

/-- Definitional unfolding of `Papers.arxiv_2608_08956.epidemicHamiltonian`. -/
theorem epidemicHamiltonian_def
    (β μ θ p γ S I₁ I₂ u₁ u₂ lam₀ lamS lamI₁ lamI₂ lamU₁ lamU₂ : ℝ) :
    epidemicHamiltonian β μ θ p γ S I₁ I₂ u₁ u₂ lam₀ lamS lamI₁ lamI₂ lamU₁ lamU₂ =
      -β * S * (I₁ + I₂) * costatePsi lam₀ lamS lamI₁ - (μ + u₁) * I₁ * lamI₁ +
        (p * θ * (1 - u₂) - γ * I₂) * lamI₂ + u₁ * I₁ * lamU₁ + θ * u₂ * lamU₂ := rfl

@[simp, grind =]
theorem epidemicHamiltonian_apply
    (β μ θ p γ S I₁ I₂ u₁ u₂ lam₀ lamS lamI₁ lamI₂ lamU₁ lamU₂ : ℝ) :
    epidemicHamiltonian β μ θ p γ S I₁ I₂ u₁ u₂ lam₀ lamS lamI₁ lamI₂ lamU₁ lamU₂ =
      -β * S * (I₁ + I₂) * costatePsi lam₀ lamS lamI₁ - (μ + u₁) * I₁ * lamI₁ +
        (p * θ * (1 - u₂) - γ * I₂) * lamI₂ + u₁ * I₁ * lamU₁ + θ * u₂ * lamU₂ := rfl

/-- Reduced switching function `φ₁(t) = lamU₁Star - lamI₁(t)` governing the community control
`u₁`. -/
def switchingFunction1 (lamU₁Star : ℝ) (lamI₁ : ℝ → ℝ) (t : ℝ) : ℝ :=
  lamU₁Star - lamI₁ t

/-- Definitional unfolding of `Papers.arxiv_2608_08956.switchingFunction1`. -/
theorem switchingFunction1_def (lamU₁Star : ℝ) (lamI₁ : ℝ → ℝ) :
    switchingFunction1 lamU₁Star lamI₁ = fun t ↦ lamU₁Star - lamI₁ t := rfl

@[simp, grind =]
theorem switchingFunction1_apply (lamU₁Star : ℝ) (lamI₁ : ℝ → ℝ) (t : ℝ) :
    switchingFunction1 lamU₁Star lamI₁ t = lamU₁Star - lamI₁ t := rfl

/-- Reduced switching function `φ₂(t) = lamU₂Star - p * lamI₂(t)` governing the traveller control
`u₂`. -/
def switchingFunction2 (p lamU₂Star : ℝ) (lamI₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  lamU₂Star - p * lamI₂ t

/-- Definitional unfolding of `Papers.arxiv_2608_08956.switchingFunction2`. -/
theorem switchingFunction2_def (p lamU₂Star : ℝ) (lamI₂ : ℝ → ℝ) :
    switchingFunction2 p lamU₂Star lamI₂ = fun t ↦ lamU₂Star - p * lamI₂ t := rfl

@[simp, grind =]
theorem switchingFunction2_apply (p lamU₂Star : ℝ) (lamI₂ : ℝ → ℝ) (t : ℝ) :
    switchingFunction2 p lamU₂Star lamI₂ t = lamU₂Star - p * lamI₂ t := rfl

/-- Carathéodory solution of the full six-variable adjoint system on `[0, T]` for
`(lam₀, lamS, lamI₁, lamI₂, lamU₁, lamU₂)`, including the zero-derivative equations for `lamU₁`,
`lamU₂`, and `lam₀`. -/
def IsFullAdjointTrajectory (β μ γ T : ℝ)
    (S I₁ I₂ u₁ lam₀ lamS lamI₁ lamI₂ lamU₁ lamU₂ : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval lam₀ 0 T ∧
    AbsolutelyContinuousOnInterval lamS 0 T ∧
    AbsolutelyContinuousOnInterval lamI₁ 0 T ∧
    AbsolutelyContinuousOnInterval lamI₂ 0 T ∧
    AbsolutelyContinuousOnInterval lamU₁ 0 T ∧
    AbsolutelyContinuousOnInterval lamU₂ 0 T ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt lamS (β * (I₁ t + I₂ t) * costatePsi (lam₀ t) (lamS t) (lamI₁ t)) t ∧
      HasDerivAt lamI₁
        (β * S t * costatePsi (lam₀ t) (lamS t) (lamI₁ t) + μ * lamI₁ t +
          u₁ t * (lamI₁ t - lamU₁ t)) t ∧
      HasDerivAt lamI₂ (β * S t * costatePsi (lam₀ t) (lamS t) (lamI₁ t) + γ * lamI₂ t) t ∧
      HasDerivAt lamU₁ 0 t ∧
      HasDerivAt lamU₂ 0 t ∧
      HasDerivAt lam₀ 0 t

/-- Definitional unfolding of `Papers.arxiv_2608_08956.IsFullAdjointTrajectory`. -/
theorem isFullAdjointTrajectory_def (β μ γ T : ℝ)
    (S I₁ I₂ u₁ lam₀ lamS lamI₁ lamI₂ lamU₁ lamU₂ : ℝ → ℝ) :
    IsFullAdjointTrajectory β μ γ T S I₁ I₂ u₁ lam₀ lamS lamI₁ lamI₂ lamU₁ lamU₂ =
      (AbsolutelyContinuousOnInterval lam₀ 0 T ∧
        AbsolutelyContinuousOnInterval lamS 0 T ∧
        AbsolutelyContinuousOnInterval lamI₁ 0 T ∧
        AbsolutelyContinuousOnInterval lamI₂ 0 T ∧
        AbsolutelyContinuousOnInterval lamU₁ 0 T ∧
        AbsolutelyContinuousOnInterval lamU₂ 0 T ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt lamS (β * (I₁ t + I₂ t) * costatePsi (lam₀ t) (lamS t) (lamI₁ t)) t ∧
          HasDerivAt lamI₁
            (β * S t * costatePsi (lam₀ t) (lamS t) (lamI₁ t) + μ * lamI₁ t +
              u₁ t * (lamI₁ t - lamU₁ t)) t ∧
          HasDerivAt lamI₂
            (β * S t * costatePsi (lam₀ t) (lamS t) (lamI₁ t) + γ * lamI₂ t) t ∧
          HasDerivAt lamU₁ 0 t ∧
          HasDerivAt lamU₂ 0 t ∧
          HasDerivAt lam₀ 0 t) := rfl

@[simp, grind =]
theorem isFullAdjointTrajectory_iff (β μ γ T : ℝ)
    (S I₁ I₂ u₁ lam₀ lamS lamI₁ lamI₂ lamU₁ lamU₂ : ℝ → ℝ) :
    IsFullAdjointTrajectory β μ γ T S I₁ I₂ u₁ lam₀ lamS lamI₁ lamI₂ lamU₁ lamU₂ ↔
      AbsolutelyContinuousOnInterval lam₀ 0 T ∧
        AbsolutelyContinuousOnInterval lamS 0 T ∧
        AbsolutelyContinuousOnInterval lamI₁ 0 T ∧
        AbsolutelyContinuousOnInterval lamI₂ 0 T ∧
        AbsolutelyContinuousOnInterval lamU₁ 0 T ∧
        AbsolutelyContinuousOnInterval lamU₂ 0 T ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt lamS (β * (I₁ t + I₂ t) * costatePsi (lam₀ t) (lamS t) (lamI₁ t)) t ∧
          HasDerivAt lamI₁
            (β * S t * costatePsi (lam₀ t) (lamS t) (lamI₁ t) + μ * lamI₁ t +
              u₁ t * (lamI₁ t - lamU₁ t)) t ∧
          HasDerivAt lamI₂
            (β * S t * costatePsi (lam₀ t) (lamS t) (lamI₁ t) + γ * lamI₂ t) t ∧
          HasDerivAt lamU₁ 0 t ∧
          HasDerivAt lamU₂ 0 t ∧
          HasDerivAt lam₀ 0 t := Iff.rfl

private lemma eq_terminal_of_ae_hasDerivAt_zero {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hac : AbsolutelyContinuousOnInterval f 0 T)
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt f 0 t) :
    ∀ t ∈ Icc 0 T, f t = f T := by
  have hd' : ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt f 0 t := by
    rw [uIcc_of_le hT]
    exact (ae_restrict_iff' measurableSet_Icc).mp hd
  obtain ⟨C, hC⟩ := hac.const_of_ae_hasDerivAt_zero hd'
  intro t ht
  exact (hC t (uIcc_of_le hT ▸ ht)).trans (hC T right_mem_uIcc).symm

/-- Along any full adjoint trajectory on `[0, T]` (with `0 ≤ T`), the resource multipliers `lamU₁`,
`lamU₂` and the objective multiplier `lam₀` are constant on `[0, T]` and equal to their terminal
values at `T`. -/
theorem const_of_isFullAdjointTrajectory {β μ γ T : ℝ}
    {S I₁ I₂ u₁ lam₀ lamS lamI₁ lamI₂ lamU₁ lamU₂ : ℝ → ℝ}
    (hadj : IsFullAdjointTrajectory β μ γ T S I₁ I₂ u₁ lam₀ lamS lamI₁ lamI₂ lamU₁ lamU₂)
    (hT : 0 ≤ T) :
    ∀ t ∈ Icc 0 T, lamU₁ t = lamU₁ T ∧ lamU₂ t = lamU₂ T ∧ lam₀ t = lam₀ T := by
  rcases hadj with ⟨hac₀, _, _, _, hacU₁, hacU₂, hderiv⟩
  have hU₁ := eq_terminal_of_ae_hasDerivAt_zero hT hacU₁
    (hderiv.mono fun _ h ↦ h.2.2.2.1)
  have hU₂ := eq_terminal_of_ae_hasDerivAt_zero hT hacU₂
    (hderiv.mono fun _ h ↦ h.2.2.2.2.1)
  have h₀ := eq_terminal_of_ae_hasDerivAt_zero hT hac₀
    (hderiv.mono fun _ h ↦ h.2.2.2.2.2)
  exact fun t ht ↦ ⟨hU₁ t ht, hU₂ t ht, h₀ t ht⟩

/-- Pontryagin Maximum Principle and Karush–Kuhn–Tucker extremal conditions on `[0, T]` with
constant multipliers `lam₀`, `lamU₁Star`, `lamU₂Star` and absolutely continuous costates
`lamS, lamI₁, lamI₂`: nonnegativity of `lam₀`, non-triviality of the full multiplier tuple,
adjoint ODEs almost everywhere on `[0, T]`, free-endpoint transversality
`lamS(T) = lamI₁(T) = lamI₂(T) = 0`, terminal inequality KKT sign and complementary slackness
conditions for `(U₁, U₂)`, and a.e. pointwise maximization of the Hamiltonian over
`[0, u₁max] × [0, u₂max]`. -/
def IsPontryaginExtremal (β μ θ p γ u₁max u₂max U₁max U₂max T : ℝ)
    (S I₁ I₂ U₁ U₂ u₁ u₂ : ℝ → ℝ) (lam₀ : ℝ) (lamS lamI₁ lamI₂ : ℝ → ℝ)
    (lamU₁Star lamU₂Star : ℝ) : Prop :=
  0 ≤ lam₀ ∧
    (lam₀ ≠ 0 ∨ lamU₁Star ≠ 0 ∨ lamU₂Star ≠ 0 ∨
      ∃ t ∈ Icc 0 T, lamS t ≠ 0 ∨ lamI₁ t ≠ 0 ∨ lamI₂ t ≠ 0) ∧
    AbsolutelyContinuousOnInterval lamS 0 T ∧
    AbsolutelyContinuousOnInterval lamI₁ 0 T ∧
    AbsolutelyContinuousOnInterval lamI₂ 0 T ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt lamS (β * (I₁ t + I₂ t) * costatePsi lam₀ (lamS t) (lamI₁ t)) t ∧
      HasDerivAt lamI₁
        (β * S t * costatePsi lam₀ (lamS t) (lamI₁ t) + μ * lamI₁ t +
          u₁ t * (lamI₁ t - lamU₁Star)) t ∧
      HasDerivAt lamI₂ (β * S t * costatePsi lam₀ (lamS t) (lamI₁ t) + γ * lamI₂ t) t) ∧
    lamS T = 0 ∧ lamI₁ T = 0 ∧ lamI₂ T = 0 ∧
    lamU₁Star ≤ 0 ∧ lamU₁Star * (U₁ T - U₁max) = 0 ∧
    lamU₂Star ≤ 0 ∧ lamU₂Star * (U₂ T - U₂max) = 0 ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T),
      ∀ v₁ ∈ Icc 0 u₁max, ∀ v₂ ∈ Icc 0 u₂max,
        epidemicHamiltonian β μ θ p γ (S t) (I₁ t) (I₂ t) v₁ v₂
          lam₀ (lamS t) (lamI₁ t) (lamI₂ t) lamU₁Star lamU₂Star ≤
        epidemicHamiltonian β μ θ p γ (S t) (I₁ t) (I₂ t) (u₁ t) (u₂ t)
          lam₀ (lamS t) (lamI₁ t) (lamI₂ t) lamU₁Star lamU₂Star)

/-- Definitional unfolding of `Papers.arxiv_2608_08956.IsPontryaginExtremal`. -/
theorem isPontryaginExtremal_def (β μ θ p γ u₁max u₂max U₁max U₂max T : ℝ)
    (S I₁ I₂ U₁ U₂ u₁ u₂ : ℝ → ℝ) (lam₀ : ℝ) (lamS lamI₁ lamI₂ : ℝ → ℝ)
    (lamU₁Star lamU₂Star : ℝ) :
    IsPontryaginExtremal β μ θ p γ u₁max u₂max U₁max U₂max T
        S I₁ I₂ U₁ U₂ u₁ u₂ lam₀ lamS lamI₁ lamI₂ lamU₁Star lamU₂Star =
      (0 ≤ lam₀ ∧
        (lam₀ ≠ 0 ∨ lamU₁Star ≠ 0 ∨ lamU₂Star ≠ 0 ∨
          ∃ t ∈ Icc 0 T, lamS t ≠ 0 ∨ lamI₁ t ≠ 0 ∨ lamI₂ t ≠ 0) ∧
        AbsolutelyContinuousOnInterval lamS 0 T ∧
        AbsolutelyContinuousOnInterval lamI₁ 0 T ∧
        AbsolutelyContinuousOnInterval lamI₂ 0 T ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt lamS (β * (I₁ t + I₂ t) * costatePsi lam₀ (lamS t) (lamI₁ t)) t ∧
          HasDerivAt lamI₁
            (β * S t * costatePsi lam₀ (lamS t) (lamI₁ t) + μ * lamI₁ t +
              u₁ t * (lamI₁ t - lamU₁Star)) t ∧
          HasDerivAt lamI₂
            (β * S t * costatePsi lam₀ (lamS t) (lamI₁ t) + γ * lamI₂ t) t) ∧
        lamS T = 0 ∧ lamI₁ T = 0 ∧ lamI₂ T = 0 ∧
        lamU₁Star ≤ 0 ∧ lamU₁Star * (U₁ T - U₁max) = 0 ∧
        lamU₂Star ≤ 0 ∧ lamU₂Star * (U₂ T - U₂max) = 0 ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T),
          ∀ v₁ ∈ Icc 0 u₁max, ∀ v₂ ∈ Icc 0 u₂max,
            epidemicHamiltonian β μ θ p γ (S t) (I₁ t) (I₂ t) v₁ v₂
              lam₀ (lamS t) (lamI₁ t) (lamI₂ t) lamU₁Star lamU₂Star ≤
            epidemicHamiltonian β μ θ p γ (S t) (I₁ t) (I₂ t) (u₁ t) (u₂ t)
              lam₀ (lamS t) (lamI₁ t) (lamI₂ t) lamU₁Star lamU₂Star)) := rfl

@[simp, grind =]
theorem isPontryaginExtremal_iff (β μ θ p γ u₁max u₂max U₁max U₂max T : ℝ)
    (S I₁ I₂ U₁ U₂ u₁ u₂ : ℝ → ℝ) (lam₀ : ℝ) (lamS lamI₁ lamI₂ : ℝ → ℝ)
    (lamU₁Star lamU₂Star : ℝ) :
    IsPontryaginExtremal β μ θ p γ u₁max u₂max U₁max U₂max T
        S I₁ I₂ U₁ U₂ u₁ u₂ lam₀ lamS lamI₁ lamI₂ lamU₁Star lamU₂Star ↔
      0 ≤ lam₀ ∧
        (lam₀ ≠ 0 ∨ lamU₁Star ≠ 0 ∨ lamU₂Star ≠ 0 ∨
          ∃ t ∈ Icc 0 T, lamS t ≠ 0 ∨ lamI₁ t ≠ 0 ∨ lamI₂ t ≠ 0) ∧
        AbsolutelyContinuousOnInterval lamS 0 T ∧
        AbsolutelyContinuousOnInterval lamI₁ 0 T ∧
        AbsolutelyContinuousOnInterval lamI₂ 0 T ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt lamS (β * (I₁ t + I₂ t) * costatePsi lam₀ (lamS t) (lamI₁ t)) t ∧
          HasDerivAt lamI₁
            (β * S t * costatePsi lam₀ (lamS t) (lamI₁ t) + μ * lamI₁ t +
              u₁ t * (lamI₁ t - lamU₁Star)) t ∧
          HasDerivAt lamI₂
            (β * S t * costatePsi lam₀ (lamS t) (lamI₁ t) + γ * lamI₂ t) t) ∧
        lamS T = 0 ∧ lamI₁ T = 0 ∧ lamI₂ T = 0 ∧
        lamU₁Star ≤ 0 ∧ lamU₁Star * (U₁ T - U₁max) = 0 ∧
        lamU₂Star ≤ 0 ∧ lamU₂Star * (U₂ T - U₂max) = 0 ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T),
          ∀ v₁ ∈ Icc 0 u₁max, ∀ v₂ ∈ Icc 0 u₂max,
            epidemicHamiltonian β μ θ p γ (S t) (I₁ t) (I₂ t) v₁ v₂
              lam₀ (lamS t) (lamI₁ t) (lamI₂ t) lamU₁Star lamU₂Star ≤
            epidemicHamiltonian β μ θ p γ (S t) (I₁ t) (I₂ t) (u₁ t) (u₂ t)
              lam₀ (lamS t) (lamI₁ t) (lamI₂ t) lamU₁Star lamU₂Star) := Iff.rfl

end Papers.arxiv_2608_08956

end
