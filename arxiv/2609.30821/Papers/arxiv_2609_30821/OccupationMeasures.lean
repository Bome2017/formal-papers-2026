module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karolína Sehnalová, Milan Korda,
   "Bounding extreme events in dynamical systems over an infinite time horizon",
   arXiv:2609.30821 (v1), https://arxiv.org/abs/2609.30821v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Occupation Measures and Standard Weak Liouville Equation

This module formalizes time domains, admissible trajectories, single-trajectory occupation,
terminal, and initial measures, the stopped-curve space, and the standard weak Liouville equation
for infinite-horizon dynamical systems from Section 4 and Section 4.1 of Sehnalová and Korda,
*Bounding extreme events in dynamical systems over an infinite time horizon*
(`arXiv:2609.30821v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_30821.timeInterval`, `Papers.arxiv_2609_30821.activeTimeSet`,
  `Papers.arxiv_2609_30821.IsAdmissibleTrajectory`: time domains and admissible trajectories
  with finite or infinite stopping time `τ : ℝ≥0∞`.
- `Papers.arxiv_2609_30821.IsRadonSupported`, `Papers.arxiv_2609_30821.IsProbSupported`:
  positive Radon measures and Borel probability measures supported on a subset `Ω`.
- `Papers.arxiv_2609_30821.trajOccupationMeasure`,
  `Papers.arxiv_2609_30821.trajTerminalMeasure`,
  `Papers.arxiv_2609_30821.trajInitialMeasure`: single-trajectory occupation, terminal, and
  initial measures together with their support and integration identities.
- `Papers.arxiv_2609_30821.IsStoppedCurve`, `Papers.arxiv_2609_30821.StoppedCurveSpace`:
  the stopped-curve space equipped with the Borel structure inherited from
  `ℝ≥0∞ × C([0, ∞), ℝⁿ)`, together with evaluation maps `stoppedTime`, `stoppedCurve`,
  `evalInit`, `evalTerm`, and `evalInitClock`.
- `Papers.arxiv_2609_30821.liouvilleOp`, `Papers.arxiv_2609_30821.IsCompactC1Test`,
  `Papers.arxiv_2609_30821.IsLiouvilleSolution`,
  `Papers.arxiv_2609_30821.isLiouvilleSolution_of_admissible`: standard weak Liouville operator,
  compactly supported `C¹` test space, weak Liouville equation, integrability of test functions,
  and single-trajectory soundness.

## Source correspondence

- Section 4, Definitions 2–3 (`main_submitted.tex`, lines 539–605): `timeInterval`,
  `activeTimeSet`, `IsAdmissibleTrajectory`, `trajOccupationMeasure`, `trajTerminalMeasure`,
  `trajInitialMeasure`.
- Section 4.1, Equation (9) and Definition 4 (`main_submitted.tex`, lines 606–649):
  `liouvilleOp`, `IsCompactC1Test`, `IsLiouvilleSolution`, `isLiouvilleSolution_of_admissible`,
  `IsStoppedCurve`, `StoppedCurveSpace`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2609_30821

/-! ### Part 1: Time Domains, Admissible Trajectories, and Single-Trajectory Measures -/

/-- Closed-at-finite-horizon time domain `[0, τ]` for finite `τ` and `[0, ∞)` for `τ = ⊤`. -/
noncomputable def timeInterval (τ : ℝ≥0∞) : Set ℝ :=
  if τ = ⊤ then Set.Ici 0 else Set.Icc 0 τ.toReal

theorem timeInterval_def (τ : ℝ≥0∞) :
    timeInterval τ = if τ = ⊤ then Set.Ici 0 else Set.Icc 0 τ.toReal := by rfl

@[simp] theorem timeInterval_top : timeInterval ⊤ = Set.Ici 0 := by simp [timeInterval]

theorem timeInterval_of_ne_top {τ : ℝ≥0∞} (hτ : τ ≠ ⊤) :
    timeInterval τ = Set.Icc 0 τ.toReal := by simp [timeInterval, hτ]

@[simp] theorem timeInterval_ofReal {t : ℝ} (ht : 0 ≤ t) :
    timeInterval (ENNReal.ofReal t) = Set.Icc 0 t := by
  rw [timeInterval_of_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ht]

@[simp] theorem timeInterval_zero : timeInterval 0 = {(0 : ℝ)} := by simp [timeInterval]

/-- Half-open active time set `[0, τ)` for finite `τ` and `[0, ∞)` for `τ = ⊤`. -/
noncomputable def activeTimeSet (τ : ℝ≥0∞) : Set ℝ :=
  if τ = ⊤ then Set.Ici 0 else Set.Ico 0 τ.toReal

theorem activeTimeSet_def (τ : ℝ≥0∞) :
    activeTimeSet τ = if τ = ⊤ then Set.Ici 0 else Set.Ico 0 τ.toReal := by rfl

@[simp] theorem activeTimeSet_top : activeTimeSet ⊤ = Set.Ici 0 := by simp [activeTimeSet]

theorem activeTimeSet_of_ne_top {τ : ℝ≥0∞} (hτ : τ ≠ ⊤) :
    activeTimeSet τ = Set.Ico 0 τ.toReal := by simp [activeTimeSet, hτ]

@[simp] theorem activeTimeSet_ofReal {t : ℝ} (ht : 0 ≤ t) :
    activeTimeSet (ENNReal.ofReal t) = Set.Ico 0 t := by
  rw [activeTimeSet_of_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ht]

@[simp] theorem activeTimeSet_zero : activeTimeSet 0 = ∅ := by simp [activeTimeSet]

@[simp] theorem zero_mem_timeInterval (τ : ℝ≥0∞) : (0 : ℝ) ∈ timeInterval τ := by
  by_cases hτ : τ = ⊤ <;> simp [timeInterval, hτ]

theorem timeInterval_subset_Ici (τ : ℝ≥0∞) : timeInterval τ ⊆ Set.Ici 0 := by
  by_cases hτ : τ = ⊤
  · simp [hτ]
  · rw [timeInterval_of_ne_top hτ]; exact Set.Icc_subset_Ici_self

theorem nonneg_of_mem_timeInterval {τ : ℝ≥0∞} {t : ℝ} (ht : t ∈ timeInterval τ) : 0 ≤ t :=
  timeInterval_subset_Ici τ ht

theorem activeTimeSet_subset_timeInterval (τ : ℝ≥0∞) : activeTimeSet τ ⊆ timeInterval τ := by
  by_cases hτ : τ = ⊤
  · simp [hτ]
  · rw [activeTimeSet_of_ne_top hτ, timeInterval_of_ne_top hτ]; exact Set.Ico_subset_Icc_self

theorem activeTimeSet_subset_Ici (τ : ℝ≥0∞) : activeTimeSet τ ⊆ Set.Ici 0 :=
  (activeTimeSet_subset_timeInterval τ).trans (timeInterval_subset_Ici τ)

theorem nonneg_of_mem_activeTimeSet {τ : ℝ≥0∞} {t : ℝ} (ht : t ∈ activeTimeSet τ) : 0 ≤ t :=
  activeTimeSet_subset_Ici τ ht

theorem timeInterval_mono {σ τ : ℝ≥0∞} (h : σ ≤ τ) : timeInterval σ ⊆ timeInterval τ := by
  by_cases hτ : τ = ⊤
  · rw [hτ, timeInterval_top]; exact timeInterval_subset_Ici σ
  · rw [timeInterval_of_ne_top (ne_top_of_le_ne_top hτ h), timeInterval_of_ne_top hτ]
    exact Set.Icc_subset_Icc_right (ENNReal.toReal_mono hτ h)

theorem activeTimeSet_mono {σ τ : ℝ≥0∞} (h : σ ≤ τ) : activeTimeSet σ ⊆ activeTimeSet τ := by
  by_cases hτ : τ = ⊤
  · rw [hτ, activeTimeSet_top]; exact activeTimeSet_subset_Ici σ
  · rw [activeTimeSet_of_ne_top (ne_top_of_le_ne_top hτ h), activeTimeSet_of_ne_top hτ]
    exact Set.Ico_subset_Ico_right (ENNReal.toReal_mono hτ h)

theorem isClosed_timeInterval (τ : ℝ≥0∞) : IsClosed (timeInterval τ) := by
  by_cases hτ : τ = ⊤
  · rw [hτ, timeInterval_top]; exact isClosed_Ici
  · rw [timeInterval_of_ne_top hτ]; exact isClosed_Icc

theorem measurableSet_timeInterval (τ : ℝ≥0∞) : MeasurableSet (timeInterval τ) :=
  (isClosed_timeInterval τ).measurableSet

theorem measurableSet_activeTimeSet (τ : ℝ≥0∞) : MeasurableSet (activeTimeSet τ) := by
  by_cases hτ : τ = ⊤
  · rw [hτ, activeTimeSet_top]; exact measurableSet_Ici
  · rw [activeTimeSet_of_ne_top hτ]; exact measurableSet_Ico

/-- Admissible trajectory `γ` of the autonomous system `x' = f(x)` with state constraint `X`,
initial set `X₀`, and stopping time `τ ∈ [0, ∞]`. -/
def IsAdmissibleTrajectory {n : ℕ} (X X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : ℝ≥0∞) (γ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContDiffOn ℝ 1 γ (timeInterval τ) ∧ γ 0 ∈ X₀ ∧
    (∀ t ∈ timeInterval τ, γ t ∈ X) ∧
    ∀ t ∈ timeInterval τ, HasDerivWithinAt γ (f (γ t)) (timeInterval τ) t

theorem isAdmissibleTrajectory_def {n : ℕ} (X X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : ℝ≥0∞) (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsAdmissibleTrajectory X X₀ f τ γ =
      (ContDiffOn ℝ 1 γ (timeInterval τ) ∧ γ 0 ∈ X₀ ∧
        (∀ t ∈ timeInterval τ, γ t ∈ X) ∧
        ∀ t ∈ timeInterval τ, HasDerivWithinAt γ (f (γ t)) (timeInterval τ) t) := by rfl

@[simp, grind =]
theorem isAdmissibleTrajectory_iff {n : ℕ} {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : ℝ≥0∞} {γ : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsAdmissibleTrajectory X X₀ f τ γ ↔
      ContDiffOn ℝ 1 γ (timeInterval τ) ∧ γ 0 ∈ X₀ ∧
        (∀ t ∈ timeInterval τ, γ t ∈ X) ∧
        ∀ t ∈ timeInterval τ, HasDerivWithinAt γ (f (γ t)) (timeInterval τ) t := by rfl

namespace IsAdmissibleTrajectory

theorem contDiffOn {n : ℕ} {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : ℝ≥0∞} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsAdmissibleTrajectory X X₀ f τ γ) : ContDiffOn ℝ 1 γ (timeInterval τ) := h.1

theorem init_mem {n : ℕ} {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : ℝ≥0∞} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsAdmissibleTrajectory X X₀ f τ γ) : γ 0 ∈ X₀ := h.2.1

theorem mem_state {n : ℕ} {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : ℝ≥0∞} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsAdmissibleTrajectory X X₀ f τ γ) {t : ℝ} (ht : t ∈ timeInterval τ) : γ t ∈ X :=
  h.2.2.1 t ht

theorem hasDerivWithinAt {n : ℕ} {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : ℝ≥0∞} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsAdmissibleTrajectory X X₀ f τ γ) {t : ℝ} (ht : t ∈ timeInterval τ) :
    HasDerivWithinAt γ (f (γ t)) (timeInterval τ) t := h.2.2.2 t ht

theorem continuousOn {n : ℕ} {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : ℝ≥0∞} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsAdmissibleTrajectory X X₀ f τ γ) : ContinuousOn γ (timeInterval τ) :=
  h.contDiffOn.continuousOn

theorem mono_time {n : ℕ} {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ τ : ℝ≥0∞} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsAdmissibleTrajectory X X₀ f τ γ) (hστ : σ ≤ τ) :
    IsAdmissibleTrajectory X X₀ f σ γ := by
  have hsub := timeInterval_mono hστ
  exact ⟨h.contDiffOn.mono hsub, h.init_mem, fun _ ht ↦ h.mem_state (hsub ht),
    fun _ ht ↦ (h.hasDerivWithinAt (hsub ht)).mono hsub⟩

/-- Stopping an admissible trajectory at a finite time `σ` satisfying `ENNReal.ofReal σ ≤ τ`
yields an admissible trajectory with stopping time `ENNReal.ofReal σ`. -/
theorem stopAt {n : ℕ} {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : ℝ≥0∞} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsAdmissibleTrajectory X X₀ f τ γ) {σ : ℝ} (hστ : ENNReal.ofReal σ ≤ τ) :
    IsAdmissibleTrajectory X X₀ f (ENNReal.ofReal σ) γ := h.mono_time hστ

theorem congr {n : ℕ} {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : ℝ≥0∞} {γ γ' : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsAdmissibleTrajectory X X₀ f τ γ) (heq : Set.EqOn γ' γ (timeInterval τ)) :
    IsAdmissibleTrajectory X X₀ f τ γ' :=
  ⟨h.contDiffOn.congr heq, by rw [heq (zero_mem_timeInterval τ)]; exact h.init_mem,
    fun t ht ↦ by rw [heq ht]; exact h.mem_state ht,
    fun t ht ↦ by rw [heq ht]; exact (h.hasDerivWithinAt ht).congr heq (heq ht)⟩

theorem mono_sets {n : ℕ} {X X' X₀ X₀' : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : ℝ≥0∞} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsAdmissibleTrajectory X X₀ f τ γ) (hX : X ⊆ X') (hX₀ : X₀ ⊆ X₀') :
    IsAdmissibleTrajectory X' X₀' f τ γ :=
  ⟨h.contDiffOn, hX₀ h.init_mem, fun _ ht ↦ hX (h.mem_state ht), fun _ ht ↦ h.hasDerivWithinAt ht⟩

end IsAdmissibleTrajectory

/-- Trivial zero-horizon admissible trajectory starting at `x₀ ∈ X₀ ⊆ X`. -/
theorem isAdmissibleTrajectory_zero {n : ℕ} {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hX₀ : X₀ ⊆ X) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X₀) :
    IsAdmissibleTrajectory X X₀ f 0 (fun _ ↦ x₀) := by
  refine ⟨contDiffOn_const, hx₀, fun _ _ ↦ hX₀ hx₀, fun t ht ↦ ?_⟩
  simp only [timeInterval_zero, mem_singleton_iff] at ht
  subst ht
  rw [timeInterval_zero, hasDerivWithinAt_iff_tendsto_slope]
  simp

/-- Positive locally finite measure whose outer mass outside `Ω` vanishes. -/
def IsRadonSupported {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (Ω : Set α) (μ : MeasureTheory.Measure α) : Prop :=
  MeasureTheory.IsLocallyFiniteMeasure μ ∧ μ Ωᶜ = 0

theorem isRadonSupported_def {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (Ω : Set α) (μ : MeasureTheory.Measure α) :
    IsRadonSupported Ω μ = (MeasureTheory.IsLocallyFiniteMeasure μ ∧ μ Ωᶜ = 0) := by rfl

@[simp, grind =]
theorem isRadonSupported_iff {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {Ω : Set α} {μ : MeasureTheory.Measure α} :
    IsRadonSupported Ω μ ↔ MeasureTheory.IsLocallyFiniteMeasure μ ∧ μ Ωᶜ = 0 := by rfl

/-- Probability measure whose outer mass outside `Ω` vanishes. -/
def IsProbSupported {α : Type*} [MeasurableSpace α]
    (Ω : Set α) (μ : MeasureTheory.Measure α) : Prop :=
  MeasureTheory.IsProbabilityMeasure μ ∧ μ Ωᶜ = 0

theorem isProbSupported_def {α : Type*} [MeasurableSpace α]
    (Ω : Set α) (μ : MeasureTheory.Measure α) :
    IsProbSupported Ω μ = (MeasureTheory.IsProbabilityMeasure μ ∧ μ Ωᶜ = 0) := by rfl

@[simp, grind =]
theorem isProbSupported_iff {α : Type*} [MeasurableSpace α]
    {Ω : Set α} {μ : MeasureTheory.Measure α} :
    IsProbSupported Ω μ ↔ MeasureTheory.IsProbabilityMeasure μ ∧ μ Ωᶜ = 0 := by rfl

theorem IsRadonSupported.isLocallyFiniteMeasure {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {Ω : Set α} {μ : Measure α} (h : IsRadonSupported Ω μ) : IsLocallyFiniteMeasure μ := h.1

theorem IsRadonSupported.compl_eq_zero {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {Ω : Set α} {μ : Measure α} (h : IsRadonSupported Ω μ) : μ Ωᶜ = 0 := h.2

theorem IsProbSupported.isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    {Ω : Set α} {μ : Measure α} (h : IsProbSupported Ω μ) : IsProbabilityMeasure μ := h.1

theorem IsProbSupported.compl_eq_zero {α : Type*} [MeasurableSpace α]
    {Ω : Set α} {μ : Measure α} (h : IsProbSupported Ω μ) : μ Ωᶜ = 0 := h.2

theorem isRadonSupported_zero {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (Ω : Set α) : IsRadonSupported Ω (0 : Measure α) := ⟨inferInstance, by simp⟩

theorem IsRadonSupported.mono {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {Ω₁ Ω₂ : Set α} {μ : Measure α} (h : IsRadonSupported Ω₁ μ) (hsub : Ω₁ ⊆ Ω₂) :
    IsRadonSupported Ω₂ μ := ⟨h.1, measure_mono_null (compl_subset_compl.mpr hsub) h.2⟩

theorem IsProbSupported.mono {α : Type*} [MeasurableSpace α]
    {Ω₁ Ω₂ : Set α} {μ : Measure α} (h : IsProbSupported Ω₁ μ) (hsub : Ω₁ ⊆ Ω₂) :
    IsProbSupported Ω₂ μ := ⟨h.1, measure_mono_null (compl_subset_compl.mpr hsub) h.2⟩

theorem IsProbSupported.isRadonSupported {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {Ω : Set α} {μ : Measure α} (h : IsProbSupported Ω μ) : IsRadonSupported Ω μ := by
  have := h.1; exact ⟨inferInstance, h.2⟩

theorem IsRadonSupported.ae_mem {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {Ω : Set α} {μ : Measure α} (h : IsRadonSupported Ω μ) : ∀ᵐ x ∂μ, x ∈ Ω := ae_iff.mpr h.2

theorem IsProbSupported.ae_mem {α : Type*} [MeasurableSpace α]
    {Ω : Set α} {μ : Measure α} (h : IsProbSupported Ω μ) : ∀ᵐ x ∂μ, x ∈ Ω := ae_iff.mpr h.2

theorem IsRadonSupported.isFiniteMeasure_of_isCompact {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] {Ω : Set α} {μ : Measure α}
    (h : IsRadonSupported Ω μ) (hK : IsCompact Ω) : IsFiniteMeasure μ := by
  have := h.1; refine ⟨?_⟩
  rw [← Set.union_compl_self Ω]
  exact (measure_union_le Ω Ωᶜ).trans_lt (by rw [h.2, add_zero]; exact hK.measure_lt_top)

theorem IsRadonSupported.nonempty_of_ne_zero {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] {Ω : Set α} {μ : Measure α}
    (h : IsRadonSupported Ω μ) (hμ : μ ≠ 0) : Ω.Nonempty := by
  by_contra! hEmpty
  exact hμ (Measure.measure_univ_eq_zero.mp (by simpa [hEmpty] using h.2))

theorem IsProbSupported.nonempty {α : Type*} [MeasurableSpace α]
    {Ω : Set α} {μ : Measure α} (h : IsProbSupported Ω μ) : Ω.Nonempty := by
  have := h.1
  by_contra! hEmpty
  have h0 : μ Set.univ = 0 := by simpa [hEmpty] using h.2
  simp at h0

/-- Occupation measure of a trajectory `γ` up to stopping time `τ`, defined as the pushforward
of Lebesgue measure on `activeTimeSet τ` under `t ↦ (t, γ t)`. -/
noncomputable def trajOccupationMeasure {n : ℕ} (τ : ℝ≥0∞)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    MeasureTheory.Measure (ℝ × EuclideanSpace ℝ (Fin n)) :=
  (MeasureTheory.volume.restrict (activeTimeSet τ)).map (fun t ↦ (t, γ t))

theorem trajOccupationMeasure_def {n : ℕ} (τ : ℝ≥0∞)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    trajOccupationMeasure τ γ =
      (MeasureTheory.volume.restrict (activeTimeSet τ)).map (fun t ↦ (t, γ t)) := by rfl

@[simp] theorem trajOccupationMeasure_zero {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    trajOccupationMeasure 0 γ = 0 := by simp [trajOccupationMeasure]

/-- Terminal measure of a trajectory `γ` with stopping time `τ`: zero when `τ = ⊤`, and the
Dirac mass at `(τ.toReal, γ τ.toReal)` when `τ < ⊤`. -/
noncomputable def trajTerminalMeasure {n : ℕ} (τ : ℝ≥0∞)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    MeasureTheory.Measure (ℝ × EuclideanSpace ℝ (Fin n)) :=
  if τ = ⊤ then 0 else MeasureTheory.Measure.dirac (τ.toReal, γ τ.toReal)

theorem trajTerminalMeasure_def {n : ℕ} (τ : ℝ≥0∞)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    trajTerminalMeasure τ γ =
      if τ = ⊤ then 0 else MeasureTheory.Measure.dirac (τ.toReal, γ τ.toReal) := by rfl

@[simp] theorem trajTerminalMeasure_top {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    trajTerminalMeasure ⊤ γ = 0 := by simp [trajTerminalMeasure]

theorem trajTerminalMeasure_of_ne_top {n : ℕ} {τ : ℝ≥0∞} (hτ : τ ≠ ⊤)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    trajTerminalMeasure τ γ = Measure.dirac (τ.toReal, γ τ.toReal) := by
  simp [trajTerminalMeasure, hτ]

@[simp] theorem trajTerminalMeasure_ofReal {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    trajTerminalMeasure (ENNReal.ofReal t) γ = Measure.dirac (t, γ t) := by
  rw [trajTerminalMeasure_of_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ht]

@[simp] theorem trajTerminalMeasure_zero {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    trajTerminalMeasure 0 γ = Measure.dirac ((0 : ℝ), γ 0) := by simp [trajTerminalMeasure]

/-- Initial Dirac measure `δ_{(0, x₀)}` concentrated at time `0` and initial state `x₀`. -/
noncomputable def trajInitialMeasure {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) :
    MeasureTheory.Measure (ℝ × EuclideanSpace ℝ (Fin n)) :=
  MeasureTheory.Measure.dirac ((0 : ℝ), x₀)

theorem trajInitialMeasure_def {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) :
    trajInitialMeasure x₀ = MeasureTheory.Measure.dirac ((0 : ℝ), x₀) := by rfl

/-- Graph map `t ↦ (t, γ t)` of a curve continuous on `activeTimeSet τ` is a.e. measurable
with respect to Lebesgue measure restricted to `activeTimeSet τ`. -/
theorem aemeasurable_graph_activeTimeSet {n : ℕ} {τ : ℝ≥0∞}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : ContinuousOn γ (activeTimeSet τ)) :
    AEMeasurable (fun t : ℝ ↦ (t, γ t)) (volume.restrict (activeTimeSet τ)) :=
  (continuousOn_id.prodMk hγ).aemeasurable (measurableSet_activeTimeSet τ)

/-- Continuous image of `timeInterval τ` into a Hausdorff Borel space is measurable. -/
theorem measurableSet_image_timeInterval {β : Type*}
    [TopologicalSpace β] [T2Space β] [MeasurableSpace β] [OpensMeasurableSpace β]
    {τ : ℝ≥0∞} {F : ℝ → β} (hF : ContinuousOn F (timeInterval τ)) :
    MeasurableSet (F '' timeInterval τ) := by
  by_cases hτ : τ = ⊤
  · rw [hτ, timeInterval_top] at hF ⊢
    have hcov : Set.Ici (0 : ℝ) = ⋃ k : ℕ, Set.Icc (0 : ℝ) (k : ℝ) := by
      ext t; simp only [mem_Ici, mem_iUnion, mem_Icc]
      exact ⟨fun ht ↦ let ⟨k, hk⟩ := exists_nat_ge t; ⟨k, ht, hk⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
    rw [hcov, Set.image_iUnion]
    exact MeasurableSet.iUnion fun k ↦
      (isCompact_Icc.image_of_continuousOn (hF.mono Set.Icc_subset_Ici_self)).isClosed.measurableSet
  · rw [timeInterval_of_ne_top hτ] at hF ⊢
    exact (isCompact_Icc.image_of_continuousOn hF).isClosed.measurableSet

/-- The trajectory occupation measure assigns zero outer mass to the complement of the
trajectory graph over `timeInterval τ`. -/
theorem trajOccupationMeasure_compl_graph_eq_zero {n : ℕ} {τ : ℝ≥0∞}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : ContinuousOn γ (timeInterval τ)) :
    trajOccupationMeasure τ γ (((fun t : ℝ ↦ (t, γ t)) '' timeInterval τ)ᶜ) = 0 := by
  have hS : MeasurableSet (((fun t : ℝ ↦ (t, γ t)) '' timeInterval τ)ᶜ) :=
    (measurableSet_image_timeInterval (F := fun t ↦ (t, γ t)) (continuousOn_id.prodMk hγ)).compl
  have hae := aemeasurable_graph_activeTimeSet (hγ.mono (activeTimeSet_subset_timeInterval τ))
  rw [trajOccupationMeasure, Measure.map_apply_of_aemeasurable hae hS,
    Measure.restrict_apply' (measurableSet_activeTimeSet τ)]
  have hempty :
      (fun t : ℝ ↦ (t, γ t)) ⁻¹' (((fun t : ℝ ↦ (t, γ t)) '' timeInterval τ)ᶜ) ∩
        activeTimeSet τ = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun t ⟨ht1, ht2⟩ ↦
      ht1 ⟨t, activeTimeSet_subset_timeInterval τ ht2, rfl⟩
  rw [hempty, measure_empty]

theorem isRadonSupported_trajOccupationMeasure {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {τ : ℝ≥0∞} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : ContinuousOn γ (timeInterval τ)) (hX : ∀ t ∈ activeTimeSet τ, γ t ∈ X) :
    IsRadonSupported (Set.Ici (0 : ℝ) ×ˢ X) (trajOccupationMeasure τ γ) := by
  have hae := aemeasurable_graph_activeTimeSet (hγ.mono (activeTimeSet_subset_timeInterval τ))
  refine ⟨⟨fun p ↦ ⟨Set.Iio (p.1 + 1) ×ˢ Set.univ,
    (isOpen_Iio.prod isOpen_univ).mem_nhds ⟨lt_add_one p.1, trivial⟩, ?_⟩⟩, ?_⟩
  · rw [trajOccupationMeasure,
      Measure.map_apply_of_aemeasurable hae (isOpen_Iio.prod isOpen_univ).measurableSet,
      Measure.restrict_apply' (measurableSet_activeTimeSet τ)]
    have hsub : (fun t : ℝ ↦ (t, γ t)) ⁻¹' (Set.Iio (p.1 + 1) ×ˢ Set.univ) ∩ activeTimeSet τ ⊆
        Set.Ico 0 (p.1 + 1) := fun t ht ↦ ⟨nonneg_of_mem_activeTimeSet ht.2, ht.1.1⟩
    exact (measure_mono hsub).trans_lt (by simp)
  · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0∞) ≤ τ) with rfl | hτ_pos
    · simp
    · by_cases hτ : τ = ⊤
      · subst hτ
        have hsub : (fun t : ℝ ↦ (t, γ t)) '' timeInterval ⊤ ⊆ Set.Ici (0 : ℝ) ×ˢ X := by
          rintro _ ⟨t, ht, rfl⟩
          exact ⟨nonneg_of_mem_timeInterval ht, hX t (by simpa using ht)⟩
        exact measure_mono_null (compl_subset_compl.mpr hsub)
          (trajOccupationMeasure_compl_graph_eq_zero hγ)
      · have hT_pos : 0 < τ.toReal := ENNReal.toReal_pos hτ_pos.ne' hτ
        have hcov : activeTimeSet τ =
            ⋃ k : ℕ, Set.Icc 0 (τ.toReal - τ.toReal / ((k : ℝ) + 2)) := by
          rw [activeTimeSet_of_ne_top hτ]
          ext t; simp only [mem_Ico, mem_iUnion, mem_Icc]
          refine ⟨fun ⟨ht0, ht1⟩ ↦ ?_, fun ⟨k, ht0, htk⟩ ↦ ⟨ht0, ?_⟩⟩
          · obtain ⟨k, hk⟩ := exists_nat_gt (τ.toReal / (τ.toReal - t))
            refine ⟨k, ht0, ?_⟩
            have hpos : 0 < τ.toReal - t := sub_pos.mpr ht1
            have hkpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
            have hlt : τ.toReal / ((k : ℝ) + 2) < τ.toReal - t := by
              rw [div_lt_iff₀ hkpos]
              have := (div_lt_iff₀ hpos).mp hk; nlinarith
            linarith
          · linarith [div_pos hT_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
        let S := (fun t : ℝ ↦ (t, γ t)) '' activeTimeSet τ
        have hS_meas : MeasurableSet S := by
          dsimp [S]; rw [hcov, Set.image_iUnion]
          refine MeasurableSet.iUnion fun k ↦ ?_
          have hsubI : Set.Icc 0 (τ.toReal - τ.toReal / ((k : ℝ) + 2)) ⊆ timeInterval τ := by
            rw [timeInterval_of_ne_top hτ]
            exact Set.Icc_subset_Icc_right
              (by linarith [div_nonneg hT_pos.le (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2)])
          exact (isCompact_Icc.image_of_continuousOn
            ((continuousOn_id.prodMk hγ).mono hsubI)).isClosed.measurableSet
        have hS_sub : S ⊆ Set.Ici (0 : ℝ) ×ˢ X := by
          rintro _ ⟨t, ht, rfl⟩; exact ⟨nonneg_of_mem_activeTimeSet ht, hX t ht⟩
        refine measure_mono_null (compl_subset_compl.mpr hS_sub) ?_
        rw [trajOccupationMeasure, Measure.map_apply_of_aemeasurable hae hS_meas.compl,
          Measure.restrict_apply' (measurableSet_activeTimeSet τ)]
        have hempty : (fun t : ℝ ↦ (t, γ t)) ⁻¹' Sᶜ ∩ activeTimeSet τ = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun t ⟨ht1, ht2⟩ ↦ ht1 ⟨t, ht2, rfl⟩
        rw [hempty, measure_empty]

/-- A Dirac measure at `a ∈ Ω` assigns zero outer mass to `Ωᶜ`. -/
theorem dirac_compl_eq_zero_of_mem {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {a : α} {Ω : Set α} (ha : a ∈ Ω) :
    Measure.dirac a Ωᶜ = 0 := by
  refine measure_mono_null (compl_subset_compl.mpr (Set.singleton_subset_iff.mpr ha)) ?_
  rw [Measure.dirac_apply' a (measurableSet_singleton a).compl]; simp

/-- Nonnegative scalar multiple of a Dirac mass at `a ∈ Ω` is a Radon measure supported on `Ω`. -/
theorem isRadonSupported_smul_dirac {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {c : ℝ} {a : α} {Ω : Set α} (ha : a ∈ Ω) :
    IsRadonSupported Ω (ENNReal.ofReal c • Measure.dirac a) := by
  have hfin : IsFiniteMeasure (ENNReal.ofReal c • Measure.dirac a) :=
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  exact ⟨inferInstance, by simp [dirac_compl_eq_zero_of_mem ha]⟩

theorem isRadonSupported_trajTerminalMeasure {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {τ : ℝ≥0∞} {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hX : τ ≠ ⊤ → γ τ.toReal ∈ X) :
    IsRadonSupported (Set.Ici (0 : ℝ) ×ˢ X) (trajTerminalMeasure τ γ) := by
  by_cases hτ : τ = ⊤
  · rw [hτ, trajTerminalMeasure_top]; exact isRadonSupported_zero _
  · rw [trajTerminalMeasure_of_ne_top hτ]
    exact ⟨inferInstance, dirac_compl_eq_zero_of_mem ⟨ENNReal.toReal_nonneg, hX hτ⟩⟩

theorem isProbSupported_trajInitialMeasure {n : ℕ} {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X₀) :
    IsProbSupported ({(0 : ℝ)} ×ˢ X₀) (trajInitialMeasure x₀) := by
  rw [trajInitialMeasure_def]
  exact ⟨inferInstance, dirac_compl_eq_zero_of_mem ⟨rfl, hx₀⟩⟩

theorem isRadonSupported_trajInitialMeasure {n : ℕ} {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X₀) :
    IsRadonSupported ({(0 : ℝ)} ×ˢ X₀) (trajInitialMeasure x₀) :=
  (isProbSupported_trajInitialMeasure hx₀).isRadonSupported

theorem lintegral_trajOccupationMeasure {n : ℕ} {τ : ℝ≥0∞}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : ContinuousOn γ (activeTimeSet τ))
    {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hφ : AEMeasurable φ (trajOccupationMeasure τ γ)) :
    ∫⁻ p, φ p ∂(trajOccupationMeasure τ γ) = ∫⁻ t in activeTimeSet τ, φ (t, γ t) :=
  lintegral_map' hφ (aemeasurable_graph_activeTimeSet hγ)

theorem integral_trajOccupationMeasure {n : ℕ} {τ : ℝ≥0∞}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : ContinuousOn γ (activeTimeSet τ))
    {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : AEStronglyMeasurable φ (trajOccupationMeasure τ γ)) :
    ∫ p, φ p ∂(trajOccupationMeasure τ γ) = ∫ t in activeTimeSet τ, φ (t, γ t) :=
  integral_map (aemeasurable_graph_activeTimeSet hγ) hφ

theorem integral_trajTerminalMeasure_of_ne_top {n : ℕ} {τ : ℝ≥0∞} (hτ : τ ≠ ⊤)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ p, φ p ∂(trajTerminalMeasure τ γ) = φ (τ.toReal, γ τ.toReal) := by
  rw [trajTerminalMeasure_of_ne_top hτ, integral_dirac]

/-- Integrating against `trajTerminalMeasure ⊤ γ` yields zero. -/
theorem integral_trajTerminalMeasure_top {n : ℕ}
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ p, φ p ∂(trajTerminalMeasure ⊤ γ) = 0 := by simp

@[simp] theorem integral_trajInitialMeasure {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ p, φ p ∂(trajInitialMeasure x₀) = φ (0, x₀) := by
  rw [trajInitialMeasure_def, integral_dirac]

/-! ### Part 2: Stopped-Curve Space -/

/-- Predicate characterizing pairs `(τ, γ)` in `ℝ≥0∞ × C([0, ∞), ℝⁿ)` that are `C¹` on
`[0, τ]` (or `[0, ∞)` when `τ = ⊤`) and constant after finite stopping time `τ`. -/
def IsStoppedCurve {n : ℕ}
    (q : ℝ≥0∞ × C(Set.Ici (0 : ℝ), EuclideanSpace ℝ (Fin n))) : Prop :=
  if q.1 = ⊤ then
    ContDiffOn ℝ 1 (fun t : ℝ ↦ q.2 ⟨max t 0, le_max_right _ _⟩) (Set.Ici 0)
  else
    ContDiffOn ℝ 1 (fun t : ℝ ↦ q.2 ⟨max t 0, le_max_right _ _⟩) (Set.Icc 0 q.1.toReal) ∧
      ∀ t : ℝ, q.1.toReal ≤ t →
        q.2 ⟨max t 0, le_max_right _ _⟩ = q.2 ⟨q.1.toReal, ENNReal.toReal_nonneg⟩

theorem isStoppedCurve_def {n : ℕ}
    (q : ℝ≥0∞ × C(Set.Ici (0 : ℝ), EuclideanSpace ℝ (Fin n))) :
    IsStoppedCurve q =
      if q.1 = ⊤ then
        ContDiffOn ℝ 1 (fun t : ℝ ↦ q.2 ⟨max t 0, le_max_right _ _⟩) (Set.Ici 0)
      else
        ContDiffOn ℝ 1 (fun t : ℝ ↦ q.2 ⟨max t 0, le_max_right _ _⟩) (Set.Icc 0 q.1.toReal) ∧
          ∀ t : ℝ, q.1.toReal ≤ t →
            q.2 ⟨max t 0, le_max_right _ _⟩ = q.2 ⟨q.1.toReal, ENNReal.toReal_nonneg⟩ := by rfl

@[simp, grind =]
theorem isStoppedCurve_iff {n : ℕ}
    {q : ℝ≥0∞ × C(Set.Ici (0 : ℝ), EuclideanSpace ℝ (Fin n))} :
    IsStoppedCurve q ↔
      if q.1 = ⊤ then
        ContDiffOn ℝ 1 (fun t : ℝ ↦ q.2 ⟨max t 0, le_max_right _ _⟩) (Set.Ici 0)
      else
        ContDiffOn ℝ 1 (fun t : ℝ ↦ q.2 ⟨max t 0, le_max_right _ _⟩) (Set.Icc 0 q.1.toReal) ∧
          ∀ t : ℝ, q.1.toReal ≤ t →
            q.2 ⟨max t 0, le_max_right _ _⟩ = q.2 ⟨q.1.toReal, ENNReal.toReal_nonneg⟩ := by rfl

/-- Space of stopped `C¹` curves equipped with the subspace topology and Borel σ-algebra
inherited from `ℝ≥0∞ × C([0, ∞), ℝⁿ)`. -/
abbrev StoppedCurveSpace (n : ℕ) : Type :=
  {q : ℝ≥0∞ × C(Set.Ici (0 : ℝ), EuclideanSpace ℝ (Fin n)) // IsStoppedCurve q}

theorem borelSpace_stoppedCurveSpace (n : ℕ) : BorelSpace (StoppedCurveSpace n) := inferInstance

/-- Stopping time coordinate `τ` of an element `ω` of `StoppedCurveSpace n`. -/
def stoppedTime {n : ℕ} (ω : StoppedCurveSpace n) : ℝ≥0∞ := ω.1.1

theorem stoppedTime_def {n : ℕ} (ω : StoppedCurveSpace n) : stoppedTime ω = ω.1.1 := by rfl

@[simp] theorem stoppedTime_mk {n : ℕ}
    (q : ℝ≥0∞ × C(Set.Ici (0 : ℝ), EuclideanSpace ℝ (Fin n))) (hq : IsStoppedCurve q) :
    stoppedTime ⟨q, hq⟩ = q.1 := by rfl

/-- Trajectory evaluation of `ω : StoppedCurveSpace n` extended to `ℝ` via `max t 0`. -/
def stoppedCurve {n : ℕ} (ω : StoppedCurveSpace n) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  ω.1.2 ⟨max t 0, le_max_right _ _⟩

theorem stoppedCurve_def {n : ℕ} (ω : StoppedCurveSpace n) (t : ℝ) :
    stoppedCurve ω t = ω.1.2 ⟨max t 0, le_max_right _ _⟩ := by rfl

@[simp] theorem stoppedCurve_mk {n : ℕ}
    (q : ℝ≥0∞ × C(Set.Ici (0 : ℝ), EuclideanSpace ℝ (Fin n))) (hq : IsStoppedCurve q) (t : ℝ) :
    stoppedCurve ⟨q, hq⟩ t = q.2 ⟨max t 0, le_max_right _ _⟩ := by rfl

theorem stoppedCurve_contDiffOn {n : ℕ} (ω : StoppedCurveSpace n) :
    ContDiffOn ℝ 1 (stoppedCurve ω) (timeInterval (stoppedTime ω)) := by
  have hω := ω.2
  rw [isStoppedCurve_iff] at hω
  change ContDiffOn ℝ 1 (fun t : ℝ ↦ ω.1.2 ⟨max t 0, le_max_right _ _⟩) (timeInterval ω.1.1)
  by_cases hτ : ω.1.1 = ⊤
  · simp only [hτ, ↓reduceIte, timeInterval_top] at hω ⊢; exact hω
  · simp only [hτ, ↓reduceIte, timeInterval_of_ne_top hτ] at hω ⊢; exact hω.1

theorem stoppedCurve_eq_of_stoppedTime_le {n : ℕ} (ω : StoppedCurveSpace n)
    (hτ : stoppedTime ω ≠ ⊤) {t : ℝ} (ht : (stoppedTime ω).toReal ≤ t) :
    stoppedCurve ω t = stoppedCurve ω (stoppedTime ω).toReal := by
  have hω := ω.2
  have hτ' : ω.1.1 ≠ ⊤ := hτ
  simp only [isStoppedCurve_iff, hτ', ↓reduceIte] at hω
  have hmax : max ω.1.1.toReal 0 = ω.1.1.toReal := max_eq_left ENNReal.toReal_nonneg
  change ω.1.2 ⟨max t 0, le_max_right _ _⟩ = ω.1.2 ⟨max ω.1.1.toReal 0, le_max_right _ _⟩
  simpa [hmax] using hω.2 t ht

/-- Initial time-state evaluation map `ω ↦ (0, γ(0))` in standard coordinates. -/
def evalInit {n : ℕ} (ω : StoppedCurveSpace n) : ℝ × EuclideanSpace ℝ (Fin n) :=
  (0, stoppedCurve ω 0)

theorem evalInit_def {n : ℕ} (ω : StoppedCurveSpace n) : evalInit ω = (0, stoppedCurve ω 0) := by
  rfl

@[simp] theorem evalInit_fst {n : ℕ} (ω : StoppedCurveSpace n) : (evalInit ω).1 = 0 := by rfl

@[simp] theorem evalInit_snd {n : ℕ} (ω : StoppedCurveSpace n) :
    (evalInit ω).2 = stoppedCurve ω 0 := by rfl

/-- Terminal time-state evaluation map `ω ↦ (τ.toReal, γ(τ.toReal))`. -/
noncomputable def evalTerm {n : ℕ} (ω : StoppedCurveSpace n) :
    ℝ × EuclideanSpace ℝ (Fin n) :=
  (ω.1.1.toReal, stoppedCurve ω ω.1.1.toReal)

theorem evalTerm_def {n : ℕ} (ω : StoppedCurveSpace n) :
    evalTerm ω = ((stoppedTime ω).toReal, stoppedCurve ω (stoppedTime ω).toReal) := by rfl

@[simp] theorem evalTerm_fst {n : ℕ} (ω : StoppedCurveSpace n) :
    (evalTerm ω).1 = (stoppedTime ω).toReal := by rfl

@[simp] theorem evalTerm_snd {n : ℕ} (ω : StoppedCurveSpace n) :
    (evalTerm ω).2 = stoppedCurve ω (stoppedTime ω).toReal := by rfl

/-- Initial clock-state evaluation map `ω ↦ (1, γ(0))` in artificial clock coordinates. -/
def evalInitClock {n : ℕ} (ω : StoppedCurveSpace n) : ℝ × EuclideanSpace ℝ (Fin n) :=
  (1, stoppedCurve ω 0)

theorem evalInitClock_def {n : ℕ} (ω : StoppedCurveSpace n) :
    evalInitClock ω = (1, stoppedCurve ω 0) := by rfl

@[simp] theorem evalInitClock_fst {n : ℕ} (ω : StoppedCurveSpace n) :
    (evalInitClock ω).1 = 1 := by rfl

@[simp] theorem evalInitClock_snd {n : ℕ} (ω : StoppedCurveSpace n) :
    (evalInitClock ω).2 = stoppedCurve ω 0 := by rfl

theorem continuous_stoppedTime {n : ℕ} : Continuous (stoppedTime (n := n)) :=
  continuous_fst.comp continuous_subtype_val

theorem measurable_stoppedTime {n : ℕ} : Measurable (stoppedTime (n := n)) :=
  continuous_stoppedTime.measurable

theorem continuous_uncurry_stoppedCurve {n : ℕ} :
    Continuous (fun p : StoppedCurveSpace n × ℝ ↦ stoppedCurve p.1 p.2) := by
  have : LocallyCompactSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
  have h1 : Continuous (fun p : StoppedCurveSpace n × ℝ ↦ p.1.1.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
  have h2 : Continuous (fun p : StoppedCurveSpace n × ℝ ↦
      (⟨max p.2 0, le_max_right _ _⟩ : Set.Ici (0 : ℝ))) :=
    (continuous_snd.max continuous_const).subtype_mk _
  exact continuous_eval.comp (h1.prodMk h2)

theorem continuous_stoppedCurve {n : ℕ} (ω : StoppedCurveSpace n) :
    Continuous (stoppedCurve ω) :=
  continuous_uncurry_stoppedCurve.comp (continuous_const.prodMk continuous_id)

theorem continuous_evalInit {n : ℕ} : Continuous (evalInit (n := n)) :=
  continuous_const.prodMk
    (continuous_uncurry_stoppedCurve.comp (continuous_id.prodMk continuous_const))

theorem measurable_evalInit {n : ℕ} : Measurable (evalInit (n := n)) :=
  continuous_evalInit.measurable

theorem continuous_evalInitClock {n : ℕ} : Continuous (evalInitClock (n := n)) :=
  continuous_const.prodMk
    (continuous_uncurry_stoppedCurve.comp (continuous_id.prodMk continuous_const))

theorem measurable_evalInitClock {n : ℕ} : Measurable (evalInitClock (n := n)) :=
  continuous_evalInitClock.measurable

theorem measurableSet_stoppedTime_lt_top {n : ℕ} :
    MeasurableSet {ω : StoppedCurveSpace n | stoppedTime ω < ⊤} :=
  (isOpen_Iio.preimage continuous_stoppedTime).measurableSet

theorem measurable_evalTerm {n : ℕ} : Measurable (evalTerm (n := n)) := by
  have ht : Measurable (fun ω : StoppedCurveSpace n ↦ (stoppedTime ω).toReal) :=
    ENNReal.measurable_toReal.comp measurable_stoppedTime
  exact ht.prodMk (continuous_uncurry_stoppedCurve.measurable.comp (measurable_id.prodMk ht))

/-! ### Part 3: Standard Weak Liouville Operator and Equation -/

/-- The half-space `[0, ∞) × ℝⁿ` has unique differentials everywhere. -/
theorem uniqueDiffOn_Ici_prod_univ (n : ℕ) :
    UniqueDiffOn ℝ (Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) :=
  (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ

/-- Standard weak Liouville generator `∂_t φ(t, x) + ∇_x φ(t, x) · f(x)` evaluated on
`[0, ∞) × ℝⁿ`. -/
noncomputable def liouvilleOp {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderivWithin ℝ φ (Set.Ici (0 : ℝ) ×ˢ Set.univ) p (1, f p.2)

theorem liouvilleOp_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    liouvilleOp f φ p = fderivWithin ℝ φ (Set.Ici (0 : ℝ) ×ˢ Set.univ) p (1, f p.2) := by rfl

theorem liouvilleOp_eq_fderiv {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ × EuclideanSpace ℝ (Fin n)}
    (hp : 0 ≤ p.1) (hφ : DifferentiableAt ℝ φ p) :
    liouvilleOp f φ p = fderiv ℝ φ p (1, f p.2) := by
  rw [liouvilleOp_def, fderivWithin_eq_fderiv (uniqueDiffOn_Ici_prod_univ n p ⟨hp, trivial⟩) hφ]

@[simp] theorem liouvilleOp_const {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    liouvilleOp f (fun _ ↦ c) p = 0 := by
  by_cases hp : p ∈ Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
  · rw [liouvilleOp_def,
      (hasFDerivWithinAt_const c p _).fderivWithin (uniqueDiffOn_Ici_prod_univ n p hp)]; rfl
  · have hcl : p ∉ closure (Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) := by
      rwa [(isClosed_Ici.prod isClosed_univ).closure_eq]
    rw [liouvilleOp_def, fderivWithin_zero_of_notMem_closure hcl]; rfl

/-- Chain rule along an admissible trajectory: `t ↦ φ(t, γ(t))` has derivative
`liouvilleOp f φ (t, γ(t))` within `timeInterval τ`. -/
theorem hasDerivWithinAt_comp_admissible {n : ℕ} {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {τ : ℝ≥0∞}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : IsAdmissibleTrajectory X X₀ f τ γ)
    {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Set.Ici (0 : ℝ) ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ timeInterval τ) :
    HasDerivWithinAt (fun s ↦ φ (s, γ s)) (liouvilleOp f φ (t, γ t)) (timeInterval τ) t := by
  have hp : (t, γ t) ∈ Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) :=
    ⟨nonneg_of_mem_timeInterval ht, trivial⟩
  have hdφ := (hφ.differentiableOn one_ne_zero (t, γ t) hp).hasFDerivWithinAt
  have hdγ := (hasDerivWithinAt_id t (timeInterval τ)).prodMk (hγ.hasDerivWithinAt ht)
  have hmaps : Set.MapsTo (fun s ↦ (s, γ s)) (timeInterval τ) (Set.Ici (0 : ℝ) ×ˢ Set.univ) :=
    fun _ hs ↦ ⟨nonneg_of_mem_timeInterval hs, trivial⟩
  exact hdφ.comp_hasDerivWithinAt t hdγ hmaps

theorem continuousOn_liouvilleOp {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContinuousOn f X)
    {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Set.Ici (0 : ℝ) ×ˢ Set.univ)) :
    ContinuousOn (liouvilleOp f φ) (Set.Ici (0 : ℝ) ×ˢ X) := by
  have h1 := hφ.continuousOn_fderivWithin_apply (uniqueDiffOn_Ici_prod_univ n) le_rfl
  have h2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      (p, ((1 : ℝ), f p.2))) (Set.Ici (0 : ℝ) ×ˢ X) :=
    continuousOn_id.prodMk (continuousOn_const.prodMk
      (hf.comp continuousOn_snd fun _ (hp : _ ∈ Set.Ici (0 : ℝ) ×ˢ X) ↦ hp.2))
  exact h1.comp h2 fun _ (hp : _ ∈ Set.Ici (0 : ℝ) ×ˢ X) ↦ ⟨⟨hp.1, trivial⟩, trivial⟩

/-- Test functions `φ ∈ C_c¹([0, ∞) × ℝⁿ)` that are `C¹` on `[0, ∞) × ℝⁿ` and vanish outside
a bounded time-state box. -/
def IsCompactC1Test {n : ℕ} (φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ 1 φ (Set.Ici (0 : ℝ) ×ˢ Set.univ) ∧
    ∃ R : ℝ, ∀ t ≥ 0, ∀ x : EuclideanSpace ℝ (Fin n), (R ≤ t ∨ R ≤ ‖x‖) → φ (t, x) = 0

theorem isCompactC1Test_def {n : ℕ} (φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) :
    IsCompactC1Test φ =
      (ContDiffOn ℝ 1 φ (Set.Ici (0 : ℝ) ×ˢ Set.univ) ∧
        ∃ R : ℝ, ∀ t ≥ 0, ∀ x : EuclideanSpace ℝ (Fin n),
          (R ≤ t ∨ R ≤ ‖x‖) → φ (t, x) = 0) := by rfl

@[simp, grind =]
theorem isCompactC1Test_iff {n : ℕ} {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} :
    IsCompactC1Test φ ↔
      ContDiffOn ℝ 1 φ (Set.Ici (0 : ℝ) ×ˢ Set.univ) ∧
        ∃ R : ℝ, ∀ t ≥ 0, ∀ x : EuclideanSpace ℝ (Fin n),
          (R ≤ t ∨ R ≤ ‖x‖) → φ (t, x) = 0 := by rfl

/-- Weak standard Liouville equation on `[0, ∞) × X` with initial measure supported on
`{0} × X₀` and time-distributed terminal measure supported on `[0, ∞) × X`. -/
def IsLiouvilleSolution {n : ℕ} (X X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (μ₀ μ μT : MeasureTheory.Measure (ℝ × EuclideanSpace ℝ (Fin n))) : Prop :=
  IsRadonSupported ({(0 : ℝ)} ×ˢ X₀) μ₀ ∧
    IsRadonSupported (Set.Ici (0 : ℝ) ×ˢ X) μ ∧
    IsRadonSupported (Set.Ici (0 : ℝ) ×ˢ X) μT ∧
    ∀ φ, IsCompactC1Test φ →
      (∫ p, liouvilleOp f φ p ∂μ) + (∫ p, φ p ∂μ₀) - (∫ p, φ p ∂μT) = 0

theorem isLiouvilleSolution_def {n : ℕ} (X X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (μ₀ μ μT : MeasureTheory.Measure (ℝ × EuclideanSpace ℝ (Fin n))) :
    IsLiouvilleSolution X X₀ f μ₀ μ μT =
      (IsRadonSupported ({(0 : ℝ)} ×ˢ X₀) μ₀ ∧
        IsRadonSupported (Set.Ici (0 : ℝ) ×ˢ X) μ ∧
        IsRadonSupported (Set.Ici (0 : ℝ) ×ˢ X) μT ∧
        ∀ φ, IsCompactC1Test φ →
          (∫ p, liouvilleOp f φ p ∂μ) + (∫ p, φ p ∂μ₀) - (∫ p, φ p ∂μT) = 0) := by rfl

@[simp, grind =]
theorem isLiouvilleSolution_iff {n : ℕ} {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ₀ μ μT : MeasureTheory.Measure (ℝ × EuclideanSpace ℝ (Fin n))} :
    IsLiouvilleSolution X X₀ f μ₀ μ μT ↔
      IsRadonSupported ({(0 : ℝ)} ×ˢ X₀) μ₀ ∧
        IsRadonSupported (Set.Ici (0 : ℝ) ×ˢ X) μ ∧
        IsRadonSupported (Set.Ici (0 : ℝ) ×ˢ X) μT ∧
        ∀ φ, IsCompactC1Test φ →
          (∫ p, liouvilleOp f φ p ∂μ) + (∫ p, φ p ∂μ₀) - (∫ p, φ p ∂μT) = 0 := by rfl

/-- Compactly supported `C¹` test functions are integrable against any Radon measure supported
on `[0, ∞) × ℝⁿ`. -/
theorem IsCompactC1Test.integrable {n : ℕ} {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))} (hμ : IsRadonSupported Ω μ)
    (hsub : Ω ⊆ Set.Ici (0 : ℝ) ×ˢ Set.univ)
    {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsCompactC1Test φ) :
    Integrable φ μ := by
  have := hμ.1
  rcases hφ.2 with ⟨R, hR⟩
  let R' : ℝ := max R 0
  let K : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Set.Icc 0 R' ×ˢ Metric.closedBall 0 R'
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 R')
  have hK_sub : K ⊆ Set.Ici (0 : ℝ) ×ˢ Set.univ := fun p hp ↦ ⟨hp.1.1, trivial⟩
  have hK_int : IntegrableOn φ K μ := (hφ.1.continuousOn.mono hK_sub).integrableOn_compact hK_comp
  rw [← integrable_indicator_iff hK_comp.isClosed.measurableSet] at hK_int
  refine hK_int.congr ?_
  filter_upwards [(hμ.mono hsub).ae_mem] with p hp
  by_cases hpK : p ∈ K
  · simp [hpK]
  · simp only [hpK, not_false_eq_true, indicator_of_notMem]
    have hnot : R ≤ p.1 ∨ R ≤ ‖p.2‖ := by
      by_contra! hlt
      refine hpK ⟨⟨hp.1, hlt.1.le.trans (le_max_left R 0)⟩, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hlt.2.le.trans (le_max_left R 0)
    exact (hR p.1 hp.1 p.2 hnot).symm

/-- For closed `X` and continuous `f` on `X`, `liouvilleOp f φ` is integrable against any
Radon measure supported on `[0, ∞) × X` whenever `IsCompactC1Test φ`. -/
theorem IsCompactC1Test.integrable_liouvilleOp {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContinuousOn f X)
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (hμ : IsRadonSupported (Set.Ici (0 : ℝ) ×ˢ X) μ)
    {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsCompactC1Test φ) :
    Integrable (liouvilleOp f φ) μ := by
  have := hμ.1
  rcases hφ.2 with ⟨R, hR⟩
  let R' : ℝ := max R 0 + 1
  let K : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Set.Icc 0 R' ×ˢ (Metric.closedBall 0 R' ∩ X)
  have hK_comp : IsCompact K := isCompact_Icc.prod ((isCompact_closedBall 0 R').inter_right hX)
  have hK_sub : K ⊆ Set.Ici (0 : ℝ) ×ˢ X := fun _ hp ↦ ⟨hp.1.1, hp.2.2⟩
  have hK_int : IntegrableOn (liouvilleOp f φ) K μ :=
    ((continuousOn_liouvilleOp hf hφ.1).mono hK_sub).integrableOn_compact hK_comp
  rw [← integrable_indicator_iff hK_comp.isClosed.measurableSet] at hK_int
  refine hK_int.congr ?_
  filter_upwards [hμ.ae_mem] with p hp
  by_cases hpK : p ∈ K
  · simp [hpK]
  · simp only [hpK, not_false_eq_true, indicator_of_notMem]
    have hout : R' < p.1 ∨ R' < ‖p.2‖ := by
      by_contra! hle
      refine hpK ⟨⟨hp.1, hle.1⟩, ⟨?_, hp.2⟩⟩
      rw [Metric.mem_closedBall, dist_zero_right]; exact hle.2
    let U : Set (ℝ × EuclideanSpace ℝ (Fin n)) := {q | max R 0 < q.1 ∨ max R 0 < ‖q.2‖}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const continuous_fst).union
        (isOpen_lt continuous_const continuous_snd.norm)
    have hpU : p ∈ U := by
      rcases hout with h1 | h2
      · exact Or.inl (by dsimp [R'] at h1; linarith)
      · exact Or.inr (by dsimp [R'] at h2; linarith)
    have hzero_q : ∀ q ∈ U, 0 ≤ q.1 → φ q = 0 := fun q hqU hq0 ↦ by
      rcases hqU with h1 | h2
      · exact hR q.1 hq0 q.2 (Or.inl ((le_max_left R 0).trans h1.le))
      · exact hR q.1 hq0 q.2 (Or.inr ((le_max_left R 0).trans h2.le))
    have heq : φ =ᶠ[𝓝[Set.Ici (0 : ℝ) ×ˢ Set.univ] p] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hpU), self_mem_nhdsWithin]
        with q hqU hqS using hzero_q q hqU hqS.1
    have hf0 := ((hasFDerivWithinAt_const (0 : ℝ) p _).congr_of_eventuallyEq heq
      (hzero_q p hpU hp.1)).fderivWithin (uniqueDiffOn_Ici_prod_univ n p ⟨hp.1, trivial⟩)
    simp [liouvilleOp_def, hf0]

/-- For positive stopping time `0 < τ`, `timeInterval τ` has unique differentials. -/
theorem uniqueDiffOn_timeInterval_of_pos {τ : ℝ≥0∞} (hτ : 0 < τ) :
    UniqueDiffOn ℝ (timeInterval τ) := by
  by_cases htop : τ = ⊤
  · rw [htop, timeInterval_top]; exact uniqueDiffOn_Ici 0
  · rw [timeInterval_of_ne_top htop]; exact uniqueDiffOn_Icc (ENNReal.toReal_pos hτ.ne' htop)

/-- For `0 < τ` and `C¹` test function `φ`, `t ↦ liouvilleOp f φ (t, γ t)` is continuous on
`timeInterval τ` along any admissible trajectory `γ`. -/
theorem continuousOn_liouvilleOp_along_admissible {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {τ : ℝ≥0∞}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : IsAdmissibleTrajectory X X₀ f τ γ)
    (hτ : 0 < τ) {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Set.Ici (0 : ℝ) ×ˢ Set.univ)) :
    ContinuousOn (fun t ↦ liouvilleOp f φ (t, γ t)) (timeInterval τ) := by
  have hu := uniqueDiffOn_timeInterval_of_pos hτ
  have hfγ : ContinuousOn (fun t ↦ f (γ t)) (timeInterval τ) :=
    (hγ.contDiffOn.continuousOn_derivWithin hu le_rfl).congr fun t ht ↦
      ((hγ.hasDerivWithinAt ht).derivWithin (hu t ht)).symm
  exact (hφ.continuousOn_fderivWithin_apply (uniqueDiffOn_Ici_prod_univ n) le_rfl).comp
    ((continuousOn_id.prodMk hγ.continuousOn).prodMk (continuousOn_const.prodMk hfγ))
    fun _ ht ↦ ⟨⟨nonneg_of_mem_timeInterval ht, trivial⟩, trivial⟩

/-- Extending a function continuous on a measurable set `s` by zero outside `s` yields a
Borel-measurable function. -/
theorem measurable_indicator_of_continuousOn {α : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {s : Set α} (hs : MeasurableSet s) {ψ : α → ℝ} (hψ : ContinuousOn ψ s) :
    Measurable (s.indicator ψ) := by
  classical
  have hcont : Continuous (s.domRestrict ψ) := continuousOn_iff_continuous_domRestrict.mp hψ
  refine measurable_of_Ioi fun a ↦ ?_
  rcases isOpen_induced_iff.mp (isOpen_Ioi.preimage hcont) with ⟨U, hU_open, hU_eq⟩
  have hset : s.indicator ψ ⁻¹' Set.Ioi a = if a < 0 then sᶜ ∪ (s ∩ U) else s ∩ U := by
    ext x
    by_cases hx : x ∈ s
    · have hxU : x ∈ U ↔ a < ψ x := by
        simpa [Set.domRestrict_apply] using congrArg (⟨x, hx⟩ ∈ ·) hU_eq
      by_cases ha : a < 0 <;> simp [hx, ha, hxU]
    · by_cases ha : a < 0 <;> simp [hx, ha]
  rw [hset]
  split_ifs
  · exact hs.compl.union (hs.inter hU_open.measurableSet)
  · exact hs.inter hU_open.measurableSet

/-- A function continuous on a measurable set `s` with `μ sᶜ = 0` is `μ`-a.e. strongly
measurable. -/
theorem aestronglyMeasurable_of_continuousOn_support {α : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {s : Set α} (hs : MeasurableSet s) {μ : Measure α} (hμ : μ sᶜ = 0)
    {φ : α → ℝ} (hφ : ContinuousOn φ s) : AEStronglyMeasurable φ μ := by
  refine (measurable_indicator_of_continuousOn hs hφ).aestronglyMeasurable.congr ?_
  filter_upwards [ae_iff.mpr hμ] with x hx using by simp [hx]

/-- If `t ↦ ψ (t, γ t)` is continuous on `timeInterval τ`, then `ψ` is a.e. strongly
measurable with respect to `trajOccupationMeasure τ γ`. -/
theorem aestronglyMeasurable_along_trajOccupationMeasure {n : ℕ} {τ : ℝ≥0∞}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : ContinuousOn γ (timeInterval τ))
    {ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContinuousOn (fun t ↦ ψ (t, γ t)) (timeInterval τ)) :
    AEStronglyMeasurable ψ (trajOccupationMeasure τ γ) := by
  have hg := measurable_indicator_of_continuousOn (measurableSet_timeInterval τ) hψ
  refine (hg.comp measurable_fst).aestronglyMeasurable.congr ?_
  filter_upwards [ae_iff.mpr (trajOccupationMeasure_compl_graph_eq_zero hγ)] with p hp
  rcases hp with ⟨t, ht, rfl⟩
  simp [ht]

/-- Single-trajectory soundness for the standard weak Liouville equation. -/
theorem isLiouvilleSolution_of_admissible {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : ℝ≥0∞} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : IsAdmissibleTrajectory X X₀ f τ γ) :
    IsLiouvilleSolution X X₀ f (trajInitialMeasure (γ 0))
      (trajOccupationMeasure τ γ) (trajTerminalMeasure τ γ) := by
  refine ⟨isRadonSupported_trajInitialMeasure hγ.init_mem,
    isRadonSupported_trajOccupationMeasure hγ.continuousOn
      (fun t ht ↦ hγ.mem_state (activeTimeSet_subset_timeInterval τ ht)),
    isRadonSupported_trajTerminalMeasure (fun hτ ↦ hγ.mem_state (by
      rw [timeInterval_of_ne_top hτ]; exact ⟨ENNReal.toReal_nonneg, le_rfl⟩)),
    fun φ hφ ↦ ?_⟩
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0∞) ≤ τ) with rfl | hτ_pos
  · simp
  · have hcont_op := continuousOn_liouvilleOp_along_admissible hγ hτ_pos hφ.1
    have haesm := aestronglyMeasurable_along_trajOccupationMeasure hγ.continuousOn hcont_op
    rw [integral_trajOccupationMeasure
      (hγ.continuousOn.mono (activeTimeSet_subset_timeInterval τ)) haesm,
      integral_trajInitialMeasure]
    let F : ℝ → ℝ := fun t ↦ φ (t, γ t)
    let F' : ℝ → ℝ := fun t ↦ liouvilleOp f φ (t, γ t)
    have hF_cont : ContinuousOn F (timeInterval τ) :=
      hφ.1.continuousOn.comp (continuousOn_id.prodMk hγ.continuousOn)
        fun _ ht ↦ ⟨nonneg_of_mem_timeInterval ht, trivial⟩
    by_cases htop : τ = ⊤
    · subst htop
      rw [integral_trajTerminalMeasure_top, activeTimeSet_top, integral_Ici_eq_integral_Ioi]
      rcases hφ.2 with ⟨R, hR⟩
      let R₁ : ℝ := max R 1
      have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
      have hF_zero : ∀ t ≥ R₁, F t = 0 := fun t ht ↦
        hR t (hR₁_pos.le.trans ht) (γ t) (Or.inl ((le_max_left R 1).trans ht))
      have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt F (F' t) t := fun t ht ↦
        (hasDerivWithinAt_comp_admissible hγ hφ.1 (le_of_lt ht)).hasDerivAt (Ici_mem_nhds ht)
      have hF'_zero : ∀ t > R₁, F' t = 0 := fun t ht ↦
        (hderiv t (Set.mem_Ioi.mpr (hR₁_pos.trans ht))).unique
          ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (by
            filter_upwards [Ioi_mem_nhds ht] with s hs using hF_zero s hs.le))
      have hF'_int : IntegrableOn F' (Set.Ioi 0) := by
        rw [(Set.Ioc_union_Ioi_eq_Ioi hR₁_pos.le).symm]
        exact IntegrableOn.union
          (((hcont_op.mono (by simp [Set.Icc_subset_Ici_self])).integrableOn_Icc).mono_set
            Set.Ioc_subset_Icc_self)
          ((integrableOn_zero (s := Set.Ioi R₁) (μ := volume)).congr_fun
            (fun t ht ↦ (hF'_zero t ht).symm) measurableSet_Ioi)
      have hF_tendsto : Tendsto F atTop (𝓝 0) := tendsto_const_nhds.congr' (by
        filter_upwards [Ici_mem_atTop R₁] with t ht using (hF_zero t ht).symm)
      have hint_eq := integral_Ioi_of_hasDerivAt_of_tendsto
        (hF_cont 0 (by simp)) hderiv hF'_int hF_tendsto
      change (∫ t in Set.Ioi 0, F' t) + F 0 - 0 = 0
      linarith
    · rw [integral_trajTerminalMeasure_of_ne_top htop, activeTimeSet_of_ne_top htop]
      have hT_pos : 0 < τ.toReal := ENNReal.toReal_pos hτ_pos.ne' htop
      rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT_pos.le]
      have hderiv : ∀ t ∈ Set.Ioo 0 τ.toReal, HasDerivAt F (F' t) t := fun t ht ↦
        (hasDerivWithinAt_comp_admissible hγ hφ.1 (by
          rw [timeInterval_of_ne_top htop]; exact ⟨ht.1.le, ht.2.le⟩)).hasDerivAt
          (by rw [timeInterval_of_ne_top htop]; exact Icc_mem_nhds ht.1 ht.2)
      rw [timeInterval_of_ne_top htop] at hcont_op hF_cont
      have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        hT_pos.le hF_cont hderiv (hcont_op.intervalIntegrable_of_Icc hT_pos.le)
      change (∫ t in (0 : ℝ)..τ.toReal, F' t) + F 0 - F τ.toReal = 0
      linarith

end Papers.arxiv_2609_30821
