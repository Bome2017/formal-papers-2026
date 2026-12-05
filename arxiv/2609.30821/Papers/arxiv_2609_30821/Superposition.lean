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

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Sub
public import Papers.arxiv_2609_30821.SuperpositionFlow

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Infinite-Horizon Superposition Principle for the Weak Liouville Equation

This module proves the infinite-horizon Superposition Principle (`superposition_principle`) and
finite-stopping characterization (`backwardFlow_pushforward_eq_iff_mass_eq`,
`superposition_stoppedTime_eq_top_zero_iff`) from Section 4.1 and Appendix A of Sehnalová and
Korda, *Bounding extreme events in dynamical systems over an infinite time horizon*
(`arXiv:2609.30821v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_30821.superpositionOccupationMeasure`: superposition occupation measure
  `μ_η` on `[0, ∞) × ℝⁿ` induced by a measure `η` on `StoppedCurveSpace n`, together with
  Radon support (`isRadonSupported_superpositionOccupationMeasure_univ`) and Fubini–Tonelli
  disintegration (`lintegral_superpositionOccupationMeasure`,
  `integral_superpositionOccupationMeasure_of_integrable`).
- `Papers.arxiv_2609_30821.toFiniteStoppedCurve`,
  `Papers.arxiv_2609_30821.toInfiniteStoppedCurve`: continuous, measurable stopped-curve flow
  constructors on `StoppedCurveSpace n` from global ODE solutions of a Lipschitz vector field.
- `Papers.arxiv_2609_30821.superposition_principle`: existence of a Borel probability measure `η`
  on `StoppedCurveSpace n` concentrated on admissible trajectories of `x' = f(x)` on `X` from
  `X₀` representing any solution `(μ₀, μ, μ_T)` of the standard weak Liouville equation.
- `Papers.arxiv_2609_30821.backwardFlow_pushforward_eq_iff_mass_eq`,
  `Papers.arxiv_2609_30821.superposition_stoppedTime_eq_top_zero_iff`: finite-stopping
  characterization when `μ_T` has the same total mass as `μ₀`.

## Source correspondence

- Section 4.1, Theorem 1 (`\label{thm:superposition}`, `main_submitted.tex`, lines 651–699):
  `superpositionOccupationMeasure`, `superposition_principle`.
- Appendix A (`main_submitted.tex`, lines 1800–1970): `toFiniteStoppedCurve`,
  `toInfiniteStoppedCurve`, `superposition_principle`.
- Appendix A, Remark 5 (`main_submitted.tex`, lines 1973–1986):
  `backwardFlow_pushforward_eq_iff_mass_eq`, `superposition_stoppedTime_eq_top_zero_iff`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2609_30821

/-! ### Part 1: Superposition Occupation Measure and Disintegration -/

/-- Membership in the half-open active time set `activeTimeSet τ` expressed via `ENNReal.ofReal`. -/
theorem mem_activeTimeSet_iff (τ : ℝ≥0∞) (t : ℝ) :
    t ∈ activeTimeSet τ ↔ 0 ≤ t ∧ ENNReal.ofReal t < τ := by
  by_cases hτ : τ = ⊤
  · simp [hτ, ENNReal.ofReal_lt_top]
  · rw [activeTimeSet_of_ne_top hτ, Set.mem_Ico]
    exact ⟨fun ⟨ht0, htτ⟩ ↦ ⟨ht0, (ENNReal.ofReal_lt_iff_lt_toReal ht0 hτ).mpr htτ⟩,
      fun ⟨ht0, htτ⟩ ↦ ⟨ht0, (ENNReal.ofReal_lt_iff_lt_toReal ht0 hτ).mp htτ⟩⟩

/-- The active time-curve pair set `{(ω, t) | t ∈ activeTimeSet (stoppedTime ω)}` is Borel
measurable in `StoppedCurveSpace n × ℝ`. -/
theorem measurableSet_activeTimePair (n : ℕ) :
    MeasurableSet {q : StoppedCurveSpace n × ℝ | q.2 ∈ activeTimeSet (stoppedTime q.1)} := by
  have heq : {q : StoppedCurveSpace n × ℝ | q.2 ∈ activeTimeSet (stoppedTime q.1)} =
      {q | 0 ≤ q.2} ∩ {q | ENNReal.ofReal q.2 < stoppedTime q.1} := by
    ext q; simp [mem_activeTimeSet_iff]
  rw [heq]
  exact (measurableSet_le measurable_const measurable_snd).inter
    (isOpen_lt (ENNReal.continuous_ofReal.comp continuous_snd)
      (continuous_stoppedTime.comp continuous_fst)).measurableSet

/-- Joint evaluation map `(ω, t) ↦ (t, stoppedCurve ω t)` is continuous on
`StoppedCurveSpace n × ℝ`. -/
private theorem continuous_superpositionEval (n : ℕ) :
    Continuous (fun q : StoppedCurveSpace n × ℝ ↦ (q.2, stoppedCurve q.1 q.2)) :=
  continuous_snd.prodMk continuous_uncurry_stoppedCurve

/-- Superposition occupation measure on `ℝ × ℝⁿ` induced by a measure `η` on `StoppedCurveSpace n`,
obtained by pushing forward `(η × volume)` restricted to `t ∈ activeTimeSet (stoppedTime ω)` along
`(ω, t) ↦ (t, stoppedCurve ω t)`. -/
noncomputable def superpositionOccupationMeasure {n : ℕ}
    (η : Measure (StoppedCurveSpace n)) :
    Measure (ℝ × EuclideanSpace ℝ (Fin n)) :=
  ((η.prod volume).restrict
    {q : StoppedCurveSpace n × ℝ | q.2 ∈ activeTimeSet (stoppedTime q.1)}).map
    (fun q ↦ (q.2, stoppedCurve q.1 q.2))

theorem superpositionOccupationMeasure_def {n : ℕ} (η : Measure (StoppedCurveSpace n)) :
    superpositionOccupationMeasure η =
      ((η.prod volume).restrict
        {q : StoppedCurveSpace n × ℝ | q.2 ∈ activeTimeSet (stoppedTime q.1)}).map
        (fun q ↦ (q.2, stoppedCurve q.1 q.2)) := by rfl

/-- Fiberwise indicator rewrite along the active time set of a stopped curve. -/
private lemma indicator_activeTimePair_apply {n : ℕ} {α : Type*} [Zero α]
    (f : ℝ × EuclideanSpace ℝ (Fin n) → α) (ω : StoppedCurveSpace n) :
    (fun t : ℝ ↦
      ({q : StoppedCurveSpace n × ℝ | q.2 ∈ activeTimeSet (stoppedTime q.1)}).indicator
        (fun q ↦ f (q.2, stoppedCurve q.1 q.2)) (ω, t)) =
      (activeTimeSet (stoppedTime ω)).indicator (fun t ↦ f (t, stoppedCurve ω t)) := by
  ext t
  by_cases ht : t ∈ activeTimeSet (stoppedTime ω)
  · simp [ht]
  · simp [ht]

/-- For any finite measure `η` on `StoppedCurveSpace n`, `superpositionOccupationMeasure η` is a
positive Radon measure supported on `[0, ∞) × ℝⁿ`. -/
theorem isRadonSupported_superpositionOccupationMeasure_univ {n : ℕ}
    (η : Measure (StoppedCurveSpace n)) [IsFiniteMeasure η] :
    IsRadonSupported (Set.Ici (0 : ℝ) ×ˢ Set.univ) (superpositionOccupationMeasure η) := by
  have hg_meas : Measurable (fun q : StoppedCurveSpace n × ℝ ↦ (q.2, stoppedCurve q.1 q.2)) :=
    (continuous_superpositionEval n).measurable
  have hA_meas := measurableSet_activeTimePair n
  rw [isRadonSupported_iff]
  refine ⟨⟨fun p ↦ ⟨Set.Iio (p.1 + 1) ×ˢ Set.univ,
    (isOpen_Iio.prod isOpen_univ).mem_nhds ⟨lt_add_one p.1, trivial⟩, ?_⟩⟩, ?_⟩
  · rw [superpositionOccupationMeasure_def,
      Measure.map_apply hg_meas (isOpen_Iio.prod isOpen_univ).measurableSet,
      Measure.restrict_apply' hA_meas]
    have hsub : (fun q : StoppedCurveSpace n × ℝ ↦ (q.2, stoppedCurve q.1 q.2)) ⁻¹'
          (Set.Iio (p.1 + 1) ×ˢ Set.univ) ∩
          {q : StoppedCurveSpace n × ℝ | q.2 ∈ activeTimeSet (stoppedTime q.1)} ⊆
        Set.univ ×ˢ Set.Ico (0 : ℝ) (p.1 + 1) := by
      rintro ⟨ω, t⟩ ⟨⟨ht1, _⟩, htA⟩
      exact ⟨trivial, nonneg_of_mem_activeTimeSet htA, ht1⟩
    refine (measure_mono hsub).trans_lt ?_
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (measure_lt_top η Set.univ) (by simp)
  · have hS_meas : MeasurableSet (Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) :=
      measurableSet_Ici.prod MeasurableSet.univ
    rw [superpositionOccupationMeasure_def, Measure.map_apply hg_meas hS_meas.compl,
      Measure.restrict_apply' hA_meas]
    have hempty : (fun q : StoppedCurveSpace n × ℝ ↦ (q.2, stoppedCurve q.1 q.2)) ⁻¹'
          (Set.Ici (0 : ℝ) ×ˢ Set.univ)ᶜ ∩
          {q : StoppedCurveSpace n × ℝ | q.2 ∈ activeTimeSet (stoppedTime q.1)} = ∅ := by
      ext ⟨ω, t⟩
      simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_prod, mem_Ici, mem_univ,
        and_true, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro ht1 htA
      exact ht1 (nonneg_of_mem_activeTimeSet htA)
    rw [hempty, measure_empty]

/-- Tonelli disintegration of the Lebesgue integral against `superpositionOccupationMeasure η`. -/
theorem lintegral_superpositionOccupationMeasure {n : ℕ}
    (η : Measure (StoppedCurveSpace n)) {h : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ p, h p ∂(superpositionOccupationMeasure η) =
      ∫⁻ ω, (∫⁻ t in activeTimeSet (stoppedTime ω), h (t, stoppedCurve ω t)) ∂η := by
  have hg_meas : Measurable (fun q : StoppedCurveSpace n × ℝ ↦ (q.2, stoppedCurve q.1 q.2)) :=
    (continuous_superpositionEval n).measurable
  have hA_meas := measurableSet_activeTimePair n
  have hcomp_meas : Measurable (fun q : StoppedCurveSpace n × ℝ ↦ h (q.2, stoppedCurve q.1 q.2)) :=
    hh.comp hg_meas
  rw [superpositionOccupationMeasure_def, lintegral_map hh hg_meas,
    ← lintegral_indicator hA_meas, lintegral_prod _ (hcomp_meas.indicator hA_meas).aemeasurable]
  refine lintegral_congr fun ω ↦ ?_
  rw [indicator_activeTimePair_apply h ω, lintegral_indicator (measurableSet_activeTimeSet _)]

/-- Fubini disintegration of the Bochner integral against `superpositionOccupationMeasure η` for
any `superpositionOccupationMeasure η`-integrable function `h`. -/
theorem integral_superpositionOccupationMeasure_of_integrable {n : ℕ}
    {η : Measure (StoppedCurveSpace n)} [SFinite η]
    {h : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_int : Integrable h (superpositionOccupationMeasure η)) :
    ∫ p, h p ∂(superpositionOccupationMeasure η) =
      ∫ ω, (∫ t in activeTimeSet (stoppedTime ω), h (t, stoppedCurve ω t)) ∂η := by
  have hg_meas : Measurable (fun q : StoppedCurveSpace n × ℝ ↦ (q.2, stoppedCurve q.1 q.2)) :=
    (continuous_superpositionEval n).measurable
  have hA_meas := measurableSet_activeTimePair n
  have hh_int_res : Integrable (fun q : StoppedCurveSpace n × ℝ ↦ h (q.2, stoppedCurve q.1 q.2))
      ((η.prod volume).restrict
        {q : StoppedCurveSpace n × ℝ | q.2 ∈ activeTimeSet (stoppedTime q.1)}) :=
    (integrable_map_measure hh_int.aestronglyMeasurable hg_meas.aemeasurable).mp hh_int
  have hh_int_ind : Integrable
      (({q : StoppedCurveSpace n × ℝ | q.2 ∈ activeTimeSet (stoppedTime q.1)}).indicator
        (fun q ↦ h (q.2, stoppedCurve q.1 q.2))) (η.prod volume) :=
    (integrable_indicator_iff hA_meas).mpr hh_int_res
  rw [superpositionOccupationMeasure_def,
    integral_map hg_meas.aemeasurable hh_int.aestronglyMeasurable,
    ← integral_indicator hA_meas, integral_prod _ hh_int_ind]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [indicator_activeTimePair_apply h ω, integral_indicator (measurableSet_activeTimeSet _)]

/-! ### Part 2: Flow Stopped-Curve Constructors -/

/-- Any global solution of an autonomous globally Lipschitz vector field is `C¹` on `ℝ`. -/
theorem contDiff_one_globalSolution {n : ℕ} {K : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv : LipschitzWith K v) (x : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 1 (ODE.globalSolution v hv x) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (ODE.hasDerivAt_globalSolution v hv x t).differentiableAt, ?_⟩
  have hderiv : deriv (ODE.globalSolution v hv x) = fun t ↦ v (ODE.globalSolution v hv x t) :=
    funext fun t ↦ (ODE.hasDerivAt_globalSolution v hv x t).deriv
  rw [hderiv]
  exact hv.continuous.comp (ODE.continuous_globalSolution_apply v hv x)

theorem isStoppedCurve_finiteFlow {n : ℕ} {K : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hv : LipschitzWith K v)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    IsStoppedCurve
      (ENNReal.ofReal p.1,
        (⟨fun s : Set.Ici (0 : ℝ) ↦
          ODE.globalSolution v hv p.2 (min (s : ℝ) (max p.1 0) - max p.1 0),
          (ODE.continuous_globalSolution_apply v hv p.2).comp
            ((continuous_subtype_val.min continuous_const).sub continuous_const)⟩ :
          C(Set.Ici (0 : ℝ), EuclideanSpace ℝ (Fin n)))) := by
  have htoReal : (ENNReal.ofReal p.1).toReal = max p.1 0 := ENNReal.toReal_ofReal'
  have hif : (if (ENNReal.ofReal p.1,
      (⟨fun s : Set.Ici (0 : ℝ) ↦
        ODE.globalSolution v hv p.2 (min (s : ℝ) (max p.1 0) - max p.1 0),
        (ODE.continuous_globalSolution_apply v hv p.2).comp
          ((continuous_subtype_val.min continuous_const).sub continuous_const)⟩ :
        C(Set.Ici (0 : ℝ), EuclideanSpace ℝ (Fin n)))).1 = ⊤ then
      ContDiffOn ℝ 1 (fun t : ℝ ↦
        ODE.globalSolution v hv p.2 (min (max t 0) (max p.1 0) - max p.1 0)) (Set.Ici 0)
    else
      ContDiffOn ℝ 1 (fun t : ℝ ↦
        ODE.globalSolution v hv p.2 (min (max t 0) (max p.1 0) - max p.1 0))
        (Set.Icc 0 (ENNReal.ofReal p.1).toReal) ∧
        ∀ t : ℝ, (ENNReal.ofReal p.1).toReal ≤ t →
          ODE.globalSolution v hv p.2 (min (max t 0) (max p.1 0) - max p.1 0) =
            ODE.globalSolution v hv p.2
              (min (ENNReal.ofReal p.1).toReal (max p.1 0) - max p.1 0)) := by
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ENNReal.ofReal_ne_top)]
    refine ⟨?_, fun t ht ↦ ?_⟩
    · have hc1 : ContDiff ℝ 1 (fun t : ℝ ↦ ODE.globalSolution v hv p.2 (t - max p.1 0)) :=
        (contDiff_one_globalSolution hv p.2).comp (contDiff_id.sub contDiff_const)
      refine hc1.contDiffOn.congr fun t ht ↦ ?_
      rw [htoReal] at ht
      simp [max_eq_left ht.1, min_eq_left ht.2]
    · have ht' : max p.1 0 ≤ t := by simpa [htoReal] using ht
      have ht0 : 0 ≤ t := (le_max_right p.1 0).trans ht'
      simp [htoReal, max_eq_left ht0, min_eq_right ht']
  simpa [isStoppedCurve_iff] using hif

/-- Finite-time stopped-curve constructor `(τ, x) ↦ (ENNReal.ofReal τ, s ↦ Φ_{min(s, τ⁺) - τ⁺}(x))`
from `ℝ × ℝⁿ` into `StoppedCurveSpace n`. -/
noncomputable def toFiniteStoppedCurve {n : ℕ} {K : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv : LipschitzWith K v) (p : ℝ × EuclideanSpace ℝ (Fin n)) : StoppedCurveSpace n :=
  ⟨(ENNReal.ofReal p.1,
    ⟨fun s : Set.Ici (0 : ℝ) ↦
      ODE.globalSolution v hv p.2 (min (s : ℝ) (max p.1 0) - max p.1 0),
      (ODE.continuous_globalSolution_apply v hv p.2).comp
        ((continuous_subtype_val.min continuous_const).sub continuous_const)⟩),
    isStoppedCurve_finiteFlow hv p⟩

theorem toFiniteStoppedCurve_def {n : ℕ} {K : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv : LipschitzWith K v) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    toFiniteStoppedCurve hv p =
      ⟨(ENNReal.ofReal p.1,
        ⟨fun s : Set.Ici (0 : ℝ) ↦
          ODE.globalSolution v hv p.2 (min (s : ℝ) (max p.1 0) - max p.1 0),
          (ODE.continuous_globalSolution_apply v hv p.2).comp
            ((continuous_subtype_val.min continuous_const).sub continuous_const)⟩),
        isStoppedCurve_finiteFlow hv p⟩ := by rfl

@[simp] theorem stoppedTime_toFiniteStoppedCurve {n : ℕ} {K : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv : LipschitzWith K v) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    stoppedTime (toFiniteStoppedCurve hv p) = ENNReal.ofReal p.1 := by
  simp [toFiniteStoppedCurve_def]

@[simp] theorem stoppedCurve_toFiniteStoppedCurve {n : ℕ} {K : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv : LipschitzWith K v) (p : ℝ × EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    stoppedCurve (toFiniteStoppedCurve hv p) t =
      ODE.globalSolution v hv p.2 (min (max t 0) (max p.1 0) - max p.1 0) := by
  simp [toFiniteStoppedCurve_def]

theorem continuous_toFiniteStoppedCurve {n : ℕ} {K : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hv : LipschitzWith K v) :
    Continuous (toFiniteStoppedCurve hv) := by
  refine Continuous.subtype_mk
    (Continuous.prodMk (ENNReal.continuous_ofReal.comp continuous_fst) ?_) _
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hmap : Continuous (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × Set.Ici (0 : ℝ) ↦
      (min (q.2 : ℝ) (max q.1.1 0) - max q.1.1 0, q.1.2)) :=
    ((continuous_subtype_val.comp continuous_snd).min
      ((continuous_fst.comp continuous_fst).max continuous_const) |>.sub
      ((continuous_fst.comp continuous_fst).max continuous_const)).prodMk
      (continuous_snd.comp continuous_fst)
  exact (ODE.continuous_globalSolution v hv).comp hmap

theorem measurable_toFiniteStoppedCurve {n : ℕ} {K : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hv : LipschitzWith K v) :
    Measurable (toFiniteStoppedCurve hv) :=
  (continuous_toFiniteStoppedCurve hv).measurable

theorem evalInit_toFiniteStoppedCurve_of_nonneg {n : ℕ} {K : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv : LipschitzWith K v) {p : ℝ × EuclideanSpace ℝ (Fin n)} (hp : 0 ≤ p.1) :
    evalInit (toFiniteStoppedCurve hv p) = ((0 : ℝ), ODE.globalSolution v hv p.2 (-p.1)) := by
  simp [evalInit_def, max_eq_left hp, min_eq_left hp]

theorem evalTerm_toFiniteStoppedCurve_of_nonneg {n : ℕ} {K : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv : LipschitzWith K v) {p : ℝ × EuclideanSpace ℝ (Fin n)} (hp : 0 ≤ p.1) :
    evalTerm (toFiniteStoppedCurve hv p) = p := by
  rcases p with ⟨τ, x⟩
  simp only [evalTerm_def, stoppedTime_toFiniteStoppedCurve, ENNReal.toReal_ofReal hp,
    stoppedCurve_toFiniteStoppedCurve, max_eq_left hp, min_self, sub_self,
    ODE.globalSolution_zero]

theorem isAdmissibleTrajectory_toFiniteStoppedCurve {n : ℕ} {K : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv : LipschitzWith K v) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    IsAdmissibleTrajectory Set.univ Set.univ v
      (stoppedTime (toFiniteStoppedCurve hv p)) (stoppedCurve (toFiniteStoppedCurve hv p)) := by
  rw [isAdmissibleTrajectory_iff]
  refine ⟨stoppedCurve_contDiffOn _, trivial, fun _ _ ↦ trivial, fun t ht ↦ ?_⟩
  by_cases hp : 0 ≤ p.1
  · have hI : timeInterval (stoppedTime (toFiniteStoppedCurve hv p)) = Set.Icc 0 p.1 := by
      simp [hp]
    have heq_on : Set.EqOn (stoppedCurve (toFiniteStoppedCurve hv p))
        (fun s : ℝ ↦ ODE.globalSolution v hv p.2 (s - p.1))
        (timeInterval (stoppedTime (toFiniteStoppedCurve hv p))) := by
      intro s hs
      rw [hI] at hs
      simp [max_eq_left hs.1, max_eq_left hp, min_eq_left hs.2]
    have hd_fun : HasDerivAt (fun s : ℝ ↦ ODE.globalSolution v hv p.2 (s - p.1))
        (v (ODE.globalSolution v hv p.2 (t - p.1))) t := by
      have hd1 := ODE.hasDerivAt_globalSolution v hv p.2 (t - p.1)
      have hd2 : HasDerivAt (fun s : ℝ ↦ s - p.1) (1 : ℝ) t := by
        simpa using (hasDerivAt_id t).sub_const p.1
      have hcomp := hd1.scomp t hd2
      change HasDerivAt (ODE.globalSolution v hv p.2 ∘ fun s ↦ s - p.1)
        (v (ODE.globalSolution v hv p.2 (t - p.1))) t
      simpa only [one_smul] using hcomp
    rw [heq_on ht]
    exact hd_fun.hasDerivWithinAt.congr heq_on (heq_on ht)
  · push Not at hp
    have h0 : stoppedTime (toFiniteStoppedCurve hv p) = 0 := by
      simp [ENNReal.ofReal_of_nonpos hp.le]
    rw [h0, timeInterval_zero] at ht ⊢
    rw [mem_singleton_iff.mp ht, hasDerivWithinAt_iff_tendsto_slope]
    simp

theorem isStoppedCurve_infiniteFlow {n : ℕ} {K : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hv : LipschitzWith K v)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    IsStoppedCurve
      ((⊤ : ℝ≥0∞),
        (⟨fun s : Set.Ici (0 : ℝ) ↦ ODE.globalSolution v hv p.2 (s : ℝ),
          (ODE.continuous_globalSolution_apply v hv p.2).comp continuous_subtype_val⟩ :
          C(Set.Ici (0 : ℝ), EuclideanSpace ℝ (Fin n)))) := by
  have hif : (if ((⊤ : ℝ≥0∞),
      (⟨fun s : Set.Ici (0 : ℝ) ↦ ODE.globalSolution v hv p.2 (s : ℝ),
        (ODE.continuous_globalSolution_apply v hv p.2).comp continuous_subtype_val⟩ :
        C(Set.Ici (0 : ℝ), EuclideanSpace ℝ (Fin n)))).1 = ⊤ then
      ContDiffOn ℝ 1 (fun t : ℝ ↦ ODE.globalSolution v hv p.2 (max t 0)) (Set.Ici 0)
    else
      ContDiffOn ℝ 1 (fun t : ℝ ↦ ODE.globalSolution v hv p.2 (max t 0))
        (Set.Icc 0 (⊤ : ℝ≥0∞).toReal) ∧
        ∀ t : ℝ, (⊤ : ℝ≥0∞).toReal ≤ t →
          ODE.globalSolution v hv p.2 (max t 0) =
            ODE.globalSolution v hv p.2 (⊤ : ℝ≥0∞).toReal) := by
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    exact (contDiff_one_globalSolution hv p.2).contDiffOn.congr fun t (ht : 0 ≤ t) ↦ by
      simp [max_eq_left ht]
  simpa [isStoppedCurve_iff] using hif

/-- Infinite-horizon stopped-curve constructor `(τ, x) ↦ (⊤, s ↦ Φ_s(x))` from `ℝ × ℝⁿ` into
`StoppedCurveSpace n`. -/
noncomputable def toInfiniteStoppedCurve {n : ℕ} {K : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv : LipschitzWith K v) (p : ℝ × EuclideanSpace ℝ (Fin n)) : StoppedCurveSpace n :=
  ⟨((⊤ : ℝ≥0∞),
    ⟨fun s : Set.Ici (0 : ℝ) ↦ ODE.globalSolution v hv p.2 (s : ℝ),
      (ODE.continuous_globalSolution_apply v hv p.2).comp continuous_subtype_val⟩),
    isStoppedCurve_infiniteFlow hv p⟩

theorem toInfiniteStoppedCurve_def {n : ℕ} {K : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv : LipschitzWith K v) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    toInfiniteStoppedCurve hv p =
      ⟨((⊤ : ℝ≥0∞),
        ⟨fun s : Set.Ici (0 : ℝ) ↦ ODE.globalSolution v hv p.2 (s : ℝ),
          (ODE.continuous_globalSolution_apply v hv p.2).comp continuous_subtype_val⟩),
        isStoppedCurve_infiniteFlow hv p⟩ := by rfl

@[simp] theorem stoppedTime_toInfiniteStoppedCurve {n : ℕ} {K : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv : LipschitzWith K v) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    stoppedTime (toInfiniteStoppedCurve hv p) = ⊤ := by
  simp [toInfiniteStoppedCurve_def]

@[simp] theorem stoppedCurve_toInfiniteStoppedCurve {n : ℕ} {K : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv : LipschitzWith K v) (p : ℝ × EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    stoppedCurve (toInfiniteStoppedCurve hv p) t = ODE.globalSolution v hv p.2 (max t 0) := by
  simp [toInfiniteStoppedCurve_def]

theorem continuous_toInfiniteStoppedCurve {n : ℕ} {K : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hv : LipschitzWith K v) :
    Continuous (toInfiniteStoppedCurve hv) := by
  refine Continuous.subtype_mk (Continuous.prodMk continuous_const ?_) _
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hmap : Continuous (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × Set.Ici (0 : ℝ) ↦
      ((q.2 : ℝ), q.1.2)) :=
    (continuous_subtype_val.comp continuous_snd).prodMk (continuous_snd.comp continuous_fst)
  exact (ODE.continuous_globalSolution v hv).comp hmap

theorem measurable_toInfiniteStoppedCurve {n : ℕ} {K : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hv : LipschitzWith K v) :
    Measurable (toInfiniteStoppedCurve hv) :=
  (continuous_toInfiniteStoppedCurve hv).measurable

@[simp] theorem evalInit_toInfiniteStoppedCurve {n : ℕ} {K : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv : LipschitzWith K v) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    evalInit (toInfiniteStoppedCurve hv p) = ((0 : ℝ), p.2) := by
  simp [evalInit_def]

theorem isAdmissibleTrajectory_toInfiniteStoppedCurve {n : ℕ} {K : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv : LipschitzWith K v) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    IsAdmissibleTrajectory Set.univ Set.univ v ⊤ (stoppedCurve (toInfiniteStoppedCurve hv p)) := by
  rw [isAdmissibleTrajectory_iff]
  have hcd : ContDiffOn ℝ 1 (stoppedCurve (toInfiniteStoppedCurve hv p)) (timeInterval ⊤) := by
    rw [← stoppedTime_toInfiniteStoppedCurve hv p]
    exact stoppedCurve_contDiffOn _
  refine ⟨hcd, trivial, fun _ _ ↦ trivial, fun t ht ↦ ?_⟩
  rw [timeInterval_top] at ht ⊢
  have heq : Set.EqOn (stoppedCurve (toInfiniteStoppedCurve hv p))
      (ODE.globalSolution v hv p.2) (Set.Ici 0) := fun s (hs : 0 ≤ s) ↦ by
    simp [max_eq_left hs]
  rw [heq ht]
  exact (ODE.hasDerivAt_globalSolution v hv p.2 t).hasDerivWithinAt.congr heq (heq ht)

/-! ### Part 3: Residual Measure, Ambient Superposition Measure, and Weak Liouville Equation -/

/-- The subset of `StoppedCurveSpace n` consisting of admissible trajectories of `x' = v(x)` on
`ℝⁿ` is Borel measurable. -/
private theorem measurableSet_admissibleStoppedCurve {n : ℕ} {K : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hv : LipschitzWith K v) :
    MeasurableSet {ω : StoppedCurveSpace n |
      IsAdmissibleTrajectory Set.univ Set.univ v (stoppedTime ω) (stoppedCurve ω)} := by
  let F : StoppedCurveSpace n → ℝ → EuclideanSpace ℝ (Fin n) :=
    fun ω t ↦ stoppedCurve ω t - stoppedCurve ω 0 - ∫ s in (0 : ℝ)..t, v (stoppedCurve ω s)
  let A_adm : Set (StoppedCurveSpace n) :=
    ⋂ (q : ℚ) (_ : (0 : ℝ) ≤ (q : ℝ)),
      {ω : StoppedCurveSpace n | ENNReal.ofReal (q : ℝ) < stoppedTime ω → F ω (q : ℝ) = 0}
  have hF_meas : ∀ q : ℚ, (0 : ℝ) ≤ (q : ℝ) → Measurable (fun ω ↦ F ω (q : ℝ)) := by
    intro q hq
    have hm1 : Measurable (fun ω : StoppedCurveSpace n ↦ stoppedCurve ω (q : ℝ)) :=
      (continuous_uncurry_stoppedCurve.comp (continuous_id.prodMk continuous_const)).measurable
    have hm0 : Measurable (fun ω : StoppedCurveSpace n ↦ stoppedCurve ω 0) :=
      (continuous_uncurry_stoppedCurve.comp (continuous_id.prodMk continuous_const)).measurable
    have hsm : StronglyMeasurable
        (fun p : StoppedCurveSpace n × ℝ ↦ v (stoppedCurve p.1 p.2)) :=
      (hv.continuous.comp continuous_uncurry_stoppedCurve).stronglyMeasurable
    have hint_sm : StronglyMeasurable
        (fun ω : StoppedCurveSpace n ↦ ∫ s in Set.Ioc (0 : ℝ) (q : ℝ), v (stoppedCurve ω s)) :=
      hsm.integral_prod_right' (ν := volume.restrict (Set.Ioc (0 : ℝ) (q : ℝ)))
    have hint_eq : (fun ω : StoppedCurveSpace n ↦ ∫ s in (0 : ℝ)..(q : ℝ), v (stoppedCurve ω s)) =
        fun ω ↦ ∫ s in Set.Ioc (0 : ℝ) (q : ℝ), v (stoppedCurve ω s) :=
      funext fun _ ↦ intervalIntegral.integral_of_le hq
    have hm_int : Measurable
        (fun ω : StoppedCurveSpace n ↦ ∫ s in (0 : ℝ)..(q : ℝ), v (stoppedCurve ω s)) := by
      rw [hint_eq]; exact hint_sm.measurable
    exact (hm1.sub hm0).sub hm_int
  have hA_meas : MeasurableSet A_adm := by
    refine MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun hq ↦ ?_
    have heq : {ω : StoppedCurveSpace n |
          ENNReal.ofReal (q : ℝ) < stoppedTime ω → F ω (q : ℝ) = 0} =
        {ω | ENNReal.ofReal (q : ℝ) < stoppedTime ω}ᶜ ∪ {ω | F ω (q : ℝ) = 0} := by
      ext ω; simp [imp_iff_not_or]
    rw [heq]
    exact (isOpen_lt continuous_const continuous_stoppedTime).measurableSet.compl.union
      ((hF_meas q hq) (measurableSet_singleton 0))
  have hA_eq : A_adm = {ω : StoppedCurveSpace n |
      IsAdmissibleTrajectory Set.univ Set.univ v (stoppedTime ω) (stoppedCurve ω)} := by
    ext ω
    refine ⟨fun hω ↦ ?_, fun hω ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq, isAdmissibleTrajectory_iff]
      refine ⟨stoppedCurve_contDiffOn ω, trivial, fun _ _ ↦ trivial, fun t ht ↦ ?_⟩
      rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0∞) ≤ stoppedTime ω) with h0 | hpos
      · rw [← h0, timeInterval_zero] at ht ⊢
        rw [mem_singleton_iff.mp ht, hasDerivWithinAt_iff_tendsto_slope]
        simp
      · have hF_zero_rat : ∀ q : ℚ, (0 : ℝ) ≤ (q : ℝ) →
            ENNReal.ofReal (q : ℝ) < stoppedTime ω → F ω (q : ℝ) = 0 := fun q hq0 hqt ↦ by
          have := Set.mem_iInter.mp hω q
          exact (Set.mem_iInter.mp this hq0) hqt
        have hF_cont : Continuous (F ω) := by
          have hvc : Continuous (fun s ↦ v (stoppedCurve ω s)) :=
            hv.continuous.comp (continuous_stoppedCurve ω)
          exact ((continuous_stoppedCurve ω).sub continuous_const).sub
            (intervalIntegral.continuous_primitive (fun a b ↦ hvc.intervalIntegrable a b) 0)
        have hF_zero : ∀ s ∈ timeInterval (stoppedTime ω), F ω s = 0 := by
          intro s hs
          rcases eq_or_lt_of_le (nonneg_of_mem_timeInterval hs) with rfl | hs_pos
          · simp [F]
          · have hq_exists : ∀ k : ℕ, ∃ q : ℚ,
                max 0 (s - ((k : ℝ) + 1)⁻¹) < (q : ℝ) ∧ (q : ℝ) < s := fun k ↦
              exists_rat_btwn (max_lt hs_pos
                (by linarith [inv_pos.mpr (by positivity : (0 : ℝ) < k + 1)]))
            choose q hq_gt hq_lt using hq_exists
            have hq_nonneg : ∀ k : ℕ, (0 : ℝ) ≤ (q k : ℝ) := fun k ↦
              ((le_max_left 0 (s - ((k : ℝ) + 1)⁻¹)).trans (hq_gt k).le)
            have hq_lt_tau : ∀ k : ℕ, ENNReal.ofReal (q k : ℝ) < stoppedTime ω := fun k ↦ by
              by_cases htop : stoppedTime ω = ⊤
              · rw [htop]; exact ENNReal.ofReal_lt_top
              · rw [timeInterval_of_ne_top htop] at hs
                exact (ENNReal.ofReal_lt_iff_lt_toReal (hq_nonneg k) htop).mpr
                  ((hq_lt k).trans_le hs.2)
            have hq_tend : Tendsto (fun k : ℕ ↦ (q k : ℝ)) atTop (𝓝 s) := by
              refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds
                (Eventually.of_forall fun k ↦
                  (le_max_right 0 (s - ((k : ℝ) + 1)⁻¹)).trans (hq_gt k).le)
                (Eventually.of_forall fun k ↦ (hq_lt k).le)
              have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
                tendsto_inv_atTop_zero.comp
                  (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
              simpa using tendsto_const_nhds.sub hinv
            have hlim : Tendsto (fun k : ℕ ↦ F ω (q k : ℝ)) atTop (𝓝 (F ω s)) :=
              (hF_cont.continuousAt.tendsto).comp hq_tend
            have hzero_seq : (fun k : ℕ ↦ F ω (q k : ℝ)) = fun _ ↦ 0 :=
              funext fun k ↦ hF_zero_rat (q k) (hq_nonneg k) (hq_lt_tau k)
            rw [hzero_seq] at hlim
            exact tendsto_nhds_unique hlim tendsto_const_nhds
        let G : ℝ → EuclideanSpace ℝ (Fin n) :=
          fun s ↦ stoppedCurve ω 0 + ∫ r in (0 : ℝ)..s, v (stoppedCurve ω r)
        have hvc : Continuous (fun s ↦ v (stoppedCurve ω s)) :=
          hv.continuous.comp (continuous_stoppedCurve ω)
        have hG_deriv : HasDerivAt G (v (stoppedCurve ω t)) t :=
          (intervalIntegral.integral_hasDerivAt_right (hvc.intervalIntegrable 0 t)
            (hvc.stronglyMeasurableAtFilter _ _) hvc.continuousAt).const_add _
        have heq_on : Set.EqOn (stoppedCurve ω) G (timeInterval (stoppedTime ω)) := fun s hs ↦ by
          have hz := hF_zero s hs
          dsimp only [F, G] at hz ⊢
          exact eq_add_of_sub_eq' (sub_eq_zero.mp hz)
        exact hG_deriv.hasDerivWithinAt.congr heq_on (heq_on ht)
    · rw [Set.mem_iInter]
      intro q
      rw [Set.mem_iInter]
      intro hq0 hqt
      have hq_mem : (q : ℝ) ∈ activeTimeSet (stoppedTime ω) :=
        (mem_activeTimeSet_iff (stoppedTime ω) (q : ℝ)).mpr ⟨hq0, hqt⟩
      have hvc : Continuous (fun s ↦ v (stoppedCurve ω s)) :=
        hv.continuous.comp (continuous_stoppedCurve ω)
      have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) (q : ℝ),
          HasDerivAt (stoppedCurve ω) (v (stoppedCurve ω s)) s := fun s hs ↦ by
        have hs_mem : s ∈ timeInterval (stoppedTime ω) := by
          by_cases htop : stoppedTime ω = ⊤
          · rw [htop, timeInterval_top]; exact hs.1.le
          · rw [activeTimeSet_of_ne_top htop] at hq_mem
            rw [timeInterval_of_ne_top htop]
            exact ⟨hs.1.le, hs.2.le.trans hq_mem.2.le⟩
        have hnhds : timeInterval (stoppedTime ω) ∈ 𝓝 s := by
          by_cases htop : stoppedTime ω = ⊤
          · rw [htop, timeInterval_top]; exact Ici_mem_nhds hs.1
          · rw [activeTimeSet_of_ne_top htop] at hq_mem
            rw [timeInterval_of_ne_top htop]
            exact Icc_mem_nhds hs.1 (hs.2.trans hq_mem.2)
        exact (hω.hasDerivWithinAt hs_mem).hasDerivAt hnhds
      have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hq0
        (continuous_stoppedCurve ω).continuousOn hderiv (hvc.intervalIntegrable 0 q)
      dsimp only [F]
      rw [hint_eq, sub_self]
  rwa [← hA_eq]

/-- Auxiliary integration identity along any admissible stopped curve. -/
private theorem setIntegral_liouvilleOp_eq_of_isAdmissible {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ω : StoppedCurveSpace n}
    (hω : IsAdmissibleTrajectory Set.univ Set.univ v (stoppedTime ω) (stoppedCurve ω))
    {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsCompactC1Test φ) :
    (∫ t in activeTimeSet (stoppedTime ω), liouvilleOp v φ (t, stoppedCurve ω t)) =
      {ω : StoppedCurveSpace n | stoppedTime ω < ⊤}.indicator (fun ω ↦ φ (evalTerm ω)) ω -
        φ (evalInit ω) := by
  have hliouv := (isLiouvilleSolution_iff.mp (isLiouvilleSolution_of_admissible hω)).2.2.2 φ hφ
  have hφ_c1 := (isCompactC1Test_iff.mp hφ).1
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0∞) ≤ stoppedTime ω) with h0 | hpos
  · simp only [← h0, activeTimeSet_zero, setIntegral_empty, Set.mem_ofPred_eq,
      ENNReal.zero_lt_top, indicator_of_mem, evalTerm_def, ENNReal.toReal_zero, evalInit_def,
      sub_self]
  · have hcont_op := continuousOn_liouvilleOp_along_admissible hω hpos hφ_c1
    have haesm := aestronglyMeasurable_along_trajOccupationMeasure hω.continuousOn hcont_op
    rw [integral_trajOccupationMeasure (hω.continuousOn.mono (activeTimeSet_subset_timeInterval _))
        haesm,
      integral_trajInitialMeasure] at hliouv
    by_cases htop : stoppedTime ω = ⊤
    · simp only [htop, integral_trajTerminalMeasure_top, sub_zero] at hliouv
      simp only [Set.mem_ofPred_eq, htop, lt_self_iff_false, not_false_eq_true,
        indicator_of_notMem, evalInit_def, zero_sub]
      linarith
    · have hlt : stoppedTime ω < ⊤ := lt_top_iff_ne_top.mpr htop
      rw [integral_trajTerminalMeasure_of_ne_top htop] at hliouv
      simp only [Set.mem_ofPred_eq, hlt, indicator_of_mem, evalTerm_def, evalInit_def]
      linarith

/-- Any probability- or finite-measure ensemble `η` on `StoppedCurveSpace n` concentrated on
admissible curves with matching initial and terminal marginals produces a weak Liouville solution
`(μ₀, superpositionOccupationMeasure η, μT)` on `ℝⁿ`. -/
private theorem isLiouvilleSolution_superpositionOccupationMeasure {n : ℕ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {K : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hv : LipschitzWith K v)
    {μ₀ μT : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    {η : Measure (StoppedCurveSpace n)} [IsFiniteMeasure η]
    (hη_adm : ∀ᵐ ω ∂η,
      IsAdmissibleTrajectory Set.univ Set.univ v (stoppedTime ω) (stoppedCurve ω))
    (hη_init : η.map evalInit = μ₀)
    (hη_term : (η.restrict {ω | stoppedTime ω < ⊤}).map evalTerm = μT)
    (hμ₀ : IsRadonSupported ({(0 : ℝ)} ×ˢ X₀) μ₀)
    (hμT : IsRadonSupported (Set.Ici (0 : ℝ) ×ˢ Set.univ) μT) :
    IsLiouvilleSolution Set.univ X₀ v μ₀ (superpositionOccupationMeasure η) μT := by
  rw [isLiouvilleSolution_iff]
  refine ⟨hμ₀, isRadonSupported_superpositionOccupationMeasure_univ η, hμT, fun φ hφ ↦ ?_⟩
  have hφ_c1 := (isCompactC1Test_iff.mp hφ).1
  have hocc_int : Integrable (liouvilleOp v φ) (superpositionOccupationMeasure η) :=
    hφ.integrable_liouvilleOp isClosed_univ hv.continuous.continuousOn
      (isRadonSupported_superpositionOccupationMeasure_univ η)
  have hS_meas : MeasurableSet (Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) :=
    measurableSet_Ici.prod MeasurableSet.univ
  have hsub_0 : {(0 : ℝ)} ×ˢ X₀ ⊆ Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) :=
    Set.prod_mono (fun _ hx ↦ by simp only [Set.mem_singleton_iff] at hx; rw [hx]; exact le_rfl)
      (Set.subset_univ _)
  have hφ_aesm₀ : AEStronglyMeasurable φ μ₀ :=
    aestronglyMeasurable_of_continuousOn_support hS_meas
      (hμ₀.mono hsub_0).compl_eq_zero hφ_c1.continuousOn
  have hφ_aesmT : AEStronglyMeasurable φ μT :=
    aestronglyMeasurable_of_continuousOn_support hS_meas hμT.compl_eq_zero hφ_c1.continuousOn
  have hφ_int₀ : Integrable φ μ₀ := hφ.integrable hμ₀ hsub_0
  have hφ_intT : Integrable φ μT := hφ.integrable hμT le_rfl
  have hinit_int : Integrable (fun ω ↦ φ (evalInit ω)) η :=
    (integrable_map_measure (hη_init.symm ▸ hφ_aesm₀)
      measurable_evalInit.aemeasurable).mp (hη_init.symm ▸ hφ_int₀)
  have hterm_int : Integrable ({ω : StoppedCurveSpace n | stoppedTime ω < ⊤}.indicator
      (fun ω ↦ φ (evalTerm ω))) η :=
    IntegrableOn.integrable_indicator
      ((integrable_map_measure (hη_term.symm ▸ hφ_aesmT)
        measurable_evalTerm.aemeasurable).mp (hη_term.symm ▸ hφ_intT))
      measurableSet_stoppedTime_lt_top
  have hocc_eq : ∫ p, liouvilleOp v φ p ∂(superpositionOccupationMeasure η) =
      ∫ ω, ({ω : StoppedCurveSpace n | stoppedTime ω < ⊤}.indicator
        (fun ω ↦ φ (evalTerm ω)) ω - φ (evalInit ω)) ∂η := by
    rw [integral_superpositionOccupationMeasure_of_integrable hocc_int]
    refine integral_congr_ae ?_
    filter_upwards [hη_adm] with ω hω
    exact setIntegral_liouvilleOp_eq_of_isAdmissible hω hφ
  have hinit_eq : ∫ p, φ p ∂μ₀ = ∫ ω, φ (evalInit ω) ∂η := by
    rw [← hη_init, integral_map measurable_evalInit.aemeasurable (hη_init.symm ▸ hφ_aesm₀)]
  have hterm_eq : ∫ p, φ p ∂μT =
      ∫ ω, {ω : StoppedCurveSpace n | stoppedTime ω < ⊤}.indicator
        (fun ω ↦ φ (evalTerm ω)) ω ∂η := by
    rw [← hη_term, integral_map measurable_evalTerm.aemeasurable (hη_term.symm ▸ hφ_aesmT),
      ← integral_indicator measurableSet_stoppedTime_lt_top]
  rw [hocc_eq, integral_sub hterm_int hinit_int, hinit_eq, hterm_eq]
  ring

/-! ### Part 4: Integrability, Superposition Principle, and Finite-Stopping Characterization -/

/-- Any measurable function bounded and vanishing outside a compact time-state box on
`[0, ∞) × X` is integrable against any Radon measure supported on `[0, ∞) × X`. -/
private theorem integrable_of_isRadonSupported_box {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (hμ : IsRadonSupported (Set.Ici (0 : ℝ) ×ˢ X) μ)
    {h : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hh_meas : Measurable h)
    {M : ℝ} (hM : ∀ p ∈ Set.Ici (0 : ℝ) ×ˢ X, |h p| ≤ M)
    {R : ℝ} (hR : ∀ p ∈ Set.Ici (0 : ℝ) ×ˢ X, (R ≤ p.1 ∨ R ≤ ‖p.2‖) → h p = 0) :
    Integrable h μ := by
  have := hμ.isLocallyFiniteMeasure
  let R' : ℝ := max R 0
  let K : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Set.Icc 0 R' ×ˢ Metric.closedBall 0 R'
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 R')
  have hdom : Integrable (K.indicator (fun _ ↦ max M 0)) μ :=
    (integrableOn_const hK_comp.measure_lt_top.ne).integrable_indicator
      hK_comp.isClosed.measurableSet
  refine hdom.mono' hh_meas.aestronglyMeasurable ?_
  filter_upwards [hμ.ae_mem] with p hp
  rw [Real.norm_eq_abs]
  by_cases hpK : p ∈ K
  · simp only [hpK, indicator_of_mem]
    exact (hM p hp).trans (le_max_left M 0)
  · simp only [hpK, not_false_eq_true, indicator_of_notMem]
    have hout : R ≤ p.1 ∨ R ≤ ‖p.2‖ := by
      by_contra! hlt
      refine hpK ⟨⟨hp.1, hlt.1.le.trans (le_max_left R 0)⟩, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hlt.2.le.trans (le_max_left R 0)
    rw [hR p hp hout, abs_zero]

/-- **Superposition principle**: any weak solution `(μ₀, μ, μ_T)` of the standard infinite-horizon
Liouville equation with `f` globally Lipschitz on closed `X ⊆ ℝⁿ` and `μ₀` supported on
`{0} × X₀` is represented by a Borel probability measure `η` on `StoppedCurveSpace n` concentrated
on admissible trajectories, with `μ₀ = (evalInit)_# η`, `μ_T = (evalTerm)_# (η|_{stoppedTime < ⊤})`,
and `μ = superpositionOccupationMeasure η`. -/
theorem superposition_principle {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : LipschitzOnWith L f X)
    {μ₀ μ μT : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (hμ₀ : IsProbSupported ({(0 : ℝ)} ×ˢ X₀) μ₀)
    (hsol : IsLiouvilleSolution X X₀ f μ₀ μ μT) :
    ∃ η : Measure (StoppedCurveSpace n),
      IsProbabilityMeasure η ∧
      (∀ᵐ ω ∂η, IsAdmissibleTrajectory X X₀ f (stoppedTime ω) (stoppedCurve ω)) ∧
      η.map evalInit = μ₀ ∧
      (η.restrict {ω | stoppedTime ω < ⊤}).map evalTerm = μT ∧
      μ = superpositionOccupationMeasure η ∧
      ∀ h : ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
        Measurable h →
        (∃ M : ℝ, ∀ p ∈ Set.Ici (0 : ℝ) ×ˢ X, |h p| ≤ M) →
        (∃ R : ℝ, ∀ p ∈ Set.Ici (0 : ℝ) ×ˢ X, (R ≤ p.1 ∨ R ≤ ‖p.2‖) → h p = 0) →
        ∫ p, h p ∂μ =
          ∫ ω, (∫ t in activeTimeSet (stoppedTime ω), h (t, stoppedCurve ω t)) ∂η := by
  have := hμ₀.isProbabilityMeasure
  obtain ⟨v, K, hv, hvf⟩ := exists_lipschitzWith_extension_euclid hf
  have hsol_univ : IsLiouvilleSolution Set.univ X₀ v μ₀ μ μT := hsol.extend_univ hvf
  have ⟨_, _, hμT_rad, _⟩ := isLiouvilleSolution_iff.mp hsol_univ
  have ⟨_, hμ_rad_X, hμT_rad_X, _⟩ := isLiouvilleSolution_iff.mp hsol
  have ⟨_, _⟩ := isFiniteMeasure_terminal_of_isLiouvilleSolution hsol_univ hv
  let B : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) :=
    fun p ↦ ((0 : ℝ), ODE.globalSolution v hv p.2 (-p.1))
  have hB_cont : Continuous B := continuous_const.prodMk
    ((ODE.continuous_globalSolution v hv).comp (continuous_fst.neg.prodMk continuous_snd))
  have hB_meas : Measurable B := hB_cont.measurable
  have hB_le : μT.map B ≤ μ₀ := backwardFlow_pushforward_le hsol_univ hv
  let μ_inf_0 : Measure (ℝ × EuclideanSpace ℝ (Fin n)) := μ₀ - μT.map B
  have hsub_add : μ_inf_0 + μT.map B = μ₀ := Measure.sub_add_cancel_of_le hB_le
  have hμ_inf_0_compl : μ_inf_0 ({(0 : ℝ)} ×ˢ X₀)ᶜ = 0 :=
    measure_mono_null (Set.Subset.refl _)
      (nonpos_iff_eq_zero.mp ((Measure.sub_le _).trans_eq hμ₀.compl_eq_zero))
  let η : Measure (StoppedCurveSpace n) :=
    μT.map (toFiniteStoppedCurve hv) + μ_inf_0.map (toInfiniteStoppedCurve hv)
  have hη_univ : η Set.univ = 1 := by
    rw [add_apply, Measure.map_apply (measurable_toFiniteStoppedCurve hv) MeasurableSet.univ,
      Measure.map_apply (measurable_toInfiniteStoppedCurve hv) MeasurableSet.univ,
      preimage_univ, preimage_univ]
    have hB_univ : (μT.map B) Set.univ = μT Set.univ := by
      rw [Measure.map_apply hB_meas MeasurableSet.univ, preimage_univ]
    rw [← hB_univ, add_comm, ← add_apply, hsub_add, measure_univ]
  have hη_prob : IsProbabilityMeasure η := ⟨hη_univ⟩
  have hη_init : η.map evalInit = μ₀ := by
    have heq₁ : evalInit ∘ toFiniteStoppedCurve hv =ᵐ[μT] B := by
      filter_upwards [hμT_rad.ae_mem] with p hp
      exact evalInit_toFiniteStoppedCurve_of_nonneg hv hp.1
    have heq₂ : evalInit ∘ toInfiniteStoppedCurve hv =ᵐ[μ_inf_0] id := by
      filter_upwards [ae_iff.mpr hμ_inf_0_compl] with p hp
      have hp1 : p.1 = 0 := hp.1
      change evalInit (toInfiniteStoppedCurve hv p) = p
      rw [evalInit_toInfiniteStoppedCurve]
      exact Prod.ext hp1.symm rfl
    rw [Measure.map_add _ _ measurable_evalInit,
      Measure.map_map measurable_evalInit (measurable_toFiniteStoppedCurve hv),
      Measure.map_map measurable_evalInit (measurable_toInfiniteStoppedCurve hv),
      Measure.map_congr heq₁, Measure.map_congr heq₂, Measure.map_id, add_comm, hsub_add]
  have hη_term : (η.restrict {ω | stoppedTime ω < ⊤}).map evalTerm = μT := by
    let S : Set (StoppedCurveSpace n) := {ω | stoppedTime ω < ⊤}
    have hpre₁ : toFiniteStoppedCurve hv ⁻¹' S = Set.univ := by
      ext p; simp [S, ENNReal.ofReal_lt_top]
    have hpre₂ : toInfiniteStoppedCurve hv ⁻¹' S = ∅ := by
      ext p; simp [S]
    have hres : η.restrict S = μT.map (toFiniteStoppedCurve hv) := by
      rw [Measure.restrict_add,
        Measure.restrict_map (measurable_toFiniteStoppedCurve hv)
          measurableSet_stoppedTime_lt_top,
        Measure.restrict_map (measurable_toInfiniteStoppedCurve hv)
          measurableSet_stoppedTime_lt_top,
        hpre₁, hpre₂, Measure.restrict_univ, Measure.restrict_empty, Measure.map_zero, add_zero]
    have heq : evalTerm ∘ toFiniteStoppedCurve hv =ᵐ[μT] id := by
      filter_upwards [hμT_rad.ae_mem] with p hp
      exact evalTerm_toFiniteStoppedCurve_of_nonneg hv hp.1
    rw [hres, Measure.map_map measurable_evalTerm (measurable_toFiniteStoppedCurve hv),
      Measure.map_congr heq, Measure.map_id]
  have hη_adm_univ : ∀ᵐ ω ∂η,
      IsAdmissibleTrajectory Set.univ Set.univ v (stoppedTime ω) (stoppedCurve ω) := by
    let A_adm : Set (StoppedCurveSpace n) :=
      {ω | IsAdmissibleTrajectory Set.univ Set.univ v (stoppedTime ω) (stoppedCurve ω)}
    have hA_meas : MeasurableSet A_adm := measurableSet_admissibleStoppedCurve hv
    change η A_admᶜ = 0
    rw [add_apply, Measure.map_apply (measurable_toFiniteStoppedCurve hv) hA_meas.compl,
      Measure.map_apply (measurable_toInfiniteStoppedCurve hv) hA_meas.compl]
    have hpre₁ : toFiniteStoppedCurve hv ⁻¹' A_admᶜ = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦
        hp (isAdmissibleTrajectory_toFiniteStoppedCurve hv p)
    have hpre₂ : toInfiniteStoppedCurve hv ⁻¹' A_admᶜ = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
        have hadm := isAdmissibleTrajectory_toInfiniteStoppedCurve hv p
        rw [← stoppedTime_toInfiniteStoppedCurve hv p] at hadm
        exact hp hadm
    rw [hpre₁, hpre₂, measure_empty, measure_empty, add_zero]
  have hsol_occ : IsLiouvilleSolution Set.univ X₀ v μ₀ (superpositionOccupationMeasure η) μT :=
    isLiouvilleSolution_superpositionOccupationMeasure hv hη_adm_univ hη_init hη_term
      hμ₀.isRadonSupported hμT_rad
  have hμ_eq : μ = superpositionOccupationMeasure η :=
    eq_of_isLiouvilleSolution_univ hv hsol_univ hsol_occ
  have hη_init_mem : ∀ᵐ ω ∂η, stoppedCurve ω 0 ∈ X₀ := by
    rw [ae_iff]
    have hsub : {ω : StoppedCurveSpace n | stoppedCurve ω 0 ∉ X₀} =
        evalInit ⁻¹' ({(0 : ℝ)} ×ˢ X₀)ᶜ := by
      ext ω; simp [evalInit_def]
    rw [hsub]
    refine nonpos_iff_eq_zero.mp ?_
    calc
      η (evalInit ⁻¹' ({(0 : ℝ)} ×ˢ X₀)ᶜ)
          ≤ (η.map evalInit) ({(0 : ℝ)} ×ˢ X₀)ᶜ :=
            Measure.le_map_apply measurable_evalInit.aemeasurable _
      _ = μ₀ ({(0 : ℝ)} ×ˢ X₀)ᶜ := by rw [hη_init]
      _ = 0 := hμ₀.compl_eq_zero
  have hη_term_mem :
      ∀ᵐ ω ∂η, stoppedTime ω < ⊤ → stoppedCurve ω (stoppedTime ω).toReal ∈ X := by
    let B_bad : Set (StoppedCurveSpace n) :=
      evalTerm ⁻¹' (Set.Ici (0 : ℝ) ×ˢ X)ᶜ ∩ {ω | stoppedTime ω < ⊤}
    have hSX_meas : MeasurableSet (Set.Ici (0 : ℝ) ×ˢ X) :=
      measurableSet_Ici.prod hX.measurableSet
    have hB_zero : η B_bad = 0 := by
      have hm : (η.restrict {ω | stoppedTime ω < ⊤}) (evalTerm ⁻¹' (Set.Ici (0 : ℝ) ×ˢ X)ᶜ) =
          μT (Set.Ici (0 : ℝ) ×ˢ X)ᶜ := by
        rw [← hη_term, Measure.map_apply measurable_evalTerm hSX_meas.compl]
      rw [Measure.restrict_apply' measurableSet_stoppedTime_lt_top] at hm
      exact hm.trans hμT_rad_X.compl_eq_zero
    have hB_ae : ∀ᵐ ω ∂η, ω ∉ B_bad := by
      rw [ae_iff]
      have hB_eq : {a : StoppedCurveSpace n | ¬a ∉ B_bad} = B_bad := by
        ext a; simp
      rw [hB_eq]
      exact hB_zero
    filter_upwards [hB_ae] with ω hω hlt
    by_contra hnot
    exact hω ⟨by simp [evalTerm_def, hnot], hlt⟩
  have hη_active_mem : ∀ᵐ ω ∂η, ∀ t ∈ activeTimeSet (stoppedTime ω), stoppedCurve ω t ∈ X := by
    let U : Set (ℝ × EuclideanSpace ℝ (Fin n)) := (Set.Ici (0 : ℝ) ×ˢ X)ᶜ
    have hU_open : IsOpen U := (isClosed_Ici.prod hX).isOpen_compl
    let indU : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := U.indicator (fun _ ↦ 1)
    have hU_meas : Measurable indU := (measurable_indicator_const_iff 1).mpr hU_open.measurableSet
    have hU_zero : ∫⁻ p, indU p ∂(superpositionOccupationMeasure η) = 0 := by
      dsimp only [indU]
      rw [lintegral_indicator_const hU_open.measurableSet, one_mul, ← hμ_eq]
      exact hμ_rad_X.compl_eq_zero
    rw [lintegral_superpositionOccupationMeasure η hU_meas] at hU_zero
    let G : StoppedCurveSpace n → ℝ≥0∞ :=
      fun ω ↦ ∫⁻ t in activeTimeSet (stoppedTime ω), indU (t, stoppedCurve ω t)
    have hG_meas : Measurable G := by
      let A : Set (StoppedCurveSpace n × ℝ) := {q | q.2 ∈ activeTimeSet (stoppedTime q.1)}
      let g : StoppedCurveSpace n × ℝ → ℝ × EuclideanSpace ℝ (Fin n) :=
        fun q ↦ (q.2, stoppedCurve q.1 q.2)
      have hm : Measurable (A.indicator (fun q ↦ indU (g q))) :=
        (hU_meas.comp (continuous_superpositionEval n).measurable).indicator
          (measurableSet_activeTimePair n)
      have heq : G = fun ω ↦ ∫⁻ t, A.indicator (fun q ↦ indU (g q)) (ω, t) ∂volume := by
        ext ω
        dsimp only [G]
        have heq_t : (fun t ↦ A.indicator (fun q ↦ indU (g q)) (ω, t)) =
            (activeTimeSet (stoppedTime ω)).indicator (fun t ↦ indU (t, stoppedCurve ω t)) := by
          ext t
          by_cases ht : t ∈ activeTimeSet (stoppedTime ω)
          · have hq : (ω, t) ∈ A := ht
            simp [ht, hq, g]
          · have hq : (ω, t) ∉ A := ht
            simp [ht, hq]
        rw [heq_t, lintegral_indicator (measurableSet_activeTimeSet _)]
      rw [heq]
      exact hm.lintegral_prod_right'
    have hG_ae : ∀ᵐ ω ∂η, G ω = 0 := (lintegral_eq_zero_iff hG_meas).mp hU_zero
    filter_upwards [hG_ae] with ω hω
    intro t₀ ht₀
    by_contra ht₀X
    have hV_open : IsOpen ((stoppedCurve ω) ⁻¹' Xᶜ) :=
      hX.isOpen_compl.preimage (continuous_stoppedCurve ω)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hV_open t₀ ht₀X
    let b : ℝ := if stoppedTime ω = ⊤ then t₀ + δ else min (t₀ + δ) (stoppedTime ω).toReal
    have ht₀_b : t₀ < b := by
      by_cases htop : stoppedTime ω = ⊤
      · simp [b, htop, hδ_pos]
      · rw [activeTimeSet_of_ne_top htop] at ht₀
        simp only [b, htop, ↓reduceIte, lt_min_iff]
        exact ⟨lt_add_of_pos_right t₀ hδ_pos, ht₀.2⟩
    have hsub_act : Set.Ico t₀ b ⊆ activeTimeSet (stoppedTime ω) := fun t ⟨ht1, ht2⟩ ↦ by
      have ht0_nonneg : 0 ≤ t₀ := nonneg_of_mem_activeTimeSet ht₀
      by_cases htop : stoppedTime ω = ⊤
      · rw [htop, activeTimeSet_top]; exact ht0_nonneg.trans ht1
      · rw [activeTimeSet_of_ne_top htop]
        have hb_le : b ≤ (stoppedTime ω).toReal := by simp [b, htop]
        exact ⟨ht0_nonneg.trans ht1, ht2.trans_le hb_le⟩
    have hsub_V : Set.Ico t₀ b ⊆ (stoppedCurve ω) ⁻¹' Xᶜ := fun t ⟨ht1, ht2⟩ ↦ by
      have hb_le : b ≤ t₀ + δ := by
        by_cases htop : stoppedTime ω = ⊤ <;> simp [b, htop]
      refine hδ_sub ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht1)]
      linarith [ht2.trans_le hb_le]
    have hpos_vol : 0 < volume (Set.Ico t₀ b) := by
      rw [Real.volume_Ico, ENNReal.ofReal_pos]
      exact sub_pos.mpr ht₀_b
    have hle_zero : volume (Set.Ico t₀ b) ≤ 0 := by
      have hm_ind : Measurable (fun t : ℝ ↦ indU (t, stoppedCurve ω t)) :=
        hU_meas.comp (measurable_id.prodMk (continuous_stoppedCurve ω).measurable)
      calc
        volume (Set.Ico t₀ b) = ∫⁻ _ in Set.Ico t₀ b, (1 : ℝ≥0∞) := (setLIntegral_one _).symm
        _ ≤ ∫⁻ t in Set.Ico t₀ b, indU (t, stoppedCurve ω t) := by
              refine setLIntegral_mono hm_ind fun t ht ↦ ?_
              have htU : (t, stoppedCurve ω t) ∈ U := fun hmem ↦ hsub_V ht hmem.2
              simp [indU, htU]
        _ ≤ ∫⁻ t in activeTimeSet (stoppedTime ω), indU (t, stoppedCurve ω t) :=
              lintegral_mono_set hsub_act
        _ = G ω := rfl
        _ = 0 := hω
    exact hpos_vol.not_ge hle_zero
  have hη_adm : ∀ᵐ ω ∂η, IsAdmissibleTrajectory X X₀ f (stoppedTime ω) (stoppedCurve ω) := by
    filter_upwards [hη_adm_univ, hη_init_mem, hη_term_mem, hη_active_mem] with
      ω hω h0 hterm hact
    have hstate : ∀ t ∈ timeInterval (stoppedTime ω), stoppedCurve ω t ∈ X := by
      intro t ht
      by_cases htop : stoppedTime ω = ⊤
      · exact hact t (by rw [htop, activeTimeSet_top]; rw [htop, timeInterval_top] at ht; exact ht)
      · rw [timeInterval_of_ne_top htop] at ht
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · exact hterm (lt_top_iff_ne_top.mpr htop)
        · exact hact t (by rw [activeTimeSet_of_ne_top htop]; exact ⟨ht.1, hlt⟩)
    rw [isAdmissibleTrajectory_iff]
    refine ⟨hω.contDiffOn, h0, hstate, fun t ht ↦ ?_⟩
    rw [← hvf (hstate t ht)]
    exact hω.hasDerivWithinAt ht
  refine ⟨η, hη_prob, hη_adm, hη_init, hη_term, hμ_eq, fun h hh_meas ⟨M, hM⟩ ⟨R, hR⟩ ↦ ?_⟩
  have h_int : Integrable h (superpositionOccupationMeasure η) := by
    rw [← hμ_eq]
    exact integrable_of_isRadonSupported_box hμ_rad_X hh_meas hM hR
  rw [hμ_eq]
  exact integral_superpositionOccupationMeasure_of_integrable h_int

/-- Convenience corollary of `superposition_principle` for measurable functions `h` that are
globally bounded on `[0, ∞) × X` and have compact support in `ℝ × ℝⁿ`. -/
theorem superposition_principle_of_hasCompactSupport {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : LipschitzOnWith L f X)
    {μ₀ μ μT : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (hμ₀ : IsProbSupported ({(0 : ℝ)} ×ˢ X₀) μ₀)
    (hsol : IsLiouvilleSolution X X₀ f μ₀ μ μT) :
    ∃ η : Measure (StoppedCurveSpace n),
      IsProbabilityMeasure η ∧
      (∀ᵐ ω ∂η, IsAdmissibleTrajectory X X₀ f (stoppedTime ω) (stoppedCurve ω)) ∧
      η.map evalInit = μ₀ ∧
      (η.restrict {ω | stoppedTime ω < ⊤}).map evalTerm = μT ∧
      μ = superpositionOccupationMeasure η ∧
      ∀ h : ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
        Measurable h →
        (∃ M : ℝ, ∀ p ∈ Set.Ici (0 : ℝ) ×ˢ X, |h p| ≤ M) →
        HasCompactSupport h →
        ∫ p, h p ∂μ = ∫ ω, (∫ t in activeTimeSet (stoppedTime ω), h (t, stoppedCurve ω t)) ∂η := by
  obtain ⟨η, hη_prob, hη_adm, hη_init, hη_term, hμ_eq, hint⟩ :=
    superposition_principle hX hf hμ₀ hsol
  refine ⟨η, hη_prob, hη_adm, hη_init, hη_term, hμ_eq, fun h hh_meas hM hcpt ↦ ?_⟩
  obtain ⟨R, hR_ball⟩ := hcpt.isCompact.isBounded.subset_ball (0 : ℝ × EuclideanSpace ℝ (Fin n))
  refine hint h hh_meas hM ⟨R, fun p hp hpR ↦ ?_⟩
  by_contra hne
  have hm := hR_ball (subset_tsupport h (Function.mem_support.mpr hne))
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_mk, Real.norm_eq_abs,
    abs_of_nonneg hp.1, max_lt_iff] at hm
  rcases hpR with h1 | h2
  · linarith [hm.1]
  · linarith [hm.2]

/-- Characterization of equality in the backward-flow pushforward bound `B_# μ_T ≤ μ₀` by total
mass equality `μ_T(univ) = μ₀(univ)`. -/
theorem backwardFlow_pushforward_eq_iff_mass_eq {n : ℕ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {K : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ₀ μ μT : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (hsol : IsLiouvilleSolution Set.univ X₀ v μ₀ μ μT) (hv : LipschitzWith K v)
    [IsFiniteMeasure μ₀] :
    Measure.map (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ((0 : ℝ), ODE.globalSolution v hv p.2 (-p.1))) μT = μ₀ ↔ μT Set.univ = μ₀ Set.univ := by
  let B : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) :=
    fun p ↦ ((0 : ℝ), ODE.globalSolution v hv p.2 (-p.1))
  have hB_meas : Measurable B :=
    (continuous_const.prodMk ((ODE.continuous_globalSolution v hv).comp
      (continuous_fst.neg.prodMk continuous_snd))).measurable
  have hB_univ : (μT.map B) Set.univ = μT Set.univ := by
    rw [Measure.map_apply hB_meas MeasurableSet.univ, preimage_univ]
  have hB_le : μT.map B ≤ μ₀ := backwardFlow_pushforward_le hsol hv
  have := isFiniteMeasure_of_le μ₀ hB_le
  refine ⟨fun h ↦ by rw [← hB_univ, h], fun h ↦ ?_⟩
  exact Measure.eq_of_le_of_measure_univ_eq hB_le (hB_univ.trans h)

/-- When `μ_T` has the same total mass as `μ₀`, the residual initial measure `μ₀ - B_# μ_T`
vanishes. -/
theorem sub_backwardFlow_pushforward_eq_zero_of_mass_eq {n : ℕ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {K : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ₀ μ μT : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (hsol : IsLiouvilleSolution Set.univ X₀ v μ₀ μ μT) (hv : LipschitzWith K v)
    [IsFiniteMeasure μ₀] (hmass : μT Set.univ = μ₀ Set.univ) :
    μ₀ - Measure.map (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ((0 : ℝ), ODE.globalSolution v hv p.2 (-p.1))) μT = 0 := by
  rw [(backwardFlow_pushforward_eq_iff_mass_eq hsol hv).mpr hmass, Measure.sub_self]

/-- Any probability measure `η` on `StoppedCurveSpace n` with initial marginal `μ₀` and stopped
terminal marginal `μ_T` assigns zero mass to infinite stopping time `stoppedTime ω = ⊤` if and
only if `μ_T([0, ∞) × X) = μ₀({0} × X₀)`. -/
theorem superposition_stoppedTime_eq_top_zero_iff {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {μ₀ μT : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    {η : Measure (StoppedCurveSpace n)} [IsProbabilityMeasure η]
    (hinit : η.map evalInit = μ₀)
    (hterm : (η.restrict {ω | stoppedTime ω < ⊤}).map evalTerm = μT)
    (hμ₀ : IsProbSupported ({(0 : ℝ)} ×ˢ X₀) μ₀)
    (hμT : IsRadonSupported (Set.Ici (0 : ℝ) ×ˢ X) μT) :
    η {ω | stoppedTime ω = ⊤} = 0 ↔ μT (Set.Ici (0 : ℝ) ×ˢ X) = μ₀ ({(0 : ℝ)} ×ˢ X₀) := by
  have hμ₀_eq : μ₀ ({(0 : ℝ)} ×ˢ X₀) = μ₀ Set.univ := by
    refine le_antisymm (measure_mono (Set.subset_univ _)) ?_
    calc
      μ₀ Set.univ ≤ μ₀ ({(0 : ℝ)} ×ˢ X₀) + μ₀ ({(0 : ℝ)} ×ˢ X₀)ᶜ := by
            rw [← Set.union_compl_self ({(0 : ℝ)} ×ˢ X₀)]
            exact measure_union_le _ _
      _ = μ₀ ({(0 : ℝ)} ×ˢ X₀) := by rw [hμ₀.compl_eq_zero, add_zero]
  have hμT_eq : μT (Set.Ici (0 : ℝ) ×ˢ X) = μT Set.univ := by
    refine le_antisymm (measure_mono (Set.subset_univ _)) ?_
    calc
      μT Set.univ ≤ μT (Set.Ici (0 : ℝ) ×ˢ X) + μT (Set.Ici (0 : ℝ) ×ˢ X)ᶜ := by
            rw [← Set.union_compl_self (Set.Ici (0 : ℝ) ×ˢ X)]
            exact measure_union_le _ _
      _ = μT (Set.Ici (0 : ℝ) ×ˢ X) := by rw [hμT.compl_eq_zero, add_zero]
  have hμ₀_univ : μ₀ Set.univ = η Set.univ := by
    rw [← hinit, Measure.map_apply measurable_evalInit MeasurableSet.univ, preimage_univ]
  have hμT_univ : μT Set.univ = η {ω | stoppedTime ω < ⊤} := by
    rw [← hterm, Measure.map_apply measurable_evalTerm MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ]
  have hcompl : {ω : StoppedCurveSpace n | stoppedTime ω = ⊤} =
      {ω : StoppedCurveSpace n | stoppedTime ω < ⊤}ᶜ := by
    ext ω; simp [lt_top_iff_ne_top]
  have hsum : η {ω | stoppedTime ω < ⊤} + η {ω | stoppedTime ω = ⊤} = η Set.univ := by
    rw [hcompl]
    exact measure_add_measure_compl measurableSet_stoppedTime_lt_top
  rw [hμT_eq, hμ₀_eq, hμT_univ, hμ₀_univ, ← hsum]
  constructor
  · intro h; simp [h]
  · intro h
    have hadd : η {ω | stoppedTime ω < ⊤} + η {ω | stoppedTime ω = ⊤} =
        η {ω | stoppedTime ω < ⊤} + 0 := by
      simpa [add_zero] using h.symm
    exact (ENNReal.add_right_inj (measure_ne_top η _)).mp hadd

/-- Variant of `superposition_stoppedTime_eq_top_zero_iff` formulated with global masses on
`Set.univ`. -/
theorem superposition_stoppedTime_eq_top_zero_iff_univ {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {μ₀ μT : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    {η : Measure (StoppedCurveSpace n)} [IsProbabilityMeasure η]
    (hinit : η.map evalInit = μ₀)
    (hterm : (η.restrict {ω | stoppedTime ω < ⊤}).map evalTerm = μT)
    (hμ₀ : IsProbSupported ({(0 : ℝ)} ×ˢ X₀) μ₀)
    (hμT : IsRadonSupported (Set.Ici (0 : ℝ) ×ˢ X) μT) :
    η {ω | stoppedTime ω = ⊤} = 0 ↔ μT Set.univ = μ₀ Set.univ := by
  have hμ₀_eq : μ₀ ({(0 : ℝ)} ×ˢ X₀) = μ₀ Set.univ := by
    refine le_antisymm (measure_mono (Set.subset_univ _)) ?_
    calc
      μ₀ Set.univ ≤ μ₀ ({(0 : ℝ)} ×ˢ X₀) + μ₀ ({(0 : ℝ)} ×ˢ X₀)ᶜ := by
            rw [← Set.union_compl_self ({(0 : ℝ)} ×ˢ X₀)]
            exact measure_union_le _ _
      _ = μ₀ ({(0 : ℝ)} ×ˢ X₀) := by rw [hμ₀.compl_eq_zero, add_zero]
  have hμT_eq : μT (Set.Ici (0 : ℝ) ×ˢ X) = μT Set.univ := by
    refine le_antisymm (measure_mono (Set.subset_univ _)) ?_
    calc
      μT Set.univ ≤ μT (Set.Ici (0 : ℝ) ×ˢ X) + μT (Set.Ici (0 : ℝ) ×ˢ X)ᶜ := by
            rw [← Set.union_compl_self (Set.Ici (0 : ℝ) ×ˢ X)]
            exact measure_union_le _ _
      _ = μT (Set.Ici (0 : ℝ) ×ˢ X) := by rw [hμT.compl_eq_zero, add_zero]
  simpa [hμ₀_eq, hμT_eq] using superposition_stoppedTime_eq_top_zero_iff hinit hterm hμ₀ hμT

end Papers.arxiv_2609_30821
