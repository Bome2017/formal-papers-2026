module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taiki Miyagawa, Akinori F. Ebihara,
   "Accurate Evaluation of Quickest Changepoint Detectors via Non-parametric Survival Analysis",
   arXiv:2605.18798 (v1), https://arxiv.org/abs/2605.18798. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_18798.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.CDF
public import PaperLib.Statistics.Survival.KaplanMeier.Basic

/-!
# Kaplan–Meier ARL & ADD Estimators, Support Endpoints, and Bias Decompositions

This module formalizes the Kaplan–Meier ARL and ADD estimators (`KM-ARL` and `KM-ADD`), sample
horizons (`maxObservedTime`), support upper endpoints (`cdfUpperEdge`), total / finite-sample /
truncation bias decompositions, negative tail-integral truncation bias formulas, and the restricted
survival variance estimator from Section 3, Section 4, and Appendix D.4 of Miyagawa and Ebihara,
*Accurate Evaluation of Quickest Changepoint Detectors via Non-parametric Survival Analysis*
(`arXiv:2605.18798v1`), proved under standard Lean axioms.

## Main declarations

- `kmArlSampleSurvival`, `kmArlSampleSurvivalLe`, `kmArlEstimator`, `kmArlEstimatorLe`,
  `maxObservedTime`, `kmArlTarget`: sample and population KM-ARL survival curves and estimators.
- `kmAddSampleSurvival`, `kmAddSampleSurvivalLe`, `kmAddEstimator`, `kmAddEstimatorLe`,
  `kmAddFilteredEstimator`, `kmAddTarget`: sample and population KM-ADD survival curves and
  estimators.
- `cdfUpperEdge`, `nonnegCdfUpperEdge`, `cdf_cdfUpperEdge_eq_one`, `ae_le_cdfUpperEdge`,
  `cdf_lt_one_of_lt_cdfUpperEdge`: least upper bound of CDF support ($T_{\max}^*$,
  $\Delta T_{\max}^*$, $t_F$, $t_H$) and right-continuity / almost-everywhere support bounds.
- `kmArlTotalBias`, `kmArlFiniteSampleBias`, `kmArlTruncationBias`, `lbArlTruncationBias`,
  `kmAddTotalBias`, `kmAddFiniteSampleBias`, `kmAddTruncationBias`, `lbAddTruncationBias`,
  `kmArlTotalBias_eq_add`, `kmAddTotalBias_eq_add`, `kmArlTruncationBias_eq_neg_tail_integral`,
  `kmAddTruncationBias_eq_neg_tail_integral`: bias definitions, additive decompositions, and
  negative tail-integral identities.
- `kmArlRestrictedVariance`, `kmArlRestrictedVariance_nonneg`: Appendix D.4 restricted survival
  variance estimator $\hat{V} = 2\int_0^a t\,\hat{S}(t)\,\mathrm{d}t - (\int_0^a \hat{S}(t)\,
  \mathrm{d}t)^2$ and its nonnegativity.

## Source correspondence

- `_main.tex` (Section 3, lines 436–476; Section 4, lines 506–622;
  Appendix D.4, lines 2158–2166), `arXiv:2605.18798v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_18798

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Section 3: Sample and Population KM-ARL / KM-ADD Estimators -/

/-- Sample Kaplan–Meier survival curve $\hat{S}^{\mathrm{ARL}}(t)$ for detection times `τ` and
censoring times `C` under the strict indicator $\delta_i = \mathbf{1}_{\{\tau_i < C_i\}}$. -/
noncomputable def kmArlSampleSurvival {ι : Type*} [Fintype ι] (τ C : ι → ℝ) (t : ℝ) : ℝ :=
  ProbabilityTheory.kaplanMeier (fun i ↦ min (τ i) (C i)) (fun i ↦ decide (τ i < C i)) t

/-- Definitional expansion of `kmArlSampleSurvival`. -/
theorem kmArlSampleSurvival_def {ι : Type*} [Fintype ι] (τ C : ι → ℝ) (t : ℝ) :
    kmArlSampleSurvival τ C t =
      ProbabilityTheory.kaplanMeier (fun i ↦ min (τ i) (C i)) (fun i ↦ decide (τ i < C i)) t := by
  rfl

/-- Sample Kaplan–Meier survival curve $\hat{S}^{\mathrm{ARL}}_{\le}(t)$ under the weak event
indicator $\Delta_i = \mathbf{1}_{\{\tau_i \le C_i\}}$. -/
noncomputable def kmArlSampleSurvivalLe {ι : Type*} [Fintype ι] (τ C : ι → ℝ) (t : ℝ) : ℝ :=
  ProbabilityTheory.kaplanMeier (fun i ↦ min (τ i) (C i)) (fun i ↦ decide (τ i ≤ C i)) t

/-- Definitional expansion of `kmArlSampleSurvivalLe`. -/
theorem kmArlSampleSurvivalLe_def {ι : Type*} [Fintype ι] (τ C : ι → ℝ) (t : ℝ) :
    kmArlSampleSurvivalLe τ C t =
      ProbabilityTheory.kaplanMeier (fun i ↦ min (τ i) (C i)) (fun i ↦ decide (τ i ≤ C i)) t := by
  rfl

/-- Without exact ties between detection and censoring times (`∀ i, τ i ≠ C i`), the strict (`<`)
and weak (`≤`) Kaplan–Meier survival curves coincide identically. -/
theorem kmArlSampleSurvival_eq_le_of_ne {ι : Type*} [Fintype ι] {τ C : ι → ℝ}
    (hne : ∀ i, τ i ≠ C i) (t : ℝ) :
    kmArlSampleSurvival τ C t = kmArlSampleSurvivalLe τ C t := by
  rw [kmArlSampleSurvival_def, kmArlSampleSurvivalLe_def]
  congr 1; ext i; simp [le_iff_lt_or_eq, hne i]

/-- Under the weak indicator `τ i ≤ C i`, the uncensored event count at `u` counts sequences with
`τ i = u` and `τ i ≤ C i`. -/
theorem eventCountAt_min_le_eq {ι : Type*} [Fintype ι] (τ C : ι → ℝ) (u : ℝ) :
    ProbabilityTheory.eventCountAt (fun i ↦ min (τ i) (C i)) (fun i ↦ decide (τ i ≤ C i)) u =
      (Finset.univ.filter fun i ↦ τ i = u ∧ τ i ≤ C i).card := by
  rw [ProbabilityTheory.eventCountAt_def]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
  exact ⟨fun ⟨hmin, hle⟩ ↦ ⟨by rwa [min_eq_left hle] at hmin, hle⟩,
    fun ⟨hτ, hle⟩ ↦ ⟨by rw [min_eq_left hle, hτ], hle⟩⟩

/-- Sample KM-ARL estimator
$\hat{\mu}_T^{\mathrm{(KM)}}(a) = \int_{(0, a]} \hat{S}^{\mathrm{ARL}}(t)\,\mathrm{d}t$. -/
noncomputable def kmArlEstimator {ι : Type*} [Fintype ι] (τ C : ι → ℝ) (a : ℝ) : ℝ :=
  ∫ t in Set.Ioc 0 a, kmArlSampleSurvival τ C t

/-- Definitional expansion of `kmArlEstimator`. -/
theorem kmArlEstimator_def {ι : Type*} [Fintype ι] (τ C : ι → ℝ) (a : ℝ) :
    kmArlEstimator τ C a = ∫ t in Set.Ioc 0 a, kmArlSampleSurvival τ C t := by
  rfl

/-- Sample KM-ARL estimator under the weak indicator
$\Delta_i = \mathbf{1}_{\{\tau_i \le C_i\}}$. -/
noncomputable def kmArlEstimatorLe {ι : Type*} [Fintype ι] (τ C : ι → ℝ) (a : ℝ) : ℝ :=
  ∫ t in Set.Ioc 0 a, kmArlSampleSurvivalLe τ C t

/-- Definitional expansion of `kmArlEstimatorLe`. -/
theorem kmArlEstimatorLe_def {ι : Type*} [Fintype ι] (τ C : ι → ℝ) (a : ℝ) :
    kmArlEstimatorLe τ C a = ∫ t in Set.Ioc 0 a, kmArlSampleSurvivalLe τ C t := by
  rfl

/-- For nonpositive upper integration limit `a ≤ 0`, `kmArlEstimator` vanishes. -/
theorem kmArlEstimator_of_nonpos {ι : Type*} [Fintype ι] (τ C : ι → ℝ) {a : ℝ} (ha : a ≤ 0) :
    kmArlEstimator τ C a = 0 := by
  rw [kmArlEstimator_def, Set.Ioc_eq_empty (not_lt.mpr ha), setIntegral_empty]

/-- At horizon `0`, `kmArlEstimator` evaluates to `0`. -/
@[simp, grind =]
theorem kmArlEstimator_zero {ι : Type*} [Fintype ι] (τ C : ι → ℝ) :
    kmArlEstimator τ C 0 = 0 :=
  kmArlEstimator_of_nonpos τ C le_rfl

/-- Without ties (`∀ i, τ i ≠ C i`), `kmArlEstimator` and `kmArlEstimatorLe` agree. -/
theorem kmArlEstimator_eq_le_of_ne {ι : Type*} [Fintype ι] {τ C : ι → ℝ}
    (hne : ∀ i, τ i ≠ C i) (a : ℝ) :
    kmArlEstimator τ C a = kmArlEstimatorLe τ C a := by
  simp only [kmArlEstimator_def, kmArlEstimatorLe_def, kmArlSampleSurvival_eq_le_of_ne hne]

/-- Interval-integral representation $\hat{\mu}_T^{\mathrm{(KM)}}(a) = \int_0^a
\hat{S}^{\mathrm{ARL}}(t)\,\mathrm{d}t$ for `0 ≤ a`. -/
theorem kmArlEstimator_eq_intervalIntegral {ι : Type*} [Fintype ι] (τ C : ι → ℝ) {a : ℝ}
    (ha : 0 ≤ a) :
    kmArlEstimator τ C a = ∫ t in (0 : ℝ)..a, kmArlSampleSurvival τ C t := by
  rw [kmArlEstimator_def, intervalIntegral.integral_of_le ha]

/-- Closed-interval set-integral representation of `kmArlEstimator`. -/
theorem kmArlEstimator_eq_setIntegral_Icc {ι : Type*} [Fintype ι] (τ C : ι → ℝ) (a : ℝ) :
    kmArlEstimator τ C a = ∫ t in Set.Icc 0 a, kmArlSampleSurvival τ C t := by
  rw [kmArlEstimator_def, MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- Interval-integral representation of `kmArlEstimatorLe` for `0 ≤ a`. -/
theorem kmArlEstimatorLe_eq_intervalIntegral {ι : Type*} [Fintype ι] (τ C : ι → ℝ) {a : ℝ}
    (ha : 0 ≤ a) :
    kmArlEstimatorLe τ C a = ∫ t in (0 : ℝ)..a, kmArlSampleSurvivalLe τ C t := by
  rw [kmArlEstimatorLe_def, intervalIntegral.integral_of_le ha]

/-- Closed-interval set-integral representation of `kmArlEstimatorLe`. -/
theorem kmArlEstimatorLe_eq_setIntegral_Icc {ι : Type*} [Fintype ι] (τ C : ι → ℝ) (a : ℝ) :
    kmArlEstimatorLe τ C a = ∫ t in Set.Icc 0 a, kmArlSampleSurvivalLe τ C t := by
  rw [kmArlEstimatorLe_def, MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- Practical maximum observed time $T_{\max} = \max_i \min\{\tau_i, C_i\}$ on a nonempty sample. -/
noncomputable def maxObservedTime {ι : Type*} [Fintype ι] [Nonempty ι] (τ C : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ min (τ i) (C i))

/-- Definitional expansion of `maxObservedTime`. -/
theorem maxObservedTime_def {ι : Type*} [Fintype ι] [Nonempty ι] (τ C : ι → ℝ) :
    maxObservedTime τ C = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ min (τ i) (C i)) := by
  rfl

/-- Every sample observation `min (τ i) (C i)` is bounded above by `maxObservedTime τ C`. -/
theorem min_le_maxObservedTime {ι : Type*} [Fintype ι] [Nonempty ι] (τ C : ι → ℝ) (i : ι) :
    min (τ i) (C i) ≤ maxObservedTime τ C :=
  Finset.le_sup' (fun j ↦ min (τ j) (C j)) (Finset.mem_univ i)

/-- Beyond `maxObservedTime τ C`, no further jumps occur and `kmArlSampleSurvival` is constant. -/
theorem kmArlSampleSurvival_eq_of_maxObservedTime_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (τ C : ι → ℝ) {t : ℝ} (ht : maxObservedTime τ C ≤ t) :
    kmArlSampleSurvival τ C t = kmArlSampleSurvival τ C (maxObservedTime τ C) := by
  rw [kmArlSampleSurvival_def, kmArlSampleSurvival_def,
    ProbabilityTheory.kaplanMeier_def, ProbabilityTheory.kaplanMeier_def]
  have hfilt : ∀ x, maxObservedTime τ C ≤ x →
      (ProbabilityTheory.eventTimeFinset (fun i ↦ min (τ i) (C i))
        (fun i ↦ decide (τ i < C i))).filter (· ≤ x) =
      ProbabilityTheory.eventTimeFinset (fun i ↦ min (τ i) (C i))
        (fun i ↦ decide (τ i < C i)) := by
    intro x hx
    rw [Finset.filter_eq_self]
    intro u hu
    rcases ProbabilityTheory.mem_eventTimeFinset_iff.mp hu with ⟨i, _, rfl⟩
    exact (min_le_maxObservedTime τ C i).trans hx
  rw [hfilt t ht, hfilt _ le_rfl]

/-- When all observations are censored (`∀ i, C i ≤ τ i`), `kmArlSampleSurvival` equals `1`
everywhere and `kmArlEstimator τ C a = a` for `0 ≤ a`. -/
theorem kmArlEstimator_eq_of_forall_censored {ι : Type*} [Fintype ι] {τ C : ι → ℝ}
    (hcens : ∀ i, C i ≤ τ i) {a : ℝ} (ha : 0 ≤ a) :
    kmArlEstimator τ C a = a := by
  have hsurv : ∀ t, kmArlSampleSurvival τ C t = 1 := by
    intro t
    rw [kmArlSampleSurvival_def]
    have hδ : (fun i ↦ decide (τ i < C i)) = fun _ ↦ false := by
      ext i; simp [not_lt.mpr (hcens i)]
    rw [hδ, ProbabilityTheory.kaplanMeier_false]
  simp [kmArlEstimator_def, hsurv, Real.volume_real_Ioc_of_le ha]

/-- When all sequences attaining `maxObservedTime τ C` are uncensored detections, the KM survival
curve vanishes identically on `[maxObservedTime τ C, ∞)`. -/
theorem kmArlSampleSurvival_eq_zero_of_maxObservedTime_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {τ C : ι → ℝ}
    (hdet : ∀ i, min (τ i) (C i) = maxObservedTime τ C → τ i < C i)
    {t : ℝ} (ht : maxObservedTime τ C ≤ t) :
    kmArlSampleSurvival τ C t = 0 := by
  let Z : ι → ℝ := fun i ↦ min (τ i) (C i)
  let δ : ι → Bool := fun i ↦ decide (τ i < C i)
  let M := maxObservedTime τ C
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty Z
  have hM_mem : M ∈ (ProbabilityTheory.eventTimeFinset Z δ).filter (· ≤ t) := by
    rw [Finset.mem_filter]
    refine ⟨ProbabilityTheory.mem_eventTimeFinset_iff.mpr ⟨i₀, ?_, hi₀.symm⟩, ht⟩
    simp [δ, hdet i₀ hi₀.symm]
  have h_eq_counts : ProbabilityTheory.eventCountAt Z δ M = ProbabilityTheory.atRiskCount Z M := by
    rw [ProbabilityTheory.eventCountAt_def, ProbabilityTheory.atRiskCount_def]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hZ, _⟩; exact hZ.ge
    · intro hle
      have hZ : Z i = M := le_antisymm (min_le_maxObservedTime τ C i) hle
      exact ⟨hZ, by simp [δ, hdet i hZ]⟩
  have hpos : (0 : ℝ) < (ProbabilityTheory.atRiskCount Z M : ℝ) := by
    exact_mod_cast ProbabilityTheory.atRiskCount_pos_of_mem_eventTimeFinset
      (Finset.mem_of_mem_filter M hM_mem)
  rw [kmArlSampleSurvival_def, ProbabilityTheory.kaplanMeier_def]
  refine Finset.prod_eq_zero hM_mem ?_
  rw [h_eq_counts, div_self hpos.ne', sub_self]

private lemma integrableOn_kmArlSampleSurvival {ι : Type*} [Fintype ι] (τ C : ι → ℝ) (a b : ℝ) :
    IntegrableOn (kmArlSampleSurvival τ C) (Set.Ioc a b) := by
  have h_eq : kmArlSampleSurvival τ C =
      ProbabilityTheory.kaplanMeier (fun i ↦ min (τ i) (C i)) (fun i ↦ decide (τ i < C i)) := by
    ext x; exact kmArlSampleSurvival_def τ C x
  rw [h_eq]
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    (ProbabilityTheory.antitone_kaplanMeier _ _).measurable.aestronglyMeasurable 1 ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (ProbabilityTheory.kaplanMeier_nonneg _ _ x)]
  exact ProbabilityTheory.kaplanMeier_le_one _ _ x

/-- When all sequences attaining `maxObservedTime τ C` (with `0 ≤ maxObservedTime τ C`) are
uncensored detections, extrapolating `a ≥ maxObservedTime τ C` leaves `kmArlEstimator` unchanged. -/
theorem kmArlEstimator_eq_of_maxObservedTime_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {τ C : ι → ℝ} (hM : 0 ≤ maxObservedTime τ C)
    (hdet : ∀ i, min (τ i) (C i) = maxObservedTime τ C → τ i < C i)
    {a : ℝ} (ha : maxObservedTime τ C ≤ a) :
    kmArlEstimator τ C a = kmArlEstimator τ C (maxObservedTime τ C) := by
  have hcont := integrableOn_kmArlSampleSurvival τ C 0 (maxObservedTime τ C)
  have hint2 := integrableOn_kmArlSampleSurvival τ C (maxObservedTime τ C) a
  have hzero : ∫ t in Set.Ioc (maxObservedTime τ C) a, kmArlSampleSurvival τ C t = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
      kmArlSampleSurvival_eq_zero_of_maxObservedTime_le hdet ht.1.le
  have hunion : Set.Ioc 0 a = Set.Ioc 0 (maxObservedTime τ C) ∪ Set.Ioc (maxObservedTime τ C) a :=
    (Set.Ioc_union_Ioc_eq_Ioc hM ha).symm
  have hdisj : Disjoint (Set.Ioc 0 (maxObservedTime τ C)) (Set.Ioc (maxObservedTime τ C) a) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_le_of_gt hx2.1 hx1.2
  rw [kmArlEstimator_def, kmArlEstimator_def, hunion,
    setIntegral_union hdisj measurableSet_Ioc hcont hint2, hzero, add_zero]

/-- Population KM-ARL target $\mu_T^{\mathrm{(KM)}}(a) = \int_{(0, a]} S^{\mathrm{ARL}}(t)
\,\mathrm{d}t$, equal to the restricted mean survival time of pre-change detection points. -/
noncomputable def kmArlTarget {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : Ω → ℝ)
    (ν : Ω → WithTop ℝ) (a : ℝ) : ℝ :=
  ProbabilityTheory.rmst ((preChangeCond P ν).map τ) a

/-- Definitional expansion of `kmArlTarget`. -/
theorem kmArlTarget_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : Ω → ℝ)
    (ν : Ω → WithTop ℝ) (a : ℝ) :
    kmArlTarget P τ ν a = ProbabilityTheory.rmst ((preChangeCond P ν).map τ) a := by
  rfl

/-- At horizon `0`, `kmArlTarget` vanishes. -/
@[simp, grind =]
theorem kmArlTarget_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : Ω → ℝ)
    (ν : Ω → WithTop ℝ) : kmArlTarget P τ ν 0 = 0 := by
  simp [kmArlTarget_def]

/-- Integral representation
$\mu_T^{\mathrm{(KM)}}(a) = \int_{(0, a]} S^{\mathrm{ARL}}(t)\,\mathrm{d}t$. -/
theorem kmArlTarget_eq_integral_arlSurvival {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ : Ω → ℝ) (ν : Ω → WithTop ℝ) (a : ℝ) :
    kmArlTarget P τ ν a = ∫ t in Set.Ioc 0 a, arlSurvival P τ ν t := by
  rw [kmArlTarget_def, ProbabilityTheory.rmst_def]
  congr 1; ext t; exact (arlSurvival_def P τ ν t).symm

/-- Sample Kaplan–Meier survival curve $\hat{S}^{\mathrm{ADD}}(t)$ for valid post-change detection
delays `Δτ` and delay horizons `C_add` under $\delta_i = \mathbf{1}_{\{\Delta\tau_i < C_i\}}$. -/
noncomputable def kmAddSampleSurvival {ι : Type*} [Fintype ι] (Δτ C_add : ι → ℝ) (t : ℝ) : ℝ :=
  ProbabilityTheory.kaplanMeier
    (fun i ↦ min (Δτ i) (C_add i)) (fun i ↦ decide (Δτ i < C_add i)) t

/-- Definitional expansion of `kmAddSampleSurvival`. -/
theorem kmAddSampleSurvival_def {ι : Type*} [Fintype ι] (Δτ C_add : ι → ℝ) (t : ℝ) :
    kmAddSampleSurvival Δτ C_add t =
      ProbabilityTheory.kaplanMeier
        (fun i ↦ min (Δτ i) (C_add i)) (fun i ↦ decide (Δτ i < C_add i)) t := by
  rfl

/-- Sample Kaplan–Meier survival curve $\hat{S}^{\mathrm{ADD}}_{\le}(t)$ under weak indicator
$\Delta_i = \mathbf{1}_{\{\Delta\tau_i \le C_i\}}$. -/
noncomputable def kmAddSampleSurvivalLe {ι : Type*} [Fintype ι] (Δτ C_add : ι → ℝ) (t : ℝ) : ℝ :=
  ProbabilityTheory.kaplanMeier
    (fun i ↦ min (Δτ i) (C_add i)) (fun i ↦ decide (Δτ i ≤ C_add i)) t

/-- Definitional expansion of `kmAddSampleSurvivalLe`. -/
theorem kmAddSampleSurvivalLe_def {ι : Type*} [Fintype ι] (Δτ C_add : ι → ℝ) (t : ℝ) :
    kmAddSampleSurvivalLe Δτ C_add t =
      ProbabilityTheory.kaplanMeier
        (fun i ↦ min (Δτ i) (C_add i)) (fun i ↦ decide (Δτ i ≤ C_add i)) t := by
  rfl

/-- `kmAddSampleSurvival` has the same functional form as `kmArlSampleSurvival`. -/
theorem kmAddSampleSurvival_eq_kmArlSampleSurvival {ι : Type*} [Fintype ι] (Δτ C_add : ι → ℝ)
    (t : ℝ) : kmAddSampleSurvival Δτ C_add t = kmArlSampleSurvival Δτ C_add t := by
  rfl

/-- Sample KM-ADD estimator $\hat{M}_T^{\mathrm{(KM)}}(b) = \int_{(0, b]} \hat{S}^{\mathrm{ADD}}(t)
\,\mathrm{d}t$ on a sample of valid post-change sequences. -/
noncomputable def kmAddEstimator {ι : Type*} [Fintype ι] (Δτ C_add : ι → ℝ) (b : ℝ) : ℝ :=
  ∫ t in Set.Ioc 0 b, kmAddSampleSurvival Δτ C_add t

/-- Definitional expansion of `kmAddEstimator`. -/
theorem kmAddEstimator_def {ι : Type*} [Fintype ι] (Δτ C_add : ι → ℝ) (b : ℝ) :
    kmAddEstimator Δτ C_add b = ∫ t in Set.Ioc 0 b, kmAddSampleSurvival Δτ C_add t := by
  rfl

/-- Sample KM-ADD estimator under the weak indicator
$\Delta_i = \mathbf{1}_{\{\Delta\tau_i \le C_i\}}$. -/
noncomputable def kmAddEstimatorLe {ι : Type*} [Fintype ι] (Δτ C_add : ι → ℝ) (b : ℝ) : ℝ :=
  ∫ t in Set.Ioc 0 b, kmAddSampleSurvivalLe Δτ C_add t

/-- Definitional expansion of `kmAddEstimatorLe`. -/
theorem kmAddEstimatorLe_def {ι : Type*} [Fintype ι] (Δτ C_add : ι → ℝ) (b : ℝ) :
    kmAddEstimatorLe Δτ C_add b = ∫ t in Set.Ioc 0 b, kmAddSampleSurvivalLe Δτ C_add t := by
  rfl

/-- `kmAddEstimator` has the same functional form as `kmArlEstimator`. -/
theorem kmAddEstimator_eq_kmArlEstimator {ι : Type*} [Fintype ι] (Δτ C_add : ι → ℝ) (b : ℝ) :
    kmAddEstimator Δτ C_add b = kmArlEstimator Δτ C_add b := by
  rfl

/-- At horizon `0`, `kmAddEstimator` vanishes. -/
@[simp, grind =]
theorem kmAddEstimator_zero {ι : Type*} [Fintype ι] (Δτ C_add : ι → ℝ) :
    kmAddEstimator Δτ C_add 0 = 0 :=
  kmArlEstimator_zero Δτ C_add

/-- Interval-integral representation of `kmAddEstimator` for `0 ≤ b`. -/
theorem kmAddEstimator_eq_intervalIntegral {ι : Type*} [Fintype ι] (Δτ C_add : ι → ℝ) {b : ℝ}
    (hb : 0 ≤ b) :
    kmAddEstimator Δτ C_add b = ∫ t in (0 : ℝ)..b, kmAddSampleSurvival Δτ C_add t :=
  kmArlEstimator_eq_intervalIntegral Δτ C_add hb

/-- Closed-interval set-integral representation of `kmAddEstimator`. -/
theorem kmAddEstimator_eq_setIntegral_Icc {ι : Type*} [Fintype ι] (Δτ C_add : ι → ℝ) (b : ℝ) :
    kmAddEstimator Δτ C_add b = ∫ t in Set.Icc 0 b, kmAddSampleSurvival Δτ C_add t :=
  kmArlEstimator_eq_setIntegral_Icc Δτ C_add b

/-- Full-dataset KM-ADD estimator filtering a mixed dataset `(τ, T, ν)` to valid post-change
sequences `{i // ν i < ⊤ ∧ 0 ≤ detectionDelay τ ν i}`. -/
noncomputable def kmAddFilteredEstimator {ι : Type*} [Fintype ι] (τ T : ι → ℝ)
    (ν : ι → WithTop ℝ) (b : ℝ) : ℝ :=
  kmAddEstimator
    (fun j : {i : ι // ν i < ⊤ ∧ 0 ≤ detectionDelay τ ν i} ↦ detectionDelay τ ν j.1)
    (fun j : {i : ι // ν i < ⊤ ∧ 0 ≤ detectionDelay τ ν i} ↦ delayHorizon T ν j.1) b

/-- Definitional expansion of `kmAddFilteredEstimator`. -/
theorem kmAddFilteredEstimator_def {ι : Type*} [Fintype ι] (τ T : ι → ℝ)
    (ν : ι → WithTop ℝ) (b : ℝ) :
    kmAddFilteredEstimator τ T ν b =
      kmAddEstimator
        (fun j : {i : ι // ν i < ⊤ ∧ 0 ≤ detectionDelay τ ν i} ↦ detectionDelay τ ν j.1)
        (fun j : {i : ι // ν i < ⊤ ∧ 0 ≤ detectionDelay τ ν i} ↦ delayHorizon T ν j.1) b := by
  rfl

/-- Population KM-ADD target $M_T^{\mathrm{(KM)}}(b) = \int_{(0, b]} S^{\mathrm{ADD}}(t)
\,\mathrm{d}t$, equal to the restricted mean survival time of valid detection delays. -/
noncomputable def kmAddTarget {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : Ω → ℝ)
    (ν : Ω → WithTop ℝ) (b : ℝ) : ℝ :=
  ProbabilityTheory.rmst ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) b

/-- Definitional expansion of `kmAddTarget`. -/
theorem kmAddTarget_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : Ω → ℝ)
    (ν : Ω → WithTop ℝ) (b : ℝ) :
    kmAddTarget P τ ν b =
      ProbabilityTheory.rmst ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) b := by
  rfl

/-- At horizon `0`, `kmAddTarget` vanishes. -/
@[simp, grind =]
theorem kmAddTarget_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : Ω → ℝ)
    (ν : Ω → WithTop ℝ) : kmAddTarget P τ ν 0 = 0 := by
  simp [kmAddTarget_def]

/-- Integral representation
$M_T^{\mathrm{(KM)}}(b) = \int_{(0, b]} S^{\mathrm{ADD}}(t)\,\mathrm{d}t$. -/
theorem kmAddTarget_eq_integral_addSurvival {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ : Ω → ℝ) (ν : Ω → WithTop ℝ) (b : ℝ) :
    kmAddTarget P τ ν b = ∫ t in Set.Ioc 0 b, addSurvival P τ ν t := by
  rw [kmAddTarget_def, ProbabilityTheory.rmst_def]
  congr 1; ext t; exact (addSurvival_def P τ ν t).symm

/-! ### Section 4 & Appendix D.4: Support Endpoints, Bias Decompositions, and Restricted Variance -/

/-- Upper support endpoint $\inf\{t \in \mathbb{R} \mid F_\mu(t) = 1\}$ of the CDF of `μ`. -/
noncomputable def cdfUpperEdge (μ : Measure ℝ) : ℝ :=
  sInf {t : ℝ | ProbabilityTheory.cdf μ t = 1}

/-- Definitional expansion of `cdfUpperEdge`. -/
theorem cdfUpperEdge_def (μ : Measure ℝ) :
    cdfUpperEdge μ = sInf {t : ℝ | ProbabilityTheory.cdf μ t = 1} := by
  rfl

/-- Non-negative upper support endpoint $\inf\{t \in \mathbb{R}_{\ge 0} \mid F_\mu(t) = 1\}$. -/
noncomputable def nonnegCdfUpperEdge (μ : Measure ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ ProbabilityTheory.cdf μ t = 1}

/-- Definitional expansion of `nonnegCdfUpperEdge`. -/
theorem nonnegCdfUpperEdge_def (μ : Measure ℝ) :
    nonnegCdfUpperEdge μ = sInf {t : ℝ | 0 ≤ t ∧ ProbabilityTheory.cdf μ t = 1} := by
  rfl

/-- For every measure `μ` on `ℝ`, `{t : ℝ | cdf μ t = 1}` is bounded below since `cdf μ → 0`
at `-∞`. -/
theorem bddBelow_setOf_cdf_eq_one (μ : Measure ℝ) :
    BddBelow {t : ℝ | ProbabilityTheory.cdf μ t = 1} := by
  have hev : ∀ᶠ t in atBot, ProbabilityTheory.cdf μ t < 1 :=
    (ProbabilityTheory.tendsto_cdf_atBot (μ := μ)).eventually (Iio_mem_nhds zero_lt_one)
  rcases Filter.eventually_atBot.mp hev with ⟨M, hM⟩
  refine ⟨M, fun t ht ↦ ?_⟩
  by_contra hlt
  exact (hM t (le_of_lt (not_le.mp hlt))).ne ht

/-- The non-negative unit-CDF set `{t : ℝ | 0 ≤ t ∧ cdf μ t = 1}` is bounded below by `0`. -/
theorem bddBelow_setOf_nonneg_cdf_eq_one (μ : Measure ℝ) :
    BddBelow {t : ℝ | 0 ≤ t ∧ ProbabilityTheory.cdf μ t = 1} :=
  ⟨0, fun _ ht ↦ ht.1⟩

/-- `nonnegCdfUpperEdge μ` is always non-negative. -/
theorem nonnegCdfUpperEdge_nonneg (μ : Measure ℝ) : 0 ≤ nonnegCdfUpperEdge μ := by
  rw [nonnegCdfUpperEdge_def]
  by_cases h : {t : ℝ | 0 ≤ t ∧ ProbabilityTheory.cdf μ t = 1}.Nonempty
  · exact le_csInf h fun _ ht ↦ ht.1
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sInf_empty]

/-- For a probability measure supported on `[0, ∞)` (`μ (Set.Iio 0) = 0`), `cdfUpperEdge` and
`nonnegCdfUpperEdge` coincide. -/
theorem cdfUpperEdge_eq_nonnegCdfUpperEdge {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) :
    cdfUpperEdge μ = nonnegCdfUpperEdge μ := by
  rw [cdfUpperEdge_def, nonnegCdfUpperEdge_def]
  congr 1; ext t
  constructor
  · intro ht
    refine ⟨?_, ht⟩
    by_contra hneg
    have hle : ProbabilityTheory.cdf μ t ≤ 0 := by
      rw [ProbabilityTheory.cdf_eq_real]
      calc μ.real (Set.Iic t) ≤ μ.real (Set.Iio 0) :=
            measureReal_mono (fun x hx ↦ lt_of_le_of_lt hx (not_le.mp hneg))
        _ = 0 := by simp [measureReal_def, h0]
    change ProbabilityTheory.cdf μ t = 1 at ht
    linarith
  · exact And.right

/-- For a probability measure with `μ (Set.Iio 0) = 0`, `0 ≤ cdfUpperEdge μ`. -/
theorem cdfUpperEdge_nonneg_of_measure_Iio_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) : 0 ≤ cdfUpperEdge μ := by
  rw [cdfUpperEdge_eq_nonnegCdfUpperEdge h0]
  exact nonnegCdfUpperEdge_nonneg μ

/-- Right-continuity of `cdf μ` implies `cdf μ (cdfUpperEdge μ) = 1` whenever `{t | cdf μ t = 1}`
is nonempty. -/
theorem cdf_cdfUpperEdge_eq_one {μ : Measure ℝ}
    (hne : {t : ℝ | ProbabilityTheory.cdf μ t = 1}.Nonempty) :
    ProbabilityTheory.cdf μ (cdfUpperEdge μ) = 1 := by
  let S := {t : ℝ | ProbabilityTheory.cdf μ t = 1}
  have hbdd : BddBelow S := bddBelow_setOf_cdf_eq_one μ
  have hclos : cdfUpperEdge μ ∈ closure S := csInf_mem_closure hne hbdd
  have : (𝓝[S] (cdfUpperEdge μ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hclos
  have hsub : S ⊆ Set.Ici (cdfUpperEdge μ) := fun _ ht ↦ csInf_le hbdd ht
  have htend₁ : Tendsto (ProbabilityTheory.cdf μ) (𝓝[S] (cdfUpperEdge μ))
      (𝓝 (ProbabilityTheory.cdf μ (cdfUpperEdge μ))) :=
    ((ProbabilityTheory.cdf μ).right_continuous (cdfUpperEdge μ)).mono_left
      (nhdsWithin_mono _ hsub)
  have htend₂ : Tendsto (ProbabilityTheory.cdf μ) (𝓝[S] (cdfUpperEdge μ)) (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun _ ht ↦ ht.symm)
  exact tendsto_nhds_unique htend₁ htend₂

/-- When `{t | cdf μ t = 1}` is nonempty on a probability measure `μ`, `x ≤ cdfUpperEdge μ`
holds `μ`-almost everywhere. -/
theorem ae_le_cdfUpperEdge {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hne : {t : ℝ | ProbabilityTheory.cdf μ t = 1}.Nonempty) :
    ∀ᵐ x ∂μ, x ≤ cdfUpperEdge μ := by
  have hsurv : ProbabilityTheory.survivalFun μ (cdfUpperEdge μ) = 0 := by
    rw [ProbabilityTheory.survivalFun_def, cdf_cdfUpperEdge_eq_one hne, sub_self]
  rw [ProbabilityTheory.survivalFun_eq_measureReal_Ioi, measureReal_eq_zero_iff] at hsurv
  rw [ae_iff]
  have h_eq : {x : ℝ | ¬ x ≤ cdfUpperEdge μ} = Set.Ioi (cdfUpperEdge μ) := by
    ext x; simp [not_le]
  rwa [h_eq]

/-- Strictly below `cdfUpperEdge μ`, `cdf μ t < 1`. -/
theorem cdf_lt_one_of_lt_cdfUpperEdge {μ : Measure ℝ}
    {t : ℝ} (ht : t < cdfUpperEdge μ) :
    ProbabilityTheory.cdf μ t < 1 := by
  refine lt_of_le_of_ne (ProbabilityTheory.cdf_le_one (μ := μ) t) fun heq ↦ ?_
  exact not_le_of_gt ht (csInf_le (bddBelow_setOf_cdf_eq_one μ) heq)

/-- Total estimation bias $\mathcal{B}(\hat{\mu}_T^{\mathrm{(KM)}}) =
\mathbb{E}[\hat{\mu}_T^{\mathrm{(KM)}}] - \mu_\infty$ of KM-ARL. -/
noncomputable def kmArlTotalBias {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (P : Measure Ω) (τ_s C_s : ι → Ω → ℝ) (τ : Ω → ℝ) (ν : Ω → WithTop ℝ) (a : ℝ) : ℝ :=
  (∫ ω, kmArlEstimator (fun i ↦ τ_s i ω) (fun i ↦ C_s i ω) a ∂P) - arlTrue P τ ν

/-- Definitional expansion of `kmArlTotalBias`. -/
theorem kmArlTotalBias_def {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (P : Measure Ω) (τ_s C_s : ι → Ω → ℝ) (τ : Ω → ℝ) (ν : Ω → WithTop ℝ) (a : ℝ) :
    kmArlTotalBias P τ_s C_s τ ν a =
      (∫ ω, kmArlEstimator (fun i ↦ τ_s i ω) (fun i ↦ C_s i ω) a ∂P) - arlTrue P τ ν := by
  rfl

/-- Finite-sample bias $\mathcal{B}_{\mathrm{FS}}(\hat{\mu}_T^{\mathrm{(KM)}}) =
\mathbb{E}[\hat{\mu}_T^{\mathrm{(KM)}}] - \mu_T^{\mathrm{(KM)}}$ of KM-ARL. -/
noncomputable def kmArlFiniteSampleBias {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (P : Measure Ω) (τ_s C_s : ι → Ω → ℝ) (τ : Ω → ℝ) (ν : Ω → WithTop ℝ) (a : ℝ) : ℝ :=
  (∫ ω, kmArlEstimator (fun i ↦ τ_s i ω) (fun i ↦ C_s i ω) a ∂P) - kmArlTarget P τ ν a

/-- Definitional expansion of `kmArlFiniteSampleBias`. -/
theorem kmArlFiniteSampleBias_def {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (P : Measure Ω) (τ_s C_s : ι → Ω → ℝ) (τ : Ω → ℝ) (ν : Ω → WithTop ℝ) (a : ℝ) :
    kmArlFiniteSampleBias P τ_s C_s τ ν a =
      (∫ ω, kmArlEstimator (fun i ↦ τ_s i ω) (fun i ↦ C_s i ω) a ∂P) - kmArlTarget P τ ν a := by
  rfl

/-- Truncation bias $\mathcal{B}_{\mathrm{TR}}(\hat{\mu}_T^{\mathrm{(KM)}}) =
\mu_T^{\mathrm{(KM)}}(a) - \mu_\infty$ of KM-ARL. -/
noncomputable def kmArlTruncationBias {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : Ω → ℝ)
    (ν : Ω → WithTop ℝ) (a : ℝ) : ℝ :=
  kmArlTarget P τ ν a - arlTrue P τ ν

/-- Definitional expansion of `kmArlTruncationBias`. -/
theorem kmArlTruncationBias_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : Ω → ℝ)
    (ν : Ω → WithTop ℝ) (a : ℝ) :
    kmArlTruncationBias P τ ν a = kmArlTarget P τ ν a - arlTrue P τ ν := by
  rfl

/-- Truncation bias $\mathcal{B}_{\mathrm{TR}}(\hat{\mu}_T^{\mathrm{(LB)}}) =
\mu_T^{\mathrm{(LB)}} - \mu_\infty$ of the conventional LB-ARL estimator. -/
noncomputable def lbArlTruncationBias {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ T : Ω → ℝ) (ν : Ω → WithTop ℝ) : ℝ :=
  lbArlTarget P τ T ν - arlTrue P τ ν

/-- Definitional expansion of `lbArlTruncationBias`. -/
theorem lbArlTruncationBias_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ T : Ω → ℝ) (ν : Ω → WithTop ℝ) :
    lbArlTruncationBias P τ T ν = lbArlTarget P τ T ν - arlTrue P τ ν := by
  rfl

/-- Decomposition $\mathcal{B}(\hat{\mu}_T^{\mathrm{(KM)}}) =
\mathcal{B}_{\mathrm{FS}}(\hat{\mu}_T^{\mathrm{(KM)}}) +
\mathcal{B}_{\mathrm{TR}}(\hat{\mu}_T^{\mathrm{(KM)}})$. -/
theorem kmArlTotalBias_eq_add {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (P : Measure Ω) (τ_s C_s : ι → Ω → ℝ) (τ : Ω → ℝ) (ν : Ω → WithTop ℝ) (a : ℝ) :
    kmArlTotalBias P τ_s C_s τ ν a =
      kmArlFiniteSampleBias P τ_s C_s τ ν a + kmArlTruncationBias P τ ν a := by
  rw [kmArlTotalBias_def, kmArlFiniteSampleBias_def, kmArlTruncationBias_def]; ring

/-- Total estimation bias $\mathcal{B}(\hat{M}_T^{\mathrm{(KM)}}) =
\mathbb{E}[\hat{M}_T^{\mathrm{(KM)}}] - M_\infty$ of KM-ADD. -/
noncomputable def kmAddTotalBias {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (P : Measure Ω) (Δτ_s C_s : ι → Ω → ℝ) (τ : Ω → ℝ) (ν : Ω → WithTop ℝ) (b : ℝ) : ℝ :=
  (∫ ω, kmAddEstimator (fun i ↦ Δτ_s i ω) (fun i ↦ C_s i ω) b ∂P) - addTrue P τ ν

/-- Definitional expansion of `kmAddTotalBias`. -/
theorem kmAddTotalBias_def {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (P : Measure Ω) (Δτ_s C_s : ι → Ω → ℝ) (τ : Ω → ℝ) (ν : Ω → WithTop ℝ) (b : ℝ) :
    kmAddTotalBias P Δτ_s C_s τ ν b =
      (∫ ω, kmAddEstimator (fun i ↦ Δτ_s i ω) (fun i ↦ C_s i ω) b ∂P) - addTrue P τ ν := by
  rfl

/-- Finite-sample bias $\mathcal{B}_{\mathrm{FS}}(\hat{M}_T^{\mathrm{(KM)}}) =
\mathbb{E}[\hat{M}_T^{\mathrm{(KM)}}] - M_T^{\mathrm{(KM)}}$ of KM-ADD. -/
noncomputable def kmAddFiniteSampleBias {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (P : Measure Ω) (Δτ_s C_s : ι → Ω → ℝ) (τ : Ω → ℝ) (ν : Ω → WithTop ℝ) (b : ℝ) : ℝ :=
  (∫ ω, kmAddEstimator (fun i ↦ Δτ_s i ω) (fun i ↦ C_s i ω) b ∂P) - kmAddTarget P τ ν b

/-- Definitional expansion of `kmAddFiniteSampleBias`. -/
theorem kmAddFiniteSampleBias_def {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (P : Measure Ω) (Δτ_s C_s : ι → Ω → ℝ) (τ : Ω → ℝ) (ν : Ω → WithTop ℝ) (b : ℝ) :
    kmAddFiniteSampleBias P Δτ_s C_s τ ν b =
      (∫ ω, kmAddEstimator (fun i ↦ Δτ_s i ω) (fun i ↦ C_s i ω) b ∂P) - kmAddTarget P τ ν b := by
  rfl

/-- Truncation bias $\mathcal{B}_{\mathrm{TR}}(\hat{M}_T^{\mathrm{(KM)}}) =
M_T^{\mathrm{(KM)}}(b) - M_\infty$ of KM-ADD. -/
noncomputable def kmAddTruncationBias {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : Ω → ℝ)
    (ν : Ω → WithTop ℝ) (b : ℝ) : ℝ :=
  kmAddTarget P τ ν b - addTrue P τ ν

/-- Definitional expansion of `kmAddTruncationBias`. -/
theorem kmAddTruncationBias_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : Ω → ℝ)
    (ν : Ω → WithTop ℝ) (b : ℝ) :
    kmAddTruncationBias P τ ν b = kmAddTarget P τ ν b - addTrue P τ ν := by
  rfl

/-- Truncation bias $\mathcal{B}_{\mathrm{TR}}(\hat{M}_T^{\mathrm{(LB)}}) =
M_T^{\mathrm{(LB)}} - M_\infty$ of the conventional LB-ADD estimator. -/
noncomputable def lbAddTruncationBias {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ T : Ω → ℝ) (ν : Ω → WithTop ℝ) : ℝ :=
  lbAddTarget P τ T ν - addTrue P τ ν

/-- Definitional expansion of `lbAddTruncationBias`. -/
theorem lbAddTruncationBias_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ T : Ω → ℝ) (ν : Ω → WithTop ℝ) :
    lbAddTruncationBias P τ T ν = lbAddTarget P τ T ν - addTrue P τ ν := by
  rfl

/-- Decomposition $\mathcal{B}(\hat{M}_T^{\mathrm{(KM)}}) =
\mathcal{B}_{\mathrm{FS}}(\hat{M}_T^{\mathrm{(KM)}}) +
\mathcal{B}_{\mathrm{TR}}(\hat{M}_T^{\mathrm{(KM)}})$. -/
theorem kmAddTotalBias_eq_add {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (P : Measure Ω) (Δτ_s C_s : ι → Ω → ℝ) (τ : Ω → ℝ) (ν : Ω → WithTop ℝ) (b : ℝ) :
    kmAddTotalBias P Δτ_s C_s τ ν b =
      kmAddFiniteSampleBias P Δτ_s C_s τ ν b + kmAddTruncationBias P τ ν b := by
  rw [kmAddTotalBias_def, kmAddFiniteSampleBias_def, kmAddTruncationBias_def]; ring

/-- Negative tail-integral formula $\mathcal{B}_{\mathrm{TR}}(\hat{\mu}_T^{\mathrm{(KM)}}) =
-\int_a^\infty S^{\mathrm{ARL}}(t)\,\mathrm{d}t$ for `0 ≤ a`. -/
theorem kmArlTruncationBias_eq_neg_tail_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ} (hP : P {ω | ν ω = ⊤} ≠ 0)
    (hnn : ∀ᵐ ω ∂preChangeCond P ν, 0 ≤ τ ω) (hint : Integrable τ (preChangeCond P ν))
    {a : ℝ} (ha : 0 ≤ a) :
    kmArlTruncationBias P τ ν a = -∫ t in Set.Ioi a, arlSurvival P τ ν t := by
  have hprob : IsProbabilityMeasure (preChangeCond P ν) := by
    rw [preChangeCond_def]; exact cond_isProbabilityMeasure hP
  have hmap : IsProbabilityMeasure ((preChangeCond P ν).map τ) :=
    (Measure.isProbabilityMeasure_map_iff hint.aemeasurable).mpr hprob
  have hint_id : Integrable id ((preChangeCond P ν).map τ) :=
    (integrable_map_measure aestronglyMeasurable_id hint.aemeasurable).mpr hint
  have h_surv : arlSurvival P τ ν = ProbabilityTheory.survivalFun ((preChangeCond P ν).map τ) := by
    ext t; exact arlSurvival_def P τ ν t
  have h1 : IntegrableOn (arlSurvival P τ ν) (Set.Ioc 0 a) := by
    rw [h_surv]; exact ProbabilityTheory.integrableOn_survivalFun_Ioc _ 0 a
  have h2 : IntegrableOn (arlSurvival P τ ν) (Set.Ioi a) := by
    rw [h_surv]; exact ProbabilityTheory.integrableOn_survivalFun_Ioi hint_id a
  rw [kmArlTruncationBias_def, kmArlTarget_eq_integral_arlSurvival,
    ← integral_arlSurvival_eq_arlTrue hP hnn hint, ← Set.Ioc_union_Ioi_eq_Ioi ha,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi h1 h2]
  ring

/-- Negative tail-integral formula $\mathcal{B}_{\mathrm{TR}}(\hat{M}_T^{\mathrm{(KM)}}) =
-\int_b^\infty S^{\mathrm{ADD}}(t)\,\mathrm{d}t$ for `0 ≤ b`. -/
theorem kmAddTruncationBias_eq_neg_tail_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ}
    (hP : P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} ≠ 0)
    (hτ : Measurable τ) (hν : Measurable ν)
    (hint : Integrable (detectionDelay τ ν) (postChangeDelayCond P τ ν))
    {b : ℝ} (hb : 0 ≤ b) :
    kmAddTruncationBias P τ ν b = -∫ t in Set.Ioi b, addSurvival P τ ν t := by
  have hprob : IsProbabilityMeasure (postChangeDelayCond P τ ν) := by
    rw [postChangeDelayCond_def]; exact cond_isProbabilityMeasure hP
  have hΔ : AEMeasurable (detectionDelay τ ν) (postChangeDelayCond P τ ν) :=
    (measurable_detectionDelay hτ hν).aemeasurable
  have hmap : IsProbabilityMeasure ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) :=
    (Measure.isProbabilityMeasure_map_iff hΔ).mpr hprob
  have hint_id : Integrable id ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) :=
    (integrable_map_measure aestronglyMeasurable_id hΔ).mpr hint
  have h_surv : addSurvival P τ ν =
      ProbabilityTheory.survivalFun ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) := by
    ext t; exact addSurvival_def P τ ν t
  have h1 : IntegrableOn (addSurvival P τ ν) (Set.Ioc 0 b) := by
    rw [h_surv]; exact ProbabilityTheory.integrableOn_survivalFun_Ioc _ 0 b
  have h2 : IntegrableOn (addSurvival P τ ν) (Set.Ioi b) := by
    rw [h_surv]; exact ProbabilityTheory.integrableOn_survivalFun_Ioi hint_id b
  rw [kmAddTruncationBias_def, kmAddTarget_eq_integral_addSurvival,
    ← integral_addSurvival_eq_addTrue hP hτ hν hint, ← Set.Ioc_union_Ioi_eq_Ioi hb,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi h1 h2]
  ring

/-- Sample restricted variance estimator $\hat{V}(a) = 2\int_{(0, a]} t\,\hat{S}^{\mathrm{ARL}}(t)
\,\mathrm{d}t - (\hat{\mu}_T^{\mathrm{(KM)}}(a))^2$ from Appendix D.4. -/
noncomputable def kmArlRestrictedVariance {ι : Type*} [Fintype ι] (τ C : ι → ℝ) (a : ℝ) : ℝ :=
  2 * (∫ t in Set.Ioc 0 a, t * kmArlSampleSurvival τ C t) - kmArlEstimator τ C a ^ 2

/-- Definitional expansion of `kmArlRestrictedVariance`. -/
theorem kmArlRestrictedVariance_def {ι : Type*} [Fintype ι] (τ C : ι → ℝ) (a : ℝ) :
    kmArlRestrictedVariance τ C a =
      2 * (∫ t in Set.Ioc 0 a, t * kmArlSampleSurvival τ C t) - kmArlEstimator τ C a ^ 2 := by
  rfl

/-- At horizon `0`, `kmArlRestrictedVariance` vanishes. -/
@[simp, grind =]
theorem kmArlRestrictedVariance_zero {ι : Type*} [Fintype ι] (τ C : ι → ℝ) :
    kmArlRestrictedVariance τ C 0 = 0 := by
  simp [kmArlRestrictedVariance_def]

/-- Nonnegativity of the restricted survival variance estimator `kmArlRestrictedVariance τ C a`
for every `a : ℝ` (trivial when `a ≤ 0`). -/
theorem kmArlRestrictedVariance_nonneg {ι : Type*} [Fintype ι] (τ C : ι → ℝ) (a : ℝ) :
    0 ≤ kmArlRestrictedVariance τ C a := by
  let f : ℝ → ℝ := kmArlSampleSurvival τ C
  have hf_meas : Measurable f := by
    have h_eq : f = ProbabilityTheory.kaplanMeier (fun i ↦ min (τ i) (C i))
        (fun i ↦ decide (τ i < C i)) := by
      ext x; exact kmArlSampleSurvival_def τ C x
    rw [h_eq]
    exact (ProbabilityTheory.antitone_kaplanMeier _ _).measurable
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ by
    rw [show f x = kmArlSampleSurvival τ C x from rfl, kmArlSampleSurvival_def]
    exact ProbabilityTheory.kaplanMeier_nonneg _ _ x
  have hf_le : ∀ x, f x ≤ 1 := fun x ↦ by
    rw [show f x = kmArlSampleSurvival τ C x from rfl, kmArlSampleSurvival_def]
    exact ProbabilityTheory.kaplanMeier_le_one _ _ x
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 a)
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hf_int : Integrable f ν := integrableOn_kmArlSampleSurvival τ C 0 a
  have htf_int : Integrable (fun t ↦ t * f t) ν := by
    refine Integrable.of_bound (measurable_id.mul hf_meas).aestronglyMeasurable a ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg ht.1.le (hf_nn t))]
    exact (mul_le_of_le_one_right ht.1.le (hf_le t)).trans ht.2
  have hsq : (∫ t, f t ∂ν) ^ 2 = ∫ p : ℝ × ℝ, f p.1 * f p.2 ∂(ν.prod ν) := by
    rw [sq, ← integral_prod_mul f f]
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ f p.1 * f p.2) (ν.prod ν) := hf_int.mul_prod hf_int
  let L : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  let U : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have hLU_union : L ∪ U = Set.univ := by
    ext p; simp [L, U, le_or_gt]
  have hLU_disj : Disjoint L U := Set.disjoint_left.mpr fun p h1 h2 ↦
    not_lt_of_ge (show p.1 ≤ p.2 from h1) (show p.2 < p.1 from h2)
  have hL_meas : MeasurableSet L := measurableSet_le measurable_fst measurable_snd
  have hU_meas : MeasurableSet U := measurableSet_lt measurable_snd measurable_fst
  have hsplit : ∫ p, f p.1 * f p.2 ∂(ν.prod ν) =
      (∫ p in L, f p.1 * f p.2 ∂(ν.prod ν)) + ∫ p in U, f p.1 * f p.2 ∂(ν.prod ν) := by
    rw [← setIntegral_union hLU_disj hU_meas hprod_int.integrableOn hprod_int.integrableOn,
      hLU_union, setIntegral_univ]
  have hU_le : ∫ p in U, f p.1 * f p.2 ∂(ν.prod ν) ≤ ∫ t, t * f t ∂ν := by
    have h1 : ∫ p in U, f p.1 * f p.2 ∂(ν.prod ν) ≤
        ∫ p in U, f p.1 ∂(ν.prod ν) := by
      refine setIntegral_mono_on hprod_int.integrableOn
        (hf_int.comp_fst ν).integrableOn hU_meas fun p _ ↦ ?_
      exact mul_le_of_le_one_right (hf_nn p.1) (hf_le p.2)
    have h2 : ∫ p in U, f p.1 ∂(ν.prod ν) = ∫ t, t * f t ∂ν := by
      rw [← integral_indicator hU_meas, integral_prod _
        ((hf_int.comp_fst ν).indicator hU_meas)]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have h_ind : (fun s : ℝ ↦ U.indicator (fun p : ℝ × ℝ ↦ f p.1) (t, s)) =
          (Set.Iio t).indicator (fun _ ↦ f t) := by
        ext s; by_cases hst : s < t <;> simp [U, hst]
      rw [h_ind, integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul]
      have hvol : ν.real (Set.Iio t) = t := by
        have hinter : Set.Iio t ∩ Set.Ioc 0 a = Set.Ioo 0 t := by
          ext s; constructor
          · rintro ⟨hs1, hs2, _⟩; exact ⟨hs2, hs1⟩
          · rintro ⟨hs1, hs2⟩; exact ⟨hs2, hs1, hs2.le.trans ht.2⟩
        rw [measureReal_def, Measure.restrict_apply measurableSet_Iio,
          hinter, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ht.1.le]
      rw [hvol]
    exact h1.trans_eq h2
  have hL_le : ∫ p in L, f p.1 * f p.2 ∂(ν.prod ν) ≤ ∫ t, t * f t ∂ν := by
    have h1 : ∫ p in L, f p.1 * f p.2 ∂(ν.prod ν) ≤
        ∫ p in L, f p.2 ∂(ν.prod ν) := by
      refine setIntegral_mono_on hprod_int.integrableOn
        (hf_int.comp_snd ν).integrableOn hL_meas fun p _ ↦ ?_
      exact mul_le_of_le_one_left (hf_nn p.2) (hf_le p.1)
    have h2 : ∫ p in L, f p.2 ∂(ν.prod ν) = ∫ t, t * f t ∂ν := by
      rw [← integral_indicator hL_meas, integral_prod_symm _
        ((hf_int.comp_snd ν).indicator hL_meas)]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have h_ind : (fun s : ℝ ↦ L.indicator (fun p : ℝ × ℝ ↦ f p.2) (s, t)) =
          (Set.Iic t).indicator (fun _ ↦ f t) := by
        ext s; by_cases hst : s ≤ t <;> simp [L, hst]
      rw [h_ind, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul]
      have hvol : ν.real (Set.Iic t) = t := by
        have hinter : Set.Iic t ∩ Set.Ioc 0 a = Set.Ioc 0 t := by
          ext s; constructor
          · rintro ⟨hs1, hs2, _⟩; exact ⟨hs2, hs1⟩
          · rintro ⟨hs1, hs2⟩; exact ⟨hs2, hs1, hs2.trans ht.2⟩
        rw [measureReal_def, Measure.restrict_apply measurableSet_Iic,
          hinter, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht.1.le]
      rw [hvol]
    exact h1.trans_eq h2
  rw [kmArlRestrictedVariance_def, kmArlEstimator_def]
  change 0 ≤ 2 * (∫ t, t * f t ∂ν) - (∫ t, f t ∂ν) ^ 2
  linarith [hsq, hsplit, hL_le, hU_le]

end Papers.arxiv_2605_18798
