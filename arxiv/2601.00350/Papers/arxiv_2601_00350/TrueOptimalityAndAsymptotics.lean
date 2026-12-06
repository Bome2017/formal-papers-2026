module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Liang Hong, "The true detection probability versus the subjective detection probability of a
uniformly optimal search plan", arXiv:2601.00350 (v1), https://arxiv.org/abs/2601.00350.
Original paper copyright (c) 2026 Liang Hong, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2601_00350.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Uniform True Optimality, Unsolvability, and Asymptotic Convergence

Formalization of Sections 5 and 6 of Liang Hong, *The true detection probability versus the
subjective detection probability of a uniformly optimal search plan* (`arXiv:2601.00350v1`):
uniform true optimality (`IsUniformlyTrueOptimalPlan`, `pointMassPlan`) in discrete and continuous
search spaces, asymptotic convergence of `trueDetectionProb` under Stone's water-filling plan,
scaled non-exhaustive regular sensors (`scaledExpSensor`), and the planar expanding-annulus plan
(`expandingAnnulusPlan`).

## Main declarations

- `Papers.arxiv_2601_00350.IsUniformlyTrueOptimalPlan`,
  `Papers.arxiv_2601_00350.pointMassPlan`,
  `Papers.arxiv_2601_00350.sec5_inPlanClass_pointMassPlan_discrete`,
  `Papers.arxiv_2601_00350.sec5_isUniformlyTrueOptimalPlan_pointMassPlan`,
  `Papers.arxiv_2601_00350.sec5_isUniformlyTrueOptimalPlan_discrete_iff`,
  `Papers.arxiv_2601_00350.sec5_not_exists_common_trueOptimalPlan_discrete`,
  `Papers.arxiv_2601_00350.sec5_not_inPlanClass_pointMassPlan_continuous`,
  `Papers.arxiv_2601_00350.sec5_not_exists_trueOptimalPlan_continuous`.
- `Papers.arxiv_2601_00350.vanishingOriginDensity`,
  `Papers.arxiv_2601_00350.thm61_isTargetDensityOn_vanishingOriginDensity`,
  `Papers.arxiv_2601_00350.thm61_continuousOn_vanishingOriginDensity`,
  `Papers.arxiv_2601_00350.thm61_zero_mem_tsupport_vanishingOriginDensity`,
  `Papers.arxiv_2601_00350.thm61_zero_mem_support_vanishingOriginDensity`,
  `Papers.arxiv_2601_00350.thm61_not_tendsto_vanishingOriginDensity`.
- `Papers.arxiv_2601_00350.tendsto_trueDetectionProb_waterFillingPlan_atTop`,
  `Papers.arxiv_2601_00350.tendsto_trueDetectionProb_continuous_atTop`,
  `Papers.arxiv_2601_00350.thm61_tendsto_subjective_and_true_atTop`,
  `Papers.arxiv_2601_00350.thm61_tendsto_trueDetectionProb_ae_of_isUniformlyOptimalPlan`,
  `Papers.arxiv_2601_00350.thm61_exists_isUniformlyOptimalPlan_not_tendsto`,
  `Papers.arxiv_2601_00350.rem61_tendsto_trueDetectionProb_discrete_atTop`,
  `Papers.arxiv_2601_00350.rem61_tendsto_trueDetectionProb_discrete_waterFillingPlan_atTop`,
  `Papers.arxiv_2601_00350.rem61_mem_support_discrete_iff_pos`.
- `Papers.arxiv_2601_00350.scaledExpSensor`,
  `Papers.arxiv_2601_00350.rem62_isRegularDetectionOn_scaledExpSensor`,
  `Papers.arxiv_2601_00350.rem62_tendsto_scaledExpSensor_atTop`,
  `Papers.arxiv_2601_00350.rem62_tendsto_trueDetectionProb_scaledExpSensor`,
  `Papers.arxiv_2601_00350.rem62_not_tendsto_scaledExpSensor_prob_one`.
- `Papers.arxiv_2601_00350.rem63_strictAntiOn_exp_neg`,
  `Papers.arxiv_2601_00350.rem63_not_isSearchPlanOn_of_exp_neg`,
  `Papers.arxiv_2601_00350.rem63_written_annulus_budget_neg`,
  `Papers.arxiv_2601_00350.rem63_exists_written_annulus_budget_neg`,
  `Papers.arxiv_2601_00350.expandingAnnulusPlan`,
  `Papers.arxiv_2601_00350.rem63_inPlanClass_expandingAnnulusPlan`,
  `Papers.arxiv_2601_00350.rem63_trueDetectionProb_expandingAnnulusPlan`,
  `Papers.arxiv_2601_00350.rem63_tendsto_expandingAnnulusPlan`,
  `Papers.arxiv_2601_00350.rem63_not_tendsto_expandingAnnulusPlan_one`,
  `Papers.arxiv_2601_00350.rem63_kinematic_expandingAnnulusPlan`.

## Source correspondence

Source paper: Liang Hong, *The true detection probability versus the subjective detection
probability of a uniformly optimal search plan*, `arXiv:2601.00350v1`
(`TrueVsSubjective_optimalsearch_Arvix_v1.tex`):

- Section 5, Eq. (12) (lines 925–947): `IsUniformlyTrueOptimalPlan`,
  `pointMassPlan`, `sec5_inPlanClass_pointMassPlan_discrete`,
  `sec5_isUniformlyTrueOptimalPlan_pointMassPlan`, `sec5_isUniformlyTrueOptimalPlan_discrete_iff`,
  `sec5_isUniformlyTrueOptimalPlan_iff_of_regular`,
  `sec5_not_exists_common_trueOptimalPlan_discrete`,
  `sec5_not_exists_common_trueOptimalPlan_of_regular`,
  `sec5_not_inPlanClass_pointMassPlan_continuous`, `sec5_not_exists_trueOptimalPlan_continuous`,
  `sec5_not_exists_trueOptimalPlan_of_regular`.
- Section 6, Theorem 6.1 and Remark 1 (lines 951–968): `vanishingOriginDensity`,
  `thm61_not_tendsto_vanishingOriginDensity`, `tendsto_trueDetectionProb_waterFillingPlan_atTop`,
  `tendsto_trueDetectionProb_continuous_atTop`, `thm61_tendsto_subjective_and_true_atTop`,
  `thm61_tendsto_trueDetectionProb_ae_of_isUniformlyOptimalPlan`,
  `thm61_exists_isUniformlyOptimalPlan_not_tendsto`,
  `rem61_tendsto_trueDetectionProb_discrete_atTop`,
  `rem61_tendsto_trueDetectionProb_discrete_waterFillingPlan_atTop`,
  `rem61_mem_support_discrete_iff_pos`.
- Section 6, Remark 2 (lines 968–969): `scaledExpSensor`,
  `rem62_isRegularDetectionOn_scaledExpSensor`, `rem62_tendsto_scaledExpSensor_atTop`,
  `rem62_not_tendsto_scaledExpSensor_one`, `rem62_tendsto_trueDetectionProb_scaledExpSensor`,
  `rem62_not_tendsto_scaledExpSensor_prob_one`.
- Section 6, Remark 3 (lines 969–981): `rem63_strictAntiOn_exp_neg`,
  `rem63_not_isSearchPlanOn_of_exp_neg`, `rem63_written_annulus_budget_neg`,
  `rem63_exists_written_annulus_budget_neg`, `expandingAnnulusPlan`,
  `rem63_inPlanClass_expandingAnnulusPlan`, `rem63_trueDetectionProb_expandingAnnulusPlan`,
  `rem63_tendsto_expandingAnnulusPlan`, `rem63_not_tendsto_expandingAnnulusPlan_one`,
  `rem63_kinematic_expandingAnnulusPlan`.

## Formalization Notes

1. **Section 5, Eq. (12) (lines 932–944) — Point-mass plan in the continuous
   setting**: `pointMassPlan x₀ E` solves Eq. (12) uniquely under `Measure.count`,
   whereas on `EuclideanSpace ℝ (Fin n)` (`0 < n`) under Lebesgue `volume` its total effort is `0`
   and no plan in `InPlanClass volume s E` attains uniform true optimality at `x₀ ∈ interior s`.
2. **Section 6, Theorem 6.1 (lines 954–966) — Vanishing continuous density on the support**:
   Membership of `x₀` in the support of a continuous target distribution allows `π x₀ = 0`
   (`vanishingOriginDensity` at `0`), giving `waterFillingPlan = 0` and `trueDetectionProb = 0`.
   Strengthening the hypothesis at `x₀` to `0 < π x₀` restores convergence to `1`.
3. **Section 6, Theorem 6.1 (lines 954–968) — Canonical `waterFillingPlan` vs. arbitrary
   `IsUniformlyOptimalPlan` and measurability guards**: In the discrete case (`Measure.count`),
   `IsUniformlyOptimalPlan` is unique (`rem61_tendsto_trueDetectionProb_discrete_atTop`). In
   positive Euclidean dimension `0 < n`, modifying `waterFillingPlan` to `0` at `{x₀}` preserves
   `IsUniformlyOptimalPlan` while keeping `trueDetectionProb = 0`
   (`thm61_exists_isUniformlyOptimalPlan_not_tendsto`). Pointwise convergence for every `x₀`
   with `0 < π x₀` therefore uses Stone's canonical `waterFillingPlan` (matching line 961, with
   explicit `AEStronglyMeasurable` product measurability for Lebesgue integration), while an
   arbitrary `IsUniformlyOptimalPlan` converges `volume.restrict s`-almost everywhere on
   `{x₀ | 0 < π x₀}` (`thm61_tendsto_trueDetectionProb_ae_of_isUniformlyOptimalPlan`).
4. **Section 6, Remark 3 (lines 969–981) — Monotonicity and small-time budget sign**: In the
   written planar formula, `t ↦ exp (-t)` is strictly decreasing on `[0, ∞)` and `W * v * t - I(t)`
   is negative for small `t > 0`. Replacing it with `expandingAnnulusPlan` yields a valid plan in
   `Φ(E)` on `ℝ²` whose true detection probability at `0` vanishes identically.
-/

public section

open Filter MeasureTheory Set Optimization.OptimalSearch
open scoped ENNReal Topology

namespace Papers.arxiv_2601_00350

/-! ### Section 5: Uniform true optimality and unsolvability -/

section UniformTrueOptimality

/-- Uniformly true-optimal search plan in `InPlanClass μ s E` for true target location `x₀`:
belongs to `InPlanClass μ s E` and maximizes `trueDetectionProb d x₀ (fun x ↦ φ x t)` at every
horizon `t ≥ 0` across all plans `φ` in `InPlanClass μ s E`. -/
@[expose]
def IsUniformlyTrueOptimalPlan {X : Type*} [MeasurableSpace X] (μ : Measure X) (s : Set X)
    (d : X → ℝ → ℝ) (E : ℝ → ℝ) (x₀ : X) (ψStar : X → ℝ → ℝ) : Prop :=
  InPlanClass μ s E ψStar ∧ ∀ φ, InPlanClass μ s E φ →
    ∀ t ≥ 0, trueDetectionProb d x₀ (fun x ↦ φ x t) ≤ trueDetectionProb d x₀ (fun x ↦ ψStar x t)

/-- Definitional unfolding of `IsUniformlyTrueOptimalPlan`. -/
theorem isUniformlyTrueOptimalPlan_def {X : Type*} [MeasurableSpace X] (μ : Measure X) (s : Set X)
    (d : X → ℝ → ℝ) (E : ℝ → ℝ) (x₀ : X) (ψStar : X → ℝ → ℝ) :
    IsUniformlyTrueOptimalPlan μ s d E x₀ ψStar =
      (InPlanClass μ s E ψStar ∧ ∀ φ, InPlanClass μ s E φ → ∀ t ≥ 0,
        trueDetectionProb d x₀ (fun x ↦ φ x t) ≤ trueDetectionProb d x₀ (fun x ↦ ψStar x t)) := rfl

@[simp, grind =]
lemma isUniformlyTrueOptimalPlan_iff {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X}
    {d : X → ℝ → ℝ} {E : ℝ → ℝ} {x₀ : X} {ψStar : X → ℝ → ℝ} :
    IsUniformlyTrueOptimalPlan μ s d E x₀ ψStar ↔
      InPlanClass μ s E ψStar ∧ ∀ φ, InPlanClass μ s E φ → ∀ t ≥ 0,
        trueDetectionProb d x₀ (fun x ↦ φ x t) ≤ trueDetectionProb d x₀ (fun x ↦ ψStar x t) :=
  Iff.rfl

/-- Point-mass cumulative plan placing all available effort `E t` on `x₀` and `0` elsewhere. -/
@[expose]
noncomputable def pointMassPlan {X : Type*} (x₀ : X) (E : ℝ → ℝ) (x : X) (t : ℝ) : ℝ :=
  ({x₀} : Set X).indicator (fun _ ↦ E t) x

/-- Definitional unfolding of `pointMassPlan`. -/
theorem pointMassPlan_def {X : Type*} (x₀ : X) (E : ℝ → ℝ) (x : X) (t : ℝ) :
    pointMassPlan x₀ E x t = ({x₀} : Set X).indicator (fun _ ↦ E t) x := rfl

@[simp, grind =]
lemma pointMassPlan_self {X : Type*} (x₀ : X) (E : ℝ → ℝ) (t : ℝ) :
    pointMassPlan x₀ E x₀ t = E t := by simp [pointMassPlan_def]

@[simp, grind =]
lemma pointMassPlan_of_ne {X : Type*} {x₀ x : X} (E : ℝ → ℝ) (hx : x ≠ x₀) (t : ℝ) :
    pointMassPlan x₀ E x t = 0 := by simp [pointMassPlan_def, hx]

/-- Conditional evaluation of `pointMassPlan` under decidable equality. -/
theorem pointMassPlan_apply {X : Type*} [DecidableEq X] (x₀ : X) (E : ℝ → ℝ) (x : X) (t : ℝ) :
    pointMassPlan x₀ E x t = if x = x₀ then E t else 0 := by
  by_cases h : x = x₀ <;> simp [h]

section DiscreteTrueOptimality

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]

private lemma le_effortCost_count {s : Set X} {f : X → ℝ} (hf : IsAllocationOn Measure.count s f)
    (x : X) : f x ≤ effortCost Measure.count s f := by
  by_cases hx : x ∈ s
  · rw [effortCost_count s f]
    exact (integrableOn_count_iff.mp (isAllocationOn_iff.mp hf).2.2).le_tsum ⟨x, hx⟩
      fun z _ ↦ (isAllocationOn_iff.mp hf).1 z.1 z.2
  · rw [(isAllocationOn_iff.mp hf).2.1 x hx]; exact effortCost_nonneg hf

private lemma eq_zero_of_eq_effortCost_count {s : Set X} {f : X → ℝ}
    (hf : IsAllocationOn Measure.count s f) {x₀ : X} (hx₀ : x₀ ∈ s)
    (heq : f x₀ = effortCost Measure.count s f) {x : X} (hne : x ≠ x₀) : f x = 0 := by
  classical
  by_cases hx : x ∈ s
  · have hsum := integrableOn_count_iff.mp (isAllocationOn_iff.mp hf).2.2
    have hpair_ne : (⟨x₀, hx₀⟩ : s) ≠ ⟨x, hx⟩ := fun h ↦ hne (congrArg Subtype.val h).symm
    have hle : ∑ z ∈ ({⟨x₀, hx₀⟩, ⟨x, hx⟩} : Finset s), f z ≤ ∑' z : s, f z :=
      hsum.sum_le_tsum _ fun z _ ↦ (isAllocationOn_iff.mp hf).1 z.1 z.2
    rw [Finset.sum_pair hpair_ne, ← effortCost_count s f, ← heq] at hle
    exact le_antisymm (by linarith) ((isAllocationOn_iff.mp hf).1 x hx)
  · exact (isAllocationOn_iff.mp hf).2.1 x hx

/-- Discrete feasibility of `pointMassPlan`: on any countable measurable space with measurable
singletons under `Measure.count`, if `x₀ ∈ s` and `E` is a cumulative effort schedule, then
`pointMassPlan x₀ E` belongs to `InPlanClass Measure.count s E`. -/
theorem sec5_inPlanClass_pointMassPlan_discrete {s : Set X} {x₀ : X} (hx₀ : x₀ ∈ s) {E : ℝ → ℝ}
    (hE : IsEffortSchedule E) : InPlanClass Measure.count s E (pointMassPlan x₀ E) := by
  classical
  obtain ⟨hE_nn, hE_mono, _⟩ := isEffortSchedule_iff.mp hE
  rw [inPlanClass_iff, isSearchPlanOn_iff]
  refine ⟨⟨fun t ht ↦ isAllocationOn_iff.mpr ⟨fun x _ ↦ ?_,
      fun x hx ↦ pointMassPlan_of_ne E (by rintro rfl; exact hx hx₀) t,
      integrableOn_count_iff.mpr ?_⟩, fun x _ t₁ ht₁ t₂ ht₂ hle ↦ ?_⟩, fun t _ ↦ ?_⟩
  · by_cases hxx₀ : x = x₀ <;> simp [hxx₀, hE_nn t ht]
  · refine summable_of_ne_finset_zero (s := {⟨x₀, hx₀⟩}) fun z hz ↦
      pointMassPlan_of_ne E (fun h ↦ hz (Finset.mem_singleton.mpr (Subtype.ext h))) t
  · by_cases hxx₀ : x = x₀
    · subst hxx₀; simpa using hE_mono ht₁ ht₂ hle
    · simp [hxx₀]
  · rw [effortCost_count, tsum_eq_single ⟨x₀, hx₀⟩]
    · simp
    · exact fun z hz ↦ pointMassPlan_of_ne E (fun h ↦ hz (Subtype.ext h)) t

/-- Discrete uniform true optimality of `pointMassPlan`: when `x₀ ∈ s`, `d x₀` is nondecreasing on
`[0, ∞)`, and `E` is a cumulative effort schedule, `pointMassPlan x₀ E` maximizes the true
detection probability at every `t ≥ 0` over `InPlanClass Measure.count s E`. -/
theorem sec5_isUniformlyTrueOptimalPlan_pointMassPlan {s : Set X} {d : X → ℝ → ℝ} {E : ℝ → ℝ}
    {x₀ : X} (hx₀ : x₀ ∈ s) (hd_mono : MonotoneOn (d x₀) (Ici 0)) (hE : IsEffortSchedule E) :
    IsUniformlyTrueOptimalPlan Measure.count s d E x₀ (pointMassPlan x₀ E) := by
  rw [isUniformlyTrueOptimalPlan_iff]
  refine ⟨sec5_inPlanClass_pointMassPlan_discrete hx₀ hE, fun φ hφ t ht ↦ ?_⟩
  obtain ⟨hplan, hcost⟩ := inPlanClass_iff.mp hφ
  have hf_alloc := (isSearchPlanOn_iff.mp hplan).1 t ht
  simpa using hd_mono (hf_alloc.nonneg x₀) ((isEffortSchedule_iff.mp hE).1 t ht)
    (hcost t ht ▸ le_effortCost_count hf_alloc x₀)

/-- Unique discrete solution characterization for uniform true optimality: when `x₀ ∈ s`, `d x₀` is
strictly increasing on `[0, ∞)`, and `E` is a cumulative effort schedule, a plan `ψStar` solves
`IsUniformlyTrueOptimalPlan Measure.count s d E x₀ ψStar` if and only if it agrees with
`pointMassPlan x₀ E` at every `x` and every `t ≥ 0`. -/
theorem sec5_isUniformlyTrueOptimalPlan_discrete_iff {s : Set X} {d : X → ℝ → ℝ} {E : ℝ → ℝ}
    {x₀ : X} {ψStar : X → ℝ → ℝ} (hx₀ : x₀ ∈ s) (hd_strict : StrictMonoOn (d x₀) (Ici 0))
    (hE : IsEffortSchedule E) :
    IsUniformlyTrueOptimalPlan Measure.count s d E x₀ ψStar ↔
      ∀ x, ∀ t ≥ 0, ψStar x t = pointMassPlan x₀ E x t := by
  constructor
  · intro hψ x t ht
    obtain ⟨hψ_in, hψ_opt⟩ := isUniformlyTrueOptimalPlan_iff.mp hψ
    obtain ⟨hψ_plan, hψ_cost⟩ := inPlanClass_iff.mp hψ_in
    have hf_alloc := (isSearchPlanOn_iff.mp hψ_plan).1 t ht
    have hge_d : d x₀ (E t) ≤ d x₀ (ψStar x₀ t) := by
      simpa using hψ_opt (pointMassPlan x₀ E) (sec5_inPlanClass_pointMassPlan_discrete hx₀ hE) t ht
    have hle_Et : ψStar x₀ t ≤ E t := hψ_cost t ht ▸ le_effortCost_count hf_alloc x₀
    have hψ_x₀ : ψStar x₀ t = E t := by
      by_contra hne
      exact (hd_strict (hf_alloc.nonneg x₀) ((isEffortSchedule_iff.mp hE).1 t ht)
        (lt_of_le_of_ne hle_Et hne)).not_ge hge_d
    by_cases hxx₀ : x = x₀
    · subst hxx₀; simp [hψ_x₀]
    · rw [pointMassPlan_of_ne E hxx₀ t]
      exact eq_zero_of_eq_effortCost_count hf_alloc hx₀ (hψ_x₀.trans (hψ_cost t ht).symm) hxx₀
  · intro heq
    obtain ⟨hpm_in, hpm_opt⟩ := isUniformlyTrueOptimalPlan_iff.mp
      (sec5_isUniformlyTrueOptimalPlan_pointMassPlan hx₀ hd_strict.monotoneOn hE)
    obtain ⟨hpm_plan, hpm_cost⟩ := inPlanClass_iff.mp hpm_in
    obtain ⟨hpm_alloc, hpm_mono⟩ := isSearchPlanOn_iff.mp hpm_plan
    rw [isUniformlyTrueOptimalPlan_iff]
    exact ⟨inPlanClass_iff.mpr ⟨isSearchPlanOn_iff.mpr
        ⟨fun t ht ↦ (funext fun x ↦ heq x t ht) ▸ hpm_alloc t ht,
          fun x hx ↦ (hpm_mono x hx).congr fun t ht ↦ (heq x t ht).symm⟩,
        fun t ht ↦ (funext fun x ↦ heq x t ht) ▸ hpm_cost t ht⟩,
      fun φ hφ t ht ↦ by simpa [heq x₀ t ht] using hpm_opt φ hφ t ht⟩

/-- Specialization of `sec5_isUniformlyTrueOptimalPlan_discrete_iff` to regular detection
functions. -/
theorem sec5_isUniformlyTrueOptimalPlan_iff_of_regular {s : Set X} {d : X → ℝ → ℝ} {E : ℝ → ℝ}
    {x₀ : X} {ψStar : X → ℝ → ℝ} (hx₀ : x₀ ∈ s) (hd : IsRegularDetectionOn s d)
    (hE : IsEffortSchedule E) :
    IsUniformlyTrueOptimalPlan Measure.count s d E x₀ ψStar ↔
      ∀ x, ∀ t ≥ 0, ψStar x t = pointMassPlan x₀ E x t :=
  sec5_isUniformlyTrueOptimalPlan_discrete_iff hx₀ (hd.strictMonoOn hx₀) hE

/-- Discrete location-oblivious impossibility: if `s` contains two distinct cells `x₁ ≠ x₂` at
which `d x₁` and `d x₂` are strictly increasing on `[0, ∞)` and `E` is a cumulative effort
schedule, no single search plan can be uniformly true-optimal for both `x₁` and `x₂`. -/
theorem sec5_not_exists_common_trueOptimalPlan_discrete {s : Set X} {d : X → ℝ → ℝ} {E : ℝ → ℝ}
    {x₁ x₂ : X} (hx₁ : x₁ ∈ s) (hx₂ : x₂ ∈ s) (hne : x₁ ≠ x₂)
    (hd₁ : StrictMonoOn (d x₁) (Ici 0)) (hd₂ : StrictMonoOn (d x₂) (Ici 0))
    (hE : IsEffortSchedule E) :
    ¬ ∃ ψ, IsUniformlyTrueOptimalPlan Measure.count s d E x₁ ψ ∧
      IsUniformlyTrueOptimalPlan Measure.count s d E x₂ ψ := by
  rintro ⟨ψ, h₁, h₂⟩
  have heq₁ := (sec5_isUniformlyTrueOptimalPlan_discrete_iff hx₁ hd₁ hE).mp h₁ x₁ 1 zero_le_one
  have heq₂ := (sec5_isUniformlyTrueOptimalPlan_discrete_iff hx₂ hd₂ hE).mp h₂ x₁ 1 zero_le_one
  rw [pointMassPlan_self] at heq₁
  rw [pointMassPlan_of_ne E hne 1] at heq₂
  linarith [(isEffortSchedule_iff.mp hE).2.2 1 zero_lt_one]

/-- Specialization of `sec5_not_exists_common_trueOptimalPlan_discrete` to regular detection
functions. -/
theorem sec5_not_exists_common_trueOptimalPlan_of_regular {s : Set X} {d : X → ℝ → ℝ} {E : ℝ → ℝ}
    {x₁ x₂ : X} (hx₁ : x₁ ∈ s) (hx₂ : x₂ ∈ s) (hne : x₁ ≠ x₂) (hd : IsRegularDetectionOn s d)
    (hE : IsEffortSchedule E) :
    ¬ ∃ ψ, IsUniformlyTrueOptimalPlan Measure.count s d E x₁ ψ ∧
      IsUniformlyTrueOptimalPlan Measure.count s d E x₂ ψ :=
  sec5_not_exists_common_trueOptimalPlan_discrete hx₁ hx₂ hne (hd.strictMonoOn hx₁)
    (hd.strictMonoOn hx₂) hE

end DiscreteTrueOptimality

section ContinuousTrueOptimality

variable {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
  {d : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {E : ℝ → ℝ}

/-- Continuous infeasibility of `pointMassPlan`: on `EuclideanSpace ℝ (Fin n)` (`0 < n`) equipped
with Lebesgue `volume`, `pointMassPlan x₀ E` never belongs to `InPlanClass volume s E` for any
cumulative effort schedule `E`, since its Lebesgue integral at `t = 1` is `0 < E 1`. -/
theorem sec5_not_inPlanClass_pointMassPlan_continuous (hn : 0 < n)
    (s : Set (EuclideanSpace ℝ (Fin n))) (x₀ : EuclideanSpace ℝ (Fin n)) (hE : IsEffortSchedule E) :
    ¬ InPlanClass volume s E (pointMassPlan x₀ E) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  intro hplan
  have hae : (fun x ↦ pointMassPlan x₀ E x 1) =ᵐ[volume.restrict s] 0 := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_)
      (nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le s {x₀}).trans_eq (measure_singleton x₀)))
    by_contra hne; exact hx (pointMassPlan_of_ne E hne 1)
  have hzero : effortCost volume s (fun x ↦ pointMassPlan x₀ E x 1) = 0 := by
    rw [effortCost_def, integral_congr_ae hae, Pi.zero_def, integral_zero]
  linarith [(inPlanClass_iff.mp hplan).2 1 zero_le_one,
    (isEffortSchedule_iff.mp hE).2.2 1 zero_lt_one]

private lemma inPlanClass_ballIndicator {δ : ℝ} (hδ : 0 < δ) (hsub : Metric.ball x₀ δ ⊆ s)
    (hE : IsEffortSchedule E) :
    InPlanClass volume s E (fun x τ ↦
      (Metric.ball x₀ δ).indicator (fun _ ↦ E τ / (volume (Metric.ball x₀ δ)).toReal) x) := by
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball x₀ δ
  have hB_top : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hvol_pos : 0 < (volume B).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hδ).ne' hB_top
  obtain ⟨hE_nn, hE_mono, _⟩ := isEffortSchedule_iff.mp hE
  rw [inPlanClass_iff, isSearchPlanOn_iff]
  refine ⟨⟨fun τ hτ ↦ isAllocationOn_iff.mpr
      ⟨fun _ _ ↦ indicator_nonneg (fun _ _ ↦ div_nonneg (hE_nn τ hτ) hvol_pos.le) _,
        fun _ hx ↦ indicator_of_notMem (fun hxB ↦ hx (hsub hxB)) _,
        ((integrable_indicator_iff measurableSet_ball).mpr
          (integrableOn_const hB_top)).integrableOn⟩,
    fun x _ t₁ ht₁ t₂ ht₂ hle ↦ ?_⟩, fun τ _ ↦ ?_⟩
  · by_cases hxB : x ∈ B
    · simp only [B, indicator_of_mem hxB]
      exact div_le_div_of_nonneg_right (hE_mono ht₁ ht₂ hle) hvol_pos.le
    · simp [B, hxB]
  · rw [effortCost_def, setIntegral_indicator measurableSet_ball,
      inter_eq_self_of_subset_right hsub, setIntegral_const, Measure.real, smul_eq_mul]
    exact mul_div_cancel₀ _ hvol_pos.ne'

/-- Continuous non-attainment of uniform true optimality: on `EuclideanSpace ℝ (Fin n)` (`0 < n`)
under Lebesgue `volume`, if `x₀ ∈ interior s`, `d x₀` is strictly increasing on `[0, ∞)`, and `E`
is a cumulative effort schedule, no plan in `InPlanClass volume s E` maximizes the true detection
probability over `InPlanClass volume s E`. -/
theorem sec5_not_exists_trueOptimalPlan_continuous (hn : 0 < n) (hx₀ : x₀ ∈ interior s)
    (hd : StrictMonoOn (d x₀) (Ici 0)) (hE : IsEffortSchedule E) :
    ¬ ∃ ψStar, IsUniformlyTrueOptimalPlan volume s d E x₀ ψStar := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  rintro ⟨ψStar, hψ⟩
  obtain ⟨hψ_in, hψ_opt⟩ := isUniformlyTrueOptimalPlan_iff.mp hψ
  have hψ_nn : 0 ≤ ψStar x₀ 1 :=
    ((isSearchPlanOn_iff.mp (inPlanClass_iff.mp hψ_in).1).1 1 zero_le_one).nonneg x₀
  have hE1_pos : 0 < E 1 := (isEffortSchedule_iff.mp hE).2.2 1 zero_lt_one
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  let Bseq : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦ Metric.ball x₀ (1 / ((k : ℝ) + 1))
  have hanti : Antitone Bseq := fun k₁ k₂ hle ↦ Metric.ball_subset_ball
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 1))
  have hinter : (⋂ k, Bseq k) = {x₀} := by
    ext x; simp only [Bseq, mem_iInter, Metric.mem_ball, mem_singleton_iff]
    refine ⟨fun hall ↦ dist_le_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) fun k ↦ (hall k).le), ?_⟩
    rintro rfl k; simp only [dist_self]; positivity
  have hmeas_lim : Tendsto (fun k ↦ volume (Bseq k)) atTop (𝓝 0) := by
    have hfin : volume (Bseq 0) ≠ ⊤ :=
      (measure_ball_lt_top (μ := volume) (x := x₀) (r := 1 / ((0 : ℕ) + 1 : ℝ))).ne
    have ht := tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_ball.nullMeasurableSet) hanti
      ⟨0, hfin⟩
    rwa [hinter, measure_singleton] at ht
  have hreal_lim : Tendsto (fun k ↦ (volume (Bseq k)).toReal) atTop (𝓝 0) := by
    have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmeas_lim
    rwa [ENNReal.toReal_zero] at ht
  have hseq0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨k, hkr, hk_vol⟩ := ((hseq0.eventually (Iio_mem_nhds hr_pos)).and
    (hreal_lim.eventually (Iio_mem_nhds (div_pos hE1_pos (by linarith : 0 < ψStar x₀ 1 + 1)))))
    |>.exists
  let δ : ℝ := 1 / ((k : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  let φδ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x τ ↦
    (Metric.ball x₀ δ).indicator (fun _ ↦ E τ / (volume (Metric.ball x₀ δ)).toReal) x
  have hφδ_in := inPlanClass_ballIndicator hδ_pos ((Metric.ball_subset_ball hkr.le).trans hr_sub) hE
  have hvol_pos : 0 < (volume (Metric.ball x₀ δ)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hδ_pos).ne' measure_ball_lt_top.ne
  have hgt_eff : ψStar x₀ 1 < φδ x₀ 1 := by
    dsimp [φδ]; rw [indicator_of_mem (Metric.mem_ball_self hδ_pos), lt_div_iff₀ hvol_pos]
    have h1 := (lt_div_iff₀ (by linarith : 0 < ψStar x₀ 1 + 1)).mp hk_vol
    dsimp [Bseq, δ] at h1 ⊢; nlinarith
  have hopt_le := hψ_opt φδ hφδ_in 1 zero_le_one
  rw [trueDetectionProb_apply, trueDetectionProb_apply] at hopt_le
  exact (hd hψ_nn (hψ_nn.trans hgt_eff.le) hgt_eff).not_ge hopt_le

/-- Specialization of `sec5_not_exists_trueOptimalPlan_continuous` to regular detection
functions. -/
theorem sec5_not_exists_trueOptimalPlan_of_regular (hn : 0 < n) (hx₀ : x₀ ∈ interior s)
    (hd : IsRegularDetectionOn s d) (hE : IsEffortSchedule E) :
    ¬ ∃ ψStar, IsUniformlyTrueOptimalPlan volume s d E x₀ ψStar :=
  sec5_not_exists_trueOptimalPlan_continuous hn hx₀ (hd.strictMonoOn (interior_subset hx₀)) hE

end ContinuousTrueOptimality

end UniformTrueOptimality

/-! ### Section 6: Support-vanishing discrepancy and asymptotic convergence of `P#` -/

section VanishingSupportCounterexample

/-- Continuous target probability density `(3 / 2) * ‖x‖ ^ 2` on the closed unit ball
`Metric.closedBall 0 1` in `EuclideanSpace ℝ (Fin 1)` (and `0` outside), vanishing at `0` while
containing `0` in its topological and measure-theoretic supports. -/
@[expose]
noncomputable def vanishingOriginDensity (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).indicator (fun z ↦ (3 / 2 : ℝ) * ‖z‖ ^ 2) x

/-- Definitional unfolding of `vanishingOriginDensity`. -/
theorem vanishingOriginDensity_def (x : EuclideanSpace ℝ (Fin 1)) :
    vanishingOriginDensity x = (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).indicator
      (fun z ↦ (3 / 2 : ℝ) * ‖z‖ ^ 2) x := rfl

/-- Vanishing of `vanishingOriginDensity` at the origin `0`. -/
@[grind =]
theorem vanishingOriginDensity_zero : vanishingOriginDensity 0 = 0 := by
  simp [vanishingOriginDensity_def]

@[simp, grind =]
lemma vanishingOriginDensity_of_mem {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    vanishingOriginDensity x = (3 / 2 : ℝ) * ‖x‖ ^ 2 := indicator_of_mem hx _

@[simp, grind =]
lemma vanishingOriginDensity_of_notMem {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    vanishingOriginDensity x = 0 := indicator_of_notMem hx _

/-- Continuity of `vanishingOriginDensity` on `Metric.closedBall 0 1`. -/
theorem thm61_continuousOn_vanishingOriginDensity :
    ContinuousOn vanishingOriginDensity (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
  ((show Continuous fun z : EuclideanSpace ℝ (Fin 1) ↦ (3 / 2 : ℝ) * ‖z‖ ^ 2 by
      fun_prop).continuousOn).congr fun _ hx ↦ vanishingOriginDensity_of_mem hx

/-- `vanishingOriginDensity` is a valid normalized target probability density on
`Metric.closedBall 0 1 ⊆ EuclideanSpace ℝ (Fin 1)` under Lebesgue `volume`. -/
theorem thm61_isTargetDensityOn_vanishingOriginDensity :
    IsTargetDensityOn volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
      vanishingOriginDensity := by
  let s : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  rw [isTargetDensityOn_iff]
  refine ⟨fun x hx ↦ by rw [vanishingOriginDensity_of_mem hx]; positivity,
    fun x hx ↦ vanishingOriginDensity_of_notMem hx,
    thm61_continuousOn_vanishingOriginDensity.integrableOn_compact (isCompact_closedBall 0 1), ?_⟩
  have hind : ∫ x in s, vanishingOriginDensity x ∂volume = ∫ x : EuclideanSpace ℝ (Fin 1),
      (Icc (0 : ℝ) 1).indicator (fun r : ℝ ↦ (3 / 2 : ℝ) * r ^ 2) ‖x‖ ∂volume := by
    rw [← integral_indicator measurableSet_closedBall]; congr 1 with x
    by_cases hx : x ∈ s
    · simp [s, hx, show ‖x‖ ∈ Icc (0 : ℝ) 1 from ⟨norm_nonneg x, by simpa [s] using hx⟩]
    · simp [s, hx, show ‖x‖ ∉ Icc (0 : ℝ) 1 from fun h ↦ hx (by simpa [s] using h.2)]
  rw [hind, integral_fun_norm_addHaar (E := EuclideanSpace ℝ (Fin 1)) volume]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
  have hball : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) = 2 := by
    rw [Measure.real,
      InnerProductSpace.volume_ball_of_dim_odd (k := 0) (by simp) (0 : EuclideanSpace ℝ (Fin 1)) 1]
    norm_num
  have hinter_Ioc : Ioi (0 : ℝ) ∩ Icc 0 1 = Ioc 0 1 :=
    Set.ext fun _ ↦ ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, h.1.le, h.2⟩⟩
  rw [hdim, hball]
  simp only [Nat.sub_self, pow_zero, one_smul, smul_eq_mul, one_mul]
  rw [setIntegral_indicator measurableSet_Icc, hinter_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hFTC : ∫ y in (0 : ℝ)..1, (3 / 2 : ℝ) * y ^ 2 = (1 / 2 : ℝ) * 1 ^ 3 - (1 / 2 : ℝ) * 0 ^ 3 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ by convert (hasDerivAt_pow 3 y).const_mul (1 / 2 : ℝ) using 1; ring)
      ((show Continuous fun y : ℝ ↦ (3 / 2 : ℝ) * y ^ 2 by fun_prop).intervalIntegrable 0 1)
  rw [hFTC]; norm_num

/-- Membership of the origin `0` in the topological support `tsupport` of
`vanishingOriginDensity`. -/
theorem thm61_zero_mem_tsupport_vanishingOriginDensity :
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ tsupport vanishingOriginDensity := by
  rw [tsupport, Metric.mem_closure_iff]
  intro ε hε
  let r : ℝ := min (ε / 2) 1
  have hr_pos : 0 < r := lt_min (half_pos hε) zero_lt_one
  have hr_le : r ≤ 1 := min_le_right _ _
  have hr_lt : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  let x : EuclideanSpace ℝ (Fin 1) := r • EuclideanSpace.single 0 1
  have hx_norm : ‖x‖ = r := by simp [x, norm_smul, Real.norm_of_nonneg hr_pos.le]
  have hx_mem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    simpa [hx_norm] using hr_le
  refine ⟨x, Function.mem_support.mpr ?_, by simpa [dist_zero_left, hx_norm] using hr_lt⟩
  rw [vanishingOriginDensity_of_mem hx_mem, hx_norm]; positivity

/-- Membership of the origin `0` in the measure-theoretic support `Measure.support` of the
probability distribution `volume.withDensity (fun x ↦ ENNReal.ofReal (vanishingOriginDensity x))`.
-/
theorem thm61_zero_mem_support_vanishingOriginDensity :
    (0 : EuclideanSpace ℝ (Fin 1)) ∈
      (volume.withDensity (fun x ↦ ENNReal.ofReal (vanishingOriginDensity x))).support := by
  rw [Metric.nhds_basis_ball.mem_measureSupport]
  intro ε hε
  let r : ℝ := min (ε / 2) 1
  have hr_pos : 0 < r := lt_min (half_pos hε) zero_lt_one
  have hr_le : r ≤ 1 := min_le_right _ _
  have hr_lt : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  let x₁ : EuclideanSpace ℝ (Fin 1) := (r / 2) • EuclideanSpace.single 0 1
  have hx₁_norm : ‖x₁‖ = r / 2 := by simp [x₁, norm_smul, Real.norm_of_nonneg (half_pos hr_pos).le]
  let B : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball x₁ (r / 4)
  have hB_sub : B ⊆ Metric.ball 0 ε := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have hd : ‖z - x₁‖ < r / 4 := by simpa [B, dist_eq_norm] using hz
    linarith [norm_le_insert' z x₁]
  have hlow : ∀ z ∈ B, ENNReal.ofReal ((3 / 2 : ℝ) * (r / 4) ^ 2) ≤
      ENNReal.ofReal (vanishingOriginDensity z) := fun z hz ↦ by
    have hd : ‖z - x₁‖ < r / 4 := by simpa [B, dist_eq_norm] using hz
    have htri_low : ‖x₁‖ ≤ ‖z‖ + ‖z - x₁‖ := by rw [norm_sub_rev]; exact norm_le_insert' x₁ z
    have hz_mem : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith [norm_le_insert' z x₁]
    rw [vanishingOriginDensity_of_mem hz_mem]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith : r / 4 ≤ ‖z‖) 2) (by positivity))
  have hpos_B : 0 < (volume.withDensity (fun x ↦ ENNReal.ofReal (vanishingOriginDensity x))) B := by
    rw [withDensity_apply _ measurableSet_ball]
    calc 0 < ENNReal.ofReal ((3 / 2 : ℝ) * (r / 4) ^ 2) * volume B :=
          ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
            (Metric.measure_ball_pos volume x₁ (by positivity)).ne'
      _ = ∫⁻ _ in B, ENNReal.ofReal ((3 / 2 : ℝ) * (r / 4) ^ 2) ∂volume := by simp
      _ ≤ ∫⁻ z in B, ENNReal.ofReal (vanishingOriginDensity z) ∂volume :=
        setLIntegral_mono' measurableSet_ball hlow
  exact hpos_B.trans_le (measure_mono hB_sub)

/-- Under `vanishingOriginDensity` and `expSensor 1`, Stone's water-filling plan allocates `0`
effort at `0` at every time `t`. -/
theorem thm61_waterFillingPlan_vanishingOriginDensity_zero (E : ℝ → ℝ) (t : ℝ) :
    waterFillingPlan volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
      vanishingOriginDensity (expSensor 1) E 0 t = 0 := by
  have hπ := thm61_isTargetDensityOn_vanishingOriginDensity
  have hd := isRegularDetectionOn_expSensor
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) zero_lt_one
  have hd_meas := aestronglyMeasurable_detection_mul_of_homogeneous hπ
    (isHomogeneousDetectionOn_expSensor (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) 1)
  rw [waterFillingPlan_def]
  refine (invMarginalReturn_eq_zero_iff hd 0 (invTotalMarginal_pos hπ hd hd_meas (E t))).mpr ?_
  rw [marginalReturn_eq_zero_of_pi_eq_zero vanishingOriginDensity_zero 0]; simp

/-- Under `vanishingOriginDensity` and `expSensor 1`, the true detection probability at `0` of
Stone's water-filling plan vanishes identically for all `t`. -/
theorem thm61_trueDetectionProb_vanishingOriginDensity (E : ℝ → ℝ) (t : ℝ) :
    trueDetectionProb (expSensor 1) (0 : EuclideanSpace ℝ (Fin 1))
      (fun x ↦ waterFillingPlan volume (Metric.closedBall 0 1)
        vanishingOriginDensity (expSensor 1) E x t) = 0 := by
  rw [trueDetectionProb_apply, thm61_waterFillingPlan_vanishingOriginDensity_zero]; simp

/-- Counterexample showing that membership of `x₀` in both the topological support of a continuous
density `π` and the measure-theoretic support of `π dμ` does not suffice for
`trueDetectionProb → 1` when `π x₀ = 0`: for `vanishingOriginDensity`, `expSensor 1`, and linear
effort `E t = t`, all standing regularity, support, and divergence hypotheses hold, yet
`trueDetectionProb` is identically `0` and does not converge to `1`. -/
theorem thm61_not_tendsto_vanishingOriginDensity :
    IsTargetDensityOn volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
        vanishingOriginDensity ∧
      ContinuousOn vanishingOriginDensity (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ tsupport vanishingOriginDensity ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈
        (volume.withDensity (fun x ↦ ENNReal.ofReal (vanishingOriginDensity x))).support ∧
      IsRegularDetectionOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) (expSensor 1) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
        Tendsto (expSensor 1 x) atTop (𝓝 1)) ∧
      IsEffortSchedule (fun t : ℝ ↦ t) ∧ Tendsto (fun t : ℝ ↦ t) atTop atTop ∧
      ¬ Tendsto (fun t : ℝ ↦ trueDetectionProb (expSensor 1) (0 : EuclideanSpace ℝ (Fin 1))
          (fun x ↦ waterFillingPlan volume (Metric.closedBall 0 1)
            vanishingOriginDensity (expSensor 1) (fun τ ↦ τ) x t)) atTop (𝓝 1) := by
  refine ⟨thm61_isTargetDensityOn_vanishingOriginDensity,
    thm61_continuousOn_vanishingOriginDensity, thm61_zero_mem_tsupport_vanishingOriginDensity,
    thm61_zero_mem_support_vanishingOriginDensity, isRegularDetectionOn_expSensor _ zero_lt_one,
    fun x _ ↦ ?_, isEffortSchedule_iff.mpr ⟨fun _ ht ↦ ht, monotoneOn_id, fun _ ht ↦ ht⟩,
    tendsto_id, fun htend ↦ ?_⟩
  · have hlim : Tendsto (fun y : ℝ ↦ 1 - Real.exp (-y)) atTop (𝓝 (1 - 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    rw [sub_zero] at hlim
    exact hlim.congr fun y ↦ by simp
  · have hzero := (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop)).congr fun t ↦
      (thm61_trueDetectionProb_vanishingOriginDensity (fun τ ↦ τ) t).symm
    exact zero_ne_one (tendsto_nhds_unique hzero htend)

end VanishingSupportCounterexample

/-! ### Repaired asymptotic convergence theorems and discrete remark -/

section AsymptoticConvergence

/-- Asymptotic certainty of true detection under Stone's water-filling plan over a general measure
space: if `π` is a target density on `(μ, s)`, `d` is regular on `s` with product measurability on
`μ.restrict s` and `lim_{y → ∞} d x y = 1` for all `x ∈ s`, `x₀ ∈ s` satisfies `0 < π x₀`, and
`lim_{t → ∞} E t = +∞`, then `lim_{t → ∞} trueDetectionProb d x₀ (waterFillingPlan · t) = 1`. -/
theorem tendsto_trueDetectionProb_waterFillingPlan_atTop {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s : Set X} {π : X → ℝ} {d : X → ℝ → ℝ} {E : ℝ → ℝ} {x₀ : X}
    (hπ : IsTargetDensityOn μ s π) (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    (hd_lim : ∀ x ∈ s, Tendsto (d x) atTop (𝓝 1)) (hx₀ : x₀ ∈ s) (hπ_pos : 0 < π x₀)
    (hE_lim : Tendsto E atTop atTop) :
    Tendsto (fun t ↦ trueDetectionProb d x₀ (fun x ↦ waterFillingPlan μ s π d E x t))
      atTop (𝓝 1) :=
  (hd_lim x₀ hx₀).comp (tendsto_waterFillingPlan_atTop hπ hd hd_meas hx₀ hπ_pos hE_lim)

/-- Continuous Euclidean specialization of `tendsto_trueDetectionProb_waterFillingPlan_atTop` on
`EuclideanSpace ℝ (Fin n)` under Lebesgue `volume`. -/
theorem tendsto_trueDetectionProb_continuous_atTop {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin n))} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {d : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {E : ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hπ : IsTargetDensityOn volume s π) (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (volume.restrict s))
    (hd_lim : ∀ x ∈ s, Tendsto (d x) atTop (𝓝 1)) (hx₀ : x₀ ∈ s) (hπ_pos : 0 < π x₀)
    (hE_lim : Tendsto E atTop atTop) :
    Tendsto (fun t ↦ trueDetectionProb d x₀ (fun x ↦ waterFillingPlan volume s π d E x t))
      atTop (𝓝 1) :=
  tendsto_trueDetectionProb_waterFillingPlan_atTop hπ hd hd_meas hd_lim hx₀ hπ_pos hE_lim

/-- Joint asymptotic convergence of both subjective and true detection probabilities to `1` under
Stone's water-filling plan when `0 < π x₀` and `lim_{t → ∞} E t = +∞`. -/
theorem thm61_tendsto_subjective_and_true_atTop {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s : Set X} {π : X → ℝ} {d : X → ℝ → ℝ} {E : ℝ → ℝ} {x₀ : X}
    (hπ : IsTargetDensityOn μ s π) (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    (hd_lim : ∀ x ∈ s, Tendsto (d x) atTop (𝓝 1)) (hx₀ : x₀ ∈ s) (hπ_pos : 0 < π x₀)
    (hE_lim : Tendsto E atTop atTop) :
    Tendsto (fun t ↦ subjectiveDetectionProb μ s π d (fun x ↦ waterFillingPlan μ s π d E x t))
        atTop (𝓝 1) ∧
      Tendsto (fun t ↦ trueDetectionProb d x₀ (fun x ↦ waterFillingPlan μ s π d E x t))
        atTop (𝓝 1) :=
  ⟨tendsto_subjectiveDetectionProb_waterFillingPlan_atTop hπ hd hd_meas hE_lim
    (Eventually.of_forall fun x hpos ↦ hd_lim x
      (by by_contra hxs; linarith [(isTargetDensityOn_iff.mp hπ).2.1 x hxs])),
    tendsto_trueDetectionProb_waterFillingPlan_atTop hπ hd hd_meas hd_lim hx₀ hπ_pos hE_lim⟩

/-- Discrete specialization of asymptotic true detection convergence on `ℕ` under `Measure.count`
for any uniformly optimal search plan `φStar`, requiring no separate measurability hypothesis. -/
theorem rem61_tendsto_trueDetectionProb_discrete_atTop {s : Set ℕ} {π : ℕ → ℝ} {d : ℕ → ℝ → ℝ}
    {E : ℝ → ℝ} {x₀ : ℕ} {φStar : ℕ → ℝ → ℝ} (hπ : IsTargetDensityOn Measure.count s π)
    (hd : IsRegularDetectionOn s d) (hd_lim : ∀ x ∈ s, Tendsto (d x) atTop (𝓝 1))
    (hx₀ : x₀ ∈ s) (hπ_pos : 0 < π x₀) (hE : IsEffortSchedule E) (hE_lim : Tendsto E atTop atTop)
    (hφStar : IsUniformlyOptimalPlan Measure.count s π d E φStar) :
    Tendsto (fun t ↦ trueDetectionProb d x₀ (fun x ↦ φStar x t)) atTop (𝓝 1) := by
  have huniq := eq_waterFillingPlan_of_isUniformlyOptimalPlan_count hπ hd hE hφStar x₀ hx₀
  have htend := tendsto_trueDetectionProb_waterFillingPlan_atTop hπ hd
    (aestronglyMeasurable_detection_mul_count s π d) hd_lim hx₀ hπ_pos hE_lim
  refine htend.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩)
  dsimp only
  simp only [trueDetectionProb_apply, huniq t ht]

/-- Specialization of `rem61_tendsto_trueDetectionProb_discrete_atTop` to Stone's canonical
`waterFillingPlan` without requiring `IsEffortSchedule E`. -/
theorem rem61_tendsto_trueDetectionProb_discrete_waterFillingPlan_atTop {s : Set ℕ} {π : ℕ → ℝ}
    {d : ℕ → ℝ → ℝ} {E : ℝ → ℝ} {x₀ : ℕ} (hπ : IsTargetDensityOn Measure.count s π)
    (hd : IsRegularDetectionOn s d) (hd_lim : ∀ x ∈ s, Tendsto (d x) atTop (𝓝 1))
    (hx₀ : x₀ ∈ s) (hπ_pos : 0 < π x₀) (hE_lim : Tendsto E atTop atTop) :
    Tendsto (fun t ↦ trueDetectionProb d x₀
      (fun x ↦ waterFillingPlan Measure.count s π d E x t)) atTop (𝓝 1) :=
  tendsto_trueDetectionProb_waterFillingPlan_atTop hπ hd
    (aestronglyMeasurable_detection_mul_count s π d) hd_lim hx₀ hπ_pos hE_lim

/-- For any uniformly optimal search plan `φStar` in the continuous Euclidean setting over a
measurable region `s`, the true detection probability converges to `1` for
`volume.restrict s`-almost every target location `x₀` satisfying `0 < π x₀`. -/
theorem thm61_tendsto_trueDetectionProb_ae_of_isUniformlyOptimalPlan {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s)
    {π : EuclideanSpace ℝ (Fin n) → ℝ} {d : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {E : ℝ → ℝ}
    {φStar : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hπ : IsTargetDensityOn volume s π)
    (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (volume.restrict s))
    (hd_lim : ∀ x ∈ s, Tendsto (d x) atTop (𝓝 1)) (hE : IsEffortSchedule E)
    (hE_lim : Tendsto E atTop atTop) (hφStar : IsUniformlyOptimalPlan volume s π d E φStar) :
    ∀ᵐ x₀ ∂(volume.restrict s), 0 < π x₀ →
      Tendsto (fun t ↦ trueDetectionProb d x₀ (fun x ↦ φStar x t)) atTop (𝓝 1) := by
  filter_upwards [ae_restrict_mem hs,
    ae_forall_nat_eq_waterFillingPlan_of_isUniformlyOptimalPlan hπ hd hd_meas hE hφStar]
    with x₀ hx₀ hnat hπ_pos
  have hwf_lim : Tendsto (waterFillingPlan volume s π d E x₀) atTop atTop :=
    tendsto_waterFillingPlan_atTop hπ hd hd_meas hx₀ hπ_pos hE_lim
  have hφ_lim : Tendsto (φStar x₀) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    obtain ⟨T, hT⟩ := tendsto_atTop_atTop.mp hwf_lim M
    obtain ⟨k, hk⟩ := exists_nat_ge (max T 0)
    refine ⟨(k : ℝ), fun t ht ↦ ?_⟩
    have hT_le : T ≤ (k : ℝ) := (le_max_left T 0).trans hk
    calc M ≤ waterFillingPlan volume s π d E x₀ (k : ℝ) := hT (k : ℝ) hT_le
      _ = φStar x₀ (k : ℝ) := (hnat k).symm
      _ ≤ φStar x₀ t := hφStar.1.1.2 x₀ hx₀ k.cast_nonneg (k.cast_nonneg.trans ht) ht
  exact (hd_lim x₀ hx₀).comp hφ_lim

/-- Pointwise necessity of Stone's canonical `waterFillingPlan` in Theorem 6.1: in positive
Euclidean dimension `0 < n`, modifying `waterFillingPlan` to `0` at `{x₀}` yields an
`IsUniformlyOptimalPlan` whose true detection probability at `x₀` vanishes identically and does not
converge to `1`. -/
theorem thm61_exists_isUniformlyOptimalPlan_not_tendsto {n : ℕ} (hn : 0 < n)
    {s : Set (EuclideanSpace ℝ (Fin n))} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {d : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {E : ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hπ : IsTargetDensityOn volume s π) (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (volume.restrict s))
    (hx₀ : x₀ ∈ s) (hE : IsEffortSchedule E) :
    ∃ φStar, IsUniformlyOptimalPlan volume s π d E φStar ∧
      (∀ t, trueDetectionProb d x₀ (fun x ↦ φStar x t) = 0) ∧
      ¬ Tendsto (fun t ↦ trueDetectionProb d x₀ (fun x ↦ φStar x t)) atTop (𝓝 1) := by
  let φ' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun x t ↦ if x = x₀ then 0 else waterFillingPlan volume s π d E x t
  have hopt := isUniformlyOptimalPlan_zero_at_singleton_continuous hn hπ hd hd_meas hE x₀
  have hzero : ∀ t, trueDetectionProb d x₀ (fun x ↦ φ' x t) = 0 := fun t ↦ by
    rw [trueDetectionProb_apply]
    simp only [φ', ↓reduceIte]
    exact hd.1.2 x₀ hx₀
  refine ⟨φ', hopt, hzero, fun htend ↦ ?_⟩
  have htend0 : Tendsto (fun t ↦ trueDetectionProb d x₀ (fun x ↦ φ' x t)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun t ↦ (hzero t).symm
  exact zero_ne_one (tendsto_nhds_unique htend0 htend)

/-- In a discrete space equipped with the discrete topology and counting measure, membership in the
measure-theoretic support of `Measure.count.withDensity (fun x ↦ ENNReal.ofReal (π x))` coincides
with strict positivity `0 < π x₀`. -/
theorem rem61_mem_support_discrete_iff_pos {X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (π : X → ℝ) (x₀ : X) :
    x₀ ∈ (Measure.count.withDensity (fun x ↦ ENNReal.ofReal (π x))).support ↔ 0 < π x₀ := by
  have hsing : (Measure.count.withDensity (fun x ↦ ENNReal.ofReal (π x))) {x₀} =
      ENNReal.ofReal (π x₀) := by
    rw [withDensity_apply _ (measurableSet_singleton x₀), setLIntegral_congr_fun
      (measurableSet_singleton x₀) (fun x hx ↦ by rw [mem_singleton_iff.mp hx])]
    simp
  rw [(nhds_basis_opens x₀).mem_measureSupport]
  refine ⟨fun hsupp ↦ ?_, fun hpos U ⟨hx₀U, _⟩ ↦ ?_⟩
  · have hpos := hsupp {x₀} ⟨mem_singleton x₀, isOpen_discrete {x₀}⟩
    rwa [hsing, ENNReal.ofReal_pos] at hpos
  · exact (hsing.symm ▸ ENNReal.ofReal_pos.mpr hpos).trans_le
      (measure_mono (singleton_subset_iff.mpr hx₀U))

end AsymptoticConvergence

/-! ### Scaled non-exhaustive regular sensor `c * (1 - exp (-y))` -/

section NonExhaustiveRegularSensor

/-- Spatially homogeneous scaled exponential sensor `(x, y) ↦ c * (1 - exp (-y))` with asymptotic
detection ceiling `c`. -/
@[expose]
noncomputable def scaledExpSensor {X : Type*} (c : ℝ) (_ : X) (y : ℝ) : ℝ :=
  c * (1 - Real.exp (-y))

/-- Definitional unfolding of `scaledExpSensor`. -/
theorem scaledExpSensor_def {X : Type*} (c : ℝ) (x : X) (y : ℝ) :
    scaledExpSensor c x y = c * (1 - Real.exp (-y)) := rfl

@[simp, grind =]
lemma scaledExpSensor_apply {X : Type*} (c : ℝ) (x : X) (y : ℝ) :
    scaledExpSensor c x y = c * (1 - Real.exp (-y)) := rfl

private lemma hasDerivAt_scaledExpSensor (c y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ c * (1 - Real.exp (-z))) (c * Real.exp (-y)) y := by
  have hexp : HasDerivAt (fun z : ℝ ↦ Real.exp (-z)) (Real.exp (-y) * (-1)) y := by
    simpa using (hasDerivAt_id y).neg.exp
  convert (hexp.const_sub (1 : ℝ)).const_mul c using 1; ring

/-- Marginal detection derivative `c * exp (-y)` of `scaledExpSensor c` on `[0, ∞)`. -/
theorem rem62_detectionDeriv_scaledExpSensor {X : Type*} (c : ℝ) (x : X) {y : ℝ} (hy : 0 ≤ y) :
    detectionDeriv (scaledExpSensor c) x y = c * Real.exp (-y) :=
  (hasDerivAt_scaledExpSensor c y).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 y hy)

/-- `scaledExpSensor c` is a Koopman–de Guenin regular detection function on any possibility region
`s` whenever `0 < c` and `c ≤ 1`. -/
theorem rem62_isRegularDetectionOn_scaledExpSensor {X : Type*} (s : Set X) {c : ℝ}
    (hc_pos : 0 < c) (hc_le : c ≤ 1) : IsRegularDetectionOn s (scaledExpSensor c) := by
  have hcont : Continuous (fun y : ℝ ↦ c * Real.exp (-y)) := by fun_prop
  rw [isRegularDetectionOn_iff, isDetectionFunctionOn_iff]
  refine ⟨⟨fun _ _ y hy ↦ ⟨mul_nonneg hc_pos.le
        (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)]),
      (mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-y)] : 1 - Real.exp (-y) ≤ 1)
        hc_pos.le).trans (by linarith)⟩, fun _ _ ↦ by simp⟩,
    fun _ _ y _ ↦ (hasDerivAt_scaledExpSensor c y).differentiableAt.differentiableWithinAt,
    fun x _ ↦ hcont.continuousOn.congr fun y hy ↦ rem62_detectionDeriv_scaledExpSensor c x hy,
    fun x _ y hy ↦ rem62_detectionDeriv_scaledExpSensor c x hy ▸ mul_pos hc_pos (Real.exp_pos (-y)),
    fun x _ _ hy₁ _ hy₂ hlt ↦ by
      rw [rem62_detectionDeriv_scaledExpSensor c x hy₁,
        rem62_detectionDeriv_scaledExpSensor c x hy₂]
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg hlt)) hc_pos⟩

/-- As effort `y → ∞`, `scaledExpSensor c x y` converges to `c`. -/
theorem rem62_tendsto_scaledExpSensor_atTop {X : Type*} (c : ℝ) (x : X) :
    Tendsto (scaledExpSensor c x) atTop (𝓝 c) := by
  have hlim : Tendsto (fun y : ℝ ↦ c * (1 - Real.exp (-y))) atTop (𝓝 (c * (1 - 0))) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)).const_mul c
  rwa [sub_zero, mul_one] at hlim

/-- For `c < 1`, `scaledExpSensor c x` does not converge to `1` as `y → ∞`. -/
theorem rem62_not_tendsto_scaledExpSensor_one {X : Type*} {c : ℝ} (hc_lt : c < 1) (x : X) :
    ¬ Tendsto (scaledExpSensor c x) atTop (𝓝 1) := fun htend ↦
  hc_lt.ne (tendsto_nhds_unique (rem62_tendsto_scaledExpSensor_atTop c x) htend)

section ScaledWaterFilling

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X} {π : X → ℝ} {E : ℝ → ℝ}
  {x₀ : X} {c : ℝ}

/-- Under `scaledExpSensor c` with `0 < c` and `c ≤ 1`, if `x₀ ∈ s`, `0 < π x₀`, and
`lim_{t → ∞} E t = +∞`, the true detection probability of Stone's water-filling plan converges to
`c`. -/
theorem rem62_tendsto_trueDetectionProb_scaledExpSensor (hc_pos : 0 < c) (hc_le : c ≤ 1)
    (hπ : IsTargetDensityOn μ s π) (hx₀ : x₀ ∈ s) (hπ_pos : 0 < π x₀)
    (hE_lim : Tendsto E atTop atTop) :
    Tendsto (fun t ↦ trueDetectionProb (scaledExpSensor c) x₀
      (fun x ↦ waterFillingPlan μ s π (scaledExpSensor c) E x t)) atTop (𝓝 c) :=
  (rem62_tendsto_scaledExpSensor_atTop c x₀).comp
    (tendsto_waterFillingPlan_atTop hπ (rem62_isRegularDetectionOn_scaledExpSensor s hc_pos hc_le)
      (aestronglyMeasurable_detection_mul_of_homogeneous hπ
        (isHomogeneousDetectionOn_iff.mpr fun _ _ _ _ ↦ rfl :
          IsHomogeneousDetectionOn s (scaledExpSensor c) (fun y ↦ c * (1 - Real.exp (-y)))))
      hx₀ hπ_pos hE_lim)

/-- For `0 < c < 1`, `scaledExpSensor c` is regular on `s`, yet the true detection probability of
Stone's water-filling plan does not converge to `1` as `t → ∞` whenever `x₀ ∈ s`, `0 < π x₀`, and
`lim_{t → ∞} E t = +∞`. -/
theorem rem62_not_tendsto_scaledExpSensor_prob_one (hc_pos : 0 < c) (hc_lt : c < 1)
    (hπ : IsTargetDensityOn μ s π) (hx₀ : x₀ ∈ s) (hπ_pos : 0 < π x₀)
    (hE_lim : Tendsto E atTop atTop) :
    ¬ Tendsto (fun t ↦ trueDetectionProb (scaledExpSensor c) x₀
      (fun x ↦ waterFillingPlan μ s π (scaledExpSensor c) E x t)) atTop (𝓝 1) := fun htend ↦
  hc_lt.ne (tendsto_nhds_unique
    (rem62_tendsto_trueDetectionProb_scaledExpSensor hc_pos hc_lt.le hπ hx₀ hπ_pos hE_lim) htend)

end ScaledWaterFilling

end NonExhaustiveRegularSensor

/-! ### Planar expanding-annulus plan and written-formula discrepancy checks -/

section ExpandingAnnulusRemark

/-- Strict decrease of `t ↦ exp (-t)` on `[0, ∞)`. -/
theorem rem63_strictAntiOn_exp_neg : StrictAntiOn (fun t : ℝ ↦ Real.exp (-t)) (Ici 0) :=
  fun _ _ _ _ hlt ↦ Real.exp_lt_exp.mpr (neg_lt_neg hlt)

/-- Any time-indexed family `φ` taking value `exp (-t)` at a location `x₀ ∈ s` for all `t ≥ 0`
violates cumulative time-monotonicity and therefore is not a valid search plan on `(μ, s)`. -/
theorem rem63_not_isSearchPlanOn_of_exp_neg {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {s : Set X} {x₀ : X} (hx₀ : x₀ ∈ s) {φ : X → ℝ → ℝ}
    (hφ : ∀ t ≥ 0, φ x₀ t = Real.exp (-t)) : ¬ IsSearchPlanOn μ s φ := by
  intro hplan
  have hmono := (isSearchPlanOn_iff.mp hplan).2 x₀ hx₀ (le_rfl : (0 : ℝ) ∈ Ici 0)
    (zero_le_one : (1 : ℝ) ∈ Ici 0) zero_le_one
  rw [hφ 0 le_rfl, hφ 1 zero_le_one] at hmono
  exact (rem63_strictAntiOn_exp_neg (le_rfl : (0 : ℝ) ∈ Ici 0) (zero_le_one : (1 : ℝ) ∈ Ici 0)
    zero_lt_one).not_ge hmono

/-- Concrete small-time negativity check at `W = 1`, `v = 1`, `σ = 1`, `t = 1 / 4` for the residual
annulus budget `W * v * t - π * (2 * σ ^ 2 * √(W * v / (π * σ ^ 2)) * √t) * exp (-t)`. -/
theorem rem63_written_annulus_budget_neg :
    (1 : ℝ) * 1 * (1 / 4) -
      Real.pi * (2 * (1 : ℝ) ^ 2 * Real.sqrt ((1 : ℝ) * 1 / (Real.pi * (1 : ℝ) ^ 2)) *
        Real.sqrt (1 / 4)) * Real.exp (-(1 / 4 : ℝ)) < 0 := by
  have hsqrt_quarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsimp_rad : Real.pi * (2 * (1 : ℝ) ^ 2 *
      Real.sqrt ((1 : ℝ) * 1 / (Real.pi * (1 : ℝ) ^ 2)) * (1 / 2)) = Real.sqrt Real.pi := by
    rw [one_pow, mul_one, mul_one, Real.sqrt_div zero_le_one, Real.sqrt_one]
    nth_rw 1 [(Real.mul_self_sqrt Real.pi_pos.le).symm]
    field_simp [hsqrt_pi_pos.ne']
  rw [hsqrt_quarter, hsimp_rad]
  have hsqrt_gt_one : 1 < Real.sqrt Real.pi :=
    Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.pi_gt_three])
  linarith [Real.add_one_le_exp (-(1 / 4 : ℝ)),
    mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))] :
      (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ))) hsqrt_pi_pos.le]

/-- For every choice of positive sweep width `W > 0`, search speed `v > 0`, and Gaussian scale
`σ > 0`, there exists `t > 0` at which the written residual annulus budget
`W * v * t - π * (2 * σ ^ 2 * √(W * v / (π * σ ^ 2)) * √t) * exp (-t)` is strictly negative. -/
theorem rem63_exists_written_annulus_budget_neg {W v σ : ℝ} (hW : 0 < W) (hv : 0 < v)
    (hσ : 0 < σ) :
    ∃ t > 0, W * v * t -
      Real.pi * (2 * σ ^ 2 * Real.sqrt (W * v / (Real.pi * σ ^ 2)) * Real.sqrt t) *
        Real.exp (-t) < 0 := by
  let A : ℝ := W * v
  have hA : 0 < A := mul_pos hW hv
  let C : ℝ := Real.pi * (2 * σ ^ 2 * Real.sqrt (W * v / (Real.pi * σ ^ 2)))
  have hC : 0 < C :=
    mul_pos Real.pi_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity)))
  let t : ℝ := min (1 / 2) ((C / (4 * A)) ^ 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (sq_pos_of_pos (by positivity))
  refine ⟨t, ht_pos, ?_⟩
  have hsqrt_t_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hsqrt_t_le : Real.sqrt t ≤ C / (4 * A) :=
    (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by positivity))
  have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-t) := by
    linarith [Real.add_one_le_exp (-t), min_le_left (1 / 2 : ℝ) ((C / (4 * A)) ^ 2)]
  have hAt : A * t ≤ (C / 4) * Real.sqrt t := by
    calc A * t = A * (Real.sqrt t * Real.sqrt t) := by rw [Real.mul_self_sqrt ht_pos.le]
      _ = (A * Real.sqrt t) * Real.sqrt t := by ring
      _ ≤ (A * (C / (4 * A))) * Real.sqrt t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_t_le hA.le) hsqrt_t_pos.le
      _ = (C / 4) * Real.sqrt t := by field_simp [hA.ne']
  have hCt : (C / 2) * Real.sqrt t ≤ C * Real.sqrt t * Real.exp (-t) := by
    calc (C / 2) * Real.sqrt t = C * Real.sqrt t * (1 / 2) := by ring
      _ ≤ C * Real.sqrt t * Real.exp (-t) :=
          mul_le_mul_of_nonneg_left hexp_ge (mul_pos hC hsqrt_t_pos).le
  have hstrict : (C / 4) * Real.sqrt t < (C / 2) * Real.sqrt t :=
    mul_lt_mul_of_pos_right (by linarith) hsqrt_t_pos
  dsimp only [A, C] at hAt hCt hstrict; linarith

/-- Cumulative search plan on `Plane` (`EuclideanSpace ℝ (Fin 2)`) placing unit effort density on
the expanding annulus `1 < ‖x‖ ^ 2 ≤ 1 + E t / π` for `t ≥ 0` and `0` elsewhere. -/
@[expose]
noncomputable def expandingAnnulusPlan (E : ℝ → ℝ) (x : Plane) (t : ℝ) : ℝ :=
  if 0 ≤ t ∧ 1 < ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ 1 + E t / Real.pi then 1 else 0

/-- Definitional unfolding of `expandingAnnulusPlan`. -/
theorem expandingAnnulusPlan_def (E : ℝ → ℝ) (x : Plane) (t : ℝ) :
    expandingAnnulusPlan E x t =
      if 0 ≤ t ∧ 1 < ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ 1 + E t / Real.pi then 1 else 0 := rfl

@[simp, grind =]
lemma expandingAnnulusPlan_zero (E : ℝ → ℝ) (t : ℝ) : expandingAnnulusPlan E 0 t = 0 := by
  simp [expandingAnnulusPlan_def]

/-- For any cumulative effort schedule `E`, `expandingAnnulusPlan E` is a valid cumulative search
plan in `InPlanClass volume Set.univ E` on `Plane`. -/
theorem rem63_inPlanClass_expandingAnnulusPlan {E : ℝ → ℝ} (hE : IsEffortSchedule E) :
    InPlanClass volume (univ : Set Plane) E (expandingAnnulusPlan E) := by
  obtain ⟨hE_nn, hE_mono, _⟩ := isEffortSchedule_iff.mp hE
  have hrad_eq : ∀ {t : ℝ}, 0 ≤ t → (fun x : Plane ↦ expandingAnnulusPlan E x t) =
      fun x : Plane ↦
        (Ioc (1 : ℝ) (1 + E t / Real.pi)).indicator (fun _ ↦ (1 : ℝ)) (‖x‖ ^ 2) := fun ht ↦ by
    ext x; simp [expandingAnnulusPlan_def, ht, indicator_apply]
  rw [inPlanClass_iff, isSearchPlanOn_iff]
  refine ⟨⟨fun t ht ↦ isAllocationOn_iff.mpr
      ⟨fun _ _ ↦ by rw [expandingAnnulusPlan_def]; split_ifs <;> norm_num,
        fun _ hx ↦ (hx trivial).elim, ?_⟩,
    fun x _ t₁ ht₁ t₂ ht₂ hle ↦ ?_⟩, fun t ht ↦ ?_⟩
  · rw [integrableOn_univ, hrad_eq ht]
    exact integrable_radial_sq_fin_two
      (((integrable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_const measure_Ioc_lt_top.ne)).integrableOn)
  · rw [expandingAnnulusPlan_def, expandingAnnulusPlan_def]
    split_ifs with h1 h2
    · exact le_rfl
    · have hdiv := div_le_div_of_nonneg_right (hE_mono ht₁ ht₂ hle) Real.pi_pos.le
      exact (h2 ⟨ht₂, h1.2.1, by linarith [h1.2.2]⟩).elim
    · norm_num
    · exact le_rfl
  · have hsub : Ioc (1 : ℝ) (1 + E t / Real.pi) ⊆ Ioi 0 := fun _ hu ↦ zero_lt_one.trans hu.1
    rw [effortCost_def, setIntegral_univ, hrad_eq ht, integral_radial_sq_fin_two,
      setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right hsub,
      setIntegral_const, Measure.real, Real.volume_Ioc, smul_eq_mul, mul_one,
      ENNReal.toReal_ofReal (by simpa using div_nonneg (hE_nn t ht) Real.pi_pos.le),
      add_sub_cancel_left, mul_div_cancel₀ _ Real.pi_pos.ne']

/-- At the origin `0 : Plane`, the true detection probability of `expandingAnnulusPlan E` under
`expSensor 1` vanishes at every time `t`. -/
theorem rem63_trueDetectionProb_expandingAnnulusPlan (E : ℝ → ℝ) (t : ℝ) :
    trueDetectionProb (expSensor 1) (0 : Plane) (fun x ↦ expandingAnnulusPlan E x t) = 0 := by simp

/-- As `t → ∞`, the true detection probability at `0 : Plane` of `expandingAnnulusPlan E` under
`expSensor 1` converges to `0`. -/
theorem rem63_tendsto_expandingAnnulusPlan (E : ℝ → ℝ) :
    Tendsto (fun t ↦ trueDetectionProb (expSensor 1) (0 : Plane)
      (fun x ↦ expandingAnnulusPlan E x t)) atTop (𝓝 0) :=
  (tendsto_const_nhds (x := (0 : ℝ))).congr fun t ↦
    (rem63_trueDetectionProb_expandingAnnulusPlan E t).symm

/-- The true detection probability at `0 : Plane` of `expandingAnnulusPlan E` under `expSensor 1`
never converges to `1` as `t → ∞`. -/
theorem rem63_not_tendsto_expandingAnnulusPlan_one (E : ℝ → ℝ) :
    ¬ Tendsto (fun t ↦ trueDetectionProb (expSensor 1) (0 : Plane)
      (fun x ↦ expandingAnnulusPlan E x t)) atTop (𝓝 1) := fun htend ↦
  zero_ne_one (tendsto_nhds_unique (rem63_tendsto_expandingAnnulusPlan E) htend)

/-- Kinematic planar search plan counterexample: for any positive sweep width `W > 0` and search
speed `v > 0`, the linear effort schedule `E t = W * v * t` satisfies `IsEffortSchedule`, diverges
to `+∞` as `t → ∞`, and admits the feasible plan `expandingAnnulusPlan (fun t ↦ W * v * t)` in
`InPlanClass volume Set.univ (fun t ↦ W * v * t)` whose true detection probability at `0 : Plane`
under `expSensor 1` converges to `0` (and hence not to `1`). -/
theorem rem63_kinematic_expandingAnnulusPlan {W v : ℝ} (hW : 0 < W) (hv : 0 < v) :
    IsEffortSchedule (fun t : ℝ ↦ W * v * t) ∧ Tendsto (fun t : ℝ ↦ W * v * t) atTop atTop ∧
      InPlanClass volume (univ : Set Plane) (fun t : ℝ ↦ W * v * t)
        (expandingAnnulusPlan (fun t : ℝ ↦ W * v * t)) ∧
      Tendsto (fun t ↦ trueDetectionProb (expSensor 1) (0 : Plane)
        (fun x ↦ expandingAnnulusPlan (fun τ ↦ W * v * τ) x t)) atTop (𝓝 0) ∧
      ¬ Tendsto (fun t ↦ trueDetectionProb (expSensor 1) (0 : Plane)
        (fun x ↦ expandingAnnulusPlan (fun τ ↦ W * v * τ) x t)) atTop (𝓝 1) := by
  have hWv : 0 < W * v := mul_pos hW hv
  have hE : IsEffortSchedule (fun t : ℝ ↦ W * v * t) := isEffortSchedule_iff.mpr
    ⟨fun _ ht ↦ mul_nonneg hWv.le ht, fun _ _ _ _ hle ↦ mul_le_mul_of_nonneg_left hle hWv.le,
      fun _ ht ↦ mul_pos hWv ht⟩
  exact ⟨hE, tendsto_id.const_mul_atTop hWv, rem63_inPlanClass_expandingAnnulusPlan hE,
    rem63_tendsto_expandingAnnulusPlan _, rem63_not_tendsto_expandingAnnulusPlan_one _⟩

end ExpandingAnnulusRemark

end Papers.arxiv_2601_00350
