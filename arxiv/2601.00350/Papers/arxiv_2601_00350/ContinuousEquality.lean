module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Liang Hong, "The true detection probability versus the subjective detection probability of a
uniformly optimal search plan", arXiv:2601.00350 (v1), https://arxiv.org/abs/2601.00350.
Original paper copyright (c) 2026 Liang Hong, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/


public import Papers.arxiv_2601_00350.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Continuous Equality and Non-Homogeneous Separation of Detection Probabilities

Formalization of Section 3.1.2 of Liang Hong (`arXiv:2601.00350v1`), establishing equality of
subjective and true detection probabilities and mean detection times under uniform continuous
priors and homogeneous sensors, together
with the non-homogeneous interval separation analysis and budget-threshold repair in the Remark
after Theorem 3.2.

## Main declarations

- **Continuous uniform equality**:
  `Papers.arxiv_2601_00350.uniformContinuousDensity`,
  `Papers.arxiv_2601_00350.isTargetDensityOn_uniformContinuousDensity`,
  `Papers.arxiv_2601_00350.subjectiveDetectionProb_eq_trueDetectionProb_continuous_uniform`,
  `Papers.arxiv_2601_00350.subjectiveMeanTime_eq_trueMeanTime_continuous_uniform`,
  `Papers.arxiv_2601_00350.subjectiveDetectionProb_eq_trueDetectionProb_continuous_uniform_ae`,
  `Papers.arxiv_2601_00350.exists_isUniformlyOptimalPlan_continuous_uniform_ne_trueDetectionProb`.
- **Non-homogeneous continuous separation (Remark after Theorem 3.2)**:
  `Papers.arxiv_2601_00350.rem32Density`, `Papers.arxiv_2601_00350.rem32Sensor`,
  `Papers.arxiv_2601_00350.isTargetDensityOn_rem32Density`,
  `Papers.arxiv_2601_00350.isRegularDetectionOn_rem32Sensor`,
  `Papers.arxiv_2601_00350.rem32_marginalReturn_zero`,
  `Papers.arxiv_2601_00350.rem32_invMarginalReturn_of_lt`,
  `Papers.arxiv_2601_00350.rem32_invMarginalReturn_of_le`,
  `Papers.arxiv_2601_00350.rem32_waterFillingPlan_of_fullSupport`,
  `Papers.arxiv_2601_00350.rem32_subjectiveDetectionProb_of_fullSupport`,
  `Papers.arxiv_2601_00350.rem32_trueDetectionProb_of_fullSupport`,
  `Papers.arxiv_2601_00350.rem32_subjectiveDetectionProb_ne_trueDetectionProb_iff`,
  `Papers.arxiv_2601_00350.rem32_counterexample_logMean`.
- **Planar disk benchmark**:
  `Papers.arxiv_2601_00350.ex2_uniformContinuousDensity_of_mem`,
  `Papers.arxiv_2601_00350.ex2_waterFillingPlan`,
  `Papers.arxiv_2601_00350.ex2_subjectiveDetectionProb`,
  `Papers.arxiv_2601_00350.ex2_trueDetectionProb`,
  `Papers.arxiv_2601_00350.ex2_subjectiveDetectionProb_eq_trueDetectionProb`,
  `Papers.arxiv_2601_00350.ex2_subjectiveMeanTime_eq_trueMeanTime`.

## Source correspondence

Source paper: Liang Hong, *The true detection probability versus the subjective detection
probability of a uniformly optimal search plan*, `arXiv:2601.00350v1`
(`TrueVsSubjective_optimalsearch_Arvix_v1.tex`):

- Theorem 3.2 (lines 436–507) and subsequent Remark (lines 509–546).
- Example 2 (lines 551–618).

## Formalization Notes

1. **Theorem 3.2 (lines 436–507) — Canonical `waterFillingPlan` vs.
   arbitrary `IsUniformlyOptimalPlan`**: In positive dimension `0 < n`, modifying Stone's
   `waterFillingPlan` to `0` at the Lebesgue-null singleton `{x₀}` preserves
   `IsUniformlyOptimalPlan` while making `trueDetectionProb` vanish at `x₀`
   (`exists_isUniformlyOptimalPlan_continuous_uniform_ne_trueDetectionProb`). Thus pointwise
   equality for all `x₀ ∈ s` requires Stone's canonical `waterFillingPlan` from Theorem 2.2
   (matching lines 485–506), whereas for an arbitrary `IsUniformlyOptimalPlan` equality holds
   `volume.restrict s`-almost everywhere
   (`subjectiveDetectionProb_eq_trueDetectionProb_continuous_uniform_ae`).
2. **Remark after Theorem 3.2 (lines 523–546)**: writes the threshold `1 / (b - a)` in place of
   `q_x(0) = x / (b - a)` and applies the full-support water-filling formula without requiring the
   full-support budget threshold `(ln (b / a)) ^ 2 / 2 ≤ E(t)`. Below that threshold, the
   characterization `P ≠ P# ↔ ln (b / a) ≠ (b - a) / x₀` fails at the logarithmic mean
   `x₀ = (b - a) / ln (b / a)`.
-/

public section

open Filter MeasureTheory Set Optimization.OptimalSearch
open scoped ENNReal Topology

namespace Papers.arxiv_2601_00350

/-! ### Section 3.1.2: Continuous uniform equality -/

section ContinuousUniform

/-- Uniform continuous probability density on a subset `s ⊆ EuclideanSpace ℝ (Fin n)`, taking
constant value `1 / (volume s).toReal` on `s` and `0` outside `s`. -/
@[expose]
noncomputable def uniformContinuousDensity {n : ℕ} (s : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  s.indicator (fun _ ↦ 1 / (volume s).toReal) x

/-- Definitional unfolding of `uniformContinuousDensity`. -/
theorem uniformContinuousDensity_def {n : ℕ} (s : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    uniformContinuousDensity s x = s.indicator (fun _ ↦ 1 / (volume s).toReal) x := rfl

@[simp, grind =] lemma uniformContinuousDensity_of_mem {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ s) :
    uniformContinuousDensity s x = 1 / (volume s).toReal := indicator_of_mem hx _

@[simp, grind =] lemma uniformContinuousDensity_of_notMem {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ s) :
    uniformContinuousDensity s x = 0 := indicator_of_notMem hx _

/-- `uniformContinuousDensity s` is a valid target probability density on `s` under Lebesgue
`volume` whenever `s` is measurable, bounded, and has positive Lebesgue measure. -/
theorem isTargetDensityOn_uniformContinuousDensity {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s) (hbdd : Bornology.IsBounded s)
    (hvol : 0 < volume s) :
    IsTargetDensityOn volume s (uniformContinuousDensity s) := by
  have hfin : volume s < ⊤ := hbdd.measure_lt_top
  have hreal_pos : 0 < (volume s).toReal := ENNReal.toReal_pos hvol.ne' hfin.ne
  rw [isTargetDensityOn_iff]
  refine ⟨fun x hx ↦ by rw [uniformContinuousDensity_of_mem hx]; positivity,
    fun x hx ↦ uniformContinuousDensity_of_notMem hx, ?_, ?_⟩
  · exact (integrableOn_const hfin.ne).congr_fun
      (fun x hx ↦ (uniformContinuousDensity_of_mem hx).symm) hs
  · rw [setIntegral_congr_fun hs fun x hx ↦ uniformContinuousDensity_of_mem hx,
      setIntegral_const, Measure.real, smul_eq_mul, mul_one_div_cancel hreal_pos.ne']

/-- Under a uniform prior on a bounded Euclidean region `s ⊆ EuclideanSpace ℝ (Fin n)` of positive
Lebesgue volume and a regular, spatially homogeneous detection function `d`, the subjective and true
detection probabilities of Stone's water-filling plan coincide at every `t ≥ 0`. -/
theorem subjectiveDetectionProb_eq_trueDetectionProb_continuous_uniform {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hbdd : Bornology.IsBounded s) (hvol : 0 < volume s)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ s) {π : EuclideanSpace ℝ (Fin n) → ℝ}
    (hπ : IsTargetDensityOn volume s π) (hπ_unif : ∀ x ∈ s, π x = 1 / (volume s).toReal)
    {d : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {d₀ : ℝ → ℝ} (hd : IsRegularDetectionOn s d)
    (hd_hom : IsHomogeneousDetectionOn s d d₀) {E : ℝ → ℝ} (hE : IsEffortSchedule E) :
    ∀ t ≥ 0,
      subjectiveDetectionProb volume s π d (fun x ↦ waterFillingPlan volume s π d E x t) =
        trueDetectionProb d x₀ (fun x ↦ waterFillingPlan volume s π d E x t) := by
  have hfin : volume s ≠ ⊤ := hbdd.measure_lt_top.ne
  have hreal_pos : 0 < (volume s).toReal := ENNReal.toReal_pos hvol.ne' hfin
  intro t ht
  have hEt : 0 ≤ E t := (isEffortSchedule_iff.mp hE).1 t ht
  rw [subjectiveDetectionProb_waterFillingPlan_uniform_homogeneous hπ hvol hfin hπ_unif hd hd_hom
      t hEt,
    trueDetectionProb_apply,
    waterFillingPlan_uniform_homogeneous hπ hvol hfin hπ_unif hd hd_hom x₀ hx₀ t hEt,
    isHomogeneousDetectionOn_iff.mp hd_hom x₀ hx₀ (E t / (volume s).toReal)
      (div_nonneg hEt hreal_pos.le)]

/-- Under a uniform prior on a bounded Euclidean region `s ⊆ EuclideanSpace ℝ (Fin n)` of positive
Lebesgue volume and a regular, spatially homogeneous detection function `d`, the subjective and true
mean detection times of Stone's water-filling plan coincide. -/
theorem subjectiveMeanTime_eq_trueMeanTime_continuous_uniform {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hbdd : Bornology.IsBounded s) (hvol : 0 < volume s)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ s) {π : EuclideanSpace ℝ (Fin n) → ℝ}
    (hπ : IsTargetDensityOn volume s π) (hπ_unif : ∀ x ∈ s, π x = 1 / (volume s).toReal)
    {d : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {d₀ : ℝ → ℝ} (hd : IsRegularDetectionOn s d)
    (hd_hom : IsHomogeneousDetectionOn s d d₀) {E : ℝ → ℝ} (hE : IsEffortSchedule E) :
    subjectiveMeanTime volume s π d (waterFillingPlan volume s π d E) =
      trueMeanTime d x₀ (waterFillingPlan volume s π d E) :=
  subjectiveMeanTime_eq_trueMeanTime_of_eq
    (subjectiveDetectionProb_eq_trueDetectionProb_continuous_uniform hbdd hvol hx₀ hπ hπ_unif hd
      hd_hom hE)

/-- For any uniformly optimal search plan `φStar` under a uniform prior on a measurable bounded
Euclidean region `s` of positive Lebesgue measure and a regular, spatially homogeneous detection
function `d`, the subjective and true detection probabilities coincide `volume.restrict s`-almost
everywhere at every `t ≥ 0`. -/
theorem subjectiveDetectionProb_eq_trueDetectionProb_continuous_uniform_ae {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s) (hbdd : Bornology.IsBounded s)
    (hvol : 0 < volume s) {π : EuclideanSpace ℝ (Fin n) → ℝ} (hπ : IsTargetDensityOn volume s π)
    (hπ_unif : ∀ x ∈ s, π x = 1 / (volume s).toReal)
    {d : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {d₀ : ℝ → ℝ} (hd : IsRegularDetectionOn s d)
    (hd_hom : IsHomogeneousDetectionOn s d d₀) {E : ℝ → ℝ} (hE : IsEffortSchedule E)
    {φStar : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hφStar : IsUniformlyOptimalPlan volume s π d E φStar) :
    ∀ t ≥ 0, ∀ᵐ x₀ ∂(volume.restrict s),
      subjectiveDetectionProb volume s π d (fun x ↦ φStar x t) =
        trueDetectionProb d x₀ (fun x ↦ φStar x t) := by
  have hd_meas := aestronglyMeasurable_detection_mul_of_homogeneous hπ hd_hom
  have hae := ae_eq_waterFillingPlan_of_isUniformlyOptimalPlan hπ hd hd_meas hE hφStar
  intro t ht
  have hprob : subjectiveDetectionProb volume s π d (fun x ↦ φStar x t) =
      subjectiveDetectionProb volume s π d (fun x ↦ waterFillingPlan volume s π d E x t) := by
    rw [subjectiveDetectionProb_def, subjectiveDetectionProb_def]
    exact integral_congr_ae ((hae t ht).mono fun x hx ↦ by dsimp at hx ⊢; rw [hx])
  filter_upwards [ae_restrict_mem hs, hae t ht] with x₀ hx₀ hxeq
  rw [hprob,
    subjectiveDetectionProb_eq_trueDetectionProb_continuous_uniform hbdd hvol hx₀ hπ hπ_unif hd
      hd_hom hE t ht,
    trueDetectionProb_apply, trueDetectionProb_apply, hxeq]

/-- Pointwise necessity of Stone's canonical `waterFillingPlan` in Theorem 3.2: in positive
dimension `0 < n`, modifying `waterFillingPlan` to `0` at `{x₀}` yields an
`IsUniformlyOptimalPlan` whose true detection probability at `x₀` vanishes identically (`0 < P` for
every `t > 0`). -/
theorem exists_isUniformlyOptimalPlan_continuous_uniform_ne_trueDetectionProb {n : ℕ}
    (hn : 0 < n) {s : Set (EuclideanSpace ℝ (Fin n))} (hbdd : Bornology.IsBounded s)
    (hvol : 0 < volume s) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ s)
    {π : EuclideanSpace ℝ (Fin n) → ℝ} (hπ : IsTargetDensityOn volume s π)
    (hπ_unif : ∀ x ∈ s, π x = 1 / (volume s).toReal)
    {d : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {d₀ : ℝ → ℝ} (hd : IsRegularDetectionOn s d)
    (hd_hom : IsHomogeneousDetectionOn s d d₀) {E : ℝ → ℝ} (hE : IsEffortSchedule E) :
    ∃ φStar, IsUniformlyOptimalPlan volume s π d E φStar ∧
      ∀ t > 0, trueDetectionProb d x₀ (fun x ↦ φStar x t) = 0 ∧
        trueDetectionProb d x₀ (fun x ↦ φStar x t) <
          subjectiveDetectionProb volume s π d (fun x ↦ φStar x t) := by
  have hd_meas := aestronglyMeasurable_detection_mul_of_homogeneous hπ hd_hom
  let φ' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun x t ↦ if x = x₀ then 0 else waterFillingPlan volume s π d E x t
  have hopt := isUniformlyOptimalPlan_zero_at_singleton_continuous hn hπ hd hd_meas hE x₀
  have hfin : volume s ≠ ⊤ := hbdd.measure_lt_top.ne
  have hreal_pos : 0 < (volume s).toReal := ENNReal.toReal_pos hvol.ne' hfin
  refine ⟨φ', hopt, fun t ht ↦ ?_⟩
  have htrue0 : trueDetectionProb d x₀ (fun x ↦ φ' x t) = 0 := by
    rw [trueDetectionProb_apply]
    simp only [φ', ↓reduceIte]
    exact hd.1.2 x₀ hx₀
  have hae := ae_eq_waterFillingPlan_of_isUniformlyOptimalPlan hπ hd hd_meas hE hopt t ht.le
  have hprob : subjectiveDetectionProb volume s π d (fun x ↦ φ' x t) =
      subjectiveDetectionProb volume s π d (fun x ↦ waterFillingPlan volume s π d E x t) := by
    rw [subjectiveDetectionProb_def, subjectiveDetectionProb_def]
    exact integral_congr_ae ((hae).mono fun x hx ↦ by dsimp only [φ'] at hx ⊢; rw [hx])
  have hEt_pos : 0 < E t := hE.2.2 t ht
  have hdiv_pos : 0 < E t / (volume s).toReal := div_pos hEt_pos hreal_pos
  have hsubj_pos : 0 < subjectiveDetectionProb volume s π d (fun x ↦ φ' x t) := by
    rw [hprob, subjectiveDetectionProb_waterFillingPlan_uniform_homogeneous hπ hvol hfin hπ_unif hd
      hd_hom t hEt_pos.le, ← isHomogeneousDetectionOn_iff.mp hd_hom x₀ hx₀ _ hdiv_pos.le,
      ← hd.1.2 x₀ hx₀]
    exact hd.strictMonoOn hx₀ (le_rfl : (0 : ℝ) ∈ Ici 0) hdiv_pos.le hdiv_pos
  exact ⟨htrue0, htrue0.symm ▸ hsubj_pos⟩

end ContinuousUniform

/-! ### Remark after Theorem 3.2: Non-homogeneous continuous sensor and threshold discrepancy -/

section RemarkAfterThm32

/-- Uniform probability density on the open interval `Ioo a b ⊆ ℝ`, taking constant value
`1 / (b - a)` on `Ioo a b` and `0` outside `Ioo a b`. -/
@[expose]
noncomputable def rem32Density (a b x : ℝ) : ℝ :=
  if x ∈ Ioo a b then 1 / (b - a) else 0

/-- Definitional unfolding of `rem32Density`. -/
theorem rem32Density_def (a b x : ℝ) :
    rem32Density a b x = if x ∈ Ioo a b then 1 / (b - a) else 0 := rfl

@[simp, grind =] lemma rem32Density_of_mem {a b x : ℝ} (hx : x ∈ Ioo a b) :
    rem32Density a b x = 1 / (b - a) := by simp [rem32Density, hx]

@[simp, grind =] lemma rem32Density_of_notMem {a b x : ℝ} (hx : x ∉ Ioo a b) :
    rem32Density a b x = 0 := by simp [rem32Density, hx]

/-- `rem32Density a b` is a valid target probability density on `Ioo a b` under `volume` whenever
`a < b`. -/
theorem isTargetDensityOn_rem32Density {a b : ℝ} (hab : a < b) :
    IsTargetDensityOn volume (Ioo a b) (rem32Density a b) := by
  have hsub : 0 < b - a := sub_pos.mpr hab
  have hfin : volume (Ioo a b) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  rw [isTargetDensityOn_iff]
  refine ⟨fun x hx ↦ by rw [rem32Density_of_mem hx]; positivity,
    fun x hx ↦ rem32Density_of_notMem hx,
    (integrableOn_const hfin).congr_fun (fun x hx ↦ (rem32Density_of_mem hx).symm)
      measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ rem32Density_of_mem hx,
    setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hsub.le, smul_eq_mul,
    mul_one_div_cancel hsub.ne']

/-- Non-homogeneous exponential detection function `(x, y) ↦ 1 - exp (-x * y)` for `0 < x` (and
`0` for `x ≤ 0`). -/
@[expose]
noncomputable def rem32Sensor (x y : ℝ) : ℝ :=
  if 0 < x then 1 - Real.exp (-x * y) else 0

/-- Definitional unfolding of `rem32Sensor`. -/
theorem rem32Sensor_def (x y : ℝ) :
    rem32Sensor x y = if 0 < x then 1 - Real.exp (-x * y) else 0 := rfl

@[simp, grind =] lemma rem32Sensor_of_pos {x : ℝ} (hx : 0 < x) (y : ℝ) :
    rem32Sensor x y = 1 - Real.exp (-x * y) := by simp [rem32Sensor, hx]

@[simp, grind =] lemma rem32Sensor_of_nonpos {x : ℝ} (hx : x ≤ 0) (y : ℝ) :
    rem32Sensor x y = 0 := by simp [rem32Sensor, not_lt.mpr hx]

private lemma rem32Sensor_eq_of_pos {x : ℝ} (hx : 0 < x) :
    rem32Sensor x = fun z : ℝ ↦ 1 - Real.exp (-x * z) := by ext z; exact rem32Sensor_of_pos hx z

private lemma detectionDeriv_rem32Sensor_of_pos {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    detectionDeriv rem32Sensor x y = x * Real.exp (-x * y) := by
  have h := detectionDeriv_one_sub_exp (X := ℝ) x x hy
  rwa [detectionDeriv_def, rem32Sensor_eq_of_pos hx]

private lemma isRegularDetectionOn_congr {X : Type*} {s : Set X} {d₁ d₂ : X → ℝ → ℝ}
    (hd : IsRegularDetectionOn s d₁) (heq : ∀ x ∈ s, d₁ x = d₂ x) :
    IsRegularDetectionOn s d₂ := by
  have hd1 := isRegularDetectionOn_iff.mp hd
  have hdet := isDetectionFunctionOn_iff.mp hd1.1
  have hderiv : ∀ x ∈ s, detectionDeriv d₂ x = detectionDeriv d₁ x := fun x hx ↦ by
    ext y; rw [detectionDeriv_def, ← heq x hx, ← detectionDeriv_def]
  exact isRegularDetectionOn_iff.mpr ⟨isDetectionFunctionOn_iff.mpr
    ⟨fun x hx ↦ heq x hx ▸ hdet.1 x hx, fun x hx ↦ heq x hx ▸ hdet.2 x hx⟩,
    fun x hx ↦ heq x hx ▸ hd1.2.1 x hx, fun x hx ↦ hderiv x hx ▸ hd1.2.2.1 x hx,
    fun x hx ↦ hderiv x hx ▸ hd1.2.2.2.1 x hx, fun x hx ↦ hderiv x hx ▸ hd1.2.2.2.2 x hx⟩

/-- `rem32Sensor` is a Koopman–de Guenin regular detection function on `Ioo a b` whenever
`0 < a`. -/
theorem isRegularDetectionOn_rem32Sensor {a b : ℝ} (ha : 0 < a) :
    IsRegularDetectionOn (Ioo a b) rem32Sensor :=
  isRegularDetectionOn_congr (isRegularDetectionOn_one_sub_exp_mul (Ioo a b) fun _ hx ↦
    ha.trans hx.1) fun _ hx ↦ (rem32Sensor_eq_of_pos (ha.trans hx.1)).symm

/-- Product measurability of `x ↦ rem32Sensor x y * rem32Density a b x` on
`volume.restrict (Ioo a b)` for `a < b`. -/
theorem rem32_aestronglyMeasurable_detection_mul {a b : ℝ} (hab : a < b) :
    ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ rem32Sensor x y * rem32Density a b x)
      (volume.restrict (Ioo a b)) :=
  aestronglyMeasurable_detection_mul_of_aestronglyMeasurable (isTargetDensityOn_rem32Density hab)
    fun y _ ↦ (Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const).aestronglyMeasurable

/-- Marginal return `(x / (b - a)) * exp (-x * y)` of `rem32Sensor` under `rem32Density a b` at
`x ∈ Ioo a b` (`0 < a`) and `y ≥ 0`. -/
theorem rem32_marginalReturn_of_mem {a b x y : ℝ} (ha : 0 < a) (hx : x ∈ Ioo a b) (hy : 0 ≤ y) :
    marginalReturn (Ioo a b) (rem32Density a b) rem32Sensor x y =
      (x / (b - a)) * Real.exp (-x * y) := by
  rw [marginalReturn_of_mem hx, rem32Density_of_mem hx,
    detectionDeriv_rem32Sensor_of_pos (ha.trans hx.1) hy]
  ring

/-- Initial marginal return `q_x(0) = x / (b - a)` for `x ∈ Ioo a b` (`0 < a`). -/
theorem rem32_marginalReturn_zero {a b x : ℝ} (ha : 0 < a) (hx : x ∈ Ioo a b) :
    marginalReturn (Ioo a b) (rem32Density a b) rem32Sensor x 0 = x / (b - a) := by
  rw [rem32_marginalReturn_of_mem ha hx le_rfl]; simp

/-- Active-regime inverse marginal return `-(1 / x) * log (r * (b - a) / x)` on `Ioo a b` (`0 < a`)
whenever `0 < r < x / (b - a)`. -/
theorem rem32_invMarginalReturn_of_lt {a b x r : ℝ} (ha : 0 < a) (hx : x ∈ Ioo a b) (hr : 0 < r)
    (hlt : r < x / (b - a)) :
    invMarginalReturn (Ioo a b) (rem32Density a b) rem32Sensor x (ENNReal.ofReal r) =
      -(1 / x) * Real.log (r * (b - a) / x) := by
  have hx0 : 0 < x := ha.trans hx.1
  have hsub : 0 < b - a := sub_pos.mpr (hx.1.trans hx.2)
  have hratio_pos : 0 < r * (b - a) / x := by positivity
  have hratio_lt : r * (b - a) / x < 1 :=
    (div_lt_one hx0).mpr ((lt_div_iff₀ hsub).mp hlt)
  have hy_nn : 0 ≤ -(1 / x) * Real.log (r * (b - a) / x) :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) (Real.log_neg hratio_pos
      hratio_lt).le
  refine invMarginalReturn_eq_of_marginalReturn_eq (isRegularDetectionOn_rem32Sensor ha) hx hy_nn hr
    ?_
  rw [rem32_marginalReturn_of_mem ha hx hy_nn,
    show -x * (-(1 / x) * Real.log (r * (b - a) / x)) = Real.log (r * (b - a) / x) by
      field_simp [hx0.ne'],
    Real.exp_log hratio_pos]
  field_simp [hx0.ne', hsub.ne']

/-- Inactive-regime inverse marginal return `0` on `Ioo a b` (`0 < a`) whenever
`0 < x / (b - a) ≤ r`. -/
theorem rem32_invMarginalReturn_of_le {a b x r : ℝ} (ha : 0 < a) (hx : x ∈ Ioo a b) (hr : 0 < r)
    (hle : x / (b - a) ≤ r) :
    invMarginalReturn (Ioo a b) (rem32Density a b) rem32Sensor x (ENNReal.ofReal r) = 0 :=
  invMarginalReturn_ofReal_eq_zero_of_le x hr ((rem32_marginalReturn_zero ha hx).trans_le hle)

private lemma integral_neg_inv_mul_log_div {u v c : ℝ} (hu : 0 < u) (huv : u ≤ v) (hc : 0 < c) :
    ∫ x in u..v, -(1 / x) * Real.log (c / x) =
      ((Real.log v - Real.log c) ^ 2 - (Real.log u - Real.log c) ^ 2) / 2 := by
  let F : ℝ → ℝ := fun x ↦ (Real.log x - Real.log c) ^ 2 / 2
  have hcongr : ∫ x in u..v, -(1 / x) * Real.log (c / x) =
      ∫ x in u..v, (Real.log x - Real.log c) * x⁻¹ :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le huv] at hx
      have hx0 : 0 < x := lt_of_lt_of_le hu hx.1
      rw [Real.log_div hc.ne' hx0.ne', one_div]; ring
  have hFTC : ∫ x in u..v, (Real.log x - Real.log c) * x⁻¹ = F v - F u := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ ?_) ?_
    · rw [uIcc_of_le huv] at hx
      have hx0 : x ≠ 0 := (lt_of_lt_of_le hu hx.1).ne'
      convert (((Real.hasDerivAt_log hx0).sub_const (Real.log c)).pow 2).div_const 2 using 1
      ring
    · refine (ContinuousOn.mul ?_ ?_).intervalIntegrable
      · exact (Real.continuousOn_log.mono fun x hx ↦
          (lt_of_lt_of_le hu (by rw [uIcc_of_le huv] at hx; exact hx.1)).ne').sub continuousOn_const
      · exact continuousOn_inv₀.mono fun x hx ↦
          (lt_of_lt_of_le hu (by rw [uIcc_of_le huv] at hx; exact hx.1)).ne'
  rw [hcongr, hFTC]; dsimp [F]; ring

private lemma rem32_totalInvMarginal_threshold {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    totalInvMarginal volume (Ioo a b) (rem32Density a b) rem32Sensor
        (ENNReal.ofReal (a / (b - a))) = (Real.log (b / a)) ^ 2 / 2 := by
  have hsub : 0 < b - a := sub_pos.mpr hab
  have hr : 0 < a / (b - a) := div_pos ha hsub
  have hc : a / (b - a) * (b - a) = a := div_mul_cancel₀ a hsub.ne'
  rw [totalInvMarginal_def,
    setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      rw [rem32_invMarginalReturn_of_lt ha hx hr (div_lt_div_of_pos_right hx.1 hsub), hc],
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
    integral_neg_inv_mul_log_div ha hab.le ha, Real.log_div (ha.trans hab).ne' ha.ne']
  ring

/-- Above the full-support effort threshold `(log (b / a)) ^ 2 / 2 ≤ E t` (`0 < a < b`), the
equilibrium multiplier `r = (invTotalMarginal ... (E t)).toReal` satisfies `0 < r ≤ a / (b - a)`,
and Stone's water-filling plan equals `-(1 / x) * log (r * (b - a) / x)` across all `x ∈ Ioo a b`.
-/
theorem rem32_waterFillingPlan_of_fullSupport {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {E : ℝ → ℝ} {t : ℝ} (hEt : (Real.log (b / a)) ^ 2 / 2 ≤ E t) :
    0 < (invTotalMarginal volume (Ioo a b) (rem32Density a b) rem32Sensor (E t)).toReal ∧
      (invTotalMarginal volume (Ioo a b) (rem32Density a b) rem32Sensor (E t)).toReal ≤
        a / (b - a) ∧
      ∀ x ∈ Ioo a b,
        waterFillingPlan volume (Ioo a b) (rem32Density a b) rem32Sensor E x t =
          -(1 / x) * Real.log
            ((invTotalMarginal volume (Ioo a b) (rem32Density a b) rem32Sensor (E t)).toReal *
              (b - a) / x) := by
  have hπ := isTargetDensityOn_rem32Density hab
  have hd := isRegularDetectionOn_rem32Sensor (b := b) ha
  have hd_meas := rem32_aestronglyMeasurable_detection_mul hab
  have hlog_pos : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  have hK₀_pos : 0 < (Real.log (b / a)) ^ 2 / 2 := by positivity
  have hEt_pos : 0 < E t := hK₀_pos.trans_le hEt
  have hsub : 0 < b - a := sub_pos.mpr hab
  have hr₀_pos : 0 < a / (b - a) := div_pos ha hsub
  have hQinv₀ := invTotalMarginal_eq_ofReal_of_totalInvMarginal_eq hπ hd hd_meas hK₀_pos hr₀_pos
    (rem32_totalInvMarginal_threshold ha hab)
  have hle_lam : invTotalMarginal volume (Ioo a b) (rem32Density a b) rem32Sensor (E t) ≤
      ENNReal.ofReal (a / (b - a)) :=
    hQinv₀ ▸ antitoneOn_invTotalMarginal hπ hd hd_meas hK₀_pos.le hEt_pos.le hEt
  have hr_pos := pos_toReal_invTotalMarginal hπ hd hd_meas hEt_pos
  have hr_le : (invTotalMarginal volume (Ioo a b) (rem32Density a b) rem32Sensor (E t)).toReal ≤
      a / (b - a) := by
    rw [← ENNReal.ofReal_le_ofReal_iff hr₀_pos.le,
      ofReal_toReal_invTotalMarginal hπ hd hd_meas hEt_pos]
    exact hle_lam
  refine ⟨hr_pos, hr_le, fun x hx ↦ ?_⟩
  have hinv := rem32_invMarginalReturn_of_lt ha hx hr_pos
    (hr_le.trans_lt (div_lt_div_of_pos_right hx.1 hsub))
  rw [ofReal_toReal_invTotalMarginal hπ hd hd_meas hEt_pos] at hinv
  rwa [waterFillingPlan_def]

/-- Subjective detection probability `1 - (log b - log a) * (invTotalMarginal ... (E t)).toReal`
in the full-support regime `(log (b / a)) ^ 2 / 2 ≤ E t` (`0 < a < b`). -/
theorem rem32_subjectiveDetectionProb_of_fullSupport {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {E : ℝ → ℝ} {t : ℝ} (hEt : (Real.log (b / a)) ^ 2 / 2 ≤ E t) :
    subjectiveDetectionProb volume (Ioo a b) (rem32Density a b) rem32Sensor
        (fun x ↦ waterFillingPlan volume (Ioo a b) (rem32Density a b) rem32Sensor E x t) =
      1 - (Real.log b - Real.log a) *
        (invTotalMarginal volume (Ioo a b) (rem32Density a b) rem32Sensor (E t)).toReal := by
  obtain ⟨hr_pos, _, hφ⟩ := rem32_waterFillingPlan_of_fullSupport ha hab hEt
  let r := (invTotalMarginal volume (Ioo a b) (rem32Density a b) rem32Sensor (E t)).toReal
  have hsub : 0 < b - a := sub_pos.mpr hab
  have hcongr : ∀ x ∈ Ioo a b,
      rem32Sensor x (waterFillingPlan volume (Ioo a b) (rem32Density a b) rem32Sensor E x t) *
        rem32Density a b x = 1 / (b - a) - r * x⁻¹ := fun x hx ↦ by
    have hx0 : 0 < x := ha.trans hx.1
    rw [hφ x hx, rem32Sensor_of_pos hx0, rem32Density_of_mem hx,
      show -x * (-(1 / x) * Real.log (r * (b - a) / x)) = Real.log (r * (b - a) / x) by
        field_simp [hx0.ne'],
      Real.exp_log (by positivity)]
    field_simp [hx0.ne', hsub.ne']
  rw [subjectiveDetectionProb_def, setIntegral_congr_fun measurableSet_Ioo hcongr,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  let G : ℝ → ℝ := fun x ↦ x / (b - a) - r * Real.log x
  have hFTC : ∫ x in a..b, (1 / (b - a) - r * x⁻¹) = G b - G a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ ?_)
      ((continuousOn_const.sub (continuousOn_const.mul (continuousOn_inv₀.mono fun x hx ↦
        (lt_of_lt_of_le ha (by rw [uIcc_of_le hab.le] at hx; exact hx.1)).ne'))).intervalIntegrable)
    rw [uIcc_of_le hab.le] at hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le ha hx.1).ne'
    have hd1 : HasDerivAt (fun z : ℝ ↦ z / (b - a)) (1 / (b - a)) x := by
      simpa using (hasDerivAt_id x).div_const (b - a)
    exact hd1.sub ((Real.hasDerivAt_log hx0).const_mul r)
  rw [hFTC]; dsimp [G]; field_simp [hsub.ne']; ring

/-- True detection probability `1 - (b - a) * (invTotalMarginal ... (E t)).toReal / x₀` at
`x₀ ∈ Ioo a b` (`0 < a`) in the full-support regime `(log (b / a)) ^ 2 / 2 ≤ E t`. -/
theorem rem32_trueDetectionProb_of_fullSupport {a b x₀ : ℝ} (ha : 0 < a) (hx₀ : x₀ ∈ Ioo a b)
    {E : ℝ → ℝ} {t : ℝ} (hEt : (Real.log (b / a)) ^ 2 / 2 ≤ E t) :
    trueDetectionProb rem32Sensor x₀
        (fun x ↦ waterFillingPlan volume (Ioo a b) (rem32Density a b) rem32Sensor E x t) =
      1 - (b - a) *
        (invTotalMarginal volume (Ioo a b) (rem32Density a b) rem32Sensor (E t)).toReal / x₀ := by
  have hab : a < b := hx₀.1.trans hx₀.2
  obtain ⟨hr_pos, _, hφ⟩ := rem32_waterFillingPlan_of_fullSupport ha hab hEt
  let r := (invTotalMarginal volume (Ioo a b) (rem32Density a b) rem32Sensor (E t)).toReal
  have hx₀_pos : 0 < x₀ := ha.trans hx₀.1
  have hsub : 0 < b - a := sub_pos.mpr hab
  rw [trueDetectionProb_apply, hφ x₀ hx₀, rem32Sensor_of_pos hx₀_pos,
    show -x₀ * (-(1 / x₀) * Real.log (r * (b - a) / x₀)) = Real.log (r * (b - a) / x₀) by
      field_simp [hx₀_pos.ne'],
    Real.exp_log (by positivity)]
  ring

/-- Repaired full-support characterization: when `0 < a`, `x₀ ∈ Ioo a b`, and
`(log (b / a)) ^ 2 / 2 ≤ E t`, subjective and true detection probabilities of Stone's water-filling
plan differ if and only if `log (b / a) ≠ (b - a) / x₀`. -/
theorem rem32_subjectiveDetectionProb_ne_trueDetectionProb_iff {a b x₀ : ℝ} (ha : 0 < a)
    (hx₀ : x₀ ∈ Ioo a b) {E : ℝ → ℝ} {t : ℝ} (hEt : (Real.log (b / a)) ^ 2 / 2 ≤ E t) :
    subjectiveDetectionProb volume (Ioo a b) (rem32Density a b) rem32Sensor
        (fun x ↦ waterFillingPlan volume (Ioo a b) (rem32Density a b) rem32Sensor E x t) ≠
      trueDetectionProb rem32Sensor x₀
        (fun x ↦ waterFillingPlan volume (Ioo a b) (rem32Density a b) rem32Sensor E x t) ↔
      Real.log (b / a) ≠ (b - a) / x₀ := by
  have hab : a < b := hx₀.1.trans hx₀.2
  obtain ⟨hr_pos, _, _⟩ := rem32_waterFillingPlan_of_fullSupport ha hab hEt
  rw [rem32_subjectiveDetectionProb_of_fullSupport ha hab hEt,
    rem32_trueDetectionProb_of_fullSupport ha hx₀ hEt,
    ← Real.log_div (ha.trans hab).ne' ha.ne']
  let r := (invTotalMarginal volume (Ioo a b) (rem32Density a b) rem32Sensor (E t)).toReal
  change 1 - Real.log (b / a) * r ≠ 1 - (b - a) * r / x₀ ↔ Real.log (b / a) ≠ (b - a) / x₀
  rw [show (b - a) * r / x₀ = ((b - a) / x₀) * r by ring]
  exact ⟨fun hne heq ↦ hne (by rw [heq]),
    fun hne heq ↦ hne (mul_right_cancel₀ hr_pos.ne' (by linarith))⟩

/-- Logarithmic-mean counterexample below the full-support threshold: on `(1, exp 1)` at the
logarithmic mean `x₀ = exp 1 - 1 ∈ Ioo 1 (exp 1)`, one has `log (exp 1 / 1) = (exp 1 - 1) / x₀`,
yet under the valid cumulative effort schedule
`E t = (log (exp 1 / (exp 1 - 1))) ^ 2 / 2 * min t 1` at `t = 1` (`0 < E 1`), cell `x₀` receives
zero effort and `trueDetectionProb = 0 < subjectiveDetectionProb` (hence `≠`). -/
theorem rem32_counterexample_logMean :
    let a : ℝ := 1
    let b : ℝ := Real.exp 1
    let x₀ : ℝ := Real.exp 1 - 1
    let E : ℝ → ℝ := fun t ↦ (Real.log (Real.exp 1 / (Real.exp 1 - 1))) ^ 2 / 2 * min t 1
    x₀ ∈ Ioo a b ∧ Real.log (b / a) = (b - a) / x₀ ∧ IsEffortSchedule E ∧ 0 < E 1 ∧
      waterFillingPlan volume (Ioo a b) (rem32Density a b) rem32Sensor E x₀ 1 = 0 ∧
      trueDetectionProb rem32Sensor x₀
          (fun x ↦ waterFillingPlan volume (Ioo a b) (rem32Density a b) rem32Sensor E x 1) = 0 ∧
      trueDetectionProb rem32Sensor x₀
          (fun x ↦ waterFillingPlan volume (Ioo a b) (rem32Density a b) rem32Sensor E x 1) <
        subjectiveDetectionProb volume (Ioo a b) (rem32Density a b) rem32Sensor
          (fun x ↦ waterFillingPlan volume (Ioo a b) (rem32Density a b) rem32Sensor E x 1) := by
  dsimp only
  have hexp_gt_two : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hx₀_mem : Real.exp 1 - 1 ∈ Ioo (1 : ℝ) (Real.exp 1) := ⟨by linarith, by linarith⟩
  have hab : (1 : ℝ) < Real.exp 1 := by linarith
  have hlog_eq : Real.log (Real.exp 1 / 1) = (Real.exp 1 - 1) / (Real.exp 1 - 1) := by
    rw [div_one, Real.log_exp, div_self (by linarith)]
  let K₁ : ℝ := (Real.log (Real.exp 1 / (Real.exp 1 - 1))) ^ 2 / 2
  have hlog_pos : 0 < Real.log (Real.exp 1 / (Real.exp 1 - 1)) :=
    Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))
  have hK₁_pos : 0 < K₁ := by dsimp [K₁]; positivity
  let E : ℝ → ℝ := fun t ↦ K₁ * min t 1
  have hE : IsEffortSchedule E := ⟨fun t ht ↦ mul_nonneg hK₁_pos.le (le_min ht zero_le_one),
    fun _ _ _ _ hle ↦ mul_le_mul_of_nonneg_left (min_le_min_right 1 hle) hK₁_pos.le,
    fun t ht ↦ mul_pos hK₁_pos (lt_min ht zero_lt_one)⟩
  have hE1 : E 1 = K₁ := by simp [E]
  have hπ := isTargetDensityOn_rem32Density hab
  have hd := isRegularDetectionOn_rem32Sensor (a := 1) (b := Real.exp 1) zero_lt_one
  have hd_meas := rem32_aestronglyMeasurable_detection_mul hab
  have htot1 : totalInvMarginal volume (Ioo 1 (Real.exp 1)) (rem32Density 1 (Real.exp 1))
      rem32Sensor (ENNReal.ofReal 1) = K₁ := by
    let x₀ : ℝ := Real.exp 1 - 1
    have hx₀_pos : 0 < x₀ := by dsimp [x₀]; linarith
    let f : ℝ → ℝ := fun x ↦
      invMarginalReturn (Ioo 1 (Real.exp 1)) (rem32Density 1 (Real.exp 1)) rem32Sensor x
        (ENNReal.ofReal 1)
    have hf_int : Integrable f volume :=
      (isAllocationOn_invMarginalReturn hπ hd hd_meas
        (ENNReal.ofReal_pos.mpr zero_lt_one)).integrable measurableSet_Ioo
    have hf1 : ∫ x in (1 : ℝ)..x₀, f x = 0 := by
      have h0 : ∫ x in (1 : ℝ)..x₀, f x = ∫ _ in (1 : ℝ)..x₀, (0 : ℝ) :=
        intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ by
          rw [uIoc_of_le hx₀_mem.1.le] at hx
          exact rem32_invMarginalReturn_of_le zero_lt_one ⟨hx.1, hx.2.trans_lt hx₀_mem.2⟩
            zero_lt_one ((div_le_one hx₀_pos).mpr hx.2))
      rw [h0, intervalIntegral.integral_zero]
    have hf2 : ∫ x in x₀..(Real.exp 1), f x = K₁ := by
      have hne_ae : ∀ᵐ x : ℝ ∂volume, x ≠ Real.exp 1 :=
        ae_iff.mpr (show volume {x : ℝ | ¬ x ≠ Real.exp 1} = 0 by simp)
      have hpos : ∫ x in x₀..(Real.exp 1), f x =
          ∫ x in x₀..(Real.exp 1), -(1 / x) * Real.log (x₀ / x) :=
        intervalIntegral.integral_congr_ae (hne_ae.mono fun x hne hx ↦ by
          rw [uIoc_of_le hx₀_mem.2.le] at hx
          have hx_oo : x ∈ Ioo (1 : ℝ) (Real.exp 1) :=
            ⟨hx₀_mem.1.trans hx.1, lt_of_le_of_ne hx.2 hne⟩
          simpa [f, x₀] using rem32_invMarginalReturn_of_lt zero_lt_one hx_oo zero_lt_one
            ((one_lt_div hx₀_pos).mpr hx.1))
      rw [hpos, integral_neg_inv_mul_log_div hx₀_pos hx₀_mem.2.le hx₀_pos,
        ← Real.log_div (Real.exp_pos 1).ne' hx₀_pos.ne']
      dsimp [K₁, x₀]; ring
    rw [totalInvMarginal_def, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hab.le,
      ← intervalIntegral.integral_add_adjacent_intervals hf_int.intervalIntegrable
        hf_int.intervalIntegrable, hf1, hf2, zero_add]
  have hQinv : invTotalMarginal volume (Ioo 1 (Real.exp 1)) (rem32Density 1 (Real.exp 1))
      rem32Sensor (E 1) = ENNReal.ofReal 1 :=
    hE1 ▸ invTotalMarginal_eq_ofReal_of_totalInvMarginal_eq hπ hd hd_meas hK₁_pos zero_lt_one htot1
  have hφ0 : waterFillingPlan volume (Ioo 1 (Real.exp 1)) (rem32Density 1 (Real.exp 1))
      rem32Sensor E (Real.exp 1 - 1) 1 = 0 := by
    rw [waterFillingPlan_def, hQinv]
    exact rem32_invMarginalReturn_of_le zero_lt_one hx₀_mem zero_lt_one
      (by rw [div_self (by linarith)])
  have htrue0 : trueDetectionProb rem32Sensor (Real.exp 1 - 1)
      (fun x ↦ waterFillingPlan volume (Ioo 1 (Real.exp 1)) (rem32Density 1 (Real.exp 1))
        rem32Sensor E x 1) = 0 := by
    rw [trueDetectionProb_apply, hφ0, rem32Sensor_of_pos (by linarith)]; simp
  have hsubj_pos : 0 < subjectiveDetectionProb volume (Ioo 1 (Real.exp 1))
      (rem32Density 1 (Real.exp 1)) rem32Sensor
      (fun x ↦ waterFillingPlan volume (Ioo 1 (Real.exp 1)) (rem32Density 1 (Real.exp 1))
        rem32Sensor E x 1) := by
    have h0_prob : subjectiveDetectionProb volume (Ioo 1 (Real.exp 1))
        (rem32Density 1 (Real.exp 1)) rem32Sensor 0 = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        simp [rem32Sensor_of_pos (zero_lt_one.trans hx.1)]
    rw [← h0_prob]
    refine subjectiveDetectionProb_lt_waterFillingPlan hπ hd hd_meas (hE1 ▸ hK₁_pos.le)
      (IsAllocationOn.zero _ _) (by rw [effortCost_zero, hE1]; exact hK₁_pos.le) fun hae ↦ ?_
    have hcost := effortCost_waterFillingPlan hπ hd hd_meas (E := E) (t := 1) (hE1 ▸ hK₁_pos.le)
    rw [effortCost_def, integral_congr_ae hae.symm, Pi.zero_def, integral_zero, hE1] at hcost
    exact hK₁_pos.ne hcost
  exact ⟨hx₀_mem, hlog_eq, hE, by rw [min_self, mul_one]; exact hK₁_pos, hφ0, htrue0,
    htrue0 ▸ hsubj_pos⟩

end RemarkAfterThm32

/-! ### Example 2: Uniform search on a planar disk -/

section Example2

private lemma volume_ball_pos_and_toReal {r : ℝ} (hr : 0 < r) :
    0 < volume (Metric.ball (0 : Plane) r) ∧ volume (Metric.ball (0 : Plane) r) ≠ ⊤ ∧
      (volume (Metric.ball (0 : Plane) r)).toReal = Real.pi * r ^ 2 := by
  rw [volume_ball_fin_two hr.le]
  have hpos : 0 < Real.pi * r ^ 2 := by positivity
  exact ⟨ENNReal.ofReal_pos.mpr hpos, ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hpos.le⟩

/-- Evaluation `uniformContinuousDensity (Metric.ball 0 r) x = 1 / (π * r ^ 2)` for `r > 0` and
`x ∈ Metric.ball (0 : Plane) r`. -/
theorem ex2_uniformContinuousDensity_of_mem {r : ℝ} (hr : 0 < r) {x : Plane}
    (hx : x ∈ Metric.ball (0 : Plane) r) :
    uniformContinuousDensity (Metric.ball (0 : Plane) r) x = 1 / (Real.pi * r ^ 2) := by
  rw [uniformContinuousDensity_of_mem hx, (volume_ball_pos_and_toReal hr).2.2]

/-- Closed-form uniform water-filling allocation `E t / (π * r ^ 2)` across `Metric.ball 0 r`
(`r > 0`) under `uniformContinuousDensity (Metric.ball 0 r)` and `expSensor 1` for `t ≥ 0`. -/
theorem ex2_waterFillingPlan {r : ℝ} (hr : 0 < r) {E : ℝ → ℝ} (hE : IsEffortSchedule E)
    {x : Plane} (hx : x ∈ Metric.ball (0 : Plane) r) {t : ℝ} (ht : 0 ≤ t) :
    waterFillingPlan volume (Metric.ball (0 : Plane) r)
        (uniformContinuousDensity (Metric.ball (0 : Plane) r)) (expSensor 1) E x t =
      E t / (Real.pi * r ^ 2) := by
  obtain ⟨hpos, hfin, htoReal⟩ := volume_ball_pos_and_toReal hr
  have hπ := isTargetDensityOn_uniformContinuousDensity measurableSet_ball
    Metric.isBounded_ball hpos
  rw [waterFillingPlan_uniform_homogeneous hπ hpos hfin
    (fun z hz ↦ uniformContinuousDensity_of_mem hz)
    (isRegularDetectionOn_expSensor _ zero_lt_one) (isHomogeneousDetectionOn_expSensor _ 1) x hx t
    ((isEffortSchedule_iff.mp hE).1 t ht), htoReal]

/-- Subjective detection probability `1 - exp (- E t / (π * r ^ 2))` on `Metric.ball (0 : Plane) r`
(`r > 0`) under `uniformContinuousDensity` and `expSensor 1` for `t ≥ 0`. -/
theorem ex2_subjectiveDetectionProb {r : ℝ} (hr : 0 < r) {E : ℝ → ℝ} (hE : IsEffortSchedule E)
    {t : ℝ} (ht : 0 ≤ t) :
    subjectiveDetectionProb volume (Metric.ball (0 : Plane) r)
        (uniformContinuousDensity (Metric.ball (0 : Plane) r)) (expSensor 1)
        (fun x ↦ waterFillingPlan volume (Metric.ball (0 : Plane) r)
          (uniformContinuousDensity (Metric.ball (0 : Plane) r)) (expSensor 1) E x t) =
      1 - Real.exp (-E t / (Real.pi * r ^ 2)) := by
  obtain ⟨hpos, hfin, htoReal⟩ := volume_ball_pos_and_toReal hr
  have hπ := isTargetDensityOn_uniformContinuousDensity measurableSet_ball
    Metric.isBounded_ball hpos
  rw [subjectiveDetectionProb_waterFillingPlan_uniform_homogeneous hπ hpos hfin
    (fun z hz ↦ uniformContinuousDensity_of_mem hz)
    (isRegularDetectionOn_expSensor _ zero_lt_one) (isHomogeneousDetectionOn_expSensor _ 1) t
    ((isEffortSchedule_iff.mp hE).1 t ht), htoReal]
  ring_nf

/-- True detection probability `1 - exp (- E t / (π * r ^ 2))` at the origin `0 : Plane` on
`Metric.ball (0 : Plane) r` (`r > 0`) for `t ≥ 0`. -/
theorem ex2_trueDetectionProb {r : ℝ} (hr : 0 < r) {E : ℝ → ℝ} (hE : IsEffortSchedule E)
    {t : ℝ} (ht : 0 ≤ t) :
    trueDetectionProb (expSensor 1) (0 : Plane)
        (fun x ↦ waterFillingPlan volume (Metric.ball (0 : Plane) r)
          (uniformContinuousDensity (Metric.ball (0 : Plane) r)) (expSensor 1) E x t) =
      1 - Real.exp (-E t / (Real.pi * r ^ 2)) := by
  rw [trueDetectionProb_apply, ex2_waterFillingPlan hr hE (Metric.mem_ball_self hr) ht,
    expSensor_apply]; ring_nf

/-- Initial vanishing `P[φ*(·, 0)] = P#[φ*(·, 0)] = 0` when `E 0 = 0` on the planar disk
`Metric.ball (0 : Plane) r` (`r > 0`). -/
theorem ex2_detectionProb_zero {r : ℝ} (hr : 0 < r) {E : ℝ → ℝ} (hE : IsEffortSchedule E)
    (hE0 : E 0 = 0) :
    subjectiveDetectionProb volume (Metric.ball (0 : Plane) r)
        (uniformContinuousDensity (Metric.ball (0 : Plane) r)) (expSensor 1)
        (fun x ↦ waterFillingPlan volume (Metric.ball (0 : Plane) r)
          (uniformContinuousDensity (Metric.ball (0 : Plane) r)) (expSensor 1) E x 0) = 0 ∧
      trueDetectionProb (expSensor 1) (0 : Plane)
        (fun x ↦ waterFillingPlan volume (Metric.ball (0 : Plane) r)
          (uniformContinuousDensity (Metric.ball (0 : Plane) r)) (expSensor 1) E x 0) = 0 := by
  rw [ex2_subjectiveDetectionProb hr hE le_rfl, ex2_trueDetectionProb hr hE le_rfl, hE0]; simp

/-- Equality of subjective and true detection probabilities for all `t ≥ 0` on the planar disk
`Metric.ball (0 : Plane) r` (`r > 0`). -/
theorem ex2_subjectiveDetectionProb_eq_trueDetectionProb {r : ℝ} (hr : 0 < r) {E : ℝ → ℝ}
    (hE : IsEffortSchedule E) {t : ℝ} (ht : 0 ≤ t) :
    subjectiveDetectionProb volume (Metric.ball (0 : Plane) r)
        (uniformContinuousDensity (Metric.ball (0 : Plane) r)) (expSensor 1)
        (fun x ↦ waterFillingPlan volume (Metric.ball (0 : Plane) r)
          (uniformContinuousDensity (Metric.ball (0 : Plane) r)) (expSensor 1) E x t) =
      trueDetectionProb (expSensor 1) (0 : Plane)
        (fun x ↦ waterFillingPlan volume (Metric.ball (0 : Plane) r)
          (uniformContinuousDensity (Metric.ball (0 : Plane) r)) (expSensor 1) E x t) := by
  rw [ex2_subjectiveDetectionProb hr hE ht, ex2_trueDetectionProb hr hE ht]

/-- Equality of subjective and true mean detection times on the planar disk
`Metric.ball (0 : Plane) r` (`r > 0`). -/
theorem ex2_subjectiveMeanTime_eq_trueMeanTime {r : ℝ} (hr : 0 < r) {E : ℝ → ℝ}
    (hE : IsEffortSchedule E) :
    subjectiveMeanTime volume (Metric.ball (0 : Plane) r)
        (uniformContinuousDensity (Metric.ball (0 : Plane) r)) (expSensor 1)
        (waterFillingPlan volume (Metric.ball (0 : Plane) r)
          (uniformContinuousDensity (Metric.ball (0 : Plane) r)) (expSensor 1) E) =
      trueMeanTime (expSensor 1) (0 : Plane)
        (waterFillingPlan volume (Metric.ball (0 : Plane) r)
          (uniformContinuousDensity (Metric.ball (0 : Plane) r)) (expSensor 1) E) :=
  subjectiveMeanTime_eq_trueMeanTime_of_eq fun _ ht ↦
    ex2_subjectiveDetectionProb_eq_trueDetectionProb hr hE ht

end Example2

end Papers.arxiv_2601_00350
