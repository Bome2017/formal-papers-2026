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
# Discrete Equality and Separation of Subjective and True Detection Probabilities

Formalization of Section 3.1.1 of Liang Hong (`arXiv:2601.00350v1`), establishing equality of
subjective and true detection probabilities and mean detection times under uniform discrete priors
and homogeneous sensors (Theorem 3.1, Example 1), together with the
non-homogeneous two-cell separation analysis and threshold/mean-time repairs in the Remark after
Theorem 3.1.

## Main declarations

- **Discrete uniform equality (Theorem 3.1)**:
  `Papers.arxiv_2601_00350.uniformDiscreteDensity`,
  `Papers.arxiv_2601_00350.isTargetDensityOn_uniformDiscreteDensity`,
  `Papers.arxiv_2601_00350.subjectiveDetectionProb_eq_trueDetectionProb_discrete_uniform`,
  `Papers.arxiv_2601_00350.subjectiveMeanTime_eq_trueMeanTime_discrete_uniform`,
  `Papers.arxiv_2601_00350.subjectiveDetectionProb_eq_trueDetectionProb_discrete_uniform_wf`,
  `Papers.arxiv_2601_00350.subjectiveMeanTime_eq_trueMeanTime_discrete_uniform_wf`.
- **Non-homogeneous discrete separation (Remark after Theorem 3.1)**:
  `Papers.arxiv_2601_00350.rem31Sensor`,
  `Papers.arxiv_2601_00350.isRegularDetectionOn_rem31Sensor`,
  `Papers.arxiv_2601_00350.rem31_waterFillingPlan_of_le`,
  `Papers.arxiv_2601_00350.rem31_waterFillingPlan_of_lt`,
  `Papers.arxiv_2601_00350.rem31_trueDetectionProb_of_lt`,
  `Papers.arxiv_2601_00350.rem31_subjectiveDetectionProb_of_lt`,
  `Papers.arxiv_2601_00350.rem31_waterFillingPlan_div_four_ne_formula`,
  `Papers.arxiv_2601_00350.rem31_trueDetectionProb_lt_subjectiveDetectionProb`,
  `Papers.arxiv_2601_00350.rem31_subjectiveMeanTime_le_trueMeanTime`,
  `Papers.arxiv_2601_00350.rem31_subjectiveMeanTime_lt_trueMeanTime_iff`,
  `Papers.arxiv_2601_00350.rem31_subjectiveMeanTime_lt_trueMeanTime`,
  `Papers.arxiv_2601_00350.rem31_meanTime_eq_top_bounded`,
  `Papers.arxiv_2601_00350.rem31_subjectiveMeanTime_lt_trueMeanTime_id`.
- **Discrete symmetric benchmark (Example 1)**:
  `Papers.arxiv_2601_00350.ex1_waterFillingPlan`,
  `Papers.arxiv_2601_00350.ex1_subjectiveDetectionProb`,
  `Papers.arxiv_2601_00350.ex1_trueDetectionProb`,
  `Papers.arxiv_2601_00350.ex1_subjectiveDetectionProb_eq_trueDetectionProb`,
  `Papers.arxiv_2601_00350.ex1_subjectiveMeanTime_eq_trueMeanTime`.

## Source correspondence

Source paper: Liang Hong, *The true detection probability versus the subjective detection
probability of a uniformly optimal search plan*, `arXiv:2601.00350v1`
(`TrueVsSubjective_optimalsearch_Arvix_v1.tex`):

- Theorem 3.1 (lines 289–360) and subsequent Remark (lines 362–402).
- Example 1 (lines 405–430).

## Formalization notes

One statement discrepancy in Section 3.1.1 of `arXiv:2601.00350v1` is resolved with explicit
counterexamples and sharp repaired theorems:

1. **Remark after Theorem 3.1 (lines 383–402)**: omits the low-budget boundary regime
   `0 ≤ E(t) ≤ (ln 2) / 2` (where cell `1` receives zero effort), writes `2 ^ (-2/3)` in place of
   `2 ^ (1/3)` when simplifying `exp (-(2 E(t) - ln 2) / 3)` on line 399, reverses the
   resulting strict inequality (`P# < P` holds for all `t > 0`), and states strict mean-time
   dominance `μ(φ*) < μ#(φ*)` on line 402 without requiring `μ(φ*) ≠ ⊤` (whereas slow or bounded
   schedules such as `E(t) = 1 - exp (-t)` yield `μ(φ*) = μ#(φ*) = ⊤`).
-/

public section

open Filter MeasureTheory Set Optimization.OptimalSearch
open scoped ENNReal Topology

namespace Papers.arxiv_2601_00350

/-! ### Section 3.1.1: Discrete uniform equality -/

section DiscreteUniform

/-- Uniform discrete probability mass function on a finite set `F : Finset ℕ`, assigning
`1 / F.card` on `F` and `0` outside `F`. -/
@[expose]
noncomputable def uniformDiscreteDensity (F : Finset ℕ) (x : ℕ) : ℝ :=
  if x ∈ F then 1 / (F.card : ℝ) else 0

/-- Definitional unfolding of `uniformDiscreteDensity`. -/
theorem uniformDiscreteDensity_def (F : Finset ℕ) (x : ℕ) :
    uniformDiscreteDensity F x = if x ∈ F then 1 / (F.card : ℝ) else 0 := rfl

@[simp, grind =] lemma uniformDiscreteDensity_of_mem {F : Finset ℕ} {x : ℕ} (hx : x ∈ F) :
    uniformDiscreteDensity F x = 1 / (F.card : ℝ) := by simp [uniformDiscreteDensity, hx]

@[simp, grind =] lemma uniformDiscreteDensity_of_notMem {F : Finset ℕ} {x : ℕ} (hx : x ∉ F) :
    uniformDiscreteDensity F x = 0 := by simp [uniformDiscreteDensity, hx]

/-- `uniformDiscreteDensity F` is a valid target probability density on `(F : Set ℕ)` under
`Measure.count` whenever `F` is nonempty. -/
theorem isTargetDensityOn_uniformDiscreteDensity {F : Finset ℕ} (hF : F.Nonempty) :
    IsTargetDensityOn Measure.count (F : Set ℕ) (uniformDiscreteDensity F) := by
  rw [isTargetDensityOn_count_finset_iff]
  have hcard : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ uniformDiscreteDensity_of_notMem (by simpa using hx), ?_⟩
  · rw [uniformDiscreteDensity_of_mem hx]; positivity
  · rw [Finset.sum_congr rfl fun x hx ↦ uniformDiscreteDensity_of_mem hx, Finset.sum_const,
      nsmul_eq_mul]
    exact mul_one_div_cancel hcard.ne'

private lemma count_coe_finset_pos_and_toReal {F : Finset ℕ} (hF : F.Nonempty) :
    0 < Measure.count (F : Set ℕ) ∧ Measure.count (F : Set ℕ) ≠ ⊤ ∧
      (Measure.count (F : Set ℕ)).toReal = (F.card : ℝ) := by
  rw [Measure.count_apply_finset]
  exact ⟨Nat.cast_pos.mpr hF.card_pos, ENNReal.natCast_ne_top F.card, ENNReal.toReal_natCast F.card⟩

/-- Under a uniform prior on a nonempty finite cell set `F : Finset ℕ` and a regular, spatially
homogeneous detection function `d`, the subjective and true detection probabilities of any
uniformly optimal search plan `φStar` coincide at every `t ≥ 0`. -/
theorem subjectiveDetectionProb_eq_trueDetectionProb_discrete_uniform {F : Finset ℕ}
    (hF : F.Nonempty) {x₀ : ℕ} (hx₀ : x₀ ∈ F) {π : ℕ → ℝ}
    (hπ : IsTargetDensityOn Measure.count (F : Set ℕ) π)
    (hπ_unif : ∀ x ∈ F, π x = 1 / (F.card : ℝ))
    {d : ℕ → ℝ → ℝ} {d₀ : ℝ → ℝ} (hd : IsRegularDetectionOn (F : Set ℕ) d)
    (hd_hom : IsHomogeneousDetectionOn (F : Set ℕ) d d₀) {E : ℝ → ℝ} (hE : IsEffortSchedule E)
    {φStar : ℕ → ℝ → ℝ} (hφStar : IsUniformlyOptimalPlan Measure.count (F : Set ℕ) π d E φStar) :
    ∀ t ≥ 0,
      subjectiveDetectionProb Measure.count (F : Set ℕ) π d (fun x ↦ φStar x t) =
        trueDetectionProb d x₀ (fun x ↦ φStar x t) := by
  obtain ⟨hpos, hfin, htoReal⟩ := count_coe_finset_pos_and_toReal hF
  have hπ_unif' : ∀ x ∈ (F : Set ℕ), π x = 1 / (Measure.count (F : Set ℕ)).toReal := fun x hx ↦ by
    rw [htoReal]; exact hπ_unif x hx
  have huniq := eq_waterFillingPlan_of_isUniformlyOptimalPlan_count hπ hd hE hφStar
  intro t ht
  have hEt : 0 ≤ E t := (isEffortSchedule_iff.mp hE).1 t ht
  have hcard_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
  have hsubj_eq : subjectiveDetectionProb Measure.count (F : Set ℕ) π d (fun x ↦ φStar x t) =
      subjectiveDetectionProb Measure.count (F : Set ℕ) π d
        (fun x ↦ waterFillingPlan Measure.count (F : Set ℕ) π d E x t) := by
    rw [subjectiveDetectionProb_count_finset, subjectiveDetectionProb_count_finset]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [huniq x hx t ht]
  rw [hsubj_eq,
    subjectiveDetectionProb_waterFillingPlan_uniform_homogeneous hπ hpos hfin hπ_unif' hd hd_hom
      t hEt,
    trueDetectionProb_apply, huniq x₀ hx₀ t ht,
    waterFillingPlan_uniform_homogeneous hπ hpos hfin hπ_unif' hd hd_hom x₀ hx₀ t hEt, htoReal,
    isHomogeneousDetectionOn_iff.mp hd_hom x₀ hx₀ (E t / F.card) (div_nonneg hEt hcard_pos.le)]

/-- Under a uniform prior on a nonempty finite cell set `F : Finset ℕ` and a regular, spatially
homogeneous detection function `d`, the subjective and true mean detection times of any uniformly
optimal search plan `φStar` coincide. -/
theorem subjectiveMeanTime_eq_trueMeanTime_discrete_uniform {F : Finset ℕ}
    (hF : F.Nonempty) {x₀ : ℕ} (hx₀ : x₀ ∈ F) {π : ℕ → ℝ}
    (hπ : IsTargetDensityOn Measure.count (F : Set ℕ) π)
    (hπ_unif : ∀ x ∈ F, π x = 1 / (F.card : ℝ))
    {d : ℕ → ℝ → ℝ} {d₀ : ℝ → ℝ} (hd : IsRegularDetectionOn (F : Set ℕ) d)
    (hd_hom : IsHomogeneousDetectionOn (F : Set ℕ) d d₀) {E : ℝ → ℝ} (hE : IsEffortSchedule E)
    {φStar : ℕ → ℝ → ℝ} (hφStar : IsUniformlyOptimalPlan Measure.count (F : Set ℕ) π d E φStar) :
    subjectiveMeanTime Measure.count (F : Set ℕ) π d φStar =
      trueMeanTime d x₀ φStar :=
  subjectiveMeanTime_eq_trueMeanTime_of_eq
    (subjectiveDetectionProb_eq_trueDetectionProb_discrete_uniform hF hx₀ hπ hπ_unif hd hd_hom hE
      hφStar)

/-- Specialization of `subjectiveDetectionProb_eq_trueDetectionProb_discrete_uniform` to Stone's
canonical `waterFillingPlan`. -/
theorem subjectiveDetectionProb_eq_trueDetectionProb_discrete_uniform_wf
    {F : Finset ℕ} (hF : F.Nonempty) {x₀ : ℕ} (hx₀ : x₀ ∈ F) {π : ℕ → ℝ}
    (hπ : IsTargetDensityOn Measure.count (F : Set ℕ) π)
    (hπ_unif : ∀ x ∈ F, π x = 1 / (F.card : ℝ))
    {d : ℕ → ℝ → ℝ} {d₀ : ℝ → ℝ} (hd : IsRegularDetectionOn (F : Set ℕ) d)
    (hd_hom : IsHomogeneousDetectionOn (F : Set ℕ) d d₀) {E : ℝ → ℝ} (hE : IsEffortSchedule E) :
    ∀ t ≥ 0,
      subjectiveDetectionProb Measure.count (F : Set ℕ) π d
          (fun x ↦ waterFillingPlan Measure.count (F : Set ℕ) π d E x t) =
        trueDetectionProb d x₀ (fun x ↦ waterFillingPlan Measure.count (F : Set ℕ) π d E x t) :=
  subjectiveDetectionProb_eq_trueDetectionProb_discrete_uniform hF hx₀ hπ hπ_unif hd hd_hom hE
    (isUniformlyOptimalPlan_waterFillingPlan_discrete hπ hd hE)

/-- Specialization of `subjectiveMeanTime_eq_trueMeanTime_discrete_uniform` to Stone's
canonical `waterFillingPlan`. -/
theorem subjectiveMeanTime_eq_trueMeanTime_discrete_uniform_wf
    {F : Finset ℕ} (hF : F.Nonempty) {x₀ : ℕ} (hx₀ : x₀ ∈ F) {π : ℕ → ℝ}
    (hπ : IsTargetDensityOn Measure.count (F : Set ℕ) π)
    (hπ_unif : ∀ x ∈ F, π x = 1 / (F.card : ℝ))
    {d : ℕ → ℝ → ℝ} {d₀ : ℝ → ℝ} (hd : IsRegularDetectionOn (F : Set ℕ) d)
    (hd_hom : IsHomogeneousDetectionOn (F : Set ℕ) d d₀) {E : ℝ → ℝ} (hE : IsEffortSchedule E) :
    subjectiveMeanTime Measure.count (F : Set ℕ) π d
        (waterFillingPlan Measure.count (F : Set ℕ) π d E) =
      trueMeanTime d x₀ (waterFillingPlan Measure.count (F : Set ℕ) π d E) :=
  subjectiveMeanTime_eq_trueMeanTime_discrete_uniform hF hx₀ hπ hπ_unif hd hd_hom hE
    (isUniformlyOptimalPlan_waterFillingPlan_discrete hπ hd hE)

end DiscreteUniform

/-! ### Remark after Theorem 3.1: Non-homogeneous discrete sensor and boundary discrepancy -/

section RemarkAfterThm31

/-- Non-homogeneous two-cell exponential detection function assigning `1 - exp (-y)` to cell `1`,
`1 - exp (-2 * y)` to cell `2`, and `0` elsewhere. -/
@[expose]
noncomputable def rem31Sensor (x : ℕ) (y : ℝ) : ℝ :=
  if x = 1 then 1 - Real.exp (-y) else if x = 2 then 1 - Real.exp (-2 * y) else 0

/-- Definitional unfolding of `rem31Sensor`. -/
theorem rem31Sensor_def (x : ℕ) (y : ℝ) :
    rem31Sensor x y =
      if x = 1 then 1 - Real.exp (-y) else if x = 2 then 1 - Real.exp (-2 * y) else 0 := rfl

@[simp, grind =] lemma rem31Sensor_one (y : ℝ) : rem31Sensor 1 y = 1 - Real.exp (-y) := rfl
@[simp, grind =] lemma rem31Sensor_two (y : ℝ) : rem31Sensor 2 y = 1 - Real.exp (-2 * y) := rfl

@[simp, grind =] lemma rem31Sensor_of_ne {x : ℕ} (hx1 : x ≠ 1) (hx2 : x ≠ 2) (y : ℝ) :
    rem31Sensor x y = 0 := by simp [rem31Sensor, hx1, hx2]

private lemma detectionDeriv_rem31Sensor_one {y : ℝ} (hy : 0 ≤ y) :
    detectionDeriv rem31Sensor 1 y = Real.exp (-y) := by
  have h := detectionDeriv_one_sub_exp (X := ℕ) 1 1 hy
  rw [detectionDeriv_def, show rem31Sensor 1 = fun z : ℝ ↦ 1 - Real.exp (-1 * z) by ext; simp]
  rw [detectionDeriv_def] at h; rw [h]; simp

private lemma detectionDeriv_rem31Sensor_two {y : ℝ} (hy : 0 ≤ y) :
    detectionDeriv rem31Sensor 2 y = 2 * Real.exp (-2 * y) := by
  have h := detectionDeriv_one_sub_exp (X := ℕ) 2 2 hy
  rw [detectionDeriv_def] at h ⊢; exact h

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

/-- `rem31Sensor` is a Koopman–de Guenin regular detection function on `twoCellSet`. -/
theorem isRegularDetectionOn_rem31Sensor : IsRegularDetectionOn twoCellSet rem31Sensor :=
  isRegularDetectionOn_congr
    (isRegularDetectionOn_one_sub_exp_mul twoCellSet (w := fun x ↦ if x = 1 then 1 else 2)
      fun _ _ ↦ by split_ifs <;> positivity)
    fun x hx ↦ by rcases mem_twoCellSet_iff.mp hx with rfl | rfl <;> (ext y; simp [rem31Sensor])

private lemma rem31_waterFilling_eq_of_inv {E : ℝ → ℝ} {t r y₁ y₂ : ℝ}
    (hEt_pos : 0 < E t) (hr_pos : 0 < r)
    (hinv1 : invMarginalReturn twoCellSet (twoCellDensity (1 / 2)) rem31Sensor 1
      (ENNReal.ofReal r) = y₁)
    (hinv2 : invMarginalReturn twoCellSet (twoCellDensity (1 / 2)) rem31Sensor 2
      (ENNReal.ofReal r) = y₂)
    (hsum : y₁ + y₂ = E t) :
    waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor E 1 t = y₁ ∧
      waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor E 2 t =
        y₂ := by
  have hπ := isTargetDensityOn_twoCellDensity (p := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hd := isRegularDetectionOn_rem31Sensor
  have hd_meas := aestronglyMeasurable_detection_mul_count twoCellSet (twoCellDensity (1 / 2))
    rem31Sensor
  have htot : totalInvMarginal Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor
      (ENNReal.ofReal r) = E t := by rw [totalInvMarginal_twoCellSet, hinv1, hinv2, hsum]
  have hQinv := invTotalMarginal_eq_ofReal_of_totalInvMarginal_eq hπ hd hd_meas hEt_pos hr_pos htot
  rw [waterFillingPlan_def, waterFillingPlan_def, hQinv, hinv1, hinv2]
  exact ⟨rfl, rfl⟩

/-- Low-budget water-filling closed form for `rem31Sensor` under `twoCellDensity (1 / 2)`: whenever
`0 ≤ E t ≤ (log 2) / 2`, cell `1` receives `0` effort and cell `2` receives all `E t`. -/
theorem rem31_waterFillingPlan_of_le {E : ℝ → ℝ} {t : ℝ} (hEt0 : 0 ≤ E t)
    (hEt_le : E t ≤ Real.log 2 / 2) :
    waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor E 1 t = 0 ∧
      waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor E 2 t =
        E t := by
  rcases hEt0.eq_or_lt with h0 | hEt_pos
  · simp [← h0]
  let r : ℝ := Real.exp (-2 * E t)
  have hr_pos : 0 < r := Real.exp_pos _
  have hd := isRegularDetectionOn_rem31Sensor
  have hinv2 : invMarginalReturn twoCellSet (twoCellDensity (1 / 2)) rem31Sensor 2
      (ENNReal.ofReal r) = E t := by
    refine invMarginalReturn_eq_of_marginalReturn_eq hd (by simp) hEt0 hr_pos ?_
    rw [marginalReturn_of_mem (by simp), twoCellDensity_two, detectionDeriv_rem31Sensor_two hEt0]
    dsimp [r]; ring
  have hinv1 : invMarginalReturn twoCellSet (twoCellDensity (1 / 2)) rem31Sensor 1
      (ENNReal.ofReal r) = 0 := by
    refine invMarginalReturn_ofReal_eq_zero_of_le 1 hr_pos ?_
    rw [marginalReturn_of_mem (by simp), twoCellDensity_one, detectionDeriv_rem31Sensor_one le_rfl]
    simp only [neg_zero, Real.exp_zero, mul_one]
    have hexp : Real.exp (-Real.log 2) ≤ r := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, Real.exp_log zero_lt_two] at hexp; linarith
  exact rem31_waterFilling_eq_of_inv hEt_pos hr_pos hinv1 hinv2 (zero_add _)

/-- True detection probability at cell `1` in the low-budget regime `0 ≤ E t ≤ (log 2) / 2` for
`rem31Sensor` under `twoCellDensity (1 / 2)`. -/
theorem rem31_trueDetectionProb_of_le {E : ℝ → ℝ} {t : ℝ} (hEt0 : 0 ≤ E t)
    (hEt_le : E t ≤ Real.log 2 / 2) :
    trueDetectionProb rem31Sensor 1
      (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor
        E x t) = 0 := by
  rw [trueDetectionProb_apply, (rem31_waterFillingPlan_of_le hEt0 hEt_le).1, rem31Sensor_one]; simp

/-- Subjective detection probability in the low-budget regime `0 ≤ E t ≤ (log 2) / 2` for
`rem31Sensor` under `twoCellDensity (1 / 2)`. -/
theorem rem31_subjectiveDetectionProb_of_le {E : ℝ → ℝ} {t : ℝ} (hEt0 : 0 ≤ E t)
    (hEt_le : E t ≤ Real.log 2 / 2) :
    subjectiveDetectionProb Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor
        (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor
          E x t) = (1 - Real.exp (-2 * E t)) / 2 := by
  obtain ⟨h1, h2⟩ := rem31_waterFillingPlan_of_le hEt0 hEt_le
  rw [subjectiveDetectionProb_twoCellSet, h1, h2, rem31Sensor_one, rem31Sensor_two,
    twoCellDensity_one, twoCellDensity_two]
  simp only [neg_zero, Real.exp_zero, sub_self, zero_mul, zero_add]; ring

/-- High-budget water-filling closed form for `rem31Sensor` under `twoCellDensity (1 / 2)`: whenever
`(log 2) / 2 < E t`, cell `1` receives `(2 * E t - log 2) / 3` and cell `2` receives
`(E t + log 2) / 3`. -/
theorem rem31_waterFillingPlan_of_lt {E : ℝ → ℝ} {t : ℝ} (hEt_gt : Real.log 2 / 2 < E t) :
    waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor E 1 t =
        (2 * E t - Real.log 2) / 3 ∧
      waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor E 2 t =
        (E t + Real.log 2) / 3 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hEt_pos : 0 < E t := (half_pos hlog2_pos).trans hEt_gt
  let y₁ : ℝ := (2 * E t - Real.log 2) / 3
  let y₂ : ℝ := (E t + Real.log 2) / 3
  have hy₁_nn : 0 ≤ y₁ := by dsimp [y₁]; linarith
  have hy₂_nn : 0 ≤ y₂ := by dsimp [y₂]; linarith
  let r : ℝ := (1 / 2) * Real.exp (-y₁)
  have hr_pos : 0 < r := by positivity
  have hd := isRegularDetectionOn_rem31Sensor
  have hinv1 : invMarginalReturn twoCellSet (twoCellDensity (1 / 2)) rem31Sensor 1
      (ENNReal.ofReal r) = y₁ := by
    refine invMarginalReturn_eq_of_marginalReturn_eq hd (by simp) hy₁_nn hr_pos ?_
    rw [marginalReturn_of_mem (by simp), twoCellDensity_one, detectionDeriv_rem31Sensor_one hy₁_nn]
  have hinv2 : invMarginalReturn twoCellSet (twoCellDensity (1 / 2)) rem31Sensor 2
      (ENNReal.ofReal r) = y₂ := by
    refine invMarginalReturn_eq_of_marginalReturn_eq hd (by simp) hy₂_nn hr_pos ?_
    rw [marginalReturn_of_mem (by simp), twoCellDensity_two, detectionDeriv_rem31Sensor_two hy₂_nn]
    have hexp_eq : Real.exp (-2 * y₂) = (1 / 2) * Real.exp (-y₁) := by
      have h2 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
        rw [Real.exp_neg, Real.exp_log zero_lt_two]; norm_num
      rw [h2, ← Real.exp_add]; congr 1; dsimp [y₁, y₂]; ring
    dsimp [r]; linarith [hexp_eq]
  exact rem31_waterFilling_eq_of_inv hEt_pos hr_pos hinv1 hinv2 (by ring)

private lemma exp_sub_log_two_div_three (K : ℝ) :
    Real.exp (-(2 * K - Real.log 2) / 3) = (2 : ℝ) ^ ((1 : ℝ) / 3) * Real.exp (-2 * K / 3) := by
  rw [Real.rpow_def_of_pos zero_lt_two, ← Real.exp_add]
  congr 1; ring

/-- True detection probability at cell `1` in the high-budget regime `(log 2) / 2 < E t` for
`rem31Sensor` under `twoCellDensity (1 / 2)`: equals `1 - 2 ^ (1 / 3) * exp (- 2 * E t / 3)`. -/
theorem rem31_trueDetectionProb_of_lt {E : ℝ → ℝ} {t : ℝ} (hEt_gt : Real.log 2 / 2 < E t) :
    trueDetectionProb rem31Sensor 1
        (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor
          E x t) =
      1 - (2 : ℝ) ^ ((1 : ℝ) / 3) * Real.exp (-2 * E t / 3) := by
  rw [trueDetectionProb_apply, (rem31_waterFillingPlan_of_lt hEt_gt).1, rem31Sensor_one,
    ← neg_div, exp_sub_log_two_div_three]

/-- Subjective detection probability in the high-budget regime `(log 2) / 2 < E t` for
`rem31Sensor` under `twoCellDensity (1 / 2)`: equals
`1 - (3 / 4) * 2 ^ (1 / 3) * exp (- 2 * E t / 3)`. -/
theorem rem31_subjectiveDetectionProb_of_lt {E : ℝ → ℝ} {t : ℝ} (hEt_gt : Real.log 2 / 2 < E t) :
    subjectiveDetectionProb Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor
        (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor
          E x t) =
      1 - (3 / 4) * (2 : ℝ) ^ ((1 : ℝ) / 3) * Real.exp (-2 * E t / 3) := by
  obtain ⟨h1, h2⟩ := rem31_waterFillingPlan_of_lt hEt_gt
  rw [subjectiveDetectionProb_twoCellSet, h1, h2, rem31Sensor_one, rem31Sensor_two,
    twoCellDensity_one, twoCellDensity_two]
  have he1 : Real.exp (-((2 * E t - Real.log 2) / 3)) =
      (2 : ℝ) ^ ((1 : ℝ) / 3) * Real.exp (-2 * E t / 3) := by
    rw [← neg_div, exp_sub_log_two_div_three]
  have he2 : Real.exp (-2 * ((E t + Real.log 2) / 3)) =
      (1 / 2) * ((2 : ℝ) ^ ((1 : ℝ) / 3) * Real.exp (-2 * E t / 3)) := by
    have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log zero_lt_two]; norm_num
    rw [hhalf, Real.rpow_def_of_pos zero_lt_two, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [he1, he2]; ring

/-- The linear schedule `t ↦ t / 4` is a valid cumulative effort schedule on `[0, ∞)`. -/
theorem rem31_isEffortSchedule_div_four : IsEffortSchedule (fun t ↦ t / 4) :=
  ⟨fun _ ht ↦ div_nonneg ht (by norm_num),
    fun _ _ _ _ hle ↦ div_le_div_of_nonneg_right hle (by norm_num),
    fun _ ht ↦ div_pos ht (by norm_num)⟩

/-- Counterexample to the unrestricted formula `(2 * E t - log 2) / 3` at `t = 1` under the valid
effort schedule `E t = t / 4`: `waterFillingPlan ... 1 1 = 0 ≠ (2 * (1 / 4) - log 2) / 3`. -/
theorem rem31_waterFillingPlan_div_four_ne_formula :
    waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor
        (fun t ↦ t / 4) 1 1 = 0 ∧
      waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor
        (fun t ↦ t / 4) 1 1 ≠ (2 * ((1 : ℝ) / 4) - Real.log 2) / 3 := by
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt zero_lt_two]
    have hlt := mul_lt_mul_of_pos_right
      (Real.add_one_lt_exp (show (-1 / 2 : ℝ) ≠ 0 by norm_num)) (Real.exp_pos (1 / 2))
    rw [← Real.exp_add] at hlt; norm_num at hlt; linarith
  have h0 : waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor
      (fun t ↦ t / 4) 1 1 = 0 :=
    (rem31_waterFillingPlan_of_le (E := fun t ↦ t / 4) (t := 1) (by norm_num) (by linarith)).1
  exact ⟨h0, h0 ▸ by linarith⟩

/-- For every cumulative effort schedule `E` and every `t > 0`, the true detection probability at
cell `1` under `rem31Sensor` and `twoCellDensity (1 / 2)` is strictly smaller than the subjective
detection probability of Stone's water-filling plan. -/
theorem rem31_trueDetectionProb_lt_subjectiveDetectionProb {E : ℝ → ℝ} (hE : IsEffortSchedule E)
    {t : ℝ} (ht : 0 < t) :
    trueDetectionProb rem31Sensor 1
        (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor
          E x t) <
      subjectiveDetectionProb Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor
        (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor
          E x t) := by
  have hEt_pos : 0 < E t := (isEffortSchedule_iff.mp hE).2.2 t ht
  rcases le_or_gt (E t) (Real.log 2 / 2) with hle | hgt
  · rw [rem31_trueDetectionProb_of_le hEt_pos.le hle,
      rem31_subjectiveDetectionProb_of_le hEt_pos.le hle]
    linarith [Real.exp_lt_one_iff.mpr (show -2 * E t < 0 by linarith)]
  · rw [rem31_trueDetectionProb_of_lt hgt, rem31_subjectiveDetectionProb_of_lt hgt]
    have hpos : 0 < (2 : ℝ) ^ ((1 : ℝ) / 3) * Real.exp (-2 * E t / 3) := by positivity
    linarith

/-- Non-homogeneous discrete separation: for every cumulative effort schedule `E` and every `t > 0`,
subjective and true detection probabilities of Stone's water-filling plan under `rem31Sensor` and
`twoCellDensity (1 / 2)` are distinct. -/
theorem rem31_subjectiveDetectionProb_ne_trueDetectionProb {E : ℝ → ℝ} (hE : IsEffortSchedule E)
    {t : ℝ} (ht : 0 < t) :
    subjectiveDetectionProb Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor
        (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor
          E x t) ≠
      trueDetectionProb rem31Sensor 1
        (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor
          E x t) :=
  (rem31_trueDetectionProb_lt_subjectiveDetectionProb hE ht).ne'

private lemma aemeasurable_restrict_Ici_of_monotoneOn {f : ℝ → ℝ} (hf : MonotoneOn f (Ici 0)) :
    AEMeasurable f (volume.restrict (Ici 0)) := by
  have hm : Monotone (fun t : ℝ ↦ f (max t 0)) := fun _ _ hle ↦
    hf (le_max_right _ _) (le_max_right _ _) (max_le_max_right 0 hle)
  exact hm.measurable.aemeasurable.congr
    ((ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ by dsimp only; rw [max_eq_left ht])

/-- Unconditional mean-time inequality `μ(φ*) ≤ μ#(φ*)` for `rem31Sensor` under
`twoCellDensity (1 / 2)` across all cumulative effort schedules `E`. -/
theorem rem31_subjectiveMeanTime_le_trueMeanTime {E : ℝ → ℝ} (hE : IsEffortSchedule E) :
    subjectiveMeanTime Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor
        (waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor E) ≤
      trueMeanTime rem31Sensor 1
        (waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor E) :=
  subjectiveMeanTime_le_trueMeanTime fun _ ht ↦
    (rem31_trueDetectionProb_lt_subjectiveDetectionProb hE ht).le

/-- Sharp strict mean-time characterization `μ(φ*) < μ#(φ*) ↔ μ(φ*) ≠ ⊤` for `rem31Sensor` under
`twoCellDensity (1 / 2)`. -/
theorem rem31_subjectiveMeanTime_lt_trueMeanTime_iff {E : ℝ → ℝ} (hE : IsEffortSchedule E) :
    subjectiveMeanTime Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor
        (waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor E) <
      trueMeanTime rem31Sensor 1
        (waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor E) ↔
      subjectiveMeanTime Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor
        (waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor E) ≠ ⊤ := by
  have hπ := isTargetDensityOn_twoCellDensity (p := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hd := isRegularDetectionOn_rem31Sensor
  have hd_meas := aestronglyMeasurable_detection_mul_count twoCellSet (twoCellDensity (1 / 2))
    rem31Sensor
  let φStar := waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor E
  have hplan := (inPlanClass_iff.mp (hE.inPlanClass_waterFillingPlan hπ hd hd_meas)).1
  have hmono_true : MonotoneOn (fun t ↦ trueDetectionProb rem31Sensor 1 (fun x ↦ φStar x t))
      (Ici 0) := fun t₁ ht₁ t₂ ht₂ hle ↦ by
    have hm1 := (isSearchPlanOn_iff.mp hplan).2 1 (by simp) ht₁ ht₂ hle
    have hnn1 := ((isSearchPlanOn_iff.mp hplan).1 t₁ ht₁).nonneg 1
    exact (hd.strictMonoOn (by simp)).monotoneOn hnn1 (hnn1.trans hm1) hm1
  have hmono_subj : MonotoneOn
      (fun t ↦ subjectiveDetectionProb Measure.count twoCellSet (twoCellDensity (1 / 2))
        rem31Sensor (fun x ↦ φStar x t)) (Ici 0) := fun t₁ ht₁ t₂ ht₂ hle ↦ by
    dsimp only; rw [subjectiveDetectionProb_twoCellSet, subjectiveDetectionProb_twoCellSet]
    have hm1 := (isSearchPlanOn_iff.mp hplan).2 1 (by simp) ht₁ ht₂ hle
    have hm2 := (isSearchPlanOn_iff.mp hplan).2 2 (by simp) ht₁ ht₂ hle
    have hnn1 := ((isSearchPlanOn_iff.mp hplan).1 t₁ ht₁).nonneg 1
    have hnn2 := ((isSearchPlanOn_iff.mp hplan).1 t₁ ht₁).nonneg 2
    have hd1_le := (hd.strictMonoOn (x := 1) (by simp)).monotoneOn hnn1 (hnn1.trans hm1) hm1
    have hd2_le := (hd.strictMonoOn (x := 2) (by simp)).monotoneOn hnn2 (hnn2.trans hm2) hm2
    simp only [twoCellDensity_one, twoCellDensity_two]; linarith
  exact subjectiveMeanTime_lt_trueMeanTime_iff
    (fun t _ ↦ subjectiveDetectionProb_le_one hπ (isRegularDetectionOn_iff.mp hd).1
      ((isAllocationOn_waterFillingPlan hπ hd hd_meas E t).1))
    (fun _ ht ↦ rem31_trueDetectionProb_lt_subjectiveDetectionProb hE ht)
    (aemeasurable_restrict_Ici_of_monotoneOn hmono_subj)
    (aemeasurable_restrict_Ici_of_monotoneOn hmono_true)

/-- Strict mean-time inequality `μ(φ*) < μ#(φ*)` for `rem31Sensor` under `twoCellDensity (1 / 2)`
whenever `E` is a cumulative effort schedule and `subjectiveMeanTime` is finite. -/
theorem rem31_subjectiveMeanTime_lt_trueMeanTime {E : ℝ → ℝ} (hE : IsEffortSchedule E)
    (hfin : subjectiveMeanTime Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor
      (waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor E) ≠ ⊤) :
    subjectiveMeanTime Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor
        (waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor E) <
      trueMeanTime rem31Sensor 1
        (waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor E) :=
  (rem31_subjectiveMeanTime_lt_trueMeanTime_iff hE).mpr hfin

/-- Counterexample to unconditional strict mean-time dominance: for `E t := 1 - exp (-t)`,
`IsEffortSchedule E` and `E 0 = 0` hold, yet both `subjectiveMeanTime` and `trueMeanTime` equal
`⊤` (refuting `<`). -/
theorem rem31_meanTime_eq_top_bounded :
    let E : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t)
    IsEffortSchedule E ∧ E 0 = 0 ∧
      subjectiveMeanTime Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor
        (waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor E) = ⊤ ∧
      trueMeanTime rem31Sensor 1
        (waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor E) = ⊤ ∧
      ¬ (subjectiveMeanTime Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor
          (waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor E) <
        trueMeanTime rem31Sensor 1
          (waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor E)) := by
  intro E
  have hE : IsEffortSchedule E :=
    ⟨fun t _ ↦ by linarith [Real.exp_le_one_iff.mpr (show -t ≤ 0 by linarith)],
      fun t₁ _ t₂ _ hle ↦ by linarith [Real.exp_le_exp.mpr (show -t₂ ≤ -t₁ by linarith)],
      fun t _ ↦ by linarith [Real.exp_lt_one_iff.mpr (show -t < 0 by linarith)]⟩
  have hπ := isTargetDensityOn_twoCellDensity (p := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hd := isRegularDetectionOn_rem31Sensor
  have hd_meas := aestronglyMeasurable_detection_mul_count twoCellSet (twoCellDensity (1 / 2))
    rem31Sensor
  let φStar := waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor E
  have hsubj_top : subjectiveMeanTime Measure.count twoCellSet (twoCellDensity (1 / 2))
      rem31Sensor φStar = ⊤ := by
    rw [eq_top_iff]
    have hc_ne : ENNReal.ofReal (Real.exp (-1) / 2) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hconst_top : ∫⁻ _ in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-1) / 2) = ⊤ := by
      rw [setLIntegral_const, Real.volume_Ici, ENNReal.mul_top hc_ne]
    rw [← hconst_top, subjectiveMeanTime_def]
    refine setLIntegral_mono' measurableSet_Ici fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
    have hEt_le : E t ≤ 1 := by dsimp [E]; linarith [Real.exp_pos (-t)]
    have hcost := effortCost_waterFillingPlan hπ hd hd_meas ((isEffortSchedule_iff.mp hE).1 t ht)
    rw [effortCost_twoCellSet] at hcost
    have halloc := isAllocationOn_waterFillingPlan hπ hd hd_meas E t
    have hd2_le := ((isDetectionFunctionOn_iff.mp (isRegularDetectionOn_iff.mp hd).1).1 2 (by simp)
      _ (halloc.nonneg 2)).2
    have hexp_ge : Real.exp (-1) ≤ Real.exp (-φStar 1 t) :=
      Real.exp_le_exp.mpr (by linarith [halloc.nonneg 2])
    rw [subjectiveDetectionProb_twoCellSet, rem31Sensor_one, twoCellDensity_one, twoCellDensity_two]
    linarith
  have htrue_top : trueMeanTime rem31Sensor 1 φStar = ⊤ :=
    top_unique (hsubj_top ▸ rem31_subjectiveMeanTime_le_trueMeanTime hE)
  exact ⟨hE, by simp [E], hsubj_top, htrue_top, fun hlt ↦ lt_irrefl ⊤ (hsubj_top ▸ htrue_top ▸ hlt)⟩

/-- Finiteness of `trueMeanTime` at cell `1` under `rem31Sensor` for `E t = t`. -/
theorem rem31_trueMeanTime_id_ne_top :
    trueMeanTime rem31Sensor 1
      (waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor id) ≠ ⊤ := by
  let φStar := waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor id
  let g : ℝ → ℝ := fun t ↦ if t ≤ 1 then 1 else (2 : ℝ) ^ ((1 : ℝ) / 3) * Real.exp ((-2 / 3) * t)
  have hbound : ∀ t ∈ Ici (0 : ℝ), 1 - trueDetectionProb rem31Sensor 1 (fun x ↦ φStar x t) ≤ g t :=
    fun t _ ↦ by
      dsimp only [g]; split_ifs with ht1
      · linarith [trueDetectionProb_nonneg (x₀ := 1) (f := fun x ↦ φStar x t)
          (isRegularDetectionOn_iff.mp isRegularDetectionOn_rem31Sensor).1 (by simp)
          ((isAllocationOn_waterFillingPlan
            (isTargetDensityOn_twoCellDensity (p := 1 / 2) ⟨by norm_num, by norm_num⟩)
            isRegularDetectionOn_rem31Sensor
            (aestronglyMeasurable_detection_mul_count twoCellSet _ _) id t).nonneg 1)]
      · push Not at ht1
        have hlog2 : Real.log 2 < 1 :=
          (Real.log_lt_iff_lt_exp zero_lt_two).mpr (by linarith [Real.add_one_lt_exp one_ne_zero])
        have heq := rem31_trueDetectionProb_of_lt (E := id) (t := t) (by dsimp; linarith)
        change 1 - trueDetectionProb rem31Sensor 1
          (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2))
            rem31Sensor id x t) ≤ _
        rw [heq]; dsimp only [id_eq]; ring_nf; exact le_rfl
  have hg_int : IntegrableOn g (Ici 0) volume := by
    rw [(Icc_union_Ioi_eq_Ici zero_le_one).symm, integrableOn_union]
    have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 1) volume :=
      integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    have h2 : IntegrableOn (fun x : ℝ ↦ (2 : ℝ) ^ ((1 : ℝ) / 3) * Real.exp ((-2 / 3) * x))
        (Ioi 1) volume := (integrableOn_exp_mul_Ioi (by norm_num : (-2 / 3 : ℝ) < 0) 1).const_mul _
    exact ⟨h1.congr_fun (fun t ht ↦ by simp [g, ht.2]) measurableSet_Icc,
      h2.congr_fun (fun t ht ↦ by simp [g, not_le.mpr (mem_Ioi.mp ht)]) measurableSet_Ioi⟩
  have hle : trueMeanTime rem31Sensor 1 φStar ≤ ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (g t) :=
    setLIntegral_mono' measurableSet_Ici fun t ht ↦ ENNReal.ofReal_le_ofReal (hbound t ht)
  refine ne_top_of_le_ne_top ?_ hle
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int
    (Eventually.of_forall fun _ ↦ by dsimp [g]; split_ifs <;> positivity)]
  exact ENNReal.ofReal_ne_top

/-- Unconditional strict mean-time inequality `μ(φ*) < μ#(φ*)` for `rem31Sensor` on `E t = t`. -/
theorem rem31_subjectiveMeanTime_lt_trueMeanTime_id :
    subjectiveMeanTime Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor
        (waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor id) <
      trueMeanTime rem31Sensor 1
        (waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) rem31Sensor id) := by
  have hid : IsEffortSchedule id := ⟨fun _ ht ↦ ht, monotoneOn_id, fun _ ht ↦ ht⟩
  have hfin := ne_top_of_le_ne_top rem31_trueMeanTime_id_ne_top
    (rem31_subjectiveMeanTime_le_trueMeanTime hid)
  exact rem31_subjectiveMeanTime_lt_trueMeanTime hid hfin

end RemarkAfterThm31

/-! ### Example 1: Symmetric two-cell discrete exponential search -/

section Example1

/-- Closed-form water-filling allocation `E t / 2` on both cells of `twoCellSet` under
`twoCellDensity (1 / 2)` and `expSensor 1` for `t ≥ 0`. -/
theorem ex1_waterFillingPlan {E : ℝ → ℝ} (hE : IsEffortSchedule E) {t : ℝ} (ht : 0 ≤ t) :
    waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) (expSensor 1) E 1 t =
        E t / 2 ∧
      waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) (expSensor 1) E 2 t =
        E t / 2 := by
  have hratio : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
  have hnn := (isEffortSchedule_iff.mp hE).1 t ht
  obtain ⟨h1, h2⟩ := waterFillingPlan_twoCell_of_abs_le (p := 1 / 2) (E := E) (t := t) zero_lt_one
    ⟨by norm_num, by norm_num⟩ hnn (by rw [hratio, Real.log_one, abs_zero, zero_div]; exact hnn)
  rw [hratio, Real.log_one, zero_div] at h1 h2; exact ⟨by linarith, by linarith⟩

/-- Subjective detection probability `1 - exp (- E t / 2)` in the symmetric two-cell benchmark. -/
theorem ex1_subjectiveDetectionProb {E : ℝ → ℝ} (hE : IsEffortSchedule E) {t : ℝ} (ht : 0 ≤ t) :
    subjectiveDetectionProb Measure.count twoCellSet (twoCellDensity (1 / 2)) (expSensor 1)
        (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) (expSensor 1)
          E x t) = 1 - Real.exp (-E t / 2) := by
  obtain ⟨h1, h2⟩ := ex1_waterFillingPlan hE ht
  rw [subjectiveDetectionProb_twoCellSet, h1, h2, expSensor_apply, expSensor_apply,
    twoCellDensity_one, twoCellDensity_two]; ring_nf

/-- True detection probability `1 - exp (- E t / 2)` at cell `1` in the symmetric benchmark. -/
theorem ex1_trueDetectionProb {E : ℝ → ℝ} (hE : IsEffortSchedule E) {t : ℝ} (ht : 0 ≤ t) :
    trueDetectionProb (expSensor 1) 1
        (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) (expSensor 1)
          E x t) = 1 - Real.exp (-E t / 2) := by
  rw [trueDetectionProb_apply, (ex1_waterFillingPlan hE ht).1, expSensor_apply]; ring_nf

/-- Initial vanishing `P[φ*(·, 0)] = P#[φ*(·, 0)] = 0` when `E 0 = 0` in Example 1. -/
theorem ex1_detectionProb_zero {E : ℝ → ℝ} (hE : IsEffortSchedule E) (hE0 : E 0 = 0) :
    subjectiveDetectionProb Measure.count twoCellSet (twoCellDensity (1 / 2)) (expSensor 1)
        (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) (expSensor 1)
          E x 0) = 0 ∧
      trueDetectionProb (expSensor 1) 1
        (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) (expSensor 1)
          E x 0) = 0 := by
  rw [ex1_subjectiveDetectionProb hE le_rfl, ex1_trueDetectionProb hE le_rfl, hE0]; simp

/-- Equality of subjective and true detection probabilities for all `t ≥ 0` in Example 1. -/
theorem ex1_subjectiveDetectionProb_eq_trueDetectionProb {E : ℝ → ℝ} (hE : IsEffortSchedule E)
    {t : ℝ} (ht : 0 ≤ t) :
    subjectiveDetectionProb Measure.count twoCellSet (twoCellDensity (1 / 2)) (expSensor 1)
        (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) (expSensor 1)
          E x t) =
      trueDetectionProb (expSensor 1) 1
        (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) (expSensor 1)
          E x t) := by
  rw [ex1_subjectiveDetectionProb hE ht, ex1_trueDetectionProb hE ht]

/-- Equality of subjective and true mean detection times in the symmetric two-cell exponential
benchmark. -/
theorem ex1_subjectiveMeanTime_eq_trueMeanTime {E : ℝ → ℝ} (hE : IsEffortSchedule E) :
    subjectiveMeanTime Measure.count twoCellSet (twoCellDensity (1 / 2)) (expSensor 1)
        (waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) (expSensor 1) E) =
      trueMeanTime (expSensor 1) 1
        (waterFillingPlan Measure.count twoCellSet (twoCellDensity (1 / 2)) (expSensor 1) E) :=
  subjectiveMeanTime_eq_trueMeanTime_of_eq fun _ ht ↦
    ex1_subjectiveDetectionProb_eq_trueDetectionProb hE ht

end Example1

end Papers.arxiv_2601_00350
