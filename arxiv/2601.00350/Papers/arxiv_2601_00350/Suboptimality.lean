module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Liang Hong, "The true detection probability versus the subjective detection probability of a
uniformly optimal search plan", arXiv:2601.00350 (v1), https://arxiv.org/abs/2601.00350.
Original paper copyright (c) 2026 Liang Hong, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2601_00350/README.md. -/

public import Papers.arxiv_2601_00350.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Suboptimality of Uniformly Optimal Search Plans (Section 3.3)

Formalization of Section 3.3 (Examples 5 and 6) of Liang Hong, *The true detection probability
versus the subjective detection probability of a uniformly optimal search plan*,
`arXiv:2601.00350v1`
(`TrueVsSubjective_optimalsearch_Arvix_v1.tex`).

1. **Example 5**: Two-cell discrete search with `p = 2 / 3`, `x₀ = 1`,
   `expSensor 1`, and an alternative search plan `ex5AltPlan E`: sharp characterization
   `ex5AltPlan_inPlanClass_iff` of `Φ(E)`-membership (together with the affine counterexample
   `ex5AltPlan_not_inPlanClass_linear` on `E t = log 4 + t`), strict dominance by the
   water-filling plan in subjective detection probability for every `t > 0`, strict dominance over
   the water-filling plan in true detection probability for every `t > 0`, and strict true
   mean-time improvement across all schedules with finite water-filling true mean time (witnessed
   explicitly on `E t = log 4 + 1 + t`).
2. **Example 6**: Continuous planar search under `planarGaussian 2`,
   `x₀ = 0`, `expSensor 1`, and `E t = t` comparing `waterFillingPlan` against `ex6AltPlan` in
   subjective detection probability, true detection probability, and finite true mean detection
   times.

## Main declarations

- `Papers.arxiv_2601_00350.ex5AltPlan`,
  `Papers.arxiv_2601_00350.ex5AltPlan_inPlanClass_iff`,
  `Papers.arxiv_2601_00350.ex5AltPlan_inPlanClass`,
  `Papers.arxiv_2601_00350.ex5AltPlan_not_inPlanClass_linear`,
  `Papers.arxiv_2601_00350.ex5AltPlan_inPlanClass_concrete`,
  `Papers.arxiv_2601_00350.ex5AltPlan_ne_waterFillingPlan`,
  `Papers.arxiv_2601_00350.ex5_subjectiveDetectionProb_lt`,
  `Papers.arxiv_2601_00350.ex5_trueDetectionProb_lt`,
  `Papers.arxiv_2601_00350.ex5_trueMeanTime_lt`,
  `Papers.arxiv_2601_00350.ex5_trueMeanTime_lt_concrete`.
- `Papers.arxiv_2601_00350.ex6AltPlan`,
  `Papers.arxiv_2601_00350.ex6AltPlan_inPlanClass`,
  `Papers.arxiv_2601_00350.ex6_waterFilling_formulas`,
  `Papers.arxiv_2601_00350.ex6_subjectiveDetectionProb_lt`,
  `Papers.arxiv_2601_00350.ex6_trueDetectionProb_lt`,
  `Papers.arxiv_2601_00350.ex6_trueMeanTime_waterFillingPlan_ne_top`,
  `Papers.arxiv_2601_00350.ex6_trueMeanTime_altPlan_ne_top`,
  `Papers.arxiv_2601_00350.ex6_trueMeanTime_lt`.

## Source correspondence

Source paper: Liang Hong, *The true detection probability versus the subjective detection
probability of a uniformly optimal search plan*, `arXiv:2601.00350v1`
(`TrueVsSubjective_optimalsearch_Arvix_v1.tex`):

- Section 3.3, Example `\label{ex:discrete3}` (lines 709–750): `ex5_*`, `ex5AltPlan*`.
- Section 3.3, Example `\label{ex:continuous3}` (lines 754–805): `ex6_*`, `ex6AltPlan*`.

## Formalization Notes

One boundary discrepancy in Section 3.3 of `arXiv:2601.00350v1` is resolved with a counterexample
and sharp characterization:

1. **Example 5 (`\label{ex:discrete3}`, lines 709–727)**: under the standing definition of a
   cumulative effort schedule (`E ≥ 0` monotone on `[0, ∞)` with `E(t) > 0` for `t > 0`, which
   permits `0 < E(0) ≤ ln 4`) together with `E(t) > ln 4` for all `t > 0`, the piecewise plan `φ`
   assigns `E(0) / 2` to cell `2` at `t = 0` and `(E(t) - ln 4) / 2` for `t > 0`. On continuous
   schedules starting in `(0, ln 4]` such as `E(t) = ln 4 + t`
   (`ex5AltPlan_not_inPlanClass_linear`), `φ(2, t)` decreases right after `t = 0`, violating
   time-monotonicity in `Φ(E)`. Under `IsEffortSchedule E` and `∀ t > 0, ln 4 < E(t)`, membership
   `φ ∈ Φ(E)` holds if and only if `E(0) = 0 ∨ ln 4 < E(0) ∨ ∀ t > 0, E(0) + ln 4 ≤ E(t)`
   (`ex5AltPlan_inPlanClass_iff`).
-/

@[expose] public section

open Filter MeasureTheory Set Optimization.OptimalSearch
open scoped ENNReal Topology

namespace Papers.arxiv_2601_00350

/-! ### Section 3.3, Example 5: Discrete two-cell suboptimality -/

section Example5

/-- Alternative piecewise two-cell search plan extended by `0` at `E t ≤ 0`, splitting `E t`
equally for `0 < E t ≤ log 4` and allocating `(E t ± log 4) / 2` for `log 4 < E t`. -/
noncomputable def ex5AltPlan (E : ℝ → ℝ) (x : ℕ) (t : ℝ) : ℝ :=
  if E t ≤ 0 then 0
  else if E t ≤ Real.log 4 then
    if x = 1 then E t / 2 else if x = 2 then E t / 2 else 0
  else
    if x = 1 then (E t + Real.log 4) / 2 else if x = 2 then (E t - Real.log 4) / 2 else 0

/-- Definitional unfolding of `ex5AltPlan`. -/
theorem ex5AltPlan_def (E : ℝ → ℝ) (x : ℕ) (t : ℝ) :
    ex5AltPlan E x t =
      if E t ≤ 0 then 0
      else if E t ≤ Real.log 4 then
        if x = 1 then E t / 2 else if x = 2 then E t / 2 else 0
      else
        if x = 1 then (E t + Real.log 4) / 2
        else if x = 2 then (E t - Real.log 4) / 2
        else 0 := rfl

@[simp, grind =]
lemma ex5AltPlan_of_nonpos {E : ℝ → ℝ} {t : ℝ} (hEt : E t ≤ 0) (x : ℕ) :
    ex5AltPlan E x t = 0 := by simp [ex5AltPlan, hEt]

@[simp, grind =]
lemma ex5AltPlan_of_notMem {E : ℝ → ℝ} {x : ℕ} (hx : x ∉ twoCellSet) (t : ℝ) :
    ex5AltPlan E x t = 0 := by
  rw [mem_twoCellSet_iff, not_or] at hx
  simp [ex5AltPlan, hx.1, hx.2]

@[simp, grind =]
lemma ex5AltPlan_one_of_gt {E : ℝ → ℝ} {t : ℝ} (hEt : Real.log 4 < E t) :
    ex5AltPlan E 1 t = (E t + Real.log 4) / 2 := by
  have hlog_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h0 : ¬ E t ≤ 0 := not_le.mpr (hlog_pos.trans hEt)
  have h1 : ¬ E t ≤ Real.log 4 := not_le.mpr hEt
  simp [ex5AltPlan, h0, h1]

@[simp, grind =]
lemma ex5AltPlan_two_of_gt {E : ℝ → ℝ} {t : ℝ} (hEt : Real.log 4 < E t) :
    ex5AltPlan E 2 t = (E t - Real.log 4) / 2 := by
  have hlog_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h0 : ¬ E t ≤ 0 := not_le.mpr (hlog_pos.trans hEt)
  have h1 : ¬ E t ≤ Real.log 4 := not_le.mpr hEt
  simp [ex5AltPlan, h0, h1]

@[simp, grind =]
lemma ex5AltPlan_one_of_pos_of_le {E : ℝ → ℝ} {t : ℝ} (h0 : 0 < E t) (h1 : E t ≤ Real.log 4) :
    ex5AltPlan E 1 t = E t / 2 := by
  simp [ex5AltPlan, not_le.mpr h0, h1]

@[simp, grind =]
lemma ex5AltPlan_two_of_pos_of_le {E : ℝ → ℝ} {t : ℝ} (h0 : 0 < E t) (h1 : E t ≤ Real.log 4) :
    ex5AltPlan E 2 t = E t / 2 := by
  simp [ex5AltPlan, not_le.mpr h0, h1]

/-- Sharp characterization of feasibility `ex5AltPlan E ∈ Φ(E)` under `IsEffortSchedule E` and
`∀ t > 0, Real.log 4 < E t`: time-monotonicity at cell `2` across `t = 0` holds if and only if
`E 0 = 0`, `Real.log 4 < E 0`, or `∀ t > 0, E 0 + Real.log 4 ≤ E t`. -/
theorem ex5AltPlan_inPlanClass_iff {E : ℝ → ℝ} (hE : IsEffortSchedule E)
    (hE_gt : ∀ t > 0, Real.log 4 < E t) :
    InPlanClass Measure.count twoCellSet E (ex5AltPlan E) ↔
      (E 0 = 0 ∨ Real.log 4 < E 0 ∨ ∀ t > 0, E 0 + Real.log 4 ≤ E t) := by
  have hlog_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hE_nn : ∀ t ≥ 0, 0 ≤ E t := (isEffortSchedule_iff.mp hE).1
  have hE_mono : MonotoneOn E (Ici 0) := (isEffortSchedule_iff.mp hE).2.1
  constructor
  · intro hin
    rcases (hE_nn 0 le_rfl).eq_or_lt with h0 | h0_pos
    · exact Or.inl h0.symm
    · rcases lt_or_ge (Real.log 4) (E 0) with hgt | hle
      · exact Or.inr (Or.inl hgt)
      · refine Or.inr (Or.inr fun t ht ↦ ?_)
        have hmono2 := (isSearchPlanOn_iff.mp (inPlanClass_iff.mp hin).1).2 2 (by simp)
          (le_rfl : (0 : ℝ) ≤ 0) ht.le ht.le
        rw [ex5AltPlan_two_of_pos_of_le h0_pos hle, ex5AltPlan_two_of_gt (hE_gt t ht)] at hmono2
        linarith
  · intro hcond
    rw [inPlanClass_iff, isSearchPlanOn_iff]
    refine ⟨⟨fun t ht ↦ ?_, fun x hx t₁ ht₁ t₂ ht₂ hle ↦ ?_⟩, fun t ht ↦ ?_⟩
    · rw [isAllocationOn_count_finset_iff]
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ex5AltPlan_of_notMem (by simpa using hx) t⟩
      rcases mem_twoCellFinset_iff.mp hx with rfl | rfl <;>
        (dsimp [ex5AltPlan]; split_ifs with h0 h1)
      · exact le_rfl
      · exact div_nonneg (hE_nn t ht) (by norm_num)
      · exact div_nonneg (add_nonneg (hE_nn t ht) hlog_pos.le) (by norm_num)
      · exact le_rfl
      · exact div_nonneg (hE_nn t ht) (by norm_num)
      · exact div_nonneg (sub_nonneg.mpr (not_le.mp h1).le) (by norm_num)
    · rcases ht₁.eq_or_lt with rfl | ht₁_pos
      · rcases ht₂.eq_or_lt with rfl | ht₂_pos
        · exact le_rfl
        · have hEt₂ := hE_gt t₂ ht₂_pos
          have hE0_le : E 0 ≤ E t₂ := hE_mono le_rfl ht₂ hle
          rcases (hE_nn 0 le_rfl).eq_or_lt with h0 | h0_pos
          · rw [ex5AltPlan_of_nonpos h0.symm.le]
            rcases mem_twoCellSet_iff.mp hx with rfl | rfl
            · rw [ex5AltPlan_one_of_gt hEt₂]; linarith
            · rw [ex5AltPlan_two_of_gt hEt₂]; linarith
          · rcases lt_or_ge (Real.log 4) (E 0) with h0_gt | h0_le
            · rcases mem_twoCellSet_iff.mp hx with rfl | rfl
              · rw [ex5AltPlan_one_of_gt h0_gt, ex5AltPlan_one_of_gt hEt₂]; linarith
              · rw [ex5AltPlan_two_of_gt h0_gt, ex5AltPlan_two_of_gt hEt₂]; linarith
            · have hjump : E 0 + Real.log 4 ≤ E t₂ := by
                rcases hcond with h0 | h0 | hj
                · linarith
                · linarith
                · exact hj t₂ ht₂_pos
              rcases mem_twoCellSet_iff.mp hx with rfl | rfl
              · rw [ex5AltPlan_one_of_pos_of_le h0_pos h0_le, ex5AltPlan_one_of_gt hEt₂]; linarith
              · rw [ex5AltPlan_two_of_pos_of_le h0_pos h0_le, ex5AltPlan_two_of_gt hEt₂]; linarith
      · have ht₂_pos : 0 < t₂ := ht₁_pos.trans_le hle
        have hE_le : E t₁ ≤ E t₂ := hE_mono ht₁ ht₂ hle
        rcases mem_twoCellSet_iff.mp hx with rfl | rfl
        · rw [ex5AltPlan_one_of_gt (hE_gt t₁ ht₁_pos), ex5AltPlan_one_of_gt (hE_gt t₂ ht₂_pos)]
          linarith
        · rw [ex5AltPlan_two_of_gt (hE_gt t₁ ht₁_pos), ex5AltPlan_two_of_gt (hE_gt t₂ ht₂_pos)]
          linarith
    · rw [effortCost_twoCellSet]
      rcases (hE_nn t ht).eq_or_lt with h0 | hpos
      · simp [← h0]
      · rcases le_or_gt (E t) (Real.log 4) with hle | hgt
        · rw [ex5AltPlan_one_of_pos_of_le hpos hle, ex5AltPlan_two_of_pos_of_le hpos hle]; ring
        · rw [ex5AltPlan_one_of_gt hgt, ex5AltPlan_two_of_gt hgt]; ring

/-- Under `hE : IsEffortSchedule E`, `∀ t > 0, Real.log 4 < E t`, and the initial-consistency
condition `E 0 = 0 ∨ Real.log 4 < E 0`, `ex5AltPlan E` belongs to `InPlanClass Measure.count
twoCellSet E`. -/
theorem ex5AltPlan_inPlanClass {E : ℝ → ℝ} (hE : IsEffortSchedule E)
    (hE_gt : ∀ t > 0, Real.log 4 < E t) (hE0 : E 0 = 0 ∨ Real.log 4 < E 0) :
    InPlanClass Measure.count twoCellSet E (ex5AltPlan E) :=
  (ex5AltPlan_inPlanClass_iff hE hE_gt).mpr (hE0.imp id Or.inl)

/-- Counterexample to unrestricted `Φ(E)`-membership of `ex5AltPlan`: the continuous affine
schedule `E t := Real.log 4 + t` satisfies `IsEffortSchedule E` and `∀ t > 0, Real.log 4 < E t`,
yet `ex5AltPlan E 2 0 > ex5AltPlan E 2 (Real.log 4 / 2)` so
`¬ InPlanClass Measure.count twoCellSet E (ex5AltPlan E)`. -/
theorem ex5AltPlan_not_inPlanClass_linear :
    let E : ℝ → ℝ := fun t ↦ Real.log 4 + t
    Continuous E ∧ IsEffortSchedule E ∧ (∀ t > 0, Real.log 4 < E t) ∧
      ¬ InPlanClass Measure.count twoCellSet E (ex5AltPlan E) := by
  intro E
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hE : IsEffortSchedule E :=
    ⟨fun t ht ↦ by dsimp [E]; linarith, fun t₁ _ t₂ _ hle ↦ by dsimp [E]; linarith,
      fun t ht ↦ by dsimp [E]; linarith⟩
  have hgt : ∀ t > 0, Real.log 4 < E t := fun t ht ↦ by dsimp [E]; linarith
  refine ⟨by dsimp [E]; fun_prop, hE, hgt, fun hin ↦ ?_⟩
  rcases (ex5AltPlan_inPlanClass_iff hE hgt).mp hin with h0 | h0 | hjump
  · dsimp [E] at h0; linarith
  · dsimp [E] at h0; linarith
  · have hhalf := hjump (Real.log 4 / 2) (half_pos hlog)
    dsimp [E] at hhalf; linarith

private lemma ex5_concreteSchedule_isEffortSchedule :
    IsEffortSchedule (fun t : ℝ ↦ Real.log 4 + 1 + t) := by
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  exact ⟨fun t ht ↦ by linarith, fun t₁ _ t₂ _ hle ↦ by linarith, fun t ht ↦ by linarith⟩

/-- Concrete non-vacuity witness: `E t := Real.log 4 + 1 + t` satisfies all hypotheses of
`ex5AltPlan_inPlanClass` and hence `ex5AltPlan E ∈ Φ(E)`. -/
theorem ex5AltPlan_inPlanClass_concrete :
    InPlanClass Measure.count twoCellSet (fun t : ℝ ↦ Real.log 4 + 1 + t)
      (ex5AltPlan (fun t : ℝ ↦ Real.log 4 + 1 + t)) :=
  ex5AltPlan_inPlanClass ex5_concreteSchedule_isEffortSchedule
    (fun t ht ↦ by linarith) (Or.inr (by linarith))

private lemma ex5_waterFilling_eval {E : ℝ → ℝ} {t : ℝ} (hEt : Real.log 4 < E t) :
    waterFillingPlan Measure.count twoCellSet (twoCellDensity (2 / 3)) (expSensor 1) E 1 t =
        (E t + Real.log 2) / 2 ∧
      waterFillingPlan Measure.count twoCellSet (twoCellDensity (2 / 3)) (expSensor 1) E 2 t =
        (E t - Real.log 2) / 2 := by
  have hlog_lt : Real.log 2 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have hp : (2 / 3 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hdiv_eq : ((2 / 3 : ℝ) / (1 - 2 / 3)) = 2 := by norm_num
  have hwf := waterFillingPlan_twoCell_of_half_le_of_lt zero_lt_one hp (by norm_num)
    (by rw [div_one, hdiv_eq]; exact hlog_lt.trans hEt)
  simpa [hdiv_eq] using hwf

/-- Distinctness `ex5AltPlan E ≠ waterFillingPlan ...` under `∀ t > 0, Real.log 4 < E t`. -/
theorem ex5AltPlan_ne_waterFillingPlan {E : ℝ → ℝ} (hE_gt : ∀ t > 0, Real.log 4 < E t) :
    ex5AltPlan E ≠ waterFillingPlan Measure.count twoCellSet (twoCellDensity (2 / 3))
      (expSensor 1) E := by
  intro heq
  have hval := congrFun (congrFun heq 1) 1
  have h1 := hE_gt 1 zero_lt_one
  rw [ex5AltPlan_one_of_gt h1, (ex5_waterFilling_eval h1).1] at hval
  have hlog : Real.log 4 = Real.log 2 := by linarith
  exact (Real.log_lt_log (by norm_num) (by norm_num)).ne hlog.symm

/-- Exact subjective detection probability formulas and strict subjective dominance
`P[ex5AltPlan] < P[φStar]` under `twoCellDensity (2 / 3)` for all `t > 0`. -/
theorem ex5_subjectiveDetectionProb_lt {E : ℝ → ℝ} (hE_gt : ∀ t > 0, Real.log 4 < E t)
    {t : ℝ} (ht : 0 < t) :
    subjectiveDetectionProb Measure.count twoCellSet (twoCellDensity (2 / 3)) (expSensor 1)
        (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity (2 / 3))
          (expSensor 1) E x t) =
      1 - (2 * Real.sqrt 2 / 3) * Real.exp (-E t / 2) ∧
    subjectiveDetectionProb Measure.count twoCellSet (twoCellDensity (2 / 3)) (expSensor 1)
        (fun x ↦ ex5AltPlan E x t) =
      1 - Real.exp (-E t / 2) ∧
    subjectiveDetectionProb Measure.count twoCellSet (twoCellDensity (2 / 3)) (expSensor 1)
        (fun x ↦ ex5AltPlan E x t) <
      subjectiveDetectionProb Measure.count twoCellSet (twoCellDensity (2 / 3)) (expSensor 1)
        (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity (2 / 3))
          (expSensor 1) E x t) := by
  have hEt := hE_gt t ht
  obtain ⟨hw1, hw2⟩ := ex5_waterFilling_eval hEt
  have hPstar : subjectiveDetectionProb Measure.count twoCellSet (twoCellDensity (2 / 3))
      (expSensor 1) (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity (2 / 3))
        (expSensor 1) E x t) = 1 - (2 * Real.sqrt 2 / 3) * Real.exp (-E t / 2) := by
    rw [subjectiveDetectionProb_twoCellSet, hw1, hw2, twoCellDensity_one, twoCellDensity_two,
      expSensor_apply, expSensor_apply]
    have h1 : Real.exp (-1 * ((E t + Real.log 2) / 2)) =
        Real.exp (-E t / 2) * Real.exp (-(Real.log 2 / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-1 * ((E t - Real.log 2) / 2)) =
        Real.exp (-E t / 2) * Real.exp (Real.log 2 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hs2 : Real.exp (Real.log 2 / 2) = Real.sqrt 2 := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
    have hs2_inv : Real.exp (-(Real.log 2 / 2)) = (Real.sqrt 2)⁻¹ := by
      rw [Real.exp_neg, hs2]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [h1, h2, hs2, hs2_inv]
    calc (1 - Real.exp (-E t / 2) * (Real.sqrt 2)⁻¹) * (2 / 3) +
          (1 - Real.exp (-E t / 2) * Real.sqrt 2) * (1 - 2 / 3)
        = 1 - Real.exp (-E t / 2) * (2 / 3 * (Real.sqrt 2)⁻¹ + 1 / 3 * Real.sqrt 2) := by ring
      _ = 1 - (2 * Real.sqrt 2 / 3) * Real.exp (-E t / 2) := by
          have hid : 2 / 3 * (Real.sqrt 2)⁻¹ + 1 / 3 * Real.sqrt 2 = 2 * Real.sqrt 2 / 3 := by
            field_simp [hne]; linarith [hsq]
          rw [hid]; ring
  have hPalt : subjectiveDetectionProb Measure.count twoCellSet (twoCellDensity (2 / 3))
      (expSensor 1) (fun x ↦ ex5AltPlan E x t) = 1 - Real.exp (-E t / 2) := by
    rw [subjectiveDetectionProb_twoCellSet, ex5AltPlan_one_of_gt hEt, ex5AltPlan_two_of_gt hEt,
      twoCellDensity_one, twoCellDensity_two, expSensor_apply, expSensor_apply]
    have h1 : Real.exp (-1 * ((E t + Real.log 4) / 2)) =
        Real.exp (-E t / 2) * Real.exp (-(Real.log 4 / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-1 * ((E t - Real.log 4) / 2)) =
        Real.exp (-E t / 2) * Real.exp (Real.log 4 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hs4 : Real.exp (Real.log 4 / 2) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      rw [show 2 * Real.log 2 / 2 = Real.log 2 by ring, Real.exp_log (by norm_num)]
    have hs4_inv : Real.exp (-(Real.log 4 / 2)) = 1 / 2 := by
      rw [Real.exp_neg, hs4]; norm_num
    rw [h1, h2, hs4, hs4_inv]; ring
  have hsqrt2_lt : 2 * Real.sqrt 2 < 3 := by
    have hsq : (2 * Real.sqrt 2) ^ 2 < 3 ^ 2 := by
      calc (2 * Real.sqrt 2) ^ 2 = 4 * (Real.sqrt 2) ^ 2 := by ring
        _ = 8 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        _ < 9 := by norm_num
        _ = 3 ^ 2 := by norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hlt : 1 - Real.exp (-E t / 2) < 1 - (2 * Real.sqrt 2 / 3) * Real.exp (-E t / 2) := by
    have hexp : 0 < Real.exp (-E t / 2) := Real.exp_pos _
    have hcoeff : 2 * Real.sqrt 2 / 3 < 1 := by linarith
    nlinarith
  exact ⟨hPstar, hPalt, hPalt.symm ▸ hPstar.symm ▸ hlt⟩

/-- Exact true detection probability formulas and strict true-detection dominance
`P#[φStar] < P#[ex5AltPlan]` under `twoCellDensity (2 / 3)` at `x₀ = 1` for all `t > 0`. -/
theorem ex5_trueDetectionProb_lt {E : ℝ → ℝ} (hE_gt : ∀ t > 0, Real.log 4 < E t)
    {t : ℝ} (ht : 0 < t) :
    trueDetectionProb (expSensor 1) 1
        (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity (2 / 3))
          (expSensor 1) E x t) =
      1 - (Real.sqrt 2 / 2) * Real.exp (-E t / 2) ∧
    trueDetectionProb (expSensor 1) 1 (fun x ↦ ex5AltPlan E x t) =
      1 - (1 / 2 : ℝ) * Real.exp (-E t / 2) ∧
    trueDetectionProb (expSensor 1) 1
        (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity (2 / 3))
          (expSensor 1) E x t) <
      trueDetectionProb (expSensor 1) 1 (fun x ↦ ex5AltPlan E x t) := by
  have hEt := hE_gt t ht
  obtain ⟨hw1, _⟩ := ex5_waterFilling_eval hEt
  have hTstar : trueDetectionProb (expSensor 1) 1
      (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity (2 / 3))
        (expSensor 1) E x t) = 1 - (Real.sqrt 2 / 2) * Real.exp (-E t / 2) := by
    rw [trueDetectionProb_apply, hw1, expSensor_apply]
    have h1 : Real.exp (-1 * ((E t + Real.log 2) / 2)) =
        Real.exp (-E t / 2) * Real.exp (-(Real.log 2 / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hs2 : Real.exp (-(Real.log 2 / 2)) = Real.sqrt 2 / 2 := by
      rw [Real.exp_neg, show Real.exp (Real.log 2 / 2) = Real.sqrt 2 by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num)]; congr 1; ring]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hne]
      linarith [hsq]
    rw [h1, hs2]; ring
  have hTalt : trueDetectionProb (expSensor 1) 1 (fun x ↦ ex5AltPlan E x t) =
      1 - (1 / 2 : ℝ) * Real.exp (-E t / 2) := by
    rw [trueDetectionProb_apply, ex5AltPlan_one_of_gt hEt, expSensor_apply]
    have h1 : Real.exp (-1 * ((E t + Real.log 4) / 2)) =
        Real.exp (-E t / 2) * Real.exp (-(Real.log 4 / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hs4 : Real.exp (-(Real.log 4 / 2)) = 1 / 2 := by
      rw [Real.exp_neg, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      rw [show 2 * Real.log 2 / 2 = Real.log 2 by ring, Real.exp_log (by norm_num)]
      norm_num
    rw [h1, hs4]; ring
  have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hlt : 1 - (Real.sqrt 2 / 2) * Real.exp (-E t / 2) <
      1 - (1 / 2 : ℝ) * Real.exp (-E t / 2) := by
    have hexp : 0 < Real.exp (-E t / 2) := Real.exp_pos _
    nlinarith
  exact ⟨hTstar, hTalt, hTstar.symm ▸ hTalt.symm ▸ hlt⟩

/-- For any cumulative effort schedule `E` with `∀ t > 0, Real.log 4 < E t` and finite water-filling
true mean detection time, `ex5AltPlan E` also has finite true mean detection time and achieves a
strictly smaller true mean detection time than Stone's water-filling plan. -/
theorem ex5_trueMeanTime_lt {E : ℝ → ℝ} (hE : IsEffortSchedule E)
    (hE_gt : ∀ t > 0, Real.log 4 < E t)
    (hfin : trueMeanTime (expSensor 1) 1
      (waterFillingPlan Measure.count twoCellSet (twoCellDensity (2 / 3)) (expSensor 1) E) ≠ ⊤) :
    trueMeanTime (expSensor 1) 1 (ex5AltPlan E) ≠ ⊤ ∧
      trueMeanTime (expSensor 1) 1 (ex5AltPlan E) <
        trueMeanTime (expSensor 1) 1
          (waterFillingPlan Measure.count twoCellSet (twoCellDensity (2 / 3)) (expSensor 1) E) := by
  let φStar := waterFillingPlan Measure.count twoCellSet (twoCellDensity (2 / 3)) (expSensor 1) E
  have h_ae_pos : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), 0 < t := by
    rw [ae_restrict_iff' measurableSet_Ici]
    filter_upwards [ae_iff.mpr (show volume {t : ℝ | ¬ t ≠ 0} = 0 by simp)] with t ht0 ht_ge
    exact lt_of_le_of_ne ht_ge (Ne.symm ht0)
  have hE_meas := aemeasurable_restrict_Ici_of_isEffortSchedule hE
  have hmeas_exp : AEMeasurable (fun t ↦ Real.exp (-E t / 2)) (volume.restrict (Ici (0 : ℝ))) :=
    (Real.measurable_exp.comp (measurable_id.neg.div_const 2)).comp_aemeasurable hE_meas
  have hmeas_alt : AEMeasurable
      (fun t ↦ trueDetectionProb (expSensor 1) 1 (fun x ↦ ex5AltPlan E x t))
      (volume.restrict (Ici (0 : ℝ))) :=
    (aemeasurable_const.sub (hmeas_exp.const_mul (1 / 2 : ℝ))).congr
      (h_ae_pos.mono fun t ht ↦ ((ex5_trueDetectionProb_lt hE_gt ht).2.1).symm)
  have hmeas_wf : AEMeasurable (fun t ↦ trueDetectionProb (expSensor 1) 1 (fun x ↦ φStar x t))
      (volume.restrict (Ici (0 : ℝ))) :=
    (aemeasurable_const.sub (hmeas_exp.const_mul (Real.sqrt 2 / 2))).congr
      (h_ae_pos.mono fun t ht ↦ ((ex5_trueDetectionProb_lt hE_gt ht).1).symm)
  have hlt := trueMeanTime_lt_trueMeanTime
    (fun t ht ↦ by
      rw [(ex5_trueDetectionProb_lt hE_gt ht).2.1]
      linarith [Real.exp_pos (-E t / 2)])
    (fun t ht ↦ (ex5_trueDetectionProb_lt hE_gt ht).2.2) hmeas_alt hmeas_wf hfin
  exact ⟨ne_top_of_lt hlt, hlt⟩

/-- Concrete non-vacuity witness: on the affine schedule `E t := Real.log 4 + 1 + t`, both true mean
detection times are finite and `trueMeanTime ... (ex5AltPlan E) < trueMeanTime ... φStar`. -/
theorem ex5_trueMeanTime_lt_concrete :
    let E : ℝ → ℝ := fun t ↦ Real.log 4 + 1 + t
    trueMeanTime (expSensor 1) 1
        (waterFillingPlan Measure.count twoCellSet (twoCellDensity (2 / 3)) (expSensor 1) E) ≠ ⊤ ∧
      trueMeanTime (expSensor 1) 1 (ex5AltPlan E) ≠ ⊤ ∧
      trueMeanTime (expSensor 1) 1 (ex5AltPlan E) <
        trueMeanTime (expSensor 1) 1
          (waterFillingPlan Measure.count twoCellSet (twoCellDensity (2 / 3)) (expSensor 1) E) := by
  intro E
  have hE_gt : ∀ t > 0, Real.log 4 < E t := fun t ht ↦ by dsimp [E]; linarith
  have h_ae_pos : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), 0 < t := by
    rw [ae_restrict_iff' measurableSet_Ici]
    filter_upwards [ae_iff.mpr (show volume {t : ℝ | ¬ t ≠ 0} = 0 by simp)] with t ht0 ht_ge
    exact lt_of_le_of_ne ht_ge (Ne.symm ht0)
  have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-E t / 2)) (Ici (0 : ℝ)) volume := by
    have hfun : (fun t : ℝ ↦ Real.exp (-E t / 2)) =
        fun t ↦ Real.exp (-(Real.log 4 + 1) / 2) * Real.exp ((-1 / 2 : ℝ) * t) := by
      ext t; dsimp [E]; rw [← Real.exp_add]; congr 1; ring
    rw [hfun]
    have hIci : IntegrableOn (fun t : ℝ ↦ Real.exp ((-1 / 2 : ℝ) * t)) (Ici (0 : ℝ)) volume := by
      rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
      exact integrableOn_exp_mul_Ioi (by norm_num) 0
    exact hIci.const_mul _
  have hfin_wf : trueMeanTime (expSensor 1) 1
      (waterFillingPlan Measure.count twoCellSet (twoCellDensity (2 / 3)) (expSensor 1) E) ≠ ⊤ := by
    have hae : (fun t ↦ ENNReal.ofReal (1 - trueDetectionProb (expSensor 1) 1
        (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity (2 / 3)) (expSensor 1)
          E x t))) =ᵐ[volume.restrict (Ici (0 : ℝ))]
        fun t ↦ ENNReal.ofReal ((Real.sqrt 2 / 2) * Real.exp (-E t / 2)) :=
      h_ae_pos.mono fun t ht ↦ by
        dsimp only; congr 1; rw [(ex5_trueDetectionProb_lt hE_gt ht).1]; ring
    rw [trueMeanTime_def, lintegral_congr_ae hae,
      ← ofReal_integral_eq_lintegral_ofReal (hint_exp.const_mul (Real.sqrt 2 / 2))
        (Eventually.of_forall fun _ ↦ by positivity)]
    exact ENNReal.ofReal_ne_top
  obtain ⟨hfin_alt, hlt⟩ := ex5_trueMeanTime_lt ex5_concreteSchedule_isEffortSchedule hE_gt hfin_wf
  exact ⟨hfin_wf, hfin_alt, hlt⟩

end Example5

/-! ### Section 3.3, Example 6: Continuous bivariate Gaussian suboptimality -/

section Example6

/-- Alternative continuous planar quadratic-cap search plan extended by `0` for `t < 0`. -/
noncomputable def ex6AltPlan (x : Plane) (t : ℝ) : ℝ :=
  if 0 ≤ t then max (Real.sqrt (t / Real.pi) - ‖x‖ ^ 2 / 2) 0 else 0

/-- Definitional unfolding of `ex6AltPlan`. -/
theorem ex6AltPlan_def (x : Plane) (t : ℝ) :
    ex6AltPlan x t = if 0 ≤ t then max (Real.sqrt (t / Real.pi) - ‖x‖ ^ 2 / 2) 0 else 0 := rfl

@[simp, grind =]
lemma ex6AltPlan_of_nonneg {t : ℝ} (ht : 0 ≤ t) (x : Plane) :
    ex6AltPlan x t = max (Real.sqrt (t / Real.pi) - ‖x‖ ^ 2 / 2) 0 := by
  simp [ex6AltPlan, ht]

/-- Membership `InPlanClass volume Set.univ (fun t ↦ t) ex6AltPlan`. -/
theorem ex6AltPlan_inPlanClass :
    InPlanClass volume (univ : Set Plane) (fun t : ℝ ↦ t) ex6AltPlan := by
  rw [inPlanClass_iff, isSearchPlanOn_iff]
  refine ⟨⟨fun t ht ↦ ?_, fun x _ t₁ ht₁ t₂ ht₂ hle ↦ ?_⟩, fun t ht ↦ ?_⟩
  · have hfun : (fun x : Plane ↦ ex6AltPlan x t) =
        fun x : Plane ↦ max (Real.sqrt (t / Real.pi) - (1 / 2 : ℝ) * ‖x‖ ^ 2) 0 := by
      ext x; rw [ex6AltPlan_of_nonneg ht x]; ring_nf
    rw [hfun]
    exact isAllocationOn_quadraticCap _ (by norm_num)
  · rw [ex6AltPlan_of_nonneg ht₁ x, ex6AltPlan_of_nonneg ht₂ x]
    have hsqrt : Real.sqrt (t₁ / Real.pi) ≤ Real.sqrt (t₂ / Real.pi) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hle Real.pi_pos.le)
    exact max_le_max (by linarith) le_rfl
  · have hfun : (fun x : Plane ↦ ex6AltPlan x t) =
        fun x : Plane ↦ max (Real.sqrt (t / Real.pi) - (1 / 2 : ℝ) * ‖x‖ ^ 2) 0 := by
      ext x; rw [ex6AltPlan_of_nonneg ht x]; ring_nf
    rw [hfun, effortCost_quadraticCap (Real.sqrt_nonneg _) (by norm_num),
      Real.sq_sqrt (div_nonneg ht Real.pi_pos.le)]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]

/-- Explicit closed form for the water-filling plan and its subjective and true detection
probabilities under `planarGaussian 2` and `E t = t`. -/
theorem ex6_waterFilling_formulas {t : ℝ} (ht : 0 ≤ t) :
    (∀ x : Plane,
      waterFillingPlan volume univ (planarGaussian 2) (expSensor 1) (fun s : ℝ ↦ s) x t =
        max (Real.sqrt (t / (4 * Real.pi)) - ‖x‖ ^ 2 / 8) 0) ∧
    subjectiveDetectionProb volume univ (planarGaussian 2) (expSensor 1)
        (fun x ↦ waterFillingPlan volume univ (planarGaussian 2) (expSensor 1)
          (fun s : ℝ ↦ s) x t) =
      1 - (1 + Real.sqrt (t / (4 * Real.pi))) * Real.exp (-Real.sqrt (t / (4 * Real.pi))) ∧
    trueDetectionProb (expSensor 1) (0 : Plane)
        (fun x ↦ waterFillingPlan volume univ (planarGaussian 2) (expSensor 1)
          (fun s : ℝ ↦ s) x t) =
      1 - Real.exp (-Real.sqrt (t / (4 * Real.pi))) := by
  have hpi4 : Real.pi * (2 : ℝ) ^ 2 = 4 * Real.pi := by ring
  have hwf : ∀ x : Plane,
      waterFillingPlan volume univ (planarGaussian 2) (expSensor 1) (fun s : ℝ ↦ s) x t =
        max (Real.sqrt (t / (4 * Real.pi)) - ‖x‖ ^ 2 / 8) 0 := fun x ↦ by
    rw [waterFillingPlan_planarGaussian (by norm_num) ht x, hpi4]
    norm_num
  have hsubj := subjectiveDetectionProb_waterFillingPlan_planarGaussian (by norm_num : (0 : ℝ) < 2)
    (E := fun s : ℝ ↦ s) ht
  have htrue := trueDetectionProb_waterFillingPlan_planarGaussian (by norm_num : (0 : ℝ) < 2)
    (E := fun s : ℝ ↦ s) ht
  rw [hpi4] at hsubj htrue
  exact ⟨hwf, hsubj, htrue⟩

/-- Closed-form subjective detection probability of `ex6AltPlan` and strict subjective dominance
`P[ex6AltPlan] < P[φStar]` under `planarGaussian 2` for all `t > 0`. -/
theorem ex6_subjectiveDetectionProb_lt {t : ℝ} (ht : 0 < t) :
    subjectiveDetectionProb volume univ (planarGaussian 2) (expSensor 1)
        (fun x ↦ ex6AltPlan x t) =
      1 - (4 / 3 : ℝ) * Real.exp (-Real.sqrt (t / Real.pi) / 4) +
        (1 / 3 : ℝ) * Real.exp (-Real.sqrt (t / Real.pi)) ∧
    subjectiveDetectionProb volume univ (planarGaussian 2) (expSensor 1)
        (fun x ↦ ex6AltPlan x t) <
      subjectiveDetectionProb volume univ (planarGaussian 2) (expSensor 1)
        (fun x ↦ waterFillingPlan volume univ (planarGaussian 2) (expSensor 1)
          (fun s : ℝ ↦ s) x t) := by
  have hfun : (fun x : Plane ↦ ex6AltPlan x t) =
      fun x : Plane ↦ max (Real.sqrt (t / Real.pi) - (1 / 2 : ℝ) * ‖x‖ ^ 2) 0 := by
    ext x; rw [ex6AltPlan_of_nonneg ht.le x]; ring_nf
  have hPalt : subjectiveDetectionProb volume univ (planarGaussian 2) (expSensor 1)
      (fun x ↦ ex6AltPlan x t) =
      1 - (4 / 3 : ℝ) * Real.exp (-Real.sqrt (t / Real.pi) / 4) +
        (1 / 3 : ℝ) * Real.exp (-Real.sqrt (t / Real.pi)) := by
    rw [hfun, subjectiveDetectionProb_quadraticCap_planarGaussian (by norm_num) (Real.sqrt_nonneg _)
      (by norm_num) (by norm_num)]
    have hcoeff1 : 2 * (2 : ℝ) ^ 2 * (1 / 2) / (2 * 2 ^ 2 * (1 / 2) - 1) = 4 / 3 := by norm_num
    have hcoeff2 : 1 / (2 * (2 : ℝ) ^ 2 * (1 / 2) - 1) = 1 / 3 := by norm_num
    have hexp : -Real.sqrt (t / Real.pi) / (2 * (2 : ℝ) ^ 2 * (1 / 2)) =
        -Real.sqrt (t / Real.pi) / 4 := by ring
    rw [hcoeff1, hcoeff2, hexp]
  have hπ := isTargetDensityOn_planarGaussian (by norm_num : (0 : ℝ) < 2)
  have hd := isRegularDetectionOn_expSensor (univ : Set Plane) zero_lt_one
  have hd_meas := aestronglyMeasurable_detection_mul_of_homogeneous hπ
    (isHomogeneousDetectionOn_expSensor (univ : Set Plane) 1)
  have halloc : IsAllocationOn volume (univ : Set Plane) (fun x ↦ ex6AltPlan x t) :=
    (inPlanClass_iff.mp ex6AltPlan_inPlanClass).1.1 t ht.le
  have hcost : effortCost volume (univ : Set Plane) (fun x ↦ ex6AltPlan x t) ≤ t :=
    ((inPlanClass_iff.mp ex6AltPlan_inPlanClass).2 t ht.le).le
  have hne_ae : ¬ ((fun x : Plane ↦ ex6AltPlan x t) =ᵐ[volume.restrict univ]
      fun x ↦ waterFillingPlan volume univ (planarGaussian 2) (expSensor 1)
        (fun s : ℝ ↦ s) x t) := by
    intro hae
    have hcont_alt : Continuous (fun x : Plane ↦ ex6AltPlan x t) := by
      have h : (fun x : Plane ↦ ex6AltPlan x t) =
          fun x : Plane ↦ max (Real.sqrt (t / Real.pi) - ‖x‖ ^ 2 / 2) 0 := by
        ext x; exact ex6AltPlan_of_nonneg ht.le x
      rw [h]; fun_prop
    have hcont_wf : Continuous (fun x : Plane ↦
        waterFillingPlan volume univ (planarGaussian 2) (expSensor 1) (fun s : ℝ ↦ s) x t) := by
      have h : (fun x : Plane ↦
          waterFillingPlan volume univ (planarGaussian 2) (expSensor 1) (fun s : ℝ ↦ s) x t) =
          fun x : Plane ↦ max (Real.sqrt (t / (4 * Real.pi)) - ‖x‖ ^ 2 / 8) 0 := by
        ext x; exact (ex6_waterFilling_formulas ht.le).1 x
      rw [h]; fun_prop
    rw [Measure.restrict_univ] at hae
    have heq_all : (fun x : Plane ↦ ex6AltPlan x t) =
        fun x : Plane ↦
          waterFillingPlan volume univ (planarGaussian 2) (expSensor 1) (fun s : ℝ ↦ s) x t :=
      Continuous.ae_eq_iff_eq volume hcont_alt hcont_wf |>.mp hae
    have h0 := congrFun heq_all 0
    rw [ex6AltPlan_of_nonneg ht.le 0, (ex6_waterFilling_formulas ht.le).1 0] at h0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_zero] at h0
    have ha_pos : 0 < Real.sqrt (t / Real.pi) := Real.sqrt_pos.mpr (div_pos ht Real.pi_pos)
    have hb_pos : 0 < Real.sqrt (t / (4 * Real.pi)) :=
      Real.sqrt_pos.mpr (div_pos ht (by positivity))
    rw [max_eq_left ha_pos.le, max_eq_left hb_pos.le] at h0
    have hlt_sqrt : Real.sqrt (t / (4 * Real.pi)) < Real.sqrt (t / Real.pi) :=
      Real.sqrt_lt_sqrt (by positivity) (by
        rw [div_lt_div_iff₀ (by positivity) Real.pi_pos]; nlinarith [Real.pi_pos])
    exact hlt_sqrt.ne' h0
  exact ⟨hPalt, subjectiveDetectionProb_lt_waterFillingPlan hπ hd hd_meas ht.le halloc hcost hne_ae⟩

/-- Closed-form true detection probability of `ex6AltPlan` and strict true-detection dominance
`P#[φStar] < P#[ex6AltPlan]` at `x₀ = 0` for all `t > 0`. -/
theorem ex6_trueDetectionProb_lt {t : ℝ} (ht : 0 < t) :
    trueDetectionProb (expSensor 1) (0 : Plane) (fun x ↦ ex6AltPlan x t) =
      1 - Real.exp (-Real.sqrt (t / Real.pi)) ∧
    trueDetectionProb (expSensor 1) (0 : Plane)
        (fun x ↦ waterFillingPlan volume univ (planarGaussian 2) (expSensor 1)
          (fun s : ℝ ↦ s) x t) <
      trueDetectionProb (expSensor 1) (0 : Plane) (fun x ↦ ex6AltPlan x t) := by
  have ha_pos : 0 < Real.sqrt (t / Real.pi) := Real.sqrt_pos.mpr (div_pos ht Real.pi_pos)
  have hTalt : trueDetectionProb (expSensor 1) (0 : Plane) (fun x ↦ ex6AltPlan x t) =
      1 - Real.exp (-Real.sqrt (t / Real.pi)) := by
    rw [trueDetectionProb_apply, ex6AltPlan_of_nonneg ht.le 0, expSensor_apply]
    simp [Real.sqrt_nonneg]
  have hTstar := (ex6_waterFilling_formulas ht.le).2.2
  have hlt_sqrt : Real.sqrt (t / (4 * Real.pi)) < Real.sqrt (t / Real.pi) :=
    Real.sqrt_lt_sqrt (by positivity) (by
      rw [div_lt_div_iff₀ (by positivity) Real.pi_pos]; nlinarith [Real.pi_pos])
  have hexp_lt : Real.exp (-Real.sqrt (t / Real.pi)) <
      Real.exp (-Real.sqrt (t / (4 * Real.pi))) := Real.exp_lt_exp.mpr (by linarith)
  exact ⟨hTalt, by linarith⟩

private lemma integrableOn_exp_neg_sqrt_div {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-Real.sqrt (t / c))) (Ici (0 : ℝ)) volume := by
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (-Real.sqrt (t / c))) := by fun_prop
  rw [(Icc_union_Ioi_eq_Ici zero_le_one).symm, integrableOn_union]
  refine ⟨hcont.continuousOn.integrableOn_compact isCompact_Icc, ?_⟩
  have hdom : IntegrableOn (fun t : ℝ ↦ (256 * c ^ 2) * t ^ (-2 : ℝ)) (Ioi (1 : ℝ)) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
  have ht_pos : 0 < t := zero_lt_one.trans ht
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  let u : ℝ := Real.sqrt (t / c) / 4
  have hu_pos : 0 < u := div_pos (Real.sqrt_pos.mpr (div_pos ht_pos hc)) (by norm_num)
  have hu_pow : u ^ 4 ≤ (Real.exp u) ^ 4 :=
    pow_le_pow_left₀ hu_pos.le (by linarith [Real.add_one_le_exp u]) 4
  have hexp4 : (Real.exp u) ^ 4 = Real.exp (Real.sqrt (t / c)) := by
    rw [← Real.exp_nat_mul]; congr 1; dsimp [u]; ring
  have hu4 : u ^ 4 = t ^ 2 / (256 * c ^ 2) := by
    dsimp [u]
    rw [div_pow, show (Real.sqrt (t / c)) ^ 4 = ((Real.sqrt (t / c)) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (div_nonneg ht_pos.le hc.le)]
    ring
  have hprod_le : (t ^ 2 / (256 * c ^ 2)) * Real.exp (-Real.sqrt (t / c)) ≤ 1 := by
    calc (t ^ 2 / (256 * c ^ 2)) * Real.exp (-Real.sqrt (t / c))
        ≤ Real.exp (Real.sqrt (t / c)) * Real.exp (-Real.sqrt (t / c)) :=
          mul_le_mul_of_nonneg_right (hu4 ▸ hexp4 ▸ hu_pow) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hrpow : (256 * c ^ 2) * t ^ (-2 : ℝ) = (256 * c ^ 2) / t ^ 2 := by
    rw [Real.rpow_neg ht_pos.le, Real.rpow_two, div_eq_mul_inv]
  rw [hrpow, le_div_iff₀ (sq_pos_of_pos ht_pos)]
  have hc_pos : 0 < 256 * c ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hprod_le hc_pos.le
  field_simp [hc_pos.ne'] at hmul ⊢
  linarith

/-- Finiteness of the true mean detection time of Stone's water-filling plan under
`planarGaussian 2` and `E t = t` at `x₀ = 0`. -/
theorem ex6_trueMeanTime_waterFillingPlan_ne_top :
    trueMeanTime (expSensor 1) (0 : Plane)
      (waterFillingPlan volume univ (planarGaussian 2) (expSensor 1) (fun s : ℝ ↦ s)) ≠ ⊤ := by
  have hc : 0 < 4 * Real.pi := by positivity
  have hcongr : ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (1 - trueDetectionProb (expSensor 1)
        (0 : Plane) (fun x ↦ waterFillingPlan volume univ (planarGaussian 2) (expSensor 1)
          (fun s : ℝ ↦ s) x t)) =
      ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-Real.sqrt (t / (4 * Real.pi)))) :=
    setLIntegral_congr_fun measurableSet_Ici fun t ht ↦ by
      congr 1; rw [(ex6_waterFilling_formulas ht).2.2]; ring
  rw [trueMeanTime_def, hcongr, ← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_exp_neg_sqrt_div hc) (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
  exact ENNReal.ofReal_ne_top

/-- Strict true mean-time improvement `trueMeanTime ... ex6AltPlan < trueMeanTime ... φStar` under
`planarGaussian 2` and `E t = t` at `x₀ = 0`. -/
theorem ex6_trueMeanTime_lt :
    trueMeanTime (expSensor 1) (0 : Plane) ex6AltPlan <
      trueMeanTime (expSensor 1) (0 : Plane)
        (waterFillingPlan volume univ (planarGaussian 2) (expSensor 1) (fun s : ℝ ↦ s)) := by
  have h_ae_pos : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), 0 < t := by
    rw [ae_restrict_iff' measurableSet_Ici]
    filter_upwards [ae_iff.mpr (show volume {t : ℝ | ¬ t ≠ 0} = 0 by simp)] with t ht0 ht_ge
    exact lt_of_le_of_ne ht_ge (Ne.symm ht0)
  have hmeas_alt : AEMeasurable
      (fun t ↦ trueDetectionProb (expSensor 1) (0 : Plane) (fun x ↦ ex6AltPlan x t))
      (volume.restrict (Ici (0 : ℝ))) :=
    (by fun_prop : Continuous fun t : ℝ ↦
      1 - Real.exp (-Real.sqrt (t / Real.pi))).aemeasurable.congr
      (h_ae_pos.mono fun t ht ↦ ((ex6_trueDetectionProb_lt ht).1).symm)
  have hmeas_wf : AEMeasurable
      (fun t ↦ trueDetectionProb (expSensor 1) (0 : Plane)
        (fun x ↦ waterFillingPlan volume univ (planarGaussian 2) (expSensor 1)
          (fun s : ℝ ↦ s) x t))
      (volume.restrict (Ici (0 : ℝ))) :=
    (by fun_prop : Continuous fun t : ℝ ↦
      1 - Real.exp (-Real.sqrt (t / (4 * Real.pi)))).aemeasurable.congr
      (h_ae_pos.mono fun t ht ↦ ((ex6_waterFilling_formulas ht.le).2.2).symm)
  exact trueMeanTime_lt_trueMeanTime
    (fun t ht ↦ by
      rw [(ex6_trueDetectionProb_lt ht).1]
      linarith [Real.exp_pos (-Real.sqrt (t / Real.pi))])
    (fun t ht ↦ (ex6_trueDetectionProb_lt ht).2)
    hmeas_alt hmeas_wf ex6_trueMeanTime_waterFillingPlan_ne_top

/-- Finiteness of the true mean detection time of `ex6AltPlan` at `x₀ = 0`. -/
theorem ex6_trueMeanTime_altPlan_ne_top :
    trueMeanTime (expSensor 1) (0 : Plane) ex6AltPlan ≠ ⊤ :=
  ne_top_of_lt ex6_trueMeanTime_lt

end Example6

end Papers.arxiv_2601_00350
