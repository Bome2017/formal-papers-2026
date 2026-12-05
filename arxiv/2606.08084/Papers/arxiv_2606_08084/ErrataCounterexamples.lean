module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selim Gatti, "Assessing model calibration
   with boosting trees", arXiv:2606.08084v2, https://arxiv.org/abs/2606.08084. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2606_08084.Defs
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Integration

/-!
# Formalization Notes: Counterexamples and Sharp Repairs

Formal counterexamples and sharp repaired theorems for two statements in Selim Gatti,
*Assessing model calibration with boosting trees* (`arXiv:2606.08084v2`, 2026):

1. **Test-statistic sign dependence under constant test functions** (`rem theory cal`,
   `Manuscript.tex:650-653`): scaling residuals by a nonzero constant `c` multiplies `testStat`
   (`T_n^{\mathrm{sc}}`) by `sign c`, so `T_n^{\mathrm{sc}}` flips sign for `c < 0`, while
   `|T_n^{\mathrm{sc}}|` is invariant for all `c ≠ 0`.
2. **Insufficiency of `IndepFun v X P` for unweighted calibration** (`sec considered models`,
   `Manuscript.tex:885`): independence of exposure `v` and covariates `X` does not recover
   `IsCalibrated` or `IsAutoCalibrated` from `IsExposureCalibrated` and
   `IsExposureAutoCalibrated`, because `v` may remain correlated with `Y`.

## Main declarations

* `Papers.arxiv_2606_08084.testStat_const_mul_counterexample`
* `Papers.arxiv_2606_08084.prop_theory_cal_const_sign_witness`
* `Papers.arxiv_2606_08084.testStat_const_mul_of_pos`,
  `Papers.arxiv_2606_08084.testStat_const_mul_of_neg`,
  `Papers.arxiv_2606_08084.abs_testStat_const_mul`
* `Papers.arxiv_2606_08084.indep_exposure_not_implies_unweighted_calibration`
* `Papers.arxiv_2606_08084.isExposureCalibrated_iff_isCalibrated_of_ae_one`,
  `Papers.arxiv_2606_08084.isExposureAutoCalibrated_iff_isAutoCalibrated_of_ae_one`
* `Papers.arxiv_2606_08084.isExposureCalibrated_iff_isCalibrated_of_indepFun`,
  `Papers.arxiv_2606_08084.isExposureAutoCalibrated_iff_isAutoCalibrated_of_indepFun`
* `Papers.arxiv_2606_08084.isExposureCalibrated_iff_isCalibrated_of_condExp_mul`,
  `Papers.arxiv_2606_08084.isExposureAutoCalibrated_iff_isAutoCalibrated_of_condExp_mul`
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2606_08084

/-! ### Note 1: Constant test-function sign dependence (`rem theory cal`) -/

section TestStatSignDependence

/-- Scaling `Z` by a positive constant `c` leaves `testStat` unchanged. -/
theorem testStat_const_mul_of_pos {c : ℝ} (hc : 0 < c) (R : ℕ → ℝ) (n : ℕ) :
    testStat (fun i ↦ c * R i) n = testStat R n := by
  rw [testStat_apply, testStat_apply, sampleMean_const_mul, besselSampleVar_const_mul,
    mul_div_assoc (c ^ 2), Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le,
    mul_div_mul_left _ _ hc.ne']

/-- Scaling `Z` by a negative constant `c` negates `testStat`. -/
theorem testStat_const_mul_of_neg {c : ℝ} (hc : c < 0) (R : ℕ → ℝ) (n : ℕ) :
    testStat (fun i ↦ c * R i) n = -testStat R n := by
  rw [testStat_apply, testStat_apply, sampleMean_const_mul, besselSampleVar_const_mul,
    mul_div_assoc (c ^ 2), Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, abs_of_neg hc,
    neg_mul, div_neg, mul_div_mul_left _ _ hc.ne]

/-- For every nonzero constant `c`, the absolute value `|testStat|` is invariant under scaling
residuals by `c`, so a two-sided rejection rule `|T_n^{\mathrm{sc}}| > z` is invariant. -/
theorem abs_testStat_const_mul {c : ℝ} (hc : c ≠ 0) (R : ℕ → ℝ) (n : ℕ) :
    |testStat (fun i ↦ c * R i) n| = |testStat R n| := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · rw [testStat_const_mul_of_neg hneg, abs_neg]
  · rw [testStat_const_mul_of_pos hpos]

/-- Deterministic counterexample to `rem theory cal` (`Manuscript.tex:650-653`): for
`R = [0, 2, ...]` and `n = 2`, `T_n^{\mathrm{sc}}` (`testStat`) takes value `1` under `c = 1` and
`-1` under `c = -1`. -/
theorem testStat_const_mul_counterexample :
    let R : ℕ → ℝ := fun i ↦ if i = 0 then 0 else 2
    testStat (fun i ↦ (1 : ℝ) * R i) 2 = 1 ∧
      testStat (fun i ↦ (-1 : ℝ) * R i) 2 = -1 ∧
      testStat (fun i ↦ (1 : ℝ) * R i) 2 ≠ testStat (fun i ↦ (-1 : ℝ) * R i) 2 := by
  intro R
  have h1 : testStat R 2 = 1 := by
    have hm : sampleMean R 2 = 1 := by
      rw [sampleMean_apply, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num [R]
    have hv : besselSampleVar R 2 = 2 := by
      rw [besselSampleVar_apply, Finset.sum_range_succ, Finset.sum_range_one, hm]
      norm_num [R]
    rw [testStat_apply, hm, hv]
    norm_num
  have hpos : testStat (fun i ↦ (1 : ℝ) * R i) 2 = 1 := by
    rw [testStat_const_mul_of_pos one_pos, h1]
  have hneg : testStat (fun i ↦ (-1 : ℝ) * R i) 2 = -1 := by
    rw [testStat_const_mul_of_neg (by norm_num), h1]
  refine ⟨hpos, hneg, ?_⟩
  rw [hpos, hneg]
  norm_num

private noncomputable def bernoulliHalf : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

private noncomputable def bernoulliThird : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 3, by norm_num, by norm_num⟩

private instance : IsProbabilityMeasure bernoulliHalf := by
  dsimp [bernoulliHalf]
  infer_instance

private instance : IsProbabilityMeasure bernoulliThird := by
  dsimp [bernoulliThird]
  infer_instance

private lemma bernoulliHalf_pos (b : Bool) : 0 < bernoulliHalf {b} := by
  cases b
  · rw [bernoulliHalf, bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _)
      (by decide) rfl, ENNReal.coe_pos]
    change (0 : ℝ) < 1 - 1 / 2
    norm_num
  · rw [bernoulliHalf, bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _)
      rfl (by decide), ENNReal.coe_pos]
    change (0 : ℝ) < 1 / 2
    norm_num

private lemma bernoulliThird_pos (b : Bool) : 0 < bernoulliThird {b} := by
  cases b
  · rw [bernoulliThird, bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _)
      (by decide) rfl, ENNReal.coe_pos]
    change (0 : ℝ) < 1 - 1 / 3
    norm_num
  · rw [bernoulliThird, bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _)
      rfl (by decide), ENNReal.coe_pos]
    change (0 : ℝ) < 1 / 3
    norm_num

/-- Full probabilistic witness for constant test-function sign dependence in `rem theory cal`
(`Manuscript.tex:650-653`): on an i.i.d. finite product probability space satisfying all hypotheses
of Proposition 3.1 (including strong calibration and `0 < Var(Z_i) < ∞`), `T_n^{\mathrm{sc}}`
(`testStat`) at `n = 2` differs between constant test functions `c = 1` and `c = -1` on an event
of strictly positive probability. -/
theorem prop_theory_cal_const_sign_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Fin 2 → Ω → Bool) (Y : Fin 2 → Ω → ℝ) (μhat : Bool → ℝ),
      Measurable μhat ∧
      (∀ i, Measurable (X i) ∧ Measurable (Y i)) ∧
      iIndepFun (fun i ω ↦ (Y i ω, X i ω)) P ∧
      (∀ i, IdentDistrib (fun ω ↦ (Y i ω, X i ω)) (fun ω ↦ (Y 0 ω, X 0 ω)) P P) ∧
      IsCalibrated P (X 0) (Y 0) μhat ∧
      (∀ (c : ℝ), c ≠ 0 →
        let Z : ℕ → Ω → ℝ := fun i ω ↦
          if h : i < 2 then (Y ⟨i, h⟩ ω - μhat (X ⟨i, h⟩ ω)) * c else 0
        0 < Var[Z 0; P] ∧ eVar[Z 0; P] < ∞) ∧
      0 < P {ω |
        testStat (fun i ↦
            if h : i < 2 then (Y ⟨i, h⟩ ω - μhat (X ⟨i, h⟩ ω)) * (1 : ℝ) else 0) 2 ≠
          testStat (fun i ↦
            if h : i < 2 then (Y ⟨i, h⟩ ω - μhat (X ⟨i, h⟩ ω)) * (-1 : ℝ) else 0) 2} := by
  let μ₀ : Measure (Bool × Bool) := bernoulliHalf.prod bernoulliThird
  let P : Measure (Fin 2 → Bool × Bool) := Measure.pi (fun _ : Fin 2 ↦ μ₀)
  let X : Fin 2 → (Fin 2 → Bool × Bool) → Bool := fun i ω ↦ (ω i).1
  let Y : Fin 2 → (Fin 2 → Bool × Bool) → ℝ := fun i ω ↦ if (ω i).2 then 3 else 0
  let μhat : Bool → ℝ := fun _ ↦ 1
  have hmp (i : Fin 2) : MeasurePreserving (Function.eval i) P μ₀ :=
    measurePreserving_eval (fun _ : Fin 2 ↦ μ₀) i
  have hmap_int : ∀ (f : Bool × Bool → ℝ),
      ∫ ω, f (Function.eval 0 ω) ∂P = ∫ x, f x ∂(bernoulliHalf.prod bernoulliThird) := by
    intro f
    have him := integral_map (φ := Function.eval 0) (f := f) (μ := P)
      (measurable_pi_apply 0).aemeasurable Measurable.of_discrete.aestronglyMeasurable
    rw [← him, (hmp 0).map_eq]
  refine ⟨Fin 2 → Bool × Bool, inferInstance, P, inferInstance, X, Y, μhat,
    measurable_const, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨measurable_fst.comp (measurable_pi_apply i), Measurable.of_discrete⟩
  · have hpi := iIndepFun_pi (μ := fun _ : Fin 2 ↦ μ₀)
      (X := fun (_ : Fin 2) (p : Bool × Bool) ↦ ((if p.2 then (3 : ℝ) else 0), p.1))
      (fun _ ↦ Measurable.of_discrete.aemeasurable)
    simpa [P, X, Y] using hpi
  · intro i
    have hid : IdentDistrib (Function.eval i) (Function.eval 0) P P :=
      (hmp i).hasLaw.identDistrib (hmp 0).hasLaw
    simpa [Function.comp_def, X, Y] using
      hid.comp (Measurable.of_discrete :
        Measurable (fun p : Bool × Bool ↦ ((if p.2 then (3 : ℝ) else 0), p.1)))
  · have hmX : Measurable (X 0) := measurable_fst.comp (measurable_pi_apply 0)
    refine isCalibrated_iff.mpr ⟨inferInstance, hmX, Integrable.of_finite, measurable_const, ?_⟩
    classical
    refine ae_eq_condExp_of_forall_setIntegral_eq hmX.comap_le
      (Integrable.of_finite : Integrable (Y 0) P)
      (fun _ _ _ ↦ (integrable_const (1 : ℝ)).integrableOn) ?_
      stronglyMeasurable_const.aestronglyMeasurable
    intro s hs _
    rcases hs with ⟨t, _, rfl⟩
    have hsmeas : MeasurableSet ((X 0) ⁻¹' t) := hmX MeasurableSet.of_discrete
    have hind1 : ((X 0) ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) =
        fun ω ↦ (fun x : Bool × Bool ↦ if x.1 ∈ t then (1 : ℝ) else 0) (Function.eval 0 ω) := by
      ext ω; by_cases hω : (ω 0).1 ∈ t <;> simp [X, hω]
    have hindY : ((X 0) ⁻¹' t).indicator (Y 0) =
        fun ω ↦ (fun x : Bool × Bool ↦ if x.1 ∈ t then (if x.2 then (3 : ℝ) else 0) else 0)
          (Function.eval 0 ω) := by
      ext ω; by_cases hω : (ω 0).1 ∈ t <;> simp [X, Y, hω]
    rw [← integral_indicator hsmeas, ← integral_indicator hsmeas, hind1, hindY,
      hmap_int, hmap_int,
      integral_prod _ Integrable.of_finite, integral_prod _ Integrable.of_finite]
    simp only [integral_bernoulliMeasure, bernoulliHalf, bernoulliThird, smul_eq_mul]
    by_cases ht : true ∈ t <;> by_cases hf : false ∈ t <;> simp [ht, hf]
  · intro c hc
    dsimp only
    let g : Bool × Bool → ℝ := fun x ↦ ((if x.2 then (3 : ℝ) else 0) - 1) * c
    have hZeq : (fun ω ↦ if h : 0 < 2 then
        (Y ⟨0, h⟩ ω - μhat (X ⟨0, h⟩ ω)) * c else 0) = g ∘ (Function.eval 0) := by
      ext ω; simp [g, Y, μhat]
    have hZmem : MemLp (fun ω ↦ if h : 0 < 2 then
        (Y ⟨0, h⟩ ω - μhat (X ⟨0, h⟩ ω)) * c else 0) 2 P := by
      refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable (2 * |c|)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [Nat.ofNat_pos, ↓reduceDIte, Real.norm_eq_abs, abs_mul]
      have hbd : |Y ⟨0, by omega⟩ ω - μhat (X ⟨0, by omega⟩ ω)| ≤ 2 := by
        dsimp only [Y, μhat]; split_ifs <;> norm_num
      exact mul_le_mul_of_nonneg_right hbd (abs_nonneg c)
    have hE1 : ∫ ω, g (Function.eval 0 ω) ∂P = 0 := by
      rw [hmap_int, integral_prod _ Integrable.of_finite]
      simp only [integral_bernoulliMeasure, bernoulliHalf, bernoulliThird, smul_eq_mul, g,
        ↓reduceIte, Bool.false_eq_true]
      ring
    have hE2 : ∫ ω, (g (Function.eval 0 ω)) ^ 2 ∂P = 2 * c ^ 2 := by
      change ∫ ω, (fun x : Bool × Bool ↦ (g x) ^ 2) (Function.eval 0 ω) ∂P = 2 * c ^ 2
      rw [hmap_int (fun x : Bool × Bool ↦ (g x) ^ 2), integral_prod _ Integrable.of_finite]
      simp only [integral_bernoulliMeasure, bernoulliHalf, bernoulliThird, smul_eq_mul, g,
        ↓reduceIte, Bool.false_eq_true]
      ring
    have hVar : Var[fun ω ↦ if h : 0 < 2 then
        (Y ⟨0, h⟩ ω - μhat (X ⟨0, h⟩ ω)) * c else 0; P] = 2 * c ^ 2 := by
      rw [variance_eq_sub hZmem, hZeq, Pi.pow_def]
      change (∫ ω, (g (Function.eval 0 ω)) ^ 2 ∂P) - (∫ ω, g (Function.eval 0 ω) ∂P) ^ 2 = _
      rw [hE1, hE2]; ring
    refine ⟨?_, evariance_lt_top hZmem⟩
    rw [hVar]; positivity
  · let ω₀ : Fin 2 → Bool × Bool := ![(true, true), (true, false)]
    have hmem :
        testStat (fun i ↦
            if h : i < 2 then (Y ⟨i, h⟩ ω₀ - μhat (X ⟨i, h⟩ ω₀)) * (1 : ℝ) else 0) 2 ≠
          testStat (fun i ↦
            if h : i < 2 then (Y ⟨i, h⟩ ω₀ - μhat (X ⟨i, h⟩ ω₀)) * (-1 : ℝ) else 0) 2 := by
      let R₀ : ℕ → ℝ := fun i ↦ if h : i < 2 then Y ⟨i, h⟩ ω₀ - μhat (X ⟨i, h⟩ ω₀) else 0
      have hR0 : R₀ 0 = 2 := by norm_num [R₀, Y, μhat, ω₀]
      have hR1 : R₀ 1 = -1 := by norm_num [R₀, Y, μhat, ω₀]
      have hm : sampleMean R₀ 2 = 1 / 2 := by
        rw [sampleMean_apply, Finset.sum_range_succ, Finset.sum_range_one, hR0, hR1]; norm_num
      have hv : besselSampleVar R₀ 2 = 9 / 2 := by
        rw [besselSampleVar_apply, Finset.sum_range_succ, Finset.sum_range_one, hR0, hR1, hm]
        norm_num
      have hT : testStat R₀ 2 = 1 / 3 := by
        rw [testStat_apply, hm, hv,
          show (9 / 2 / ((2 : ℕ) : ℝ)) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        norm_num
      have hseq1 :
          (fun i ↦ if h : i < 2 then (Y ⟨i, h⟩ ω₀ - μhat (X ⟨i, h⟩ ω₀)) * (1 : ℝ) else 0) =
            fun i ↦ (1 : ℝ) * R₀ i := by ext i; dsimp only [R₀]; split_ifs <;> ring
      have hseq2 :
          (fun i ↦ if h : i < 2 then (Y ⟨i, h⟩ ω₀ - μhat (X ⟨i, h⟩ ω₀)) * (-1 : ℝ) else 0) =
            fun i ↦ (-1 : ℝ) * R₀ i := by ext i; dsimp only [R₀]; split_ifs <;> ring
      rw [hseq1, hseq2, testStat_const_mul_of_pos one_pos,
        testStat_const_mul_of_neg (by norm_num), hT]
      norm_num
    have hsing : ({ω₀} : Set (Fin 2 → Bool × Bool)) = Set.univ.pi (fun i ↦ {ω₀ i}) := by
      ext ω; simp [funext_iff]
    have hμ₀_ne : ∀ p : Bool × Bool, μ₀ {p} ≠ 0 := by
      intro p
      have hs : ({p} : Set (Bool × Bool)) = {p.1} ×ˢ {p.2} := by ext q; simp [Prod.ext_iff]
      change (bernoulliHalf.prod bernoulliThird) {p} ≠ 0
      rw [hs, Measure.prod_prod]
      exact ne_of_gt (ENNReal.mul_pos (ne_of_gt (bernoulliHalf_pos _))
        (ne_of_gt (bernoulliThird_pos _)))
    have hmeas0 : 0 < P {ω₀} := by
      rw [hsing, Measure.pi_pi, Fin.prod_univ_two]
      exact ENNReal.mul_pos (hμ₀_ne _) (hμ₀_ne _)
    exact lt_of_lt_of_le hmeas0 (measure_mono (Set.singleton_subset_iff.mpr hmem))

end TestStatSignDependence

/-! ### Note 2: Exposure-weighted vs unweighted calibration (`sec considered models`) -/

section ExposureCalibration

/-- Counterexample to `sec considered models` (`Manuscript.tex:885`): even under all §2.1 and
§4.1–4.2 standing assumptions (`0 < v ≤ 1`, `0 < Var[v]`, non-degenerate `X`, integrable claim
frequency ratio `Y = N / v ≥ 0`, `μhat > 0`), `IndepFun v X P`, `IsExposureCalibrated`, and
`IsExposureAutoCalibrated`, `μhat` can fail both unweighted strong calibration and unweighted
auto-calibration because `v` correlates with `Y`. -/
theorem indep_exposure_not_implies_unweighted_calibration :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Bool) (Y v : Ω → ℝ) (μhat : Bool → ℝ),
      (∀ ω, 0 < v ω ∧ v ω ≤ 1) ∧
      Measurable X ∧ Measurable Y ∧ Measurable v ∧
      Integrable Y P ∧
      (0 < P {ω | X ω = true} ∧ 0 < P {ω | X ω = false}) ∧
      0 < Var[v; P] ∧
      (∃ N : Ω → ℕ, Measurable N ∧ ∀ ω, Y ω = (N ω : ℝ) / v ω) ∧
      (∀ ω, 0 ≤ Y ω) ∧
      (∀ x, 0 < μhat x) ∧
      IndepFun v X P ∧
      IsExposureCalibrated P X Y v μhat ∧
      IsExposureAutoCalibrated P X Y v μhat ∧
      ¬ IsCalibrated P X Y μhat ∧
      ¬ IsAutoCalibrated P X Y μhat := by
  let P : Measure (Bool × Bool) := bernoulliHalf.prod bernoulliHalf
  let X : Bool × Bool → Bool := Prod.fst
  let Y : Bool × Bool → ℝ := fun ω ↦ if ω.2 then 1 else 0
  let v : Bool × Bool → ℝ := fun ω ↦ if ω.2 then 1 else 1 / 2
  let μhat : Bool → ℝ := fun _ ↦ 2 / 3
  have hindXv : IndepFun X v P :=
    indepFun_prod (μ := bernoulliHalf) (ν := bernoulliHalf) (X := (id : Bool → Bool))
      (Y := fun b : Bool ↦ if b then (1 : ℝ) else 1 / 2) measurable_id Measurable.of_discrete
  have hv_int_Y : ∫ ω, v ω * Y ω ∂P = 1 / 2 := by
    change ∫ ω, v ω * Y ω ∂(bernoulliHalf.prod bernoulliHalf) = 1 / 2
    rw [integral_prod _ Integrable.of_finite]
    simp only [integral_bernoulliMeasure, bernoulliHalf, smul_eq_mul, v, Y]
    norm_num
  have hv_int_mu : ∫ ω, v ω * μhat (X ω) ∂P = 1 / 2 := by
    change ∫ ω, v ω * μhat (X ω) ∂(bernoulliHalf.prod bernoulliHalf) = 1 / 2
    rw [integral_prod _ Integrable.of_finite]
    simp only [integral_bernoulliMeasure, bernoulliHalf, smul_eq_mul, v, μhat]
    norm_num
  have hY_int : ∫ ω, Y ω ∂P = 1 / 2 := by
    change ∫ ω, Y ω ∂(bernoulliHalf.prod bernoulliHalf) = 1 / 2
    rw [integral_prod _ Integrable.of_finite]
    simp only [integral_bernoulliMeasure, bernoulliHalf, smul_eq_mul, Y]
    norm_num
  have hmu_int : ∫ ω, μhat (X ω) ∂P = 2 / 3 := by simp [μhat]
  have hX_pos : ∀ b : Bool, 0 < P {ω | X ω = b} := by
    intro b
    have hset : {ω : Bool × Bool | X ω = b} = {b} ×ˢ Set.univ := by ext ω; simp [X]
    change 0 < (bernoulliHalf.prod bernoulliHalf) {ω | X ω = b}
    rw [hset, Measure.prod_prod, measure_univ, mul_one]
    exact bernoulliHalf_pos b
  have hv_mem : MemLp v 2 P := by
    refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [v]
    rw [Real.norm_eq_abs]
    split_ifs <;> norm_num
  have hv_int1 : ∫ ω, v ω ∂P = 3 / 4 := by
    change ∫ ω, v ω ∂(bernoulliHalf.prod bernoulliHalf) = 3 / 4
    rw [integral_prod _ Integrable.of_finite]
    simp only [integral_bernoulliMeasure, bernoulliHalf, smul_eq_mul, v]
    norm_num
  have hv_int2 : ∫ ω, v ω ^ 2 ∂P = 5 / 8 := by
    change ∫ ω, v ω ^ 2 ∂(bernoulliHalf.prod bernoulliHalf) = 5 / 8
    rw [integral_prod _ Integrable.of_finite]
    simp only [integral_bernoulliMeasure, bernoulliHalf, smul_eq_mul, v]
    norm_num
  have hv_var : 0 < Var[v; P] := by
    rw [variance_eq_sub hv_mem]
    change 0 < (∫ ω, v ω ^ 2 ∂P) - (∫ ω, v ω ∂P) ^ 2
    rw [hv_int1, hv_int2]
    norm_num
  refine ⟨Bool × Bool, inferInstance, P, inferInstance, X, Y, v, μhat, ?_, measurable_fst,
    Measurable.of_discrete, Measurable.of_discrete, Integrable.of_finite,
    ⟨hX_pos true, hX_pos false⟩, hv_var, ?_, ?_, ?_, hindXv.symm, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_, _ | _⟩ <;> norm_num [v]
  · refine ⟨fun ω ↦ if ω.2 then 1 else 0, Measurable.of_discrete, fun ω ↦ ?_⟩
    dsimp only [Y, v]
    cases ω.2 <;> norm_num
  · intro ω
    dsimp only [Y]
    split_ifs <;> norm_num
  · intro _
    dsimp only [μhat]
    norm_num
  · refine isExposureCalibrated_iff.mpr
      ⟨inferInstance, measurable_fst, Integrable.of_finite, Integrable.of_finite,
        measurable_const, ?_⟩
    have hind_snd : Indep (MeasurableSpace.comap (Prod.snd : Bool × Bool → Bool) inferInstance)
        (MeasurableSpace.comap X inferInstance) P :=
      (IndepFun_iff_Indep _ _ _).mp
        (indepFun_prod (μ := bernoulliHalf) (ν := bernoulliHalf) (X := (id : Bool → Bool))
          (Y := (id : Bool → Bool)) measurable_id measurable_id).symm
    have hsm_mu : StronglyMeasurable[MeasurableSpace.comap
        (Prod.snd : Bool × Bool → Bool) inferInstance] (fun ω ↦ v ω * μhat (X ω)) :=
      (Measurable.of_discrete (f := fun b : Bool ↦
        (if b then (1 : ℝ) else 1 / 2) * (2 / 3))).comp
        (measurable_iff_comap_le.mpr le_rfl) |>.stronglyMeasurable
    have hsm_Y : StronglyMeasurable[MeasurableSpace.comap
        (Prod.snd : Bool × Bool → Bool) inferInstance] (fun ω ↦ v ω * Y ω) :=
      (Measurable.of_discrete (f := fun b : Bool ↦
        (if b then (1 : ℝ) else 1 / 2) * (if b then 1 else 0))).comp
        (measurable_iff_comap_le.mpr le_rfl) |>.stronglyMeasurable
    have h1 := condExp_indep_eq measurable_snd.comap_le measurable_fst.comap_le hsm_mu hind_snd
    have h2 := condExp_indep_eq measurable_snd.comap_le measurable_fst.comap_le hsm_Y hind_snd
    filter_upwards [h1, h2] with ω hω1 hω2
    rw [hω1, hω2, hv_int_mu, hv_int_Y]
  · refine isExposureAutoCalibrated_iff.mpr
      ⟨inferInstance, measurable_fst, Integrable.of_finite, Integrable.of_finite,
        measurable_const, ?_⟩
    have hcomp : (μhat ∘ X) = fun _ : Bool × Bool ↦ (2 / 3 : ℝ) := rfl
    rw [hcomp, MeasurableSpace.comap_const (2 / 3 : ℝ), condExp_bot, condExp_bot,
      hv_int_mu, hv_int_Y]
  · intro hcal
    have heq := integral_congr_ae hcal.ae_eq_condExp
    rw [integral_condExp measurable_fst.comap_le, hY_int, hmu_int] at heq
    norm_num at heq
  · intro hacal
    have heq := integral_congr_ae hacal.ae_eq_condExp
    rw [integral_condExp (hacal.measurable.comp measurable_fst).comap_le, hY_int, hmu_int] at heq
    norm_num at heq

private lemma condExp_ae_one_iff
    {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ)
    {Y v g : Ω → ℝ} (hg_sm : StronglyMeasurable[m] g) (hg_int : Integrable g P)
    (hv : v =ᵐ[P] 1) :
    P[fun ω ↦ v ω * g ω | m] =ᵐ[P] P[fun ω ↦ v ω * Y ω | m] ↔ g =ᵐ[P] P[Y | m] := by
  have hvY : (fun ω ↦ v ω * Y ω) =ᵐ[P] Y := by
    filter_upwards [hv] with ω hω; simp [hω]
  have hvg : (fun ω ↦ v ω * g ω) =ᵐ[P] g := by
    filter_upwards [hv] with ω hω; simp [hω]
  have hce : P[g | m] = g := condExp_of_stronglyMeasurable hm hg_sm hg_int
  constructor
  · intro heq
    have h1 := (condExp_congr_ae hvg).symm.trans (heq.trans (condExp_congr_ae hvY))
    rwa [hce] at h1
  · intro heq
    have h2 : P[g | m] =ᵐ[P] P[fun ω ↦ v ω * Y ω | m] := by
      rw [hce]
      exact heq.trans (condExp_congr_ae hvY).symm
    exact (condExp_congr_ae hvg).trans h2

/-- If `v = 1` `P`-almost surely (and `μhat ∘ X` is integrable), exposure-weighted calibration
is equivalent to unweighted calibration. -/
theorem isExposureCalibrated_iff_isCalibrated_of_ae_one
    {Ω 𝓧 : Type*} [mΩ : MeasurableSpace Ω] [m𝓧 : MeasurableSpace 𝓧]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝓧} {Y v : Ω → ℝ} {μhat : 𝓧 → ℝ}
    (hX : Measurable X) (hμhat : Integrable (fun ω ↦ μhat (X ω)) P)
    (hv : v =ᵐ[P] 1) :
    IsExposureCalibrated P X Y v μhat ↔ IsCalibrated P X Y μhat := by
  have hvY : (fun ω ↦ v ω * Y ω) =ᵐ[P] Y := by
    filter_upwards [hv] with ω hω; simp [hω]
  have hvμ : (fun ω ↦ v ω * μhat (X ω)) =ᵐ[P] fun ω ↦ μhat (X ω) := by
    filter_upwards [hv] with ω hω; simp [hω]
  have hIntY : Integrable (fun ω ↦ v ω * Y ω) P ↔ Integrable Y P := integrable_congr hvY
  have hIntμ : Integrable (fun ω ↦ v ω * μhat (X ω)) P := (integrable_congr hvμ).mpr hμhat
  have hfin : IsFiniteMeasure P := inferInstance
  simp only [isExposureCalibrated_iff, isCalibrated_iff, hfin, hX, hIntμ, hIntY, true_and]
  refine and_congr_right fun _ ↦ and_congr_right fun hμ ↦ ?_
  have hsm : StronglyMeasurable[m𝓧.comap X] (fun ω ↦ μhat (X ω)) :=
    (hμ.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  exact condExp_ae_one_iff hX.comap_le hsm hμhat hv

/-- If `v = 1` `P`-almost surely (and `μhat ∘ X` is integrable), exposure-weighted
auto-calibration is equivalent to unweighted auto-calibration. -/
theorem isExposureAutoCalibrated_iff_isAutoCalibrated_of_ae_one
    {Ω 𝓧 : Type*} [mΩ : MeasurableSpace Ω] [m𝓧 : MeasurableSpace 𝓧]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝓧} {Y v : Ω → ℝ} {μhat : 𝓧 → ℝ}
    (hX : Measurable X) (hμhat : Integrable (fun ω ↦ μhat (X ω)) P)
    (hv : v =ᵐ[P] 1) :
    IsExposureAutoCalibrated P X Y v μhat ↔ IsAutoCalibrated P X Y μhat := by
  have hvY : (fun ω ↦ v ω * Y ω) =ᵐ[P] Y := by
    filter_upwards [hv] with ω hω; simp [hω]
  have hvμ : (fun ω ↦ v ω * μhat (X ω)) =ᵐ[P] fun ω ↦ μhat (X ω) := by
    filter_upwards [hv] with ω hω; simp [hω]
  have hIntY : Integrable (fun ω ↦ v ω * Y ω) P ↔ Integrable Y P := integrable_congr hvY
  have hIntμ : Integrable (fun ω ↦ v ω * μhat (X ω)) P := (integrable_congr hvμ).mpr hμhat
  have hfin : IsFiniteMeasure P := inferInstance
  simp only [isExposureAutoCalibrated_iff, isAutoCalibrated_iff,
    hfin, hX, hIntμ, hIntY, true_and]
  refine and_congr_right fun _ ↦ and_congr_right fun hμ ↦ ?_
  have hsm : StronglyMeasurable[MeasurableSpace.comap (μhat ∘ X) inferInstance]
      (fun ω ↦ μhat (X ω)) :=
    (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
  exact condExp_ae_one_iff (hμ.comp hX).comap_le hsm hμhat hv

private lemma condExp_mul_eq_integral_mul_condExp_of_indepFun
    {Ω 𝓧 : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [m𝓧 : MeasurableSpace 𝓧]
    {P : Measure Ω} [IsFiniteMeasure P] {v g : Ω → ℝ} {X : Ω → 𝓧}
    (hm : m ≤ m𝓧.comap X) (hX : Measurable X)
    (hv : Integrable v P) (hg : Integrable g P)
    (hind : IndepFun v (fun ω ↦ (g ω, X ω)) P) :
    P[fun ω ↦ v ω * g ω | m] =ᵐ[P] fun ω ↦ (∫ ω', v ω' ∂P) * P[g | m] ω := by
  have hmΩ : m ≤ mΩ := hm.trans hX.comap_le
  have hindg : IndepFun v g P :=
    hind.comp₀ hv.aemeasurable (hg.aemeasurable.prodMk hX.aemeasurable)
      aemeasurable_id measurable_fst.aemeasurable
  have hvg_int : Integrable (fun ω ↦ v ω * g ω) P := hindg.integrable_mul hv hg
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmΩ hvg_int
    (fun _ _ _ ↦ (integrable_condExp.const_mul _).integrableOn) ?_
    (stronglyMeasurable_condExp.const_mul _).aestronglyMeasurable).symm
  intro s hs _
  rcases hm _ hs with ⟨t, ht, hts⟩
  have hsΩ : MeasurableSet s := hmΩ _ hs
  rw [integral_const_mul, setIntegral_condExp hmΩ hg hs, ← integral_indicator hsΩ,
    ← integral_indicator hsΩ]
  have hind_mul : s.indicator (fun ω ↦ v ω * g ω) = fun ω ↦ v ω * s.indicator g ω := by
    ext ω; by_cases hω : ω ∈ s <;> simp [hω]
  rw [hind_mul]
  let ψ : ℝ × 𝓧 → ℝ := (Set.univ ×ˢ t).indicator Prod.fst
  have hψ : Measurable ψ := measurable_fst.indicator (MeasurableSet.univ.prod ht)
  have hψcomp : ψ ∘ (fun ω ↦ (g ω, X ω)) = s.indicator g := by
    ext ω
    have hmem : X ω ∈ t ↔ ω ∈ s := by rw [← Set.mem_preimage, hts]
    by_cases hω : ω ∈ s
    · simp [ψ, hω, hmem.mpr hω]
    · simp [ψ, hω, mt hmem.mp hω]
  have hind_s : IndepFun v (s.indicator g) P := by
    have h1 := hind.comp₀ hv.aemeasurable (hg.aemeasurable.prodMk hX.aemeasurable)
      aemeasurable_id hψ.aemeasurable
    simpa [hψcomp] using h1
  exact (hind_s.integral_fun_mul_eq_mul_integral hv.aestronglyMeasurable
    (hg.indicator hsΩ).aestronglyMeasurable).symm

private lemma condExp_indepFun_iff
    {Ω 𝓧 : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [m𝓧 : MeasurableSpace 𝓧]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝓧} {Y v : Ω → ℝ} {μhat : 𝓧 → ℝ}
    (hm : m ≤ m𝓧.comap X) (hX : Measurable X) (hμ : Measurable μhat)
    (hv : Integrable v P) (hv_ne : ∫ ω, v ω ∂P ≠ 0)
    (hY : Integrable Y P) (hμhat : Integrable (fun ω ↦ μhat (X ω)) P)
    (hind : IndepFun v (fun ω ↦ (Y ω, X ω)) P)
    (hsm : StronglyMeasurable[m] (fun ω ↦ μhat (X ω))) :
    P[fun ω ↦ v ω * μhat (X ω) | m] =ᵐ[P] P[fun ω ↦ v ω * Y ω | m] ↔
      (fun ω ↦ μhat (X ω)) =ᵐ[P] P[Y | m] := by
  have hmΩ : m ≤ mΩ := hm.trans hX.comap_le
  have hY_eq := condExp_mul_eq_integral_mul_condExp_of_indepFun hm hX hv hY hind
  have hind_mu : IndepFun v (fun ω ↦ (μhat (X ω), X ω)) P := by
    have hmap : Measurable (fun p : ℝ × 𝓧 ↦ (μhat p.2, p.2)) :=
      (hμ.comp measurable_snd).prodMk measurable_snd
    exact hind.comp₀ hv.aemeasurable (hY.aemeasurable.prodMk hX.aemeasurable)
      aemeasurable_id hmap.aemeasurable
  have h1 := condExp_mul_eq_integral_mul_condExp_of_indepFun hm hX hv hμhat hind_mu
  have hce : P[fun ω ↦ μhat (X ω) | m] = fun ω ↦ μhat (X ω) :=
    condExp_of_stronglyMeasurable hmΩ hsm hμhat
  have hmu_eq : P[fun ω ↦ v ω * μhat (X ω) | m] =ᵐ[P]
      fun ω ↦ (∫ ω', v ω' ∂P) * μhat (X ω) := by
    filter_upwards [h1] with ω hω; simpa [hce] using hω
  constructor
  · intro heq
    filter_upwards [hmu_eq, heq, hY_eq] with ω ha hb hc
    exact mul_left_cancel₀ hv_ne (ha.symm.trans (hb.trans hc))
  · intro heq
    filter_upwards [hmu_eq, heq, hY_eq] with ω ha hb hc
    exact ha.trans ((congrArg ((∫ ω', v ω' ∂P) * ·) hb).trans hc.symm)

/-- If exposure `v` is jointly independent of `(Y, X)` and `∫ v ≠ 0`, then exposure-weighted
calibration is equivalent to unweighted calibration. -/
theorem isExposureCalibrated_iff_isCalibrated_of_indepFun
    {Ω 𝓧 : Type*} [mΩ : MeasurableSpace Ω] [m𝓧 : MeasurableSpace 𝓧]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝓧} {Y v : Ω → ℝ} {μhat : 𝓧 → ℝ}
    (hX : Measurable X) (hv : Integrable v P) (hv_ne : ∫ ω, v ω ∂P ≠ 0)
    (hY : Integrable Y P) (hμhat : Integrable (fun ω ↦ μhat (X ω)) P)
    (hind : IndepFun v (fun ω ↦ (Y ω, X ω)) P) :
    IsExposureCalibrated P X Y v μhat ↔ IsCalibrated P X Y μhat := by
  have hindY : IndepFun v Y P :=
    hind.comp₀ hv.aemeasurable (hY.aemeasurable.prodMk hX.aemeasurable)
      aemeasurable_id measurable_fst.aemeasurable
  have hvY : Integrable (fun ω ↦ v ω * Y ω) P := hindY.integrable_mul hv hY
  have hvμ_of_meas (hμ : Measurable μhat) : Integrable (fun ω ↦ v ω * μhat (X ω)) P :=
    (hind.comp₀ hv.aemeasurable (hY.aemeasurable.prodMk hX.aemeasurable)
      aemeasurable_id (hμ.comp measurable_snd).aemeasurable).integrable_mul hv hμhat
  have hfin : IsFiniteMeasure P := inferInstance
  simp only [isExposureCalibrated_iff, isCalibrated_iff, hfin, hX, hvY, hY, true_and]
  constructor
  · rintro ⟨_, hμ, heq⟩
    have hsm : StronglyMeasurable[m𝓧.comap X] (fun ω ↦ μhat (X ω)) :=
      (hμ.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
    exact ⟨hμ, (condExp_indepFun_iff le_rfl hX hμ hv hv_ne hY hμhat hind hsm).mp heq⟩
  · rintro ⟨hμ, heq⟩
    have hsm : StronglyMeasurable[m𝓧.comap X] (fun ω ↦ μhat (X ω)) :=
      (hμ.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
    exact ⟨hvμ_of_meas hμ, hμ,
      (condExp_indepFun_iff le_rfl hX hμ hv hv_ne hY hμhat hind hsm).mpr heq⟩

/-- If exposure `v` is jointly independent of `(Y, X)` and `∫ v ≠ 0`, then exposure-weighted
auto-calibration is equivalent to unweighted auto-calibration. -/
theorem isExposureAutoCalibrated_iff_isAutoCalibrated_of_indepFun
    {Ω 𝓧 : Type*} [mΩ : MeasurableSpace Ω] [m𝓧 : MeasurableSpace 𝓧]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝓧} {Y v : Ω → ℝ} {μhat : 𝓧 → ℝ}
    (hX : Measurable X) (hv : Integrable v P) (hv_ne : ∫ ω, v ω ∂P ≠ 0)
    (hY : Integrable Y P) (hμhat : Integrable (fun ω ↦ μhat (X ω)) P)
    (hind : IndepFun v (fun ω ↦ (Y ω, X ω)) P) :
    IsExposureAutoCalibrated P X Y v μhat ↔ IsAutoCalibrated P X Y μhat := by
  have hindY : IndepFun v Y P :=
    hind.comp₀ hv.aemeasurable (hY.aemeasurable.prodMk hX.aemeasurable)
      aemeasurable_id measurable_fst.aemeasurable
  have hvY : Integrable (fun ω ↦ v ω * Y ω) P := hindY.integrable_mul hv hY
  have hvμ_of_meas (hμ : Measurable μhat) : Integrable (fun ω ↦ v ω * μhat (X ω)) P :=
    (hind.comp₀ hv.aemeasurable (hY.aemeasurable.prodMk hX.aemeasurable)
      aemeasurable_id (hμ.comp measurable_snd).aemeasurable).integrable_mul hv hμhat
  have hfin : IsFiniteMeasure P := inferInstance
  simp only [isExposureAutoCalibrated_iff, isAutoCalibrated_iff, hfin, hX, hvY, hY, true_and]
  constructor
  · rintro ⟨_, hμ, heq⟩
    have hm_le : MeasurableSpace.comap (μhat ∘ X) inferInstance ≤ m𝓧.comap X :=
      (hμ.comp (measurable_iff_comap_le.mpr le_rfl)).comap_le
    have hsm : StronglyMeasurable[MeasurableSpace.comap (μhat ∘ X) inferInstance]
        (fun ω ↦ μhat (X ω)) :=
      (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
    exact ⟨hμ, (condExp_indepFun_iff hm_le hX hμ hv hv_ne hY hμhat hind hsm).mp heq⟩
  · rintro ⟨hμ, heq⟩
    have hm_le : MeasurableSpace.comap (μhat ∘ X) inferInstance ≤ m𝓧.comap X :=
      (hμ.comp (measurable_iff_comap_le.mpr le_rfl)).comap_le
    have hsm : StronglyMeasurable[MeasurableSpace.comap (μhat ∘ X) inferInstance]
        (fun ω ↦ μhat (X ω)) :=
      (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
    exact ⟨hvμ_of_meas hμ, hμ,
      (condExp_indepFun_iff hm_le hX hμ hv hv_ne hY hμhat hind hsm).mpr heq⟩

/-- For strong calibration, conditional factorization `𝔼[v * Y | X] = 𝔼[v | X] * 𝔼[Y | X]`
together with `𝔼[v | X] ≠ 0` `P`-a.s. (for instance under conditional independence of `v` and
`Y` given `X`) makes exposure-weighted calibration equivalent to unweighted calibration. -/
theorem isExposureCalibrated_iff_isCalibrated_of_condExp_mul
    {Ω 𝓧 : Type*} [mΩ : MeasurableSpace Ω] [m𝓧 : MeasurableSpace 𝓧]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝓧} {Y v : Ω → ℝ} {μhat : 𝓧 → ℝ}
    (hX : Measurable X) (hY : Integrable Y P) (hvY : Integrable (fun ω ↦ v ω * Y ω) P)
    (hv : Integrable v P) (hvμ : Integrable (fun ω ↦ v ω * μhat (X ω)) P)
    (hcond : P[fun ω ↦ v ω * Y ω | m𝓧.comap X] =ᵐ[P]
      fun ω ↦ P[v | m𝓧.comap X] ω * P[Y | m𝓧.comap X] ω)
    (hv_ne : ∀ᵐ ω ∂P, P[v | m𝓧.comap X] ω ≠ 0) :
    IsExposureCalibrated P X Y v μhat ↔ IsCalibrated P X Y μhat := by
  have hfin : IsFiniteMeasure P := inferInstance
  simp only [isExposureCalibrated_iff, isCalibrated_iff, hfin, hX, hvY, hvμ, hY, true_and]
  refine and_congr_right fun hμ ↦ ?_
  have hsm : StronglyMeasurable[m𝓧.comap X] (fun ω ↦ μhat (X ω)) :=
    (hμ.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  have hpull := condExp_mul_of_stronglyMeasurable_right hsm hvμ hv
  constructor
  · intro heq
    filter_upwards [hpull, heq, hcond, hv_ne] with ω h1 h2 h3 hne
    exact mul_left_cancel₀ hne (h1.symm.trans (h2.trans h3))
  · intro heq
    filter_upwards [hpull, heq, hcond] with ω h1 h2 h3
    exact h1.trans ((congrArg (P[v | m𝓧.comap X] ω * ·) h2).trans h3.symm)

/-- For auto-calibration, conditional factorization
`𝔼[v * Y | μhat(X)] = 𝔼[v | μhat(X)] * 𝔼[Y | μhat(X)]` together with `𝔼[v | μhat(X)] ≠ 0`
`P`-a.s. (for instance under conditional independence of `v` and `Y` given `μhat(X)`) makes
exposure-weighted auto-calibration equivalent to unweighted auto-calibration. -/
theorem isExposureAutoCalibrated_iff_isAutoCalibrated_of_condExp_mul
    {Ω 𝓧 : Type*} [mΩ : MeasurableSpace Ω] [m𝓧 : MeasurableSpace 𝓧]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝓧} {Y v : Ω → ℝ} {μhat : 𝓧 → ℝ}
    (hX : Measurable X) (hY : Integrable Y P) (hvY : Integrable (fun ω ↦ v ω * Y ω) P)
    (hv : Integrable v P) (hvμ : Integrable (fun ω ↦ v ω * μhat (X ω)) P)
    (hcond : P[fun ω ↦ v ω * Y ω | MeasurableSpace.comap (μhat ∘ X) inferInstance] =ᵐ[P]
      fun ω ↦ P[v | MeasurableSpace.comap (μhat ∘ X) inferInstance] ω *
        P[Y | MeasurableSpace.comap (μhat ∘ X) inferInstance] ω)
    (hv_ne : ∀ᵐ ω ∂P, P[v | MeasurableSpace.comap (μhat ∘ X) inferInstance] ω ≠ 0) :
    IsExposureAutoCalibrated P X Y v μhat ↔ IsAutoCalibrated P X Y μhat := by
  have hfin : IsFiniteMeasure P := inferInstance
  simp only [isExposureAutoCalibrated_iff, isAutoCalibrated_iff,
    hfin, hX, hvY, hvμ, hY, true_and]
  refine and_congr_right fun _ ↦ ?_
  have hsm : StronglyMeasurable[MeasurableSpace.comap (μhat ∘ X) inferInstance]
      (fun ω ↦ μhat (X ω)) :=
    (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
  have hpull := condExp_mul_of_stronglyMeasurable_right hsm hvμ hv
  constructor
  · intro heq
    filter_upwards [hpull, heq, hcond, hv_ne] with ω h1 h2 h3 hne
    exact mul_left_cancel₀ hne (h1.symm.trans (h2.trans h3))
  · intro heq
    filter_upwards [hpull, heq, hcond] with ω h1 h2 h3
    exact h1.trans ((congrArg
      (P[v | MeasurableSpace.comap (μhat ∘ X) inferInstance] ω * ·) h2).trans h3.symm)

end ExposureCalibration

end Papers.arxiv_2606_08084
