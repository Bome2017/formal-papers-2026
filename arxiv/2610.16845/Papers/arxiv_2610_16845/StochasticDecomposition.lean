module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Larsson, "Feature Normalization under
   Finite Training Budgets", arXiv:2610.16845 (v1), https://arxiv.org/abs/2610.16845. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16845.Defs
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Stochastic Feature Moments and Subgroup Risk Decompositions

Probabilistic feature moments, block-sigma measurability, square-integrability, and conditional
subgroup risk decompositions for `arXiv:2610.16845v1` under standard Lean axioms:

1. Conditional test-subgroup laws under `P[|{ω | JTest ω = 1}]`, joint Bernoulli feature moments
   up to fourth order, and vanishing odd common-feature moments.
2. Block-sigma measurability, `MemLp` square-integrability, fresh-step independence
   `indepFun_diagStepIterate_obs`, and exact coordinate decompositions
   `rareSubgroupRisk_eq_coord_moments` and `aggregateRisk_eq_coord_moments`.

## Source correspondence

* `sec:conference-setting` (`main.tex` lines 240–295) and `sec:predictive-proofs` A.1 (lines
  828–840) of `arXiv:2610.16845v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_16845

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal Matrix

/-! ### 1. Bernoulli & Test Feature Moments (`sec:conference-setting`, A.1) -/

section FeatureMoments

private lemma ae_zero_or_one_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {p : unitInterval} (hX : HasLaw X (bernoulliMeasure (1 : ℝ) 0 p) P) :
    ∀ᵐ ω ∂P, X ω = 1 ∨ X ω = 0 := by
  have hs : MeasurableSet ({0, 1} : Set ℝ)ᶜ := ((measurableSet_singleton (1 : ℝ)).insert 0).compl
  have hset : {x : ℝ | ¬(x = 1 ∨ x = 0)} = ({0, 1} : Set ℝ)ᶜ := by ext x; simp [or_comm]
  have h0 : P {ω | ¬(X ω = 1 ∨ X ω = 0)} = 0 := by
    calc
      P {ω | ¬(X ω = 1 ∨ X ω = 0)}
          = bernoulliMeasure (1 : ℝ) 0 p {x | ¬(x = 1 ∨ x = 0)} := hX.measure_eq (hset ▸ hs)
      _ = 0 := by
          rw [hset]
          exact bernoulliMeasure_apply_of_notMem_of_notMem p hs (by simp) (by simp)
  exact ae_iff.mpr h0

private lemma integral_comp_bernoulli {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {p : unitInterval} (hX : HasLaw X (bernoulliMeasure (1 : ℝ) 0 p) P)
    (f : ℝ → ℝ) (hf : Measurable f) :
    ∫ ω, f (X ω) ∂P = (p : ℝ) * f 1 + (1 - (p : ℝ)) * f 0 := by
  have hcomp := hX.integral_comp hf.aestronglyMeasurable
  dsimp [Function.comp_def] at hcomp
  rw [hcomp, integral_bernoulliMeasure]
  simp [smul_eq_mul]

private lemma ae_bound_fin2_fn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {pX pY : unitInterval} (a b : ℝ)
    (hX : HasLaw X (bernoulliMeasure (1 : ℝ) 0 pX) P)
    (hY : HasLaw Y (bernoulliMeasure (1 : ℝ) 0 pY) P) (φ : (Fin 2 → ℝ) → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ω ∂P, ‖φ ![X ω - a, Y ω - b]‖ ≤ C := by
  let C : ℝ :=
    |φ ![1 - a, 1 - b]| + |φ ![1 - a, 0 - b]| + |φ ![0 - a, 1 - b]| + |φ ![0 - a, 0 - b]|
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [ae_zero_or_one_of_hasLaw hX, ae_zero_or_one_of_hasLaw hY] with ω hωX hωY
  rw [Real.norm_eq_abs]
  rcases hωX with h1 | h1 <;> rcases hωY with h2 | h2 <;> simp only [h1, h2] <;>
    dsimp [C] <;> linarith [abs_nonneg (φ ![1 - a, 1 - b]), abs_nonneg (φ ![1 - a, 0 - b]),
      abs_nonneg (φ ![0 - a, 1 - b]), abs_nonneg (φ ![0 - a, 0 - b])]

lemma measurable_centeredFeature {Ω : Type*} [MeasurableSpace Ω] {I J : ℕ → Ω → ℝ}
    (hI : ∀ k, Measurable (I k)) (hJ : ∀ k, Measurable (J k)) (q : ℝ) (k : ℕ) :
    Measurable (centeredFeature q I J k) := by
  rw [measurable_pi_iff]
  intro i
  fin_cases i
  · change Measurable (fun ω ↦ centeredFeature q I J k ω 0)
    rw [show (fun ω ↦ centeredFeature q I J k ω 0) = fun ω ↦ I k ω - 1 / 2 from
      funext (centeredFeature_zero q I J k)]
    exact (hI k).sub_const _
  · change Measurable (fun ω ↦ centeredFeature q I J k ω 1)
    rw [show (fun ω ↦ centeredFeature q I J k ω 1) = fun ω ↦ J k ω - q from
      funext (centeredFeature_one q I J k)]
    exact (hJ k).sub_const _

lemma measurable_centeredTestFeature {Ω : Type*} [MeasurableSpace Ω] {ITest JTest : Ω → ℝ}
    (hI : Measurable ITest) (hJ : Measurable JTest) (q : ℝ) :
    Measurable (centeredTestFeature q ITest JTest) := by
  rw [measurable_pi_iff]
  intro i
  fin_cases i
  · change Measurable (fun ω ↦ centeredTestFeature q ITest JTest ω 0)
    rw [show (fun ω ↦ centeredTestFeature q ITest JTest ω 0) = fun ω ↦ ITest ω - 1 / 2 from
      funext (centeredTestFeature_zero q ITest JTest)]
    exact hI.sub_const _
  · change Measurable (fun ω ↦ centeredTestFeature q ITest JTest ω 1)
    rw [show (fun ω ↦ centeredTestFeature q ITest JTest ω 1) = fun ω ↦ JTest ω - q from
      funext (centeredTestFeature_one q ITest JTest)]
    exact hJ.sub_const _

section WithoutProb
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {I J ε : ℕ → Ω → ℝ} {ITest JTest : Ω → ℝ} {q σSq : ℝ}

lemma measurableSet_JTest_eq_one (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) :
    MeasurableSet {ω | JTest ω = 1} :=
  h.measurable_JTest (measurableSet_singleton 1)

lemma measure_JTest_eq_one (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) :
    P {ω | JTest ω = 1} = ENNReal.ofReal q := by
  have hs : MeasurableSet ({1} : Set ℝ) := measurableSet_singleton 1
  have hm := h.hasLaw_JTest.measure_eq hs
  change P {ω | JTest ω = 1} =
    bernoulliMeasure (1 : ℝ) 0 ⟨q, h.hq_pos.le, by linarith [h.hq_lt]⟩ {x | x = 1} at hm
  rw [hm, show ({x : ℝ | x = 1} : Set ℝ) = {1} from by ext x; simp,
    bernoulliMeasure_apply_of_mem_of_notMem _ hs (by simp) (by simp),
    ENNReal.ofReal_eq_coe_nnreal h.hq_pos.le]
  rfl

lemma measureReal_JTest_eq_one (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) :
    P.real {ω | JTest ω = 1} = q := by
  rw [measureReal_def, measure_JTest_eq_one h, ENNReal.toReal_ofReal h.hq_pos.le]

lemma measure_JTest_eq_one_ne_zero (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) :
    P {ω | JTest ω = 1} ≠ 0 := by
  rw [measure_JTest_eq_one h]; exact (ENNReal.ofReal_pos.mpr h.hq_pos).ne'

lemma ae_JTest_eq_one_cond_JTest (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) :
    ∀ᵐ ω ∂(P[|{ω | JTest ω = 1}]), JTest ω = 1 :=
  ae_cond_mem (measurableSet_JTest_eq_one h)

lemma ae_centeredFeature_zero_sq (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) (k : ℕ) :
    ∀ᵐ ω ∂P, centeredFeature q I J k ω 0 ^ 2 = 1 / 4 := by
  filter_upwards [ae_zero_or_one_of_hasLaw (h.hasLaw_I k)] with ω hω
  rw [centeredFeature_zero]; rcases hω with h1 | h1 <;> rw [h1] <;> norm_num

lemma memLp_centeredFeature [IsFiniteMeasure P]
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) (k : ℕ) (j : Fin 2) (p : ℝ≥0∞) :
    MemLp (fun ω ↦ centeredFeature q I J k ω j) p P := by
  have hm : Measurable (fun ω ↦ centeredFeature q I J k ω j) :=
    (measurable_pi_iff.mp (measurable_centeredFeature h.measurable_I h.measurable_J q k)) j
  refine MemLp.of_bound hm.aestronglyMeasurable 1 ?_
  fin_cases j
  · filter_upwards [ae_zero_or_one_of_hasLaw (h.hasLaw_I k)] with ω hω
    change ‖centeredFeature q I J k ω 0‖ ≤ 1
    rw [centeredFeature_zero, Real.norm_eq_abs]; rcases hω with h1 | h1 <;> rw [h1] <;> norm_num
  · filter_upwards [ae_zero_or_one_of_hasLaw (h.hasLaw_J k)] with ω hω
    change ‖centeredFeature q I J k ω 1‖ ≤ 1
    rw [centeredFeature_one, Real.norm_eq_abs]
    rcases hω with h1 | h1 <;> rw [h1, abs_le] <;> constructor <;> linarith [h.hq_pos, h.hq_lt]

lemma integral_centeredTestFeature_zero_sq (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) :
    ∫ ω, (ITest ω - 1 / 2) ^ 2 ∂P = 1 / 4 := by
  rw [integral_comp_bernoulli h.hasLaw_ITest (fun x ↦ (x - 1 / 2) ^ 2) (by fun_prop)]; norm_num

lemma integral_centeredTestFeature_one_sq (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) :
    ∫ ω, (JTest ω - q) ^ 2 ∂P = rareVar q := by
  rw [integral_comp_bernoulli h.hasLaw_JTest (fun y ↦ (y - q) ^ 2) (by fun_prop), rareVar_def]
  change q * (1 - q) ^ 2 + (1 - q) * (0 - q) ^ 2 = q * (1 - q); ring

lemma integral_centeredTestFeature_mul (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) :
    ∫ ω, (ITest ω - 1 / 2) * (JTest ω - q) ∂P = 0 := by
  have hind := h.indep_test.comp (by fun_prop : Measurable fun x : ℝ ↦ x - 1 / 2)
    (by fun_prop : Measurable fun y : ℝ ↦ y - q)
  have hmul := hind.integral_fun_mul_eq_mul_integral
    (h.measurable_ITest.sub_const _).aestronglyMeasurable
    (h.measurable_JTest.sub_const _).aestronglyMeasurable
  dsimp [Function.comp_def] at hmul; rw [hmul]
  have h0 : ∫ ω, (ITest ω - 1 / 2) ∂P = 0 := by
    rw [integral_comp_bernoulli h.hasLaw_ITest (fun x ↦ x - 1 / 2) (by fun_prop)]; norm_num
  rw [h0, zero_mul]

end WithoutProb

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {I J ε : ℕ → Ω → ℝ} {ITest JTest : Ω → ℝ} {q σSq : ℝ}

lemma isProbabilityMeasure_cond_JTest (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) :
    IsProbabilityMeasure (P[|{ω | JTest ω = 1}]) :=
  cond_isProbabilityMeasure (measure_JTest_eq_one_ne_zero h)

lemma hasLaw_ITest_cond_JTest (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) :
    HasLaw ITest (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩)
      (P[|{ω | JTest ω = 1}]) where
  aemeasurable := h.measurable_ITest.aemeasurable
  map_eq := by
    ext s hs
    have hsJ : MeasurableSet {ω | JTest ω = 1} := measurableSet_JTest_eq_one h
    rw [Measure.map_apply h.measurable_ITest hs, cond_apply hsJ]
    have hinter : {ω | JTest ω = 1} ∩ ITest ⁻¹' s = JTest ⁻¹' {1} ∩ ITest ⁻¹' s := rfl
    have hind := (indepFun_iff_measure_inter_preimage_eq_mul.mp h.indep_test.symm)
      {1} s (measurableSet_singleton 1) hs
    rw [hinter, hind, ← mul_assoc]
    have hne0 : P (JTest ⁻¹' {1}) ≠ 0 := measure_JTest_eq_one_ne_zero h
    have hnetop : P (JTest ⁻¹' {1}) ≠ ∞ := measure_ne_top P _
    change (P (JTest ⁻¹' {1}))⁻¹ * P (JTest ⁻¹' {1}) * P (ITest ⁻¹' s) = _
    rw [ENNReal.inv_mul_cancel hne0 hnetop, one_mul,
      ← Measure.map_apply h.measurable_ITest hs, h.hasLaw_ITest.map_eq]

lemma indepFun_ITest_JTest_cond_JTest (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) :
    IndepFun ITest JTest (P[|{ω | JTest ω = 1}]) := by
  have := isProbabilityMeasure_cond_JTest h
  have h1 : (fun ω : Ω ↦ (1 : ℝ)) =ᵐ[P[|{ω | JTest ω = 1}]] JTest := by
    filter_upwards [ae_JTest_eq_one_cond_JTest h] with ω hω; exact hω.symm
  exact (indepFun_const_right (μ := P[|{ω | JTest ω = 1}]) ITest (1 : ℝ)).congr
    Filter.EventuallyEq.rfl h1

lemma integral_centeredTestFeature_zero_cond_JTest
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) :
    ∫ ω, (ITest ω - 1 / 2) ∂(P[|{ω | JTest ω = 1}]) = 0 := by
  rw [integral_comp_bernoulli (hasLaw_ITest_cond_JTest h) (fun x ↦ x - 1 / 2) (by fun_prop)]
  norm_num

lemma integral_centeredTestFeature_zero_sq_cond_JTest
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) :
    ∫ ω, (ITest ω - 1 / 2) ^ 2 ∂(P[|{ω | JTest ω = 1}]) = 1 / 4 := by
  rw [integral_comp_bernoulli (hasLaw_ITest_cond_JTest h) (fun x ↦ (x - 1 / 2) ^ 2) (by fun_prop)]
  norm_num

lemma integral_centeredTestFeature_one_cond_JTest
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) :
    ∫ ω, (JTest ω - q) ∂(P[|{ω | JTest ω = 1}]) = 1 - q := by
  have := isProbabilityMeasure_cond_JTest h
  have hae : (fun ω ↦ JTest ω - q) =ᵐ[P[|{ω | JTest ω = 1}]] fun _ ↦ 1 - q := by
    filter_upwards [ae_JTest_eq_one_cond_JTest h] with ω hω; rw [hω]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

lemma integral_centeredTestFeature_one_sq_cond_JTest
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) :
    ∫ ω, (JTest ω - q) ^ 2 ∂(P[|{ω | JTest ω = 1}]) = rareWeight q := by
  have := isProbabilityMeasure_cond_JTest h
  have hae : (fun ω ↦ (JTest ω - q) ^ 2) =ᵐ[P[|{ω | JTest ω = 1}]] fun _ ↦ rareWeight q := by
    filter_upwards [ae_JTest_eq_one_cond_JTest h] with ω hω; rw [hω, rareWeight_def]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

lemma integral_centeredTestFeature_mul_cond_JTest
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) :
    ∫ ω, (ITest ω - 1 / 2) * (JTest ω - q) ∂(P[|{ω | JTest ω = 1}]) = 0 := by
  have := isProbabilityMeasure_cond_JTest h
  have hae : (fun ω ↦ (ITest ω - 1 / 2) * (JTest ω - q)) =ᵐ[P[|{ω | JTest ω = 1}]]
      fun ω ↦ (1 - q) * (ITest ω - 1 / 2) := by
    filter_upwards [ae_JTest_eq_one_cond_JTest h] with ω hω; rw [hω]; ring
  rw [integral_congr_ae hae, integral_const_mul,
    integral_centeredTestFeature_zero_cond_JTest h, mul_zero]

/-- Expectation of any measurable function of the independent binary pair `(I k, J k)`. -/
lemma integral_comp_IJ (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) (k : ℕ)
    (F : ℝ × ℝ → ℝ) (hF : Measurable F) :
    ∫ ω, F (I k ω, J k ω) ∂P =
      (1 / 2 : ℝ) * (q * F (1, 1) + (1 - q) * F (1, 0)) +
      (1 / 2 : ℝ) * (q * F (0, 1) + (1 - q) * F (0, 0)) := by
  let μI := bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩
  let μJ := bernoulliMeasure (1 : ℝ) 0 ⟨q, h.hq_pos.le, by linarith [h.hq_lt]⟩
  have hlaw : HasLaw (fun ω ↦ (I k ω, J k ω)) (μI.prod μJ) P :=
    (h.indep_IJ k).hasLaw_prod (h.hasLaw_I k) (h.hasLaw_J k)
  have hint : Integrable F (μI.prod μJ) := by
    rw [integrable_prod_iff hF.aestronglyMeasurable]
    exact ⟨Filter.Eventually.of_forall fun _ ↦ integrable_bernoulliMeasure _ _ _ _,
      integrable_bernoulliMeasure _ _ _ _⟩
  have hcomp := hlaw.integral_comp hF.aestronglyMeasurable
  dsimp [Function.comp_def] at hcomp
  rw [hcomp, integral_prod F hint]
  rw [show (fun x : ℝ ↦ ∫ y : ℝ, F (x, y) ∂μJ) =
    fun x ↦ (q * F (x, 1) + (1 - q) * F (x, 0)) from funext fun x ↦ by
      rw [integral_bernoulliMeasure]; simp [smul_eq_mul]]
  rw [integral_bernoulliMeasure]; simp [smul_eq_mul]; norm_num

lemma integral_centeredFeature_zero (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) (k : ℕ) :
    ∫ ω, centeredFeature q I J k ω 0 ∂P = 0 := by
  rw [show (fun ω ↦ centeredFeature q I J k ω 0) =
    fun ω ↦ (fun p : ℝ × ℝ ↦ p.1 - 1 / 2) (I k ω, J k ω) from by ext ω; rw [centeredFeature_zero]]
  rw [integral_comp_IJ h k (fun p ↦ p.1 - 1 / 2) (by fun_prop)]; ring

lemma integral_centeredFeature_one (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) (k : ℕ) :
    ∫ ω, centeredFeature q I J k ω 1 ∂P = 0 := by
  rw [show (fun ω ↦ centeredFeature q I J k ω 1) =
    fun ω ↦ (fun p : ℝ × ℝ ↦ p.2 - q) (I k ω, J k ω) from by ext ω; rw [centeredFeature_one]]
  rw [integral_comp_IJ h k (fun p ↦ p.2 - q) (by fun_prop)]; ring

lemma integral_centeredFeature_zero_sq (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) (k : ℕ) :
    ∫ ω, centeredFeature q I J k ω 0 ^ 2 ∂P = 1 / 4 := by
  rw [show (fun ω ↦ centeredFeature q I J k ω 0 ^ 2) =
    fun ω ↦ (fun p : ℝ × ℝ ↦ (p.1 - 1 / 2) ^ 2) (I k ω, J k ω) from by
      ext ω; rw [centeredFeature_zero]]
  rw [integral_comp_IJ h k (fun p ↦ (p.1 - 1 / 2) ^ 2) (by fun_prop)]; ring

lemma integral_centeredFeature_one_sq (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) (k : ℕ) :
    ∫ ω, centeredFeature q I J k ω 1 ^ 2 ∂P = rareVar q := by
  rw [show (fun ω ↦ centeredFeature q I J k ω 1 ^ 2) =
    fun ω ↦ (fun p : ℝ × ℝ ↦ (p.2 - q) ^ 2) (I k ω, J k ω) from by
      ext ω; rw [centeredFeature_one]]
  rw [integral_comp_IJ h k (fun p ↦ (p.2 - q) ^ 2) (by fun_prop), rareVar_def]; ring

lemma integral_centeredFeature_zero_pow_four
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) (k : ℕ) :
    ∫ ω, centeredFeature q I J k ω 0 ^ 4 ∂P = 1 / 16 := by
  rw [show (fun ω ↦ centeredFeature q I J k ω 0 ^ 4) =
    fun ω ↦ (fun p : ℝ × ℝ ↦ (p.1 - 1 / 2) ^ 4) (I k ω, J k ω) from by
      ext ω; rw [centeredFeature_zero]]
  rw [integral_comp_IJ h k (fun p ↦ (p.1 - 1 / 2) ^ 4) (by fun_prop)]; ring

lemma integral_centeredFeature_one_pow_four
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) (k : ℕ) :
    ∫ ω, centeredFeature q I J k ω 1 ^ 4 ∂P = rareVar q * (1 - 3 * rareVar q) := by
  rw [show (fun ω ↦ centeredFeature q I J k ω 1 ^ 4) =
    fun ω ↦ (fun p : ℝ × ℝ ↦ (p.2 - q) ^ 4) (I k ω, J k ω) from by
      ext ω; rw [centeredFeature_one]]
  rw [integral_comp_IJ h k (fun p ↦ (p.2 - q) ^ 4) (by fun_prop), rareVar_def]; ring

lemma integral_centeredFeature_sq_mul_sq
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) (k : ℕ) :
    ∫ ω, centeredFeature q I J k ω 0 ^ 2 * centeredFeature q I J k ω 1 ^ 2 ∂P =
      rareVar q / 4 := by
  rw [show (fun ω ↦ centeredFeature q I J k ω 0 ^ 2 * centeredFeature q I J k ω 1 ^ 2) =
    fun ω ↦ (fun p : ℝ × ℝ ↦ (p.1 - 1 / 2) ^ 2 * (p.2 - q) ^ 2) (I k ω, J k ω) from by
      ext ω; rw [centeredFeature_zero, centeredFeature_one]]
  rw [integral_comp_IJ h k (fun p ↦ (p.1 - 1 / 2) ^ 2 * (p.2 - q) ^ 2) (by fun_prop),
    rareVar_def]; ring

lemma integral_centeredFeature_zero_pow_odd_mul_one_pow
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) (k : ℕ) {m : ℕ} (hm : Odd m) (n : ℕ) :
    ∫ ω, centeredFeature q I J k ω 0 ^ m * centeredFeature q I J k ω 1 ^ n ∂P = 0 := by
  rw [show (fun ω ↦ centeredFeature q I J k ω 0 ^ m * centeredFeature q I J k ω 1 ^ n) =
    fun ω ↦ (fun p : ℝ × ℝ ↦ (p.1 - 1 / 2) ^ m * (p.2 - q) ^ n) (I k ω, J k ω) from by
      ext ω; rw [centeredFeature_zero, centeredFeature_one]]
  rw [integral_comp_IJ h k (fun p ↦ (p.1 - 1 / 2) ^ m * (p.2 - q) ^ n) (by fun_prop)]
  have hneg : (0 - 1 / 2 : ℝ) ^ m = -((1 - 1 / 2 : ℝ) ^ m) := by
    rw [show (0 - 1 / 2 : ℝ) = -(1 - 1 / 2 : ℝ) by norm_num, hm.neg_pow]
  rw [hneg]; ring

lemma integral_centeredFeature_mul (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) (k : ℕ) :
    ∫ ω, centeredFeature q I J k ω 0 * centeredFeature q I J k ω 1 ∂P = 0 := by
  simpa using integral_centeredFeature_zero_pow_odd_mul_one_pow h k odd_one 1

lemma integral_centeredFeature_zero_mul_one_sq
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) (k : ℕ) :
    ∫ ω, centeredFeature q I J k ω 0 * centeredFeature q I J k ω 1 ^ 2 ∂P = 0 := by
  simpa using integral_centeredFeature_zero_pow_odd_mul_one_pow h k odd_one 2

lemma integral_centeredFeature_zero_cube_mul_one
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) (k : ℕ) :
    ∫ ω, centeredFeature q I J k ω 0 ^ 3 * centeredFeature q I J k ω 1 ∂P = 0 := by
  simpa using integral_centeredFeature_zero_pow_odd_mul_one_pow h k (by decide : Odd 3) 1

end FeatureMoments

/-! ### 2. Measurability, `MemLp`, Independence, & Risk Decompositions -/

section RiskDecomposition

private noncomputable def obsProcess {Ω : Type*} (I J ε : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    ℝ × ℝ × ℝ :=
  (I k ω, J k ω, ε k ω)

private lemma measurable_obsProcess {Ω : Type*} [MeasurableSpace Ω] {I J ε : ℕ → Ω → ℝ}
    (hI : ∀ k, Measurable (I k)) (hJ : ∀ k, Measurable (J k)) (hε : ∀ k, Measurable (ε k))
    (k : ℕ) : Measurable (obsProcess I J ε k) :=
  (hI k).prodMk ((hJ k).prodMk (hε k))

private lemma measurable_diagStepIterate_blockSigma {Ω : Type*}
    (dStep : Fin 2 → ℝ) (q : ℝ) {I J ε : ℕ → Ω → ℝ} (βStar : Fin 2 → ℝ) (k : ℕ) :
    Measurable[TauCeti.Probability.blockSigma (obsProcess I J ε) (Set.Iio k)]
      (fun ω ↦ diagStepIterate dStep q I J ε βStar k ω) := by
  induction k with
  | zero =>
      let m0 := TauCeti.Probability.blockSigma (obsProcess I J ε) (Set.Iio 0)
      rw [(@measurable_pi_iff _ (Fin 2) (fun _ ↦ ℝ) m0 _ _)]
      intro j
      change Measurable[m0] (fun ω ↦ diagStepIterate dStep q I J ε βStar 0 ω j)
      rw [show (fun ω ↦ diagStepIterate dStep q I J ε βStar 0 ω j) = fun _ ↦ 0 from
        funext fun ω ↦ diagStepIterate_zero dStep q I J ε βStar ω j]
      exact measurable_const
  | succ k ih =>
      let m := TauCeti.Probability.blockSigma (obsProcess I J ε) (Set.Iio (k + 1))
      let mk := TauCeti.Probability.blockSigma (obsProcess I J ε) (Set.Iio k)
      rw [(@measurable_pi_iff _ (Fin 2) (fun _ ↦ ℝ) m _ _)]
      intro j
      change Measurable[m] (fun ω ↦ diagStepIterate dStep q I J ε βStar (k + 1) ω j)
      have hsub : Set.Iio k ⊆ Set.Iio (k + 1) := fun r hr ↦ Nat.lt_trans hr (Nat.lt_succ_self k)
      have hmono := TauCeti.Probability.blockSigma_mono (Z := obsProcess I J ε) hsub
      have hih : ∀ i : Fin 2, Measurable[m] (fun ω ↦ diagStepIterate dStep q I J ε βStar k ω i) :=
        fun i ↦ ((@measurable_pi_iff _ (Fin 2) (fun _ ↦ ℝ) mk _ _).mp ih i).mono hmono le_rfl
      have hZk : Measurable[m] (obsProcess I J ε k) :=
        TauCeti.Probability.measurable_blockSigma_of_mem (Z := obsProcess I J ε)
          (Set.mem_Iio.mpr (Nat.lt_succ_self k))
      have hx0 : Measurable[m] (fun ω ↦ centeredFeature q I J k ω 0) := by
        rw [show (fun ω ↦ centeredFeature q I J k ω 0) = fun ω ↦ (obsProcess I J ε k ω).1 - 1 / 2
          from funext fun ω ↦ centeredFeature_zero q I J k ω]
        exact (@Measurable.comp _ _ _ m _ _ _ _ (by fun_prop : Measurable fun x : ℝ ↦ x - 1 / 2)
          (@Measurable.comp _ _ _ m _ _ _ _ measurable_fst hZk))
      have hx1 : Measurable[m] (fun ω ↦ centeredFeature q I J k ω 1) := by
        rw [show (fun ω ↦ centeredFeature q I J k ω 1) = fun ω ↦ (obsProcess I J ε k ω).2.1 - q
          from funext fun ω ↦ centeredFeature_one q I J k ω]
        exact (@Measurable.comp _ _ _ m _ _ _ _ (by fun_prop : Measurable fun y : ℝ ↦ y - q)
          (@Measurable.comp _ _ _ m _ _ _ _ measurable_fst
            (@Measurable.comp _ _ _ m _ _ _ _ measurable_snd hZk)))
      have hxj : Measurable[m] (fun ω ↦ centeredFeature q I J k ω j) := by
        fin_cases j
        · exact hx0
        · exact hx1
      have hresp : Measurable[m] (fun ω ↦ response q I J ε βStar k ω) := by
        rw [show (fun ω ↦ response q I J ε βStar k ω) = fun ω ↦
          centeredFeature q I J k ω 0 * βStar 0 + centeredFeature q I J k ω 1 * βStar 1 +
            (obsProcess I J ε k ω).2.2 from funext fun ω ↦ response_def q I J ε βStar k ω]
        exact ((hx0.mul measurable_const).add (hx1.mul measurable_const)).add
          (measurable_snd.comp (measurable_snd.comp hZk))
      rw [show (fun ω ↦ diagStepIterate dStep q I J ε βStar (k + 1) ω j) = fun ω ↦
        diagStepIterate dStep q I J ε βStar k ω j - dStep j * centeredFeature q I J k ω j *
          (centeredFeature q I J k ω 0 * diagStepIterate dStep q I J ε βStar k ω 0 +
            centeredFeature q I J k ω 1 * diagStepIterate dStep q I J ε βStar k ω 1 -
            response q I J ε βStar k ω) from
        funext fun ω ↦ diagStepIterate_succ dStep q I J ε βStar k ω j]
      exact (hih j).sub ((measurable_const.mul hxj).mul
        (((hx0.mul (hih 0)).add (hx1.mul (hih 1))).sub hresp))

lemma measurable_diagStepIterate {Ω : Type*} [MeasurableSpace Ω] {I J ε : ℕ → Ω → ℝ}
    (hI : ∀ k, Measurable (I k)) (hJ : ∀ k, Measurable (J k)) (hε : ∀ k, Measurable (ε k))
    (dStep : Fin 2 → ℝ) (q : ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) :
    Measurable (fun ω ↦ diagStepIterate dStep q I J ε βStar k ω) :=
  (measurable_diagStepIterate_blockSigma dStep q βStar k).mono
    (TauCeti.Probability.blockSigma_le (Set.Iio k) fun m _ ↦ measurable_obsProcess hI hJ hε m)
    le_rfl

lemma measurable_rareStepIterate {Ω : Type*} [MeasurableSpace Ω] {I J ε : ℕ → Ω → ℝ}
    (hI : ∀ k, Measurable (I k)) (hJ : ∀ k, Measurable (J k)) (hε : ∀ k, Measurable (ε k))
    (A : FeatureScaling) (α q : ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) :
    Measurable (fun ω ↦ rareStepIterate A α q I J ε βStar k ω) := by
  simpa [rareStepIterate_def] using
    measurable_diagStepIterate hI hJ hε (rareStepDiag q α A) q βStar k

private lemma measurable_trainSigma_diagStepIterate {Ω : Type*}
    {I J ε : ℕ → Ω → ℝ} (dStep : Fin 2 → ℝ) (q : ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) :
    Measurable[MeasurableSpace.comap (fun ω m ↦ (I m ω, J m ω, ε m ω)) inferInstance]
      (fun ω ↦ diagStepIterate dStep q I J ε βStar k ω) := by
  refine (measurable_diagStepIterate_blockSigma dStep q βStar k).mono ?_ le_rfl
  rw [TauCeti.Probability.blockSigma_le_iff]
  intro m _
  exact (measurable_pi_apply (X := fun _ ↦ ℝ × ℝ × ℝ) m).comp (Measurable.of_comap_le le_rfl)

lemma indepFun_diagStepIterate_obs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {I J ε : ℕ → Ω → ℝ} {ITest JTest : Ω → ℝ} {q σSq : ℝ}
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (dStep : Fin 2 → ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) :
    IndepFun (fun ω ↦ diagStepIterate dStep q I J ε βStar k ω)
      (fun ω ↦ (I k ω, J k ω, ε k ω)) P := by
  have hind : ProbabilityTheory.Indep
      (TauCeti.Probability.blockSigma (obsProcess I J ε) (Set.Iio k))
      (TauCeti.Probability.blockSigma (obsProcess I J ε) {k}) P :=
    TauCeti.Probability.indep_blockSigma_of_disjoint h.indep_obs
      (measurable_obsProcess h.measurable_I h.measurable_J h.measurable_ε)
      (Set.disjoint_singleton_right.mpr Set.self_notMem_Iio)
  rw [IndepFun_iff_Indep]
  exact ProbabilityTheory.indep_of_indep_of_le hind
    (measurable_diagStepIterate_blockSigma dStep q βStar k).comap_le
    (TauCeti.Probability.measurable_blockSigma_of_mem (Z := obsProcess I J ε)
      (Set.mem_singleton k)).comap_le

private lemma memLp_two_mul_of_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} {C : ℝ} (hf : Measurable f) (hfC : ∀ᵐ ω ∂P, ‖f ω‖ ≤ C) (hg : MemLp g 2 P) :
    MemLp (fun ω ↦ f ω * g ω) 2 P := by
  have hfm : AEStronglyMeasurable (fun ω ↦ f ω * g ω) P :=
    hf.aestronglyMeasurable.mul hg.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hfm]
  have hg2 : Integrable (fun ω ↦ g ω ^ 2) P :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  have hf2 : ∀ᵐ ω ∂P, ‖f ω ^ 2‖ ≤ C ^ 2 := by
    filter_upwards [hfC] with ω hω
    simpa [Real.norm_eq_abs, sq_abs] using sq_le_sq' (by linarith [norm_nonneg (f ω)]) hω
  simpa [mul_pow] using hg2.bdd_mul (hf.pow_const 2).aestronglyMeasurable hf2

lemma memLp_diagStepIterate_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {I J ε : ℕ → Ω → ℝ} {ITest JTest : Ω → ℝ} {q σSq : ℝ}
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (dStep : Fin 2 → ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) (j : Fin 2) :
    MemLp (fun ω ↦ diagStepIterate dStep q I J ε βStar k ω j - βStar j) 2 P := by
  induction k generalizing j with
  | zero => simpa [diagStepIterate_zero] using memLp_const (-βStar j)
  | succ k ih =>
      have hx_meas : ∀ i : Fin 2, Measurable (fun ω ↦ centeredFeature q I J k ω i) := fun i ↦
        (measurable_pi_iff.mp (measurable_centeredFeature h.measurable_I h.measurable_J q k)) i
      have hx_bnd : ∀ i : Fin 2, ∀ᵐ ω ∂P, ‖centeredFeature q I J k ω i‖ ≤ 1 := fun i ↦ by
        fin_cases i
        · filter_upwards [ae_zero_or_one_of_hasLaw (h.hasLaw_I k)] with ω hω
          change ‖centeredFeature q I J k ω 0‖ ≤ 1
          rw [centeredFeature_zero, Real.norm_eq_abs]
          rcases hω with h1 | h1 <;> rw [h1] <;> norm_num
        · filter_upwards [ae_zero_or_one_of_hasLaw (h.hasLaw_J k)] with ω hω
          change ‖centeredFeature q I J k ω 1‖ ≤ 1
          rw [centeredFeature_one, Real.norm_eq_abs]
          rcases hω with h1 | h1 <;> rw [h1, abs_le] <;>
            constructor <;> linarith [h.hq_pos, h.hq_lt]
      have hres : MemLp (fun ω ↦
          centeredFeature q I J k ω 0 * (diagStepIterate dStep q I J ε βStar k ω 0 - βStar 0) +
          centeredFeature q I J k ω 1 * (diagStepIterate dStep q I J ε βStar k ω 1 - βStar 1) -
          ε k ω) 2 P :=
        ((memLp_two_mul_of_bound (hx_meas 0) (hx_bnd 0) (ih 0)).add
          (memLp_two_mul_of_bound (hx_meas 1) (hx_bnd 1) (ih 1))).sub (h.memLp_ε k)
      have hd_bnd : ∀ᵐ ω ∂P, ‖dStep j * centeredFeature q I J k ω j‖ ≤ |dStep j| := by
        filter_upwards [hx_bnd j] with ω hω
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hω)
      have hupd := memLp_two_mul_of_bound (measurable_const.mul (hx_meas j)) hd_bnd hres
      have heq : (fun ω ↦ diagStepIterate dStep q I J ε βStar (k + 1) ω j - βStar j) =
          (fun ω ↦ (diagStepIterate dStep q I J ε βStar k ω j - βStar j) -
            (dStep j * centeredFeature q I J k ω j) *
              (centeredFeature q I J k ω 0 *
                (diagStepIterate dStep q I J ε βStar k ω 0 - βStar 0) +
                centeredFeature q I J k ω 1 *
                (diagStepIterate dStep q I J ε βStar k ω 1 - βStar 1) -
                ε k ω)) := by
        ext ω; simp only [diagStepIterate_succ, response_def]; ring
      rw [heq]
      exact (ih j).sub hupd

lemma memLp_diagStepIterate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {I J ε : ℕ → Ω → ℝ} {ITest JTest : Ω → ℝ} {q σSq : ℝ}
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (dStep : Fin 2 → ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) (j : Fin 2) :
    MemLp (fun ω ↦ diagStepIterate dStep q I J ε βStar k ω j) 2 P := by
  have heq : (fun ω ↦ diagStepIterate dStep q I J ε βStar k ω j) =
      fun ω ↦ (diagStepIterate dStep q I J ε βStar k ω j - βStar j) + βStar j := by ext ω; ring
  rw [heq]
  exact (memLp_diagStepIterate_sub h dStep βStar k j).add (memLp_const (βStar j))

lemma memLp_rareStepIterate_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {I J ε : ℕ → Ω → ℝ} {ITest JTest : Ω → ℝ} {q σSq : ℝ}
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (A : FeatureScaling) (α : ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) (j : Fin 2) :
    MemLp (fun ω ↦ rareStepIterate A α q I J ε βStar k ω j - βStar j) 2 P := by
  simpa [rareStepIterate_def] using memLp_diagStepIterate_sub h (rareStepDiag q α A) βStar k j

lemma memLp_rareStepIterate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {I J ε : ℕ → Ω → ℝ} {ITest JTest : Ω → ℝ} {q σSq : ℝ}
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (A : FeatureScaling) (α : ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) (j : Fin 2) :
    MemLp (fun ω ↦ rareStepIterate A α q I J ε βStar k ω j) 2 P := by
  simpa [rareStepIterate_def] using memLp_diagStepIterate h (rareStepDiag q α A) βStar k j

section SharedIntegrals
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {I J ε : ℕ → Ω → ℝ} {ITest JTest : Ω → ℝ} {q σSq : ℝ}

lemma integral_obs_fn_mul_past
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) (dStep : Fin 2 → ℝ) (βStar : Fin 2 → ℝ)
    (k : ℕ) {f : ℝ × ℝ × ℝ → ℝ} (hf : Measurable f) {g : (Fin 2 → ℝ) → ℝ} (hg : Measurable g) :
    ∫ ω, f (I k ω, J k ω, ε k ω) * g (diagStepIterate dStep q I J ε βStar k ω) ∂P =
      (∫ ω, f (I k ω, J k ω, ε k ω) ∂P) *
        (∫ ω, g (diagStepIterate dStep q I J ε βStar k ω) ∂P) := by
  have hind := (indepFun_diagStepIterate_obs h dStep βStar k).symm.comp hf hg
  exact hind.integral_fun_mul_eq_mul_integral
    (hf.comp
      (measurable_obsProcess h.measurable_I h.measurable_J h.measurable_ε k)).aestronglyMeasurable
    (hg.comp (measurable_diagStepIterate h.measurable_I h.measurable_J h.measurable_ε
      dStep q βStar k)).aestronglyMeasurable

lemma integrable_obs_fn_mul_past
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (dStep : Fin 2 → ℝ) (βStar : Fin 2 → ℝ) (k : ℕ)
    {f : ℝ × ℝ × ℝ → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun ω ↦ f (I k ω, J k ω, ε k ω)) P)
    {g : (Fin 2 → ℝ) → ℝ} (hg : Measurable g)
    (hg_int : Integrable (fun ω ↦ g (diagStepIterate dStep q I J ε βStar k ω)) P) :
    Integrable (fun ω ↦ f (I k ω, J k ω, ε k ω) * g (diagStepIterate dStep q I J ε βStar k ω))
      P :=
  ((indepFun_diagStepIterate_obs h dStep βStar k).symm.comp hf hg).integrable_mul hf_int hg_int

lemma isFreshBinarySGD_noiseless [IsProbabilityMeasure P]
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) :
    IsFreshBinarySGD P I J (fun _ _ ↦ 0) ITest JTest q 0 where
  hq_pos := h.hq_pos
  hq_lt := h.hq_lt
  hσSq_nonneg := le_rfl
  measurable_I := h.measurable_I
  measurable_J := h.measurable_J
  measurable_ε := fun _ ↦ measurable_const
  measurable_ITest := h.measurable_ITest
  measurable_JTest := h.measurable_JTest
  hasLaw_I := h.hasLaw_I
  hasLaw_J := h.hasLaw_J
  indep_IJ := h.indep_IJ
  memLp_ε := fun _ ↦ memLp_const 0
  condExp_ε := fun k ↦ by
    change P[0 | MeasurableSpace.comap (centeredFeature q I J k) inferInstance] =ᵐ[P] 0
    rw [condExp_zero]
  condExp_ε_sq := fun k ↦ by
    have hz : (fun _ : Ω ↦ (0 : ℝ) ^ 2) = 0 := by ext; norm_num
    change P[fun _ ↦ (0 : ℝ) ^ 2 |
      MeasurableSpace.comap (centeredFeature q I J k) inferInstance] =ᵐ[P] 0
    rw [hz, condExp_zero]
  indep_obs := h.indep_obs.comp (fun _ z ↦ (z.1, z.2.1, (0 : ℝ))) (fun _ ↦ by fun_prop)
  hasLaw_ITest := h.hasLaw_ITest
  hasLaw_JTest := h.hasLaw_JTest
  indep_test := h.indep_test
  indep_test_train := by
    have hψ : Measurable (fun g : ℕ → ℝ × ℝ × ℝ ↦ fun k ↦ ((g k).1, (g k).2.1, (0 : ℝ))) := by
      rw [measurable_pi_iff]
      intro k
      exact ((measurable_fst.comp (measurable_pi_apply k)).prodMk
        ((measurable_fst.comp (measurable_snd.comp (measurable_pi_apply k))).prodMk
          measurable_const))
    exact h.indep_test_train.comp measurable_id hψ

private lemma ae_bound_centeredFeature_fn
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) (k : ℕ) (φ : (Fin 2 → ℝ) → ℝ) :
    ∃ C : ℝ, ∀ᵐ ω ∂P, ‖φ (centeredFeature q I J k ω)‖ ≤ C := by
  obtain ⟨C, _, hC⟩ := ae_bound_fin2_fn (1 / 2) q (h.hasLaw_I k) (h.hasLaw_J k) φ
  exact ⟨C, by filter_upwards [hC] with ω hω; simpa [centeredFeature_def] using hω⟩

lemma integrable_centeredFeature_fn [IsFiniteMeasure P]
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) (k : ℕ)
    (φ : (Fin 2 → ℝ) → ℝ) (hφ : Measurable φ) :
    Integrable (fun ω ↦ φ (centeredFeature q I J k ω)) P := by
  obtain ⟨C, hC⟩ := ae_bound_centeredFeature_fn h k φ
  have hm := (hφ.comp (measurable_centeredFeature h.measurable_I h.measurable_J q k))
  exact Integrable.of_bound hm.aestronglyMeasurable C hC

lemma integrable_centeredFeature_fn_mul_noise [IsFiniteMeasure P]
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) (k : ℕ)
    (φ : (Fin 2 → ℝ) → ℝ) (hφ : Measurable φ) :
    Integrable (fun ω ↦ φ (centeredFeature q I J k ω) * ε k ω) P := by
  obtain ⟨C, hC⟩ := ae_bound_centeredFeature_fn h k φ
  have hm := (hφ.comp (measurable_centeredFeature h.measurable_I h.measurable_J q k))
  exact ((h.memLp_ε k).integrable one_le_two).bdd_mul hm.aestronglyMeasurable hC

lemma integrable_centeredFeature_fn_mul_noise_sq (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (k : ℕ) (φ : (Fin 2 → ℝ) → ℝ) (hφ : Measurable φ) :
    Integrable (fun ω ↦ φ (centeredFeature q I J k ω) * ε k ω ^ 2) P := by
  obtain ⟨C, hC⟩ := ae_bound_centeredFeature_fn h k φ
  have hε2 : Integrable (fun ω ↦ ε k ω ^ 2) P :=
    (memLp_two_iff_integrable_sq (h.measurable_ε k).aestronglyMeasurable).mp (h.memLp_ε k)
  have hm := (hφ.comp (measurable_centeredFeature h.measurable_I h.measurable_J q k))
  exact hε2.bdd_mul hm.aestronglyMeasurable hC

end SharedIntegrals

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {I J ε : ℕ → Ω → ℝ} {ITest JTest : Ω → ℝ} {q σSq : ℝ}

lemma integral_centeredFeature_fn_mul_noise_eq_zero
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) (k : ℕ)
    (φ : (Fin 2 → ℝ) → ℝ) (hφ : Measurable φ) :
    ∫ ω, φ (centeredFeature q I J k ω) * ε k ω ∂P = 0 := by
  have hmx : MeasurableSpace.comap (centeredFeature q I J k) inferInstance ≤
      (inferInstance : MeasurableSpace Ω) :=
    (measurable_centeredFeature h.measurable_I h.measurable_J q k).comap_le
  have hφm : StronglyMeasurable[MeasurableSpace.comap (centeredFeature q I J k) inferInstance]
      (fun ω ↦ φ (centeredFeature q I J k ω)) :=
    (hφ.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hce := condExp_mul_of_stronglyMeasurable_left hφm
    (integrable_centeredFeature_fn_mul_noise h k φ hφ) ((h.memLp_ε k).integrable one_le_two)
  have hce0 : P[fun ω ↦ φ (centeredFeature q I J k ω) * ε k ω |
      MeasurableSpace.comap (centeredFeature q I J k) inferInstance] =ᵐ[P] fun _ ↦ 0 := by
    filter_upwards [hce, h.condExp_ε k] with ω hω1 hω2
    have hω1' : P[fun ω ↦ φ (centeredFeature q I J k ω) * ε k ω |
        MeasurableSpace.comap (centeredFeature q I J k) inferInstance] ω =
        φ (centeredFeature q I J k ω) * (P[ε k |
          MeasurableSpace.comap (centeredFeature q I J k) inferInstance]) ω := hω1
    rw [hω1', hω2]; simp
  rw [← integral_condExp hmx, integral_congr_ae hce0, integral_zero]

lemma integral_centeredFeature_fn_mul_noise_sq (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (k : ℕ) (φ : (Fin 2 → ℝ) → ℝ) (hφ : Measurable φ) :
    ∫ ω, φ (centeredFeature q I J k ω) * ε k ω ^ 2 ∂P =
      σSq * ∫ ω, φ (centeredFeature q I J k ω) ∂P := by
  have hmx : MeasurableSpace.comap (centeredFeature q I J k) inferInstance ≤
      (inferInstance : MeasurableSpace Ω) :=
    (measurable_centeredFeature h.measurable_I h.measurable_J q k).comap_le
  have hφm : StronglyMeasurable[MeasurableSpace.comap (centeredFeature q I J k) inferInstance]
      (fun ω ↦ φ (centeredFeature q I J k ω)) :=
    (hφ.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hε2 : Integrable (fun ω ↦ ε k ω ^ 2) P :=
    (memLp_two_iff_integrable_sq (h.measurable_ε k).aestronglyMeasurable).mp (h.memLp_ε k)
  have hce := condExp_mul_of_stronglyMeasurable_left hφm
    (integrable_centeredFeature_fn_mul_noise_sq h k φ hφ) hε2
  have hceσ : P[fun ω ↦ φ (centeredFeature q I J k ω) * ε k ω ^ 2 |
      MeasurableSpace.comap (centeredFeature q I J k) inferInstance] =ᵐ[P]
      fun ω ↦ σSq * φ (centeredFeature q I J k ω) := by
    filter_upwards [hce, h.condExp_ε_sq k] with ω hω1 hω2
    have hω1' : P[fun ω ↦ φ (centeredFeature q I J k ω) * ε k ω ^ 2 |
        MeasurableSpace.comap (centeredFeature q I J k) inferInstance] ω =
        φ (centeredFeature q I J k ω) * (P[fun ω ↦ ε k ω ^ 2 |
          MeasurableSpace.comap (centeredFeature q I J k) inferInstance]) ω := hω1
    rw [hω1', hω2]; ring
  rw [← integral_condExp hmx, integral_congr_ae hceσ, integral_const_mul]

omit [IsProbabilityMeasure P] in
private lemma integral_cond_JTest_test_mul_train
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    {G : Ω → ℝ} (hGm : Measurable[MeasurableSpace.comap
      (fun ω k ↦ (I k ω, J k ω, ε k ω)) inferInstance] G) (hG : Integrable G P) :
    ∫ ω, F (ITest ω, JTest ω) * G ω ∂(P[|{ω | JTest ω = 1}]) =
      (∫ ω, F (ITest ω, JTest ω) ∂(P[|{ω | JTest ω = 1}])) * (∫ ω, G ω ∂P) := by
  let s : Set Ω := {ω | JTest ω = 1}
  have hs : MeasurableSet s := measurableSet_JTest_eq_one h
  let f1 : Ω → ℝ := s.indicator (fun ω ↦ F (ITest ω, JTest ω))
  have hf1_comap : Measurable[MeasurableSpace.comap
      (fun ω ↦ (ITest ω, JTest ω)) inferInstance] f1 := by
    have hpre : s = (fun ω ↦ (ITest ω, JTest ω)) ⁻¹' {p : ℝ × ℝ | p.2 = 1} := by ext ω; simp [s]
    have hs' : MeasurableSet[MeasurableSpace.comap
        (fun ω ↦ (ITest ω, JTest ω)) inferInstance] s := by
      rw [hpre]
      exact measurableSet_preimage (Measurable.of_comap_le le_rfl)
        (measurable_snd (measurableSet_singleton 1))
    exact (hF.comp (Measurable.of_comap_le le_rfl)).indicator hs'
  have hind : IndepFun f1 G P := by
    rw [IndepFun_iff_Indep]
    exact ProbabilityTheory.indep_of_indep_of_le
      ((IndepFun_iff_Indep _ _ _).mp h.indep_test_train) hf1_comap.comap_le hGm.comap_le
  have hprod_eq : f1 * G = s.indicator (fun ω ↦ F (ITest ω, JTest ω) * G ω) := by
    ext ω; by_cases hω : ω ∈ s <;> simp [f1, hω]
  have hint_prod : ∫ ω, f1 ω * G ω ∂P = (∫ ω, f1 ω ∂P) * (∫ ω, G ω ∂P) :=
    hind.integral_fun_mul_eq_mul_integral
      ((hF.comp (h.measurable_ITest.prodMk h.measurable_JTest)).indicator hs).aestronglyMeasurable
      hG.aestronglyMeasurable
  have hcond_eq : ∀ g : Ω → ℝ, ∫ ω, g ω ∂(P[|s]) = (P.real s)⁻¹ * ∫ ω, s.indicator g ω ∂P :=
    fun g ↦ by
      rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
        smul_eq_mul, integral_indicator hs]
  rw [hcond_eq (fun ω ↦ F (ITest ω, JTest ω) * G ω), hcond_eq (fun ω ↦ F (ITest ω, JTest ω)),
    ← hprod_eq]
  change (P.real s)⁻¹ * ∫ ω, f1 ω * G ω ∂P = _
  rw [hint_prod]; ring

omit [IsProbabilityMeasure P] in
private lemma integral_test_mul_train
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    {G : Ω → ℝ} (hGm : Measurable[MeasurableSpace.comap
      (fun ω k ↦ (I k ω, J k ω, ε k ω)) inferInstance] G) (hG : Integrable G P) :
    ∫ ω, F (ITest ω, JTest ω) * G ω ∂P =
      (∫ ω, F (ITest ω, JTest ω) ∂P) * (∫ ω, G ω ∂P) := by
  have hind : IndepFun (fun ω ↦ F (ITest ω, JTest ω)) G P := by
    rw [IndepFun_iff_Indep]
    exact ProbabilityTheory.indep_of_indep_of_le
      ((IndepFun_iff_Indep _ _ _).mp h.indep_test_train)
      (hF.comp (Measurable.of_comap_le le_rfl)).comap_le hGm.comap_le
  exact hind.integral_fun_mul_eq_mul_integral
    (hF.comp (h.measurable_ITest.prodMk h.measurable_JTest)).aestronglyMeasurable
    hG.aestronglyMeasurable

omit [IsProbabilityMeasure P] in
private lemma integrable_test_fn_mul_train
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    {F : ℝ × ℝ → ℝ} (hF : Measurable F) {G : Ω → ℝ} (hG : Integrable G P) :
    Integrable (fun ω ↦ F (ITest ω, JTest ω) * G ω) P := by
  let F' : (Fin 2 → ℝ) → ℝ := fun v ↦ F (v 0 + 1 / 2, v 1 + q)
  obtain ⟨C, _, hC⟩ := ae_bound_fin2_fn (1 / 2) q h.hasLaw_ITest h.hasLaw_JTest F'
  have hC' : ∀ᵐ ω ∂P, ‖F (ITest ω, JTest ω)‖ ≤ C := by
    filter_upwards [hC] with ω hω; simpa [F'] using hω
  have hm := hF.comp (h.measurable_ITest.prodMk h.measurable_JTest)
  exact hG.bdd_mul hm.aestronglyMeasurable hC'

private lemma risk_eq_coord_moments_of_measure
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) (μ : Measure Ω) {w : ℝ}
    (hsplit : ∀ (F : ℝ × ℝ → ℝ) (G : Ω → ℝ), Measurable F →
      Measurable[MeasurableSpace.comap (fun ω k ↦ (I k ω, J k ω, ε k ω)) inferInstance] G →
      Integrable G P →
      Integrable (fun ω ↦ F (ITest ω, JTest ω) * G ω) μ ∧
      ∫ ω, F (ITest ω, JTest ω) * G ω ∂μ =
        (∫ ω, F (ITest ω, JTest ω) ∂μ) * (∫ ω, G ω ∂P))
    (hsq0 : ∫ ω, (ITest ω - 1 / 2) ^ 2 ∂μ = 1 / 4)
    (hsq1 : ∫ ω, (JTest ω - q) ^ 2 ∂μ = w)
    (hmul : ∫ ω, (ITest ω - 1 / 2) * (JTest ω - q) ∂μ = 0)
    (A : FeatureScaling) (α : ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) :
    (1 / 2 : ℝ) * ∫ ω,
        (centeredTestFeature q ITest JTest ω 0 *
            (rareStepIterate A α q I J ε βStar k ω 0 - βStar 0) +
          centeredTestFeature q ITest JTest ω 1 *
            (rareStepIterate A α q I J ε βStar k ω 1 - βStar 1)) ^ 2 ∂μ =
      (∫ ω, (rareStepIterate A α q I J ε βStar k ω 0 - βStar 0) ^ 2 ∂P) / 8 +
        w * (∫ ω, (rareStepIterate A α q I J ε βStar k ω 1 - βStar 1) ^ 2 ∂P) / 2 := by
  let δ0 : Ω → ℝ := fun ω ↦ rareStepIterate A α q I J ε βStar k ω 0 - βStar 0
  let δ1 : Ω → ℝ := fun ω ↦ rareStepIterate A α q I J ε βStar k ω 1 - βStar 1
  have hδ0_L2 : MemLp δ0 2 P := memLp_rareStepIterate_sub h A α βStar k 0
  have hδ1_L2 : MemLp δ1 2 P := memLp_rareStepIterate_sub h A α βStar k 1
  have hδ0_sq := (memLp_two_iff_integrable_sq hδ0_L2.aestronglyMeasurable).mp hδ0_L2
  have hδ1_sq := (memLp_two_iff_integrable_sq hδ1_L2.aestronglyMeasurable).mp hδ1_L2
  have hδ01 := (hδ0_L2.integrable_mul hδ1_L2).const_mul 2
  have hm_train : ∀ j : Fin 2, Measurable[MeasurableSpace.comap
      (fun ω m ↦ (I m ω, J m ω, ε m ω)) inferInstance]
      (fun ω ↦ rareStepIterate A α q I J ε βStar k ω j - βStar j) := fun j ↦ by
    let mTr := MeasurableSpace.comap (fun ω m ↦ (I m ω, J m ω, ε m ω))
      (inferInstance : MeasurableSpace (ℕ → ℝ × ℝ × ℝ))
    have hm1 : Measurable[mTr] (fun ω ↦ diagStepIterate (rareStepDiag q α A) q I J ε βStar k ω) :=
      measurable_trainSigma_diagStepIterate (rareStepDiag q α A) q βStar k
    have hm2 : Measurable[mTr] (fun ω ↦ rareStepIterate A α q I J ε βStar k ω) := by
      simpa [rareStepIterate_def] using hm1
    exact ((@measurable_pi_iff _ (Fin 2) (fun _ ↦ ℝ) mTr _ _).mp hm2 j).sub_const _
  let F0 : ℝ × ℝ → ℝ := fun p ↦ (p.1 - 1 / 2) ^ 2
  let F1 : ℝ × ℝ → ℝ := fun p ↦ (p.2 - q) ^ 2
  let F01 : ℝ × ℝ → ℝ := fun p ↦ (p.1 - 1 / 2) * (p.2 - q)
  obtain ⟨hi0, he0⟩ :=
    hsplit F0 (fun ω ↦ δ0 ω ^ 2) (by fun_prop) ((hm_train 0).pow_const 2) hδ0_sq
  obtain ⟨hi1, he1⟩ :=
    hsplit F1 (fun ω ↦ δ1 ω ^ 2) (by fun_prop) ((hm_train 1).pow_const 2) hδ1_sq
  obtain ⟨hi01, he01⟩ := hsplit F01 (fun ω ↦ 2 * (δ0 ω * δ1 ω)) (by fun_prop)
    (measurable_const.mul ((hm_train 0).mul (hm_train 1))) hδ01
  have h12 : ∫ ω, (F0 (ITest ω, JTest ω) * δ0 ω ^ 2 +
      F01 (ITest ω, JTest ω) * (2 * (δ0 ω * δ1 ω))) ∂μ =
      ∫ ω, F0 (ITest ω, JTest ω) * δ0 ω ^ 2 ∂μ +
        ∫ ω, F01 (ITest ω, JTest ω) * (2 * (δ0 ω * δ1 ω)) ∂μ := integral_add hi0 hi01
  have h123 : ∫ ω, ((F0 (ITest ω, JTest ω) * δ0 ω ^ 2 +
      F01 (ITest ω, JTest ω) * (2 * (δ0 ω * δ1 ω))) +
      F1 (ITest ω, JTest ω) * δ1 ω ^ 2) ∂μ =
      ∫ ω, (F0 (ITest ω, JTest ω) * δ0 ω ^ 2 +
        F01 (ITest ω, JTest ω) * (2 * (δ0 ω * δ1 ω))) ∂μ +
        ∫ ω, F1 (ITest ω, JTest ω) * δ1 ω ^ 2 ∂μ := integral_add (hi0.add hi01) hi1
  have hcongr : ∫ ω, (centeredTestFeature q ITest JTest ω 0 * δ0 ω +
      centeredTestFeature q ITest JTest ω 1 * δ1 ω) ^ 2 ∂μ =
      ∫ ω, ((F0 (ITest ω, JTest ω) * δ0 ω ^ 2 +
        F01 (ITest ω, JTest ω) * (2 * (δ0 ω * δ1 ω))) +
        F1 (ITest ω, JTest ω) * δ1 ω ^ 2) ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [centeredTestFeature_zero, centeredTestFeature_one, F0, F1, F01]; ring
  rw [hcongr, h123, h12, he0, he01, he1]
  dsimp [F0, F1, F01]
  rw [hsq0, hmul, hsq1]; ring

/-- Exact coordinate decomposition of `rareSubgroupRisk` (`main.tex:288-290`). -/
theorem rareSubgroupRisk_eq_coord_moments
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (A : FeatureScaling) (α : ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) :
    rareSubgroupRisk P A α q I J ε ITest JTest βStar k =
      (∫ ω, (rareStepIterate A α q I J ε βStar k ω 0 - βStar 0) ^ 2 ∂P) / 8 +
        rareWeight q * (∫ ω, (rareStepIterate A α q I J ε βStar k ω 1 - βStar 1) ^ 2 ∂P) / 2 := by
  rw [rareSubgroupRisk_def]
  exact risk_eq_coord_moments_of_measure h (P[|{ω | JTest ω = 1}])
    (fun F G hF hGm hG ↦
      ⟨by rw [ProbabilityTheory.cond]
          exact (integrable_test_fn_mul_train h hF hG).restrict.smul_measure
            (ENNReal.inv_ne_top.mpr (measure_JTest_eq_one_ne_zero h)),
        integral_cond_JTest_test_mul_train h hF hGm hG⟩)
    (integral_centeredTestFeature_zero_sq_cond_JTest h)
    (integral_centeredTestFeature_one_sq_cond_JTest h)
    (integral_centeredTestFeature_mul_cond_JTest h) A α βStar k

/-- Exact coordinate decomposition of `aggregateRisk` (`main.tex:291-293`). -/
theorem aggregateRisk_eq_coord_moments
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (A : FeatureScaling) (α : ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) :
    aggregateRisk P A α q I J ε ITest JTest βStar k =
      (∫ ω, (rareStepIterate A α q I J ε βStar k ω 0 - βStar 0) ^ 2 ∂P) / 8 +
        rareVar q * (∫ ω, (rareStepIterate A α q I J ε βStar k ω 1 - βStar 1) ^ 2 ∂P) / 2 := by
  rw [aggregateRisk_def]
  exact risk_eq_coord_moments_of_measure h P
    (fun F G hF hGm hG ↦
      ⟨integrable_test_fn_mul_train h hF hG, integral_test_mul_train h hF hGm hG⟩)
    (integral_centeredTestFeature_zero_sq h)
    (integral_centeredTestFeature_one_sq h)
    (integral_centeredTestFeature_mul h) A α βStar k

end RiskDecomposition

end Papers.arxiv_2610_16845
