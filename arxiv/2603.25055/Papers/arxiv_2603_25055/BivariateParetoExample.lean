module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Stepanov, "Kendall Correlation
   Coefficient for non-Identically Distributed Variables", arXiv:2603.25055,
   https://arxiv.org/abs/2603.25055v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25055.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bivariate Pareto Distribution Example for Non-Identical Kendall Tau

This module formalizes Section 3, Example 3 (lines 402–423) of Alexei Stepanov, *"Kendall
Correlation Coefficient for non-Identically Distributed Variables"* (`arXiv:2603.25055v1`),
constructing the bivariate Pareto probability laws `bivariateParetoLaw t` on `(0, ∞)^2` for
`t > 0`, deriving their joint CDF `1 - (1 + x)^{-t} - (1 + y)^{-t} + (1 + x + y)^{-t}`, exact
pairwise cross-expectation `(t_1^2 + t_1) / ((t_1 + t_2)(t_1 + t_2 + 1))`, exact `\tau_n`,
finite-sample formula for `t_i = i`, and exact limit `3 - 4 log 2` (`≈ 0.227411`, vs `0.2275`).

## Main declarations

* `Papers.arxiv_2603_25055.bivariateParetoDensity`,
  `Papers.arxiv_2603_25055.bivariateParetoLaw`,
  `Papers.arxiv_2603_25055.jointCdf_bivariateParetoLaw`: bivariate Pareto density, probability
  measure, and joint CDF.
* `Papers.arxiv_2603_25055.integral_jointCdf_mul_bivariateParetoDensity`,
  `Papers.arxiv_2603_25055.lawCrossConcordance_bivariateParetoLaw`,
  `Papers.arxiv_2603_25055.nonIdenticalKendallTauOfLaws_bivariateParetoLaw`: exact pairwise
  cross-expectation and `\tau_n`.
* `Papers.arxiv_2603_25055.nonIdenticalKendallTauOfLaws_bivariateParetoLaw_nat`,
  `Papers.arxiv_2603_25055.tendsto_nonIdenticalKendallTauOfLaws_bivariateParetoLaw_nat`: exact
  finite-sample formula and `3 - 4 log 2` limit for `t_i = i`.

## Source correspondence

* Section 3, Example 3 (`Kendall_non-Identically_Distributed.tex`, lines 402–423):
  `bivariateParetoDensity`, `bivariateParetoLaw`, `jointCdf_bivariateParetoLaw`,
  `integral_jointCdf_mul_bivariateParetoDensity`, `lawCrossConcordance_bivariateParetoLaw`,
  `nonIdenticalKendallTauOfLaws_bivariateParetoLaw`,
  `nonIdenticalKendallTauOfLaws_bivariateParetoLaw_nat`,
  `tendsto_nonIdenticalKendallTauOfLaws_bivariateParetoLaw_nat`.

## Formalization Notes

* In Example 3 (`Kendall_non-Identically_Distributed.tex`, line 412), matching the `i ↔ j` index
  convention noted in Equation `(1.2)`, `\int F_1(x, y) f_2(x, y)\,dx\,dy` equals
  `(t_1^2 + t_1) / ((t_1 + t_2)(t_1 + t_2 + 1))` while `P(X_1 ≤ X_2, Y_1 ≤ Y_2) =
  \int F_2(x, y) f_1(x, y)\,dx\,dy` equals `(t_2^2 + t_2) / ((t_1 + t_2)(t_1 + t_2 + 1))`; the
  double sum in `\tau_n` (line 416) is unaffected.
* In Example 3 (`Kendall_non-Identically_Distributed.tex`, line 420), the asymptotic limit of
  `\tau_n` for `t_i = i` is reported as the four-decimal approximation `0.2275`; its exact
  symbolic value is `3 - 4 \log 2 \approx 0.227411`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2603_25055

private lemma isProbabilityMeasure_withDensity_of_integral_one {f : ℝ × ℝ → ℝ}
    (hf_int : Integrable f) (hf_nonneg : ∀ p, 0 ≤ f p) (hf_one : ∫ p, f p = 1) :
    IsProbabilityMeasure (volume.withDensity (fun p ↦ ENNReal.ofReal (f p))) where
  measure_univ := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nonneg),
      hf_one, ENNReal.ofReal_one]

private lemma nullSingletonClass_fst_withDensity (f : ℝ × ℝ → ℝ) :
    NullSingletonClass (volume.withDensity (fun p ↦ ENNReal.ofReal (f p))).fst :=
  ⟨fun x ↦ by
    have hpre : (Prod.fst ⁻¹' ({x} : Set ℝ)) = ({x} : Set ℝ) ×ˢ (univ : Set ℝ) := by
      ext ⟨u, v⟩; simp
    rw [Measure.fst_apply (measurableSet_singleton x), hpre,
      withDensity_apply _ ((measurableSet_singleton x).prod MeasurableSet.univ)]
    have hnull : volume (({x} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    exact setLIntegral_measure_zero _ _ hnull⟩

private lemma nullSingletonClass_snd_withDensity (f : ℝ × ℝ → ℝ) :
    NullSingletonClass (volume.withDensity (fun p ↦ ENNReal.ofReal (f p))).snd :=
  ⟨fun y ↦ by
    have hpre : (Prod.snd ⁻¹' ({y} : Set ℝ)) = (univ : Set ℝ) ×ˢ ({y} : Set ℝ) := by
      ext ⟨u, v⟩; simp
    rw [Measure.snd_apply (measurableSet_singleton y), hpre,
      withDensity_apply _ (MeasurableSet.univ.prod (measurableSet_singleton y))]
    have hnull : volume ((univ : Set ℝ) ×ˢ ({y} : Set ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    exact setLIntegral_measure_zero _ _ hnull⟩

private lemma jointCdf_withDensity_eq_iterated_integral {f : ℝ × ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ p, 0 ≤ f p) (hf_int : Integrable f)
    (hf_one : ∫ p, f p = 1) (x y : ℝ) :
    ProbabilityTheory.jointCdf (volume.withDensity (fun p ↦ ENNReal.ofReal (f p))) x y =
      ∫ u : ℝ, ∫ v : ℝ,
        (Iic x).indicator (fun _ ↦ (1 : ℝ)) u *
          ((Iic y).indicator (fun _ ↦ (1 : ℝ)) v * f (u, v)) := by
  have := isProbabilityMeasure_withDensity_of_integral_one hf_int hf_nonneg hf_one
  let S : Set (ℝ × ℝ) := Iic x ×ˢ Iic y
  have hS : MeasurableSet S := measurableSet_Iic.prod measurableSet_Iic
  have hint : Integrable (fun p : ℝ × ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ)) p * f p) :=
    hf_int.mono' ((measurable_const.indicator hS).mul hf_meas).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nonneg p)]
        exact mul_le_of_le_one_left (hf_nonneg p) (by by_cases hp : p ∈ S <;> simp [hp]))
  have hnonneg : 0 ≤ᵐ[volume] fun p : ℝ × ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ)) p * f p :=
    ae_of_all _ fun p ↦ mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) p) (hf_nonneg p)
  have hlint : (∫⁻ p in S, ENNReal.ofReal (f p)) =
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (S.indicator (fun _ ↦ (1 : ℝ)) p * f p) := by
    rw [← lintegral_indicator hS]
    refine lintegral_congr fun p ↦ ?_; by_cases hp : p ∈ S <;> simp [hp]
  rw [ProbabilityTheory.jointCdf_def, measureReal_def, withDensity_apply _ hS, hlint,
    ← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    ENNReal.toReal_ofReal (integral_nonneg fun p ↦
      mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) p) (hf_nonneg p))]
  have hsplit : (fun p : ℝ × ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ)) p * f p) =
      fun p : ℝ × ℝ ↦ (Iic x).indicator (fun _ ↦ (1 : ℝ)) p.1 *
        ((Iic y).indicator (fun _ ↦ (1 : ℝ)) p.2 * f p) := by
    ext p
    by_cases hpx : p.1 ≤ x <;> by_cases hpy : p.2 ≤ y <;>
      simp only [S, mem_prod, mem_Iic, indicator_of_mem, indicator_of_notMem, hpx, hpy,
        and_self, and_true, and_false, not_false_eq_true, one_mul, zero_mul, mul_zero]
  rw [hsplit, Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod, ← hsplit])]

section BivariateParetoExample

/-- Joint probability density `f_t(x, y) = t (t + 1) / (1 + x + y)^{t + 2}` on `(0, ∞)^2` of the
bivariate Pareto distribution with shape parameter `t > 0`. -/
@[expose] def bivariateParetoDensity (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 < p.1 ∧ 0 < p.2 then t * (t + 1) / (1 + p.1 + p.2) ^ (t + 2) else 0

/-- Definitional unfolding of `bivariateParetoDensity`. -/
theorem bivariateParetoDensity_def (t : ℝ) (p : ℝ × ℝ) :
    bivariateParetoDensity t p =
      if 0 < p.1 ∧ 0 < p.2 then t * (t + 1) / (1 + p.1 + p.2) ^ (t + 2) else 0 := rfl

/-- Evaluation of `bivariateParetoDensity` on the positive quadrant `(0, ∞)^2`. -/
@[simp]
theorem bivariateParetoDensity_of_pos {t : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
    bivariateParetoDensity t p = t * (t + 1) / (1 + p.1 + p.2) ^ (t + 2) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hp h

/-- Evaluation of `bivariateParetoDensity` outside the positive quadrant `(0, ∞)^2`. -/
@[simp]
theorem bivariateParetoDensity_of_not_pos {t : ℝ} {p : ℝ × ℝ} (hp : ¬(0 < p.1 ∧ 0 < p.2)) :
    bivariateParetoDensity t p = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hp

/-- Nonnegativity of `bivariateParetoDensity t` for `0 < t`. -/
theorem bivariateParetoDensity_nonneg {t : ℝ} (ht : 0 < t) (p : ℝ × ℝ) :
    0 ≤ bivariateParetoDensity t p := by
  by_cases hp : 0 < p.1 ∧ 0 < p.2
  · rw [bivariateParetoDensity_of_pos hp]
    exact div_nonneg (by positivity) (Real.rpow_nonneg (by linarith [hp.1, hp.2]) _)
  · rw [bivariateParetoDensity_of_not_pos hp]

/-- Borel measurability of `bivariateParetoDensity t`. -/
@[fun_prop]
theorem measurable_bivariateParetoDensity (t : ℝ) : Measurable (bivariateParetoDensity t) := by
  have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  refine Measurable.ite hset ?_ measurable_const; fun_prop

private lemma integral_Ioi_one_add_rpow {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    (∫ y in Ioi (0 : ℝ), (a + y) ^ (-(s + 1))) = a ^ (-s) / s := by
  let g : ℝ → ℝ := fun y ↦ -(a + y) ^ (-s) / s
  have hderiv : ∀ y ∈ Ici (0 : ℝ), HasDerivAt g ((a + y) ^ (-(s + 1))) y := fun y hy ↦ by
    have hay : 0 < a + y := by linarith [show (0 : ℝ) ≤ y from hy]
    have hrpow := (Real.hasDerivAt_rpow_const (p := -s) (Or.inl hay.ne')).comp y
      (by simpa using (hasDerivAt_id y).const_add a)
    dsimp [g]
    convert (hrpow.neg.div_const s) using 1
    · ext z; simp only [Function.comp_apply, Pi.neg_apply]
    · rw [show -s - 1 = -(s + 1) by ring]; field_simp [hs.ne']
  have htend : Tendsto g atTop (nhds 0) := by
    simpa [g] using ((tendsto_rpow_neg_atTop hs).comp
      (tendsto_atTop_add_const_left atTop a tendsto_id)).neg.div_const s
  simpa [g, sub_zero, neg_div] using integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun y hy ↦ Real.rpow_nonneg (by linarith [show (0 : ℝ) < y from hy]) _) htend

private lemma integral_Ioc_one_add_rpow {a s y₀ : ℝ} (ha : 0 < a) (hs : 0 < s) (hy₀ : 0 ≤ y₀) :
    (∫ y in Ioc (0 : ℝ) y₀, (a + y) ^ (-(s + 1))) = (a ^ (-s) - (a + y₀) ^ (-s)) / s := by
  rw [← intervalIntegral.integral_of_le hy₀]
  let g : ℝ → ℝ := fun y ↦ -(a + y) ^ (-s) / s
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) y₀, HasDerivAt g ((a + y) ^ (-(s + 1))) y := fun y hy ↦ by
    rw [uIcc_of_le hy₀] at hy
    have hay : 0 < a + y := by linarith [hy.1]
    have hrpow := (Real.hasDerivAt_rpow_const (p := -s) (Or.inl hay.ne')).comp y
      (by simpa using (hasDerivAt_id y).const_add a)
    dsimp [g]
    convert (hrpow.neg.div_const s) using 1
    · ext z; simp only [Function.comp_apply, Pi.neg_apply]
    · rw [show -s - 1 = -(s + 1) by ring]; field_simp [hs.ne']
  have hint : IntervalIntegrable (fun y : ℝ ↦ (a + y) ^ (-(s + 1))) volume 0 y₀ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy₀]
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact (continuousOn_const.add continuousOn_id).rpow_const fun z hz ↦ Or.inl (by
      change a + z ≠ 0; linarith [hz.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [g]; simp only [add_zero]; field_simp [hs.ne']; ring

private lemma integral_slice_bivariatePareto {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (∫ y : ℝ, bivariateParetoDensity t (x, y)) =
      (Ioi (0 : ℝ)).indicator (fun u ↦ t * (1 + u) ^ (-(t + 1))) x := by
  by_cases hx : 0 < x
  · rw [indicator_of_mem hx]
    have heq : (fun y : ℝ ↦ bivariateParetoDensity t (x, y)) =
        (Ioi (0 : ℝ)).indicator
          (fun y ↦ (t * (t + 1)) * ((1 + x) + y) ^ (-((t + 1) + 1))) := by
      ext y; by_cases hy : 0 < y
      · simp only [mem_Ioi, hy, indicator_of_mem, hx, and_self, bivariateParetoDensity_of_pos]
        rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]; congr 2; ring
      · simp [hx, hy]
    rw [heq, integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_Ioi_one_add_rpow (by positivity) (by positivity)]
    field_simp
  · rw [indicator_of_notMem hx]
    have hzero : (fun y : ℝ ↦ bivariateParetoDensity t (x, y)) = 0 := by ext y; simp [hx]
    simp [hzero]

/-- Lebesgue integrability of `bivariateParetoDensity t` on `ℝ × ℝ` for `0 < t`. -/
theorem integrable_bivariateParetoDensity {t : ℝ} (ht : 0 < t) :
    Integrable (bivariateParetoDensity t) := by
  rw [Measure.volume_eq_prod,
    integrable_prod_iff (measurable_bivariateParetoDensity t).aestronglyMeasurable]
  refine ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
  · by_cases hx : 0 < x
    · have heq : (fun y : ℝ ↦ bivariateParetoDensity t (x, y)) =
          (Ioi (0 : ℝ)).indicator (fun y ↦ (t * (t + 1)) * (1 + x + y) ^ (-((t + 1) + 1))) := by
        ext y; by_cases hy : 0 < y
        · simp only [mem_Ioi, hy, indicator_of_mem, hx, and_self, bivariateParetoDensity_of_pos]
          rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]; congr 2; ring
        · simp [hx, hy]
      have hint_y : Integrable ((Ioi (1 + x)).indicator (fun z : ℝ ↦ z ^ (-((t + 1) + 1)))) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : -((t + 1) + 1) < -1)
          (by positivity : (0 : ℝ) < 1 + x)).integrable_indicator measurableSet_Ioi
      have hshift : Integrable ((Ioi (0 : ℝ)).indicator
          (fun y : ℝ ↦ (1 + x + y) ^ (-((t + 1) + 1)))) := by
        convert hint_y.comp_add_left (1 + x) using 1
        ext y; by_cases hy : 0 < y <;> simp [hy]
      rw [heq]
      exact (hshift.const_mul (t * (t + 1))).congr
        (ae_of_all _ fun y ↦ by by_cases hy : 0 < y <;> simp [hy])
    · have hzero : (fun y : ℝ ↦ bivariateParetoDensity t (x, y)) = 0 := by ext y; simp [hx]
      rw [hzero]; exact integrable_zero _ _ _
  · have hnorm : (fun x : ℝ ↦ ∫ y : ℝ, ‖bivariateParetoDensity t (x, y)‖) =
        (Ioi (0 : ℝ)).indicator (fun x ↦ t * (1 + x) ^ (-(t + 1))) := by
      ext x; simp_rw [Real.norm_of_nonneg (bivariateParetoDensity_nonneg ht _)]
      exact integral_slice_bivariatePareto ht x
    have hint_x : Integrable ((Ioi (1 : ℝ)).indicator (fun z : ℝ ↦ z ^ (-(t + 1)))) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -(t + 1) < -1) zero_lt_one).integrable_indicator
        measurableSet_Ioi
    have hshift : Integrable ((Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ (1 + x) ^ (-(t + 1)))) := by
      convert hint_x.comp_add_left 1 using 1
      ext x; by_cases hx : 0 < x <;> simp [hx]
    rw [hnorm]
    exact (hshift.const_mul t).congr
      (ae_of_all _ fun x ↦ by by_cases hx : 0 < x <;> simp [hx])

/-- Total integral of `bivariateParetoDensity t` over `ℝ × ℝ` equals `1` for `0 < t`. -/
theorem integral_bivariateParetoDensity_eq_one {t : ℝ} (ht : 0 < t) :
    ∫ p : ℝ × ℝ, bivariateParetoDensity t p = 1 := by
  rw [Measure.volume_eq_prod, integral_prod _
    (by rw [← Measure.volume_eq_prod]; exact integrable_bivariateParetoDensity ht)]
  simp_rw [integral_slice_bivariatePareto ht]
  rw [integral_indicator measurableSet_Ioi, integral_const_mul,
    integral_Ioi_one_add_rpow zero_lt_one ht, Real.one_rpow]
  field_simp

/-- The bivariate Pareto probability measure on `ℝ × ℝ` with shape parameter `t > 0`. -/
@[expose] def bivariateParetoLaw (t : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity (fun p ↦ ENNReal.ofReal (bivariateParetoDensity t p))

/-- Definitional unfolding of `bivariateParetoLaw`. -/
theorem bivariateParetoLaw_def (t : ℝ) :
    bivariateParetoLaw t =
      volume.withDensity (fun p ↦ ENNReal.ofReal (bivariateParetoDensity t p)) := rfl

/-- When `0 < t`, `bivariateParetoLaw t` is a probability measure on `ℝ × ℝ`. -/
theorem isProbabilityMeasure_bivariateParetoLaw {t : ℝ} (ht : 0 < t) :
    IsProbabilityMeasure (bivariateParetoLaw t) :=
  isProbabilityMeasure_withDensity_of_integral_one (integrable_bivariateParetoDensity ht)
    (bivariateParetoDensity_nonneg ht) (integral_bivariateParetoDensity_eq_one ht)

/-- The first marginal of `bivariateParetoLaw t` is atom-free. -/
theorem nullSingletonClass_bivariateParetoLaw_fst (t : ℝ) :
    NullSingletonClass (bivariateParetoLaw t).fst :=
  nullSingletonClass_fst_withDensity (bivariateParetoDensity t)

/-- The second marginal of `bivariateParetoLaw t` is atom-free. -/
theorem nullSingletonClass_bivariateParetoLaw_snd (t : ℝ) :
    NullSingletonClass (bivariateParetoLaw t).snd :=
  nullSingletonClass_snd_withDensity (bivariateParetoDensity t)

/-- **Joint CDF of the bivariate Pareto distribution (Section 3, Example 3, line 404)**:
for `0 < t`, `0 ≤ x`, and `0 ≤ y`,
`F_t(x, y) = 1 - (1 + x)^{-t} - (1 + y)^{-t} + (1 + x + y)^{-t}`. -/
theorem jointCdf_bivariateParetoLaw {t : ℝ} (ht : 0 < t) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ProbabilityTheory.jointCdf (bivariateParetoLaw t) x y =
      1 - (1 + x) ^ (-t) - (1 + y) ^ (-t) + (1 + x + y) ^ (-t) := by
  rw [bivariateParetoLaw_def, jointCdf_withDensity_eq_iterated_integral
    (measurable_bivariateParetoDensity t) (bivariateParetoDensity_nonneg ht)
    (integrable_bivariateParetoDensity ht) (integral_bivariateParetoDensity_eq_one ht)]
  have hinner : ∀ u : ℝ, (∫ v : ℝ,
      (Iic x).indicator (fun _ ↦ (1 : ℝ)) u *
        ((Iic y).indicator (fun _ ↦ (1 : ℝ)) v * bivariateParetoDensity t (u, v))) =
      (Ioc (0 : ℝ) x).indicator (fun u ↦
        t * ((1 + u) ^ (-(t + 1)) - (1 + y + u) ^ (-(t + 1)))) u := by
    intro u; by_cases hu : u ∈ Ioc (0 : ℝ) x
    · rw [indicator_of_mem hu]
      simp only [mem_Iic, hu.2, indicator_of_mem, one_mul]
      have heq_v : (fun v : ℝ ↦ (Iic y).indicator (fun _ ↦ (1 : ℝ)) v *
          bivariateParetoDensity t (u, v)) =
          (Ioc (0 : ℝ) y).indicator
            (fun v ↦ (t * (t + 1)) * ((1 + u) + v) ^ (-((t + 1) + 1))) := by
        ext v; by_cases hv : v ∈ Ioc (0 : ℝ) y
        · rw [indicator_of_mem hv, indicator_of_mem (show v ∈ Iic y from hv.2), one_mul,
            bivariateParetoDensity_of_pos ⟨hu.1, hv.1⟩,
            Real.rpow_neg (by linarith [hu.1, hv.1] : 0 ≤ 1 + u + v), ← div_eq_mul_inv]
          congr 2; ring
        · simp only [mem_Ioc, not_and_or, not_lt, not_le] at hv
          rcases hv with hv0 | hvy
          · have hnot : v ∉ Ioc (0 : ℝ) y := fun h ↦ by linarith [h.1]
            simp [hnot, not_lt.mpr hv0]
          · have hnot : v ∉ Ioc (0 : ℝ) y := fun h ↦ by linarith [h.2]
            simp [hnot, not_le.mpr hvy]
      rw [heq_v, integral_indicator measurableSet_Ioc, integral_const_mul,
        integral_Ioc_one_add_rpow (by linarith [hu.1]) (by positivity) hy,
        show 1 + u + y = 1 + y + u by ring]
      field_simp [ht.ne']
    · rw [indicator_of_notMem hu]
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hu
      rcases hu with hu0 | hux
      · have hzero : (fun v : ℝ ↦ (Iic x).indicator (fun _ ↦ (1 : ℝ)) u *
            ((Iic y).indicator (fun _ ↦ (1 : ℝ)) v * bivariateParetoDensity t (u, v))) = 0 := by
          ext v; simp [not_lt.mpr hu0]
        simp [hzero]
      · simp [not_le.mpr hux]
  simp_rw [hinner]
  have hint1 : IntegrableOn (fun u : ℝ ↦ (1 + u) ^ (-(t + 1))) (Ioc 0 x) :=
    (ContinuousOn.integrableOn_Icc ((continuousOn_const.add continuousOn_id).rpow_const
      fun u hu ↦ Or.inl (by change 1 + u ≠ 0; linarith [hu.1]))).mono_set Ioc_subset_Icc_self
  have hint2 : IntegrableOn (fun u : ℝ ↦ (1 + y + u) ^ (-(t + 1))) (Ioc 0 x) :=
    (ContinuousOn.integrableOn_Icc ((continuousOn_const.add continuousOn_id).rpow_const
      fun u hu ↦ Or.inl (by change 1 + y + u ≠ 0; linarith [hu.1]))).mono_set Ioc_subset_Icc_self
  rw [integral_indicator measurableSet_Ioc, integral_const_mul, integral_sub hint1 hint2,
    integral_Ioc_one_add_rpow zero_lt_one ht hx,
    integral_Ioc_one_add_rpow (by positivity : (0 : ℝ) < 1 + y) ht hx,
    Real.one_rpow, show 1 + y + x = 1 + x + y by ring]
  field_simp; ring

private lemma integrable_rpow_mul_pareto {t₂ : ℝ} (ht₂ : 0 < t₂)
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g)
    (hg_bound : ∀ p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 → 0 ≤ g p ∧ g p ≤ 1) :
    Integrable (fun p : ℝ × ℝ ↦ g p * bivariateParetoDensity t₂ p) := by
  refine (integrable_bivariateParetoDensity ht₂).mono'
    (hg_meas.mul (measurable_bivariateParetoDensity t₂)).aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  by_cases hp : 0 < p.1 ∧ 0 < p.2
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_bound p hp).1,
      abs_of_nonneg (bivariateParetoDensity_nonneg ht₂ p)]
    exact mul_le_of_le_one_left (bivariateParetoDensity_nonneg ht₂ p) (hg_bound p hp).2
  · simp [hp]

private lemma integral_bivariatePareto_one_add_fst {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    (∫ p : ℝ × ℝ, (1 + p.1) ^ (-t₁) * bivariateParetoDensity t₂ p) = t₂ / (t₁ + t₂) := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ (1 + p.1) ^ (-t₁)) :=
    (measurable_const.add measurable_fst).pow_const (-t₁)
  have hint := integrable_rpow_mul_pareto ht₂ hmeas
    (fun p hp ↦ ⟨Real.rpow_nonneg (by linarith [hp.1]) _,
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hp.1]) (by linarith)⟩)
  rw [Measure.volume_eq_prod, integral_prod _ hint]
  have hinner : ∀ x : ℝ, (∫ y : ℝ, (1 + x) ^ (-t₁) * bivariateParetoDensity t₂ (x, y)) =
      (Ioi (0 : ℝ)).indicator (fun x ↦ t₂ * (1 + x) ^ (-((t₁ + t₂) + 1))) x := by
    intro x; rw [integral_const_mul, integral_slice_bivariatePareto ht₂ x]
    by_cases hx : 0 < x
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      have hpow : (1 + x) ^ (-t₁) * (1 + x) ^ (-(t₂ + 1)) = (1 + x) ^ (-((t₁ + t₂) + 1)) := by
        rw [← Real.rpow_add (by positivity)]; congr 1; ring
      linear_combination t₂ * hpow
    · simp [hx]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Ioi, integral_const_mul,
    integral_Ioi_one_add_rpow zero_lt_one (by positivity), Real.one_rpow]; ring

/-- **Pairwise cross-expectation for bivariate Pareto distributions
(Section 3, Example 3, line 412)**: for `0 < t₁` and `0 < t₂`,
`E[F_{t₁}(X₂, Y₂)] = ∫ F_{t₁}(x, y) f_{t₂}(x, y) dx dy = (t₁^2 + t₁) / ((t₁ + t₂)(t₁ + t₂ + 1))`. -/
theorem integral_jointCdf_mul_bivariateParetoDensity {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    (∫ p : ℝ × ℝ, ProbabilityTheory.jointCdf (bivariateParetoLaw t₁) p.1 p.2 *
      bivariateParetoDensity t₂ p) = (t₁ ^ 2 + t₁) / ((t₁ + t₂) * (t₁ + t₂ + 1)) := by
  let g₁ : ℝ × ℝ → ℝ := fun p ↦ (1 + p.1) ^ (-t₁)
  let g₂ : ℝ × ℝ → ℝ := fun p ↦ (1 + p.2) ^ (-t₁)
  let g₃ : ℝ × ℝ → ℝ := fun p ↦ (1 + p.1 + p.2) ^ (-t₁)
  let f₀ : ℝ × ℝ → ℝ := bivariateParetoDensity t₂
  let f₁ : ℝ × ℝ → ℝ := fun p ↦ g₁ p * bivariateParetoDensity t₂ p
  let f₂ : ℝ × ℝ → ℝ := fun p ↦ g₂ p * bivariateParetoDensity t₂ p
  let f₃ : ℝ × ℝ → ℝ := fun p ↦ g₃ p * bivariateParetoDensity t₂ p
  have heq_pt : ∀ p : ℝ × ℝ, ProbabilityTheory.jointCdf (bivariateParetoLaw t₁) p.1 p.2 *
      bivariateParetoDensity t₂ p = (f₀ p - f₁ p - f₂ p) + f₃ p := by
    intro p; dsimp only [f₀, f₁, f₂, f₃, g₁, g₂, g₃]
    by_cases hp : 0 < p.1 ∧ 0 < p.2
    · rw [jointCdf_bivariateParetoLaw ht₁ hp.1.le hp.2.le]; ring
    · simp [hp]
  have hint0 : Integrable f₀ := integrable_bivariateParetoDensity ht₂
  have hm1 : Measurable g₁ := (measurable_const.add measurable_fst).pow_const (-t₁)
  have hm2 : Measurable g₂ := (measurable_const.add measurable_snd).pow_const (-t₁)
  have hm3 : Measurable g₃ :=
    ((measurable_const.add measurable_fst).add measurable_snd).pow_const (-t₁)
  have hint1 : Integrable f₁ := integrable_rpow_mul_pareto ht₂ hm1
    (fun p hp ↦ ⟨Real.rpow_nonneg (by linarith [hp.1]) _,
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hp.1]) (by linarith)⟩)
  have hint2 : Integrable f₂ := integrable_rpow_mul_pareto ht₂ hm2
    (fun p hp ↦ ⟨Real.rpow_nonneg (by linarith [hp.2]) _,
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hp.2]) (by linarith)⟩)
  have hint3 : Integrable f₃ := integrable_rpow_mul_pareto ht₂ hm3
    (fun p hp ↦ ⟨Real.rpow_nonneg (by linarith [hp.1, hp.2]) _,
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hp.1, hp.2]) (by linarith)⟩)
  have hsnd_eq : (∫ p : ℝ × ℝ, f₂ p) = t₂ / (t₁ + t₂) := by
    have hmap : (volume : Measure (ℝ × ℝ)).map Prod.swap = volume := by
      rw [Measure.volume_eq_prod, Measure.prod_swap]
    have haesm : AEStronglyMeasurable f₁ ((volume : Measure (ℝ × ℝ)).map Prod.swap) := by
      rw [hmap]; exact hint1.aestronglyMeasurable
    have hswap : (∫ p : ℝ × ℝ, f₂ p) = ∫ p : ℝ × ℝ, f₁ p := by
      conv_rhs => rw [← hmap]
      rw [integral_map measurable_swap.aemeasurable haesm]
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_); dsimp only [f₁, f₂, g₁, g₂, Prod.swap]
      by_cases hp : 0 < p.1 ∧ 0 < p.2
      · have hp' : 0 < p.2 ∧ 0 < p.1 := ⟨hp.2, hp.1⟩
        rw [bivariateParetoDensity_of_pos hp, bivariateParetoDensity_of_pos hp']
        congr 2; ring_nf
      · have hp' : ¬(0 < p.2 ∧ 0 < p.1) := fun h ↦ hp ⟨h.2, h.1⟩
        simp [hp, hp']
    rw [hswap]; exact integral_bivariatePareto_one_add_fst ht₁ ht₂
  have hjoint_eq : (∫ p : ℝ × ℝ, f₃ p) = t₂ * (t₂ + 1) / ((t₁ + t₂) * (t₁ + t₂ + 1)) := by
    have heq3 : f₃ = fun p : ℝ × ℝ ↦ (t₂ * (t₂ + 1) / ((t₁ + t₂) * (t₁ + t₂ + 1))) *
        bivariateParetoDensity (t₁ + t₂) p := by
      ext p; dsimp only [f₃, g₃]; by_cases hp : 0 < p.1 ∧ 0 < p.2
      · rw [bivariateParetoDensity_of_pos hp, bivariateParetoDensity_of_pos hp]
        have hpos : 0 < 1 + p.1 + p.2 := by linarith [hp.1, hp.2]
        have hrpow : (1 + p.1 + p.2) ^ (-t₁) / (1 + p.1 + p.2) ^ (t₂ + 2) =
            1 / (1 + p.1 + p.2) ^ (t₁ + t₂ + 2) := by
          rw [Real.rpow_neg hpos.le, div_eq_mul_inv, ← mul_inv, ← Real.rpow_add hpos, one_div]
          congr 2; ring
        have hden : (t₁ + t₂) * (t₁ + t₂ + 1) ≠ 0 := by positivity
        calc (1 + p.1 + p.2) ^ (-t₁) * (t₂ * (t₂ + 1) / (1 + p.1 + p.2) ^ (t₂ + 2))
            = (t₂ * (t₂ + 1)) * ((1 + p.1 + p.2) ^ (-t₁) / (1 + p.1 + p.2) ^ (t₂ + 2)) := by ring
          _ = (t₂ * (t₂ + 1) / ((t₁ + t₂) * (t₁ + t₂ + 1))) *
                ((t₁ + t₂) * (t₁ + t₂ + 1) / (1 + p.1 + p.2) ^ (t₁ + t₂ + 2)) := by
              rw [hrpow]; field_simp [hden]
      · simp [hp]
    rw [heq3, integral_const_mul, integral_bivariateParetoDensity_eq_one (by positivity), mul_one]
  simp_rw [heq_pt]
  have hint01 : Integrable (fun p : ℝ × ℝ ↦ f₀ p - f₁ p) := hint0.sub hint1
  have hint012 : Integrable (fun p : ℝ × ℝ ↦ f₀ p - f₁ p - f₂ p) := hint01.sub hint2
  rw [integral_add hint012 hint3, integral_sub hint01 hint2, integral_sub hint0 hint1]
  rw [integral_bivariateParetoDensity_eq_one ht₂,
    integral_bivariatePareto_one_add_fst ht₁ ht₂, hsnd_eq, hjoint_eq]
  field_simp [(by positivity : (t₁ + t₂) * (t₁ + t₂ + 1) ≠ 0)]; ring

/-- `lawCrossConcordance` for bivariate Pareto laws with parameters `t₁, t₂ > 0`. -/
theorem lawCrossConcordance_bivariateParetoLaw {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    lawCrossConcordance
        (fun k : Fin 2 ↦ if k = 0 then bivariateParetoLaw t₂ else bivariateParetoLaw t₁) 0 1 =
      (t₁ ^ 2 + t₁) / ((t₁ + t₂) * (t₁ + t₂ + 1)) := by
  rw [lawCrossConcordance_eq_integral_density
    (fun k : Fin 2 ↦ if k = 0 then bivariateParetoLaw t₂ else bivariateParetoLaw t₁) 0 1
    (measurable_bivariateParetoDensity t₂) (bivariateParetoDensity_nonneg ht₂)
    (bivariateParetoLaw_def t₂)]
  simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
  exact integral_jointCdf_mul_bivariateParetoDensity ht₁ ht₂

/-- **Exact `\tau_n` for independent bivariate Pareto observations
(Section 3, Example 3, line 416)**: for `∀ i, 0 < t i`,
`\tau_n = (4 ∑_{j=1}^n (t_j^2 + t_j) ∑_{i ≠ j} 1 / ((t_i + t_j)(t_i + t_j + 1))) / (n (n - 1)) - 1`.
-/
theorem nonIdenticalKendallTauOfLaws_bivariateParetoLaw {n : ℕ}
    {t : Fin n → ℝ} (ht : ∀ i, 0 < t i) :
    nonIdenticalKendallTauOfLaws (fun i : Fin n ↦ bivariateParetoLaw (t i)) =
      4 * (∑ j : Fin n, ((t j) ^ 2 + t j) *
        ∑ i ∈ Finset.univ.erase j, 1 / ((t i + t j) * (t i + t j + 1))) /
        ((n : ℝ) * ((n : ℝ) - 1)) - 1 := by
  rw [nonIdenticalKendallTauOfLaws_def]
  congr 3; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlc : lawCrossConcordance (fun k ↦ bivariateParetoLaw (t k)) i j =
      ((t j) ^ 2 + t j) / ((t i + t j) * (t i + t j + 1)) := by
    rw [add_comm (t i) (t j)]
    simpa [lawCrossConcordance_def] using lawCrossConcordance_bivariateParetoLaw (ht j) (ht i)
  rw [hlc]; ring

private lemma pareto_nat_double_sum_identity (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 n, ((j : ℝ) ^ 2 + (j : ℝ)) *
        ∑ i ∈ (Finset.Icc 1 n).erase j,
          1 / (((i : ℝ) + (j : ℝ)) * ((i : ℝ) + (j : ℝ) + 1))) -
      (n : ℝ) * ((n : ℝ) - 1) / 4 =
    ∑ j ∈ Finset.Icc 1 n,
      ((j : ℝ) * ((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ))) /
        ((2 * (j : ℝ) + 1) * ((n : ℝ) + (j : ℝ) + 1)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hIcc_succ : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hm1_notMem : m + 1 ∉ Finset.Icc 1 m := by simp
    have hA_step :
        (∑ j ∈ Finset.Icc 1 (m + 1), ((j : ℝ) ^ 2 + (j : ℝ)) *
          ∑ i ∈ (Finset.Icc 1 (m + 1)).erase j,
            1 / (((i : ℝ) + (j : ℝ)) * ((i : ℝ) + (j : ℝ) + 1))) =
        (∑ j ∈ Finset.Icc 1 m, ((j : ℝ) ^ 2 + (j : ℝ)) *
          ∑ i ∈ (Finset.Icc 1 m).erase j,
            1 / (((i : ℝ) + (j : ℝ)) * ((i : ℝ) + (j : ℝ) + 1))) +
        ∑ j ∈ Finset.Icc 1 m,
          (((j : ℝ) ^ 2 + (j : ℝ)) + (((m + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ))) /
            ((((m + 1 : ℕ) : ℝ) + (j : ℝ)) * (((m + 1 : ℕ) : ℝ) + (j : ℝ) + 1)) := by
      rw [hIcc_succ, Finset.sum_insert hm1_notMem, Finset.erase_insert hm1_notMem, Finset.mul_sum]
      have hsplit_j : ∀ j ∈ Finset.Icc 1 m,
          ((j : ℝ) ^ 2 + (j : ℝ)) *
            ∑ i ∈ (insert (m + 1) (Finset.Icc 1 m)).erase j,
              1 / (((i : ℝ) + (j : ℝ)) * ((i : ℝ) + (j : ℝ) + 1)) =
          ((j : ℝ) ^ 2 + (j : ℝ)) *
            ∑ i ∈ (Finset.Icc 1 m).erase j,
              1 / (((i : ℝ) + (j : ℝ)) * ((i : ℝ) + (j : ℝ) + 1)) +
          ((j : ℝ) ^ 2 + (j : ℝ)) /
            ((((m + 1 : ℕ) : ℝ) + (j : ℝ)) * (((m + 1 : ℕ) : ℝ) + (j : ℝ) + 1)) := by
        intro j hj; have hne : m + 1 ≠ j := by simp only [Finset.mem_Icc] at hj; omega
        rw [Finset.erase_insert_of_ne hne, Finset.sum_insert (by simp)]; ring
      rw [Finset.sum_congr rfl hsplit_j, Finset.sum_add_distrib, add_comm, add_assoc]
      congr 1; rw [add_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (j : ℝ) + ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + (j : ℝ) by ring]; ring
    have hB_step :
        (∑ j ∈ Finset.Icc 1 (m + 1),
          ((j : ℝ) * ((j : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) - (j : ℝ))) /
            ((2 * (j : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + (j : ℝ) + 1))) =
        (∑ j ∈ Finset.Icc 1 m,
          ((j : ℝ) * ((j : ℝ) + 1) * ((m : ℝ) - (j : ℝ))) /
            ((2 * (j : ℝ) + 1) * ((m : ℝ) + (j : ℝ) + 1))) +
        ∑ j ∈ Finset.Icc 1 m,
          ((j : ℝ) * ((j : ℝ) + 1)) /
            ((((m + 1 : ℕ) : ℝ) + (j : ℝ)) * (((m + 1 : ℕ) : ℝ) + (j : ℝ) + 1)) := by
      rw [hIcc_succ, Finset.sum_insert hm1_notMem, sub_self, mul_zero, zero_div, zero_add,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_Icc] at hj; push_cast
      rw [show (m : ℝ) + 1 + (j : ℝ) = (m : ℝ) + (j : ℝ) + 1 by ring]
      field_simp [(by positivity : 2 * (j : ℝ) + 1 ≠ 0),
        (by positivity : (m : ℝ) + (j : ℝ) + 1 ≠ 0),
        (by positivity : (m : ℝ) + 1 + (j : ℝ) + 1 ≠ 0)]; ring
    have htele :
        (∑ j ∈ Finset.Icc 1 m,
          (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1)) /
            ((((m + 1 : ℕ) : ℝ) + (j : ℝ)) * (((m + 1 : ℕ) : ℝ) + (j : ℝ) + 1))) =
        (m : ℝ) / 2 := by
      have hterm : ∀ j ∈ Finset.Icc 1 m,
          (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1)) /
            ((((m + 1 : ℕ) : ℝ) + (j : ℝ)) * (((m + 1 : ℕ) : ℝ) + (j : ℝ) + 1)) =
          (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1)) *
            (1 / (((m + 1 : ℕ) : ℝ) + (j : ℝ)) - 1 / (((m + 1 : ℕ) : ℝ) + (j : ℝ) + 1)) := by
        intro j _; field_simp [(by positivity : ((m + 1 : ℕ) : ℝ) + (j : ℝ) ≠ 0),
          (by positivity : ((m + 1 : ℕ) : ℝ) + (j : ℝ) + 1 ≠ 0)]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hsum_tele : ∀ k : ℕ,
          (∑ j ∈ Finset.Icc 1 k,
            (1 / (((m + 1 : ℕ) : ℝ) + (j : ℝ)) - 1 / (((m + 1 : ℕ) : ℝ) + (j : ℝ) + 1))) =
          1 / (((m + 1 : ℕ) : ℝ) + 1) - 1 / (((m + 1 : ℕ) : ℝ) + (k : ℝ) + 1) := fun k ↦ by
        induction k with
        | zero => simp
        | succ r ihr =>
          have hIcc_r : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
            ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc_r, Finset.sum_insert (by simp), ihr]; push_cast; ring
      rw [hsum_tele m]; push_cast
      field_simp [(by positivity : (m : ℝ) + 1 + 1 ≠ 0),
        (by positivity : (m : ℝ) + 1 + (m : ℝ) + 1 ≠ 0)]; ring
    rw [hA_step, hB_step, ← ih]
    have hdiff_sum :
        (∑ j ∈ Finset.Icc 1 m,
          (((j : ℝ) ^ 2 + (j : ℝ)) + (((m + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ))) /
            ((((m + 1 : ℕ) : ℝ) + (j : ℝ)) * (((m + 1 : ℕ) : ℝ) + (j : ℝ) + 1))) -
        (∑ j ∈ Finset.Icc 1 m,
          ((j : ℝ) * ((j : ℝ) + 1)) /
            ((((m + 1 : ℕ) : ℝ) + (j : ℝ)) * (((m + 1 : ℕ) : ℝ) + (j : ℝ) + 1))) =
        (m : ℝ) / 2 := by
      rw [← Finset.sum_sub_distrib, ← htele]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← sub_div]; congr 1; ring
    push_cast at hdiff_sum ⊢; linarith [hdiff_sum]

/-- **Exact finite-sample `\tau_n` for bivariate Pareto with `t_i = i` (Section 3, Example 3,
line 420)**: for `2 ≤ n`,
`\tau_n = (4 / (n (n - 1))) ∑_{j=1}^n j (j + 1)(n - j) / ((2j + 1)(n + j + 1))`. -/
theorem nonIdenticalKendallTauOfLaws_bivariateParetoLaw_nat {n : ℕ} (hn : 2 ≤ n) :
    nonIdenticalKendallTauOfLaws (fun i : Fin n ↦ bivariateParetoLaw ((i : ℝ) + 1)) =
      4 / ((n : ℝ) * ((n : ℝ) - 1)) *
        ∑ j ∈ Finset.Icc 1 n,
          ((j : ℝ) * ((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ))) /
            ((2 * (j : ℝ) + 1) * ((n : ℝ) + (j : ℝ) + 1)) := by
  rw [nonIdenticalKendallTauOfLaws_bivariateParetoLaw (fun _ ↦ by positivity)]
  have hbij :
      (∑ j : Fin n, (((j : ℝ) + 1) ^ 2 + ((j : ℝ) + 1)) *
        ∑ i ∈ Finset.univ.erase j,
          1 / ((((i : ℝ) + 1) + ((j : ℝ) + 1)) * (((i : ℝ) + 1) + ((j : ℝ) + 1) + 1))) =
      ∑ j ∈ Finset.Icc 1 n, ((j : ℝ) ^ 2 + (j : ℝ)) *
        ∑ i ∈ (Finset.Icc 1 n).erase j,
          1 / (((i : ℝ) + (j : ℝ)) * ((i : ℝ) + (j : ℝ) + 1)) := by
    refine Finset.sum_bij (fun (j : Fin n) _ ↦ (j : ℕ) + 1) ?_ ?_ ?_ ?_
    · intro j _; simp only [Finset.mem_Icc]; omega
    · intro j₁ _ j₂ _ h; exact Fin.ext (by omega)
    · intro k hk; simp only [Finset.mem_Icc] at hk
      exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
    · intro j _
      push_cast; congr 1
      refine Finset.sum_bij (fun (i : Fin n) _ ↦ (i : ℕ) + 1) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Icc] at hi ⊢
        exact ⟨fun hval ↦ hi (Fin.ext (by omega)), by omega⟩
      · intro i₁ _ i₂ _ h; exact Fin.ext (by omega)
      · intro k hk; simp only [Finset.mem_erase, Finset.mem_Icc] at hk
        refine ⟨⟨k - 1, by omega⟩, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        intro hfin; have := congrArg Fin.val hfin; dsimp at this; omega
      · intro i _; push_cast; rfl
  rw [hbij, ← pareto_nat_double_sum_identity n]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
  field_simp [hn0, hn1]

private lemma integral_pareto_limit_profile :
    (∫ x in (0 : ℝ)..1, (-x / 2 + 1 - 1 / (1 + x))) = 3 / 4 - Real.log 2 := by
  let F : ℝ → ℝ := fun x ↦ -x ^ 2 / 4 + x - Real.log (1 + x)
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F (-x / 2 + 1 - 1 / (1 + x)) x := fun x hx ↦ by
    rw [uIcc_of_le zero_le_one] at hx
    have hx1 : 1 + x ≠ 0 := by linarith [hx.1]
    have h2 : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have hlog := (Real.hasDerivAt_log hx1).comp x (by simpa using (hasDerivAt_id x).const_add 1)
    dsimp [F]
    convert ((h2.neg.div_const 4).add (hasDerivAt_id x)).sub hlog using 1
    · ext z
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
        Function.comp_apply, id_eq, div_eq_mul_inv]
    · rw [one_div]; ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ -x / 2 + 1 - 1 / (1 + x)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx; have hx1 : 1 + x ≠ 0 := by linarith [hx.1]
    fun_prop (disch := assumption)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]; norm_num [Real.log_one]

/-- **Asymptotic limit for bivariate Pareto with `t_i = i` (Section 3, Example 3, line 420)**:
as `n → ∞`, `\tau_n` converges to `3 - 4 \log 2` (`≈ 0.227411`; printed as `0.2275` in the
paper). -/
theorem tendsto_nonIdenticalKendallTauOfLaws_bivariateParetoLaw_nat :
    Tendsto (fun n : ℕ ↦
      nonIdenticalKendallTauOfLaws (fun i : Fin n ↦ bivariateParetoLaw ((i : ℝ) + 1)))
      atTop (nhds (3 - 4 * Real.log 2)) := by
  let f : ℝ → ℝ := fun x ↦ -x / 2 + 1 - 1 / (1 + x)
  have hf_eq : ∀ x : ℝ, 1 + x ≠ 0 → f x = x * (1 - x) / (2 * (1 + x)) := fun x hx ↦ by
    dsimp [f]; field_simp [hx]; ring
  have hf_lip : ∀ x y : ℝ, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → |f x - f y| ≤ |x - y| := by
    intro x y hx hy
    have hden_pos : (0 : ℝ) < (1 + x) * (1 + y) := by nlinarith [hx.1, hy.1]
    have hdiff : f x - f y = (x - y) * (-1 / 2 + 1 / ((1 + x) * (1 + y))) := by
      dsimp [f]; field_simp [(by linarith [hx.1] : 1 + x ≠ 0), (by linarith [hy.1] : 1 + y ≠ 0)]
      ring
    have hslope_le : -1 / 2 + 1 / ((1 + x) * (1 + y)) ≤ 1 := by
      have : 1 / ((1 + x) * (1 + y)) ≤ 1 :=
        (div_le_one hden_pos).mpr (by nlinarith [hx.1, hy.1])
      linarith
    have hslope_ge : -1 ≤ -1 / 2 + 1 / ((1 + x) * (1 + y)) := by
      have : (0 : ℝ) ≤ 1 / ((1 + x) * (1 + y)) := by positivity
      linarith
    rw [hdiff, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨hslope_ge, hslope_le⟩)
  have hriemann : Tendsto (fun n : ℕ ↦
      (∑ j ∈ Finset.Icc 1 n, f ((j : ℝ) / (n : ℝ))) / (n : ℝ))
      atTop (nhds (3 / 4 - Real.log 2)) := by
    rw [← integral_pareto_limit_profile, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε + 1)
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_of_max_le_right hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let a : ℕ → ℝ := fun k ↦ (k : ℝ) / (n : ℝ)
    have hf_cont : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → IntervalIntegrable f volume u v :=
      fun u v hu hv ↦ by
        refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
        have hx0 : 0 ≤ x := by
          rcases le_total u v with hle | hge
          · rw [uIcc_of_le hle] at hx; linarith [hx.1]
          · rw [uIcc_of_ge hge] at hx; linarith [hx.1]
        have hx1 : 1 + x ≠ 0 := by linarith
        dsimp [f]; fun_prop (disch := assumption)
    have hsplit : (∫ x in (0 : ℝ)..1, f x) =
        ∑ k ∈ Finset.range n, ∫ x in a k..a (k + 1), f x := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := n) (f := f)
        (fun k _ ↦ hf_cont _ _ (by dsimp [a]; positivity) (by dsimp [a]; positivity))
      rw [show a 0 = 0 by simp [a], show a n = 1 by simp [a, div_self hn_pos.ne']] at h
      exact h.symm
    have hsum_f : (∑ j ∈ Finset.Icc 1 n, f ((j : ℝ) / (n : ℝ))) / (n : ℝ) =
        ∑ k ∈ Finset.range n, (f (a (k + 1)) * (1 / (n : ℝ))) := by
      have hIcc_range : (∑ j ∈ Finset.Icc 1 n, f ((j : ℝ) / (n : ℝ))) =
          ∑ k ∈ Finset.range n, f (a (k + 1)) := by
        refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
        · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; simp only [Finset.mem_Icc] at hj
          simp [a, show ((j - 1 + 1 : ℕ) : ℝ) = (j : ℝ) by congr 1; omega]
      rw [hIcc_range, Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [Real.dist_eq, hsum_f, hsplit, ← Finset.sum_sub_distrib]
    have hstep_le : ∀ k ∈ Finset.range n,
        |f (a (k + 1)) * (1 / (n : ℝ)) - ∫ x in a k..a (k + 1), f x| ≤ 1 / (n : ℝ) ^ 2 := by
      intro k hk; simp only [Finset.mem_range] at hk
      have hle : a k ≤ a (k + 1) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hn_pos.le
      have hlen : a (k + 1) - a k = 1 / (n : ℝ) := by dsimp [a]; push_cast; ring
      have hconst : f (a (k + 1)) * (1 / (n : ℝ)) = ∫ _x in a k..a (k + 1), f (a (k + 1)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen, mul_comm]
      rw [hconst, ← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        (hf_cont _ _ (by dsimp [a]; positivity) (by dsimp [a]; positivity))]
      refine (intervalIntegral.abs_integral_le_integral_abs hle).trans ?_
      have hk1_le : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hk)
      have hak_le1 : a (k + 1) ≤ 1 := by
        dsimp [a]; push_cast; exact (div_le_one hn_pos).mpr hk1_le
      have hint_abs : IntervalIntegrable (fun x : ℝ ↦ |f (a (k + 1)) - f x|) volume
          (a k) (a (k + 1)) := by
        refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
        rw [uIcc_of_le hle] at hx
        have hx0 : 0 ≤ x := le_trans (by dsimp [a]; positivity) hx.1
        have hx1 : 1 + x ≠ 0 := by linarith
        dsimp [f]; fun_prop (disch := assumption)
      have hmono := intervalIntegral.integral_mono_on hle hint_abs
        (continuous_const.intervalIntegrable _ _)
        (fun x hx ↦ by
          have hx_mem : x ∈ Icc (0 : ℝ) 1 :=
            ⟨le_trans (by dsimp [a]; positivity) hx.1, le_trans hx.2 hak_le1⟩
          have hak_mem : a (k + 1) ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [a]; positivity, hak_le1⟩
          calc |f (a (k + 1)) - f x| ≤ |a (k + 1) - x| := hf_lip _ _ hak_mem hx_mem
            _ = a (k + 1) - x := abs_of_nonneg (sub_nonneg.mpr hx.2)
            _ ≤ a (k + 1) - a k := by linarith [hx.1]
            _ = 1 / (n : ℝ) := hlen)
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at hmono
      calc (∫ x in a k..a (k + 1), |f (a (k + 1)) - f x|)
          ≤ 1 / (n : ℝ) * (1 / (n : ℝ)) := hmono
        _ = 1 / (n : ℝ) ^ 2 := by ring
    have hN' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_of_max_le_left hn)
    have hlt : 1 / ε < (n : ℝ) := by linarith
    calc |∑ k ∈ Finset.range n, (f (a (k + 1)) * (1 / (n : ℝ)) - ∫ x in a k..a (k + 1), f x)|
        ≤ ∑ _k ∈ Finset.range n, (1 / (n : ℝ) ^ 2) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hstep_le)
      _ = 1 / (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hn_pos.ne']
      _ < ε := by
          rw [div_lt_iff₀ hn_pos]
          calc (1 : ℝ) = ε * (1 / ε) := by field_simp [hε.ne']
            _ < ε * (n : ℝ) := mul_lt_mul_of_pos_left hlt hε
            _ = ε * (n : ℝ) := rfl
  let g_err : ℕ → ℝ := fun n ↦
    (∑ j ∈ Finset.Icc 1 n,
      (((j : ℝ) * ((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ))) /
        ((2 * (j : ℝ) + 1) * ((n : ℝ) + (j : ℝ) + 1)) -
      (n : ℝ) * f ((j : ℝ) / (n : ℝ)))) / (n : ℝ) ^ 2
  have hg_err_lim : Tendsto g_err atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_one_div_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      refine div_nonneg (Finset.sum_nonneg fun j hj ↦ ?_) (sq_nonneg _)
      simp only [Finset.mem_Icc] at hj
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [hf_eq _ (by positivity), show (n : ℝ) * (((j : ℝ) / (n : ℝ)) * (1 - (j : ℝ) / (n : ℝ)) /
        (2 * (1 + (j : ℝ) / (n : ℝ)))) = ((j : ℝ) * ((n : ℝ) - (j : ℝ))) /
        (2 * ((n : ℝ) + (j : ℝ))) by field_simp [hn_pos.ne'], sub_nonneg,
        div_le_div_iff₀ (by positivity) (by positivity)]
      rcases eq_or_lt_of_le hj.2 with rfl | hjn
      · simp
      · have hj1_le : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hjn)
        nlinarith [mul_nonneg hj_pos.le (sub_nonneg.mpr hj1_le)]
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsum_le :
          (∑ j ∈ Finset.Icc 1 n,
            (((j : ℝ) * ((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ))) /
              ((2 * (j : ℝ) + 1) * ((n : ℝ) + (j : ℝ) + 1)) -
            (n : ℝ) * f ((j : ℝ) / (n : ℝ)))) ≤ (n : ℝ) / 2 := by
        calc (∑ j ∈ Finset.Icc 1 n,
              (((j : ℝ) * ((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ))) /
                ((2 * (j : ℝ) + 1) * ((n : ℝ) + (j : ℝ) + 1)) -
              (n : ℝ) * f ((j : ℝ) / (n : ℝ))))
            ≤ ∑ _j ∈ Finset.Icc 1 n, (1 / 2 : ℝ) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              simp only [Finset.mem_Icc] at hj
              have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
              have hj_le : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hj.2
              rw [hf_eq _ (by positivity), show (n : ℝ) * (((j : ℝ) / (n : ℝ)) *
                (1 - (j : ℝ) / (n : ℝ)) / (2 * (1 + (j : ℝ) / (n : ℝ)))) =
                ((j : ℝ) * ((n : ℝ) - (j : ℝ))) / (2 * ((n : ℝ) + (j : ℝ))) by
                  field_simp [hn_pos.ne']]
              have hd1 : (0 : ℝ) < (2 * (j : ℝ) + 1) * ((n : ℝ) + (j : ℝ) + 1) := by positivity
              have hd2 : (0 : ℝ) < 2 * ((n : ℝ) + (j : ℝ)) := by positivity
              have hdiff_eq :
                  ((j : ℝ) * ((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ))) /
                    ((2 * (j : ℝ) + 1) * ((n : ℝ) + (j : ℝ) + 1)) -
                  ((j : ℝ) * ((n : ℝ) - (j : ℝ))) / (2 * ((n : ℝ) + (j : ℝ))) =
                  ((j : ℝ) * ((n : ℝ) - (j : ℝ)) * ((n : ℝ) - (j : ℝ) - 1)) /
                    (2 * (2 * (j : ℝ) + 1) * ((n : ℝ) + (j : ℝ)) * ((n : ℝ) + (j : ℝ) + 1)) := by
                field_simp [hd1.ne', hd2.ne']; ring
              have hpoly :
                  (2 * (j : ℝ) + 1) * ((n : ℝ) + (j : ℝ)) * ((n : ℝ) + (j : ℝ) + 1) -
                  (j : ℝ) * ((n : ℝ) - (j : ℝ)) * ((n : ℝ) - (j : ℝ) - 1) =
                  ((j : ℝ) + 1) * (n : ℝ) ^ 2 + (6 * (j : ℝ) ^ 2 + 5 * (j : ℝ) + 1) * (n : ℝ) +
                  (j : ℝ) * ((j : ℝ) + 1) ^ 2 := by ring
              rw [hdiff_eq, div_le_iff₀ (by positivity)]; nlinarith
          _ = (n : ℝ) / 2 := by simp; ring
      exact (div_le_div_of_nonneg_right hsum_le (sq_nonneg _)).trans_eq
        (by field_simp [hn_pos.ne'])
  have hpref : Tendsto (fun n : ℕ ↦ 4 * (n : ℝ) / ((n : ℝ) - 1)) atTop (nhds 4) := by
    have heq : ∀ᶠ n : ℕ in atTop, 4 * (n : ℝ) / ((n : ℝ) - 1) = 4 / (1 - 1 / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn1 : (n : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
      field_simp [hn0, hn1]
    rw [tendsto_congr' heq]
    have hdiv : Tendsto (fun n : ℕ ↦ (4 : ℝ) / (1 - 1 / (n : ℝ))) atTop (nhds (4 / (1 - 0))) :=
      (tendsto_const_nhds (x := (4 : ℝ))).div
        (tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat) (by norm_num)
    rw [show (4 : ℝ) / (1 - 0) = 4 by norm_num] at hdiv; exact hdiv
  have heq_main : ∀ᶠ n : ℕ in atTop,
      nonIdenticalKendallTauOfLaws (fun i : Fin n ↦ bivariateParetoLaw ((i : ℝ) + 1)) =
        (4 * (n : ℝ) / ((n : ℝ) - 1)) *
          (g_err n + (∑ j ∈ Finset.Icc 1 n, f ((j : ℝ) / (n : ℝ))) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [nonIdenticalKendallTauOfLaws_bivariateParetoLaw_nat hn]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
    have hsum_split :
        (∑ j ∈ Finset.Icc 1 n,
          (((j : ℝ) * ((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ))) /
            ((2 * (j : ℝ) + 1) * ((n : ℝ) + (j : ℝ) + 1)) -
          (n : ℝ) * f ((j : ℝ) / (n : ℝ)))) / (n : ℝ) ^ 2 =
        (∑ j ∈ Finset.Icc 1 n,
          ((j : ℝ) * ((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ))) /
            ((2 * (j : ℝ) + 1) * ((n : ℝ) + (j : ℝ) + 1))) / (n : ℝ) ^ 2 -
        (∑ j ∈ Finset.Icc 1 n, f ((j : ℝ) / (n : ℝ))) / (n : ℝ) := by
      rw [Finset.sum_sub_distrib, sub_div, ← Finset.mul_sum]
      congr 1; field_simp [hn0]
    dsimp [g_err]
    rw [hsum_split]
    generalize (∑ j ∈ Finset.Icc 1 n, ((j : ℝ) * ((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ))) /
      ((2 * (j : ℝ) + 1) * ((n : ℝ) + (j : ℝ) + 1))) = S₁
    generalize (∑ j ∈ Finset.Icc 1 n, f ((j : ℝ) / (n : ℝ))) = S₂
    field_simp [hn0, hn1]; ring
  rw [tendsto_congr' heq_main]
  convert hpref.mul (hg_err_lim.add hriemann) using 2; ring

/-- **Erratum counterexample (Section 3, Example 3, line 412)**: for `t₁ = 1` and `t₂ = 2`,
`E[F_{t₁}(X₂, Y₂)] = 1 / 6 ≠ 1 / 2 = (t₂^2 + t₂) / ((t₁ + t₂)(t₁ + t₂ + 1))`. -/
theorem erratum_bivariateParetoLaw_crossConcordance_index_swap :
    lawCrossConcordance
        (fun k : Fin 2 ↦ if k = 0 then bivariateParetoLaw 2 else bivariateParetoLaw 1) 0 1 ≠
      ((2 : ℝ) ^ 2 + 2) / ((1 + 2) * (1 + 2 + 1)) := by
  intro h
  rw [lawCrossConcordance_bivariateParetoLaw (by norm_num)] at h
  · norm_num at h
  · norm_num

/-- **Erratum counterexample (Section 3, Example 3, line 420)**: for `t_i = i`, `\tau_n` does
not converge to the rounded decimal `0.2275` (since its exact limit `3 - 4 log 2` is strictly
smaller than `0.2275`). -/
theorem erratum_bivariateParetoLaw_limit_ne_rounded :
    ¬ Tendsto (fun n : ℕ ↦
        nonIdenticalKendallTauOfLaws (fun i : Fin n ↦ bivariateParetoLaw ((i : ℝ) + 1)))
      atTop (nhds 0.2275) := by
  intro h
  have heq := tendsto_nhds_unique tendsto_nonIdenticalKendallTauOfLaws_bivariateParetoLaw_nat h
  linarith [Real.log_two_gt_d9]

end BivariateParetoExample

end Papers.arxiv_2603_25055

end
