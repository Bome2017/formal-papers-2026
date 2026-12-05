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
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Farlie–Gumbel–Morgenstern (FGM) Copula Example for Non-Identical Kendall Tau

This module formalizes Section 3, Example 2 (lines 384–401) of Alexei Stepanov, *"Kendall
Correlation Coefficient for non-Identically Distributed Variables"* (`arXiv:2603.25055v1`),
constructing the Farlie–Gumbel–Morgenstern (FGM) bivariate probability laws `fgmLaw t` on
`(0, 1)^2` for `|t| ≤ 1`, deriving their joint CDF `xy + t(x - x^2)(y - y^2)`, pairwise
cross-concordance `1/4 + (t_1 + t_2)/36`, exact `\tau_n = 2 (∑ t_i) / (9 n)`, and asymptotic limits
in Example 2.1 (`t_i = 1 / i`, `\tau_n → 0`) and Example 2.2 (`t_i = 3 / 5 - 1 / i`,
`\tau_n → 2 / 15`).

## Main declarations

* `Papers.arxiv_2603_25055.fgmDensity`, `Papers.arxiv_2603_25055.fgmLaw`,
  `Papers.arxiv_2603_25055.jointCdf_fgmLaw`: FGM density, probability measure, and joint CDF.
* `Papers.arxiv_2603_25055.lawCrossConcordance_fgmLaw`,
  `Papers.arxiv_2603_25055.sum_lawCrossConcordance_fgmLaw`,
  `Papers.arxiv_2603_25055.nonIdenticalKendallTauOfLaws_fgmLaw`,
  `Papers.arxiv_2603_25055.kendallTau_fgmLaw`: exact cross-concordance and `\tau_n`.
* `Papers.arxiv_2603_25055.tendsto_nonIdenticalKendallTauOfLaws_fgmLaw_inv`,
  `Papers.arxiv_2603_25055.tendsto_nonIdenticalKendallTauOfLaws_fgmLaw_three_fifths_sub_inv`:
  Examples 2.1 and 2.2.

## Source correspondence

* Section 3, Example 2 (`Kendall_non-Identically_Distributed.tex`, lines 384–401):
  `fgmDensity`, `fgmLaw`, `jointCdf_fgmLaw`, `lawCrossConcordance_fgmLaw`,
  `sum_lawCrossConcordance_fgmLaw`, `nonIdenticalKendallTauOfLaws_fgmLaw`,
  `tendsto_nonIdenticalKendallTauOfLaws_fgmLaw_inv`,
  `tendsto_nonIdenticalKendallTauOfLaws_fgmLaw_three_fifths_sub_inv`.

## Formalization Notes

* In Example 2 (`Kendall_non-Identically_Distributed.tex`, line 392), the double-sum symbol
  `\sum_{i=1}^n \sum_{j \ne i}` is omitted on the left-hand side of
  `n(n - 1)/4 + (n - 1)\sum_{i=1}^n t_i / 18`; the resulting formula for `\tau_n` in line 396 is
  unaffected.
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

section FGMExample

/-- Joint probability density `f_t(x, y) = 1 + t (1 - 2x)(1 - 2y)` on `(0, 1)^2` of the
Farlie–Gumbel–Morgenstern (FGM) copula with dependence parameter `t ∈ [-1, 1]`. -/
@[expose] def fgmDensity (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 then
    1 + t * (1 - 2 * p.1) * (1 - 2 * p.2)
  else 0

/-- Definitional unfolding of `fgmDensity`. -/
theorem fgmDensity_def (t : ℝ) (p : ℝ × ℝ) :
    fgmDensity t p =
      if p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 then
        1 + t * (1 - 2 * p.1) * (1 - 2 * p.2)
      else 0 := rfl

/-- Evaluation of `fgmDensity` inside `(0, 1)^2`. -/
@[simp]
theorem fgmDensity_of_mem {t : ℝ} {p : ℝ × ℝ} (hp : p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1) :
    fgmDensity t p = 1 + t * (1 - 2 * p.1) * (1 - 2 * p.2) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hp h

/-- Evaluation of `fgmDensity` outside `(0, 1)^2`. -/
theorem fgmDensity_of_notMem {t : ℝ} {p : ℝ × ℝ}
    (hp : ¬(p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1)) :
    fgmDensity t p = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hp

/-- Nonnegativity of `fgmDensity t` when `|t| ≤ 1`. -/
theorem fgmDensity_nonneg {t : ℝ} (ht : |t| ≤ 1) (p : ℝ × ℝ) : 0 ≤ fgmDensity t p := by
  by_cases hp : p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1
  · rw [fgmDensity_of_mem hp]
    have hx : |1 - 2 * p.1| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩
    have hy : |1 - 2 * p.2| ≤ 1 := abs_le.mpr ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩
    have hprod : |t * (1 - 2 * p.1) * (1 - 2 * p.2)| ≤ 1 := by
      rw [abs_mul, abs_mul]
      calc |t| * |1 - 2 * p.1| * |1 - 2 * p.2| ≤ 1 * 1 * 1 :=
            mul_le_mul (mul_le_mul ht hx (abs_nonneg _) zero_le_one) hy (abs_nonneg _)
              (by norm_num)
        _ = 1 := by norm_num
    linarith [(abs_le.mp hprod).1]
  · rw [fgmDensity_of_notMem hp]

/-- Borel measurability of `fgmDensity t`. -/
@[fun_prop]
theorem measurable_fgmDensity (t : ℝ) : Measurable (fgmDensity t) := by
  have hset : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1} :=
    (measurableSet_Ioo.preimage measurable_fst).inter (measurableSet_Ioo.preimage measurable_snd)
  refine Measurable.ite hset ?_ measurable_const; fun_prop

/-- Lebesgue integrability of `fgmDensity t` on `ℝ × ℝ`. -/
theorem integrable_fgmDensity (t : ℝ) : Integrable (fgmDensity t) := by
  let S : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  have hfin : volume S < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top
  refine Integrable.mono'
    ((integrableOn_const (C := 1 + |t|) hfin.ne).integrable_indicator
      (measurableSet_Ioo.prod measurableSet_Ioo))
    (measurable_fgmDensity t).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  by_cases hp : p ∈ S
  · rw [indicator_of_mem hp, Real.norm_eq_abs, fgmDensity_of_mem hp]
    have hx : |1 - 2 * p.1| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩
    have hy : |1 - 2 * p.2| ≤ 1 := abs_le.mpr ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩
    calc |1 + t * (1 - 2 * p.1) * (1 - 2 * p.2)|
        ≤ |(1 : ℝ)| + |t * (1 - 2 * p.1) * (1 - 2 * p.2)| := abs_add_le _ _
      _ = 1 + |t| * |1 - 2 * p.1| * |1 - 2 * p.2| := by rw [abs_one, abs_mul, abs_mul]
      _ ≤ 1 + |t| * 1 * 1 := by gcongr
      _ = 1 + |t| := by ring
  · rw [indicator_of_notMem hp, fgmDensity_of_notMem hp, norm_zero]

private lemma integral_poly_zero_one (a b c : ℝ) :
    (∫ u in (0 : ℝ)..1, (a + b * u + c * u ^ 2)) = a + b / 2 + c / 3 := by
  let F : ℝ → ℝ := fun u ↦ a * u + b * u ^ 2 / 2 + c * u ^ 3 / 3
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt F (a + b * u + c * u ^ 2) u := fun u _ ↦ by
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * u ^ 2) u := by simpa using hasDerivAt_pow 3 u
    dsimp [F]
    convert (((hasDerivAt_id u).const_mul a).add ((h2.const_mul b).div_const 2)).add
      ((h3.const_mul c).div_const 3) using 1
    · ext v
      simp only [Pi.add_apply, id_eq, div_eq_mul_inv]
    · ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun u : ℝ ↦ a + b * u + c * u ^ 2).intervalIntegrable 0 1)]
  dsimp [F]; ring

private lemma integral_Ioo_fgm_x (t x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (∫ u in Ioo (0 : ℝ) 1, (Iic x).indicator (fun _ ↦ (1 : ℝ)) u * (1 + t * (1 - 2 * u))) =
      x + t * (x - x ^ 2) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hint1 : IntervalIntegrable
      (fun u : ℝ ↦ (Iic x).indicator (fun _ ↦ (1 : ℝ)) u * (1 + t * (1 - 2 * u))) volume 0 x :=
    ((by fun_prop : Continuous fun u : ℝ ↦ 1 + t * (1 - 2 * u)).intervalIntegrable 0 x).congr
      (fun u hu ↦ by rw [uIoc_of_le hx0] at hu; simp [hu.2])
  have hint2 : IntervalIntegrable
      (fun u : ℝ ↦ (Iic x).indicator (fun _ ↦ (1 : ℝ)) u * (1 + t * (1 - 2 * u))) volume x 1 :=
    ((continuous_const (y := (0 : ℝ))).intervalIntegrable x 1).congr
      (fun u hu ↦ by
        rw [uIoc_of_le hx1] at hu
        have hnot : u ∉ Iic x := not_le.mpr hu.1
        simp [hnot])
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have h1 : (∫ u in (0 : ℝ)..x,
      (Iic x).indicator (fun _ ↦ (1 : ℝ)) u * (1 + t * (1 - 2 * u))) = x + t * (x - x ^ 2) := by
    have hcongr : (∫ u in (0 : ℝ)..x,
        (Iic x).indicator (fun _ ↦ (1 : ℝ)) u * (1 + t * (1 - 2 * u))) =
        ∫ u in (0 : ℝ)..x, (1 + t * (1 - 2 * u)) :=
      intervalIntegral.integral_congr fun u hu ↦ by rw [uIcc_of_le hx0] at hu; simp [hu.2]
    rw [hcongr]
    let F : ℝ → ℝ := fun u ↦ u + t * (u - u ^ 2)
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) x, HasDerivAt F (1 + t * (1 - 2 * u)) u := fun u _ ↦ by
      have hp : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
      convert (hasDerivAt_id u).add (((hasDerivAt_id u).sub hp).const_mul t) using 1
      ext w; dsimp [F]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun u : ℝ ↦ 1 + t * (1 - 2 * u)).intervalIntegrable 0 x)]
    dsimp [F]; ring
  have h2 : (∫ u in x..1,
      (Iic x).indicator (fun _ ↦ (1 : ℝ)) u * (1 + t * (1 - 2 * u))) = 0 := by
    have hcongr : (∫ u in x..1,
        (Iic x).indicator (fun _ ↦ (1 : ℝ)) u * (1 + t * (1 - 2 * u))) =
        ∫ _u in x..1, (0 : ℝ) :=
      intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ by
        rw [uIoc_of_le hx1] at hu; simp [not_le.mpr hu.1])
    rw [hcongr, intervalIntegral.integral_zero]
  linarith [hsplit, h1, h2]

/-- Total integral of `fgmDensity t` over `ℝ × ℝ` equals `1` for every `t : ℝ`. -/
theorem integral_fgmDensity_eq_one (t : ℝ) : ∫ p : ℝ × ℝ, fgmDensity t p = 1 := by
  rw [Measure.volume_eq_prod, integral_prod _
    (by rw [← Measure.volume_eq_prod]; exact integrable_fgmDensity t)]
  have hinner : ∀ x : ℝ, (∫ y : ℝ, fgmDensity t (x, y)) =
      (Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hx]
      have heq : (fun y : ℝ ↦ fgmDensity t (x, y)) =
          (Ioo (0 : ℝ) 1).indicator (fun y ↦ 1 + t * (1 - 2 * x) * (1 - 2 * y)) := by
        ext y; by_cases hy : y ∈ Ioo (0 : ℝ) 1 <;> simp [fgmDensity_of_notMem, hx, hy]
      rw [heq, integral_indicator measurableSet_Ioo,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      have hpoly : (∫ y in (0 : ℝ)..1, (1 + t * (1 - 2 * x) * (1 - 2 * y))) =
          ∫ y in (0 : ℝ)..1,
            ((1 + t * (1 - 2 * x)) + (-2 * t * (1 - 2 * x)) * y + 0 * y ^ 2) :=
        intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hpoly, integral_poly_zero_one]; ring
    · rw [indicator_of_notMem hx]
      have hzero : (fun y : ℝ ↦ fgmDensity t (x, y)) = 0 := by
        ext y; simp [fgmDensity_of_notMem, hx]
      simp [hzero]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Ioo,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hpoly : (∫ x in (0 : ℝ)..1, (1 : ℝ)) = ∫ x in (0 : ℝ)..1, (1 + 0 * x + 0 * x ^ 2) :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hpoly, integral_poly_zero_one]; ring

/-- The Farlie–Gumbel–Morgenstern (FGM) bivariate probability measure on `ℝ × ℝ` with parameter
`t`. -/
@[expose] def fgmLaw (t : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity (fun p ↦ ENNReal.ofReal (fgmDensity t p))

/-- Definitional unfolding of `fgmLaw`. -/
theorem fgmLaw_def (t : ℝ) :
    fgmLaw t = volume.withDensity (fun p ↦ ENNReal.ofReal (fgmDensity t p)) := rfl

/-- When `|t| ≤ 1`, `fgmLaw t` is a probability measure on `ℝ × ℝ`. -/
theorem isProbabilityMeasure_fgmLaw {t : ℝ} (ht : |t| ≤ 1) : IsProbabilityMeasure (fgmLaw t) :=
  isProbabilityMeasure_withDensity_of_integral_one (integrable_fgmDensity t)
    (fgmDensity_nonneg ht) (integral_fgmDensity_eq_one t)

/-- The first marginal of `fgmLaw t` is atom-free. -/
theorem nullSingletonClass_fgmLaw_fst (t : ℝ) : NullSingletonClass (fgmLaw t).fst :=
  nullSingletonClass_fst_withDensity (fgmDensity t)

/-- The second marginal of `fgmLaw t` is atom-free. -/
theorem nullSingletonClass_fgmLaw_snd (t : ℝ) : NullSingletonClass (fgmLaw t).snd :=
  nullSingletonClass_snd_withDensity (fgmDensity t)

/-- **Joint CDF of the FGM copula (Section 3, Example 2, line 386)**:
for `|t| ≤ 1` and `x, y ∈ [0, 1]`,
`F_t(x, y) = x y + t (x - x^2)(y - y^2)`. -/
theorem jointCdf_fgmLaw {t : ℝ} (ht : |t| ≤ 1) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    ProbabilityTheory.jointCdf (fgmLaw t) x y = x * y + t * (x - x ^ 2) * (y - y ^ 2) := by
  rw [fgmLaw_def, jointCdf_withDensity_eq_iterated_integral (measurable_fgmDensity t)
    (fgmDensity_nonneg ht) (integrable_fgmDensity t) (integral_fgmDensity_eq_one t)]
  have hinner : ∀ u : ℝ, (∫ v : ℝ,
      (Iic x).indicator (fun _ ↦ (1 : ℝ)) u *
        ((Iic y).indicator (fun _ ↦ (1 : ℝ)) v * fgmDensity t (u, v))) =
      (Ioo (0 : ℝ) 1).indicator (fun u ↦
        (Iic x).indicator (fun _ ↦ (1 : ℝ)) u * (y + t * (1 - 2 * u) * (y - y ^ 2))) u := by
    intro u
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hu, integral_const_mul]
      have heq_v : (fun v : ℝ ↦ (Iic y).indicator (fun _ ↦ (1 : ℝ)) v * fgmDensity t (u, v)) =
          (Ioo (0 : ℝ) 1).indicator (fun v ↦
            (Iic y).indicator (fun _ ↦ (1 : ℝ)) v * (1 + t * (1 - 2 * u) * (1 - 2 * v))) := by
        ext v; by_cases hv : v ∈ Ioo (0 : ℝ) 1 <;> simp [fgmDensity_of_notMem, hu, hv]
      rw [heq_v, integral_indicator measurableSet_Ioo,
        integral_Ioo_fgm_x (t * (1 - 2 * u)) y hy.1 hy.2]
    · rw [indicator_of_notMem hu]
      have hzero : (fun v : ℝ ↦ (Iic x).indicator (fun _ ↦ (1 : ℝ)) u *
          ((Iic y).indicator (fun _ ↦ (1 : ℝ)) v * fgmDensity t (u, v))) = 0 := by
        ext v; simp [fgmDensity_of_notMem, hu]
      simp [hzero]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Ioo]
  have hlin : (fun u : ℝ ↦ (Iic x).indicator (fun _ ↦ (1 : ℝ)) u *
      (y + t * (1 - 2 * u) * (y - y ^ 2))) =
      fun u ↦ (y - t * (y - y ^ 2)) *
          ((Iic x).indicator (fun _ ↦ (1 : ℝ)) u * (1 + 0 * (1 - 2 * u))) +
        (t * (y - y ^ 2)) *
          ((Iic x).indicator (fun _ ↦ (1 : ℝ)) u * (1 + 1 * (1 - 2 * u))) := by
    ext u; ring
  have hint_ind : IntegrableOn (fun u : ℝ ↦ (Iic x).indicator (fun _ ↦ (1 : ℝ)) u) (Ioo 0 1) :=
    (integrableOn_const (C := (1 : ℝ)) measure_Ioo_lt_top.ne).indicator measurableSet_Iic
  have hint_lin : IntegrableOn (fun u : ℝ ↦ (Iic x).indicator (fun _ ↦ (1 : ℝ)) u *
      (1 + 1 * (1 - 2 * u))) (Ioo 0 1) := by
    refine (integrableOn_const (C := (2 : ℝ)) measure_Ioo_lt_top.ne).mono'
      (((measurable_const.indicator measurableSet_Iic).mul (by fun_prop)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
    by_cases hux : u ≤ x
    · simp only [mem_Iic, hux, indicator_of_mem, one_mul, Real.norm_eq_abs]
      rw [abs_of_nonneg (by linarith [hu.2])]
      linarith [hu.1]
    · simp [hux]
  rw [hlin, integral_add (hint_ind.congr_fun (fun u _ ↦ by simp) measurableSet_Ioo |>.const_mul _)
    (hint_lin.const_mul (t * (y - y ^ 2))), integral_const_mul, integral_const_mul,
    integral_Ioo_fgm_x 0 x hx.1 hx.2, integral_Ioo_fgm_x 1 x hx.1 hx.2]
  ring

/-- **Pairwise cross-concordance for the FGM copula**: for `|t₁| ≤ 1` and `|t₂| ≤ 1`,
`E[F_{t₁}(X₂, Y₂)] = 1 / 4 + (t₁ + t₂) / 36`. -/
theorem lawCrossConcordance_fgmLaw {t₁ t₂ : ℝ} (ht₁ : |t₁| ≤ 1) (ht₂ : |t₂| ≤ 1) :
    lawCrossConcordance (fun k : Fin 2 ↦ if k = 0 then fgmLaw t₂ else fgmLaw t₁) 0 1 =
      1 / 4 + (t₁ + t₂) / 36 := by
  rw [lawCrossConcordance_eq_integral_density
    (fun k : Fin 2 ↦ if k = 0 then fgmLaw t₂ else fgmLaw t₁) 0 1
    (measurable_fgmDensity t₂) (fgmDensity_nonneg ht₂) (fgmLaw_def t₂)]
  simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
  let S : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  have heq_ind : (fun p : ℝ × ℝ ↦ ProbabilityTheory.jointCdf (fgmLaw t₁) p.1 p.2 *
      fgmDensity t₂ p) = S.indicator (fun p : ℝ × ℝ ↦
      (p.1 * p.2 + t₁ * (p.1 - p.1 ^ 2) * (p.2 - p.2 ^ 2)) *
        (1 + t₂ * (1 - 2 * p.1) * (1 - 2 * p.2))) := by
    ext p; by_cases hp : p ∈ S
    · rw [indicator_of_mem hp, fgmDensity_of_mem hp,
        jointCdf_fgmLaw ht₁ (Ioo_subset_Icc_self hp.1) (Ioo_subset_Icc_self hp.2)]
    · rw [indicator_of_notMem hp, fgmDensity_of_notMem hp, mul_zero]
  rw [heq_ind, integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod _ (by
      rw [← Measure.volume_eq_prod]
      exact (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦ _).continuousOn).mono_set
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))]
  have hinner : ∀ x : ℝ, (∫ y in Ioo (0 : ℝ) 1,
      (x * y + t₁ * (x - x ^ 2) * (y - y ^ 2)) *
        (1 + t₂ * (1 - 2 * x) * (1 - 2 * y))) =
      x * (1 / 2 - t₂ * (1 - 2 * x) / 6) + t₁ * (x - x ^ 2) * (1 / 6) := by
    intro x
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hsplit_y : (∫ y in (0 : ℝ)..1,
        (x * y + t₁ * (x - x ^ 2) * (y - y ^ 2)) *
          (1 + t₂ * (1 - 2 * x) * (1 - 2 * y))) =
        (∫ y in (0 : ℝ)..1, (x * y * (1 + t₂ * (1 - 2 * x) * (1 - 2 * y)))) +
        (∫ y in (0 : ℝ)..1, (t₁ * (x - x ^ 2) * (y - y ^ 2) *
          (1 + t₂ * (1 - 2 * x) * (1 - 2 * y)))) := by
      rw [← intervalIntegral.integral_add
        ((by fun_prop : Continuous fun y : ℝ ↦ _).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun y : ℝ ↦ _).intervalIntegrable 0 1)]
      exact intervalIntegral.integral_congr fun y _ ↦ by ring
    rw [hsplit_y]
    have hy1 : (∫ y in (0 : ℝ)..1, (x * y * (1 + t₂ * (1 - 2 * x) * (1 - 2 * y)))) =
        x * (1 / 2 - t₂ * (1 - 2 * x) / 6) := by
      convert integral_poly_zero_one 0 (x * (1 + t₂ * (1 - 2 * x)))
        (-2 * t₂ * x * (1 - 2 * x)) using 2
      · ext y; ring
      · ring
    have hy2 : (∫ y in (0 : ℝ)..1,
        (t₁ * (x - x ^ 2) * (y - y ^ 2) * (1 + t₂ * (1 - 2 * x) * (1 - 2 * y)))) =
        t₁ * (x - x ^ 2) * (1 / 6) := by
      have hfac : (∫ y in (0 : ℝ)..1,
          (t₁ * (x - x ^ 2) * (y - y ^ 2) * (1 + t₂ * (1 - 2 * x) * (1 - 2 * y)))) =
          (t₁ * (x - x ^ 2)) * ∫ y in (0 : ℝ)..1,
            ((y - y ^ 2) * (1 + t₂ * (1 - 2 * x) * (1 - 2 * y))) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun y _ ↦ by ring
      rw [hfac]
      let a : ℝ := t₂ * (1 - 2 * x)
      let G : ℝ → ℝ := fun y ↦ y ^ 2 / 2 - y ^ 3 / 3 + a * (y ^ 2 / 2 - y ^ 3 + y ^ 4 / 2)
      have hderivG : ∀ y ∈ uIcc (0 : ℝ) 1,
          HasDerivAt G ((y - y ^ 2) * (1 + a * (1 - 2 * y))) y := fun y _ ↦ by
        have h2 : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
        have h3 : HasDerivAt (fun z : ℝ ↦ z ^ 3) (3 * y ^ 2) y := by simpa using hasDerivAt_pow 3 y
        have h4 : HasDerivAt (fun z : ℝ ↦ z ^ 4) (4 * y ^ 3) y := by simpa using hasDerivAt_pow 4 y
        convert ((h2.div_const 2).sub (h3.div_const 3)).add
          (((h2.div_const 2).sub h3 |>.add (h4.div_const 2)).const_mul a) using 1
        simp only [div_eq_mul_inv]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderivG
        ((by fun_prop : Continuous fun y : ℝ ↦ _).intervalIntegrable 0 1)]
      dsimp [G]; ring
    linarith [hy1, hy2]
  simp_rw [hinner]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  convert integral_poly_zero_one 0 (1 / 2 - t₂ / 6 + t₁ / 6) (t₂ / 3 - t₁ / 6) using 1
  · congr 1; ext x; ring
  · ring

/-- **Double-sum cross-concordance for FGM observations (Section 3, Example 2, line 392)**:
for `∀ i : Fin n, |t i| ≤ 1`,
`∑_{i} ∑_{j ≠ i} E[F_i(X_j, Y_j)] = n (n - 1) / 4 + (n - 1) (∑_{i} t_i) / 18`. -/
theorem sum_lawCrossConcordance_fgmLaw {n : ℕ} {t : Fin n → ℝ} (ht : ∀ i, |t i| ≤ 1) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      lawCrossConcordance (fun k ↦ fgmLaw (t k)) j i) =
      (n : ℝ) * ((n : ℝ) - 1) / 4 + ((n : ℝ) - 1) * (∑ i : Fin n, t i) / 18 := by
  cases n with
  | zero => simp
  | succ m =>
    have hterm : ∀ i j : Fin (m + 1),
        lawCrossConcordance (fun k ↦ fgmLaw (t k)) j i = 1 / 4 + (t i + t j) / 36 := fun i j ↦ by
      simpa [lawCrossConcordance_def] using lawCrossConcordance_fgmLaw (ht i) (ht j)
    simp_rw [hterm]
    have hcard_i : ∀ i : Fin (m + 1), (Finset.univ.erase i).card = m := fun i ↦ by
      simp [Finset.card_erase_of_mem]
    have hsub : (((m + 1 : ℕ) : ℝ) - 1) = (m : ℝ) := by push_cast; ring
    have hsum_t : (∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.erase i, (t i + t j)) =
        2 * (m : ℝ) * ∑ i : Fin (m + 1), t i := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, hcard_i, nsmul_eq_mul]
      have hinner_j : (∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.erase i, t j) =
          (m : ℝ) * ∑ i : Fin (m + 1), t i := by
        have hsplit : ∀ i : Fin (m + 1),
            (∑ j ∈ Finset.univ.erase i, t j) = (∑ j : Fin (m + 1), t j) - t i :=
          fun i ↦ by rw [← Finset.add_sum_erase Finset.univ t (Finset.mem_univ i)]; ring
        simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
      rw [hinner_j, ← Finset.mul_sum]; ring
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_div]
    rw [hsum_t]
    simp only [Finset.sum_const, hcard_i, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, hsub]
    ring

/-- **Exact `\tau_n` for independent FGM copula observations (Section 3, Example 2, line 396)**:
for `2 ≤ n` and `∀ i, |t i| ≤ 1`, `\tau_n = (2 ∑_{i=1}^n t_i) / (9 n)`. -/
theorem nonIdenticalKendallTauOfLaws_fgmLaw {n : ℕ} (hn : 2 ≤ n)
    {t : Fin n → ℝ} (ht : ∀ i, |t i| ≤ 1) :
    nonIdenticalKendallTauOfLaws (fun i : Fin n ↦ fgmLaw (t i)) =
      2 * (∑ i : Fin n, t i) / (9 * (n : ℝ)) := by
  rw [nonIdenticalKendallTauOfLaws_def, sum_lawCrossConcordance_fgmLaw ht]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
  field_simp [hn0, hn1]; ring

/-- Population Kendall's tau of `fgmLaw t` for `|t| ≤ 1`: `\tau = 2 t / 9`. -/
theorem kendallTau_fgmLaw {t : ℝ} (ht : |t| ≤ 1) :
    ProbabilityTheory.kendallTau (fgmLaw t) = 2 * t / 9 := by
  have := isProbabilityMeasure_fgmLaw ht
  have := nullSingletonClass_fgmLaw_fst t
  have := nullSingletonClass_fgmLaw_snd t
  rw [← nonIdenticalKendallTauOfLaws_const (n := 2) le_rfl (fgmLaw t),
    nonIdenticalKendallTauOfLaws_fgmLaw le_rfl (fun _ ↦ ht)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

private lemma fgmLaw_measure_Ioo_univ {t : ℝ} (ht : |t| ≤ 1) :
    (fgmLaw t) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = 1 := by
  have h1 : IsProbabilityMeasure (fgmLaw t) := isProbabilityMeasure_fgmLaw ht
  let S : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  have hS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  rw [fgmLaw_def, withDensity_apply _ hS]
  have hind : (∫⁻ p in S, ENNReal.ofReal (fgmDensity t p)) =
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (fgmDensity t p) := by
    rw [← lintegral_indicator hS]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p ∈ S
    · simp [hp]
    · simp [hp, fgmDensity_of_notMem hp]
  rw [hind, ← ofReal_integral_eq_lintegral_ofReal (integrable_fgmDensity t)
    (ae_of_all _ (fgmDensity_nonneg ht)), integral_fgmDensity_eq_one t, ENNReal.ofReal_one]

private lemma cdf_fgmLaw_fst_of_mem {t : ℝ} (ht : |t| ≤ 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    cdf (fgmLaw t).fst x = x := by
  have hprob : IsProbabilityMeasure (fgmLaw t) := isProbabilityMeasure_fgmLaw ht
  have hpre : Prod.fst ⁻¹' Iic x = Iic x ×ˢ (univ : Set ℝ) := by
    ext ⟨u, v⟩; simp
  rw [cdf_eq_real, Measure.real, Measure.fst_apply measurableSet_Iic, hpre,
    fgmLaw_def, withDensity_apply _ (measurableSet_Iic.prod MeasurableSet.univ)]
  have hint_set : IntegrableOn (fgmDensity t) (Iic x ×ˢ univ) :=
    (integrable_fgmDensity t).integrableOn
  rw [← ofReal_integral_eq_lintegral_ofReal hint_set (ae_of_all _ (fgmDensity_nonneg ht)),
    ENNReal.toReal_ofReal (setIntegral_nonneg (measurableSet_Iic.prod MeasurableSet.univ)
      fun p _ ↦ fgmDensity_nonneg ht p),
    ← integral_indicator (measurableSet_Iic.prod MeasurableSet.univ)]
  have heq : (Iic x ×ˢ (univ : Set ℝ)).indicator (fgmDensity t) =
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1).indicator
        (fun p ↦ (Iic x).indicator (fun _ ↦ (1 : ℝ)) p.1 *
          (1 + t * (1 - 2 * p.1) * (1 - 2 * p.2))) := by
    ext p
    by_cases hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
    · by_cases hpx : p.1 ≤ x
      · simp [hp, hpx, fgmDensity_of_mem hp]
      · simp [hp, hpx]
    · simp [hp, fgmDensity_of_notMem hp]
  rw [heq, integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo), Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod _ (by
      rw [← Measure.volume_eq_prod]
      have hmeas : Measurable (fun p : ℝ × ℝ ↦
          (Iic x).indicator (fun _ ↦ (1 : ℝ)) p.1 *
            (1 + t * (1 - 2 * p.1) * (1 - 2 * p.2))) :=
        (measurable_const.indicator measurableSet_Iic |>.comp measurable_fst).mul (by fun_prop)
      refine (integrableOn_const (C := 1 + |t|)
        (by rw [Measure.volume_eq_prod, Measure.prod_prod]
            exact (ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top).ne)).mono'
        hmeas.aestronglyMeasurable
        (ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp ↦ ?_)
      rw [Real.norm_eq_abs]
      have h1 : |(Iic x).indicator (fun _ ↦ (1 : ℝ)) p.1| ≤ 1 := by
        by_cases hpx : p.1 ≤ x <;> simp [hpx]
      have hx1 : |1 - 2 * p.1| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩
      have hy1 : |1 - 2 * p.2| ≤ 1 := abs_le.mpr ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩
      calc |(Iic x).indicator (fun _ ↦ (1 : ℝ)) p.1 *
            (1 + t * (1 - 2 * p.1) * (1 - 2 * p.2))|
          = |(Iic x).indicator (fun _ ↦ (1 : ℝ)) p.1| *
            |1 + t * (1 - 2 * p.1) * (1 - 2 * p.2)| := abs_mul _ _
        _ ≤ 1 * (1 + |t| * |1 - 2 * p.1| * |1 - 2 * p.2|) := by
            gcongr
            calc |1 + t * (1 - 2 * p.1) * (1 - 2 * p.2)|
                ≤ 1 + |t * (1 - 2 * p.1) * (1 - 2 * p.2)| := by
                  simpa using abs_add_le (1 : ℝ) (t * (1 - 2 * p.1) * (1 - 2 * p.2))
              _ = 1 + |t| * |1 - 2 * p.1| * |1 - 2 * p.2| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * (1 + |t| * 1 * 1) := by gcongr
        _ = 1 + |t| := by ring)]
  have hinner : ∀ u : ℝ, (∫ v in Ioo (0 : ℝ) 1,
      (Iic x).indicator (fun _ ↦ (1 : ℝ)) u * (1 + t * (1 - 2 * u) * (1 - 2 * v))) =
      (Iic x).indicator (fun _ ↦ (1 : ℝ)) u := fun u ↦ by
    rw [integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hpoly : (∫ v in (0 : ℝ)..1, (1 + t * (1 - 2 * u) * (1 - 2 * v))) =
        ∫ v in (0 : ℝ)..1,
          ((1 + t * (1 - 2 * u)) + (-2 * t * (1 - 2 * u)) * v + 0 * v ^ 2) :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hpoly, integral_poly_zero_one]
    ring
  simp_rw [hinner]
  have hx_eq := integral_Ioo_fgm_x 0 x hx.1 hx.2
  simpa using hx_eq

private lemma cdfUnit_fgmLaw_fst {t : ℝ} (ht : |t| ≤ 1) (x : ℝ) :
    ProbabilityTheory.cdfUnit (fgmLaw t).fst x = Set.projIcc 0 1 zero_le_one x := by
  have hprob : IsProbabilityMeasure (fgmLaw t) := isProbabilityMeasure_fgmLaw ht
  ext
  rw [ProbabilityTheory.coe_cdfUnit]
  by_cases hx0 : x < 0
  · rw [Set.projIcc_of_le_left zero_le_one hx0.le]
    have hle : cdf (fgmLaw t).fst x ≤ cdf (fgmLaw t).fst 0 :=
      (monotone_cdf (fgmLaw t).fst) hx0.le
    rw [cdf_fgmLaw_fst_of_mem ht ⟨le_rfl, zero_le_one⟩] at hle
    exact le_antisymm hle (cdf_nonneg _ _)
  · push Not at hx0
    by_cases hx1 : x ≤ 1
    · rw [Set.projIcc_of_mem zero_le_one ⟨hx0, hx1⟩]
      exact cdf_fgmLaw_fst_of_mem ht ⟨hx0, hx1⟩
    · push Not at hx1
      rw [Set.projIcc_of_right_le zero_le_one hx1.le]
      have hge : cdf (fgmLaw t).fst 1 ≤ cdf (fgmLaw t).fst x :=
        (monotone_cdf (fgmLaw t).fst) hx1.le
      rw [cdf_fgmLaw_fst_of_mem ht ⟨zero_le_one, le_rfl⟩] at hge
      exact le_antisymm (cdf_le_one _ _) hge

private lemma fgmLaw_map_swap (t : ℝ) : (fgmLaw t).map Prod.swap = fgmLaw t := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply measurable_swap hs, fgmLaw_def,
    withDensity_apply _ (measurable_swap hs), withDensity_apply _ hs]
  have hmap : (volume : Measure (ℝ × ℝ)).map Prod.swap = volume := by
    rw [Measure.volume_eq_prod, Measure.prod_swap]
  conv_rhs => rw [← hmap]
  rw [setLIntegral_map hs (measurable_fgmDensity t).ennreal_ofReal measurable_swap]
  refine setLIntegral_congr_fun (measurable_swap hs) (fun p _ ↦ ?_)
  congr 1
  by_cases hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  · have hp' : Prod.swap p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := ⟨hp.2, hp.1⟩
    rw [fgmDensity_of_mem hp, fgmDensity_of_mem hp']
    dsimp [Prod.swap]
    ring
  · have hp' : Prod.swap p ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := fun h ↦ hp ⟨h.2, h.1⟩
    rw [fgmDensity_of_notMem hp, fgmDensity_of_notMem hp']

private lemma cdfUnit_fgmLaw_snd {t : ℝ} (ht : |t| ≤ 1) (y : ℝ) :
    ProbabilityTheory.cdfUnit (fgmLaw t).snd y = Set.projIcc 0 1 zero_le_one y := by
  have hsnd : (fgmLaw t).snd = (fgmLaw t).fst := by
    rw [Measure.snd, Measure.fst]
    conv_lhs => rw [← fgmLaw_map_swap t]
    rw [Measure.map_map measurable_snd measurable_swap]
    rfl
  rw [hsnd]
  exact cdfUnit_fgmLaw_fst ht y

/-- **Sklar copula of `fgmLaw t`**: for `t ∈ [-1, 1]`, `fgmLaw t` has uniform marginals on
`[0, 1]` and its Sklar copula coincides with the canonical PaperLib carrier
`ProbabilityTheory.Copula.fgm t ht`. -/
theorem sklarCopula_fgmLaw {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    @ProbabilityTheory.sklarCopula (fgmLaw t)
      (isProbabilityMeasure_fgmLaw (abs_le.mpr ht))
      (nullSingletonClass_fgmLaw_fst t)
      (nullSingletonClass_fgmLaw_snd t) = ProbabilityTheory.Copula.fgm t ht := by
  have ht_abs : |t| ≤ 1 := abs_le.mpr ht
  have hprob : IsProbabilityMeasure (fgmLaw t) := isProbabilityMeasure_fgmLaw ht_abs
  have hfst : NullSingletonClass (fgmLaw t).fst := nullSingletonClass_fgmLaw_fst t
  have hsnd : NullSingletonClass (fgmLaw t).snd := nullSingletonClass_fgmLaw_snd t
  have hcompl_null : (fgmLaw t) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)ᶜ = 0 := by
    rw [measure_compl (measurableSet_Ioo.prod measurableSet_Ioo) (measure_ne_top _ _),
      fgmLaw_measure_Ioo_univ ht_abs, measure_univ, tsub_self]
  symm
  refine ProbabilityTheory.eq_sklarCopula_of_jointCdf_eq (fgmLaw t) fun x y ↦ ?_
  rw [cdfUnit_fgmLaw_fst ht_abs x, cdfUnit_fgmLaw_snd ht_abs y,
    ← ProbabilityTheory.Copula.cdf_def]
  by_cases hx0 : x ≤ 0
  · rw [ProbabilityTheory.Copula.cdf_of_nonpos_left _ hx0 y,
      ProbabilityTheory.jointCdf_def, measureReal_eq_zero_iff]
    refine measure_mono_null (fun p hp ↦ ?_) hcompl_null
    intro hmem
    exact absurd (hmem.1.1.trans_le hp.1) (not_lt_of_ge hx0)
  · push Not at hx0
    by_cases hy0 : y ≤ 0
    · rw [ProbabilityTheory.Copula.cdf_of_nonpos_right _ x hy0,
        ProbabilityTheory.jointCdf_def, measureReal_eq_zero_iff]
      refine measure_mono_null (fun p hp ↦ ?_) hcompl_null
      intro hmem
      exact absurd (hmem.2.1.trans_le hp.2) (not_lt_of_ge hy0)
    · push Not at hy0
      by_cases hx1 : 1 ≤ x
      · rw [ProbabilityTheory.Copula.cdf_of_one_le_left _ hx1 y]
        have hcdf_eq : ProbabilityTheory.jointCdf (fgmLaw t) x y = cdf (fgmLaw t).snd y := by
          rw [ProbabilityTheory.jointCdf_def, cdf_eq_real, Measure.snd,
            map_measureReal_apply measurable_snd measurableSet_Iic]
          have hpre : Prod.snd ⁻¹' Iic y = (univ : Set ℝ) ×ˢ Iic y := by ext ⟨u, v⟩; simp
          rw [hpre]
          refine measureReal_eq_measureReal_of_null_sdiff
            (Set.prod_mono (subset_univ _) Subset.rfl) ?_
          rw [measureReal_eq_zero_iff]
          refine measure_mono_null (fun p hp ↦ ?_) hcompl_null
          intro hmem
          have hnot : ¬ (p.1 ≤ x) := fun hle ↦ hp.2 ⟨hle, hp.1.2⟩
          exact hnot (hmem.1.2.le.trans hx1)
        rw [hcdf_eq]
        have hval := congrArg Subtype.val (cdfUnit_fgmLaw_snd ht_abs y)
        simpa [ProbabilityTheory.coe_cdfUnit] using hval
      · push Not at hx1
        by_cases hy1 : 1 ≤ y
        · rw [ProbabilityTheory.Copula.cdf_of_one_le_right _ x hy1]
          have hcdf_eq : ProbabilityTheory.jointCdf (fgmLaw t) x y = cdf (fgmLaw t).fst x := by
            rw [ProbabilityTheory.jointCdf_def, cdf_eq_real, Measure.fst,
              map_measureReal_apply measurable_fst measurableSet_Iic]
            have hpre : Prod.fst ⁻¹' Iic x = Iic x ×ˢ (univ : Set ℝ) := by ext ⟨u, v⟩; simp
            rw [hpre]
            refine measureReal_eq_measureReal_of_null_sdiff
              (Set.prod_mono Subset.rfl (subset_univ _)) ?_
            rw [measureReal_eq_zero_iff]
            refine measure_mono_null (fun p hp ↦ ?_) hcompl_null
            intro hmem
            have hnot : ¬ (p.2 ≤ y) := fun hle ↦ hp.2 ⟨hp.1.1, hle⟩
            exact hnot (hmem.2.2.le.trans hy1)
          rw [hcdf_eq]
          have hval := congrArg Subtype.val (cdfUnit_fgmLaw_fst ht_abs x)
          simpa [ProbabilityTheory.coe_cdfUnit] using hval
        · push Not at hy1
          have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨hx0.le, hx1.le⟩
          have hy_mem : y ∈ Icc (0 : ℝ) 1 := ⟨hy0.le, hy1.le⟩
          rw [jointCdf_fgmLaw ht_abs hx_mem hy_mem,
            ProbabilityTheory.Copula.cdf_of_mem_Icc _ hx_mem hy_mem,
            ProbabilityTheory.Copula.fgm_apply]
          dsimp
          ring

private lemma harmonic_sum_le_one_add_log (n : ℕ) :
    (∑ i : Fin n, 1 / ((i : ℝ) + 1)) ≤ 1 + Real.log ((n : ℝ) + 1) := by
  have hmain : ∀ m : ℕ, 1 ≤ m → (∑ i : Fin m, 1 / ((i : ℝ) + 1)) ≤ 1 + Real.log (m : ℝ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ r ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
      cases r with
      | zero => simp
      | succ k =>
        have hle : ((k : ℝ) + 1) / ((k : ℝ) + 2) ≤ Real.exp (-1 / ((k : ℝ) + 2)) := by
          have hexp := Real.add_one_le_exp (-1 / ((k : ℝ) + 2))
          have hfrac : ((k : ℝ) + 1) / ((k : ℝ) + 2) = -1 / ((k : ℝ) + 2) + 1 := by
            field_simp; ring
          linarith
        have hlog2 := Real.log_le_log (by positivity : (0 : ℝ) < ((k : ℝ) + 1) / ((k : ℝ) + 2)) hle
        rw [Real.log_exp, Real.log_div (by positivity) (by positivity)] at hlog2
        have ihr := ih (by omega)
        push_cast at ihr ⊢
        rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
        rw [neg_div] at hlog2
        linarith
  cases n with
  | zero => simp
  | succ m =>
    refine (hmain (m + 1) (by omega)).trans ?_
    gcongr
    linarith

private lemma tendsto_cesaro_harmonic :
    Tendsto (fun n : ℕ ↦ (∑ i : Fin n, 1 / ((i : ℝ) + 1)) / (n : ℝ)) atTop (nhds 0) := by
  have hup : Tendsto (fun n : ℕ ↦ (1 + Real.log ((n : ℝ) + 1)) / (n : ℝ)) atTop (nhds 0) := by
    have hlog_sub :
        Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (nhds 0) := by
      have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      simp only [pow_one, one_mul, add_zero] at h
      exact h.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 1) := by
      have heq : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
      rw [tendsto_congr' heq]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
    have hprod := hlog_sub.mul hratio
    simp only [zero_mul] at hprod
    have hprod_eq : ∀ᶠ n : ℕ in atTop,
        (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) * (((n : ℝ) + 1) / (n : ℝ)) =
          Real.log ((n : ℝ) + 1) / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with n _
      field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]
    rw [tendsto_congr' hprod_eq] at hprod
    have hsum := tendsto_one_div_atTop_nhds_zero_nat.add hprod
    simp only [add_zero] at hsum; exact hsum.congr fun n ↦ by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n _
    exact div_nonneg (Finset.sum_nonneg fun i _ ↦ by positivity) (Nat.cast_nonneg n)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_le_div_of_nonneg_right (harmonic_sum_le_one_add_log n)
      (Nat.cast_pos.mpr (by omega)).le

/-- **Example 2.1 (Section 3, line 398)**: for `t_i = 1 / i` (`i ≥ 1`), `\tau_n → 0`. -/
theorem tendsto_nonIdenticalKendallTauOfLaws_fgmLaw_inv :
    Tendsto (fun n : ℕ ↦
      nonIdenticalKendallTauOfLaws (fun i : Fin n ↦ fgmLaw (1 / ((i : ℝ) + 1))))
      atTop (nhds 0) := by
  have heq : ∀ᶠ n : ℕ in atTop,
      nonIdenticalKendallTauOfLaws (fun i : Fin n ↦ fgmLaw (1 / ((i : ℝ) + 1))) =
        (2 / 9) * ((∑ i : Fin n, 1 / ((i : ℝ) + 1)) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [nonIdenticalKendallTauOfLaws_fgmLaw hn (fun i ↦ by
      rw [abs_of_pos (by positivity)]
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by positivity))]
    ring
  rw [tendsto_congr' heq]; simpa using tendsto_cesaro_harmonic.const_mul (2 / 9)

/-- **Example 2.2 (Section 3, line 400)**: for `t_i = 3 / 5 - 1 / i` (`i ≥ 1`),
`\tau_n → 2 / 15`. -/
theorem tendsto_nonIdenticalKendallTauOfLaws_fgmLaw_three_fifths_sub_inv :
    Tendsto (fun n : ℕ ↦
      nonIdenticalKendallTauOfLaws (fun i : Fin n ↦ fgmLaw (3 / 5 - 1 / ((i : ℝ) + 1))))
      atTop (nhds (2 / 15)) := by
  have heq : ∀ᶠ n : ℕ in atTop,
      nonIdenticalKendallTauOfLaws (fun i : Fin n ↦ fgmLaw (3 / 5 - 1 / ((i : ℝ) + 1))) =
        2 / 15 - (2 / 9) * ((∑ i : Fin n, 1 / ((i : ℝ) + 1)) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [nonIdenticalKendallTauOfLaws_fgmLaw hn (fun i ↦ by
      rw [abs_le]
      have hpos : 0 < 1 / ((i : ℝ) + 1) := by positivity
      have hle1 : 1 / ((i : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by positivity)
      constructor <;> linarith)]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]; ring
  rw [tendsto_congr' heq]
  simpa using tendsto_const_nhds.sub (tendsto_cesaro_harmonic.const_mul (2 / 9))

/-- **Erratum counterexample (Section 3, Example 2, line 392)**: for `n = 2` and `t = ![1, 0]`,
the single cross-expectation `E[F_{t_0}(X_1, Y_1)] = 5 / 18` differs from the double sum
`n(n - 1)/4 + (n - 1)(t_0 + t_1)/18 = 5 / 9`. -/
theorem erratum_fgmLaw_crossConcordance_ne_double_sum :
    let t : Fin 2 → ℝ := ![1, 0]
    (∀ i, |t i| ≤ 1) ∧
      lawCrossConcordance (fun k ↦ fgmLaw (t k)) 0 1 ≠
        (2 : ℝ) * ((2 : ℝ) - 1) / 4 + ((2 : ℝ) - 1) * (∑ i : Fin 2, t i) / 18 := by
  intro t
  have ht : ∀ i, |t i| ≤ 1 := fun i ↦ by fin_cases i <;> norm_num [t]
  refine ⟨ht, ?_⟩
  have heq : (fun k : Fin 2 ↦ fgmLaw (t k)) =
      fun k : Fin 2 ↦ if k = 0 then fgmLaw (t 0) else fgmLaw (t 1) := by
    ext k; fin_cases k <;> simp [t]
  rw [heq, lawCrossConcordance_fgmLaw (ht 1) (ht 0), Fin.sum_univ_two]
  norm_num [t]

end FGMExample

end Papers.arxiv_2603_25055

end
