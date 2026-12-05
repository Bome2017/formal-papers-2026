module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreelakshmi N, Saparya Suresh, Sudheesh K.
   Kattumannil, "Empirical Likelihood Inference for Sen and Sen--Shorrocks--Thon Indices",
   arXiv:2603.17327 (v1), https://arxiv.org/abs/2603.17327. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.UStatisticMoment
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Probability.CDF
public import TauCeti.Probability.Quantile

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Moments.Chebyshev

/-!
# Sen Poverty Index and Degree-$2$ $U$-Statistic Estimator

This module formalizes the population Sen poverty index, its representation as a ratio of two
degree-$2$ $U$-statistic expectations, the symmetric degree-$2$ kernels $\psi_1$ and $\psi_2$,
the proposed $U$-statistic estimator $\widehat{S} = \frac{2}{z}\frac{U_1}{U_2}$, its order-statistic
simplification, consistency in probability (Theorem 1), and asymptotic unbiasedness (Theorem 2).

## Main declarations

- `headcountRatio`, `poorMeanIncome`, `incomeGapRatio`, `poorGiniIndex`, `senIndex`:
  population poverty components and the Sen index.
- `senDelta1`, `senDelta2`, `senIndexRatio`, `senIndex_eq_senIndexRatio`: $U$-statistic
  expectation representation $S = \frac{2}{z}\frac{\Delta_1}{\Delta_2}$ and equivalence with the
  integral definition for atomless nonnegative laws.
- `senKernel1`, `senKernel2`, `senUStat1`, `senUStat2`, `senEstimator`: symmetric degree-$2$
  kernels, $U$-statistics, and the estimator $\widehat{S}$.
- `senEstimator_eq_orderStats`: order-statistic formula
  $\widehat{S} = \frac{1}{(n-1)qz}\sum_{i=1}^q (z(q-1) - 2(q-i)X_{(i)})$.
- `tendstoInMeasure_senEstimator`: consistency $\widehat{S} \xrightarrow{p} S$ (Theorem 1).
- `tendsto_integral_senEstimator`: asymptotic unbiasedness $\mathbb{E}[\widehat{S}] \to S$
  (Theorem 2).

## Source correspondence

Corresponds to `Final_04_March.tex`, Section 2, Subsection 2.1,
Theorems 1 and 2, and the Appendix Proof of Theorem 2.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_17327

/-! ### 1. Population Sen Poverty Index and U-Statistic Representation -/

section PopulationSen

/-- The headcount ratio $H = F(z)$ below poverty line $z$. -/
def headcountRatio (μ : Measure ℝ) (z : ℝ) : ℝ :=
  cdf μ z

/-- The mean income of the poor $\mu_z = F(z)^{-1} \int_{(0, z]} x\,dF(x)$. -/
def poorMeanIncome (μ : Measure ℝ) (z : ℝ) : ℝ :=
  (cdf μ z)⁻¹ * ∫ x in Set.Ioc 0 z, x ∂μ

/-- The income gap ratio $I = 1 - \mu_z / z$. -/
def incomeGapRatio (μ : Measure ℝ) (z : ℝ) : ℝ :=
  1 - poorMeanIncome μ z / z

/-- The Gini index among the poor
$G_p = 2 \mu_z^{-1} F(z)^{-2} \int_{(0, z]} y F(y)\,dF(y) - 1$. -/
def poorGiniIndex (μ : Measure ℝ) (z : ℝ) : ℝ :=
  2 * (poorMeanIncome μ z)⁻¹ * ((cdf μ z) ^ 2)⁻¹ * (∫ y in Set.Ioc 0 z, y * cdf μ y ∂μ) - 1

/-- The population Sen poverty index $S = H (I + (1 - I) G_p)$. -/
def senIndex (μ : Measure ℝ) (z : ℝ) : ℝ :=
  headcountRatio μ z * (incomeGapRatio μ z + (1 - incomeGapRatio μ z) * poorGiniIndex μ z)

/-- The numerator $U$-statistic expectation
$\Delta_1 = \mathbb{E}[(z - X_1)\mathbf{1}_{X_1 < X_2 \le z}]$. -/
def senDelta1 (μ : Measure ℝ) (z : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, (if p.1 < p.2 ∧ p.2 ≤ z then z - p.1 else 0) ∂(μ.prod μ)

/-- The denominator $U$-statistic expectation $\Delta_2 = \mathbb{P}(X_1 \le z) = F(z)$. -/
def senDelta2 (μ : Measure ℝ) (z : ℝ) : ℝ :=
  cdf μ z

/-- The ratio formula $S = \frac{2}{z}\frac{\Delta_1}{\Delta_2}$ for the population Sen index. -/
def senIndexRatio (μ : Measure ℝ) (z : ℝ) : ℝ :=
  (2 / z) * (senDelta1 μ z / senDelta2 μ z)

lemma headcountRatio_def (μ : Measure ℝ) (z : ℝ) : headcountRatio μ z = cdf μ z := rfl
lemma poorMeanIncome_def (μ : Measure ℝ) (z : ℝ) :
    poorMeanIncome μ z = (cdf μ z)⁻¹ * ∫ x in Set.Ioc 0 z, x ∂μ := rfl
lemma incomeGapRatio_def (μ : Measure ℝ) (z : ℝ) :
    incomeGapRatio μ z = 1 - poorMeanIncome μ z / z := rfl
lemma poorGiniIndex_def (μ : Measure ℝ) (z : ℝ) :
    poorGiniIndex μ z =
      2 * (poorMeanIncome μ z)⁻¹ * ((cdf μ z) ^ 2)⁻¹ * (∫ y in Set.Ioc 0 z, y * cdf μ y ∂μ) - 1 :=
  rfl
lemma senIndex_def (μ : Measure ℝ) (z : ℝ) :
    senIndex μ z =
      headcountRatio μ z * (incomeGapRatio μ z + (1 - incomeGapRatio μ z) * poorGiniIndex μ z) :=
  rfl
lemma senDelta1_def (μ : Measure ℝ) (z : ℝ) :
    senDelta1 μ z = ∫ p : ℝ × ℝ, (if p.1 < p.2 ∧ p.2 ≤ z then z - p.1 else 0) ∂(μ.prod μ) := rfl
lemma senDelta2_def (μ : Measure ℝ) (z : ℝ) : senDelta2 μ z = cdf μ z := rfl
lemma senIndexRatio_def (μ : Measure ℝ) (z : ℝ) :
    senIndexRatio μ z = (2 / z) * (senDelta1 μ z / senDelta2 μ z) := rfl

/-- Single-integral formula $\Delta_1 = \int_{(0, z]} (z - x)(F(z) - F(x))\,dF(x)$ for any
probability measure supported on $(0, \infty)$. -/
theorem senDelta1_eq_setIntegral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) {z : ℝ} (hz : 0 < z) :
    senDelta1 μ z = ∫ x in Set.Ioc 0 z, (z - x) * (cdf μ z - cdf μ x) ∂μ := by
  rw [senDelta1_def]
  have hmeas_set : MeasurableSet {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 ≤ z} :=
    (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have h0_fst : ∀ᵐ p ∂(μ.prod μ), 0 < p.1 := by
    rw [ae_iff]
    have hsub : {p : ℝ × ℝ | ¬ 0 < p.1} ⊆ (Set.Iic 0) ×ˢ Set.univ := by
      intro p hp
      simp only [Set.mem_ofPred_eq, not_lt, Set.mem_prod, Set.mem_Iic, Set.mem_univ,
        and_true] at hp ⊢
      exact hp
    exact measure_mono_null hsub (by simp [Measure.prod_prod, hpos])
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ if p.1 < p.2 ∧ p.2 ≤ z then z - p.1 else 0)
      (μ.prod μ) := by
    have hae : ∀ᵐ p ∂(μ.prod μ),
        {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 ≤ z}.indicator (fun p ↦ z - p.1) p =
          if p.1 < p.2 ∧ p.2 ≤ z then z - p.1 else 0 := by
      filter_upwards [h0_fst] with p _
      by_cases hp : p.1 < p.2 ∧ p.2 ≤ z <;> simp [hp]
    refine Integrable.congr ?_ hae
    refine IntegrableOn.integrable_indicator ?_ hmeas_set
    refine IntegrableOn.of_bound (measure_lt_top _ _) (by fun_prop) (2 * z) ?_
    filter_upwards [ae_restrict_mem hmeas_set, ae_restrict_of_ae h0_fst] with p hp h0
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hp.1, hp.2])]
    linarith [h0]
  rw [integral_prod _ hint_prod]
  have hinner (x : ℝ) :
      ∫ y, (if x < y ∧ y ≤ z then z - x else 0) ∂μ =
        if x < z then (z - x) * (cdf μ z - cdf μ x) else 0 := by
    by_cases hxz : x < z
    · simp only [hxz, ↓reduceIte]
      have h_ind : (fun y : ℝ ↦ if x < y ∧ y ≤ z then z - x else 0) =
          (Set.Ioc x z).indicator (fun _ ↦ z - x) := by
        funext y; simp [Set.indicator_apply, Set.mem_Ioc]
      rw [h_ind, integral_indicator measurableSet_Ioc, integral_const,
        measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
        Measure.measureReal_Ioc_eq_cdf_sub μ hxz.le, smul_eq_mul, mul_comm]
    · simp only [hxz, ↓reduceIte]
      have h_zero : (fun y : ℝ ↦ if x < y ∧ y ≤ z then z - x else 0) = fun _ ↦ 0 := by
        funext y; split_ifs with h
        · linarith [h.1, h.2]
        · rfl
      rw [h_zero, integral_zero]
  simp_rw [hinner]
  have h_ae_ioc : (fun x : ℝ ↦ if x < z then (z - x) * (cdf μ z - cdf μ x) else 0) =ᵐ[μ]
      (Set.Ioc 0 z).indicator (fun x ↦ (z - x) * (cdf μ z - cdf μ x)) := by
    have h0 : ∀ᵐ x ∂μ, 0 < x := by
      rw [ae_iff]
      have hset : {a : ℝ | ¬ 0 < a} = Set.Iic 0 := by ext; simp
      rw [hset]; exact hpos
    filter_upwards [h0] with x hx
    by_cases hxz : x < z
    · simp [hx, hxz, hxz.le, Set.mem_Ioc]
    · by_cases hxz_eq : x = z
      · subst hxz_eq; simp [hx]
      · have hgt : z < x := lt_of_le_of_ne (not_lt.mp hxz) (Ne.symm hxz_eq)
        simp [hxz, not_le.mpr hgt, Set.mem_Ioc]
  rw [integral_congr_ae h_ae_ioc, integral_indicator measurableSet_Ioc]

/-- **Equivalence of the Sen index and the $U$-statistic ratio** (Eqs. (2) and (6)):
for an atomless probability measure supported on $(0, \infty)$ with $z > 0$,
$\mathrm{cdf}\,\mu\,z > 0$, and $\mathrm{poorMeanIncome}\,\mu\,z > 0$,
$\mathrm{senIndex}\,\mu\,z = \mathrm{senIndexRatio}\,\mu\,z$. -/
theorem senIndex_eq_senIndexRatio (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hpos : μ (Set.Iic 0) = 0) {z : ℝ} (hz : 0 < z)
    (hFz : 0 < cdf μ z) (hmuz : 0 < poorMeanIncome μ z) :
    senIndex μ z = senIndexRatio μ z := by
  have hcdf_ioc : μ.real (Set.Ioc 0 z) = cdf μ z := by
    rw [Measure.measureReal_Ioc_eq_cdf_sub μ hz.le]
    have hcdf0 : cdf μ 0 = 0 := by
      rw [cdf_eq_real, Measure.real, hpos, ENNReal.toReal_zero]
    linarith
  have h_int_cdf : ∫ x in Set.Ioc 0 z, cdf μ x ∂μ = (cdf μ z) ^ 2 / 2 := by
    have hint_p : Integrable
        ((Set.Ioc 0 z ×ˢ Set.Ioc 0 z).indicator
          (fun q : ℝ × ℝ ↦ if q.1 < q.2 then (1 : ℝ) else 0)) (μ.prod μ) := by
      refine IntegrableOn.integrable_indicator ?_ (measurableSet_Ioc.prod measurableSet_Ioc)
      refine IntegrableOn.of_bound (measure_lt_top _ _) ?_ 1 (ae_of_all _ fun q ↦ by
        by_cases h : q.1 < q.2 <;> simp [h])
      exact ((measurable_const (a := (1 : ℝ))).indicator
        (measurableSet_lt measurable_fst measurable_snd)).aestronglyMeasurable
    have hprod_ind :
        ∫ p : ℝ × ℝ, (Set.Ioc 0 z ×ˢ Set.Ioc 0 z).indicator
          (fun q : ℝ × ℝ ↦ if q.1 < q.2 then (1 : ℝ) else 0) p ∂(μ.prod μ) =
        ∫ x in Set.Ioc 0 z, cdf μ x ∂μ := by
      rw [integral_prod_symm _ hint_p]
      have h_in (y : ℝ) :
          ∫ x, (Set.Ioc 0 z ×ˢ Set.Ioc 0 z).indicator
            (fun q : ℝ × ℝ ↦ if q.1 < q.2 then (1 : ℝ) else 0) (x, y) ∂μ =
          (Set.Ioc 0 z).indicator (fun t ↦ cdf μ t) y := by
        by_cases hy : y ∈ Set.Ioc 0 z
        · simp only [Set.indicator_apply, Set.mem_prod, hy, and_true, ↓reduceIte]
          have hset : (fun x : ℝ ↦ if x ∈ Set.Ioc 0 z then (if x < y then (1 : ℝ) else 0) else 0) =
              (Set.Ioo 0 y).indicator (fun _ ↦ (1 : ℝ)) := by
            funext x
            by_cases hx0 : 0 < x <;> by_cases hxz : x ≤ z <;> by_cases hxy : x < y <;>
              simp_all [Set.mem_Ioc, Set.mem_Ioo]
            linarith [hy.2]
          rw [hset, integral_indicator measurableSet_Ioo, integral_const, smul_eq_mul, mul_one,
            measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
            measureReal_congr (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := y)),
            Measure.measureReal_Ioc_eq_cdf_sub μ hy.1.le]
          have hcdf0 : cdf μ 0 = 0 := by
            rw [cdf_eq_real, Measure.real, hpos, ENNReal.toReal_zero]
          linarith
        · simp only [Set.indicator_apply, Set.mem_prod, hy, and_false, ↓reduceIte, integral_zero]
      rw [integral_congr_ae (ae_of_all _ h_in), integral_indicator measurableSet_Ioc]
    have hprod_symm :
        ∫ p : ℝ × ℝ, (Set.Ioc 0 z ×ˢ Set.Ioc 0 z).indicator
          (fun q : ℝ × ℝ ↦ if q.1 < q.2 then (1 : ℝ) else 0) p ∂(μ.prod μ) =
        ∫ x in Set.Ioc 0 z, (cdf μ z - cdf μ x) ∂μ := by
      rw [integral_prod _ hint_p]
      have h_in (x : ℝ) :
          ∫ y, (Set.Ioc 0 z ×ˢ Set.Ioc 0 z).indicator
            (fun q : ℝ × ℝ ↦ if q.1 < q.2 then (1 : ℝ) else 0) (x, y) ∂μ =
          (Set.Ioc 0 z).indicator (fun t ↦ cdf μ z - cdf μ t) x := by
        by_cases hx : x ∈ Set.Ioc 0 z
        · simp only [Set.indicator_apply, Set.mem_prod, hx, true_and, ↓reduceIte]
          have hset : (fun y : ℝ ↦ if y ∈ Set.Ioc 0 z then (if x < y then (1 : ℝ) else 0) else 0) =
              (Set.Ioc x z).indicator (fun _ ↦ (1 : ℝ)) := by
            funext y
            by_cases hy0 : 0 < y <;> by_cases hyz : y ≤ z <;> by_cases hxy : x < y <;>
              simp_all [Set.mem_Ioc]
            linarith [hx.1]
          rw [hset, integral_indicator measurableSet_Ioc, integral_const, smul_eq_mul, mul_one,
            measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
            Measure.measureReal_Ioc_eq_cdf_sub μ hx.2]
        · simp only [Set.indicator_apply, Set.mem_prod, hx, false_and, ↓reduceIte, integral_zero]
      rw [integral_congr_ae (ae_of_all _ h_in), integral_indicator measurableSet_Ioc]
    have hint1 : IntegrableOn (cdf μ) (Set.Ioc 0 z) μ :=
      IntegrableOn.of_bound (measure_lt_top _ _) (monotone_cdf μ).measurable.aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg μ x)]; exact cdf_le_one μ x)
    have hint2 : IntegrableOn (fun x : ℝ ↦ cdf μ z - cdf μ x) (Set.Ioc 0 z) μ :=
      IntegrableOn.sub integrableOn_const hint1
    have hsum_cdf :
        (∫ x in Set.Ioc 0 z, cdf μ x ∂μ) + ∫ x in Set.Ioc 0 z, (cdf μ z - cdf μ x) ∂μ =
        (cdf μ z) ^ 2 := by
      rw [← integral_add hint1 hint2]
      have hsimp : (fun x : ℝ ↦ cdf μ x + (cdf μ z - cdf μ x)) = fun _ ↦ cdf μ z := by
        funext x; ring
      rw [hsimp, integral_const, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
        hcdf_ioc, smul_eq_mul, sq]
    linarith
  have hint_id : IntegrableOn (fun x : ℝ ↦ x) (Set.Ioc 0 z) μ :=
    IntegrableOn.of_bound (measure_lt_top _ _) aestronglyMeasurable_id z
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          rw [Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2)
  have hint_xcdf : IntegrableOn (fun x : ℝ ↦ x * cdf μ x) (Set.Ioc 0 z) μ := by
    refine IntegrableOn.of_bound (measure_lt_top _ _)
      (aestronglyMeasurable_id.mul (monotone_cdf μ).measurable.aestronglyMeasurable) z ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx.1.le (cdf_nonneg μ x))]
    nlinarith [hx.1, hx.2, cdf_le_one μ x]
  have hint_const_cdf : IntegrableOn (fun _ : ℝ ↦ cdf μ z) (Set.Ioc 0 z) μ := integrableOn_const
  have hint_cdf : IntegrableOn (cdf μ) (Set.Ioc 0 z) μ :=
    IntegrableOn.of_bound (measure_lt_top _ _) (monotone_cdf μ).measurable.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg μ x)]; exact cdf_le_one μ x)
  have h_split_int :
      ∫ x in Set.Ioc 0 z, (z - x) * (cdf μ z - cdf μ x) ∂μ =
      z * (∫ x in Set.Ioc 0 z, (cdf μ z - cdf μ x) ∂μ) -
        (cdf μ z * (∫ x in Set.Ioc 0 z, x ∂μ) - ∫ y in Set.Ioc 0 z, y * cdf μ y ∂μ) := by
    have heq : (fun x : ℝ ↦ (z - x) * (cdf μ z - cdf μ x)) =
        fun x ↦ z * (cdf μ z - cdf μ x) - (x * cdf μ z - x * cdf μ x) := by
      funext x; ring
    have hint_lhs : IntegrableOn (fun x : ℝ ↦ z * (cdf μ z - cdf μ x)) (Set.Ioc 0 z) μ :=
      (hint_const_cdf.sub hint_cdf).const_mul z
    have hint_x_const : IntegrableOn (fun x : ℝ ↦ x * cdf μ z) (Set.Ioc 0 z) μ :=
      hint_id.mul_const (cdf μ z)
    have hint_rhs : IntegrableOn (fun x : ℝ ↦ x * cdf μ z - x * cdf μ x) (Set.Ioc 0 z) μ :=
      hint_x_const.sub hint_xcdf
    rw [heq, integral_sub hint_lhs hint_rhs,
      integral_const_mul, integral_sub hint_x_const hint_xcdf,
      integral_mul_const, mul_comm (∫ x in Set.Ioc 0 z, x ∂μ) (cdf μ z)]
  have h_diff_cdf : ∫ x in Set.Ioc 0 z, (cdf μ z - cdf μ x) ∂μ = (cdf μ z) ^ 2 / 2 := by
    rw [integral_sub hint_const_cdf hint_cdf, integral_const,
      measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter, hcdf_ioc,
      smul_eq_mul, h_int_cdf]
    ring
  rw [senIndex_def, headcountRatio_def, incomeGapRatio_def, poorGiniIndex_def,
    senIndexRatio_def, senDelta1_eq_setIntegral μ hpos hz, senDelta2_def,
    h_split_int, h_diff_cdf]
  have h_int_x_eq : ∫ x in Set.Ioc 0 z, x ∂μ = cdf μ z * poorMeanIncome μ z := by
    rw [poorMeanIncome_def, mul_inv_cancel_left₀ hFz.ne']
  rw [h_int_x_eq]
  field_simp [hz.ne', hFz.ne', hmuz.ne']
  ring

end PopulationSen

/-! ### 2. Symmetric Degree-2 Kernels, U-Statistics, and Order-Statistic Formula -/

section SenEstimatorDefs

/-- Symmetric degree-$2$ kernel $\psi_1$ for the Sen index numerator:
$\psi_1(x_1, x_2) = \frac{1}{2}\big((z - x_1)\mathbf{1}_{x_1 < x_2 \le z} +
(z - x_2)\mathbf{1}_{x_2 < x_1 \le z}\big)$. -/
def senKernel1 (z : ℝ) (y : Fin 2 → ℝ) : ℝ :=
  ((if y 0 < y 1 ∧ y 1 ≤ z then z - y 0 else 0) +
   (if y 1 < y 0 ∧ y 0 ≤ z then z - y 1 else 0)) / 2

/-- Symmetric degree-$2$ kernel $\psi_2$ for the Sen index denominator:
$\psi_2(x_1, x_2) = \frac{1}{2}\big(\mathbf{1}_{x_1 \le z} + \mathbf{1}_{x_2 \le z}\big)$. -/
def senKernel2 (z : ℝ) (y : Fin 2 → ℝ) : ℝ :=
  ((if y 0 ≤ z then (1 : ℝ) else 0) + (if y 1 ≤ z then (1 : ℝ) else 0)) / 2

/-- Degree-$2$ $U$-statistic $U_1$ estimating $\Delta_1$. -/
def senUStat1 (z : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  empiricalUStat 2 (senKernel1 z) x

/-- Degree-$2$ $U$-statistic $U_2$ estimating $\Delta_2$. -/
def senUStat2 (z : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  empiricalUStat 2 (senKernel2 z) x

/-- The proposed $U$-statistic estimator $\widehat{S} = \frac{2}{z}\frac{U_1}{U_2}$ for the
Sen poverty index. -/
def senEstimator (z : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (2 / z) * (senUStat1 z x / senUStat2 z x)

lemma senKernel1_def (z : ℝ) (y : Fin 2 → ℝ) :
    senKernel1 z y =
      ((if y 0 < y 1 ∧ y 1 ≤ z then z - y 0 else 0) +
       (if y 1 < y 0 ∧ y 0 ≤ z then z - y 1 else 0)) / 2 := rfl

lemma senKernel2_def (z : ℝ) (y : Fin 2 → ℝ) :
    senKernel2 z y =
      ((if y 0 ≤ z then (1 : ℝ) else 0) + (if y 1 ≤ z then (1 : ℝ) else 0)) / 2 := rfl

lemma senUStat1_def (z : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    senUStat1 z x = empiricalUStat 2 (senKernel1 z) x := rfl

lemma senUStat2_def (z : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    senUStat2 z x = empiricalUStat 2 (senKernel2 z) x := rfl

lemma senEstimator_def (z : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    senEstimator z x = (2 / z) * (senUStat1 z x / senUStat2 z x) := rfl

private lemma perm_fin2_cases (e : Equiv.Perm (Fin 2)) :
    (e 0 = 0 ∧ e 1 = 1) ∨ (e 0 = 1 ∧ e 1 = 0) := by
  have h2 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
  rcases h2 (e 0) with h0 | h0 <;> rcases h2 (e 1) with h1 | h1 <;> simp_all

/-- Symmetry of the degree-$2$ kernel `senKernel1 z`. -/
theorem isSymmetricKernel_senKernel1 (z : ℝ) : IsSymmetricKernel (senKernel1 z) := by
  intro e y
  rcases perm_fin2_cases e with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · simp [senKernel1_def, h0, h1]
  · simp [senKernel1_def, h0, h1, add_comm]

/-- Symmetry of the degree-$2$ kernel `senKernel2 z`. -/
theorem isSymmetricKernel_senKernel2 (z : ℝ) : IsSymmetricKernel (senKernel2 z) := by
  intro e y
  rcases perm_fin2_cases e with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · simp [senKernel2_def, h0, h1]
  · simp [senKernel2_def, h0, h1, add_comm]

/-- Borel measurability of `senKernel1 z`. -/
@[fun_prop]
theorem measurable_senKernel1 (z : ℝ) : Measurable (senKernel1 z) := by
  unfold senKernel1
  refine Measurable.div_const (Measurable.add ?_ ?_) 2
  · exact Measurable.ite
      ((measurableSet_lt (measurable_pi_apply 0) (measurable_pi_apply 1)).inter
        (measurableSet_le (measurable_pi_apply 1) measurable_const))
      (measurable_const.sub (measurable_pi_apply 0)) measurable_const
  · exact Measurable.ite
      ((measurableSet_lt (measurable_pi_apply 1) (measurable_pi_apply 0)).inter
        (measurableSet_le (measurable_pi_apply 0) measurable_const))
      (measurable_const.sub (measurable_pi_apply 1)) measurable_const

/-- Borel measurability of `senKernel2 z`. -/
@[fun_prop]
theorem measurable_senKernel2 (z : ℝ) : Measurable (senKernel2 z) := by
  unfold senKernel2
  refine Measurable.div_const (Measurable.add ?_ ?_) 2
  · exact Measurable.ite (measurableSet_le (measurable_pi_apply 0) measurable_const)
      measurable_const measurable_const
  · exact Measurable.ite (measurableSet_le (measurable_pi_apply 1) measurable_const)
      measurable_const measurable_const

/-- Pointwise dominance $0 \le \psi_1(y) \le z \psi_2(y)$ on $[0, \infty)^2$ for $z \ge 0$. -/
theorem senKernel1_nonneg_and_le_mul_senKernel2 {z : ℝ} (hz : 0 ≤ z) {y : Fin 2 → ℝ}
    (hy0 : 0 ≤ y 0) (hy1 : 0 ≤ y 1) :
    0 ≤ senKernel1 z y ∧ senKernel1 z y ≤ z * senKernel2 z y := by
  rw [senKernel1_def, senKernel2_def]
  split_ifs with h1 h2 h3 h4 <;> constructor <;> nlinarith

/-- Uniform bound $|\psi_1(y)| \le z$ on $[0, \infty)^2$ for $z \ge 0$. -/
theorem abs_senKernel1_le {z : ℝ} (hz : 0 ≤ z) {y : Fin 2 → ℝ} (hy0 : 0 ≤ y 0) (hy1 : 0 ≤ y 1) :
    |senKernel1 z y| ≤ z := by
  obtain ⟨hnn, hle⟩ := senKernel1_nonneg_and_le_mul_senKernel2 hz hy0 hy1
  rw [abs_of_nonneg hnn]
  have hk2 : senKernel2 z y ≤ 1 := by
    rw [senKernel2_def]; split_ifs <;> norm_num
  nlinarith

/-- Uniform bound $|\psi_2(y)| \le 1$. -/
theorem abs_senKernel2_le (z : ℝ) (y : Fin 2 → ℝ) : |senKernel2 z y| ≤ 1 := by
  rw [senKernel2_def]
  split_ifs <;> norm_num

/-- **Unbiasedness of $U_1$ and $U_2$**: for any probability measure $\mu$ on $\mathbb{R}$
supported on $[0, \infty)$, $z \ge 0$, and $n \ge 2$, $\mathbb{E}[U_1] = \Delta_1$ and
$\mathbb{E}[U_2] = \Delta_2$. -/
theorem integral_senUStat1_and_senUStat2 (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ a ∂μ, 0 ≤ a) {z : ℝ} (hz : 0 ≤ z) {n : ℕ} (hn : 2 ≤ n) :
    ∫ x, senUStat1 z x ∂(Measure.pi fun _ : Fin n ↦ μ) = senDelta1 μ z ∧
      ∫ x, senUStat2 z x ∂(Measure.pi fun _ : Fin n ↦ μ) = senDelta2 μ z := by
  let πn := Measure.pi fun _ : Fin n ↦ μ
  let π2 := Measure.pi fun _ : Fin 2 ↦ μ
  have hmean1 : ∫ y, senKernel1 z y ∂π2 = senDelta1 μ z := by
    have hmp := measurePreserving_finTwoArrow μ
    have hint2 : Integrable (senKernel1 z) π2 := by
      refine Integrable.of_bound (measurable_senKernel1 z).aestronglyMeasurable z ?_
      have hae0 : ∀ᵐ y ∂π2, 0 ≤ y 0 :=
        (measurePreserving_eval (fun _ : Fin 2 ↦ μ) 0).quasiMeasurePreserving.ae hpos
      have hae1 : ∀ᵐ y ∂π2, 0 ≤ y 1 :=
        (measurePreserving_eval (fun _ : Fin 2 ↦ μ) 1).quasiMeasurePreserving.ae hpos
      filter_upwards [hae0, hae1] with y h0 h1
      exact abs_senKernel1_le hz h0 h1
    have hcomp_eq : senKernel1 z =
        (fun p : ℝ × ℝ ↦ ((if p.1 < p.2 ∧ p.2 ≤ z then z - p.1 else 0) +
          (if p.2 < p.1 ∧ p.1 ≤ z then z - p.2 else 0)) / 2) ∘
        (MeasurableEquiv.finTwoArrow) := rfl
    rw [hcomp_eq]
    dsimp only [Function.comp_apply]
    rw [hmp.integral_comp' (g := fun p : ℝ × ℝ ↦
      ((if p.1 < p.2 ∧ p.2 ≤ z then z - p.1 else 0) +
        (if p.2 < p.1 ∧ p.1 ≤ z then z - p.2 else 0)) / 2)]
    have hint_prod : Integrable (fun p : ℝ × ℝ ↦
        if p.1 < p.2 ∧ p.2 ≤ z then z - p.1 else 0) (μ.prod μ) := by
      have hae_p : ∀ᵐ p ∂(μ.prod μ), 0 ≤ p.1 := by
        rw [ae_iff]
        have hsub : {p : ℝ × ℝ | ¬ 0 ≤ p.1} ⊆ {x : ℝ | ¬ 0 ≤ x} ×ˢ Set.univ :=
          fun p hp ↦ ⟨hp, trivial⟩
        have h0 : μ {x : ℝ | ¬ 0 ≤ x} = 0 := ae_iff.mp hpos
        exact measure_mono_null hsub (by rw [Measure.prod_prod, h0, zero_mul])
      refine Integrable.of_bound
        ((((measurable_const (a := z)).sub measurable_fst).indicator
          ((measurableSet_lt measurable_fst measurable_snd).inter
            (measurableSet_le measurable_snd
              (measurable_const (a := z))))).aestronglyMeasurable.congr
          (ae_of_all _ fun p : ℝ × ℝ ↦ by
            by_cases h : p.1 < p.2 ∧ p.2 ≤ z <;> simp [h]))
        z ?_
      filter_upwards [hae_p] with p hp
      split_ifs with h
      · rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [h.1, h.2])]; linarith
      · simp [hz]
    have hint_swap : Integrable (fun p : ℝ × ℝ ↦
        if p.2 < p.1 ∧ p.1 ≤ z then z - p.2 else 0) (μ.prod μ) :=
      ((Measure.measurePreserving_swap (μ := μ) (ν := μ)).integrable_comp
        hint_prod.aestronglyMeasurable).mpr hint_prod
    have h_eq_swap :
        ∫ p : ℝ × ℝ, (if p.2 < p.1 ∧ p.1 ≤ z then z - p.2 else 0) ∂(μ.prod μ) =
        ∫ p : ℝ × ℝ, (if p.1 < p.2 ∧ p.2 ≤ z then z - p.1 else 0) ∂(μ.prod μ) := by
      rw [integral_prod _ hint_prod, integral_prod_symm _ hint_swap]
    simp_rw [div_eq_mul_inv, mul_comm _ ((2 : ℝ)⁻¹)]
    rw [integral_const_mul, integral_add hint_prod hint_swap, h_eq_swap,
      ← two_mul, ← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul, senDelta1_def]
  have hmean2 : ∫ y, senKernel2 z y ∂π2 = senDelta2 μ z := by
    have hmp := measurePreserving_finTwoArrow μ
    have hcomp_eq : senKernel2 z =
        (fun p : ℝ × ℝ ↦ ((if p.1 ≤ z then (1 : ℝ) else 0) +
          (if p.2 ≤ z then (1 : ℝ) else 0)) / 2) ∘
        (MeasurableEquiv.finTwoArrow) := rfl
    rw [hcomp_eq]
    dsimp only [Function.comp_apply]
    rw [hmp.integral_comp' (g := fun p : ℝ × ℝ ↦
      ((if p.1 ≤ z then (1 : ℝ) else 0) + (if p.2 ≤ z then (1 : ℝ) else 0)) / 2)]
    have hint1 : Integrable (fun p : ℝ × ℝ ↦ if p.1 ≤ z then (1 : ℝ) else 0) (μ.prod μ) :=
      Integrable.of_bound
        ((((measurable_const (a := (1 : ℝ))).indicator
          (measurableSet_le measurable_fst (measurable_const (a := z)))).aestronglyMeasurable.congr
          (ae_of_all _ fun p : ℝ × ℝ ↦ by by_cases h : p.1 ≤ z <;> simp [h])))
        1 (ae_of_all _ fun p : ℝ × ℝ ↦ by split_ifs <;> norm_num)
    have hint2 : Integrable (fun p : ℝ × ℝ ↦ if p.2 ≤ z then (1 : ℝ) else 0) (μ.prod μ) :=
      ((Measure.measurePreserving_swap (μ := μ) (ν := μ)).integrable_comp
        hint1.aestronglyMeasurable).mpr hint1
    have h_eq_swap2 :
        ∫ p : ℝ × ℝ, (if p.2 ≤ z then (1 : ℝ) else 0) ∂(μ.prod μ) =
        ∫ p : ℝ × ℝ, (if p.1 ≤ z then (1 : ℝ) else 0) ∂(μ.prod μ) := by
      rw [integral_prod _ hint1, integral_prod_symm _ hint2]
    simp_rw [div_eq_mul_inv, mul_comm _ ((2 : ℝ)⁻¹)]
    rw [integral_const_mul, integral_add hint1 hint2, h_eq_swap2]
    have h_iic : ∫ p : ℝ × ℝ, (if p.1 ≤ z then (1 : ℝ) else 0) ∂(μ.prod μ) = cdf μ z := by
      rw [integral_prod _ hint1]
      dsimp only
      have h_in : (fun x : ℝ ↦ ∫ _ : ℝ, (if x ≤ z then (1 : ℝ) else 0) ∂μ) =
          fun x : ℝ ↦ if x ≤ z then (1 : ℝ) else 0 := by
        funext x; rw [integral_const, probReal_univ, one_smul]
      rw [h_in]
      have hset : (fun x : ℝ ↦ if x ≤ z then (1 : ℝ) else 0) =
          (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) := by
        funext x; simp [Set.indicator_apply]
      rw [hset, integral_indicator measurableSet_Iic, integral_const, smul_eq_mul, mul_one,
        measureReal_restrict_apply_univ, cdf_eq_real]
    rw [h_iic, ← two_mul, ← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul, senDelta2_def]
  have hint_e1 (e : Fin 2 ↪o Fin n) : Integrable (fun x : Fin n → ℝ ↦ senKernel1 z (x ∘ e)) πn := by
    have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ μ) e.toEmbedding
    have h1 : Integrable (senKernel1 z) π2 := by
      refine Integrable.of_bound (measurable_senKernel1 z).aestronglyMeasurable z ?_
      have hae0 : ∀ᵐ y ∂π2, 0 ≤ y 0 :=
        (measurePreserving_eval (fun _ : Fin 2 ↦ μ) 0).quasiMeasurePreserving.ae hpos
      have hae1 : ∀ᵐ y ∂π2, 0 ≤ y 1 :=
        (measurePreserving_eval (fun _ : Fin 2 ↦ μ) 1).quasiMeasurePreserving.ae hpos
      filter_upwards [hae0, hae1] with y h0 h1
      exact abs_senKernel1_le hz h0 h1
    exact (hmp.integrable_comp h1.aestronglyMeasurable).mpr h1
  have hint_e2 (e : Fin 2 ↪o Fin n) : Integrable (fun x : Fin n → ℝ ↦ senKernel2 z (x ∘ e)) πn := by
    have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ μ) e.toEmbedding
    have h2 : Integrable (senKernel2 z) π2 :=
      Integrable.of_bound (measurable_senKernel2 z).aestronglyMeasurable 1
        (ae_of_all _ fun y ↦ abs_senKernel2_le z y)
    exact (hmp.integrable_comp h2.aestronglyMeasurable).mpr h2
  constructor
  · simp_rw [senUStat1_def]
    rw [integral_empiricalUStat_eq hn hint_e1]
    intro e
    have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ μ) e.toEmbedding
    have hmap : Measure.map (fun x : Fin n → ℝ ↦ x ∘ e) πn = π2 := hmp.map_eq
    have hmeas_proj : Measurable (fun x : Fin n → ℝ ↦ x ∘ e) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i)
    change ∫ x : Fin n → ℝ, senKernel1 z (x ∘ e) ∂πn = senDelta1 μ z
    rw [← hmean1, ← hmap,
      integral_map hmeas_proj.aemeasurable (measurable_senKernel1 z).aestronglyMeasurable]
  · simp_rw [senUStat2_def]
    rw [integral_empiricalUStat_eq hn hint_e2]
    intro e
    have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ μ) e.toEmbedding
    have hmap : Measure.map (fun x : Fin n → ℝ ↦ x ∘ e) πn = π2 := hmp.map_eq
    have hmeas_proj : Measurable (fun x : Fin n → ℝ ↦ x ∘ e) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i)
    change ∫ x : Fin n → ℝ, senKernel2 z (x ∘ e) ∂πn = senDelta2 μ z
    rw [← hmean2, ← hmap,
      integral_map hmeas_proj.aemeasurable (measurable_senKernel2 z).aestronglyMeasurable]

/-- **Order-statistic simplification of $\widehat{S}$** (Eq. (9)):
when $n \ge 2$, $1 \le q \le n$, the sorted order statistics $X_{(0)} < X_{(1)} < \dots < X_{(q-1)}$
are strictly increasing and satisfy $X_{(i)} \le z$ for $i < q$ and $z < X_{(i)}$ for $q \le i$,
$\widehat{S} = \frac{1}{(n-1)qz}\sum_{i=1}^q \big(z(q-1) - 2(q-i)X_{(i)}\big)$. -/
theorem senEstimator_eq_orderStats {n q : ℕ} (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {z : ℝ} (hz : z ≠ 0) (x : Fin n → ℝ)
    (hstrict : ∀ (i j : Fin n), i < j → j.1 < q → (x ∘ Tuple.sort x) i < (x ∘ Tuple.sort x) j)
    (hpoor : ∀ (i : Fin n), i.1 < q → (x ∘ Tuple.sort x) i ≤ z)
    (hnonpoor : ∀ (i : Fin n), q ≤ i.1 → z < (x ∘ Tuple.sort x) i) :
    let xOrd := x ∘ Tuple.sort x
    senEstimator z x =
      (1 / (((n - 1 : ℕ) : ℝ) * (q : ℝ) * z)) *
        ∑ i : Fin q, (z * ((q - 1 : ℕ) : ℝ) -
          2 * ((q - 1 - i.1 : ℕ) : ℝ) * xOrd ⟨i.1, lt_of_lt_of_le i.2 hqn⟩) := by
  intro xOrd
  have hperm_eq {h : (Fin 2 → ℝ) → ℝ} (hh : IsSymmetricKernel h) :
      empiricalUStat 2 h x = empiricalUStat 2 h xOrd := by
    rw [empiricalUStat_eq_orderedUStatistic hh, empiricalUStat_eq_orderedUStatistic hh]
    dsimp [xOrd]
    rw [orderedUStatistic_def, orderedUStatistic_def, smul_eq_mul, smul_eq_mul]
    congr 1
    let Φ : (Fin 2 ↪ Fin n) ≃ (Fin 2 ↪ Fin n) :=
      { toFun := fun e ↦ e.trans (Tuple.sort x).toEmbedding
        invFun := fun e ↦ e.trans (Tuple.sort x).symm.toEmbedding
        left_inv := fun e ↦ DFunLike.ext _ _ fun i ↦ by simp
        right_inv := fun e ↦ DFunLike.ext _ _ fun i ↦ by simp }
    exact (Fintype.sum_equiv Φ (fun e ↦ h (x ∘ (Tuple.sort x) ∘ e)) (fun e ↦ h (x ∘ e))
      (fun _ ↦ rfl)).symm
  have hU1 : senUStat1 z x =
      (1 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))) *
        ∑ i : Fin q, ((q - 1 - i.1 : ℕ) : ℝ) * (z - xOrd ⟨i.1, lt_of_lt_of_le i.2 hqn⟩) := by
    rw [senUStat1_def, hperm_eq (isSymmetricKernel_senKernel1 z), empiricalUStat_def]
    have hch : (((n.choose 2 : ℕ) : ℝ)) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 := by
      have : n.choose 2 * 2 = n * (n - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))
      have hcast : (((n.choose 2 : ℕ) : ℝ)) * 2 = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast this
      linarith
    have hsum1 : ∑ e : Fin 2 ↪o Fin n, senKernel1 z (xOrd ∘ e) =
        (1 / 2) * ∑ i : Fin q, ((q - 1 - i.1 : ℕ) : ℝ) *
          (z - xOrd ⟨i.1, lt_of_lt_of_le i.2 hqn⟩) := by
      have hterm (e : Fin 2 ↪o Fin n) :
          senKernel1 z (xOrd ∘ e) =
            if (e 1).1 < q then (1 / 2) * (z - xOrd (e 0)) else 0 := by
        have he01 : e 0 < e 1 := e.strictMono (by decide : (0 : Fin 2) < 1)
        by_cases h1q : (e 1).1 < q
        · simp only [h1q, ↓reduceIte, senKernel1_def, Function.comp_apply]
          have hlt : xOrd (e 0) < xOrd (e 1) := hstrict (e 0) (e 1) he01 h1q
          have hle1 : xOrd (e 1) ≤ z := hpoor (e 1) h1q
          have h1 : xOrd (e 0) < xOrd (e 1) ∧ xOrd (e 1) ≤ z := ⟨hlt, hle1⟩
          have h2 : ¬ (xOrd (e 1) < xOrd (e 0) ∧ xOrd (e 0) ≤ z) := fun h ↦ by linarith [h.1]
          simp [h1, h2]; ring
        · simp only [h1q, ↓reduceIte, senKernel1_def, Function.comp_apply]
          push Not at h1q
          have hgt : z < xOrd (e 1) := hnonpoor (e 1) h1q
          have hmono : xOrd (e 0) ≤ xOrd (e 1) := Tuple.monotone_sort x he01.le
          have hn1 : ¬ (xOrd (e 0) < xOrd (e 1) ∧ xOrd (e 1) ≤ z) := fun h ↦ by linarith [h.2]
          have hn2 : ¬ (xOrd (e 1) < xOrd (e 0) ∧ xOrd (e 0) ≤ z) := fun h ↦ by linarith [h.1]
          simp [hn1, hn2]
      simp_rw [hterm]
      rw [← Finset.sum_filter]
      let P := Finset.univ.filter fun e : Fin 2 ↪o Fin n ↦ (e 1).1 < q
      let S := Finset.univ.filter fun p : Fin q × Fin q ↦ p.1 < p.2
      have hbi : ∑ e ∈ P, (1 / 2) * (z - xOrd (e 0)) =
          ∑ p ∈ S, (1 / 2) * (z - xOrd ⟨p.1.1, lt_of_lt_of_le p.1.2 hqn⟩) := by
        refine Finset.sum_bij
          (fun (e : Fin 2 ↪o Fin n) (he : e ∈ P) ↦
            ((⟨(e 0).1, by
                have he01 : (e 0).1 < (e 1).1 := e.strictMono (by decide : (0 : Fin 2) < 1)
                have h1q : (e 1).1 < q := (Finset.mem_filter.mp he).2
                omega⟩ : Fin q),
             (⟨(e 1).1, (Finset.mem_filter.mp he).2⟩ : Fin q)))
          (fun e he ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
            exact e.strictMono (by decide : (0 : Fin 2) < 1))
          (fun e₁ _ e₂ _ hEq ↦ DFunLike.ext _ _ fun a ↦ by
            fin_cases a
            · exact Fin.ext (congrArg (fun p : Fin q × Fin q ↦ p.1.1) hEq)
            · exact Fin.ext (congrArg (fun p : Fin q × Fin q ↦ p.2.1) hEq))
          (fun p hp ↦ by
            have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
            let e : Fin 2 ↪o Fin n := OrderEmbedding.ofStrictMono
              ![⟨p.1.1, lt_of_lt_of_le p.1.2 hqn⟩, ⟨p.2.1, lt_of_lt_of_le p.2.2 hqn⟩]
              (fun a b hab ↦ by
                fin_cases a <;> fin_cases b <;>
                  first | exact absurd hab (by decide) | exact hp_lt)
            refine ⟨e, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
              exact p.2.2
            · ext <;> rfl)
          (fun _ _ ↦ by simp only [Fin.eta])
      rw [hbi, ← Finset.mul_sum]
      congr 1
      have hS_sum : ∑ p ∈ S, (z - xOrd ⟨p.1.1, lt_of_lt_of_le p.1.2 hqn⟩) =
          ∑ i : Fin q, ((q - 1 - i.1 : ℕ) : ℝ) *
            (z - xOrd ⟨i.1, lt_of_lt_of_le i.2 hqn⟩) := by
        have hfib : S = Finset.univ.biUnion fun i : Fin q ↦
            (Finset.univ.filter fun j : Fin q ↦ i < j).image fun j ↦ (i, j) := by
          ext ⟨i, j⟩
          simp [S]
        rw [hfib, Finset.sum_biUnion (fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
          rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hp2 with ⟨_, _, hEq⟩
          exact hij (Prod.ext_iff.mp hEq).1.symm)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_image (fun _ _ _ _ hEq ↦ (Prod.ext_iff.mp hEq).2)]
        dsimp only
        rw [Finset.sum_const (b := z - xOrd ⟨i.1, lt_of_lt_of_le i.2 hqn⟩), nsmul_eq_mul]
        congr 1
        have hcard : (Finset.univ.filter fun j : Fin q ↦ i < j).card = q - 1 - i.1 := by
          have heq_set : (Finset.univ.filter fun j : Fin q ↦ i < j) =
              Finset.Ioi i := by ext j; simp
          rw [heq_set, Fin.card_Ioi]
        exact_mod_cast hcard
      exact hS_sum
    rw [hch, hsum1]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne, hn1_ne]
  have hU2 : senUStat2 z x = (q : ℝ) / (n : ℝ) := by
    rw [senUStat2_def, hperm_eq (isSymmetricKernel_senKernel2 z), empiricalUStat_def]
    have hch : (((n.choose 2 : ℕ) : ℝ)) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 := by
      have : n.choose 2 * 2 = n * (n - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))
      have hcast : (((n.choose 2 : ℕ) : ℝ)) * 2 = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast this
      linarith
    have hsum2 : ∑ e : Fin 2 ↪o Fin n, senKernel2 z (xOrd ∘ e) =
        ((q : ℝ) * ((n - 1 : ℕ) : ℝ)) / 2 := by
      have hterm (e : Fin 2 ↪o Fin n) :
          senKernel2 z (xOrd ∘ e) =
            ((if (e 0).1 < q then (1 : ℝ) else 0) + (if (e 1).1 < q then (1 : ℝ) else 0)) / 2 := by
        simp only [senKernel2_def, Function.comp_apply]
        congr 1; congr 1
        · by_cases h0 : (e 0).1 < q
          · have hp0 : xOrd (e 0) ≤ z := hpoor (e 0) h0; simp [h0, hp0]
          · have hnp0 : z < xOrd (e 0) := hnonpoor (e 0) (not_lt.mp h0)
            simp [h0, not_le.mpr hnp0]
        · by_cases h1 : (e 1).1 < q
          · have hp1 : xOrd (e 1) ≤ z := hpoor (e 1) h1; simp [h1, hp1]
          · have hnp1 : z < xOrd (e 1) := hnonpoor (e 1) (not_lt.mp h1)
            simp [h1, not_le.mpr hnp1]
      simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib]
      have hcount_sum :
          (∑ e : Fin 2 ↪o Fin n, if (e 0).1 < q then (1 : ℝ) else 0) +
            (∑ e : Fin 2 ↪o Fin n, if (e 1).1 < q then (1 : ℝ) else 0) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < q),
            ((Finset.univ.filter fun e : Fin 2 ↪o Fin n ↦ k ∈ Finset.univ.image e).card : ℝ) := by
        have h_each (e : Fin 2 ↪o Fin n) :
            (if (e 0).1 < q then (1 : ℝ) else 0) + (if (e 1).1 < q then (1 : ℝ) else 0) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < q),
              if k ∈ Finset.univ.image e then (1 : ℝ) else 0 := by
          have himg : Finset.univ.image e = {e 0, e 1} := by
            ext k; simp [Fin.exists_fin_two, eq_comm]
          have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
          rw [himg]
          simp only [Finset.sum_boole, Finset.filter_mem_eq_inter]
          by_cases h0 : (e 0).1 < q <;> by_cases h1 : (e 1).1 < q
          · have hsub : ({e 0, e 1} : Finset (Fin n)) ⊆
                Finset.univ.filter (fun k : Fin n ↦ k.1 < q) := by
              intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
              rcases hk with rfl | rfl <;> simp [h0, h1]
            rw [Finset.inter_eq_right.mpr hsub, Finset.card_pair hne]
            simp [h0, h1]; norm_num
          · have hinter : (Finset.univ.filter (fun k : Fin n ↦ k.1 < q)) ∩ {e 0, e 1} = {e 0} := by
              ext k; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hk, rfl | rfl⟩
                · rfl
                · exact absurd hk h1
              · rintro rfl; exact ⟨h0, Or.inl rfl⟩
            rw [hinter, Finset.card_singleton]
            simp [h0, h1]
          · have hinter : (Finset.univ.filter (fun k : Fin n ↦ k.1 < q)) ∩ {e 0, e 1} = {e 1} := by
              ext k; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hk, rfl | rfl⟩
                · exact absurd hk h0
                · rfl
              · rintro rfl; exact ⟨h1, Or.inr rfl⟩
            rw [hinter, Finset.card_singleton]
            simp [h0, h1]
          · have hinter : (Finset.univ.filter (fun k : Fin n ↦ k.1 < q)) ∩ {e 0, e 1} = ∅ := by
              ext k; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
              rintro hk (rfl | rfl)
              · exact h0 hk
              · exact h1 hk
            rw [hinter, Finset.card_empty]
            simp [h0, h1]
        rw [← Finset.sum_add_distrib]
        simp_rw [h_each]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [Finset.sum_boole]
      rw [hcount_sum]
      have hcard_mem (k : Fin n) :
          (Finset.univ.filter fun e : Fin 2 ↪o Fin n ↦ k ∈ Finset.univ.image e).card = n - 1 := by
        simpa [Nat.choose_one_right] using
          card_orderEmbedding_mem_range (d := 2) (n := n) (by decide : 1 ≤ 2) k
      simp_rw [hcard_mem]
      have hcard_q : (Finset.univ.filter fun k : Fin n ↦ k.1 < q).card = q := by
        have hbi : (Finset.univ.filter fun k : Fin n ↦ k.1 < q).card =
            (Finset.univ : Finset (Fin q)).card := by
          refine Finset.card_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ hEq ↦ Fin.ext (Fin.mk.inj hEq))
            (fun i _ ↦ ⟨⟨i.1, lt_of_lt_of_le i.2 hqn⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
        rw [hbi, Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_const, hcard_q, nsmul_eq_mul]
    rw [hch, hsum2]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne, hn1_ne]
  have hsum_coeff :
      2 * ∑ i : Fin q, ((q - 1 - i.1 : ℕ) : ℝ) *
        (z - xOrd ⟨i.1, lt_of_lt_of_le i.2 hqn⟩) =
      ∑ i : Fin q, (z * ((q - 1 : ℕ) : ℝ) -
        2 * ((q - 1 - i.1 : ℕ) : ℝ) * xOrd ⟨i.1, lt_of_lt_of_le i.2 hqn⟩) := by
    have h_z_sum : 2 * ∑ i : Fin q, ((q - 1 - i.1 : ℕ) : ℝ) =
        ∑ _ : Fin q, ((q - 1 : ℕ) : ℝ) := by
      have h_nat : 2 * ∑ i : Fin q, (q - 1 - i.1) = q * (q - 1) := by
        have hrev : ∑ i : Fin q, (q - 1 - i.1) = ∑ i : Fin q, i.1 := by
          refine Fintype.sum_equiv (Fin.revPerm) _ _ fun i ↦ ?_
          simp [Fin.rev]; omega
        rw [hrev, Fin.sum_univ_eq_sum_range (fun x ↦ x), mul_comm, Finset.sum_range_id_mul_two]
      have hcast : (2 : ℝ) * ∑ i : Fin q, ((q - 1 - i.1 : ℕ) : ℝ) =
          (q : ℝ) * ((q - 1 : ℕ) : ℝ) := by exact_mod_cast h_nat
      rw [hcast, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum]
    simp_rw [mul_sub, Finset.sum_sub_distrib,
      show ∀ i : Fin q, 2 * (((q - 1 - i.1 : ℕ) : ℝ) * z) =
        ((q - 1 - i.1 : ℕ) : ℝ) * (2 * z) by intro i; ring, ← Finset.sum_mul]
    have h_z_sum' : (∑ i : Fin q, ((q - 1 - i.1 : ℕ) : ℝ)) * (2 * z) =
        (∑ _ : Fin q, ((q - 1 : ℕ) : ℝ)) * z := by
      calc (∑ i : Fin q, ((q - 1 - i.1 : ℕ) : ℝ)) * (2 * z)
            = (2 * ∑ i : Fin q, ((q - 1 - i.1 : ℕ) : ℝ)) * z := by ring
        _ = (∑ _ : Fin q, ((q - 1 : ℕ) : ℝ)) * z := by rw [h_z_sum]
    rw [h_z_sum', Finset.sum_mul]
    refine congrArg₂ (· - ·) ?_ ?_
    · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [senEstimator_def, hU1, hU2]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (2 / z) * ((1 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) *
      ∑ i : Fin q, ((q - 1 - i.1 : ℕ) : ℝ) * (z - xOrd ⟨i.1, lt_of_lt_of_le i.2 hqn⟩)) /
      ((q : ℝ) / (n : ℝ))) =
      (1 / (((n - 1 : ℕ) : ℝ) * (q : ℝ) * z)) *
        (2 * ∑ i : Fin q, ((q - 1 - i.1 : ℕ) : ℝ) * (z - xOrd ⟨i.1, lt_of_lt_of_le i.2 hqn⟩)) := by
    field_simp [hn_ne, hn1_ne, hq_ne, hz]
  rw [h1, hsum_coeff]

end SenEstimatorDefs

/-! ### 3. Consistency and Asymptotic Unbiasedness of the Sen Estimator -/

section SenAsymptotics

/-- Measurability of the Sen estimator $\widehat{S}_n$. -/
lemma measurable_senEstimator {n : ℕ} (z : ℝ) : Measurable (senEstimator (n := n) z) := by
  unfold senEstimator senUStat1 senUStat2
  exact measurable_const.mul
    ((measurable_empiricalUStat (measurable_senKernel1 z) fun i ↦ measurable_pi_apply i).div
      (measurable_empiricalUStat (measurable_senKernel2 z) fun i ↦ measurable_pi_apply i))

/-- **Theorem 1 (Consistency of $\widehat{S}$)**: for any probability measure $\mu$ on
$\mathbb{R}$ supported on $[0, \infty)$ and poverty line $z > 0$ with $F(z) > 0$,
$\mathbb{P}(|\widehat{S}_n - S| \ge \varepsilon) \to 0$ for every $\varepsilon > 0$. -/
theorem tendsto_prob_abs_senEstimator_sub_ge (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ a ∂μ, 0 ≤ a) {z : ℝ} (hz : 0 < z) (hFz : 0 < cdf μ z)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦
      (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → ℝ | ε ≤ |senEstimator z x - senIndexRatio μ z|}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hae_ustat_bounds : ∀ {n : ℕ}, 2 ≤ n →
      ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μ),
        0 ≤ senUStat1 z x ∧ senUStat1 z x ≤ z * senUStat2 z x := by
    intro n hn
    let πn := Measure.pi fun _ : Fin n ↦ μ
    have hae_all : ∀ᵐ x ∂πn, ∀ i : Fin n, 0 ≤ x i :=
      ae_all_iff.mpr fun i ↦
        (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving.ae hpos
    filter_upwards [hae_all] with x hx
    have h1_nn : 0 ≤ senUStat1 z x := by
      rw [senUStat1_def, empiricalUStat_def]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun e _ ↦
          (senKernel1_nonneg_and_le_mul_senKernel2 hz.le (hx (e 0)) (hx (e 1))).1)
    have h1_le : senUStat1 z x ≤ z * senUStat2 z x := by
      rw [senUStat1_def, senUStat2_def, empiricalUStat_def, empiricalUStat_def]
      have hc_nn : (0 : ℝ) ≤ ((n.choose 2 : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
      calc ((n.choose 2 : ℕ) : ℝ)⁻¹ * ∑ e : Fin 2 ↪o Fin n, senKernel1 z (x ∘ e)
            ≤ ((n.choose 2 : ℕ) : ℝ)⁻¹ * ∑ e : Fin 2 ↪o Fin n, (z * senKernel2 z (x ∘ e)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ ?_) hc_nn
              exact (senKernel1_nonneg_and_le_mul_senKernel2 hz.le (hx (e 0)) (hx (e 1))).2
        _ = z * (((n.choose 2 : ℕ) : ℝ)⁻¹ * ∑ e : Fin 2 ↪o Fin n, senKernel2 z (x ∘ e)) := by
              rw [← Finset.mul_sum]; ring
    exact ⟨h1_nn, h1_le⟩
  have hD_bounds : 0 ≤ senDelta1 μ z ∧ senDelta1 μ z ≤ z * senDelta2 μ z := by
    let π2 := Measure.pi fun _ : Fin 2 ↦ μ
    obtain ⟨hE1, hE2⟩ := integral_senUStat1_and_senUStat2 μ hpos hz.le (le_refl 2)
    have hint1 : Integrable (senUStat1 z) π2 := by
      refine Integrable.of_bound (measurable_empiricalUStat (measurable_senKernel1 z)
        fun i ↦ measurable_pi_apply i).aestronglyMeasurable z ?_
      have hae_all : ∀ᵐ x ∂π2, ∀ i : Fin 2, 0 ≤ x i :=
        ae_all_iff.mpr fun i ↦
          (measurePreserving_eval (fun _ : Fin 2 ↦ μ) i).quasiMeasurePreserving.ae hpos
      filter_upwards [hae_all] with x hx
      rw [Real.norm_eq_abs, senUStat1_def, empiricalUStat_def, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      have hcard2 : (Finset.univ : Finset (Fin 2 ↪o Fin 2)).card = 1 := by
        rw [Finset.card_univ, card_orderEmbedding_fin]; norm_num
      have hsum_le : |∑ e : Fin 2 ↪o Fin 2, senKernel1 z (x ∘ e)| ≤ z := by
        calc |∑ e : Fin 2 ↪o Fin 2, senKernel1 z (x ∘ e)|
              ≤ ∑ e : Fin 2 ↪o Fin 2, |senKernel1 z (x ∘ e)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ : Fin 2 ↪o Fin 2, z := Finset.sum_le_sum fun e _ ↦
                abs_senKernel1_le hz.le (hx (e 0)) (hx (e 1))
          _ = z := by rw [Finset.sum_const, hcard2, one_nsmul]
      have hch2 : (((2 : ℕ).choose 2 : ℕ) : ℝ)⁻¹ = 1 := by norm_num
      rw [hch2, one_mul]; exact hsum_le
    have hint2 : Integrable (fun x : Fin 2 → ℝ ↦ z * senUStat2 z x) π2 := by
      refine (Integrable.of_bound (measurable_empiricalUStat (measurable_senKernel2 z)
        fun i ↦ measurable_pi_apply i).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)).const_mul z
      change |senUStat2 z x| ≤ 1
      rw [senUStat2_def, empiricalUStat_def, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      have hcard2 : (Finset.univ : Finset (Fin 2 ↪o Fin 2)).card = 1 := by
        rw [Finset.card_univ, card_orderEmbedding_fin]; norm_num
      have hch2 : (((2 : ℕ).choose 2 : ℕ) : ℝ)⁻¹ = 1 := by norm_num
      rw [hch2, one_mul]
      calc |∑ e : Fin 2 ↪o Fin 2, senKernel2 z (x ∘ e)|
            ≤ ∑ e : Fin 2 ↪o Fin 2, |senKernel2 z (x ∘ e)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin 2 ↪o Fin 2, (1 : ℝ) := Finset.sum_le_sum fun e _ ↦ abs_senKernel2_le z _
        _ = 1 := by rw [Finset.sum_const, hcard2, one_nsmul]
    refine ⟨?_, ?_⟩
    · rw [← hE1]
      refine integral_nonneg_of_ae ?_
      filter_upwards [hae_ustat_bounds (le_refl 2)] with x hx
      exact hx.1
    · rw [← hE1, ← hE2, ← integral_const_mul]
      exact integral_mono_ae hint1 hint2
        (by filter_upwards [hae_ustat_bounds (le_refl 2)] with x hx; exact hx.2)
  have hU1_conv : ∀ t > 0, Tendsto (fun n ↦
      (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → ℝ | t ≤ |senUStat1 z x - senDelta1 μ z|}) atTop (𝓝 0) := by
    intro t ht
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have htend0 : Tendsto (fun n : ℕ ↦ (4 * z ^ 2 / t ^ 2) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      rw [← mul_zero (4 * z ^ 2 / t ^ 2)]
      exact tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 2, htend0.eventually (gt_mem_nhds hδ)] with n hn hlt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    let πn := Measure.pi fun _ : Fin n ↦ μ
    have hmem2 (e : Fin 2 ↪o Fin n) :
        MemLp (fun x : Fin n → ℝ ↦ senKernel1 z (x ∘ e)) 2 πn := by
      refine memLp_of_bounded (a := -z) (b := z) ?_
        ((measurable_senKernel1 z).comp
          (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i))).aestronglyMeasurable 2
      have hae0 : ∀ᵐ x ∂πn, 0 ≤ x (e 0) :=
        (measurePreserving_eval (fun _ : Fin n ↦ μ) (e 0)).quasiMeasurePreserving.ae hpos
      have hae1 : ∀ᵐ x ∂πn, 0 ≤ x (e 1) :=
        (measurePreserving_eval (fun _ : Fin n ↦ μ) (e 1)).quasiMeasurePreserving.ae hpos
      filter_upwards [hae0, hae1] with x h0 h1
      exact abs_le.mp (abs_senKernel1_le hz.le h0 h1)
    have hvar := variance_empiricalUStat_le (d := 2) (n := n) (hd := by decide) (hdn := by omega)
      measurable_pi_apply (iIndepFun_pi (μ := fun _ : Fin n ↦ μ)
        (X := fun _ (a : ℝ) ↦ a) (fun _ ↦ aemeasurable_id))
      (measurable_senKernel1 z) hmem2 (V := z ^ 2) fun e ↦ by
        change Var[fun x ↦ senKernel1 z (x ∘ e); πn] ≤ z ^ 2
        rw [variance_eq_sub (hmem2 e)]
        dsimp only [Pi.pow_apply]
        have hsq_le : ∫ x, (senKernel1 z (x ∘ e)) ^ 2 ∂πn ≤ z ^ 2 := by
          calc ∫ x, (senKernel1 z (x ∘ e)) ^ 2 ∂πn ≤ ∫ _, z ^ 2 ∂πn := by
                refine integral_mono_ae (hmem2 e).integrable_sq (integrable_const _) ?_
                have hae0 : ∀ᵐ x ∂πn, 0 ≤ x (e 0) :=
                  (measurePreserving_eval (fun _ : Fin n ↦ μ) (e 0)).quasiMeasurePreserving.ae hpos
                have hae1 : ∀ᵐ x ∂πn, 0 ≤ x (e 1) :=
                  (measurePreserving_eval (fun _ : Fin n ↦ μ) (e 1)).quasiMeasurePreserving.ae hpos
                filter_upwards [hae0, hae1] with x h0 h1
                have := pow_le_pow_left₀ (abs_nonneg _)
                  (abs_senKernel1_le hz.le (y := x ∘ e) h0 h1) 2
                rwa [sq_abs] at this
            _ = z ^ 2 := by simp
        linarith [sq_nonneg (∫ x, senKernel1 z (x ∘ e) ∂πn)]
    have hcheb :
        πn {x : Fin n → ℝ | t ≤ |senUStat1 z x - ∫ y, senUStat1 z y ∂πn|} ≤
          ENNReal.ofReal (Var[senUStat1 z; πn] / t ^ 2) :=
      ProbabilityTheory.meas_ge_le_variance_div_sq
        (hX := memLp_empiricalUStat (X := fun i (x : Fin n → ℝ) ↦ x i) hmem2) (hc := ht)
    rw [(integral_senUStat1_and_senUStat2 μ hpos hz.le hn).1] at hcheb
    have hcheb_real :
        πn.real {x : Fin n → ℝ | t ≤ |senUStat1 z x - senDelta1 μ z|} ≤
          Var[senUStat1 z; πn] / t ^ 2 := by
      rw [Measure.real]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
        (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg t)))
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hbound : (((2 : ℕ) : ℝ) ^ 2 / (n : ℝ) * z ^ 2) / t ^ 2 =
        (4 * z ^ 2 / t ^ 2) * (n : ℝ)⁻¹ := by
      push_cast
      field_simp [hn_pos.ne']
      norm_num
    exact (hcheb_real.trans (div_le_div_of_nonneg_right hvar (by positivity))).trans_lt
      (by rwa [hbound])
  have hU2_conv : ∀ t > 0, Tendsto (fun n ↦
      (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → ℝ | t ≤ |senUStat2 z x - senDelta2 μ z|}) atTop (𝓝 0) := by
    intro t ht
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have htend0 : Tendsto (fun n : ℕ ↦ (4 / t ^ 2) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      rw [← mul_zero (4 / t ^ 2)]
      exact tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 2, htend0.eventually (gt_mem_nhds hδ)] with n hn hlt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    let πn := Measure.pi fun _ : Fin n ↦ μ
    have hmem2 (e : Fin 2 ↪o Fin n) :
        MemLp (fun x : Fin n → ℝ ↦ senKernel2 z (x ∘ e)) 2 πn :=
      memLp_of_bounded (a := -1) (b := 1)
        (ae_of_all _ fun x ↦ abs_le.mp (abs_senKernel2_le z (x ∘ e)))
        ((measurable_senKernel2 z).comp
          (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i))).aestronglyMeasurable 2
    have hvar := variance_empiricalUStat_le (d := 2) (n := n) (hd := by decide) (hdn := by omega)
      measurable_pi_apply (iIndepFun_pi (μ := fun _ : Fin n ↦ μ)
        (X := fun _ (a : ℝ) ↦ a) (fun _ ↦ aemeasurable_id))
      (measurable_senKernel2 z) hmem2 (V := 1) fun e ↦ by
        change Var[fun x ↦ senKernel2 z (x ∘ e); πn] ≤ 1
        rw [variance_eq_sub (hmem2 e)]
        dsimp only [Pi.pow_apply]
        have hsq_le : ∫ x, (senKernel2 z (x ∘ e)) ^ 2 ∂πn ≤ 1 := by
          calc ∫ x, (senKernel2 z (x ∘ e)) ^ 2 ∂πn ≤ ∫ _, (1 : ℝ) ∂πn := by
                refine integral_mono_ae (hmem2 e).integrable_sq (integrable_const _)
                  (ae_of_all _ fun x ↦ ?_)
                have := pow_le_pow_left₀ (abs_nonneg _) (abs_senKernel2_le z (x ∘ e)) 2
                rwa [sq_abs, one_pow] at this
            _ = 1 := by simp
        linarith [sq_nonneg (∫ x, senKernel2 z (x ∘ e) ∂πn)]
    have hcheb :
        πn {x : Fin n → ℝ | t ≤ |senUStat2 z x - ∫ y, senUStat2 z y ∂πn|} ≤
          ENNReal.ofReal (Var[senUStat2 z; πn] / t ^ 2) :=
      ProbabilityTheory.meas_ge_le_variance_div_sq
        (hX := memLp_empiricalUStat (X := fun i (x : Fin n → ℝ) ↦ x i) hmem2) (hc := ht)
    rw [(integral_senUStat1_and_senUStat2 μ hpos hz.le hn).2] at hcheb
    have hcheb_real :
        πn.real {x : Fin n → ℝ | t ≤ |senUStat2 z x - senDelta2 μ z|} ≤
          Var[senUStat2 z; πn] / t ^ 2 := by
      rw [Measure.real]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
        (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg t)))
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hbound : (((2 : ℕ) : ℝ) ^ 2 / (n : ℝ) * 1) / t ^ 2 =
        (4 / t ^ 2) * (n : ℝ)⁻¹ := by
      push_cast
      field_simp [hn_pos.ne']
      norm_num
    exact (hcheb_real.trans (div_le_div_of_nonneg_right hvar (by positivity))).trans_lt
      (by rwa [hbound])
  have hD2_pos : 0 < senDelta2 μ z := by rwa [senDelta2_def]
  have hD1_abs : |senDelta1 μ z| ≤ z := by
    have h2 : senDelta2 μ z ≤ 1 := by rw [senDelta2_def]; exact cdf_le_one μ z
    rw [abs_of_nonneg hD_bounds.1]; nlinarith [hD_bounds.1, hD_bounds.2]
  let δ1 := min (senDelta2 μ z / 2)
    (ε * z * (senDelta2 μ z) ^ 2 / (8 * (senDelta2 μ z + |senDelta1 μ z| + 1)))
  have hδ1_pos : 0 < δ1 := lt_min (half_pos hD2_pos) (by positivity)
  have hU1_ev := (Metric.tendsto_nhds.mp (hU1_conv δ1 hδ1_pos)) (η / 2) (half_pos hη)
  have hU2_ev := (Metric.tendsto_nhds.mp (hU2_conv δ1 hδ1_pos)) (η / 2) (half_pos hη)
  filter_upwards [hU1_ev, hU2_ev] with n hn1 hn2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hn1 hn2 ⊢
  let πn := Measure.pi fun _ : Fin n ↦ μ
  have hsub : {x : Fin n → ℝ | ε ≤ |senEstimator z x - senIndexRatio μ z|} ⊆
      {x : Fin n → ℝ | δ1 ≤ |senUStat1 z x - senDelta1 μ z|} ∪
      {x : Fin n → ℝ | δ1 ≤ |senUStat2 z x - senDelta2 μ z|} := by
    intro x hx
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hx ⊢
    by_contra! hnot
    obtain ⟨h1, h2⟩ := hnot
    have h1' : |senUStat1 z x - senDelta1 μ z| <
        ε * z * (senDelta2 μ z) ^ 2 / (8 * (senDelta2 μ z + |senDelta1 μ z| + 1)) :=
      h1.trans_le (min_le_right _ _)
    have h2' : |senUStat2 z x - senDelta2 μ z| <
        ε * z * (senDelta2 μ z) ^ 2 / (8 * (senDelta2 μ z + |senDelta1 μ z| + 1)) :=
      h2.trans_le (min_le_right _ _)
    have h2_half : |senUStat2 z x - senDelta2 μ z| < senDelta2 μ z / 2 :=
      h2.trans_le (min_le_left _ _)
    have hU2_low : senDelta2 μ z / 2 < senUStat2 z x := by
      linarith [(abs_lt.mp h2_half).1]
    have hU2_pos : 0 < senUStat2 z x := lt_trans (half_pos hD2_pos) hU2_low
    have hdiff_eq : senEstimator z x - senIndexRatio μ z =
        2 * ((senUStat1 z x - senDelta1 μ z) * senDelta2 μ z +
          senDelta1 μ z * (senDelta2 μ z - senUStat2 z x)) /
          (z * senUStat2 z x * senDelta2 μ z) := by
      rw [senEstimator_def, senIndexRatio_def]
      field_simp [hz.ne', hU2_pos.ne', hD2_pos.ne']
      ring
    have hden_ge : z * (senDelta2 μ z) ^ 2 / 2 ≤ z * senUStat2 z x * senDelta2 μ z := by
      have : z * (senDelta2 μ z / 2) * senDelta2 μ z ≤ z * senUStat2 z x * senDelta2 μ z := by
        gcongr
      linarith
    have hnum_lt :
        |2 * ((senUStat1 z x - senDelta1 μ z) * senDelta2 μ z +
          senDelta1 μ z * (senDelta2 μ z - senUStat2 z x))| <
        ε * (z * (senDelta2 μ z) ^ 2 / 2) := by
      have htri :
          |(senUStat1 z x - senDelta1 μ z) * senDelta2 μ z +
            senDelta1 μ z * (senDelta2 μ z - senUStat2 z x)| ≤
          |senUStat1 z x - senDelta1 μ z| * senDelta2 μ z +
            |senDelta1 μ z| * |senUStat2 z x - senDelta2 μ z| := by
        calc |(senUStat1 z x - senDelta1 μ z) * senDelta2 μ z +
                senDelta1 μ z * (senDelta2 μ z - senUStat2 z x)|
              ≤ |(senUStat1 z x - senDelta1 μ z) * senDelta2 μ z| +
                |senDelta1 μ z * (senDelta2 μ z - senUStat2 z x)| := abs_add_le _ _
          _ = |senUStat1 z x - senDelta1 μ z| * senDelta2 μ z +
                |senDelta1 μ z| * |senUStat2 z x - senDelta2 μ z| := by
                rw [abs_mul, abs_mul, abs_of_pos hD2_pos,
                  abs_sub_comm (senDelta2 μ z) (senUStat2 z x)]
      have hbound_num :
          2 * (|senUStat1 z x - senDelta1 μ z| * senDelta2 μ z +
            |senDelta1 μ z| * |senUStat2 z x - senDelta2 μ z|) <
          ε * (z * (senDelta2 μ z) ^ 2 / 2) := by
        have hpos_sum : 0 < senDelta2 μ z + |senDelta1 μ z| + 1 := by positivity
        have h1_mul := mul_lt_mul_of_pos_right h1' hD2_pos
        have h2_mul := mul_le_mul_of_nonneg_left h2'.le (abs_nonneg (senDelta1 μ z))
        have hcomb :
            |senUStat1 z x - senDelta1 μ z| * senDelta2 μ z +
              |senDelta1 μ z| * |senUStat2 z x - senDelta2 μ z| <
            (ε * z * (senDelta2 μ z) ^ 2 / (8 * (senDelta2 μ z + |senDelta1 μ z| + 1))) *
              (senDelta2 μ z + |senDelta1 μ z| + 1) := by
          have : 0 < ε * z * (senDelta2 μ z) ^ 2 / (8 * (senDelta2 μ z + |senDelta1 μ z| + 1)) := by
            positivity
          nlinarith
        have hcancel :
            (ε * z * (senDelta2 μ z) ^ 2 / (8 * (senDelta2 μ z + |senDelta1 μ z| + 1))) *
              (senDelta2 μ z + |senDelta1 μ z| + 1) =
            ε * z * (senDelta2 μ z) ^ 2 / 8 := by
          field_simp [hpos_sum.ne']
        have hpos_rhs : 0 < ε * z * (senDelta2 μ z) ^ 2 := by positivity
        linarith
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hquot_lt : |senEstimator z x - senIndexRatio μ z| < ε := by
      rw [hdiff_eq, abs_div, abs_of_pos (by positivity : 0 < z * senUStat2 z x * senDelta2 μ z),
        div_lt_iff₀ (by positivity : 0 < z * senUStat2 z x * senDelta2 μ z)]
      nlinarith
    linarith
  calc πn.real {x : Fin n → ℝ | ε ≤ |senEstimator z x - senIndexRatio μ z|}
        ≤ πn.real ({x : Fin n → ℝ | δ1 ≤ |senUStat1 z x - senDelta1 μ z|} ∪
            {x : Fin n → ℝ | δ1 ≤ |senUStat2 z x - senDelta2 μ z|}) :=
          measureReal_mono hsub
    _ ≤ πn.real {x : Fin n → ℝ | δ1 ≤ |senUStat1 z x - senDelta1 μ z|} +
          πn.real {x : Fin n → ℝ | δ1 ≤ |senUStat2 z x - senDelta2 μ z|} :=
          measureReal_union_le _ _
    _ < η := by linarith

/-- **Theorem 2 (Asymptotic unbiasedness of $\widehat{S}$)**: for any probability measure $\mu$
on $\mathbb{R}$ supported on $[0, \infty)$ and poverty line $z > 0$ with $F(z) > 0$,
$\lim_{n \to \infty} \mathbb{E}[\widehat{S}_n] = S$. -/
theorem tendsto_integral_senEstimator (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ a ∂μ, 0 ≤ a) {z : ℝ} (hz : 0 < z) (hFz : 0 < cdf μ z) :
    Tendsto (fun n ↦ ∫ x : Fin n → ℝ, senEstimator z x ∂(Measure.pi fun _ : Fin n ↦ μ))
      atTop (𝓝 (senIndexRatio μ z)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcons := Metric.tendsto_nhds.mp
    (tendsto_prob_abs_senEstimator_sub_ge μ hpos hz hFz (half_pos hε))
    (ε / 8) (by positivity)
  have hD2_pos : 0 < senDelta2 μ z := by rwa [senDelta2_def]
  have hD_bounds : 0 ≤ senDelta1 μ z ∧ senDelta1 μ z ≤ z * senDelta2 μ z := by
    let π2 := Measure.pi fun _ : Fin 2 ↦ μ
    obtain ⟨hE1, hE2⟩ := integral_senUStat1_and_senUStat2 μ hpos hz.le (le_refl 2)
    have hae_all : ∀ᵐ x ∂π2, ∀ i : Fin 2, 0 ≤ x i :=
      ae_all_iff.mpr fun i ↦
        (measurePreserving_eval (fun _ : Fin 2 ↦ μ) i).quasiMeasurePreserving.ae hpos
    have hint1 : Integrable (senUStat1 z) π2 := by
      refine Integrable.of_bound (measurable_empiricalUStat (measurable_senKernel1 z)
        fun i ↦ measurable_pi_apply i).aestronglyMeasurable z ?_
      filter_upwards [hae_all] with x hx
      rw [Real.norm_eq_abs, senUStat1_def, empiricalUStat_def, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      have hcard2 : (Finset.univ : Finset (Fin 2 ↪o Fin 2)).card = 1 := by
        rw [Finset.card_univ, card_orderEmbedding_fin]; norm_num
      have hch2 : (((2 : ℕ).choose 2 : ℕ) : ℝ)⁻¹ = 1 := by norm_num
      rw [hch2, one_mul]
      calc |∑ e : Fin 2 ↪o Fin 2, senKernel1 z (x ∘ e)|
            ≤ ∑ e : Fin 2 ↪o Fin 2, |senKernel1 z (x ∘ e)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin 2 ↪o Fin 2, z := Finset.sum_le_sum fun e _ ↦
              abs_senKernel1_le hz.le (hx (e 0)) (hx (e 1))
        _ = z := by rw [Finset.sum_const, hcard2, one_nsmul]
    have hint2 : Integrable (fun x : Fin 2 → ℝ ↦ z * senUStat2 z x) π2 := by
      refine (Integrable.of_bound (measurable_empiricalUStat (measurable_senKernel2 z)
        fun i ↦ measurable_pi_apply i).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)).const_mul z
      change |senUStat2 z x| ≤ 1
      rw [senUStat2_def, empiricalUStat_def, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      have hcard2 : (Finset.univ : Finset (Fin 2 ↪o Fin 2)).card = 1 := by
        rw [Finset.card_univ, card_orderEmbedding_fin]; norm_num
      have hch2 : (((2 : ℕ).choose 2 : ℕ) : ℝ)⁻¹ = 1 := by norm_num
      rw [hch2, one_mul]
      calc |∑ e : Fin 2 ↪o Fin 2, senKernel2 z (x ∘ e)|
            ≤ ∑ e : Fin 2 ↪o Fin 2, |senKernel2 z (x ∘ e)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin 2 ↪o Fin 2, (1 : ℝ) := Finset.sum_le_sum fun e _ ↦ abs_senKernel2_le z _
        _ = 1 := by rw [Finset.sum_const, hcard2, one_nsmul]
    refine ⟨?_, ?_⟩
    · rw [← hE1]
      refine integral_nonneg_of_ae ?_
      filter_upwards [hae_all] with x hx
      rw [senUStat1_def, empiricalUStat_def]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun e _ ↦
          (senKernel1_nonneg_and_le_mul_senKernel2 hz.le (hx (e 0)) (hx (e 1))).1)
    · rw [← hE1, ← hE2, ← integral_const_mul]
      refine integral_mono_ae hint1 hint2 ?_
      filter_upwards [hae_all] with x hx
      rw [senUStat1_def, senUStat2_def, empiricalUStat_def, empiricalUStat_def]
      have hc_nn : (0 : ℝ) ≤ (((2 : ℕ).choose 2 : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
      calc (((2 : ℕ).choose 2 : ℕ) : ℝ)⁻¹ * ∑ e : Fin 2 ↪o Fin 2, senKernel1 z (x ∘ e)
            ≤ (((2 : ℕ).choose 2 : ℕ) : ℝ)⁻¹ *
                ∑ e : Fin 2 ↪o Fin 2, (z * senKernel2 z (x ∘ e)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ ?_) hc_nn
              exact (senKernel1_nonneg_and_le_mul_senKernel2 hz.le (hx (e 0)) (hx (e 1))).2
        _ = z * ((((2 : ℕ).choose 2 : ℕ) : ℝ)⁻¹ * ∑ e : Fin 2 ↪o Fin 2, senKernel2 z (x ∘ e)) := by
              rw [← Finset.mul_sum]; ring
  have hS_nonneg : 0 ≤ senIndexRatio μ z := by
    rw [senIndexRatio_def]
    exact mul_nonneg (by positivity) (div_nonneg hD_bounds.1 hD2_pos.le)
  have hS_le_two : senIndexRatio μ z ≤ 2 := by
    rw [senIndexRatio_def]
    have h1 : (2 / z) * (senDelta1 μ z / senDelta2 μ z) =
        (2 * senDelta1 μ z) / (z * senDelta2 μ z) := by ring
    rw [h1, div_le_iff₀ (mul_pos hz hD2_pos)]
    linarith [hD_bounds.2]
  filter_upwards [eventually_ge_atTop 2, hcons] with n hn hprob
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hprob
  let πn := Measure.pi fun _ : Fin n ↦ μ
  have hae_est : ∀ᵐ x ∂πn, 0 ≤ senEstimator z x ∧ senEstimator z x ≤ 2 := by
    have hae_all : ∀ᵐ x ∂πn, ∀ i : Fin n, 0 ≤ x i :=
      ae_all_iff.mpr fun i ↦
        (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving.ae hpos
    filter_upwards [hae_all] with x hx
    have h0 : 0 ≤ senUStat1 z x := by
      rw [senUStat1_def, empiricalUStat_def]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun e _ ↦
          (senKernel1_nonneg_and_le_mul_senKernel2 hz.le (hx (e 0)) (hx (e 1))).1)
    have h1 : senUStat1 z x ≤ z * senUStat2 z x := by
      rw [senUStat1_def, senUStat2_def, empiricalUStat_def, empiricalUStat_def]
      have hc_nn : (0 : ℝ) ≤ ((n.choose 2 : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
      calc ((n.choose 2 : ℕ) : ℝ)⁻¹ * ∑ e : Fin 2 ↪o Fin n, senKernel1 z (x ∘ e)
            ≤ ((n.choose 2 : ℕ) : ℝ)⁻¹ * ∑ e : Fin 2 ↪o Fin n, (z * senKernel2 z (x ∘ e)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ ?_) hc_nn
              exact (senKernel1_nonneg_and_le_mul_senKernel2 hz.le (hx (e 0)) (hx (e 1))).2
        _ = z * (((n.choose 2 : ℕ) : ℝ)⁻¹ * ∑ e : Fin 2 ↪o Fin n, senKernel2 z (x ∘ e)) := by
              rw [← Finset.mul_sum]; ring
    have hU2_nn : 0 ≤ senUStat2 z x := by
      have : 0 ≤ z * senUStat2 z x := h0.trans h1
      exact nonneg_of_mul_nonneg_right this hz
    refine ⟨?_, ?_⟩
    · rw [senEstimator_def]
      exact mul_nonneg (div_nonneg (by norm_num) hz.le) (div_nonneg h0 hU2_nn)
    · rw [senEstimator_def]
      rcases eq_or_lt_of_le hU2_nn with h0' | hpos'
      · simp [← h0']
      · have h2 : (2 / z) * (senUStat1 z x / senUStat2 z x) =
            (2 * senUStat1 z x) / (z * senUStat2 z x) := by ring
        rw [h2, div_le_iff₀ (mul_pos hz hpos')]
        linarith [h1]
  have hae_bdd : ∀ᵐ x ∂πn, |senEstimator z x - senIndexRatio μ z| ≤ 4 := by
    filter_upwards [hae_est] with x hx
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  have hint_est : Integrable (senEstimator z) πn := by
    refine Integrable.of_bound (measurable_senEstimator z).aestronglyMeasurable 2 ?_
    filter_upwards [hae_est] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  have hint_diff : Integrable (fun x : Fin n → ℝ ↦ |senEstimator z x - senIndexRatio μ z|) πn :=
    (hint_est.sub (integrable_const _)).norm
  let A := {x : Fin n → ℝ | ε / 2 ≤ |senEstimator z x - senIndexRatio μ z|}
  have hA_meas : MeasurableSet A :=
    measurableSet_le measurable_const ((measurable_senEstimator z).sub measurable_const).norm
  have hsplit : ∫ x, |senEstimator z x - senIndexRatio μ z| ∂πn =
      (∫ x in A, |senEstimator z x - senIndexRatio μ z| ∂πn) +
      (∫ x in Aᶜ, |senEstimator z x - senIndexRatio μ z| ∂πn) :=
    (integral_add_compl hA_meas hint_diff).symm
  have h_on_A : ∫ x in A, |senEstimator z x - senIndexRatio μ z| ∂πn ≤ 4 * πn.real A := by
    calc ∫ x in A, |senEstimator z x - senIndexRatio μ z| ∂πn
          ≤ ∫ _ in A, (4 : ℝ) ∂πn := by
            refine setIntegral_mono_ae_restrict hint_diff.integrableOn integrableOn_const ?_
            exact ae_restrict_of_ae hae_bdd
      _ = 4 * πn.real A := by simp [Measure.real, mul_comm]
  have h_on_Ac : ∫ x in Aᶜ, |senEstimator z x - senIndexRatio μ z| ∂πn ≤ ε / 2 := by
    calc ∫ x in Aᶜ, |senEstimator z x - senIndexRatio μ z| ∂πn
          ≤ ∫ _ in Aᶜ, (ε / 2) ∂πn := by
            refine setIntegral_mono_on hint_diff.integrableOn integrableOn_const hA_meas.compl ?_
            intro x hx
            simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx
            exact hx.le
      _ = (ε / 2) * πn.real Aᶜ := by simp [Measure.real, mul_comm]
      _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left
            (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one) (by positivity)
      _ = ε / 2 := mul_one _
  rw [Real.dist_eq]
  have hmean_eq : (∫ x, senEstimator z x ∂πn) - senIndexRatio μ z =
      ∫ x, (senEstimator z x - senIndexRatio μ z) ∂πn := by
    rw [integral_sub hint_est (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [hmean_eq]
  calc |∫ x, (senEstimator z x - senIndexRatio μ z) ∂πn|
        ≤ ∫ x, |senEstimator z x - senIndexRatio μ z| ∂πn :=
          norm_integral_le_integral_norm (fun x : Fin n → ℝ ↦ senEstimator z x - senIndexRatio μ z)
    _ = (∫ x in A, |senEstimator z x - senIndexRatio μ z| ∂πn) +
          (∫ x in Aᶜ, |senEstimator z x - senIndexRatio μ z| ∂πn) := hsplit
    _ ≤ 4 * πn.real A + ε / 2 := add_le_add h_on_A h_on_Ac
    _ < ε := by linarith

end SenAsymptotics

end Papers.arxiv_2603_17327
