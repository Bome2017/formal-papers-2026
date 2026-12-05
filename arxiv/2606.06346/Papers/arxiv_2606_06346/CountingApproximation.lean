module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Eduardo Nakano, Chang C. Y.
   Dorea, "Unified formulas for conditional quantities and transportation functionals",
   arXiv:2606.06346, https://arxiv.org/abs/2606.06346. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.SzarekWerner
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2606_06346.TransportationFunctionals
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Binomial.Support
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms
import TauCeti.Probability.Distributions.Poisson.Sum

/-!
# Normal Approximation of Classical Counting Distributions

Formalization of Section 4.2 (`Examples: Normal approximation of classical counting distributions`,
lines 2286–2584) of Vila, Nakano, and Dorea (*Unified formulas for conditional quantities and
transportation functionals*, `arXiv:2606.06346`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2606.06346»`:

* `standardizedPoint`, `standardizedSum`, `standardizedLaw`, `countCdf`: standardized lattice
  support points `(k - n μ) / (σ √n)`, standardized sum `Z_n`, standardized law, and
  integer-indexed CDF `F_n(k)` with `F_n(-1) = 0`.
* `quantile_standardizedLaw_eq_of_mem_Ioc`: piecewise-constant quantile formula for
  `F_{Z_n}^{-1}(u)` on `(F_n(k - 1), F_n(k)]`.
* `hasSum_wassersteinDist_rpow_standardizedLaw`,
  `wassersteinDist_rpow_standardizedLaw_eq_tsum`,
  `hasSum_upperWassersteinDist_rpow_standardizedLaw_one_sub`,
  `hasSum_upperWassersteinDist_rpow_standardizedLaw`,
  `upperWassersteinDist_rpow_standardizedLaw_eq_tsum`: series representations `\eqref{W-discrete}`
  and `\eqref{Wbar-discrete}` and reflected normal quantile form via `Φ⁻¹(1 - u) = -Φ⁻¹(u)`.
* `quantileCorrelation`,
  `wassersteinDist_two_sq_standardizedLaw_of_unit_var`,
  `upperWassersteinDist_two_sq_standardizedLaw_of_unit_var`,
  `tendsto_wassersteinDist_two_iff_tendsto_quantileCorrelation`: Remark `\label{rem-pre}` expressing
  `W₂²(F_{Z_n}, Φ)` and `W̄₂²(F_{Z_n}, Φ)` in terms of the quantile correlation `γ₂(F_{Z_n}, Φ)`
  when `Z_n` has mean `0` and unit variance.
* `hasLaw_sum_poissonMeasure_of_iIndepFun`, `countCdf_poissonMeasure`,
  `wassersteinDist_rpow_standardized_poissonMeasure`,
  `upperWassersteinDist_rpow_standardized_poissonMeasure`: Subsubsection 4.2.1 (Poisson model).
* `hasLaw_sum_bernoulli_eq_binomial`, `countCdf_binomial`,
  `wassersteinDist_rpow_standardized_binomial`,
  `upperWassersteinDist_rpow_standardized_binomial`: Subsubsection 4.2.2 (Binomial model).
* `hasLaw_sum_negativeBinomialMeasure_of_iIndepFun`, `countCdf_negativeBinomialMeasure`,
  `wassersteinDist_rpow_standardized_negativeBinomialMeasure`,
  `upperWassersteinDist_rpow_standardized_negativeBinomialMeasure`: Subsubsection 4.2.3
  (Negative Binomial model).
* `witness_counting_normal_approximation`: joint non-vacuity witness on Poisson, Binomial, and
  Negative Binomial counting models.

## Source correspondence

* `On_conditional_expectations.tex` (`arXiv:2606.06346`),
  Section 4.2 (lines 2286–2584):
  * Discrete quantile & series formulas `\eqref{W-discrete}`–`\eqref{Wbar-discrete}` (L2288–2354):
    `standardizedPoint`, `standardizedSum`, `standardizedLaw`, `countCdf`,
    `quantile_standardizedLaw_eq_of_mem_Ioc`,
    `wassersteinDist_rpow_standardizedLaw_eq_tsum`,
    `upperWassersteinDist_rpow_standardizedLaw_eq_tsum`.
  * Remark `\label{rem-pre}` (L2356–2377): `quantileCorrelation`,
    `wassersteinDist_two_sq_standardizedLaw_of_unit_var`,
    `upperWassersteinDist_two_sq_standardizedLaw_of_unit_var`,
    `tendsto_wassersteinDist_two_iff_tendsto_quantileCorrelation`.
  * Subsubsection 4.2.1 Poisson (L2389–2449): `wassersteinDist_rpow_standardized_poissonMeasure`,
    `upperWassersteinDist_rpow_standardized_poissonMeasure`.
  * Subsubsection 4.2.2 Binomial (L2450–2503): `wassersteinDist_rpow_standardized_binomial`,
    `upperWassersteinDist_rpow_standardized_binomial`.
  * Subsubsection 4.2.3 Negative Binomial (L2504–2584):
    `wassersteinDist_rpow_standardized_negativeBinomialMeasure`,
    `upperWassersteinDist_rpow_standardized_negativeBinomialMeasure`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2606_06346

/-! ### 1. Standardized Discrete Sums and Piecewise-Constant Quantiles -/

section DiscreteStandardization

/-- Standardized lattice support point `(k - n * μ) / (σ * √n)` for `k : ℕ`. -/
def standardizedPoint (n : ℕ) (μ σ : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) - (n : ℝ) * μ) / (σ * √(n : ℝ))

/-- Definitional unfolding of `standardizedPoint`. -/
theorem standardizedPoint_def (n : ℕ) (μ σ : ℝ) (k : ℕ) :
    standardizedPoint n μ σ k = ((k : ℝ) - (n : ℝ) * μ) / (σ * √(n : ℝ)) := rfl

/-- Standardized partial sum `Z_n = (∑ i, X_i - n * μ) / (σ * √n)` of `n` nonnegative
integer-valued random variables. -/
def standardizedSum {Ω : Type*} (n : ℕ) (X : Fin n → Ω → ℕ) (μ σ : ℝ) (ω : Ω) : ℝ :=
  standardizedPoint n μ σ (∑ i : Fin n, X i ω)

/-- Definitional unfolding of `standardizedSum`. -/
theorem standardizedSum_def {Ω : Type*} (n : ℕ) (X : Fin n → Ω → ℕ) (μ σ : ℝ) (ω : Ω) :
    standardizedSum n X μ σ ω = standardizedPoint n μ σ (∑ i : Fin n, X i ω) := rfl

/-- Pushforward law of `standardizedPoint n μ σ` under a counting measure `ν : Measure ℕ`. -/
def standardizedLaw (n : ℕ) (μ σ : ℝ) (ν : Measure ℕ) : Measure ℝ :=
  ν.map (standardizedPoint n μ σ)

/-- Definitional unfolding of `standardizedLaw`. -/
theorem standardizedLaw_def (n : ℕ) (μ σ : ℝ) (ν : Measure ℕ) :
    standardizedLaw n μ σ ν = ν.map (standardizedPoint n μ σ) := rfl

/-- Integer-indexed cumulative distribution function `F_n(k) = ν.real (Iic k)` for `k ≥ 0` and
`F_n(k) = 0` for `k < 0` (implementing the convention `F_n(-1) = 0`). -/
def countCdf (ν : Measure ℕ) (k : ℤ) : ℝ :=
  if 0 ≤ k then ν.real (Set.Iic k.toNat) else 0

/-- At negative integers (`k < 0`), `countCdf ν k = 0`. -/
@[simp]
theorem countCdf_of_neg (ν : Measure ℕ) {k : ℤ} (hk : k < 0) : countCdf ν k = 0 :=
  ite_eq_right (not_le.mpr hk)

/-- At `k = -1`, `countCdf ν (-1) = 0`. -/
theorem countCdf_neg_one (ν : Measure ℕ) : countCdf ν (-1) = 0 :=
  countCdf_of_neg ν (by norm_num)

/-- At natural numbers `(k : ℕ)`, `countCdf ν k = ν.real (Iic k)`. -/
@[simp]
theorem countCdf_natCast (ν : Measure ℕ) (k : ℕ) :
    countCdf ν (k : ℤ) = ν.real (Set.Iic k) := by
  simp [countCdf]

private lemma countCdf_eq_sum_range_singleton (ν : Measure ℕ) [IsFiniteMeasure ν] (k : ℕ) :
    countCdf ν (k : ℤ) = ∑ j ∈ Finset.range (k + 1), ν.real {j} := by
  rw [countCdf_natCast]
  have hIic : Set.Iic k = ⋃ j ∈ Finset.range (k + 1), ({j} : Set ℕ) := by
    ext j; simp
  rw [hIic, measureReal_biUnion_finset
    (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
    (fun _ _ ↦ measurableSet_singleton _)]

/-- Successive differences of `countCdf` recover the singleton probabilities `ν.real {k}`. -/
theorem countCdf_sub_pred (ν : Measure ℕ) [IsFiniteMeasure ν] (k : ℕ) :
    countCdf ν (k : ℤ) - countCdf ν ((k : ℤ) - 1) = ν.real {k} := by
  cases k with
  | zero =>
    have hIic : Set.Iic (0 : ℕ) = {0} := by ext j; simp
    rw [countCdf_natCast, Nat.cast_zero, zero_sub, countCdf_neg_one, sub_zero, hIic]
  | succ k =>
    have h1 : ((Nat.succ k : ℤ) - 1) = (k : ℤ) := by omega
    have hIic : Set.Iic (k + 1) = Set.Iic k ∪ {k + 1} := by
      ext j; simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff]; omega
    rw [h1, countCdf_natCast, countCdf_natCast, hIic,
      measureReal_union (Set.disjoint_singleton_right.mpr (by simp)) (measurableSet_singleton _)]
    ring

/-- Monotonicity of `countCdf ν` in `k : ℤ`. -/
theorem monotone_countCdf (ν : Measure ℕ) [IsFiniteMeasure ν] : Monotone (countCdf ν) := by
  intro a b hab
  by_cases ha : 0 ≤ a
  · have hb : 0 ≤ b := ha.trans hab
    rw [countCdf, ite_eq_left ha, countCdf, ite_eq_left hb]
    exact measureReal_mono (Set.Iic_subset_Iic.mpr (Int.toNat_le_toNat hab))
  · rw [countCdf, ite_eq_right ha]
    by_cases hb : 0 ≤ b
    · rw [countCdf, ite_eq_left hb]; exact measureReal_nonneg
    · rw [countCdf, ite_eq_right hb]

/-- `countCdf ν k` lies in `[0, 1]` for every probability measure `ν : Measure ℕ`. -/
theorem countCdf_mem_Icc (ν : Measure ℕ) [IsProbabilityMeasure ν] (k : ℤ) :
    countCdf ν k ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · by_cases hk : 0 ≤ k
    · rw [countCdf, ite_eq_left hk]; exact measureReal_nonneg
    · rw [countCdf, ite_eq_right hk]
  · by_cases hk : 0 ≤ k
    · rw [countCdf, ite_eq_left hk]
      calc ν.real (Set.Iic k.toNat) ≤ ν.real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := by simp
    · rw [countCdf, ite_eq_right hk]; exact zero_le_one

/-- `countCdf ν (k : ℕ)` converges to `1` as `k → ∞` for any probability measure `ν`. -/
theorem tendsto_countCdf_atTop (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    Tendsto (fun k : ℕ ↦ countCdf ν (k : ℤ)) atTop (𝓝 1) := by
  simp_rw [countCdf_natCast, Measure.real]
  have h1 : (1 : ℝ) = (1 : ℝ≥0∞).toReal := by simp
  rw [h1]
  refine (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ?_
  have huniv : ν Set.univ = 1 := measure_univ
  simpa only [huniv] using (tendsto_measure_Iic_atTop (μ := ν))

/-- Strict monotonicity of `standardizedPoint n μ σ` when `0 < n` and `0 < σ`. -/
theorem strictMono_standardizedPoint {n : ℕ} (hn : 0 < n) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    StrictMono (standardizedPoint n μ σ) := by
  intro j k hjk
  have hden : 0 < σ * √(n : ℝ) := mul_pos hσ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  rw [standardizedPoint_def, standardizedPoint_def]
  exact div_lt_div_of_pos_right (sub_lt_sub_right (Nat.cast_lt.mpr hjk) _) hden

/-- Measurability of `standardizedPoint n μ σ`. -/
theorem measurable_standardizedPoint (n : ℕ) (μ σ : ℝ) : Measurable (standardizedPoint n μ σ) :=
  Measurable.of_discrete

/-- `standardizedLaw n μ σ ν` is a probability measure whenever `ν` is. -/
instance isProbabilityMeasure_standardizedLaw (n : ℕ) (μ σ : ℝ) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (standardizedLaw n μ σ ν) := by
  rw [standardizedLaw_def]
  infer_instance

/-- If `S_n = ∑ i, X i` has law `ν`, then `standardizedSum n X μ σ` has law
`standardizedLaw n μ σ ν`. -/
theorem hasLaw_standardizedSum_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℕ} {ν : Measure ℕ}
    (hS : HasLaw (fun ω ↦ ∑ i : Fin n, X i ω) ν P) (μ σ : ℝ) :
    HasLaw (standardizedSum n X μ σ) (standardizedLaw n μ σ ν) P :=
  ⟨(measurable_standardizedPoint n μ σ).aemeasurable.comp_aemeasurable hS.aemeasurable, by
    have hcomp : standardizedSum n X μ σ =
        standardizedPoint n μ σ ∘ fun ω ↦ ∑ i : Fin n, X i ω := rfl
    rw [hcomp,
      ← AEMeasurable.map_map_of_aemeasurable (measurable_standardizedPoint n μ σ).aemeasurable
        hS.aemeasurable, hS.map_eq, standardizedLaw_def]⟩

/-- When `ν` has mean `n * μ` and variance `n * σ²` (`0 < n`, `0 < σ`), `standardizedLaw n μ σ ν`
is `L²`-integrable with mean `0` and variance `1`. -/
theorem memLp_mean_variance_standardizedLaw {n : ℕ} (hn : 0 < n) {μ σ : ℝ} (hσ : 0 < σ)
    {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hmem : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν)
    (hmean : ∫ k : ℕ, (k : ℝ) ∂ν = (n : ℝ) * μ)
    (hvar : variance (fun k : ℕ ↦ (k : ℝ)) ν = (n : ℝ) * σ ^ 2) :
    MemLp id 2 (standardizedLaw n μ σ ν) ∧
    (∫ x : ℝ, x ∂standardizedLaw n μ σ ν) = 0 ∧
    variance id (standardizedLaw n μ σ ν) = 1 := by
  have hfun : standardizedPoint n μ σ =
      fun k : ℕ ↦ (σ * √(n : ℝ))⁻¹ * ((k : ℝ) - (n : ℝ) * μ) := by
    funext k; rw [standardizedPoint_def, div_eq_inv_mul]
  have hmem_pt : MemLp (standardizedPoint n μ σ) 2 ν := by
    rw [hfun]
    exact (hmem.sub (memLp_const ((n : ℝ) * μ))).const_mul (σ * √(n : ℝ))⁻¹
  have hmem_law : MemLp id 2 (standardizedLaw n μ σ ν) :=
    (memLp_map_measure_iff aestronglyMeasurable_id
      (measurable_standardizedPoint n μ σ).aemeasurable).mpr hmem_pt
  have hmean_law : (∫ x : ℝ, x ∂standardizedLaw n μ σ ν) = 0 := by
    rw [standardizedLaw_def,
      integral_map (f := fun x : ℝ ↦ x) (measurable_standardizedPoint n μ σ).aemeasurable
        aestronglyMeasurable_id]
    change ∫ k : ℕ, standardizedPoint n μ σ k ∂ν = 0
    rw [hfun, integral_const_mul,
      integral_sub (hmem.integrable one_le_two) (integrable_const _), hmean]
    simp
  have hvar_law : variance id (standardizedLaw n μ σ ν) = 1 := by
    rw [standardizedLaw_def,
      variance_map aemeasurable_id (measurable_standardizedPoint n μ σ).aemeasurable,
      Function.comp_def, hfun]
    change variance (fun k : ℕ ↦ (σ * √(n : ℝ))⁻¹ * ((k : ℝ) - (n : ℝ) * μ)) ν = 1
    rw [variance_const_mul, variance_sub_const hmem.aestronglyMeasurable, hvar, inv_pow, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
    field_simp [hσ.ne', (Nat.cast_ne_zero.mpr hn.ne')]
  exact ⟨hmem_law, hmean_law, hvar_law⟩

/-- Cumulative distribution function of `standardizedLaw n μ σ ν` evaluated at
`standardizedPoint n μ σ k` equals `countCdf ν k`. -/
theorem cdf_standardizedLaw_standardizedPoint {n : ℕ} (hn : 0 < n) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (k : ℕ) :
    cdf (standardizedLaw n μ σ ν) (standardizedPoint n μ σ k) = countCdf ν (k : ℤ) := by
  have hmono := strictMono_standardizedPoint hn μ hσ
  rw [cdf_eq_real, standardizedLaw_def,
    Measure.real, Measure.map_apply (measurable_standardizedPoint n μ σ) measurableSet_Iic,
    countCdf_natCast, Measure.real]
  congr 2
  ext j
  simp [hmono.le_iff_le]

/-- **Piecewise-constant quantile formula for standardized counting laws (L2305–2312)**:
for `0 < n`, `0 < σ`, and `u ∈ (F_n(k - 1), F_n(k)]`,
`F_{Z_n}^{-1}(u) = (k - n μ) / (σ √n)`. -/
theorem quantile_standardizedLaw_eq_of_mem_Ioc {n : ℕ} (hn : 0 < n) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (k : ℕ) {u : ℝ}
    (hu : u ∈ Set.Ioc (countCdf ν ((k : ℤ) - 1)) (countCdf ν (k : ℤ))) :
    (standardizedLaw n μ σ ν).quantile u = standardizedPoint n μ σ k := by
  have hmono := strictMono_standardizedPoint hn μ hσ
  have hset : {x : ℝ | u ≤ cdf (standardizedLaw n μ σ ν) x} =
      Set.Ici (standardizedPoint n μ σ k) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · intro hux
      by_contra hlt
      push Not at hlt
      have hsub : standardizedPoint n μ σ ⁻¹' Set.Iic x ⊆
          {j : ℕ | (j : ℤ) ≤ (k : ℤ) - 1} := by
        intro j hj
        simp only [Set.mem_preimage, Set.mem_Iic] at hj
        have hjk : j < k := hmono.lt_iff_lt.mp (hj.trans_lt hlt)
        simp only [Set.mem_ofPred_eq]
        omega
      have hcdf_le : cdf (standardizedLaw n μ σ ν) x ≤ countCdf ν ((k : ℤ) - 1) := by
        rw [cdf_eq_real, standardizedLaw_def, Measure.real,
          Measure.map_apply (measurable_standardizedPoint n μ σ) measurableSet_Iic]
        cases k with
        | zero =>
          have hemp : standardizedPoint n μ σ ⁻¹' Set.Iic x = ∅ := by
            ext j; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
            exact not_le.mpr (hlt.trans_le (hmono.monotone (Nat.zero_le j)))
          rw [hemp, measure_empty, ENNReal.toReal_zero, Nat.cast_zero, zero_sub, countCdf_neg_one]
        | succ k =>
          have h1 : ((Nat.succ k : ℤ) - 1) = (k : ℤ) := by omega
          rw [h1, countCdf_natCast, Measure.real]
          refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun j hj ↦ ?_)
          have hj' := hsub hj
          simp only [Set.mem_ofPred_eq] at hj'
          simp only [Set.mem_Iic]
          omega
      exact (hcdf_le.trans_lt hu.1).not_ge hux
    · intro hxk
      calc u ≤ countCdf ν (k : ℤ) := hu.2
        _ = cdf (standardizedLaw n μ σ ν) (standardizedPoint n μ σ k) :=
          (cdf_standardizedLaw_standardizedPoint hn μ hσ ν k).symm
        _ ≤ cdf (standardizedLaw n μ σ ν) x :=
          monotone_cdf (standardizedLaw n μ σ ν) hxk
  rw [Measure.quantile_def, hset, csInf_Ici]

end DiscreteStandardization

/-! ### 2. Series Representations `\eqref{W-discrete}` and `\eqref{Wbar-discrete}` -/

section DiscreteWassersteinSeries

private lemma pairwiseDisjoint_Ioc_countCdf (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    Pairwise (Disjoint on fun k : ℕ ↦ Set.Ioc (countCdf ν ((k : ℤ) - 1)) (countCdf ν (k : ℤ))) := by
  intro j k hjk
  wlog hlt : j < k generalizing j k
  · exact (this hjk.symm (lt_of_le_of_ne (not_lt.mp hlt) hjk.symm)).symm
  rw [Function.onFun, Set.disjoint_left]
  intro u huj huk
  have hle : countCdf ν (j : ℤ) ≤ countCdf ν ((k : ℤ) - 1) :=
    monotone_countCdf ν (by omega)
  exact (huj.2.trans hle).not_gt huk.1

private lemma Ioo_subset_iUnion_Ioc_countCdf (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    Set.Ioo (0 : ℝ) 1 ⊆ ⋃ k : ℕ, Set.Ioc (countCdf ν ((k : ℤ) - 1)) (countCdf ν (k : ℤ)) := by
  classical
  intro u ⟨hu0, hu1⟩
  have hex : ∃ k : ℕ, u ≤ countCdf ν (k : ℤ) :=
    ((tendsto_countCdf_atTop ν).eventually (eventually_ge_nhds hu1)).exists
  let k := Nat.find hex
  have hk_ge : u ≤ countCdf ν (k : ℤ) := Nat.find_spec hex
  have hk_lt : countCdf ν ((k : ℤ) - 1) < u := by
    cases hk0 : k with
    | zero =>
      rw [Nat.cast_zero, zero_sub, countCdf_neg_one]; exact hu0
    | succ m =>
      have h1 : ((Nat.succ m : ℤ) - 1) = (m : ℤ) := by omega
      rw [h1]
      exact not_le.mp (Nat.find_min hex (by omega : m < k))
  exact Set.mem_iUnion.mpr ⟨k, hk_lt, hk_ge⟩

private lemma iUnion_Ioc_countCdf_subset_Ioc (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    (⋃ k : ℕ, Set.Ioc (countCdf ν ((k : ℤ) - 1)) (countCdf ν (k : ℤ))) ⊆ Set.Ioc (0 : ℝ) 1 := by
  intro u hu
  rcases Set.mem_iUnion.mp hu with ⟨k, hlo, hhi⟩
  exact ⟨lt_of_le_of_lt (countCdf_mem_Icc ν ((k : ℤ) - 1)).1 hlo,
    hhi.trans (countCdf_mem_Icc ν (k : ℤ)).2⟩

private lemma hasSum_intervalIntegral_countCdf {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioo 0 1) volume) :
    HasSum
      (fun k : ℕ ↦ ∫ u in countCdf ν ((k : ℤ) - 1)..countCdf ν (k : ℤ), f u)
      (∫ u in (0 : ℝ)..1, f u) := by
  let S : ℕ → Set ℝ := fun k ↦ Set.Ioc (countCdf ν ((k : ℤ) - 1)) (countCdf ν (k : ℤ))
  have hIoc : IntegrableOn f (Set.Ioc 0 1) volume := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]; exact hf
  have hU_int : IntegrableOn f (⋃ k : ℕ, S k) volume :=
    hIoc.mono_set (iUnion_Ioc_countCdf_subset_Ioc ν)
  have hsum := hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioc)
    (pairwiseDisjoint_Ioc_countCdf ν) hU_int
  have hU_eq : (∫ u in (⋃ k : ℕ, S k), f u) = ∫ u in (0 : ℝ)..1, f u := by
    have hae : (⋃ k : ℕ, S k) =ᵐ[volume] Set.Ioo (0 : ℝ) 1 := by
      rw [Filter.eventuallyEqSet_iff, ae_iff]
      have hdiff : {u : ℝ | ¬ (u ∈ ⋃ k : ℕ, S k ↔ u ∈ Set.Ioo (0 : ℝ) 1)} ⊆ {(1 : ℝ)} := by
        intro u hu
        simp only [Set.mem_ofPred_eq] at hu
        by_cases hU : u ∈ ⋃ k : ℕ, S k
        · have hxIoc := iUnion_Ioc_countCdf_subset_Ioc ν hU
          have hnot : u ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ hu ⟨fun _ ↦ h, fun _ ↦ hU⟩
          simp only [Set.mem_Ioc, Set.mem_Ioo, not_and_or, not_lt] at hxIoc hnot
          rcases hnot with h0 | h1
          · exact absurd hxIoc.1 h0.not_gt
          · exact Set.mem_singleton_iff.mpr (le_antisymm hxIoc.2 h1)
        · exfalso
          apply hu
          exact ⟨fun h ↦ absurd h hU,
            fun h ↦ absurd (Ioo_subset_iUnion_Ioc_countCdf ν h) hU⟩
      exact measure_mono_null hdiff (measure_singleton 1)
    rw [setIntegral_congr_set hae, ← integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le zero_le_one]
  rw [hU_eq] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  have hle : countCdf ν ((k : ℤ) - 1) ≤ countCdf ν (k : ℤ) :=
    monotone_countCdf ν (by omega)
  rw [intervalIntegral.integral_of_le hle]

private lemma ioc_ae_eq_ioo_real (a b : ℝ) :
    (Set.Ioc a b : Set ℝ) =ᵐ[volume] Set.Ioo a b := by
  rw [Filter.eventuallyEqSet_iff, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton b)
  simp only [Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Ioo] at hx
  by_cases hlt : a < x
  · by_cases hle : x ≤ b
    · by_cases hltb : x < b
      · exact absurd ⟨fun _ ↦ ⟨hlt, hltb⟩, fun _ ↦ ⟨hlt, hle⟩⟩ hx
      · exact Set.mem_singleton_iff.mpr (le_antisymm hle (not_lt.mp hltb))
    · exact absurd ⟨fun h ↦ absurd h.2 hle, fun h ↦ absurd h.2.le hle⟩ hx
  · exact absurd ⟨fun h ↦ absurd h.1 hlt, fun h ↦ absurd h.1 hlt⟩ hx

/-- **Series representation `\eqref{W-discrete}` (L2316–2325)** as `HasSum`:
for `1 ≤ r`, `0 < n`, `0 < σ`, and `MemLp (standardizedPoint n μ σ) (ENNReal.ofReal r) ν`,
`W_r^r(F_{Z_n}, Φ) = ∑' k, ∫ u in F_n(k - 1)..F_n(k), |(k - n μ)/(σ √n) - Φ⁻¹(u)|^r`. -/
theorem hasSum_wassersteinDist_rpow_standardizedLaw {r : ℝ} (hr : 1 ≤ r)
    {n : ℕ} (hn : 0 < n) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hν : MemLp (standardizedPoint n μ σ) (ENNReal.ofReal r) ν) :
    HasSum
      (fun k : ℕ ↦
        ∫ u in countCdf ν ((k : ℤ) - 1)..countCdf ν (k : ℤ),
          |standardizedPoint n μ σ k - (gaussianReal 0 1).quantile u| ^ r)
      (wassersteinDist r (standardizedLaw n μ σ ν) (gaussianReal 0 1) ^ r) := by
  have hr0 : 0 < r := by linarith
  have hρ : MemLp id (ENNReal.ofReal r) (standardizedLaw n μ σ ν) :=
    (memLp_map_measure_iff aestronglyMeasurable_id
      (measurable_standardizedPoint n μ σ).aemeasurable).mpr hν
  have hΦ : MemLp id (ENNReal.ofReal r) (gaussianReal 0 1) := by
    convert memLp_id_gaussianReal ⟨r, hr0.le⟩
    exact ENNReal.ofReal_eq_coe_nnreal hr0.le
  have hW := wassersteinDist_rpow_eq_quantile_sub hr hρ hΦ
  have hqρ : MemLp (standardizedLaw n μ σ ν).quantile (ENNReal.ofReal r) unitUniformMeasure :=
    unitUniformMeasure_eq_Ioo ▸
      hρ.comp_measurePreserving (Measure.measurePreserving_quantile _)
  have hqΦ : MemLp (gaussianReal 0 1).quantile (ENNReal.ofReal r) unitUniformMeasure :=
    unitUniformMeasure_eq_Ioo ▸
      hΦ.comp_measurePreserving (Measure.measurePreserving_quantile _)
  have hint : IntegrableOn
      (fun u ↦ |(standardizedLaw n μ σ ν).quantile u - (gaussianReal 0 1).quantile u| ^ r)
      (Set.Ioo 0 1) volume := by
    rw [IntegrableOn, ← unitUniformMeasure_eq_Ioo]
    have hint_lp := (hqρ.sub hqΦ).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr0).ne'
      ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hr0.le] at hint_lp
  rw [hW]
  refine (hasSum_intervalIntegral_countCdf (ν := ν) hint).congr_fun fun k ↦ ?_
  have hle : countCdf ν ((k : ℤ) - 1) ≤ countCdf ν (k : ℤ) :=
    monotone_countCdf ν (by omega)
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  rw [quantile_standardizedLaw_eq_of_mem_Ioc hn μ hσ ν k hu]

/-- **`tsum` form of `\eqref{W-discrete}` (L2316–2325)**. -/
theorem wassersteinDist_rpow_standardizedLaw_eq_tsum {r : ℝ} (hr : 1 ≤ r)
    {n : ℕ} (hn : 0 < n) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hν : MemLp (standardizedPoint n μ σ) (ENNReal.ofReal r) ν) :
    wassersteinDist r (standardizedLaw n μ σ ν) (gaussianReal 0 1) ^ r =
      ∑' k : ℕ,
        ∫ u in countCdf ν ((k : ℤ) - 1)..countCdf ν (k : ℤ),
          |standardizedPoint n μ σ k - (gaussianReal 0 1).quantile u| ^ r :=
  (hasSum_wassersteinDist_rpow_standardizedLaw hr hn μ hσ hν).tsum_eq.symm

/-- **Unreflected series representation `\eqref{Wbar-discrete}` (L2327–2336)** in terms of
`Φ⁻¹(1 - u)`. -/
theorem hasSum_upperWassersteinDist_rpow_standardizedLaw_one_sub {r : ℝ} (hr : 1 ≤ r)
    {n : ℕ} (hn : 0 < n) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hν : MemLp (standardizedPoint n μ σ) (ENNReal.ofReal r) ν) :
    HasSum
      (fun k : ℕ ↦
        ∫ u in countCdf ν ((k : ℤ) - 1)..countCdf ν (k : ℤ),
          |standardizedPoint n μ σ k - (gaussianReal 0 1).quantile (1 - u)| ^ r)
      (upperWassersteinDist r (standardizedLaw n μ σ ν) (gaussianReal 0 1) ^ r) := by
  have hr0 : 0 < r := by linarith
  have hρ : MemLp id (ENNReal.ofReal r) (standardizedLaw n μ σ ν) :=
    (memLp_map_measure_iff aestronglyMeasurable_id
      (measurable_standardizedPoint n μ σ).aemeasurable).mpr hν
  have hΦ : MemLp id (ENNReal.ofReal r) (gaussianReal 0 1) := by
    convert memLp_id_gaussianReal ⟨r, hr0.le⟩
    exact ENNReal.ofReal_eq_coe_nnreal hr0.le
  have hU := upperWassersteinDist_rpow_eq_intervalIntegral_quantile_sub_one_sub hr hρ hΦ
  have hqρ : MemLp (standardizedLaw n μ σ ν).quantile (ENNReal.ofReal r) unitUniformMeasure :=
    unitUniformMeasure_eq_Ioo ▸
      hρ.comp_measurePreserving (Measure.measurePreserving_quantile _)
  have hqΦ_rev : MemLp (fun u ↦ (gaussianReal 0 1).quantile (1 - u))
      (ENNReal.ofReal r) unitUniformMeasure :=
    (unitUniformMeasure_eq_Ioo ▸
      hΦ.comp_measurePreserving (Measure.measurePreserving_quantile _)).comp_measurePreserving
      measurePreserving_one_sub_unitUniformMeasure
  have hint : IntegrableOn
      (fun u ↦
        |(standardizedLaw n μ σ ν).quantile u - (gaussianReal 0 1).quantile (1 - u)| ^ r)
      (Set.Ioo 0 1) volume := by
    rw [IntegrableOn, ← unitUniformMeasure_eq_Ioo]
    have hint_lp := (hqρ.sub hqΦ_rev).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr0).ne'
      ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hr0.le] at hint_lp
  rw [hU]
  refine (hasSum_intervalIntegral_countCdf (ν := ν) hint).congr_fun fun k ↦ ?_
  have hle : countCdf ν ((k : ℤ) - 1) ≤ countCdf ν (k : ℤ) :=
    monotone_countCdf ν (by omega)
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  rw [quantile_standardizedLaw_eq_of_mem_Ioc hn μ hσ ν k hu]

/-- **Reflected series representation for `W̄_r^r(F_{Z_n}, Φ)` (L2339–2354)**: using
`Φ⁻¹(1 - u) = -Φ⁻¹(u)`, the integrand becomes `|(k - n μ)/(σ √n) + Φ⁻¹(u)|^r`. -/
theorem hasSum_upperWassersteinDist_rpow_standardizedLaw {r : ℝ} (hr : 1 ≤ r)
    {n : ℕ} (hn : 0 < n) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hν : MemLp (standardizedPoint n μ σ) (ENNReal.ofReal r) ν) :
    HasSum
      (fun k : ℕ ↦
        ∫ u in countCdf ν ((k : ℤ) - 1)..countCdf ν (k : ℤ),
          |standardizedPoint n μ σ k + (gaussianReal 0 1).quantile u| ^ r)
      (upperWassersteinDist r (standardizedLaw n μ σ ν) (gaussianReal 0 1) ^ r) := by
  refine (hasSum_upperWassersteinDist_rpow_standardizedLaw_one_sub hr hn μ hσ hν).congr_fun
    fun k ↦ ?_
  have hle : countCdf ν ((k : ℤ) - 1) ≤ countCdf ν (k : ℤ) :=
    monotone_countCdf ν (by omega)
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
  have hae := ioc_ae_eq_ioo_real (countCdf ν ((k : ℤ) - 1)) (countCdf ν (k : ℤ))
  rw [setIntegral_congr_set hae, setIntegral_congr_set hae]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hu01 : u ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_lt (countCdf_mem_Icc ν ((k : ℤ) - 1)).1 hu.1,
      lt_of_lt_of_le hu.2 (countCdf_mem_Icc ν (k : ℤ)).2⟩
  rw [ProbabilityTheory.quantile_gaussianReal_zero_one_one_sub hu01, sub_neg_eq_add]

/-- **`tsum` form of the reflected series representation for `W̄_r^r(F_{Z_n}, Φ)`
(L2345–2354)**. -/
theorem upperWassersteinDist_rpow_standardizedLaw_eq_tsum {r : ℝ} (hr : 1 ≤ r)
    {n : ℕ} (hn : 0 < n) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hν : MemLp (standardizedPoint n μ σ) (ENNReal.ofReal r) ν) :
    upperWassersteinDist r (standardizedLaw n μ σ ν) (gaussianReal 0 1) ^ r =
      ∑' k : ℕ,
        ∫ u in countCdf ν ((k : ℤ) - 1)..countCdf ν (k : ℤ),
          |standardizedPoint n μ σ k + (gaussianReal 0 1).quantile u| ^ r :=
  (hasSum_upperWassersteinDist_rpow_standardizedLaw hr hn μ hσ hν).tsum_eq.symm

end DiscreteWassersteinSeries

/-! ### 3. Quantile Correlation Coefficient `\gamma_2` (Remark `\label{rem-pre}`, L2356–2377) -/

section QuantileCorrelation

/-- **Quantile correlation coefficient `γ₂(ρ, η) = ∫₀¹ F_ρ⁻¹(u) F_η⁻¹(u) du`**
(Remark `\label{rem-pre}`, L2359–2363). -/
def quantileCorrelation (ρ η : Measure ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, ρ.quantile u * η.quantile u

/-- Definitional unfolding of `quantileCorrelation`. -/
theorem quantileCorrelation_def (ρ η : Measure ℝ) :
    quantileCorrelation ρ η = ∫ u in (0 : ℝ)..1, ρ.quantile u * η.quantile u := rfl

private lemma gaussianReal_two_sq_identities (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hρ : MemLp id 2 ρ) (hmean : ∫ x : ℝ, x ∂ρ = 0) :
    wassersteinDist 2 ρ (gaussianReal 0 1) ^ (2 : ℝ) =
      variance id ρ + 1 - 2 * quantileCorrelation ρ (gaussianReal 0 1) ∧
    upperWassersteinDist 2 ρ (gaussianReal 0 1) ^ (2 : ℝ) =
      variance id ρ + 1 + 2 * quantileCorrelation ρ (gaussianReal 0 1) := by
  let η : Measure ℝ := gaussianReal 0 1
  have hη : MemLp id 2 η := memLp_id_gaussianReal 2
  have hρ_r : MemLp id (ENNReal.ofReal 2) ρ := by simpa only [ENNReal.ofReal_ofNat] using hρ
  have hη_r : MemLp id (ENNReal.ofReal 2) η := by simpa only [ENNReal.ofReal_ofNat] using hη
  have hqρ : MemLp ρ.quantile 2 unitUniformMeasure :=
    unitUniformMeasure_eq_Ioo ▸ hρ.comp_measurePreserving (Measure.measurePreserving_quantile ρ)
  have hqη : MemLp η.quantile 2 unitUniformMeasure :=
    unitUniformMeasure_eq_Ioo ▸ hη.comp_measurePreserving (Measure.measurePreserving_quantile η)
  have hint_prod : Integrable (fun u ↦ ρ.quantile u * η.quantile u) unitUniformMeasure :=
    hqρ.integrable_mul hqη
  have hρ_sq : ∫ u in (0 : ℝ)..1, ρ.quantile u ^ 2 = variance id ρ := by
    rw [← integral_unitUniformMeasure, unitUniformMeasure_eq_Ioo,
      ← integral_map (Measure.measurable_quantile ρ).aemeasurable
        (continuous_pow 2).aestronglyMeasurable,
      Measure.map_quantile_volume_Ioo, variance_eq_sub hρ]
    simp only [Pi.pow_apply, id_eq, hmean]; norm_num
  have hη_sq : ∫ u in (0 : ℝ)..1, η.quantile u ^ 2 = 1 := by
    rw [← integral_unitUniformMeasure, unitUniformMeasure_eq_Ioo,
      ← integral_map (Measure.measurable_quantile η).aemeasurable
        (continuous_pow 2).aestronglyMeasurable, Measure.map_quantile_volume_Ioo]
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hW_expand :
      (∫ u in (0 : ℝ)..1, |ρ.quantile u - η.quantile u| ^ (2 : ℝ)) =
        variance id ρ + 1 - 2 * quantileCorrelation ρ η := by
    rw [quantileCorrelation_def, ← integral_unitUniformMeasure]
    have hsub : (fun u : ℝ ↦ |ρ.quantile u - η.quantile u| ^ (2 : ℝ)) =
        fun u ↦ (ρ.quantile u ^ 2 + η.quantile u ^ 2) - 2 * (ρ.quantile u * η.quantile u) :=
      funext fun u ↦ by rw [Real.rpow_two, sq_abs]; ring
    rw [hsub, integral_sub (f := fun u ↦ ρ.quantile u ^ 2 + η.quantile u ^ 2)
        (g := fun u ↦ 2 * (ρ.quantile u * η.quantile u))
        (hqρ.integrable_sq.add hqη.integrable_sq) (hint_prod.const_mul 2),
      integral_add (f := fun u ↦ ρ.quantile u ^ 2) (g := fun u ↦ η.quantile u ^ 2)
        hqρ.integrable_sq hqη.integrable_sq, integral_const_mul,
      integral_unitUniformMeasure, integral_unitUniformMeasure, integral_unitUniformMeasure,
      hρ_sq, hη_sq]
  have hU_expand :
      (∫ u in (0 : ℝ)..1, |ρ.quantile u - η.quantile (1 - u)| ^ (2 : ℝ)) =
        variance id ρ + 1 + 2 * quantileCorrelation ρ η := by
    rw [quantileCorrelation_def, ← integral_unitUniformMeasure]
    have hae : (fun u : ℝ ↦ |ρ.quantile u - η.quantile (1 - u)| ^ (2 : ℝ)) =ᵐ[unitUniformMeasure]
        fun u ↦ (ρ.quantile u ^ 2 + η.quantile u ^ 2) + 2 * (ρ.quantile u * η.quantile u) := by
      filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u hu
      rw [ProbabilityTheory.quantile_gaussianReal_zero_one_one_sub hu, Real.rpow_two, sq_abs]
      ring
    rw [integral_congr_ae hae, integral_add (f := fun u ↦ ρ.quantile u ^ 2 + η.quantile u ^ 2)
        (g := fun u ↦ 2 * (ρ.quantile u * η.quantile u))
        (hqρ.integrable_sq.add hqη.integrable_sq) (hint_prod.const_mul 2),
      integral_add (f := fun u ↦ ρ.quantile u ^ 2) (g := fun u ↦ η.quantile u ^ 2)
        hqρ.integrable_sq hqη.integrable_sq, integral_const_mul,
      integral_unitUniformMeasure, integral_unitUniformMeasure, integral_unitUniformMeasure,
      hρ_sq, hη_sq]
  have hW_eq := wassersteinDist_rpow_eq_quantile_sub one_le_two hρ_r hη_r
  have hU_eq := upperWassersteinDist_rpow_eq_intervalIntegral_quantile_sub_one_sub
    one_le_two hρ_r hη_r
  exact ⟨hW_eq.trans hW_expand, hU_eq.trans hU_expand⟩

/-- **Remark `\label{rem-pre}` (L2364–2375)**: for any standardized counting law `Z_n` with mean `0`
and unit variance (`∫ k, k ∂ν = n μ` and `Var(k; ν) = n σ²` with `0 < n`, `0 < σ`),
`W₂²(F_{Z_n}, Φ) = 2 [1 - γ₂(F_{Z_n}, Φ)]` and `W̄₂²(F_{Z_n}, Φ) = 2 [1 + γ₂(F_{Z_n}, Φ)]`. -/
theorem wassersteinDist_two_sq_standardizedLaw_of_unit_var {n : ℕ} (hn : 0 < n) {μ σ : ℝ}
    (hσ : 0 < σ) {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hmem : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν)
    (hmean : ∫ k : ℕ, (k : ℝ) ∂ν = (n : ℝ) * μ)
    (hvar : variance (fun k : ℕ ↦ (k : ℝ)) ν = (n : ℝ) * σ ^ 2) :
    wassersteinDist 2 (standardizedLaw n μ σ ν) (gaussianReal 0 1) ^ 2 =
      2 * (1 - quantileCorrelation (standardizedLaw n μ σ ν) (gaussianReal 0 1)) ∧
    upperWassersteinDist 2 (standardizedLaw n μ σ ν) (gaussianReal 0 1) ^ 2 =
      2 * (1 + quantileCorrelation (standardizedLaw n μ σ ν) (gaussianReal 0 1)) := by
  obtain ⟨hmem_law, hmean_law, hvar_law⟩ :=
    memLp_mean_variance_standardizedLaw hn hσ hmem hmean hvar
  obtain ⟨hW, hU⟩ := gaussianReal_two_sq_identities (standardizedLaw n μ σ ν) hmem_law hmean_law
  rw [hvar_law] at hW hU
  simp only [Real.rpow_two] at hW hU
  exact ⟨by linarith, by linarith⟩

/-- **Normal-approximation equivalence in Remark `\label{rem-pre}` (L2376–2377)**:
when `Z_n` has mean `0` and unit variance for every `n ≥ 1`,
`W₂(F_{Z_n}, Φ) → 0` as `n → ∞` if and only if `γ₂(F_{Z_n}, Φ) → 1`. -/
theorem tendsto_wassersteinDist_two_iff_tendsto_quantileCorrelation
    {μ σ : ℝ} (hσ : 0 < σ) {ν : ℕ → Measure ℕ}
    (hprob : ∀ n : ℕ, 0 < n → IsProbabilityMeasure (ν n))
    (hmem : ∀ n : ℕ, 0 < n → MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (ν n))
    (hmean : ∀ n : ℕ, 0 < n → ∫ k : ℕ, (k : ℝ) ∂(ν n) = (n : ℝ) * μ)
    (hvar : ∀ n : ℕ, 0 < n → variance (fun k : ℕ ↦ (k : ℝ)) (ν n) = (n : ℝ) * σ ^ 2) :
    Tendsto
      (fun n : ℕ ↦ wassersteinDist 2 (standardizedLaw n μ σ (ν n)) (gaussianReal 0 1))
      atTop (𝓝 0) ↔
    Tendsto
      (fun n : ℕ ↦ quantileCorrelation (standardizedLaw n μ σ (ν n)) (gaussianReal 0 1))
      atTop (𝓝 1) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      wassersteinDist 2 (standardizedLaw n μ σ (ν n)) (gaussianReal 0 1) ^ 2 =
        2 * (1 - quantileCorrelation (standardizedLaw n μ σ (ν n)) (gaussianReal 0 1)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    let _ := hprob n hn
    exact (wassersteinDist_two_sq_standardizedLaw_of_unit_var hn hσ
      (hmem n hn) (hmean n hn) (hvar n hn)).1
  constructor
  · intro hW
    have hW2 : Tendsto
        (fun n : ℕ ↦ wassersteinDist 2 (standardizedLaw n μ σ (ν n)) (gaussianReal 0 1) ^ 2)
        atTop (𝓝 0) := by
      simpa using hW.pow 2
    have hdiff : Tendsto
        (fun n : ℕ ↦ 2 * (1 - quantileCorrelation (standardizedLaw n μ σ (ν n)) (gaussianReal 0 1)))
        atTop (𝓝 0) := hW2.congr' hev
    have hsub : Tendsto
        (fun n : ℕ ↦ 1 - quantileCorrelation (standardizedLaw n μ σ (ν n)) (gaussianReal 0 1))
        atTop (𝓝 0) := by
      simpa using hdiff.const_mul (1 / 2 : ℝ)
    have h1 : Tendsto
        (fun n : ℕ ↦
          (1 : ℝ) - (1 - quantileCorrelation (standardizedLaw n μ σ (ν n)) (gaussianReal 0 1)))
        atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hsub
    simpa using h1
  · intro hγ
    have hdiff : Tendsto
        (fun n : ℕ ↦ 2 * (1 - quantileCorrelation (standardizedLaw n μ σ (ν n)) (gaussianReal 0 1)))
        atTop (𝓝 0) := by
      have h0 : Tendsto
          (fun n : ℕ ↦ 1 - quantileCorrelation (standardizedLaw n μ σ (ν n)) (gaussianReal 0 1))
          atTop (𝓝 (1 - 1)) := tendsto_const_nhds.sub hγ
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul h0
    have hW2 : Tendsto
        (fun n : ℕ ↦ wassersteinDist 2 (standardizedLaw n μ σ (ν n)) (gaussianReal 0 1) ^ 2)
        atTop (𝓝 0) := hdiff.congr' (hev.mono fun _ h ↦ h.symm)
    have hsqrt : Tendsto
        (fun n : ℕ ↦
          √(wassersteinDist 2 (standardizedLaw n μ σ (ν n)) (gaussianReal 0 1) ^ 2))
        atTop (𝓝 √0) := (Real.continuous_sqrt.tendsto 0).comp hW2
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun n ↦ ?_
    exact Real.sqrt_sq (wassersteinDist_nonneg _ _ _)

end QuantileCorrelation

/-! ### 4. Subsubsection 4.2.1: Poisson Distribution (Lines 2389–2449) -/

section PoissonApproximation

/-- **Convolution closure for `n` independent `Poisson(r₀)` random variables (L2392–2399)**:
`S_n = ∑_{i=1}^n X_i ~ Poisson(n r₀)`. -/
theorem hasLaw_sum_poissonMeasure_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℕ} {r₀ : ℝ≥0} (hindep : iIndepFun X P)
    (hX : ∀ i : Fin n, HasLaw (X i) (poissonMeasure r₀) P) :
    HasLaw (fun ω ↦ ∑ i : Fin n, X i ω) (poissonMeasure ((n : ℝ≥0) * r₀)) P := by
  simpa [nsmul_eq_mul] using
    hindep.hasLaw_sum_poissonMeasure (s := Finset.univ) (fun i _ ↦ hX i)

/-- **Closed-form Poisson CDF `F_n(k)` (L2418–2423)**:
for `S_n ~ Poisson(r)` and `k : ℕ`, `F_n(k) = e^{-r} ∑_{j=0}^k r^j / j!`. -/
theorem countCdf_poissonMeasure (r : ℝ≥0) (k : ℕ) :
    countCdf (poissonMeasure r) (k : ℤ) =
      Real.exp (-(r : ℝ)) * ∑ j ∈ Finset.range (k + 1), (r : ℝ) ^ j / (j.factorial : ℝ) := by
  rw [countCdf_eq_sum_range_singleton]
  simp_rw [poissonMeasure_real_singleton]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Subsubsection 4.2.1 Poisson lower Wasserstein formula (L2426–2436)**:
for `0 < n`, `0 < λ`, `1 ≤ r`, and `Z_n = (S_n - n λ) / √(n λ)` with `S_n ~ Poisson(n λ)`,
`W_r^r(F_{Z_n}, Φ) = ∑'_{k=0}^∞ ∫_{F_n(k-1)}^{F_n(k)} |(k - n λ)/√(n λ) - Φ⁻¹(u)|^r du`. -/
theorem wassersteinDist_rpow_standardized_poissonMeasure {r : ℝ} (hr : 1 ≤ r)
    {n : ℕ} (hn : 0 < n) {lam : ℝ≥0} (hlam : 0 < lam) :
    wassersteinDist r
      (standardizedLaw n (lam : ℝ) √(lam : ℝ) (poissonMeasure ((n : ℝ≥0) * lam)))
      (gaussianReal 0 1) ^ r =
      ∑' k : ℕ,
        ∫ u in countCdf (poissonMeasure ((n : ℝ≥0) * lam)) ((k : ℤ) - 1)..
            countCdf (poissonMeasure ((n : ℝ≥0) * lam)) (k : ℤ),
          |((k : ℝ) - (n : ℝ) * (lam : ℝ)) / √((n : ℝ) * (lam : ℝ)) -
            (gaussianReal 0 1).quantile u| ^ r := by
  have hr0 : 0 < r := by linarith
  have hσ : 0 < √(lam : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hlam)
  have hmem_id : MemLp id (ENNReal.ofReal r)
      ((poissonMeasure ((n : ℝ≥0) * lam)).map (Nat.cast : ℕ → ℝ)) := by
    convert TauCeti.Probability.memLp_id_map_cast_poissonMeasure ((n : ℝ≥0) * lam) ⟨r, hr0.le⟩
    exact ENNReal.ofReal_eq_coe_nnreal hr0.le
  have hmem_nat : MemLp (fun k : ℕ ↦ (k : ℝ)) (ENNReal.ofReal r)
      (poissonMeasure ((n : ℝ≥0) * lam)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id Measurable.of_discrete.aemeasurable).mp hmem_id
  have hmem_pt : MemLp (standardizedPoint n (lam : ℝ) √(lam : ℝ)) (ENNReal.ofReal r)
      (poissonMeasure ((n : ℝ≥0) * lam)) := by
    have hfun : standardizedPoint n (lam : ℝ) √(lam : ℝ) =
        fun k : ℕ ↦ (√(lam : ℝ) * √(n : ℝ))⁻¹ * ((k : ℝ) - (n : ℝ) * (lam : ℝ)) := by
      funext k; rw [standardizedPoint_def, div_eq_inv_mul]
    rw [hfun]
    exact (hmem_nat.sub (memLp_const _)).const_mul _
  rw [wassersteinDist_rpow_standardizedLaw_eq_tsum hr hn (lam : ℝ) hσ hmem_pt]
  refine tsum_congr fun k ↦ ?_
  have hsq : √(lam : ℝ) * √(n : ℝ) = √((n : ℝ) * (lam : ℝ)) := by
    rw [mul_comm, ← Real.sqrt_mul (Nat.cast_nonneg n)]
  simp only [standardizedPoint_def, hsq]

/-- **Subsubsection 4.2.1 Poisson upper transportation formula (L2438–2448)**. -/
theorem upperWassersteinDist_rpow_standardized_poissonMeasure {r : ℝ} (hr : 1 ≤ r)
    {n : ℕ} (hn : 0 < n) {lam : ℝ≥0} (hlam : 0 < lam) :
    upperWassersteinDist r
      (standardizedLaw n (lam : ℝ) √(lam : ℝ) (poissonMeasure ((n : ℝ≥0) * lam)))
      (gaussianReal 0 1) ^ r =
      ∑' k : ℕ,
        ∫ u in countCdf (poissonMeasure ((n : ℝ≥0) * lam)) ((k : ℤ) - 1)..
            countCdf (poissonMeasure ((n : ℝ≥0) * lam)) (k : ℤ),
          |((k : ℝ) - (n : ℝ) * (lam : ℝ)) / √((n : ℝ) * (lam : ℝ)) +
            (gaussianReal 0 1).quantile u| ^ r := by
  have hr0 : 0 < r := by linarith
  have hσ : 0 < √(lam : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hlam)
  have hmem_id : MemLp id (ENNReal.ofReal r)
      ((poissonMeasure ((n : ℝ≥0) * lam)).map (Nat.cast : ℕ → ℝ)) := by
    convert TauCeti.Probability.memLp_id_map_cast_poissonMeasure ((n : ℝ≥0) * lam) ⟨r, hr0.le⟩
    exact ENNReal.ofReal_eq_coe_nnreal hr0.le
  have hmem_nat : MemLp (fun k : ℕ ↦ (k : ℝ)) (ENNReal.ofReal r)
      (poissonMeasure ((n : ℝ≥0) * lam)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id Measurable.of_discrete.aemeasurable).mp hmem_id
  have hmem_pt : MemLp (standardizedPoint n (lam : ℝ) √(lam : ℝ)) (ENNReal.ofReal r)
      (poissonMeasure ((n : ℝ≥0) * lam)) := by
    have hfun : standardizedPoint n (lam : ℝ) √(lam : ℝ) =
        fun k : ℕ ↦ (√(lam : ℝ) * √(n : ℝ))⁻¹ * ((k : ℝ) - (n : ℝ) * (lam : ℝ)) := by
      funext k; rw [standardizedPoint_def, div_eq_inv_mul]
    rw [hfun]
    exact (hmem_nat.sub (memLp_const _)).const_mul _
  rw [upperWassersteinDist_rpow_standardizedLaw_eq_tsum hr hn (lam : ℝ) hσ hmem_pt]
  refine tsum_congr fun k ↦ ?_
  have hsq : √(lam : ℝ) * √(n : ℝ) = √((n : ℝ) * (lam : ℝ)) := by
    rw [mul_comm, ← Real.sqrt_mul (Nat.cast_nonneg n)]
  simp only [standardizedPoint_def, hsq]

end PoissonApproximation

/-! ### 5. Subsubsection 4.2.2: Binomial Distribution (Lines 2450–2503) -/

section BinomialApproximation

/-- **Convolution closure for `n` independent `Bernoulli(p)` random variables (L2452–2459)**:
`S_n = ∑_{i=1}^n X_i ~ Binomial(n, p)`. -/
theorem hasLaw_sum_bernoulli_eq_binomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℕ} {p : unitInterval} (hindep : iIndepFun X P)
    (hX : ∀ i : Fin n, HasLaw (X i) Ber((1 : ℕ), 0, p) P) :
    HasLaw (fun ω ↦ ∑ i : Fin n, X i ω) (binomial n p) P := by
  simpa only [Fintype.card_fin] using TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hX

/-- **Closed-form Binomial CDF `F_n(k)` (L2478–2483)**:
for `S_n ~ Binomial(n, p)` and `k : ℕ`,
`F_n(k) = ∑_{j=0}^k \binom{n}{j} p^j (1 - p)^{n - j}`. -/
theorem countCdf_binomial (n : ℕ) (p : unitInterval) (k : ℕ) :
    countCdf (binomial n p) (k : ℤ) =
      ∑ j ∈ Finset.range (k + 1),
        (n.choose j : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (n - j) := by
  rw [countCdf_eq_sum_range_singleton]
  simp_rw [binomial_real_singleton]

/-- For `n ≤ k`, `countCdf (binomial n p) (k : ℤ) = 1`. -/
theorem countCdf_binomial_of_le {n k : ℕ} (hnk : n ≤ k) (p : unitInterval) :
    countCdf (binomial n p) (k : ℤ) = 1 := by
  rw [countCdf_natCast]
  have hsub : Set.Iic n ⊆ Set.Iic k := Set.Iic_subset_Iic.mpr hnk
  have h1 : (binomial n p).real (Set.Iic n) = 1 := by
    have hcompl : (binomial n p) (Set.Iic n)ᶜ = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (Measure.measure_compl_support (μ := binomial n p))
      rw [TauCeti.Probability.support_binomial]
      split_ifs with hp0 hp1
      · simp only [Set.mem_compl_iff, Set.mem_Iic, not_le] at hx
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; omega
      · simp only [Set.mem_compl_iff, Set.mem_Iic, not_le] at hx
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; omega
      · exact hx
    have huniv := measureReal_add_measureReal_compl (μ := binomial n p)
      (measurableSet_Iic : MeasurableSet (Set.Iic n))
    have h0 : (binomial n p).real (Set.Iic n)ᶜ = 0 := by
      rw [Measure.real, hcompl, ENNReal.toReal_zero]
    simp only [probReal_univ, h0, add_zero] at huniv
    exact huniv
  have hle1 : (binomial n p).real (Set.Iic k) ≤ 1 := by
    calc (binomial n p).real (Set.Iic k) ≤ (binomial n p).real Set.univ :=
          measureReal_mono (Set.subset_univ _)
      _ = 1 := by simp
  exact le_antisymm hle1 (h1 ▸ measureReal_mono hsub)

private lemma memLp_standardizedPoint_binomial (n : ℕ) (p : unitInterval) (μ σ r : ℝ) :
    MemLp (standardizedPoint n μ σ) (ENNReal.ofReal r) (binomial n p) := by
  have hfin : (binomial n p) (↑(Finset.range (n + 1)) : Set ℕ)ᶜ = 0 := by
    have hsub : (↑(Finset.range (n + 1)) : Set ℕ)ᶜ ⊆ (Set.Iic n)ᶜ := by
      intro k hk; simp only [Finset.coe_range, Set.mem_compl_iff, Set.mem_Iio, Set.mem_Iic] at hk ⊢
      omega
    refine measure_mono_null hsub ?_
    have h1 := countCdf_binomial_of_le (le_rfl (a := n)) p
    rw [countCdf_natCast] at h1
    have huniv := measureReal_add_measureReal_compl (μ := binomial n p)
      (measurableSet_Iic : MeasurableSet (Set.Iic n))
    rw [h1, probReal_univ] at huniv
    have h0' : (binomial n p).real (Set.Iic n)ᶜ = 0 := by linarith
    rw [Measure.real, ENNReal.toReal_eq_zero_iff] at h0'
    rcases h0' with h0 | htop
    · exact h0
    · exact absurd htop (measure_ne_top _ _)
  obtain ⟨k₀, _, hC⟩ :=
    (Finset.range (n + 1)).exists_max_image (fun k ↦ ‖standardizedPoint n μ σ k‖)
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
  refine MemLp.of_bound (Measurable.of_discrete.aestronglyMeasurable)
    (max ‖standardizedPoint n μ σ k₀‖ 0) ?_
  rw [ae_iff]
  refine measure_mono_null (fun k hk ↦ ?_) hfin
  simp only [Set.mem_ofPred_eq, not_le, Finset.coe_range, Set.mem_compl_iff, Set.mem_Iio] at hk ⊢
  by_cases hkn : k < n + 1
  · exact absurd ((hC k (Finset.mem_range.mpr hkn)).trans (le_max_left _ 0)) hk.not_ge
  · exact hkn

/-- **Subsubsection 4.2.2 Binomial lower Wasserstein finite-sum formula (L2486–2493)**:
for `0 < n`, `0 < (p : ℝ)`, `(p : ℝ) < 1`, `1 ≤ r`, and `Z_n = (S_n - n p) / √(n p (1 - p))`,
`W_r^r(F_{Z_n}, Φ) = ∑_{k=0}^n ∫_{F_n(k-1)}^{F_n(k)} |(k - n p)/√(n p (1 - p)) - Φ⁻¹(u)|^r du`. -/
theorem wassersteinDist_rpow_standardized_binomial {r : ℝ} (hr : 1 ≤ r)
    {n : ℕ} (hn : 0 < n) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    wassersteinDist r
      (standardizedLaw n (p : ℝ) √((p : ℝ) * (1 - (p : ℝ))) (binomial n p))
      (gaussianReal 0 1) ^ r =
      ∑ k ∈ Finset.range (n + 1),
        ∫ u in countCdf (binomial n p) ((k : ℤ) - 1)..countCdf (binomial n p) (k : ℤ),
          |((k : ℝ) - (n : ℝ) * (p : ℝ)) / √((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) -
            (gaussianReal 0 1).quantile u| ^ r := by
  have hσ : 0 < √((p : ℝ) * (1 - (p : ℝ))) :=
    Real.sqrt_pos.mpr (mul_pos hp0 (sub_pos.mpr hp1))
  have hmem := memLp_standardizedPoint_binomial n p (p : ℝ) √((p : ℝ) * (1 - (p : ℝ))) r
  rw [wassersteinDist_rpow_standardizedLaw_eq_tsum hr hn (p : ℝ) hσ hmem,
    tsum_eq_sum (s := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsq : √((p : ℝ) * (1 - (p : ℝ))) * √(n : ℝ) =
        √((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
      rw [mul_comm, ← Real.sqrt_mul (Nat.cast_nonneg n), mul_assoc]
    simp only [standardizedPoint_def, hsq]
  · intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    have h1 : countCdf (binomial n p) ((k : ℤ) - 1) = 1 := by
      cases k with
      | zero => omega
      | succ m =>
        have hm : ((Nat.succ m : ℤ) - 1) = (m : ℤ) := by omega
        rw [hm]; exact countCdf_binomial_of_le (by omega) p
    have h2 : countCdf (binomial n p) (k : ℤ) = 1 := countCdf_binomial_of_le (by omega) p
    rw [h1, h2, intervalIntegral.integral_same]

/-- **Subsubsection 4.2.2 Binomial upper transportation finite-sum formula (L2495–2502)**. -/
theorem upperWassersteinDist_rpow_standardized_binomial {r : ℝ} (hr : 1 ≤ r)
    {n : ℕ} (hn : 0 < n) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    upperWassersteinDist r
      (standardizedLaw n (p : ℝ) √((p : ℝ) * (1 - (p : ℝ))) (binomial n p))
      (gaussianReal 0 1) ^ r =
      ∑ k ∈ Finset.range (n + 1),
        ∫ u in countCdf (binomial n p) ((k : ℤ) - 1)..countCdf (binomial n p) (k : ℤ),
          |((k : ℝ) - (n : ℝ) * (p : ℝ)) / √((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) +
            (gaussianReal 0 1).quantile u| ^ r := by
  have hσ : 0 < √((p : ℝ) * (1 - (p : ℝ))) :=
    Real.sqrt_pos.mpr (mul_pos hp0 (sub_pos.mpr hp1))
  have hmem := memLp_standardizedPoint_binomial n p (p : ℝ) √((p : ℝ) * (1 - (p : ℝ))) r
  rw [upperWassersteinDist_rpow_standardizedLaw_eq_tsum hr hn (p : ℝ) hσ hmem,
    tsum_eq_sum (s := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsq : √((p : ℝ) * (1 - (p : ℝ))) * √(n : ℝ) =
        √((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
      rw [mul_comm, ← Real.sqrt_mul (Nat.cast_nonneg n), mul_assoc]
    simp only [standardizedPoint_def, hsq]
  · intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    have h1 : countCdf (binomial n p) ((k : ℤ) - 1) = 1 := by
      cases k with
      | zero => omega
      | succ m =>
        have hm : ((Nat.succ m : ℤ) - 1) = (m : ℤ) := by omega
        rw [hm]; exact countCdf_binomial_of_le (by omega) p
    have h2 : countCdf (binomial n p) (k : ℤ) = 1 := countCdf_binomial_of_le (by omega) p
    rw [h1, h2, intervalIntegral.integral_same]

end BinomialApproximation

/-! ### 6. Subsubsection 4.2.3: Negative Binomial Distribution (Lines 2504–2584) -/

section NegativeBinomialApproximation

/-- **Convolution closure for `n` independent `NB(r₀, p)` random variables (L2507–2521)**:
`S_n = ∑_{i=1}^n X_i ~ NB(n r₀, p)` for `0 ≤ r₀`, `0 < p ≤ 1`. -/
theorem hasLaw_sum_negativeBinomialMeasure_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℕ} {r₀ p : ℝ} (hr₀ : 0 ≤ r₀)
    (hp : 0 < p) (hp1 : p ≤ 1) (hindep : iIndepFun X P)
    (hX : ∀ i : Fin n, HasLaw (X i) (TauCeti.Probability.negativeBinomialMeasure r₀ p) P) :
    HasLaw (fun ω ↦ ∑ i : Fin n, X i ω)
      (TauCeti.Probability.negativeBinomialMeasure ((n : ℝ) * r₀) p) P := by
  let _ := hindep.isProbabilityMeasure
  have _ : IsProbabilityMeasure
      (TauCeti.Probability.negativeBinomialMeasure ((n : ℝ) * r₀) p) :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
      (mul_nonneg (Nat.cast_nonneg n) hr₀) hp hp1
  have hmeas : AEMeasurable (fun ω ↦ ∑ i : Fin n, X i ω) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ (hX i).aemeasurable
  refine ⟨hmeas, TauCeti.Probability.measure_eq_of_pgf_eqOn fun z hz ↦ ?_⟩
  rw [TauCeti.Probability.pgf_map hmeas]
  have hsum := TauCeti.Probability.iIndepFun.pgf_sum_of_abs_le_one hindep Finset.univ
    (fun i _ ↦ (hX i).aemeasurable) (abs_le.mpr ⟨hz.1.le, hz.2.le⟩)
  have hfun : (fun ω ↦ ∑ i : Fin n, X i ω) = ∑ i : Fin n, X i := by
    funext ω; exact (Finset.sum_apply ω Finset.univ X).symm
  have hprod : (∏ i : Fin n, TauCeti.Probability.pgf (X i) P z) =
      ∏ i : Fin n, TauCeti.Probability.pgf id
        (TauCeti.Probability.negativeBinomialMeasure r₀ p) z := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← TauCeti.Probability.pgf_map (hX i).aemeasurable, (hX i).map_eq]
  rw [hfun, hsum, hprod]
  have habs : |(1 - p) * z| < 1 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hp1)]
    calc (1 - p) * |z| ≤ 1 * |z| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg z)
      _ < 1 := by simpa using abs_lt.mpr hz
  rcases hr₀.eq_or_lt with rfl | hr₀_pos
  · simp [TauCeti.Probability.negativeBinomialMeasure_zero hp hp1, TauCeti.Probability.pgf_def]
  · have hnr : 0 < (n : ℝ) * r₀ ∨ n = 0 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact Or.inr rfl
      · exact Or.inl (mul_pos (Nat.cast_pos.mpr hn) hr₀_pos)
    simp_rw [TauCeti.Probability.pgf_negativeBinomialMeasure hr₀_pos hp hp1 habs]
    rcases hnr with hpos | rfl
    · have hbase : 0 ≤ p / (1 - (1 - p) * z) :=
        (div_pos hp (sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) habs))).le
      rw [Finset.prod_const, Finset.card_fin,
        TauCeti.Probability.pgf_negativeBinomialMeasure hpos hp hp1 habs,
        mul_comm (n : ℝ) r₀]
      exact (Real.rpow_natCast ((p / (1 - (1 - p) * z)).rpow r₀) n).symm.trans
        (Real.rpow_mul hbase r₀ (n : ℝ)).symm
    · simp [TauCeti.Probability.negativeBinomialMeasure_zero hp hp1, TauCeti.Probability.pgf_def]

/-- **Closed-form Negative Binomial CDF `F_n(k)` (L2548–2553)**:
for `S_n ~ NB(r, p)` (`0 ≤ r`, `0 < p ≤ 1`) and `k : ℕ`,
`F_n(k) = ∑_{j=0}^k multichoose(r, j) p^r (1 - p)^j`. -/
theorem countCdf_negativeBinomialMeasure {r p : ℝ} (hr : 0 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1)
    (k : ℕ) :
    countCdf (TauCeti.Probability.negativeBinomialMeasure r p) (k : ℤ) =
      ∑ j ∈ Finset.range (k + 1),
        (Ring.multichoose r j : ℝ) * Real.rpow p r * (1 - p) ^ j := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure r p) :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr hp hp1
  rw [countCdf_eq_sum_range_singleton]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TauCeti.Probability.negativeBinomialMeasure_real_singleton hr hp hp1 j,
    TauCeti.Probability.negativeBinomialWeightReal_eq_coeff hr j]

/-- **Subsubsection 4.2.3 Negative Binomial lower Wasserstein formula (L2556–2567)**:
for `0 < n`, `0 < r₀`, `0 < p < 1`, `1 ≤ r`, `μ = r₀ (1 - p) / p`, and `σ = √(r₀ (1 - p) / p²)`,
`W_r^r(F_{Z_n}, Φ) = ∑'_{k=0}^∞ ∫_{F_n(k-1)}^{F_n(k)} |(k - n μ)/(σ √n) - Φ⁻¹(u)|^r du`. -/
theorem wassersteinDist_rpow_standardized_negativeBinomialMeasure {r : ℝ} (hr : 1 ≤ r)
    {n : ℕ} (hn : 0 < n) {r₀ p : ℝ} (hr₀ : 0 < r₀) (hp0 : 0 < p) (hp1 : p < 1) :
    let μ : ℝ := r₀ * (1 - p) / p
    let σ : ℝ := √(r₀ * (1 - p) / p ^ 2)
    let ν := TauCeti.Probability.negativeBinomialMeasure ((n : ℝ) * r₀) p
    wassersteinDist r (standardizedLaw n μ σ ν) (gaussianReal 0 1) ^ r =
      ∑' k : ℕ,
        ∫ u in countCdf ν ((k : ℤ) - 1)..countCdf ν (k : ℤ),
          |((k : ℝ) - (n : ℝ) * μ) / (σ * √(n : ℝ)) -
            (gaussianReal 0 1).quantile u| ^ r := by
  intro μ σ ν
  have hr_pos : 0 < r := by linarith
  have _ : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
      (mul_nonneg (Nat.cast_nonneg n) hr₀.le) hp0 hp1.le
  have hσ : 0 < σ := Real.sqrt_pos.mpr (div_pos (mul_pos hr₀ (sub_pos.mpr hp1)) (sq_pos_of_pos hp0))
  have hmem_id : MemLp id (ENNReal.ofReal r) (ν.map (Nat.cast : ℕ → ℝ)) := by
    convert TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure ⟨r, hr_pos.le⟩
    exact ENNReal.ofReal_eq_coe_nnreal hr_pos.le
  have hmem_nat : MemLp (fun k : ℕ ↦ (k : ℝ)) (ENNReal.ofReal r) ν :=
    (memLp_map_measure_iff aestronglyMeasurable_id Measurable.of_discrete.aemeasurable).mp hmem_id
  have hmem_pt : MemLp (standardizedPoint n μ σ) (ENNReal.ofReal r) ν := by
    have hfun : standardizedPoint n μ σ =
        fun k : ℕ ↦ (σ * √(n : ℝ))⁻¹ * ((k : ℝ) - (n : ℝ) * μ) := by
      funext k; rw [standardizedPoint_def, div_eq_inv_mul]
    rw [hfun]
    exact (hmem_nat.sub (memLp_const _)).const_mul _
  exact wassersteinDist_rpow_standardizedLaw_eq_tsum hr hn μ hσ hmem_pt

/-- **Subsubsection 4.2.3 Negative Binomial upper transportation formula (L2569–2580)**. -/
theorem upperWassersteinDist_rpow_standardized_negativeBinomialMeasure {r : ℝ} (hr : 1 ≤ r)
    {n : ℕ} (hn : 0 < n) {r₀ p : ℝ} (hr₀ : 0 < r₀) (hp0 : 0 < p) (hp1 : p < 1) :
    let μ : ℝ := r₀ * (1 - p) / p
    let σ : ℝ := √(r₀ * (1 - p) / p ^ 2)
    let ν := TauCeti.Probability.negativeBinomialMeasure ((n : ℝ) * r₀) p
    upperWassersteinDist r (standardizedLaw n μ σ ν) (gaussianReal 0 1) ^ r =
      ∑' k : ℕ,
        ∫ u in countCdf ν ((k : ℤ) - 1)..countCdf ν (k : ℤ),
          |((k : ℝ) - (n : ℝ) * μ) / (σ * √(n : ℝ)) +
            (gaussianReal 0 1).quantile u| ^ r := by
  intro μ σ ν
  have hr_pos : 0 < r := by linarith
  have _ : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
      (mul_nonneg (Nat.cast_nonneg n) hr₀.le) hp0 hp1.le
  have hσ : 0 < σ := Real.sqrt_pos.mpr (div_pos (mul_pos hr₀ (sub_pos.mpr hp1)) (sq_pos_of_pos hp0))
  have hmem_id : MemLp id (ENNReal.ofReal r) (ν.map (Nat.cast : ℕ → ℝ)) := by
    convert TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure ⟨r, hr_pos.le⟩
    exact ENNReal.ofReal_eq_coe_nnreal hr_pos.le
  have hmem_nat : MemLp (fun k : ℕ ↦ (k : ℝ)) (ENNReal.ofReal r) ν :=
    (memLp_map_measure_iff aestronglyMeasurable_id Measurable.of_discrete.aemeasurable).mp hmem_id
  have hmem_pt : MemLp (standardizedPoint n μ σ) (ENNReal.ofReal r) ν := by
    have hfun : standardizedPoint n μ σ =
        fun k : ℕ ↦ (σ * √(n : ℝ))⁻¹ * ((k : ℝ) - (n : ℝ) * μ) := by
      funext k; rw [standardizedPoint_def, div_eq_inv_mul]
    rw [hfun]
    exact (hmem_nat.sub (memLp_const _)).const_mul _
  exact upperWassersteinDist_rpow_standardizedLaw_eq_tsum hr hn μ hσ hmem_pt

end NegativeBinomialApproximation

/-! ### 7. Joint Intended-Domain Non-Vacuity Witness -/

section Witnesses

/-- **Joint non-vacuity witness for Section 4.2**: on `n = 2`, `Poisson(1)`, `Binomial(2, 1/2)`,
and `NegativeBinomial(1, 1/2)` all satisfy the hypotheses of Remark `\label{rem-pre}` and
Subsubsections 4.2.1–4.2.3, with exact `L²` identities in terms of `quantileCorrelation`. -/
theorem witness_counting_normal_approximation :
    let νPois := poissonMeasure ((2 : ℝ≥0) * 1)
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    let νBin := binomial 2 p
    let νNB := TauCeti.Probability.negativeBinomialMeasure ((2 : ℝ) * 1) (1 / 2)
    wassersteinDist 2 (standardizedLaw 2 1 1 νPois) (gaussianReal 0 1) ^ 2 =
      2 * (1 - quantileCorrelation (standardizedLaw 2 1 1 νPois) (gaussianReal 0 1)) ∧
    wassersteinDist 2 (standardizedLaw 2 (1 / 2) (1 / 2) νBin) (gaussianReal 0 1) ^ 2 =
      2 * (1 - quantileCorrelation (standardizedLaw 2 (1 / 2) (1 / 2) νBin) (gaussianReal 0 1)) ∧
    wassersteinDist 2 (standardizedLaw 2 1 √2 νNB) (gaussianReal 0 1) ^ 2 =
      2 * (1 - quantileCorrelation (standardizedLaw 2 1 √2 νNB) (gaussianReal 0 1)) := by
  intro νPois p νBin νNB
  have hPois_mem : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 νPois :=
    (memLp_map_measure_iff aestronglyMeasurable_id Measurable.of_discrete.aemeasurable).mp
      (TauCeti.Probability.memLp_id_map_cast_poissonMeasure _ _)
  have hPois_mean : ∫ k : ℕ, (k : ℝ) ∂νPois = (2 : ℕ) * (1 : ℝ) := by
    rw [TauCeti.Probability.integral_natCast_poissonMeasure]; norm_num
  have hPois_var : variance (fun k : ℕ ↦ (k : ℝ)) νPois = (2 : ℕ) * (1 : ℝ) ^ 2 := by
    rw [TauCeti.Probability.variance_natCast_poissonMeasure]; norm_num
  have hPois := (wassersteinDist_two_sq_standardizedLaw_of_unit_var (by norm_num : 0 < 2)
    one_pos hPois_mem hPois_mean hPois_var).1
  have hBin_mem : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 νBin := by
    have hpt := (memLp_standardizedPoint_binomial 2 p 0 1 2).const_mul √2
    have hfun : (fun k : ℕ ↦ √2 * standardizedPoint 2 0 1 k) = fun k : ℕ ↦ (k : ℝ) := by
      funext k
      simp only [standardizedPoint_def, Nat.cast_ofNat, mul_zero, sub_zero, one_mul]
      exact mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr zero_lt_two)
    simpa [hfun] using hpt
  have hBin_mean : ∫ k : ℕ, (k : ℝ) ∂νBin = (2 : ℕ) * (1 / 2 : ℝ) := by
    have h := ProbabilityTheory.integral_of_hasLaw_binomial
      (HasLaw.id (μ := Bin(ℝ, 2, p)))
    rw [integral_map (f := id) Measurable.of_discrete.aemeasurable aestronglyMeasurable_id] at h
    change ∫ k : ℕ, (k : ℝ) ∂νBin = (p : ℝ) * (2 : ℕ) at h
    rw [h]; simp [p]
  have hBin_var : variance (fun k : ℕ ↦ (k : ℝ)) νBin = (2 : ℕ) * (1 / 2 : ℝ) ^ 2 := by
    have h := TauCeti.Probability.variance_id_map_cast_binomial 2 p
    rw [variance_map aemeasurable_id Measurable.of_discrete.aemeasurable] at h
    change variance (fun k : ℕ ↦ (k : ℝ)) νBin = (p : ℝ) * (1 - (p : ℝ)) * (2 : ℕ) at h
    rw [h]; simp [p]; norm_num
  have hBin := (wassersteinDist_two_sq_standardizedLaw_of_unit_var (by norm_num : 0 < 2)
    (by norm_num : 0 < (1 / 2 : ℝ)) hBin_mem hBin_mean hBin_var).1
  have _ : IsProbabilityMeasure νNB :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
      (by norm_num) (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hNB_mem : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 νNB :=
    (memLp_map_measure_iff aestronglyMeasurable_id Measurable.of_discrete.aemeasurable).mp
      (TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 2)
  have hNB_mean : ∫ k : ℕ, (k : ℝ) ∂νNB = (2 : ℕ) * (1 : ℝ) := by
    have h := TauCeti.Probability.integral_id_map_cast_negativeBinomialMeasure
      (r := (2 : ℝ) * 1) (p := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    rw [integral_map (f := fun x : ℝ ↦ x) Measurable.of_discrete.aemeasurable
      aestronglyMeasurable_id] at h
    change ∫ k : ℕ, (k : ℝ) ∂νNB = _ at h
    rw [h]; norm_num
  have hNB_var : variance (fun k : ℕ ↦ (k : ℝ)) νNB = (2 : ℕ) * (√2) ^ 2 := by
    have h := TauCeti.Probability.variance_id_map_cast_negativeBinomialMeasure
      (r := (2 : ℝ) * 1) (p := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    rw [variance_map aemeasurable_id Measurable.of_discrete.aemeasurable] at h
    change variance (fun k : ℕ ↦ (k : ℝ)) νNB = _ at h
    rw [h, Real.sq_sqrt zero_le_two]; norm_num
  have hNB := (wassersteinDist_two_sq_standardizedLaw_of_unit_var (by norm_num : 0 < 2)
    (Real.sqrt_pos.mpr zero_lt_two) hNB_mem hNB_mean hNB_var).1
  exact ⟨hPois, hBin, hNB⟩

end Witnesses

end Papers.arxiv_2606_06346
end
end
