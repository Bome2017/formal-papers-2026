module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. D. Johnson, R. N. Mohapatra, Shankhadeep
   Mondal, "Inequalities for Pairs of Measure Spaces and Applications", arXiv:2603.06241,
   https://arxiv.org/abs/2603.06241. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Papers.arxiv_2603_06241.ProductMeasureInequality

import PaperLib.Analysis.Convex.IntervalJensen.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Geometric-Mean, Power-Mean, Lebesgue Interval, and Erasure Special Cases

This module formalizes the four remaining Section 5 corollaries of the product-measure kernel
Jensen inequality (`Papers.arxiv_2603_06241.productKernel_jensen_ineq` and
`Papers.arxiv_2603_06241.productKernel_jensen_eq_iff`):

1. The geometric-mean specialization (`φ = Real.log`) in general product-measure and finite
   counting-measure forms.
2. The power-mean specialization (`φ(t) = t ^ (p - 1)`) in both product-integral and marginal
   power-mean forms, including the strict-convexity equality characterization for `1 < p`.
3. The Lebesgue interval specialization on `[a, b] × [α, β]` with Tonelli product integrability and
   the explicit `L¹` integrability hypothesis on `φ(δ) * δ`.
4. Erasure weights (`Papers.arxiv_2603_06241.erasureWeight`) and the erasure-robust Jensen
   inequality and equality characterization.
5. An intended-domain Lebesgue-interval and erasure strictness witness
   (`Papers.arxiv_2603_06241.lebesgue_erasure_nonvacuity_witness`).

## Main declarations

* `Papers.arxiv_2603_06241.productKernel_geometric_mean_ineq`,
  `Papers.arxiv_2603_06241.productKernel_geometric_mean_rpow_ineq`,
  `Papers.arxiv_2603_06241.productKernel_geometric_mean_eq_iff`,
  `Papers.arxiv_2603_06241.productKernel_finite_geometric_mean_ineq`,
  `Papers.arxiv_2603_06241.productKernel_finite_geometric_mean_eq_iff`: general and finite
  geometric-mean corollaries.
* `Papers.arxiv_2603_06241.productKernel_powerMean_product_ineq`,
  `Papers.arxiv_2603_06241.productKernel_powerMean_marginal_ineq`,
  `Papers.arxiv_2603_06241.productKernel_powerMean_marginal_eq_iff`: power-mean corollaries for
  `1 ≤ p` and equality characterization for `1 < p`.
* `Papers.arxiv_2603_06241.productKernel_lebesgue_interval_prod_integrable`,
  `Papers.arxiv_2603_06241.productKernel_lebesgue_interval_ineq`,
  `Papers.arxiv_2603_06241.productKernel_lebesgue_interval_eq_iff`: Lebesgue interval
  specialization with Tonelli product integrability and `L¹` integrability hypothesis.
* `Papers.arxiv_2603_06241.erasureWeight`,
  `Papers.arxiv_2603_06241.erasureWeight_def`,
  `Papers.arxiv_2603_06241.erasureWeight_of_mem`,
  `Papers.arxiv_2603_06241.erasureWeight_of_notMem`,
  `Papers.arxiv_2603_06241.erasureWeight_empty`,
  `Papers.arxiv_2603_06241.erasureWeight_univ`,
  `Papers.arxiv_2603_06241.erasureWeight_eq_ite`,
  `Papers.arxiv_2603_06241.integrable_mul_erasureWeight`,
  `Papers.arxiv_2603_06241.productKernel_erasureWeight_ineq`,
  `Papers.arxiv_2603_06241.productKernel_erasureWeight_eq_iff`,
  `Papers.arxiv_2603_06241.productKernel_erasureWeight_eq_avg_iff`: erasure-weighted kernel Jensen
  inequality and equality characterization.
* `Papers.arxiv_2603_06241.lebesgue_erasure_nonvacuity_witness`: concrete non-degenerate witness
  on `([0, 1], volume)` and `([0, 2], volume)` for the Lebesgue interval, geometric-mean,
  power-mean, and erasure-weight corollaries.

## Source correspondence

* `new_main.tex` (`arXiv:2603.06241`, Section 5, lines 606–697):
  - `\label{cor:geometric}` (lines 606–621):
    `Papers.arxiv_2603_06241.productKernel_geometric_mean_ineq`,
    `Papers.arxiv_2603_06241.productKernel_geometric_mean_rpow_ineq`,
    `Papers.arxiv_2603_06241.productKernel_geometric_mean_eq_iff`,
    `Papers.arxiv_2603_06241.productKernel_finite_geometric_mean_ineq`,
    `Papers.arxiv_2603_06241.productKernel_finite_geometric_mean_eq_iff`.
  - `\label{cor:powermean}` (lines 623–663):
    `Papers.arxiv_2603_06241.productKernel_powerMean_product_ineq`,
    `Papers.arxiv_2603_06241.productKernel_powerMean_marginal_ineq`,
    `Papers.arxiv_2603_06241.productKernel_powerMean_marginal_eq_iff`.
  - `\label{cor:Lebesgue}` (lines 665–675):
    `Papers.arxiv_2603_06241.productKernel_lebesgue_interval_prod_integrable`,
    `Papers.arxiv_2603_06241.productKernel_lebesgue_interval_ineq`,
    `Papers.arxiv_2603_06241.productKernel_lebesgue_interval_eq_iff`.
  - `\label{cor:erasures}` (lines 678–697):
    `Papers.arxiv_2603_06241.erasureWeight`,
    `Papers.arxiv_2603_06241.productKernel_erasureWeight_ineq`,
    `Papers.arxiv_2603_06241.productKernel_erasureWeight_eq_iff`,
    `Papers.arxiv_2603_06241.productKernel_erasureWeight_eq_avg_iff`.

## Formalization notes

* In `\label{cor:geometric}` (line 609), the normalizing factor `c⁻¹` is included inside the
  exponential, and in line 614 the weight `wt j` is included inside the inner exponent.
* In `\label{cor:Lebesgue}` (lines 665–675), the `L¹` integrability hypothesis
  `IntegrableOn (fun v ↦ φ (δ v) * δ v) (Set.Icc a b) volume` is stated explicitly.
-/

@[expose] public section

namespace Papers.arxiv_2603_06241

open Filter MeasureTheory
open scoped ENNReal NNReal

section GeometricMean

private lemma geometric_mean_pos_aux {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    (M : V → E → ℝ) (wt : E → ℝ) (c : ℝ)
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun p : V × E ↦ M p.1 p.2 * wt p.2) (μ.prod τ))
    (hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hδ_pos : ∀ᵐ v ∂μ, 0 < kernelDegree M wt τ v) :
    0 < avgKernelDegree μ (kernelDegree M wt τ) ∧ 0 < c := by
  have hfin : IsFiniteMeasure μ := ⟨hμ_fin⟩
  have hnz : NeZero μ := ⟨fun h ↦ hμ_pos.ne' (by simp [h])⟩
  have havg_pos : 0 < avgKernelDegree μ (kernelDegree M wt τ) := by
    rw [avgKernelDegree_eq_average]
    exact PaperLib.Convex.average_mem_real (convex_Ioi (0 : ℝ))
      hδ_pos (integrable_kernelDegree hMwt)
  have havg_eq := avgKernelDegree_eq hμ_pos hμ_fin hMwt hc
  have hμ_real_pos : 0 < μ.real Set.univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hμ_pos.ne' hμ_fin.ne
  have hc_pos : 0 < c := by
    have hmul : c * ∫ e, wt e ∂τ = avgKernelDegree μ (kernelDegree M wt τ) * μ.real Set.univ := by
      rw [havg_eq, div_mul_cancel₀ _ hμ_real_pos.ne']
    have hprod_pos : 0 < c * ∫ e, wt e ∂τ := by
      rw [hmul]
      exact mul_pos havg_pos hμ_real_pos
    exact pos_of_mul_pos_left hprod_pos hs.le
  exact ⟨havg_pos, hc_pos⟩

/-- **Product-measure geometric-mean inequality**: under the product-kernel hypotheses for
`φ = Real.log` on `(0, ∞)` and `μ`-a.e. positive `δ = kernelDegree M wt τ`,
`avgKernelDegree μ δ ≤ Real.exp ((c * ∫ e, wt e ∂τ)⁻¹ * ∫ M * wt * Real.log δ)`. -/
theorem productKernel_geometric_mean_ineq {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    (M : V → E → ℝ) (wt : E → ℝ) (c : ℝ)
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun p : V × E ↦ M p.1 p.2 * wt p.2) (μ.prod τ))
    (hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hδ_pos : ∀ᵐ v ∂μ, 0 < kernelDegree M wt τ v)
    (hlog : Integrable
      (fun p : V × E ↦ M p.1 p.2 * wt p.2 * Real.log (kernelDegree M wt τ p.1)) (μ.prod τ)) :
    avgKernelDegree μ (kernelDegree M wt τ) ≤
      Real.exp ((c * ∫ e, wt e ∂τ)⁻¹ *
        ∫ p : V × E, M p.1 p.2 * wt p.2 * Real.log (kernelDegree M wt τ p.1) ∂(μ.prod τ)) := by
  rcases geometric_mean_pos_aux M wt c hμ_pos hμ_fin hs hMwt hc hδ_pos with ⟨havg_pos, hc_pos⟩
  have hlog' : Integrable
      (fun p : V × E ↦ Real.log (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2) (μ.prod τ) := by
    refine hlog.congr (Eventually.of_forall fun p ↦ ?_)
    ring
  have hf : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t ↦ t * Real.log t) :=
    Real.convexOn_mul_log.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  have hjen := productKernel_jensen_ineq M wt (Set.Ioi 0) Real.log c
    hμ_pos hμ_fin hs hMwt hc hδ_pos hlog' hf
  have hdiv : Real.log (avgKernelDegree μ (kernelDegree M wt τ)) ≤
      (c * ∫ e, wt e ∂τ)⁻¹ *
        ∫ p : V × E, M p.1 p.2 * wt p.2 * Real.log (kernelDegree M wt τ p.1) ∂(μ.prod τ) := by
    have hmul := mul_le_mul_of_nonneg_left hjen (inv_pos.mpr hc_pos).le
    rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at hmul
    refine hmul.trans_eq ?_
    have hint_eq : ∫ p : V × E, Real.log (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2
        ∂(μ.prod τ) =
        ∫ p : V × E, M p.1 p.2 * wt p.2 * Real.log (kernelDegree M wt τ p.1) ∂(μ.prod τ) :=
      integral_congr_ae (Eventually.of_forall fun p ↦ by ring)
    rw [hint_eq, ← mul_assoc, mul_inv_rev, mul_comm c⁻¹ _]
  calc
    avgKernelDegree μ (kernelDegree M wt τ)
      = Real.exp (Real.log (avgKernelDegree μ (kernelDegree M wt τ))) :=
          (Real.exp_log havg_pos).symm
    _ ≤ Real.exp ((c * ∫ e, wt e ∂τ)⁻¹ *
          ∫ p : V × E, M p.1 p.2 * wt p.2 * Real.log (kernelDegree M wt τ p.1) ∂(μ.prod τ)) :=
          Real.exp_le_exp.mpr hdiv

/-- **Exponentiated `c`-power form of the geometric-mean inequality**. -/
theorem productKernel_geometric_mean_rpow_ineq {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    (M : V → E → ℝ) (wt : E → ℝ) (c : ℝ)
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun p : V × E ↦ M p.1 p.2 * wt p.2) (μ.prod τ))
    (hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hδ_pos : ∀ᵐ v ∂μ, 0 < kernelDegree M wt τ v)
    (hlog : Integrable
      (fun p : V × E ↦ M p.1 p.2 * wt p.2 * Real.log (kernelDegree M wt τ p.1)) (μ.prod τ)) :
    avgKernelDegree μ (kernelDegree M wt τ) ^ c ≤
      Real.exp ((∫ e, wt e ∂τ)⁻¹ *
        ∫ p : V × E, M p.1 p.2 * wt p.2 * Real.log (kernelDegree M wt τ p.1) ∂(μ.prod τ)) := by
  rcases geometric_mean_pos_aux M wt c hμ_pos hμ_fin hs hMwt hc hδ_pos with ⟨havg_pos, hc_pos⟩
  have hineq := productKernel_geometric_mean_ineq M wt c hμ_pos hμ_fin hs hMwt hc hδ_pos hlog
  have hrpow := Real.rpow_le_rpow havg_pos.le hineq hc_pos.le
  refine hrpow.trans_eq ?_
  rw [← Real.exp_mul]
  congr 1
  field_simp [hc_pos.ne', hs.ne']

/-- **Equality characterization for the product-measure geometric-mean inequality**. -/
theorem productKernel_geometric_mean_eq_iff {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    (M : V → E → ℝ) (wt : E → ℝ) (c : ℝ)
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun p : V × E ↦ M p.1 p.2 * wt p.2) (μ.prod τ))
    (hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hδ_pos : ∀ᵐ v ∂μ, 0 < kernelDegree M wt τ v)
    (hlog : Integrable
      (fun p : V × E ↦ M p.1 p.2 * wt p.2 * Real.log (kernelDegree M wt τ p.1)) (μ.prod τ)) :
    Real.exp ((c * ∫ e, wt e ∂τ)⁻¹ *
        ∫ p : V × E, M p.1 p.2 * wt p.2 * Real.log (kernelDegree M wt τ p.1) ∂(μ.prod τ)) =
      avgKernelDegree μ (kernelDegree M wt τ) ↔
      kernelDegree M wt τ =ᵐ[μ] Function.const V (avgKernelDegree μ (kernelDegree M wt τ)) := by
  rcases geometric_mean_pos_aux M wt c hμ_pos hμ_fin hs hMwt hc hδ_pos with ⟨havg_pos, hc_pos⟩
  have hlog' : Integrable
      (fun p : V × E ↦ Real.log (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2) (μ.prod τ) := by
    refine hlog.congr (Eventually.of_forall fun p ↦ ?_)
    ring
  have hf : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t ↦ t * Real.log t) :=
    Real.strictConvexOn_mul_log.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  have heq := productKernel_jensen_eq_iff M wt (Set.Ioi 0) Real.log c
    hμ_pos hμ_fin hs hMwt hc hδ_pos hlog' hf
  have hint_eq : ∫ p : V × E, Real.log (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2
      ∂(μ.prod τ) =
      ∫ p : V × E, M p.1 p.2 * wt p.2 * Real.log (kernelDegree M wt τ p.1) ∂(μ.prod τ) :=
    integral_congr_ae (Eventually.of_forall fun p ↦ by ring)
  rw [hint_eq] at heq
  have hinv_comm : c⁻¹ * (∫ e, wt e ∂τ)⁻¹ = (c * ∫ e, wt e ∂τ)⁻¹ := by
    rw [mul_inv_rev, mul_comm]
  calc
    Real.exp ((c * ∫ e, wt e ∂τ)⁻¹ *
          ∫ p : V × E, M p.1 p.2 * wt p.2 * Real.log (kernelDegree M wt τ p.1) ∂(μ.prod τ)) =
        avgKernelDegree μ (kernelDegree M wt τ)
      ↔ Real.exp ((c * ∫ e, wt e ∂τ)⁻¹ *
          ∫ p : V × E, M p.1 p.2 * wt p.2 * Real.log (kernelDegree M wt τ p.1) ∂(μ.prod τ)) =
        Real.exp (Real.log (avgKernelDegree μ (kernelDegree M wt τ))) := by
          rw [Real.exp_log havg_pos]
    _ ↔ (c * ∫ e, wt e ∂τ)⁻¹ *
          ∫ p : V × E, M p.1 p.2 * wt p.2 * Real.log (kernelDegree M wt τ p.1) ∂(μ.prod τ) =
        Real.log (avgKernelDegree μ (kernelDegree M wt τ)) := Real.exp_eq_exp
    _ ↔ (∫ e, wt e ∂τ)⁻¹ *
          ∫ p : V × E, M p.1 p.2 * wt p.2 * Real.log (kernelDegree M wt τ p.1) ∂(μ.prod τ) =
        c * Real.log (avgKernelDegree μ (kernelDegree M wt τ)) := by
          constructor
          · intro h
            have h' := congrArg (fun x ↦ c * x) h
            have hcancel : c * (c⁻¹ * (∫ e, wt e ∂τ)⁻¹) = (∫ e, wt e ∂τ)⁻¹ := by
              rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
            rwa [← hinv_comm, ← mul_assoc, hcancel] at h'
          · intro h
            have h' := congrArg (fun x ↦ c⁻¹ * x) h
            rwa [← mul_assoc, hinv_comm, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at h'
    _ ↔ kernelDegree M wt τ =ᵐ[μ] Function.const V (avgKernelDegree μ (kernelDegree M wt τ)) :=
          heq

private lemma finite_count_pos_lt_top (V : Type*) [Finite V] [Nonempty V] [MeasurableSpace V] :
    0 < (Measure.count : Measure V) Set.univ ∧ (Measure.count : Measure V) Set.univ < ⊤ := by
  rw [Measure.count_univ, ENat.card_eq_coe_natCard]
  exact ⟨by simp [Nat.card_pos], by simp⟩

private lemma finite_prod_rpow_eq_exp {V E : Type*} [Fintype V] [Fintype E]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    (M : V → E → ℝ) (wt : E → ℝ) (c : ℝ)
    (hδ_pos : ∀ v : V, 0 < kernelDegree M wt Measure.count v) :
    (∏ j : E, (∏ v : V, kernelDegree M wt Measure.count v ^ (M v j * wt j)) ^ c⁻¹) ^
        (∑ j : E, wt j)⁻¹ =
      Real.exp ((c * ∫ e, wt e ∂Measure.count)⁻¹ *
        ∫ p : V × E,
          M p.1 p.2 * wt p.2 * Real.log (kernelDegree M wt Measure.count p.1)
          ∂((Measure.count : Measure V).prod (Measure.count : Measure E))) := by
  have hinner : ∀ j : E,
      ∏ v : V, kernelDegree M wt Measure.count v ^ (M v j * wt j) =
        Real.exp (∑ v : V, M v j * wt j * Real.log (kernelDegree M wt Measure.count v)) := by
    intro j
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [Real.rpow_def_of_pos (hδ_pos v), mul_comm]
  have hinner_pow : ∀ j : E,
      (∏ v : V, kernelDegree M wt Measure.count v ^ (M v j * wt j)) ^ c⁻¹ =
        Real.exp (c⁻¹ * ∑ v : V, M v j * wt j * Real.log (kernelDegree M wt Measure.count v)) := by
    intro j
    rw [hinner j, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
  have houter :
      (∏ j : E, (∏ v : V, kernelDegree M wt Measure.count v ^ (M v j * wt j)) ^ c⁻¹) ^
          (∑ j : E, wt j)⁻¹ =
        Real.exp ((∑ j : E, wt j)⁻¹ *
          ∑ j : E, c⁻¹ * ∑ v : V, M v j * wt j * Real.log (kernelDegree M wt Measure.count v)) := by
    simp_rw [hinner_pow]
    rw [← Real.exp_sum, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
  rw [houter]
  congr 1
  have hint_prod :
      ∫ p : V × E,
        M p.1 p.2 * wt p.2 * Real.log (kernelDegree M wt Measure.count p.1)
        ∂((Measure.count : Measure V).prod (Measure.count : Measure E)) =
        ∑ j : E, ∑ v : V, M v j * wt j * Real.log (kernelDegree M wt Measure.count v) := by
    rw [integral_prod _ Integrable.of_finite]
    simp only [integral_count]
    exact Finset.sum_comm
  rw [hint_prod, integral_count, ← Finset.mul_sum]
  ring

/-- **Finite counting-measure geometric-mean inequality**: for finite nonempty `V` and finite `E`
with counting measures, constant column sum `c`, total weight `s = ∑ j, wt j > 0`, and positive
weighted degrees `δ v > 0`,
`avgKernelDegree Measure.count δ ≤ (∏ j, (∏ v, δ v ^ (M v j * wt j)) ^ c⁻¹) ^ s⁻¹`. -/
theorem productKernel_finite_geometric_mean_ineq {V E : Type*}
    [Fintype V] [Nonempty V] [Fintype E]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    (M : V → E → ℝ) (wt : E → ℝ) (c : ℝ)
    (hs : 0 < ∑ j : E, wt j)
    (hc : ∀ j : E, ∑ v : V, M v j = c)
    (hδ_pos : ∀ v : V, 0 < kernelDegree M wt Measure.count v) :
    avgKernelDegree Measure.count (kernelDegree M wt Measure.count) ≤
      (∏ j : E, (∏ v : V,
        kernelDegree M wt Measure.count v ^ (M v j * wt j)) ^ c⁻¹) ^ (∑ j : E, wt j)⁻¹ := by
  rcases finite_count_pos_lt_top V with ⟨hμ_pos, hμ_fin⟩
  have hs_int : 0 < ∫ e, wt e ∂Measure.count := by simpa [integral_count] using hs
  have hc_ae : ∀ᵐ e ∂(Measure.count : Measure E),
      ∫ v, M v e ∂(Measure.count : Measure V) = c :=
    Eventually.of_forall fun e ↦ by simpa [integral_count] using hc e
  have hineq := productKernel_geometric_mean_ineq (μ := (Measure.count : Measure V))
    (τ := (Measure.count : Measure E)) M wt c hμ_pos hμ_fin hs_int Integrable.of_finite hc_ae
    (Eventually.of_forall hδ_pos) Integrable.of_finite
  exact hineq.trans_eq (finite_prod_rpow_eq_exp M wt c hδ_pos).symm

/-- **Equality characterization for the finite counting-measure geometric-mean inequality**:
equality holds if and only if `kernelDegree M wt Measure.count` is constant across `V`. -/
theorem productKernel_finite_geometric_mean_eq_iff {V E : Type*}
    [Fintype V] [Nonempty V] [Fintype E]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    (M : V → E → ℝ) (wt : E → ℝ) (c : ℝ)
    (hs : 0 < ∑ j : E, wt j)
    (hc : ∀ j : E, ∑ v : V, M v j = c)
    (hδ_pos : ∀ v : V, 0 < kernelDegree M wt Measure.count v) :
    (∏ j : E, (∏ v : V,
        kernelDegree M wt Measure.count v ^ (M v j * wt j)) ^ c⁻¹) ^ (∑ j : E, wt j)⁻¹ =
      avgKernelDegree Measure.count (kernelDegree M wt Measure.count) ↔
      ∀ v₁ v₂ : V, kernelDegree M wt Measure.count v₁ = kernelDegree M wt Measure.count v₂ := by
  rcases finite_count_pos_lt_top V with ⟨hμ_pos, hμ_fin⟩
  have hs_int : 0 < ∫ e, wt e ∂Measure.count := by simpa [integral_count] using hs
  have hc_ae : ∀ᵐ e ∂(Measure.count : Measure E),
      ∫ v, M v e ∂(Measure.count : Measure V) = c :=
    Eventually.of_forall fun e ↦ by simpa [integral_count] using hc e
  have heq := productKernel_geometric_mean_eq_iff (μ := (Measure.count : Measure V))
    (τ := (Measure.count : Measure E)) M wt c hμ_pos hμ_fin hs_int Integrable.of_finite hc_ae
    (Eventually.of_forall hδ_pos) Integrable.of_finite
  rw [finite_prod_rpow_eq_exp M wt c hδ_pos]
  refine heq.trans ?_
  have hae_iff : ∀ {P : V → Prop},
      (∀ᵐ v ∂(Measure.count : Measure V), P v) ↔ ∀ v : V, P v := by
    intro P
    constructor
    · intro hP v
      by_contra hnv
      have h0 : (Measure.count : Measure V) {v} = 0 :=
        measure_mono_null (Set.singleton_subset_iff.mpr hnv) (ae_iff.mp hP)
      simp at h0
    · exact fun hP ↦ Eventually.of_forall hP
  change (∀ᵐ v ∂(Measure.count : Measure V),
      kernelDegree M wt Measure.count v =
        avgKernelDegree Measure.count (kernelDegree M wt Measure.count)) ↔ _
  rw [hae_iff]
  constructor
  · intro hconst v₁ v₂
    exact (hconst v₁).trans (hconst v₂).symm
  · intro hpair v
    have hconst : kernelDegree M wt Measure.count = fun _ ↦ kernelDegree M wt Measure.count v :=
      funext fun w ↦ hpair w v
    rw [hconst, avgKernelDegree_const]

end GeometricMean

section PowerMean

private lemma mul_rpow_pred_eq_rpow {p t : ℝ} (hp : 1 ≤ p) (ht : 0 ≤ t) :
    t * t ^ (p - 1) = t ^ p := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hp_ne : p ≠ 0 := by linarith
    simp [Real.zero_rpow hp_ne]
  · calc
      t * t ^ (p - 1) = t ^ (1 : ℝ) * t ^ (p - 1) := by rw [Real.rpow_one]
      _ = t ^ (1 + (p - 1)) := (Real.rpow_add ht_pos 1 (p - 1)).symm
      _ = t ^ p := by ring_nf

private lemma convexOn_mul_rpow_pred {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t * t ^ (p - 1)) :=
  (convexOn_rpow hp).congr fun _ ht ↦ (mul_rpow_pred_eq_rpow hp ht).symm

private lemma strictConvexOn_mul_rpow_pred {p : ℝ} (hp : 1 < p) :
    StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t * t ^ (p - 1)) :=
  (strictConvexOn_rpow hp).congr fun _ ht ↦ (mul_rpow_pred_eq_rpow hp.le ht).symm

/-- **Product-form power-mean inequality**: for `1 ≤ p` and `μ`-a.e. nonnegative `δ`, the
normalized product integral of `δ(v) ^ (p - 1) * M(v, e) * wt(e)` equals
`s⁻¹ * ∫ v, δ(v) ^ p ∂μ` and is bounded below by `c * (avgKernelDegree μ δ) ^ (p - 1)`. -/
theorem productKernel_powerMean_product_ineq {V E : Type*}
    [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    (M : V → E → ℝ) (wt : E → ℝ) (c p : ℝ)
    (hp : 1 ≤ p)
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun q : V × E ↦ M q.1 q.2 * wt q.2) (μ.prod τ))
    (hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hδ_nn : ∀ᵐ v ∂μ, 0 ≤ kernelDegree M wt τ v)
    (hφMwt : Integrable (fun q : V × E ↦
      kernelDegree M wt τ q.1 ^ (p - 1) * M q.1 q.2 * wt q.2) (μ.prod τ)) :
    (∫ e, wt e ∂τ)⁻¹ *
        ∫ q : V × E, kernelDegree M wt τ q.1 ^ (p - 1) * M q.1 q.2 * wt q.2 ∂(μ.prod τ) =
        (∫ e, wt e ∂τ)⁻¹ * ∫ v, kernelDegree M wt τ v ^ p ∂μ ∧
      c * avgKernelDegree μ (kernelDegree M wt τ) ^ (p - 1) ≤
        (∫ e, wt e ∂τ)⁻¹ * ∫ v, kernelDegree M wt τ v ^ p ∂μ := by
  have hfin : IsFiniteMeasure μ := ⟨hμ_fin⟩
  have h_id : (∫ e, wt e ∂τ)⁻¹ *
      ∫ q : V × E, kernelDegree M wt τ q.1 ^ (p - 1) * M q.1 q.2 * wt q.2 ∂(μ.prod τ) =
      (∫ e, wt e ∂τ)⁻¹ * ∫ v, kernelDegree M wt τ v ^ p ∂μ := by
    rw [integral_prod_mul_kernelDegree (φ := fun t : ℝ ↦ t ^ (p - 1)) hφMwt]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hδ_nn] with v hv
    exact mul_rpow_pred_eq_rpow hp hv
  have hjen := productKernel_jensen_ineq M wt (Set.Ici 0) (fun t : ℝ ↦ t ^ (p - 1)) c
    hμ_pos hμ_fin hs hMwt hc hδ_nn hφMwt (convexOn_mul_rpow_pred hp)
  exact ⟨h_id, h_id ▸ hjen⟩

/-- **Marginal power-mean inequality**: for `1 ≤ p` and `μ`-a.e. nonnegative
`δ = kernelDegree M wt τ`,
`avgKernelDegree μ δ ≤ ((μ.real Set.univ)⁻¹ * ∫ v, δ v ^ p ∂μ) ^ (1 / p)`. -/
theorem productKernel_powerMean_marginal_ineq {V E : Type*}
    [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    (M : V → E → ℝ) (wt : E → ℝ) (c p : ℝ)
    (hp : 1 ≤ p)
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun q : V × E ↦ M q.1 q.2 * wt q.2) (μ.prod τ))
    (hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hδ_nn : ∀ᵐ v ∂μ, 0 ≤ kernelDegree M wt τ v)
    (hφMwt : Integrable (fun q : V × E ↦
      kernelDegree M wt τ q.1 ^ (p - 1) * M q.1 q.2 * wt q.2) (μ.prod τ)) :
    avgKernelDegree μ (kernelDegree M wt τ) ≤
      ((μ.real Set.univ)⁻¹ * ∫ v, kernelDegree M wt τ v ^ p ∂μ) ^ (1 / p) := by
  have havg_nn : 0 ≤ avgKernelDegree μ (kernelDegree M wt τ) :=
    avgKernelDegree_nonneg_of_ae hδ_nn
  have hp_pos : 0 < p := by linarith
  have h_rhs_nn : 0 ≤ (μ.real Set.univ)⁻¹ * ∫ v, kernelDegree M wt τ v ^ p ∂μ := by
    refine mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg_of_ae ?_)
    filter_upwards [hδ_nn] with v hv
    exact Real.rpow_nonneg hv p
  rcases eq_or_lt_of_le havg_nn with havg0 | havg_pos
  · rw [← havg0]
    exact Real.rpow_nonneg h_rhs_nn (1 / p)
  · have hμ_real_pos : 0 < μ.real Set.univ := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos hμ_pos.ne' hμ_fin.ne
    have hprod := (productKernel_powerMean_product_ineq M wt c p hp hμ_pos hμ_fin hs hMwt hc
      hδ_nn hφMwt).2
    have havg_eq := avgKernelDegree_eq hμ_pos hμ_fin hMwt hc
    have hc_mul : c * avgKernelDegree μ (kernelDegree M wt τ) ^ (p - 1) =
        (μ.real Set.univ / ∫ e, wt e ∂τ) * avgKernelDegree μ (kernelDegree M wt τ) ^ p := by
      have hc_eq : c =
          avgKernelDegree μ (kernelDegree M wt τ) * μ.real Set.univ / (∫ e, wt e ∂τ) := by
        rw [havg_eq]
        field_simp [hμ_real_pos.ne', hs.ne']
      rw [hc_eq]
      calc
        avgKernelDegree μ (kernelDegree M wt τ) * μ.real Set.univ / (∫ e, wt e ∂τ) *
            avgKernelDegree μ (kernelDegree M wt τ) ^ (p - 1)
          = (μ.real Set.univ / ∫ e, wt e ∂τ) *
              (avgKernelDegree μ (kernelDegree M wt τ) *
                avgKernelDegree μ (kernelDegree M wt τ) ^ (p - 1)) := by ring
        _ = (μ.real Set.univ / ∫ e, wt e ∂τ) * avgKernelDegree μ (kernelDegree M wt τ) ^ p := by
              rw [mul_rpow_pred_eq_rpow hp havg_nn]
    rw [hc_mul] at hprod
    have hscale_pos : 0 < (∫ e, wt e ∂τ) / μ.real Set.univ := div_pos hs hμ_real_pos
    have hpow_le : avgKernelDegree μ (kernelDegree M wt τ) ^ p ≤
        (μ.real Set.univ)⁻¹ * ∫ v, kernelDegree M wt τ v ^ p ∂μ := by
      have hmul := mul_le_mul_of_nonneg_left hprod hscale_pos.le
      calc
        avgKernelDegree μ (kernelDegree M wt τ) ^ p
          = ((∫ e, wt e ∂τ) / μ.real Set.univ) *
              ((μ.real Set.univ / ∫ e, wt e ∂τ) *
                avgKernelDegree μ (kernelDegree M wt τ) ^ p) := by
              field_simp [hs.ne', hμ_real_pos.ne']
        _ ≤ ((∫ e, wt e ∂τ) / μ.real Set.univ) *
              ((∫ e, wt e ∂τ)⁻¹ * ∫ v, kernelDegree M wt τ v ^ p ∂μ) := hmul
        _ = (μ.real Set.univ)⁻¹ * ∫ v, kernelDegree M wt τ v ^ p ∂μ := by
              field_simp [hs.ne', hμ_real_pos.ne']
    have hroot := Real.rpow_le_rpow (Real.rpow_nonneg havg_nn p) hpow_le
      (one_div_nonneg.mpr hp_pos.le)
    rwa [← Real.rpow_mul havg_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hroot

/-- **Equality characterization for the marginal power-mean inequality**: for `1 < p`, equality
holds if and only if `kernelDegree M wt τ` is `μ`-a.e. constant equal to
`avgKernelDegree μ (kernelDegree M wt τ)`. -/
theorem productKernel_powerMean_marginal_eq_iff {V E : Type*}
    [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    (M : V → E → ℝ) (wt : E → ℝ) (c p : ℝ)
    (hp : 1 < p)
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun q : V × E ↦ M q.1 q.2 * wt q.2) (μ.prod τ))
    (hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hδ_nn : ∀ᵐ v ∂μ, 0 ≤ kernelDegree M wt τ v)
    (hφMwt : Integrable (fun q : V × E ↦
      kernelDegree M wt τ q.1 ^ (p - 1) * M q.1 q.2 * wt q.2) (μ.prod τ)) :
    ((μ.real Set.univ)⁻¹ * ∫ v, kernelDegree M wt τ v ^ p ∂μ) ^ (1 / p) =
        avgKernelDegree μ (kernelDegree M wt τ) ↔
      kernelDegree M wt τ =ᵐ[μ] Function.const V (avgKernelDegree μ (kernelDegree M wt τ)) := by
  have hfin : IsFiniteMeasure μ := ⟨hμ_fin⟩
  have hp_pos : 0 < p := by linarith
  have hμ_real_pos : 0 < μ.real Set.univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hμ_pos.ne' hμ_fin.ne
  have havg_nn : 0 ≤ avgKernelDegree μ (kernelDegree M wt τ) :=
    avgKernelDegree_nonneg_of_ae hδ_nn
  have h_rhs_nn : 0 ≤ (μ.real Set.univ)⁻¹ * ∫ v, kernelDegree M wt τ v ^ p ∂μ := by
    refine mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg_of_ae ?_)
    filter_upwards [hδ_nn] with v hv
    exact Real.rpow_nonneg hv p
  have heq_jen := productKernel_jensen_eq_iff M wt (Set.Ici 0) (fun t : ℝ ↦ t ^ (p - 1)) c
    hμ_pos hμ_fin hs hMwt hc hδ_nn hφMwt (strictConvexOn_mul_rpow_pred hp)
  have h_id : (∫ e, wt e ∂τ)⁻¹ *
      ∫ q : V × E, kernelDegree M wt τ q.1 ^ (p - 1) * M q.1 q.2 * wt q.2 ∂(μ.prod τ) =
      (∫ e, wt e ∂τ)⁻¹ * ∫ v, kernelDegree M wt τ v ^ p ∂μ :=
    (productKernel_powerMean_product_ineq M wt c p hp.le hμ_pos hμ_fin hs hMwt hc
      hδ_nn hφMwt).1
  have havg_eq := avgKernelDegree_eq hμ_pos hμ_fin hMwt hc
  have hc_mul : c * avgKernelDegree μ (kernelDegree M wt τ) ^ (p - 1) =
      (μ.real Set.univ / ∫ e, wt e ∂τ) * avgKernelDegree μ (kernelDegree M wt τ) ^ p := by
    have hc_eq : c =
        avgKernelDegree μ (kernelDegree M wt τ) * μ.real Set.univ / (∫ e, wt e ∂τ) := by
      rw [havg_eq]
      field_simp [hμ_real_pos.ne', hs.ne']
    rw [hc_eq]
    calc
      avgKernelDegree μ (kernelDegree M wt τ) * μ.real Set.univ / (∫ e, wt e ∂τ) *
          avgKernelDegree μ (kernelDegree M wt τ) ^ (p - 1)
        = (μ.real Set.univ / ∫ e, wt e ∂τ) *
            (avgKernelDegree μ (kernelDegree M wt τ) *
              avgKernelDegree μ (kernelDegree M wt τ) ^ (p - 1)) := by ring
      _ = (μ.real Set.univ / ∫ e, wt e ∂τ) * avgKernelDegree μ (kernelDegree M wt τ) ^ p := by
            rw [mul_rpow_pred_eq_rpow hp.le havg_nn]
  rw [h_id, hc_mul] at heq_jen
  refine Iff.trans ?_ heq_jen
  constructor
  · intro h
    have hp_pow := congrArg (fun x : ℝ ↦ x ^ p) h
    rw [← Real.rpow_mul h_rhs_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hp_pow
    have h' := congrArg (fun x : ℝ ↦ (μ.real Set.univ / ∫ e, wt e ∂τ) * x) hp_pow
    calc
      (∫ e, wt e ∂τ)⁻¹ * ∫ v, kernelDegree M wt τ v ^ p ∂μ
        = (μ.real Set.univ / ∫ e, wt e ∂τ) *
            ((μ.real Set.univ)⁻¹ * ∫ v, kernelDegree M wt τ v ^ p ∂μ) := by
            field_simp [hs.ne', hμ_real_pos.ne']
      _ = (μ.real Set.univ / ∫ e, wt e ∂τ) * avgKernelDegree μ (kernelDegree M wt τ) ^ p := h'
  · intro h
    have hscale_ne : μ.real Set.univ / ∫ e, wt e ∂τ ≠ 0 := (div_pos hμ_real_pos hs).ne'
    have hpow_eq : (μ.real Set.univ)⁻¹ * ∫ v, kernelDegree M wt τ v ^ p ∂μ =
        avgKernelDegree μ (kernelDegree M wt τ) ^ p := by
      apply mul_left_cancel₀ hscale_ne
      calc
        (μ.real Set.univ / ∫ e, wt e ∂τ) *
            ((μ.real Set.univ)⁻¹ * ∫ v, kernelDegree M wt τ v ^ p ∂μ)
          = (∫ e, wt e ∂τ)⁻¹ * ∫ v, kernelDegree M wt τ v ^ p ∂μ := by
              field_simp [hs.ne', hμ_real_pos.ne']
        _ = (μ.real Set.univ / ∫ e, wt e ∂τ) * avgKernelDegree μ (kernelDegree M wt τ) ^ p := h
    rw [hpow_eq, ← Real.rpow_mul havg_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

end PowerMean

section LebesgueInterval

/-- **Tonelli product integrability on intervals `[a, b] × [α, β]`**: if `M ≥ 0` is measurable,
integrable in `v` on `[a, b]` for a.e. `e ∈ [α, β]` with constant integral `c`, and `wt ≥ 0` is
integrable on `[α, β]`, then `(v, e) ↦ M v e * wt e` is integrable on `[a, b] × [α, β]`. -/
theorem productKernel_lebesgue_interval_prod_integrable
    {a b α β : ℝ} (M : ℝ → ℝ → ℝ) (wt : ℝ → ℝ) (c : ℝ)
    (hM_meas : Measurable (Function.uncurry M))
    (hM_nn : ∀ v ∈ Set.Icc a b, ∀ e ∈ Set.Icc α β, 0 ≤ M v e)
    (hM_int : ∀ᵐ e ∂(volume.restrict (Set.Icc α β)),
      IntegrableOn (fun v ↦ M v e) (Set.Icc a b) volume)
    (hc : ∀ᵐ e ∂(volume.restrict (Set.Icc α β)), ∫ v in Set.Icc a b, M v e ∂volume = c)
    (hwt_nn : ∀ e ∈ Set.Icc α β, 0 ≤ wt e)
    (hwt_int : IntegrableOn wt (Set.Icc α β) volume) :
    IntegrableOn (fun p : ℝ × ℝ ↦ M p.1 p.2 * wt p.2) (Set.Icc a b ×ˢ Set.Icc α β) volume := by
  let μ : Measure ℝ := volume.restrict (Set.Icc a b)
  let τ : Measure ℝ := volume.restrict (Set.Icc α β)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  by_cases hτ : τ = 0
  · rw [show volume.restrict (Set.Icc α β) = τ from rfl, hτ, Measure.prod_zero]
    exact integrable_zero_measure
  · have : (ae τ).NeBot := ae_neBot.mpr hτ
    have hfin_μ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
    have hfin_τ : IsFiniteMeasure τ := ⟨by simp [τ]⟩
    have hm_prod : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ M p.1 p.2 * wt p.2) (μ.prod τ) :=
      (hM_meas.aestronglyMeasurable).mul hwt_int.aestronglyMeasurable.comp_snd
    have hfin : HasFiniteIntegral (fun p : ℝ × ℝ ↦ M p.1 p.2 * wt p.2) (μ.prod τ) := by
      rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hm_prod.aemeasurable.eNorm]
      have hinner_ae : (fun e ↦ ∫⁻ v, ‖M v e * wt e‖ₑ ∂μ) =ᵐ[τ]
          fun e ↦ ENNReal.ofReal c * ‖wt e‖ₑ := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, hM_int, hc] with e he he_int he_c
        have h_eq : (fun v ↦ ‖M v e * wt e‖ₑ) =ᵐ[μ]
            fun v ↦ ENNReal.ofReal (M v e) * ‖wt e‖ₑ := by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
          rw [Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (mul_nonneg (hM_nn v hv e he) (hwt_nn e he)),
            ENNReal.ofReal_mul (hM_nn v hv e he), Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (hwt_nn e he)]
        have hM_nn_μ : ∀ᵐ v ∂μ, 0 ≤ M v e :=
          (ae_restrict_mem measurableSet_Icc).mono fun v hv ↦ hM_nn v hv e he
        rw [lintegral_congr_ae h_eq, MeasureTheory.lintegral_mul_const' _ _ eNorm_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal he_int hM_nn_μ, he_c]
      rw [lintegral_congr_ae hinner_ae,
        MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hwt_int.2
    exact ⟨hm_prod, hfin⟩

private lemma lebesgue_interval_setup
    {a b α β : ℝ} (M : ℝ → ℝ → ℝ) (wt : ℝ → ℝ) (φ : ℝ → ℝ) (c : ℝ)
    (hab : a < b)
    (hM_meas : Measurable (Function.uncurry M))
    (hM_nn : ∀ v ∈ Set.Icc a b, ∀ e ∈ Set.Icc α β, 0 ≤ M v e)
    (hM_int : ∀ᵐ e ∂(volume.restrict (Set.Icc α β)),
      IntegrableOn (fun v ↦ M v e) (Set.Icc a b) volume)
    (hc : ∀ᵐ e ∂(volume.restrict (Set.Icc α β)), ∫ v in Set.Icc a b, M v e ∂volume = c)
    (hwt_nn : ∀ e ∈ Set.Icc α β, 0 ≤ wt e)
    (hwt_int : IntegrableOn wt (Set.Icc α β) volume)
    (hφδ_int : IntegrableOn
      (fun v ↦ φ (kernelDegree M wt (volume.restrict (Set.Icc α β)) v) *
        kernelDegree M wt (volume.restrict (Set.Icc α β)) v)
      (Set.Icc a b) volume) :
    let μ : Measure ℝ := volume.restrict (Set.Icc a b)
    let τ : Measure ℝ := volume.restrict (Set.Icc α β)
    0 < μ Set.univ ∧ μ Set.univ < ⊤ ∧ μ.real Set.univ = b - a ∧
      Integrable (fun p : ℝ × ℝ ↦ M p.1 p.2 * wt p.2) (μ.prod τ) ∧
      Integrable (fun p : ℝ × ℝ ↦
        φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2) (μ.prod τ) := by
  intro μ τ
  have hfin_μ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hfin_τ : IsFiniteMeasure τ := ⟨by simp [τ]⟩
  have hμ_real : μ.real Set.univ = b - a := by
    rw [measureReal_def, show μ Set.univ = volume (Set.Icc a b) by simp [μ],
      Real.volume_Icc, ENNReal.toReal_ofReal (sub_pos.mpr hab).le]
  have hμ_pos : 0 < μ Set.univ := by
    rw [show μ Set.univ = volume (Set.Icc a b) by simp [μ], Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hμ_fin : μ Set.univ < ⊤ := hfin_μ.measure_univ_lt_top
  have hMwt : Integrable (fun p : ℝ × ℝ ↦ M p.1 p.2 * wt p.2) (μ.prod τ) := by
    have h := productKernel_lebesgue_interval_prod_integrable M wt c hM_meas hM_nn hM_int hc
      hwt_nn hwt_int
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  have hδ_int : Integrable (kernelDegree M wt τ) μ := integrable_kernelDegree hMwt
  have hδ_nn : ∀ v ∈ Set.Icc a b, 0 ≤ kernelDegree M wt τ v := fun v hv ↦
    kernelDegree_nonneg_of_ae
      ((ae_restrict_mem measurableSet_Icc).mono fun e he ↦
        mul_nonneg (hM_nn v hv e he) (hwt_nn e he))
  have h_zero_ae : ∀ᵐ p : ℝ × ℝ ∂(μ.prod τ),
      kernelDegree M wt τ p.1 = 0 → M p.1 p.2 * wt p.2 = 0 := by
    let δ' : ℝ → ℝ := hδ_int.aestronglyMeasurable.mk (kernelDegree M wt τ)
    have hδ'_meas : Measurable δ' := hδ_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hδ_eq_δ' : kernelDegree M wt τ =ᵐ[μ] δ' := hδ_int.aestronglyMeasurable.ae_eq_mk
    let S' : Set ℝ := {v : ℝ | δ' v = 0}
    have hS'_meas : MeasurableSet S' := hδ'_meas (measurableSet_singleton 0)
    let ind : ℝ × ℝ → ℝ := fun p ↦ S'.indicator (fun _ ↦ (1 : ℝ)) p.1 * (M p.1 p.2 * wt p.2)
    have hind_int : Integrable ind (μ.prod τ) := by
      refine Integrable.bdd_mul (c := (1 : ℝ)) hMwt ?_ (Eventually.of_forall fun p ↦ ?_)
      · exact ((measurable_const.indicator hS'_meas).comp measurable_fst).aestronglyMeasurable
      · by_cases hp : p.1 ∈ S'
        · simp [hp]
        · simp [hp]
    have hind_zero : ∫ p : ℝ × ℝ, ind p ∂(μ.prod τ) = 0 := by
      rw [integral_prod ind hind_int]
      have hinner : (fun v ↦ ∫ e, ind (v, e) ∂τ) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hδ_eq_δ'] with v hv
        dsimp only [ind]
        rw [integral_const_mul, ← kernelDegree_def]
        by_cases hvS : v ∈ S'
        · have hv0 : kernelDegree M wt τ v = 0 := by
            rw [hv]
            exact hvS
          simp [hv0]
        · simp [hvS]
      rw [integral_congr_ae hinner, integral_zero]
    have hind_nn : 0 ≤ᵐ[μ.prod τ] ind := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)] with p hp1 hp2
      dsimp only [ind]
      exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        (mul_nonneg (hM_nn p.1 hp1 p.2 hp2) (hwt_nn p.2 hp2))
    have hind_ae := (integral_eq_zero_iff_of_nonneg_ae hind_nn hind_int).mp hind_zero
    filter_upwards [hind_ae, Measure.quasiMeasurePreserving_fst.ae hδ_eq_δ'] with p hp hpδ
    intro hp0
    have hpS : p.1 ∈ S' := by
      change δ' p.1 = 0
      rw [← hpδ, hp0]
    simpa [ind, hpS] using hp
  have hφMwt_ae_eq : (fun p : ℝ × ℝ ↦ φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2) =ᵐ[μ.prod τ]
      fun p : ℝ × ℝ ↦
        ((φ (kernelDegree M wt τ p.1) * kernelDegree M wt τ p.1) / kernelDegree M wt τ p.1) *
          (M p.1 p.2 * wt p.2) := by
    filter_upwards [h_zero_ae] with p hp0
    by_cases hδ0 : kernelDegree M wt τ p.1 = 0
    · rw [hδ0, mul_assoc, hp0 hδ0, mul_zero, mul_zero]
    · field_simp [hδ0]
  have hm_φ : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2) (μ.prod τ) := by
    have hm_inv : AEStronglyMeasurable (fun v ↦ (kernelDegree M wt τ v)⁻¹) μ :=
      hδ_int.aestronglyMeasurable.aemeasurable.inv.aestronglyMeasurable
    have hm_ratio : AEStronglyMeasurable
        (fun v ↦ (φ (kernelDegree M wt τ v) * kernelDegree M wt τ v) / kernelDegree M wt τ v) μ :=
      (hφδ_int.aestronglyMeasurable.mul hm_inv).congr
        (Eventually.of_forall fun v ↦ (div_eq_mul_inv _ _).symm)
    exact (hm_ratio.comp_fst.mul hMwt.aestronglyMeasurable).congr hφMwt_ae_eq.symm
  have hfin_φ : HasFiniteIntegral
      (fun p : ℝ × ℝ ↦ φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2) (μ.prod τ) := by
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm_φ.aemeasurable.eNorm]
    have houter_ae : (fun v ↦ ∫⁻ e, ‖φ (kernelDegree M wt τ v) * M v e * wt e‖ₑ ∂τ) =ᵐ[μ]
        fun v ↦ ‖φ (kernelDegree M wt τ v) * kernelDegree M wt τ v‖ₑ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hMwt.prod_right_ae] with v hv hv_int
      have h_eq : (fun e ↦ ‖φ (kernelDegree M wt τ v) * M v e * wt e‖ₑ) =ᵐ[τ]
          fun e ↦ ‖φ (kernelDegree M wt τ v)‖ₑ * ENNReal.ofReal (M v e * wt e) := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with e he
        rw [mul_assoc, eNorm_mul]
        congr 1
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (hM_nn v hv e he) (hwt_nn e he))]
      have h_nn_τ : ∀ᵐ e ∂τ, 0 ≤ M v e * wt e :=
        (ae_restrict_mem measurableSet_Icc).mono fun e he ↦
          mul_nonneg (hM_nn v hv e he) (hwt_nn e he)
      rw [lintegral_congr_ae h_eq, MeasureTheory.lintegral_const_mul' _ _ eNorm_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal hv_int h_nn_τ, ← kernelDegree_def, eNorm_mul]
      congr 1
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hδ_nn v hv)]
    rw [lintegral_congr_ae houter_ae]
    exact hφδ_int.2
  exact ⟨hμ_pos, hμ_fin, hμ_real, hMwt, ⟨hm_φ, hfin_φ⟩⟩

/-- **Lebesgue interval specialization**: on `[a, b] × [α, β]` with `a < b`, `M ≥ 0` measurable
on `[a, b] × [α, β]` with `∫_a^b M(v, e) dv = c` a.e. on `[α, β]`, `wt ≥ 0` integrable on
`[α, β]` with `s > 0`, `δ(v) = ∫_α^β M(v, e) wt(e) de ∈ I` a.e., `φ(δ) * δ` integrable on
`[a, b]`, and `t ↦ t * φ t` convex on `I`, we have
`c * φ ((b - a)⁻¹ * ∫ v in Icc a b, δ v) ≤ s⁻¹ * ∫ v in Icc a b, φ (δ v) * δ v`. -/
theorem productKernel_lebesgue_interval_ineq
    {a b α β : ℝ} (M : ℝ → ℝ → ℝ) (wt : ℝ → ℝ) (I : Set ℝ) (φ : ℝ → ℝ) (c : ℝ)
    (hab : a < b)
    (hM_meas : Measurable (Function.uncurry M))
    (hM_nn : ∀ v ∈ Set.Icc a b, ∀ e ∈ Set.Icc α β, 0 ≤ M v e)
    (hM_int : ∀ᵐ e ∂(volume.restrict (Set.Icc α β)),
      IntegrableOn (fun v ↦ M v e) (Set.Icc a b) volume)
    (hc : ∀ᵐ e ∂(volume.restrict (Set.Icc α β)), ∫ v in Set.Icc a b, M v e ∂volume = c)
    (hwt_nn : ∀ e ∈ Set.Icc α β, 0 ≤ wt e)
    (hwt_int : IntegrableOn wt (Set.Icc α β) volume)
    (hs : 0 < ∫ e in Set.Icc α β, wt e ∂volume)
    (hδI : ∀ᵐ v ∂(volume.restrict (Set.Icc a b)),
      kernelDegree M wt (volume.restrict (Set.Icc α β)) v ∈ I)
    (hφδ_int : IntegrableOn
      (fun v ↦ φ (kernelDegree M wt (volume.restrict (Set.Icc α β)) v) *
        kernelDegree M wt (volume.restrict (Set.Icc α β)) v)
      (Set.Icc a b) volume)
    (hf : ConvexOn ℝ I (fun t ↦ t * φ t)) :
    c * φ ((b - a)⁻¹ *
        ∫ v in Set.Icc a b, kernelDegree M wt (volume.restrict (Set.Icc α β)) v ∂volume) ≤
      (∫ e in Set.Icc α β, wt e ∂volume)⁻¹ *
        ∫ v in Set.Icc a b,
          φ (kernelDegree M wt (volume.restrict (Set.Icc α β)) v) *
            kernelDegree M wt (volume.restrict (Set.Icc α β)) v ∂volume := by
  let μ : Measure ℝ := volume.restrict (Set.Icc a b)
  let τ : Measure ℝ := volume.restrict (Set.Icc α β)
  have hfin_τ : IsFiniteMeasure τ := ⟨by simp [τ]⟩
  rcases lebesgue_interval_setup M wt φ c hab hM_meas hM_nn hM_int hc hwt_nn hwt_int hφδ_int with
    ⟨hμ_pos, hμ_fin, hμ_real, hMwt, hφMwt⟩
  have hjen := productKernel_jensen_ineq (μ := μ) (τ := τ) M wt I φ c
    hμ_pos hμ_fin hs hMwt hc hδI hφMwt hf
  rw [avgKernelDegree_def, hμ_real, integral_prod_mul_kernelDegree hφMwt] at hjen
  refine hjen.trans_eq ?_
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun v ↦ mul_comm _ _)

/-- **Equality characterization for the Lebesgue interval specialization**: when `t ↦ t * φ t` is
strictly convex on `I`, equality holds if and only if `δ` is a.e. equal on `[a, b]` to
`(b - a)⁻¹ * ∫ v in Icc a b, δ v`. -/
theorem productKernel_lebesgue_interval_eq_iff
    {a b α β : ℝ} (M : ℝ → ℝ → ℝ) (wt : ℝ → ℝ) (I : Set ℝ) (φ : ℝ → ℝ) (c : ℝ)
    (hab : a < b)
    (hM_meas : Measurable (Function.uncurry M))
    (hM_nn : ∀ v ∈ Set.Icc a b, ∀ e ∈ Set.Icc α β, 0 ≤ M v e)
    (hM_int : ∀ᵐ e ∂(volume.restrict (Set.Icc α β)),
      IntegrableOn (fun v ↦ M v e) (Set.Icc a b) volume)
    (hc : ∀ᵐ e ∂(volume.restrict (Set.Icc α β)), ∫ v in Set.Icc a b, M v e ∂volume = c)
    (hwt_nn : ∀ e ∈ Set.Icc α β, 0 ≤ wt e)
    (hwt_int : IntegrableOn wt (Set.Icc α β) volume)
    (hs : 0 < ∫ e in Set.Icc α β, wt e ∂volume)
    (hδI : ∀ᵐ v ∂(volume.restrict (Set.Icc a b)),
      kernelDegree M wt (volume.restrict (Set.Icc α β)) v ∈ I)
    (hφδ_int : IntegrableOn
      (fun v ↦ φ (kernelDegree M wt (volume.restrict (Set.Icc α β)) v) *
        kernelDegree M wt (volume.restrict (Set.Icc α β)) v)
      (Set.Icc a b) volume)
    (hf : StrictConvexOn ℝ I (fun t ↦ t * φ t)) :
    (∫ e in Set.Icc α β, wt e ∂volume)⁻¹ *
        ∫ v in Set.Icc a b,
          φ (kernelDegree M wt (volume.restrict (Set.Icc α β)) v) *
            kernelDegree M wt (volume.restrict (Set.Icc α β)) v ∂volume =
      c * φ ((b - a)⁻¹ *
        ∫ v in Set.Icc a b, kernelDegree M wt (volume.restrict (Set.Icc α β)) v ∂volume) ↔
      kernelDegree M wt (volume.restrict (Set.Icc α β)) =ᵐ[volume.restrict (Set.Icc a b)]
        Function.const ℝ ((b - a)⁻¹ *
          ∫ v in Set.Icc a b, kernelDegree M wt (volume.restrict (Set.Icc α β)) v ∂volume) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc a b)
  let τ : Measure ℝ := volume.restrict (Set.Icc α β)
  have hfin_τ : IsFiniteMeasure τ := ⟨by simp [τ]⟩
  rcases lebesgue_interval_setup M wt φ c hab hM_meas hM_nn hM_int hc hwt_nn hwt_int hφδ_int with
    ⟨hμ_pos, hμ_fin, hμ_real, hMwt, hφMwt⟩
  have heq := productKernel_jensen_eq_iff (μ := μ) (τ := τ) M wt I φ c
    hμ_pos hμ_fin hs hMwt hc hδI hφMwt hf
  rw [avgKernelDegree_def, hμ_real, integral_prod_mul_kernelDegree hφMwt] at heq
  have hint_comm : (∫ v in Set.Icc a b,
        φ (kernelDegree M wt τ v) * kernelDegree M wt τ v ∂volume) =
      ∫ v in Set.Icc a b, kernelDegree M wt τ v * φ (kernelDegree M wt τ v) ∂volume :=
    integral_congr_ae (Eventually.of_forall fun v ↦ mul_comm _ _)
  rwa [← hint_comm] at heq

end LebesgueInterval

section ErasureWeight

/-- Modified weight function zeroing out erased coordinates `e ∈ E₀` and preserving `wt e` on
`E₀ᶜ`. -/
noncomputable def erasureWeight {E : Type*} (wt : E → ℝ) (E₀ : Set E) (e : E) : ℝ :=
  E₀ᶜ.indicator wt e

/-- Definitional unfolding of `Papers.arxiv_2603_06241.erasureWeight`. -/
theorem erasureWeight_def {E : Type*} (wt : E → ℝ) (E₀ : Set E) (e : E) :
    erasureWeight wt E₀ e = E₀ᶜ.indicator wt e := rfl

@[simp]
theorem erasureWeight_of_mem {E : Type*} (wt : E → ℝ) {E₀ : Set E} {e : E} (he : e ∈ E₀) :
    erasureWeight wt E₀ e = 0 :=
  Set.indicator_of_notMem (by simpa using he) wt

@[simp]
theorem erasureWeight_of_notMem {E : Type*} (wt : E → ℝ) {E₀ : Set E} {e : E} (he : e ∉ E₀) :
    erasureWeight wt E₀ e = wt e :=
  Set.indicator_of_mem (by simpa using he) wt

@[simp]
theorem erasureWeight_empty {E : Type*} (wt : E → ℝ) :
    erasureWeight wt (∅ : Set E) = wt := by
  ext e
  simp

@[simp]
theorem erasureWeight_univ {E : Type*} (wt : E → ℝ) :
    erasureWeight wt (Set.univ : Set E) = 0 := by
  ext e
  simp

/-- Piecewise-if representation of `Papers.arxiv_2603_06241.erasureWeight`. -/
theorem erasureWeight_eq_ite {E : Type*} (wt : E → ℝ) (E₀ : Set E)
    [DecidablePred (· ∈ E₀)] (e : E) :
    erasureWeight wt E₀ e = if e ∈ E₀ then 0 else wt e := by
  by_cases he : e ∈ E₀
  · simp [he]
  · simp [he]

/-- Product integrability of `M v e * erasureWeight wt E₀ e` inherited from `M v e * wt e` when
`E₀` is measurable. -/
theorem integrable_mul_erasureWeight {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} {M : V → E → ℝ} {wt : E → ℝ} {E₀ : Set E}
    (hE₀ : MeasurableSet E₀)
    (hMwt : Integrable (fun p : V × E ↦ M p.1 p.2 * wt p.2) (μ.prod τ)) :
    Integrable (fun p : V × E ↦ M p.1 p.2 * erasureWeight wt E₀ p.2) (μ.prod τ) := by
  have hind : (fun p : V × E ↦ M p.1 p.2 * erasureWeight wt E₀ p.2) =
      (Set.univ ×ˢ E₀ᶜ).indicator (fun p : V × E ↦ M p.1 p.2 * wt p.2) := by
    ext p
    by_cases hp : p.2 ∈ E₀
    · simp [hp]
    · simp [hp]
  rw [hind]
  exact hMwt.indicator (MeasurableSet.univ.prod hE₀.compl)

/-- **Erasure-weighted kernel Jensen inequality**: applying the product-measure kernel Jensen
inequality to the modified weight `erasureWeight wt E₀` on non-erased coordinates `E \ E₀`. -/
theorem productKernel_erasureWeight_ineq {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    (M : V → E → ℝ) (wt : E → ℝ) (E₀ : Set E) (I : Set ℝ) (φ : ℝ → ℝ) (c : ℝ)
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hs₀ : 0 < ∫ e, erasureWeight wt E₀ e ∂τ)
    (hMwt₀ : Integrable (fun p : V × E ↦ M p.1 p.2 * erasureWeight wt E₀ p.2) (μ.prod τ))
    (hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hδ₀I : ∀ᵐ v ∂μ, kernelDegree M (erasureWeight wt E₀) τ v ∈ I)
    (hφMwt₀ : Integrable
      (fun p : V × E ↦
        φ (kernelDegree M (erasureWeight wt E₀) τ p.1) * M p.1 p.2 * erasureWeight wt E₀ p.2)
      (μ.prod τ))
    (hf : ConvexOn ℝ I (fun t ↦ t * φ t)) :
    c * φ (avgKernelDegree μ (kernelDegree M (erasureWeight wt E₀) τ)) ≤
      (∫ e, erasureWeight wt E₀ e ∂τ)⁻¹ *
        ∫ p : V × E,
          φ (kernelDegree M (erasureWeight wt E₀) τ p.1) * M p.1 p.2 * erasureWeight wt E₀ p.2
          ∂(μ.prod τ) :=
  productKernel_jensen_ineq M (erasureWeight wt E₀) I φ c
    hμ_pos hμ_fin hs₀ hMwt₀ hc hδ₀I hφMwt₀ hf

/-- **Equality characterization for the erasure-weighted kernel Jensen inequality**
(average-constant form): equality holds under strict convexity if and only if `δ₀` is `μ`-a.e.
equal to `avgKernelDegree μ δ₀`. -/
theorem productKernel_erasureWeight_eq_avg_iff {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    (M : V → E → ℝ) (wt : E → ℝ) (E₀ : Set E) (I : Set ℝ) (φ : ℝ → ℝ) (c : ℝ)
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hs₀ : 0 < ∫ e, erasureWeight wt E₀ e ∂τ)
    (hMwt₀ : Integrable (fun p : V × E ↦ M p.1 p.2 * erasureWeight wt E₀ p.2) (μ.prod τ))
    (hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hδ₀I : ∀ᵐ v ∂μ, kernelDegree M (erasureWeight wt E₀) τ v ∈ I)
    (hφMwt₀ : Integrable
      (fun p : V × E ↦
        φ (kernelDegree M (erasureWeight wt E₀) τ p.1) * M p.1 p.2 * erasureWeight wt E₀ p.2)
      (μ.prod τ))
    (hf : StrictConvexOn ℝ I (fun t ↦ t * φ t)) :
    (∫ e, erasureWeight wt E₀ e ∂τ)⁻¹ *
        ∫ p : V × E,
          φ (kernelDegree M (erasureWeight wt E₀) τ p.1) * M p.1 p.2 * erasureWeight wt E₀ p.2
          ∂(μ.prod τ) =
      c * φ (avgKernelDegree μ (kernelDegree M (erasureWeight wt E₀) τ)) ↔
      kernelDegree M (erasureWeight wt E₀) τ =ᵐ[μ]
        Function.const V (avgKernelDegree μ (kernelDegree M (erasureWeight wt E₀) τ)) :=
  productKernel_jensen_eq_iff M (erasureWeight wt E₀) I φ c
    hμ_pos hμ_fin hs₀ hMwt₀ hc hδ₀I hφMwt₀ hf

/-- **Equality characterization for the erasure-weighted kernel Jensen inequality** (a.e.-constant
form): equality holds under strict convexity if and only if `δ₀` is `μ`-a.e. constant. -/
theorem productKernel_erasureWeight_eq_iff {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    (M : V → E → ℝ) (wt : E → ℝ) (E₀ : Set E) (I : Set ℝ) (φ : ℝ → ℝ) (c : ℝ)
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hs₀ : 0 < ∫ e, erasureWeight wt E₀ e ∂τ)
    (hMwt₀ : Integrable (fun p : V × E ↦ M p.1 p.2 * erasureWeight wt E₀ p.2) (μ.prod τ))
    (hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hδ₀I : ∀ᵐ v ∂μ, kernelDegree M (erasureWeight wt E₀) τ v ∈ I)
    (hφMwt₀ : Integrable
      (fun p : V × E ↦
        φ (kernelDegree M (erasureWeight wt E₀) τ p.1) * M p.1 p.2 * erasureWeight wt E₀ p.2)
      (μ.prod τ))
    (hf : StrictConvexOn ℝ I (fun t ↦ t * φ t)) :
    (∫ e, erasureWeight wt E₀ e ∂τ)⁻¹ *
        ∫ p : V × E,
          φ (kernelDegree M (erasureWeight wt E₀) τ p.1) * M p.1 p.2 * erasureWeight wt E₀ p.2
          ∂(μ.prod τ) =
      c * φ (avgKernelDegree μ (kernelDegree M (erasureWeight wt E₀) τ)) ↔
      ∃ a : ℝ, kernelDegree M (erasureWeight wt E₀) τ =ᵐ[μ] Function.const V a := by
  have hfin : IsFiniteMeasure μ := ⟨hμ_fin⟩
  have hnz : NeZero μ := ⟨fun h ↦ hμ_pos.ne' (by simp [h])⟩
  refine (productKernel_erasureWeight_eq_avg_iff M wt E₀ I φ c hμ_pos hμ_fin hs₀ hMwt₀ hc
    hδ₀I hφMwt₀ hf).trans ?_
  constructor
  · intro h
    exact ⟨_, h⟩
  · rintro ⟨a, ha⟩
    have havg : avgKernelDegree μ (kernelDegree M (erasureWeight wt E₀) τ) = a := by
      have hc_eq : avgKernelDegree μ (fun _ : V ↦ a) = a := avgKernelDegree_const μ a
      rw [avgKernelDegree_congr_ae ha]
      exact hc_eq
    rwa [havg]

end ErasureWeight

section NonvacuityWitness

private lemma not_ae_const_linear_Icc' {a b : ℝ} (ha : a ≠ 0) :
    ¬ ∃ k : ℝ, (fun v : ℝ ↦ a * v + b) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      Function.const ℝ k := by
  rintro ⟨k, hk⟩
  have hk' : ∀ᵐ v ∂volume.restrict (Set.Icc (0 : ℝ) 1), a * v + b = k := hk
  rw [ae_restrict_iff' measurableSet_Icc] at hk'
  have h_meas : volume {v : ℝ | (0 ≤ v ∧ v ≤ 1) ∧ a * v + b ≠ k} = 0 := by
    simpa only [ae_iff, not_imp, Set.mem_Icc] using hk'
  have h_compl : volume (Set.Icc (0 : ℝ) 1 \ {(k - b) / a}) ≤ 0 := by
    refine (measure_mono fun v hv ↦ ?_).trans h_meas.le
    refine ⟨hv.1, fun heq ↦ hv.2 ?_⟩
    simp only [Set.mem_singleton_iff]
    field_simp [ha]
    linarith
  have h_pos : (0 : ENNReal) < volume (Set.Icc (0 : ℝ) 1 \ {(k - b) / a}) := by
    rw [measure_sdiff_null (measure_singleton _)]
    simp
  exact absurd (le_antisymm h_compl bot_le) h_pos.ne'

private lemma integral_Icc_add_const' (a b k : ℝ) (hab : a ≤ b) :
    ∫ x in Set.Icc a b, (x + k) ∂volume = (b ^ 2 - a ^ 2) / 2 + k * (b - a) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 + k * t) (x + k) x := fun x _ ↦ by
    refine (((hasDerivAt_pow 2 x).div_const 2).add ((hasDerivAt_id x).const_mul k)).congr_deriv ?_
    simp [mul_comm]
  have hint : IntervalIntegrable (fun x : ℝ ↦ x + k) volume a b :=
    (continuous_id.add continuous_const).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Joint intended-domain non-vacuity and strictness witness on `[0, 1] × [0, 2]` with
`M v e = v + 1 / 2`, `wt e = e + 1`, and erasure set `E₀ = Icc 0 1`, showing that the Lebesgue
interval, geometric-mean, power-mean (`p = 2`), and erasure-weight inequalities all hold strictly.
-/
theorem lebesgue_erasure_nonvacuity_witness :
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let τ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 2)
    let M : ℝ → ℝ → ℝ := fun v _ ↦ v + 1 / 2
    let wt : ℝ → ℝ := fun e ↦ e + 1
    let E₀ : Set ℝ := Set.Icc (0 : ℝ) 1
    let δ := kernelDegree M wt τ
    let δ₀ := kernelDegree M (erasureWeight wt E₀) τ
    avgKernelDegree μ δ <
        Real.exp ((1 * ∫ e, wt e ∂τ)⁻¹ *
          ∫ p : ℝ × ℝ, M p.1 p.2 * wt p.2 * Real.log (δ p.1) ∂(μ.prod τ)) ∧
      avgKernelDegree μ δ <
        ((μ.real Set.univ)⁻¹ * ∫ v, δ v ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ∧
      (1 : ℝ) * Real.log ((1 - 0)⁻¹ * ∫ v in Set.Icc (0 : ℝ) 1, δ v ∂volume) <
        (∫ e in Set.Icc (0 : ℝ) 2, wt e ∂volume)⁻¹ *
          ∫ v in Set.Icc (0 : ℝ) 1, Real.log (δ v) * δ v ∂volume ∧
      (1 : ℝ) * Real.log (avgKernelDegree μ δ₀) <
        (∫ e, erasureWeight wt E₀ e ∂τ)⁻¹ *
          ∫ p : ℝ × ℝ, Real.log (δ₀ p.1) * M p.1 p.2 * erasureWeight wt E₀ p.2 ∂(μ.prod τ) := by
  intro μ τ M wt E₀ δ δ₀
  have : IsFiniteMeasure τ := ⟨by simp [τ]⟩
  have hμ_pos : 0 < μ Set.univ := by simp [μ]
  have hμ_fin : μ Set.univ < ⊤ := by simp [μ]
  have hs_eq : ∫ e, wt e ∂τ = 4 := by
    change ∫ e in Set.Icc (0 : ℝ) 2, (e + 1) ∂volume = 4
    rw [integral_Icc_add_const' 0 2 1 (by norm_num)]
    norm_num
  have hs : 0 < ∫ e, wt e ∂τ := by rw [hs_eq]; norm_num
  have hM_col : ∫ v, (v + 1 / 2) ∂μ = 1 := by
    change ∫ v in Set.Icc (0 : ℝ) 1, (v + 1 / 2) ∂volume = 1
    rw [integral_Icc_add_const' 0 1 (1 / 2) (by norm_num)]
    norm_num
  have hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = 1 := Eventually.of_forall fun _ ↦ hM_col
  have hM_meas : Measurable (Function.uncurry M) := by
    have hfun : Function.uncurry M = fun p : ℝ × ℝ ↦ p.1 + 1 / 2 := rfl
    rw [hfun]
    fun_prop
  have hM_int : Integrable (fun v : ℝ ↦ v + 1 / 2) μ :=
    (continuous_id.add continuous_const).continuousOn.integrableOn_Icc
  have hwt_int : Integrable wt τ :=
    (continuous_id.add continuous_const).continuousOn.integrableOn_Icc
  have hMwt : Integrable (fun p : ℝ × ℝ ↦ M p.1 p.2 * wt p.2) (μ.prod τ) :=
    hM_int.mul_prod hwt_int
  have hδ_eq : ∀ v : ℝ, δ v = 4 * v + 2 := fun v ↦ by
    change kernelDegree M wt τ v = 4 * v + 2
    rw [kernelDegree_def]
    change ∫ e, (v + 1 / 2) * wt e ∂τ = 4 * v + 2
    rw [integral_const_mul, hs_eq]
    ring
  have hδ_pos : ∀ᵐ v ∂μ, 0 < δ v := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun v hv ↦ by rw [hδ_eq v]; linarith [hv.1]
  have hnot_δ : ¬ ∃ a : ℝ, δ =ᵐ[μ] Function.const ℝ a := by
    rintro ⟨a, ha⟩
    refine not_ae_const_linear_Icc' (a := 4) (b := 2) (by norm_num) ⟨a, ?_⟩
    filter_upwards [ha] with v hv
    simpa [hδ_eq v] using hv
  have hlog_cont : ContinuousOn (fun v : ℝ ↦ Real.log (4 * v + 2)) (Set.Icc 0 1) := by
    refine Real.continuousOn_log.comp (by fun_prop) fun v hv ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith [hv.1]
  have hlogδ_int : Integrable (fun v : ℝ ↦ Real.log (δ v) * δ v) μ := by
    have hcont : ContinuousOn (fun v : ℝ ↦ Real.log (4 * v + 2) * (4 * v + 2)) (Set.Icc 0 1) :=
      hlog_cont.mul (by fun_prop)
    exact (hcont.integrableOn_Icc).congr (Eventually.of_forall fun v ↦ by dsimp only; rw [hδ_eq v])
  have hlog_prod : Integrable
      (fun p : ℝ × ℝ ↦ M p.1 p.2 * wt p.2 * Real.log (δ p.1)) (μ.prod τ) := by
    have hfst : Integrable (fun v : ℝ ↦ (v + 1 / 2) * Real.log (4 * v + 2)) μ :=
      ((by fun_prop : ContinuousOn (fun v : ℝ ↦ v + 1 / 2) _).mul hlog_cont).integrableOn_Icc
    exact (hfst.mul_prod hwt_int).congr (Eventually.of_forall fun p ↦ by
      dsimp only [M]; rw [hδ_eq p.1]; ring)
  have hpow2_prod : Integrable
      (fun p : ℝ × ℝ ↦ δ p.1 ^ ((2 : ℝ) - 1) * M p.1 p.2 * wt p.2) (μ.prod τ) := by
    have hfst : Integrable (fun v : ℝ ↦ (4 * v + 2) ^ ((2 : ℝ) - 1) * (v + 1 / 2)) μ := by
      have hr : (fun v : ℝ ↦ (4 * v + 2) ^ ((2 : ℝ) - 1) * (v + 1 / 2)) =
          fun v : ℝ ↦ (4 * v + 2) * (v + 1 / 2) := by
        ext v
        norm_num
      rw [hr]
      exact ContinuousOn.integrableOn_Icc (by fun_prop)
    exact (hfst.mul_prod hwt_int).congr (Eventually.of_forall fun p ↦ by
      dsimp only [M]; rw [hδ_eq p.1])
  have hs₀_eq : ∫ e, erasureWeight wt E₀ e ∂τ = 5 / 2 := by
    have hsub : ∫ e, erasureWeight wt E₀ e ∂τ = ∫ e, wt e ∂τ - ∫ e in E₀, wt e ∂τ := by
      have hind_eq : erasureWeight wt E₀ = fun e ↦ wt e - E₀.indicator wt e := by
        ext e
        by_cases he : e ∈ E₀
        · simp [he]
        · simp [he]
      rw [hind_eq, integral_sub hwt_int (hwt_int.indicator measurableSet_Icc),
        integral_indicator measurableSet_Icc]
    have hτ_res : τ.restrict E₀ = volume.restrict (Set.Icc (0 : ℝ) 1) := by
      rw [show τ = volume.restrict (Set.Icc (0 : ℝ) 2) from rfl,
        Measure.restrict_restrict measurableSet_Icc,
        Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right (by norm_num))]
    have he₀ : ∫ e in E₀, wt e ∂τ = 3 / 2 := by
      rw [hτ_res]
      change ∫ e in Set.Icc (0 : ℝ) 1, (e + 1) ∂volume = 3 / 2
      rw [integral_Icc_add_const' 0 1 1 (by norm_num)]
      norm_num
    rw [hsub, hs_eq, he₀]
    norm_num
  have hs₀ : 0 < ∫ e, erasureWeight wt E₀ e ∂τ := by rw [hs₀_eq]; norm_num
  have hwt₀_int : Integrable (erasureWeight wt E₀) τ := by
    rw [show erasureWeight wt E₀ = E₀ᶜ.indicator wt from funext fun e ↦ erasureWeight_def wt E₀ e]
    exact hwt_int.indicator measurableSet_Icc.compl
  have hMwt₀ : Integrable (fun p : ℝ × ℝ ↦ M p.1 p.2 * erasureWeight wt E₀ p.2) (μ.prod τ) :=
    hM_int.mul_prod hwt₀_int
  have hδ₀_eq : ∀ v : ℝ, δ₀ v = (5 / 2) * v + 5 / 4 := fun v ↦ by
    change kernelDegree M (erasureWeight wt E₀) τ v = (5 / 2) * v + 5 / 4
    rw [kernelDegree_def]
    change ∫ e, (v + 1 / 2) * erasureWeight wt E₀ e ∂τ = (5 / 2) * v + 5 / 4
    rw [integral_const_mul, hs₀_eq]
    ring
  have hδ₀I : ∀ᵐ v ∂μ, δ₀ v ∈ Set.Ioi (0 : ℝ) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun v hv ↦ by
      simp only [Set.mem_Ioi, hδ₀_eq v]
      linarith [hv.1]
  have hφMwt₀ : Integrable
      (fun p : ℝ × ℝ ↦ Real.log (δ₀ p.1) * M p.1 p.2 * erasureWeight wt E₀ p.2) (μ.prod τ) := by
    have hlog₀ : ContinuousOn (fun v : ℝ ↦ Real.log ((5 / 2) * v + 5 / 4)) (Set.Icc 0 1) := by
      refine Real.continuousOn_log.comp (by fun_prop) fun v hv ↦ ?_
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith [hv.1]
    have hfst : Integrable (fun v : ℝ ↦ Real.log ((5 / 2) * v + 5 / 4) * (v + 1 / 2)) μ :=
      (hlog₀.mul (by fun_prop)).integrableOn_Icc
    exact (hfst.mul_prod hwt₀_int).congr (Eventually.of_forall fun p ↦ by
      dsimp only [M]; rw [hδ₀_eq p.1])
  have hnot_δ₀ : ¬ ∃ a : ℝ, δ₀ =ᵐ[μ] Function.const ℝ a := by
    rintro ⟨a, ha⟩
    refine not_ae_const_linear_Icc' (a := 5 / 2) (b := 5 / 4) (by norm_num) ⟨a, ?_⟩
    filter_upwards [ha] with v hv
    simpa [hδ₀_eq v] using hv
  have hf_strict : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t ↦ t * Real.log t) :=
    Real.strictConvexOn_mul_log.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  have hM_nn : ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ e ∈ Set.Icc (0 : ℝ) 2, 0 ≤ M v e :=
    fun v hv _ _ ↦ by dsimp only [M]; linarith [hv.1]
  have hM_int_ae : ∀ᵐ e ∂(volume.restrict (Set.Icc (0 : ℝ) 2)),
      IntegrableOn (fun v ↦ M v e) (Set.Icc (0 : ℝ) 1) volume :=
    Eventually.of_forall fun _ ↦ hM_int
  have hwt_nn : ∀ e ∈ Set.Icc (0 : ℝ) 2, 0 ≤ wt e :=
    fun e he ↦ by dsimp only [wt]; linarith [he.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine lt_of_le_of_ne
      (productKernel_geometric_mean_ineq M wt 1 hμ_pos hμ_fin hs hMwt hc hδ_pos hlog_prod) ?_
    intro heq
    exact hnot_δ ⟨avgKernelDegree μ δ,
      (productKernel_geometric_mean_eq_iff M wt 1 hμ_pos hμ_fin hs hMwt hc hδ_pos
        hlog_prod).mp heq.symm⟩
  · refine lt_of_le_of_ne
      (productKernel_powerMean_marginal_ineq M wt 1 2 (by norm_num) hμ_pos hμ_fin hs hMwt hc
        (hδ_pos.mono fun _ h ↦ h.le) hpow2_prod) ?_
    intro heq
    exact hnot_δ ⟨avgKernelDegree μ δ,
      (productKernel_powerMean_marginal_eq_iff M wt 1 2 one_lt_two hμ_pos hμ_fin hs hMwt hc
        (hδ_pos.mono fun _ h ↦ h.le) hpow2_prod).mp heq.symm⟩
  · have hle := productKernel_lebesgue_interval_ineq M wt (Set.Ioi 0) Real.log 1 zero_lt_one
      hM_meas hM_nn hM_int_ae hc hwt_nn hwt_int hs hδ_pos hlogδ_int hf_strict.convexOn
    refine lt_of_le_of_ne hle ?_
    intro heq
    have heq_iff := productKernel_lebesgue_interval_eq_iff M wt (Set.Ioi 0) Real.log 1 zero_lt_one
      hM_meas hM_nn hM_int_ae hc hwt_nn hwt_int hs hδ_pos hlogδ_int hf_strict
    exact hnot_δ ⟨_, heq_iff.mp heq.symm⟩
  · have hle := productKernel_erasureWeight_ineq M wt E₀ (Set.Ioi 0) Real.log 1
      hμ_pos hμ_fin hs₀ hMwt₀ hc hδ₀I hφMwt₀ hf_strict.convexOn
    refine lt_of_le_of_ne hle ?_
    intro heq
    exact hnot_δ₀ ⟨avgKernelDegree μ δ₀,
      (productKernel_erasureWeight_eq_avg_iff M wt E₀ (Set.Ioi 0) Real.log 1
        hμ_pos hμ_fin hs₀ hMwt₀ hc hδ₀I hφMwt₀ hf_strict).mp heq.symm⟩

end NonvacuityWitness

end Papers.arxiv_2603_06241
