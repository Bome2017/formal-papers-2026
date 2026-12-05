module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
TaeHo Yoon and Nicolas Loizou, "On Same-Sample and Independent-Sample Stochastic Extragradient
for Monotone Variational Inequalities", arXiv:2608.06182 (v1),
https://arxiv.org/abs/2608.06182v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.Martingale.Basic

import PaperLib.Probability.Martingale.Concentration
import PaperLib.Probability.StochasticApproximation.MartingaleDifference
import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund

/-!
# Stochastic Sequence Growth, Conditional High-Probability, and $L^2$ Martingale-Difference Bounds

This module formalizes the reusable probabilistic sequence lemma, conditional Markov
high-probability bound, and martingale-difference $L^2$ sum estimates used in the unbounded-domain
and last-iterate convergence analyses of stochastic extragradient methods:

1. **Robbins–Siegmund sequence lemma**
   (`Papers.arxiv_2608_06182.almostSureSequenceLemma_part1`,
   `Papers.arxiv_2608_06182.almostSureSequenceLemma_integral_le`,
   `Papers.arxiv_2608_06182.almostSureSequenceLemma_part2_le`,
   `Papers.arxiv_2608_06182.almostSureSequenceLemma_part2_set_le`,
   `Papers.arxiv_2608_06182.almostSureSequenceLemma_part2_lt`): almost-sure convergence
   and summability via `MeasureTheory.IsAlmostSupermartingale.ae_summable_and_exists_tendsto`,
   together with deterministic-coefficient expectation and anytime-valid high-probability bounds via
   Ville's maximal inequality (`MeasureTheory.Supermartingale.measureReal_exists_ge_le`).
2. **Conditional expectation to high probability**
   (`Papers.arxiv_2608_06182.highProb_of_condExp_event_le`,
   `Papers.arxiv_2608_06182.highProb_of_condExp_event_le_on`): passing from a bound on
   the conditional expectation over a high-probability event to an unconditional high-probability
   bound via conditional Markov's inequality.
3. **Martingale-difference $L^2$ sum bounds**
   (`Papers.arxiv_2608_06182.integral_norm_sum_martingaleDiff_sq_eq`,
   `Papers.arxiv_2608_06182.integral_norm_sum_martingaleDiff_le_sqrt`,
   `Papers.arxiv_2608_06182.integral_sq_sum_martingaleDiff_eq`,
   `Papers.arxiv_2608_06182.integral_abs_sum_martingaleDiff_le_sqrt`): Pythagorean
   $L^2$ identities and $L^1$ square-root bounds for partial sums of square-integrable
   Hilbert-space and real-valued martingale-difference sequences via
   `MeasureTheory.IsMartingaleDifference.integral_norm_martingaleSum_sq_eq`.

## Main declarations

* `Papers.arxiv_2608_06182.almostSureSequenceLemma_part1`: almost-sure convergence of
  `a` and summability of `b` under a Robbins–Siegmund conditional expectation inequality.
* `Papers.arxiv_2608_06182.almostSureSequenceLemma_integral_le`: uniform expectation
  bound `(a0 + C) * Real.exp D` for deterministic `c`, `d` and a.e. constant `a 0`.
* `Papers.arxiv_2608_06182.almostSureSequenceLemma_part2_le`,
  `Papers.arxiv_2608_06182.almostSureSequenceLemma_part2_set_le`: anytime-valid
  high-probability non-strict bound `a k ω ≤ (a0 + C) * Real.exp D / δ` for all `0 ≤ a0`, `0 < δ`.
* `Papers.arxiv_2608_06182.almostSureSequenceLemma_part2_lt`: anytime-valid
  high-probability strict bound `a k ω < (a0 + C) * Real.exp D / δ` when `0 < a0 + C` and
  `0 < δ`.
* `Papers.arxiv_2608_06182.almostSureSequenceLemma_part2_zero_counterexample`: counterexample at
  `a0 = 0`, `c = 0` showing that the strict inequality `< R_δ` fails with probability `1`.
* `Papers.arxiv_2608_06182.highProb_of_condExp_event_le`,
  `Papers.arxiv_2608_06182.highProb_of_condExp_event_le_on`: high-probability Markov
  bound from conditional expectation on a high-probability event.
* `Papers.arxiv_2608_06182.integral_norm_sum_martingaleDiff_sq_eq`,
  `Papers.arxiv_2608_06182.integral_norm_sum_martingaleDiff_le_sqrt`: $L^2$
  Pythagorean equality and $L^1$ square-root inequality for Hilbert-space martingale-difference
  sums.
* `Papers.arxiv_2608_06182.integral_sq_sum_martingaleDiff_eq`,
  `Papers.arxiv_2608_06182.integral_abs_sum_martingaleDiff_le_sqrt`: real-valued
  specializations for scalar martingale-difference sums.

## Source correspondence

* `\label{lemma:almost-sure-sequence-lemma}` in `arxiv.tex`
  (arXiv:2608.06182v1, lines 1031–1062):
  `Papers.arxiv_2608_06182.almostSureSequenceLemma_part1`,
  `Papers.arxiv_2608_06182.almostSureSequenceLemma_integral_le`,
  `Papers.arxiv_2608_06182.almostSureSequenceLemma_part2_le`,
  `Papers.arxiv_2608_06182.almostSureSequenceLemma_part2_set_le`,
  `Papers.arxiv_2608_06182.almostSureSequenceLemma_part2_lt`,
  `Papers.arxiv_2608_06182.almostSureSequenceLemma_part2_zero_counterexample`.
* `\label{corollary:conditional-expectation-to-high-probability}` in
  `arxiv.tex` (arXiv:2608.06182v1, lines 1012–1027):
  `Papers.arxiv_2608_06182.highProb_of_condExp_event_le`,
  `Papers.arxiv_2608_06182.highProb_of_condExp_event_le_on`.

## Formalization Notes

* In `\label{lemma:almost-sure-sequence-lemma}` (arXiv:2608.06182v1, line 1039), part (ii) states
  the strict inequality $\sup_k a_k < R_\delta$ with probability at least $1 - \delta$ without
  explicitly assuming $a_0 + C > 0$. When $a_0 = 0$ and $c_k = 0$ for all $k$, we have
  $R_\delta = 0$ and $a_k = 0$ almost surely, so $\sup_k a_k = 0 = R_\delta$ holds non-strictly
  rather than strictly (`almostSureSequenceLemma_part2_zero_counterexample`). Accordingly,
  `almostSureSequenceLemma_part2_lt` requires `0 < a0 + ∑' j, c j`, while
  `almostSureSequenceLemma_part2_le` holds for all `0 ≤ a0`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_06182

/-! ### Robbins–Siegmund sequence lemma -/

section SequenceLemma

/-- Almost-sure convergence and summability for nonnegative adapted sequences satisfying a
Robbins–Siegmund conditional expectation inequality on a finite measure space. -/
theorem almostSureSequenceLemma_part1
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {a b c d : ℕ → Ω → ℝ}
    (ha_adp : StronglyAdapted ℱ a) (hb_adp : StronglyAdapted ℱ b)
    (hc_adp : StronglyAdapted ℱ c) (hd_adp : StronglyAdapted ℱ d)
    (ha_int : ∀ k, Integrable (a k) μ)
    (ha_nonneg : ∀ k, 0 ≤ᵐ[μ] a k) (hb_nonneg : ∀ k, 0 ≤ᵐ[μ] b k)
    (hc_nonneg : ∀ k, 0 ≤ᵐ[μ] c k) (hd_nonneg : ∀ k, 0 ≤ᵐ[μ] d k)
    (hcond : ∀ k, μ[a (k + 1) | ℱ k] ≤ᵐ[μ] fun ω ↦ (1 + d k ω) * a k ω - b k ω + c k ω)
    (hc_sum : ∀ᵐ ω ∂μ, Summable (fun k ↦ c k ω))
    (hd_sum : ∀ᵐ ω ∂μ, Summable (fun k ↦ d k ω)) :
    (∀ᵐ ω ∂μ, ∃ v ≥ 0, Tendsto (fun k ↦ a k ω) atTop (𝓝 v)) ∧
      (∀ᵐ ω ∂μ, Summable (fun k ↦ b k ω)) := by
  have hasm : IsAlmostSupermartingale a d b c ℱ μ :=
    isAlmostSupermartingale_iff.mpr
      ⟨ha_adp, hd_adp, hb_adp, hc_adp, ha_int, ha_nonneg, hd_nonneg, hb_nonneg, hc_nonneg, hcond⟩
  have hres := hasm.ae_summable_and_exists_tendsto hd_sum hc_sum
  exact ⟨hres.2, hres.1⟩

private noncomputable def growthProd (d : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (1 + d j)

private lemma growthProd_zero (d : ℕ → ℝ) : growthProd d 0 = 1 :=
  Finset.prod_range_zero _

private lemma growthProd_succ (d : ℕ → ℝ) (k : ℕ) :
    growthProd d (k + 1) = growthProd d k * (1 + d k) :=
  Finset.prod_range_succ _ k

private lemma one_le_growthProd {d : ℕ → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k) (k : ℕ) :
    1 ≤ growthProd d k := by
  induction k with
  | zero => rw [growthProd_zero]
  | succ m ih =>
    rw [growthProd_succ]
    nlinarith [hd_nonneg m]

private lemma growthProd_pos {d : ℕ → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k) (k : ℕ) :
    0 < growthProd d k :=
  lt_of_lt_of_le zero_lt_one (one_le_growthProd hd_nonneg k)

private lemma growthProd_le_exp {d : ℕ → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k) (hd_sum : Summable d)
    (k : ℕ) :
    growthProd d k ≤ Real.exp (∑' j, d j) := by
  calc growthProd d k
      = ∏ j ∈ Finset.range k, (1 + d j) := rfl
    _ ≤ ∏ j ∈ Finset.range k, Real.exp (d j) :=
        Finset.prod_le_prod₀ (fun j _ ↦ by linarith [hd_nonneg j])
          fun j _ ↦ by linarith [Real.add_one_le_exp (d j)]
    _ = Real.exp (∑ j ∈ Finset.range k, d j) := (Real.exp_sum (Finset.range k) d).symm
    _ ≤ Real.exp (∑' j, d j) :=
        Real.exp_le_exp.mpr (hd_sum.sum_le_tsum (Finset.range k) fun j _ ↦ hd_nonneg j)

private noncomputable def scaledNoiseTail (c d : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑' j : ℕ, c (j + k) / growthProd d (j + k + 1)

private lemma summable_scaledNoiseTail {c d : ℕ → ℝ}
    (hc_nonneg : ∀ k, 0 ≤ c k) (hc_sum : Summable c) (hd_nonneg : ∀ k, 0 ≤ d k) (k : ℕ) :
    Summable (fun j : ℕ ↦ c (j + k) / growthProd d (j + k + 1)) := by
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) ((summable_nat_add_iff k).mpr hc_sum)
  · exact div_nonneg (hc_nonneg (j + k)) (growthProd_pos hd_nonneg (j + k + 1)).le
  · exact div_le_self (hc_nonneg (j + k)) (one_le_growthProd hd_nonneg (j + k + 1))

private lemma scaledNoiseTail_nonneg {c d : ℕ → ℝ}
    (hc_nonneg : ∀ k, 0 ≤ c k) (hd_nonneg : ∀ k, 0 ≤ d k) (k : ℕ) :
    0 ≤ scaledNoiseTail c d k :=
  tsum_nonneg fun j ↦ div_nonneg (hc_nonneg (j + k)) (growthProd_pos hd_nonneg (j + k + 1)).le

private lemma scaledNoiseTail_eq_add {c d : ℕ → ℝ}
    (hc_nonneg : ∀ k, 0 ≤ c k) (hc_sum : Summable c) (hd_nonneg : ∀ k, 0 ≤ d k) (k : ℕ) :
    scaledNoiseTail c d k = c k / growthProd d (k + 1) + scaledNoiseTail c d (k + 1) := by
  have hsum := summable_scaledNoiseTail hc_nonneg hc_sum hd_nonneg k
  rw [scaledNoiseTail, hsum.tsum_eq_zero_add]
  simp only [zero_add]
  congr 1
  rw [scaledNoiseTail]
  refine tsum_congr fun j ↦ ?_
  rw [show j + 1 + k = j + (k + 1) by omega]

private lemma scaledNoiseTail_zero_le {c d : ℕ → ℝ}
    (hc_nonneg : ∀ k, 0 ≤ c k) (hc_sum : Summable c) (hd_nonneg : ∀ k, 0 ≤ d k) :
    scaledNoiseTail c d 0 ≤ ∑' j, c j := by
  have hsum := summable_scaledNoiseTail hc_nonneg hc_sum hd_nonneg 0
  rw [scaledNoiseTail]
  refine hsum.tsum_le_tsum (fun j ↦ ?_) hc_sum
  simp only [add_zero]
  exact div_le_self (hc_nonneg j) (one_le_growthProd hd_nonneg (j + 1))

private noncomputable def scaledSupermartingale {Ω : Type*}
    (a : ℕ → Ω → ℝ) (c d : ℕ → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  a k ω / growthProd d k + scaledNoiseTail c d k

private lemma supermartingale_scaledSupermartingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {a : ℕ → Ω → ℝ} {c d : ℕ → ℝ}
    (ha_adp : StronglyAdapted ℱ a) (ha_int : ∀ k, Integrable (a k) μ)
    (hc_nonneg : ∀ k, 0 ≤ c k) (hc_sum : Summable c) (hd_nonneg : ∀ k, 0 ≤ d k)
    (hcond : ∀ k, μ[a (k + 1) | ℱ k] ≤ᵐ[μ] fun ω ↦ (1 + d k) * a k ω + c k) :
    Supermartingale (scaledSupermartingale a c d) ℱ μ := by
  have hadp : StronglyAdapted ℱ (scaledSupermartingale a c d) := fun k ↦ by
    have heq : scaledSupermartingale a c d k =
        fun ω ↦ (growthProd d k)⁻¹ * a k ω + scaledNoiseTail c d k := by
      ext ω
      simp only [scaledSupermartingale, div_eq_inv_mul]
    rw [heq]
    exact ((ha_adp k).const_mul _).add stronglyMeasurable_const
  have hint : ∀ k, Integrable (scaledSupermartingale a c d k) μ := fun k ↦
    ((ha_int k).div_const (growthProd d k)).add (integrable_const _)
  refine supermartingale_nat hadp hint fun k ↦ ?_
  have hsplit : scaledSupermartingale a c d (k + 1) =
      (growthProd d (k + 1))⁻¹ • a (k + 1) + fun _ ↦ scaledNoiseTail c d (k + 1) := by
    ext ω
    simp only [scaledSupermartingale, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have hmul_int : Integrable ((growthProd d (k + 1))⁻¹ • a (k + 1)) μ :=
    (ha_int (k + 1)).smul _
  have hadd := condExp_add hmul_int (integrable_const (scaledNoiseTail c d (k + 1))) (ℱ k)
  have hsmul := condExp_smul (μ := μ) (growthProd d (k + 1))⁻¹ (a (k + 1)) (ℱ k)
  have hconst : μ[(fun _ : Ω ↦ scaledNoiseTail c d (k + 1)) | ℱ k] =
      fun _ ↦ scaledNoiseTail c d (k + 1) := condExp_const (ℱ.le k) _
  have hp_pos : 0 < growthProd d (k + 1) := growthProd_pos hd_nonneg (k + 1)
  have h1d_ne : 1 + d k ≠ 0 := by linarith [hd_nonneg k]
  filter_upwards [hadd, hsmul, hcond k] with ω hω_add hω_smul hω_cond
  rw [hsplit]
  have hω_add' : μ[(growthProd d (k + 1))⁻¹ • a (k + 1) +
      (fun _ ↦ scaledNoiseTail c d (k + 1)) | ℱ k] ω =
      μ[(growthProd d (k + 1))⁻¹ • a (k + 1) | ℱ k] ω + scaledNoiseTail c d (k + 1) := by
    rw [hω_add, Pi.add_apply, hconst]
  rw [hω_add']
  have hω_smul' : μ[(growthProd d (k + 1))⁻¹ • a (k + 1) | ℱ k] ω =
      (growthProd d (k + 1))⁻¹ * μ[a (k + 1) | ℱ k] ω := by
    simpa only [Pi.smul_apply, smul_eq_mul] using hω_smul
  rw [hω_smul']
  calc (growthProd d (k + 1))⁻¹ * μ[a (k + 1) | ℱ k] ω + scaledNoiseTail c d (k + 1)
      ≤ (growthProd d (k + 1))⁻¹ * ((1 + d k) * a k ω + c k) + scaledNoiseTail c d (k + 1) := by
        gcongr
    _ = a k ω / growthProd d k +
          (c k / growthProd d (k + 1) + scaledNoiseTail c d (k + 1)) := by
        rw [growthProd_succ]
        field_simp [h1d_ne, (growthProd_pos hd_nonneg k).ne']
        ring
    _ = scaledSupermartingale a c d k ω := by
        rw [← scaledNoiseTail_eq_add hc_nonneg hc_sum hd_nonneg k, scaledSupermartingale]

private lemma ae_nonneg_scaledSupermartingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {a : ℕ → Ω → ℝ} {c d : ℕ → ℝ}
    (ha_nonneg : ∀ k, 0 ≤ᵐ[μ] a k) (hc_nonneg : ∀ k, 0 ≤ c k) (hd_nonneg : ∀ k, 0 ≤ d k)
    (k : ℕ) :
    0 ≤ᵐ[μ] scaledSupermartingale a c d k := by
  filter_upwards [ha_nonneg k] with ω hω
  exact add_nonneg (div_nonneg hω (growthProd_pos hd_nonneg k).le)
    (scaledNoiseTail_nonneg hc_nonneg hd_nonneg k)

private lemma integral_scaledSupermartingale_zero_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : ℕ → Ω → ℝ} {c d : ℕ → ℝ} {a0 : ℝ}
    (ha0 : a 0 =ᵐ[μ] fun _ ↦ a0)
    (hc_nonneg : ∀ k, 0 ≤ c k) (hc_sum : Summable c) (hd_nonneg : ∀ k, 0 ≤ d k) :
    ∫ ω, scaledSupermartingale a c d 0 ω ∂μ ≤ a0 + ∑' j, c j := by
  have hM0 : scaledSupermartingale a c d 0 =ᵐ[μ] fun _ ↦ a0 + scaledNoiseTail c d 0 := by
    filter_upwards [ha0] with ω hω
    simp only [scaledSupermartingale, hω, growthProd_zero, div_one]
  rw [integral_congr_ae hM0, integral_const, probReal_univ, smul_eq_mul, one_mul]
  exact add_le_add_right (scaledNoiseTail_zero_le hc_nonneg hc_sum hd_nonneg) a0

/-- Uniform expectation bound for strongly adapted integrable processes with deterministic
coefficients `c`, `d` and a.e. constant initial value `a 0 =ᵐ[μ] fun _ ↦ a0`. -/
theorem almostSureSequenceLemma_integral_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {a : ℕ → Ω → ℝ} {c d : ℕ → ℝ} {a0 : ℝ}
    (ha_adp : StronglyAdapted ℱ a) (ha_int : ∀ k, Integrable (a k) μ)
    (ha0 : a 0 =ᵐ[μ] fun _ ↦ a0) (ha0_nonneg : 0 ≤ a0)
    (hc_nonneg : ∀ k, 0 ≤ c k) (hc_sum : Summable c)
    (hd_nonneg : ∀ k, 0 ≤ d k) (hd_sum : Summable d)
    (hcond : ∀ k, μ[a (k + 1) | ℱ k] ≤ᵐ[μ] fun ω ↦ (1 + d k) * a k ω + c k) :
    ∀ k : ℕ, ∫ ω, a k ω ∂μ ≤ (a0 + ∑' j, c j) * Real.exp (∑' j, d j) := by
  intro k
  have hM := supermartingale_scaledSupermartingale ha_adp ha_int hc_nonneg hc_sum hd_nonneg hcond
  have hMk_le := hM.setIntegral_le (Nat.zero_le k) (s := Set.univ) MeasurableSet.univ
  simp only [Measure.restrict_univ] at hMk_le
  have ha_le_M : (fun ω ↦ a k ω / growthProd d k) ≤ᵐ[μ] scaledSupermartingale a c d k := by
    refine ae_of_all _ fun ω ↦ ?_
    exact le_add_of_nonneg_right (scaledNoiseTail_nonneg hc_nonneg hd_nonneg k)
  have hdiv_le : (∫ ω, a k ω ∂μ) / growthProd d k ≤ a0 + ∑' j, c j := by
    calc (∫ ω, a k ω ∂μ) / growthProd d k
        = ∫ ω, a k ω / growthProd d k ∂μ := (integral_div (growthProd d k) (a k)).symm
      _ ≤ ∫ ω, scaledSupermartingale a c d k ω ∂μ :=
          integral_mono_ae ((ha_int k).div_const _) (hM.integrable k) ha_le_M
      _ ≤ ∫ ω, scaledSupermartingale a c d 0 ω ∂μ := hMk_le
      _ ≤ a0 + ∑' j, c j :=
          integral_scaledSupermartingale_zero_le ha0 hc_nonneg hc_sum hd_nonneg
  have hp_pos : 0 < growthProd d k := growthProd_pos hd_nonneg k
  have haC_nonneg : 0 ≤ a0 + ∑' j, c j := add_nonneg ha0_nonneg (tsum_nonneg hc_nonneg)
  calc ∫ ω, a k ω ∂μ
      ≤ (a0 + ∑' j, c j) * growthProd d k := (div_le_iff₀ hp_pos).mp hdiv_le
    _ ≤ (a0 + ∑' j, c j) * Real.exp (∑' j, d j) :=
        mul_le_mul_of_nonneg_left (growthProd_le_exp hd_nonneg hd_sum k) haC_nonneg

/-- Anytime-valid high-probability strict supremum bound for nonnegative strongly adapted sequences
with deterministic summable coefficients `c`, `d` and positive initial-plus-noise budget
`0 < a0 + ∑' j, c j`. -/
theorem almostSureSequenceLemma_part2_lt
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {a : ℕ → Ω → ℝ} {c d : ℕ → ℝ} {a0 δ : ℝ}
    (ha_adp : StronglyAdapted ℱ a) (ha_int : ∀ k, Integrable (a k) μ)
    (ha_nonneg : ∀ k, 0 ≤ᵐ[μ] a k) (ha0 : a 0 =ᵐ[μ] fun _ ↦ a0)
    (hc_nonneg : ∀ k, 0 ≤ c k) (hc_sum : Summable c)
    (hd_nonneg : ∀ k, 0 ≤ d k) (hd_sum : Summable d)
    (hcond : ∀ k, μ[a (k + 1) | ℱ k] ≤ᵐ[μ] fun ω ↦ (1 + d k) * a k ω + c k)
    (ha0C_pos : 0 < a0 + ∑' j, c j) (hδ : 0 < δ) :
    1 - δ ≤ μ.real {ω | ∀ k : ℕ, a k ω < (a0 + ∑' j, c j) * Real.exp (∑' j, d j) / δ} := by
  have hM := supermartingale_scaledSupermartingale ha_adp ha_int hc_nonneg hc_sum hd_nonneg hcond
  have hM0 := ae_nonneg_scaledSupermartingale ha_nonneg hc_nonneg hd_nonneg
  let C : ℝ := ∑' j, c j
  let D : ℝ := ∑' j, d j
  let l : ℝ := (a0 + C) / δ
  have hl_pos : 0 < l := div_pos ha0C_pos hδ
  have hville : μ.real {ω | ∃ k : ℕ, l ≤ scaledSupermartingale a c d k ω} ≤ δ := by
    have hv := hM.measureReal_exists_ge_le hM0 hl_pos
    have hM0_le := integral_scaledSupermartingale_zero_le ha0 hc_nonneg hc_sum hd_nonneg
    calc μ.real {ω | ∃ k : ℕ, l ≤ scaledSupermartingale a c d k ω}
        ≤ (∫ ω, scaledSupermartingale a c d 0 ω ∂μ) / l := hv
      _ ≤ (a0 + C) / l := div_le_div_of_nonneg_right hM0_le hl_pos.le
      _ = δ := by
          dsimp [l]
          rw [div_div_eq_mul_div, mul_comm, mul_div_assoc, div_self ha0C_pos.ne', mul_one]
  let S_bad : Set Ω := {ω | ∃ k : ℕ, l ≤ scaledSupermartingale a c d k ω}
  have hS_bad_meas : MeasurableSet S_bad := by
    have heq : S_bad = ⋃ k : ℕ, {ω | l ≤ scaledSupermartingale a c d k ω} := by
      ext ω
      simp [S_bad]
    rw [heq]
    refine MeasurableSet.iUnion fun k ↦ measurableSet_le measurable_const ?_
    exact ((hM.stronglyAdapted k).mono (ℱ.le k)).measurable
  have hsub : S_badᶜ ⊆ {ω | ∀ k : ℕ, a k ω < (a0 + C) * Real.exp D / δ} := by
    intro ω hω k
    have hM_lt : scaledSupermartingale a c d k ω < l := by
      by_contra hge
      exact hω ⟨k, not_lt.mp hge⟩
    have ha_div_lt : a k ω / growthProd d k < l :=
      lt_of_le_of_lt (le_add_of_nonneg_right (scaledNoiseTail_nonneg hc_nonneg hd_nonneg k)) hM_lt
    have hp_pos : 0 < growthProd d k := growthProd_pos hd_nonneg k
    have ha_lt_pl : a k ω < l * growthProd d k := (div_lt_iff₀ hp_pos).mp ha_div_lt
    have hpl_le : l * growthProd d k ≤ (a0 + C) * Real.exp D / δ := by
      calc l * growthProd d k
          ≤ l * Real.exp D := mul_le_mul_of_nonneg_left (growthProd_le_exp hd_nonneg hd_sum k)
            hl_pos.le
        _ = (a0 + C) * Real.exp D / δ := by dsimp [l]; ring
    exact lt_of_lt_of_le ha_lt_pl hpl_le
  have hcompl : 1 - δ ≤ μ.real S_badᶜ := by
    rw [measureReal_compl hS_bad_meas, probReal_univ]
    linarith
  exact hcompl.trans (measureReal_mono hsub)

/-- Anytime-valid high-probability non-strict supremum bound for all `0 ≤ a0` and `0 < δ`,
given explicitly on the measurable event `{ω | ∀ k : ℕ, a k ω ≤ (a0 + C) * Real.exp D / δ}`. -/
theorem almostSureSequenceLemma_part2_set_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {a : ℕ → Ω → ℝ} {c d : ℕ → ℝ} {a0 δ : ℝ}
    (ha_adp : StronglyAdapted ℱ a) (ha_int : ∀ k, Integrable (a k) μ)
    (ha_nonneg : ∀ k, 0 ≤ᵐ[μ] a k) (ha0 : a 0 =ᵐ[μ] fun _ ↦ a0) (ha0_nonneg : 0 ≤ a0)
    (hc_nonneg : ∀ k, 0 ≤ c k) (hc_sum : Summable c)
    (hd_nonneg : ∀ k, 0 ≤ d k) (hd_sum : Summable d)
    (hcond : ∀ k, μ[a (k + 1) | ℱ k] ≤ᵐ[μ] fun ω ↦ (1 + d k) * a k ω + c k)
    (hδ : 0 < δ) :
    1 - δ ≤ μ.real {ω | ∀ k : ℕ, a k ω ≤ (a0 + ∑' j, c j) * Real.exp (∑' j, d j) / δ} := by
  have ha0C_nonneg : 0 ≤ a0 + ∑' j, c j := add_nonneg ha0_nonneg (tsum_nonneg hc_nonneg)
  rcases eq_or_lt_of_le ha0C_nonneg with ha0C_zero | ha0C_pos
  · have hR_zero : (a0 + ∑' j, c j) * Real.exp (∑' j, d j) / δ = 0 := by
      rw [← ha0C_zero, zero_mul, zero_div]
    have hint_zero : ∀ k, ∫ ω, a k ω ∂μ = 0 := fun k ↦ by
      have hle := almostSureSequenceLemma_integral_le ha_adp ha_int ha0 ha0_nonneg
        hc_nonneg hc_sum hd_nonneg hd_sum hcond k
      rw [← ha0C_zero, zero_mul] at hle
      exact le_antisymm hle (integral_nonneg_of_ae (ha_nonneg k))
    have hae_le : ∀ᵐ ω ∂μ, ∀ k : ℕ, a k ω ≤ (a0 + ∑' j, c j) * Real.exp (∑' j, d j) / δ := by
      rw [ae_all_iff]
      intro k
      have h0 : a k =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ha_nonneg k) (ha_int k)).mp (hint_zero k)
      filter_upwards [h0] with ω hω
      rw [hR_zero]
      exact hω.le
    have hE_univ : μ.real {ω | ∀ k : ℕ,
        a k ω ≤ (a0 + ∑' j, c j) * Real.exp (∑' j, d j) / δ} = 1 := by
      have h_eq : ({ω | ∀ k : ℕ,
          a k ω ≤ (a0 + ∑' j, c j) * Real.exp (∑' j, d j) / δ} : Set Ω) =ᵐ[μ] Set.univ := by
        filter_upwards [hae_le] with ω hω
        simp [hω]
      rw [measureReal_congr h_eq, probReal_univ]
    rw [hE_univ]
    linarith
  · have hlt := almostSureSequenceLemma_part2_lt ha_adp ha_int ha_nonneg ha0 hc_nonneg hc_sum
      hd_nonneg hd_sum hcond ha0C_pos hδ
    exact hlt.trans (measureReal_mono fun _ hω k ↦ (hω k).le)

/-- Existential form of the anytime-valid high-probability bound for all `0 ≤ a0` and `0 < δ`,
producing a measurable event `E` with `1 - δ ≤ μ.real E` on which `a k ω ≤ R_δ` for all `k`. -/
theorem almostSureSequenceLemma_part2_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {a : ℕ → Ω → ℝ} {c d : ℕ → ℝ} {a0 δ : ℝ}
    (ha_adp : StronglyAdapted ℱ a) (ha_int : ∀ k, Integrable (a k) μ)
    (ha_nonneg : ∀ k, 0 ≤ᵐ[μ] a k) (ha0 : a 0 =ᵐ[μ] fun _ ↦ a0) (ha0_nonneg : 0 ≤ a0)
    (hc_nonneg : ∀ k, 0 ≤ c k) (hc_sum : Summable c)
    (hd_nonneg : ∀ k, 0 ≤ d k) (hd_sum : Summable d)
    (hcond : ∀ k, μ[a (k + 1) | ℱ k] ≤ᵐ[μ] fun ω ↦ (1 + d k) * a k ω + c k)
    (hδ : 0 < δ) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ k : ℕ, a k ω ≤ (a0 + ∑' j, c j) * Real.exp (∑' j, d j) / δ := by
  let R : ℝ := (a0 + ∑' j, c j) * Real.exp (∑' j, d j) / δ
  let E : Set Ω := ⋂ k : ℕ, {ω | a k ω ≤ R}
  have hE_meas : MeasurableSet E :=
    MeasurableSet.iInter fun k ↦ measurableSet_le ((ha_adp k).mono (ℱ.le k)).measurable
      measurable_const
  have hE_eq : E = {ω | ∀ k : ℕ, a k ω ≤ R} := by ext ω; simp [E]
  have hE_prob : 1 - δ ≤ μ.real E := by
    rw [hE_eq]
    exact almostSureSequenceLemma_part2_set_le ha_adp ha_int ha_nonneg ha0 ha0_nonneg hc_nonneg
      hc_sum hd_nonneg hd_sum hcond hδ
  refine ⟨E, hE_meas, hE_prob, fun ω hω k ↦ ?_⟩
  rw [hE_eq] at hω
  exact hω k

/-- Counterexample showing that the strict inequality `< R_δ` in part (ii) of the almost-sure
sequence lemma fails when `a0 = 0` and `c = 0`: on the uniform coin space over `Bool`, all
hypotheses hold for `a ≡ 0`, `c ≡ 0`, `d ≡ 0`, `a0 = 0`, `δ = 1 / 2`, yet `R_δ = 0` and the
strict-inequality event is empty (`μ.real · = 0 < 1 - δ`). -/
theorem almostSureSequenceLemma_part2_zero_counterexample :
    let μ : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
      ⟨fun _ ↦ ⊤, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    let a : ℕ → Bool → ℝ := fun _ _ ↦ 0
    let c : ℕ → ℝ := fun _ ↦ 0
    let d : ℕ → ℝ := fun _ ↦ 0
    let a0 : ℝ := 0
    let δ : ℝ := 1 / 2
    IsProbabilityMeasure μ ∧
      StronglyAdapted ℱ a ∧ (∀ k, Integrable (a k) μ) ∧ (∀ k, 0 ≤ᵐ[μ] a k) ∧
      (a 0 =ᵐ[μ] fun _ ↦ a0) ∧ 0 ≤ a0 ∧
      (∀ k, 0 ≤ c k) ∧ Summable c ∧ (∀ k, 0 ≤ d k) ∧ Summable d ∧
      (∀ k, μ[a (k + 1) | ℱ k] ≤ᵐ[μ] fun ω ↦ (1 + d k) * a k ω + c k) ∧
      0 < δ ∧ δ < 1 ∧
      (a0 + ∑' j, c j) * Real.exp (∑' j, d j) / δ = 0 ∧
      μ.real {ω | ∀ k : ℕ, a k ω < (a0 + ∑' j, c j) * Real.exp (∑' j, d j) / δ} = 0 ∧
      μ.real {ω | ∀ k : ℕ, a k ω < (a0 + ∑' j, c j) * Real.exp (∑' j, d j) / δ} < 1 - δ := by
  intro μ ℱ a c d a0 δ
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, ENNReal.add_halves]⟩
  have hR : (a0 + ∑' j, c j) * Real.exp (∑' j, d j) / δ = 0 := by
    simp only [a0, c, d, tsum_zero, add_zero, Real.exp_zero, mul_one, zero_div]
  have hzero :
      μ.real {ω | ∀ k : ℕ, a k ω < (a0 + ∑' j, c j) * Real.exp (∑' j, d j) / δ} = 0 := by
    simp only [a, hR, lt_self_iff_false, forall_const, Set.ofPred_false, measureReal_empty]
  refine ⟨hprob, fun _ ↦ stronglyMeasurable_const, fun _ ↦ integrable_zero _ _ _,
    fun _ ↦ ae_of_all _ fun _ ↦ le_rfl, ae_of_all _ fun _ ↦ rfl, le_rfl,
    fun _ ↦ le_rfl, summable_zero, fun _ ↦ le_rfl, summable_zero, fun k ↦ ?_,
    by norm_num [δ], by norm_num [δ], hR, hzero, ?_⟩
  · refine ae_of_all _ fun ω ↦ ?_
    simp only [a, c, d, mul_zero, add_zero]
    rw [show (fun _ : Bool ↦ (0 : ℝ)) = 0 from rfl, condExp_zero]
    rfl
  · rw [hzero]; norm_num [δ]

end SequenceLemma

/-! ### Conditional expectation to high probability (Markov on an event) -/

section ConditionalMarkov

/-- High-probability bound from a conditional expectation bound on a measurable event `E` with
`1 - δ ≤ μ.real E`, assuming `IntegrableOn Y E μ` and `0 ≤ᵐ[μ.restrict E] Y`. -/
theorem highProb_of_condExp_event_le_on
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : Set Ω} (hE : MeasurableSet E) {Y : Ω → ℝ}
    (hY_int : IntegrableOn Y E μ) (hY_nonneg : 0 ≤ᵐ[μ.restrict E] Y)
    {δ ρ r : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hr : 0 ≤ r)
    (hE_prob : 1 - δ ≤ μ.real E)
    (hcond : (μ.real E)⁻¹ * ∫ ω in E, Y ω ∂μ ≤ r) :
    1 - δ - ρ ≤ μ.real {ω | Y ω ≤ r / ρ} := by
  have hE_pos : 0 < μ.real E := by linarith
  have hE_nonneg : 0 ≤ μ.real E := hE_pos.le
  have hint_le : ∫ ω in E, Y ω ∂μ ≤ r * μ.real E := by
    calc ∫ ω in E, Y ω ∂μ
        = μ.real E * ((μ.real E)⁻¹ * ∫ ω in E, Y ω ∂μ) := by
          field_simp [hE_pos.ne']
      _ ≤ μ.real E * r := mul_le_mul_of_nonneg_left hcond hE_nonneg
      _ = r * μ.real E := mul_comm _ _
  let Y' : Ω → ℝ := fun ω ↦ max (hY_int.aestronglyMeasurable.mk Y ω) 0
  have hY'_meas : Measurable Y' :=
    (hY_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable).max measurable_const
  have hY_eq_E : Y =ᵐ[μ.restrict E] Y' := by
    filter_upwards [hY_int.aestronglyMeasurable.ae_eq_mk, hY_nonneg] with ω hmk h0
    simp only [Pi.zero_apply] at h0
    dsimp only [Y']
    rw [← hmk, max_eq_left h0]
  have hY'_nonneg : ∀ ω, 0 ≤ Y' ω := fun ω ↦ le_max_right _ _
  have hY'_int : IntegrableOn Y' E μ := (integrable_congr hY_eq_E).mp hY_int
  have hint_Y'_le : ∫ ω in E, Y' ω ∂μ ≤ r * μ.real E := by
    rw [← setIntegral_congr_ae hE ((ae_restrict_iff' hE).mp hY_eq_E)]
    exact hint_le
  have hgood_eq : μ.real (E ∩ {ω | Y ω ≤ r / ρ}) = μ.real (E ∩ {ω | Y' ω ≤ r / ρ}) := by
    have hset : (E ∩ {ω | Y ω ≤ r / ρ} : Set Ω) =ᵐ[μ] E ∩ {ω | Y' ω ≤ r / ρ} := by
      filter_upwards [(ae_restrict_iff' hE).mp hY_eq_E] with ω hω
      by_cases hmem : ω ∈ E
      · simp [hmem, hω hmem]
      · simp [hmem]
    exact measureReal_congr hset
  suffices hsub_prob : 1 - δ - ρ ≤ μ.real (E ∩ {ω | Y' ω ≤ r / ρ}) by
    calc 1 - δ - ρ
        ≤ μ.real (E ∩ {ω | Y' ω ≤ r / ρ}) := hsub_prob
      _ = μ.real (E ∩ {ω | Y ω ≤ r / ρ}) := hgood_eq.symm
      _ ≤ μ.real {ω | Y ω ≤ r / ρ} := measureReal_mono Set.inter_subset_right
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hint_zero : ∫ ω in E, Y' ω ∂μ = 0 := by
      rw [zero_mul] at hint_Y'_le
      exact le_antisymm hint_Y'_le (setIntegral_nonneg hE fun ω _ ↦ hY'_nonneg ω)
    have hY'_zero : Y' =ᵐ[μ.restrict E] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hY'_nonneg) hY'_int).mp hint_zero
    have hAE_mem : ∀ᵐ ω ∂(μ.restrict E), ω ∈ E ∩ {ω | Y' ω ≤ 0 / ρ} := by
      filter_upwards [hY'_zero, ae_restrict_mem hE] with ω h0 hmem
      simp only [Pi.zero_apply] at h0
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨hmem, by rw [zero_div, h0]⟩
    have hmeas_good : MeasurableSet (E ∩ {ω | Y' ω ≤ 0 / ρ}) :=
      hE.inter (hY'_meas measurableSet_Iic)
    have hbad_zero : μ (E \ (E ∩ {ω | Y' ω ≤ 0 / ρ})) = 0 := by
      refine measure_mono_null (s := E \ (E ∩ {ω | Y' ω ≤ 0 / ρ}))
        (t := {ω | ¬ (ω ∈ E → ω ∈ E ∩ {ω | Y' ω ≤ 0 / ρ})})
        (fun ω ⟨h1, h2⟩ h ↦ h2 (h h1)) ?_
      rw [← ae_iff]
      filter_upwards [(ae_restrict_iff' hE).mp hAE_mem] with ω hω
      exact hω
    have h_eq : μ.real (E ∩ {ω | Y' ω ≤ 0 / ρ}) = μ.real E := by
      have hdiff : μ.real E - μ.real (E ∩ {ω | Y' ω ≤ 0 / ρ}) =
          μ.real (E \ (E ∩ {ω | Y' ω ≤ 0 / ρ})) := by
        rw [measureReal_sdiff Set.inter_subset_left hmeas_good]
      simp only [measureReal_def] at hdiff ⊢
      rw [hbad_zero, ENNReal.toReal_zero] at hdiff
      linarith
    rw [h_eq]
    linarith
  · let A : Set Ω := E ∩ {ω | r / ρ < Y' ω}
    have hA_meas : MeasurableSet A := hE.inter (measurableSet_lt measurable_const hY'_meas)
    have hA_sub : A ⊆ E := Set.inter_subset_left
    have hmarkov : (r / ρ) * μ.real A ≤ r * μ.real E := by
      have h1 : (r / ρ) * μ.real A = ∫ _ in A, r / ρ ∂μ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      have h2 : ∫ _ in A, r / ρ ∂μ ≤ ∫ ω in A, Y' ω ∂μ := by
        refine setIntegral_mono_on (integrable_const (r / ρ)).integrableOn
          (hY'_int.mono_set hA_sub) hA_meas fun ω hω ↦ hω.2.le
      have h3 : ∫ ω in A, Y' ω ∂μ ≤ ∫ ω in E, Y' ω ∂μ :=
        setIntegral_mono_set hY'_int (ae_of_all _ hY'_nonneg) hA_sub.eventuallySubset
      exact (h1.trans_le (h2.trans h3)).trans hint_Y'_le
    have hA_le : μ.real A ≤ ρ * μ.real E := by
      have hdiv_pos : 0 < r / ρ := div_pos hr_pos hρ0
      calc μ.real A
          = ((r / ρ) * μ.real A) / (r / ρ) := by field_simp [hdiv_pos.ne']
        _ ≤ (r * μ.real E) / (r / ρ) := div_le_div_of_nonneg_right hmarkov hdiv_pos.le
        _ = ρ * μ.real E := by field_simp [hr_pos.ne', hρ0.ne']
    have hdiff_eq : E \ A = E ∩ {ω | Y' ω ≤ r / ρ} := by
      ext ω
      dsimp only [A]
      simp only [Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq, not_and, not_lt]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩⟩
    rw [← hdiff_eq, measureReal_sdiff hA_sub hA_meas]
    have h1 : (1 - ρ) * μ.real E ≤ μ.real E - μ.real A := by linarith
    have h2 : (1 - ρ) * (1 - δ) ≤ (1 - ρ) * μ.real E :=
      mul_le_mul_of_nonneg_left hE_prob (by linarith)
    have h3 : 1 - δ - ρ ≤ (1 - ρ) * (1 - δ) := by nlinarith
    exact h3.trans (h2.trans h1)

/-- High-probability bound from a conditional expectation bound on a measurable event `E` with
`1 - δ ≤ μ.real E`, for a globally integrable nonnegative random variable `Y`. -/
theorem highProb_of_condExp_event_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : Set Ω} (hE : MeasurableSet E) {Y : Ω → ℝ}
    (hY_int : Integrable Y μ) (hY_nonneg : 0 ≤ᵐ[μ] Y)
    {δ ρ r : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hr : 0 ≤ r)
    (hE_prob : 1 - δ ≤ μ.real E)
    (hcond : (μ.real E)⁻¹ * ∫ ω in E, Y ω ∂μ ≤ r) :
    1 - δ - ρ ≤ μ.real {ω | Y ω ≤ r / ρ} :=
  highProb_of_condExp_event_le_on hE hY_int.integrableOn (ae_restrict_of_ae hY_nonneg)
    hδ0 hδ1 hρ0 hρ1 hr hE_prob hcond

end ConditionalMarkov

/-! ### Reusable martingale-difference $L^2$ sum bounds -/

section MartingaleDifferenceBounds

private lemma isMartingaleDifference_of_memLp
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ : Filtration ℕ mΩ} {Δ : ℕ → Ω → E}
    (hΔ_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Δ k))
    (hΔ_L2 : ∀ k, MemLp (Δ k) 2 μ)
    (hΔ_cond : ∀ k, μ[Δ k | ℱ k] =ᵐ[μ] 0) :
    IsMartingaleDifference Δ ℱ μ :=
  isMartingaleDifference_iff.mpr
    ⟨hΔ_meas, fun k ↦ (hΔ_L2 k).integrable one_le_two, hΔ_cond⟩

private lemma integral_norm_le_sqrt_integral_norm_sq
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] {f : Ω → E} (hf : MemLp f 2 μ) :
    ∫ ω, ‖f ω‖ ∂μ ≤ Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) := by
  have h1 : MemLp (fun _ : Ω ↦ (1 : ℝ)) (ENNReal.ofReal 2) μ := by
    simpa using memLp_const (1 : ℝ)
  have hnorm : MemLp (fun ω ↦ ‖f ω‖) (ENNReal.ofReal 2) μ := by
    simpa using hf.norm
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
    (μ := μ) Real.HolderConjugate.two_two (ae_of_all _ fun _ ↦ zero_le_one)
    (ae_of_all _ fun ω ↦ norm_nonneg (f ω)) h1 hnorm
  simp only [one_mul, Real.rpow_two, one_pow, integral_const, probReal_univ, smul_eq_mul,
    mul_one] at hholder
  rw [show (1 : ℝ) ^ (1 / 2 : ℝ) = 1 from Real.one_rpow _, one_mul, ← Real.sqrt_eq_rpow] at hholder
  exact hholder

/-- $L^2$ Pythagorean identity for finite sums of square-integrable Hilbert-space
martingale-difference terms. -/
theorem integral_norm_sum_martingaleDiff_sq_eq
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {Δ : ℕ → Ω → E}
    (hΔ_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Δ k))
    (hΔ_L2 : ∀ k, MemLp (Δ k) 2 μ)
    (hΔ_cond : ∀ k, μ[Δ k | ℱ k] =ᵐ[μ] 0) (N : ℕ) :
    ∫ ω, ‖∑ k ∈ Finset.range (N + 1), Δ k ω‖ ^ 2 ∂μ =
      ∑ k ∈ Finset.range (N + 1), ∫ ω, ‖Δ k ω‖ ^ 2 ∂μ := by
  have hd := isMartingaleDifference_of_memLp hΔ_meas hΔ_L2 hΔ_cond
  simpa only [martingaleSum_def] using hd.integral_norm_martingaleSum_sq_eq hΔ_L2 (N + 1)

/-- $L^1$ square-root bound for finite sums of square-integrable Hilbert-space
martingale-difference terms on a probability space. -/
theorem integral_norm_sum_martingaleDiff_le_sqrt
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {Δ : ℕ → Ω → E}
    (hΔ_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Δ k))
    (hΔ_L2 : ∀ k, MemLp (Δ k) 2 μ)
    (hΔ_cond : ∀ k, μ[Δ k | ℱ k] =ᵐ[μ] 0) (N : ℕ) :
    ∫ ω, ‖∑ k ∈ Finset.range (N + 1), Δ k ω‖ ∂μ ≤
      Real.sqrt (∑ k ∈ Finset.range (N + 1), ∫ ω, ‖Δ k ω‖ ^ 2 ∂μ) := by
  have hsum_L2 : MemLp (fun ω ↦ ∑ k ∈ Finset.range (N + 1), Δ k ω) 2 μ :=
    memLp_finsetSum (Finset.range (N + 1)) fun k _ ↦ hΔ_L2 k
  calc ∫ ω, ‖∑ k ∈ Finset.range (N + 1), Δ k ω‖ ∂μ
      ≤ Real.sqrt (∫ ω, ‖∑ k ∈ Finset.range (N + 1), Δ k ω‖ ^ 2 ∂μ) :=
        integral_norm_le_sqrt_integral_norm_sq hsum_L2
    _ = Real.sqrt (∑ k ∈ Finset.range (N + 1), ∫ ω, ‖Δ k ω‖ ^ 2 ∂μ) := by
        rw [integral_norm_sum_martingaleDiff_sq_eq hΔ_meas hΔ_L2 hΔ_cond N]

/-- Real-valued $L^2$ Pythagorean identity for finite sums of square-integrable scalar
martingale-difference terms. -/
theorem integral_sq_sum_martingaleDiff_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {Δ : ℕ → Ω → ℝ}
    (hΔ_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Δ k))
    (hΔ_L2 : ∀ k, MemLp (Δ k) 2 μ)
    (hΔ_cond : ∀ k, μ[Δ k | ℱ k] =ᵐ[μ] 0) (N : ℕ) :
    ∫ ω, (∑ k ∈ Finset.range (N + 1), Δ k ω) ^ 2 ∂μ =
      ∑ k ∈ Finset.range (N + 1), ∫ ω, (Δ k ω) ^ 2 ∂μ := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    integral_norm_sum_martingaleDiff_sq_eq hΔ_meas hΔ_L2 hΔ_cond N

/-- Real-valued $L^1$ square-root bound for finite sums of square-integrable scalar
martingale-difference terms on a probability space. -/
theorem integral_abs_sum_martingaleDiff_le_sqrt
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {Δ : ℕ → Ω → ℝ}
    (hΔ_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Δ k))
    (hΔ_L2 : ∀ k, MemLp (Δ k) 2 μ)
    (hΔ_cond : ∀ k, μ[Δ k | ℱ k] =ᵐ[μ] 0) (N : ℕ) :
    ∫ ω, |∑ k ∈ Finset.range (N + 1), Δ k ω| ∂μ ≤
      Real.sqrt (∑ k ∈ Finset.range (N + 1), ∫ ω, (Δ k ω) ^ 2 ∂μ) := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    integral_norm_sum_martingaleDiff_le_sqrt hΔ_meas hΔ_L2 hΔ_cond N

end MartingaleDifferenceBounds

end Papers.arxiv_2608_06182
