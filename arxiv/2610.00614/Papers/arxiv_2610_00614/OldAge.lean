module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Gałązka and Hanna Wdowicka, "Total Path
   Length in Power-Weight Recursive Trees: Martingale Limits and Global Fluctuations",
   arXiv:2610.00614 (v1), https://arxiv.org/abs/2610.00614. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_00614.Expectation
public import Papers.arxiv_2610_00614.LimitTheorem

import PaperLib.Probability.Martingale.VanRyzin
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Pathwise Phase Transitions, Summable Old-Age Limit, and Realized Query Costs

This module formalizes the pathwise and $L^2$ phase transition across $\alpha = -1$, the concrete
random constant-time limit in the summable old-age regime $\alpha < -1$, and the realized
conditional root-traversal query cost asymptotics from Corollary 6.6, Section 7, and Section 9 of
Gałązka and Wdowicka, *Total Path Length in Power-Weight Recursive Trees: Martingale Limits and
Global Fluctuations* (`arXiv:2610.00614v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.00614».ae_tendsto_avgDepth_sub_log_of_gt_neg_one`,
  `Papers.«arxiv-2610.00614».tendsto_eLpNorm_avgDepth_sub_log_of_gt_neg_one`,
  `Papers.«arxiv-2610.00614».ae_tendsto_avgDepth_sub_log_log_neg_one`,
  `Papers.«arxiv-2610.00614».tendsto_eLpNorm_avgDepth_sub_log_log_neg_one`,
  `Papers.«arxiv-2610.00614».ae_tendsto_avgDepth_of_lt_neg_one`,
  `Papers.«arxiv-2610.00614».tendsto_eLpNorm_avgDepth_of_lt_neg_one`,
  `Papers.«arxiv-2610.00614».ae_tendsto_totalPathLength_div_mul_log_of_gt_neg_one`,
  `Papers.«arxiv-2610.00614».ae_tendsto_totalPathLength_div_mul_log_log_neg_one`:
  almost-sure and $L^2$ pathwise phase transitions for $T_n / n$ across $\alpha > -1$,
  $\alpha = -1$, and $\alpha < -1$, together with strong laws for $T_n / (n \log n)$ and
  $T_n / (n \log \log n)$.
* `Papers.«arxiv-2610.00614».infiniteWeightedDepth`,
  `Papers.«arxiv-2610.00614».ae_tsum_ennreal_weightedDepth_lt_top`,
  `Papers.«arxiv-2610.00614».ae_summable_weightedDepth_of_lt_neg_one`,
  `Papers.«arxiv-2610.00614».integrable_infiniteWeightedDepth`,
  `Papers.«arxiv-2610.00614».integral_infiniteWeightedDepth_eq_tsum`,
  `Papers.«arxiv-2610.00614».memLp_infiniteWeightedDepth`:
  infinite power-weighted depth series $A_\infty = \sum_{i=1}^\infty i^\alpha D_i$, almost-sure
  finiteness and summability for $\alpha < -1$, integrability, expectation formula, and
  $L^2$-integrability.
* `Papers.«arxiv-2610.00614».oldAgeMu_eq_one_add_div_riemannZeta`,
  `Papers.«arxiv-2610.00614».powerLimitRandomVar_ae_eq_of_lt_neg_one`,
  `Papers.«arxiv-2610.00614».ae_tendsto_avgDepth_eq_one_add_infiniteWeightedDepth`,
  `Papers.«arxiv-2610.00614».tendsto_eLpNorm_avgDepth_sub_one_add_infiniteWeightedDepth`:
  identifications $\mu_\alpha = 1 + \mathbb{E}[A_\infty] / \zeta(-\alpha)$ and
  $Z_\alpha = (A_\infty - \mathbb{E}[A_\infty]) / \zeta(-\alpha)$, and almost-sure and $L^2$
  convergence $T_n / n \to 1 + A_\infty / \zeta(-\alpha)$ for $\alpha < -1$.
* `Papers.«arxiv-2610.00614».condQueryCost`,
  `Papers.«arxiv-2610.00614».ae_condExp_powerSampledTraversalCost_eq_condQueryCost`,
  `Papers.«arxiv-2610.00614».ae_forall_condQueryCost_eq_avgDepth`,
  `Papers.«arxiv-2610.00614».ae_tendsto_condQueryCost_sub_log_of_gt_neg_one`,
  `Papers.«arxiv-2610.00614».ae_tendsto_condQueryCost_sub_log_log_neg_one`,
  `Papers.«arxiv-2610.00614».ae_tendsto_condQueryCost_of_lt_neg_one`,
  `Papers.«arxiv-2610.00614».ae_tendsto_condQueryCost_eq_one_add_infiniteWeightedDepth`:
  realized conditional root-traversal query cost $\mathbb{E}(D_{U_n} \mid T_n^{(\alpha)})$ and its
  almost-sure asymptotic regimes across all $\alpha \in \mathbb{R}$.

## Source correspondence

* Section 6.1, Corollary 6.6 (`cor:pathwise`):
  `ae_tendsto_avgDepth_sub_log_of_gt_neg_one`,
  `tendsto_eLpNorm_avgDepth_sub_log_of_gt_neg_one`,
  `ae_tendsto_avgDepth_sub_log_log_neg_one`,
  `tendsto_eLpNorm_avgDepth_sub_log_log_neg_one`,
  `ae_tendsto_avgDepth_of_lt_neg_one`,
  `tendsto_eLpNorm_avgDepth_of_lt_neg_one`,
  `ae_tendsto_totalPathLength_div_mul_log_of_gt_neg_one`,
  `ae_tendsto_totalPathLength_div_mul_log_log_neg_one`.
* Section 7, Theorem 7.1 (`sec:oldage`, `thm:old-random`, `eq:old-pathwise`):
  `infiniteWeightedDepth`, `lintegral_tsum_weightedDepth_lt_top`,
  `ae_tsum_ennreal_weightedDepth_lt_top`, `ae_summable_weightedDepth_of_lt_neg_one`,
  `integrable_infiniteWeightedDepth`, `integral_infiniteWeightedDepth_eq_tsum`,
  `ae_tendsto_weightedDepthSum_of_lt_neg_one`,
  `tendsto_integral_weightedDepthSum_of_lt_neg_one`,
  `tendsto_eLpNorm_one_weightedDepthSum_of_lt_neg_one`,
  `oldAgeMu_eq_one_add_div_riemannZeta`, `powerLimitRandomVar_ae_eq_of_lt_neg_one`,
  `memLp_infiniteWeightedDepth`, `ae_tendsto_avgDepth_eq_one_add_infiniteWeightedDepth`,
  `tendsto_eLpNorm_avgDepth_sub_one_add_infiniteWeightedDepth`.
* Section 9, Corollary 9.1 (`sec:alg`, `cor:query`):
  `treeQuerySigma_eq_comap_treeFiltration`, `condQueryCost`,
  `ae_condExp_powerSampledTraversalCost_eq_condQueryCost`,
  `ae_forall_condQueryCost_eq_avgDepth`, `condQueryCost_ae_eq_avgDepth`,
  `ae_tendsto_condQueryCost_sub_log_of_gt_neg_one`,
  `ae_tendsto_condQueryCost_sub_log_log_neg_one`,
  `ae_tendsto_condQueryCost_of_lt_neg_one`,
  `ae_tendsto_condQueryCost_eq_one_add_infiniteWeightedDepth`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_00614

/-! ### Pathwise and $L^2$ Phase Transitions Across $\alpha = -1$ -/

private theorem sum_Icc_one_eq_sum_range_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ i ∈ Finset.Icc 1 n, f i = ∑ k ∈ Finset.range n, f (k + 1) := by
  have h : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [h, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_right]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm]

private theorem ae_tendsto_avgDepth_sub_of_tendsto_expected (α : ℝ) (d : ℕ → ℝ) (c : ℝ)
    (hd : Filter.Tendsto
      (fun n : ℕ ↦ (∫ ω, totalPathLength n ω ∂powerTreeMeasure α) / (n : ℝ) - d n)
      Filter.atTop (nhds c)) :
    ∀ᵐ ω ∂powerTreeMeasure α,
      Filter.Tendsto (fun n : ℕ ↦ totalPathLength n ω / (n : ℝ) - d n)
        Filter.atTop (nhds (c + powerLimitRandomVar α ω)) := by
  filter_upwards [ae_tendsto_powerCenteredPathLength_div α] with ω hω
  exact (hd.add hω).congr fun n ↦ by rw [sub_div]; ring

private theorem tendsto_eLpNorm_const_of_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    {δ : ℕ → ℝ} (hδ : Filter.Tendsto δ Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ ↦ eLpNorm (fun _ : Ω ↦ δ n) p μ) Filter.atTop (nhds 0) := by
  have heq : (fun n : ℕ ↦ eLpNorm (fun _ : Ω ↦ δ n) p μ) =
      fun n : ℕ ↦ ENNReal.ofReal ‖δ n‖ := by
    ext n
    rw [eLpNorm_const' (δ n) hp0 hptop, measure_univ, ENNReal.one_rpow, mul_one, ofReal_norm]
  rw [heq, show (0 : ℝ≥0∞) = ENNReal.ofReal ‖(0 : ℝ)‖ by simp]
  exact (ENNReal.continuous_ofReal.comp continuous_norm).continuousAt.tendsto.comp hδ

private theorem tendsto_eLpNorm_avgDepth_sub_of_tendsto_expected (α : ℝ) (d : ℕ → ℝ) (c : ℝ)
    (hd : Filter.Tendsto
      (fun n : ℕ ↦ (∫ ω, totalPathLength n ω ∂powerTreeMeasure α) / (n : ℝ) - d n)
      Filter.atTop (nhds c)) :
    Filter.Tendsto
      (fun n : ℕ ↦ MeasureTheory.eLpNorm
        ((fun ω ↦ totalPathLength n ω / (n : ℝ) - d n) -
          fun ω ↦ c + powerLimitRandomVar α ω)
        2 (powerTreeMeasure α))
      Filter.atTop (nhds 0) := by
  let μ := powerTreeMeasure α
  let Y : ℕ → TreeSampleSpace → ℝ :=
    fun n ↦ (fun ω ↦ (totalPathLength n ω - ∫ ω', totalPathLength n ω' ∂μ) / (n : ℝ)) -
      powerLimitRandomVar α
  let δ : ℕ → ℝ := fun n ↦ (∫ ω, totalPathLength n ω ∂μ) / (n : ℝ) - d n - c
  have hδ0 : Filter.Tendsto δ Filter.atTop (nhds 0) := by
    have h := hd.sub_const c
    rwa [sub_self] at h
  have hconst : Filter.Tendsto (fun n : ℕ ↦ eLpNorm (fun _ : TreeSampleSpace ↦ δ n) 2 μ)
      Filter.atTop (nhds 0) :=
    tendsto_eLpNorm_const_of_tendsto_zero μ (by norm_num) (by norm_num) hδ0
  have hsum : Filter.Tendsto
      (fun n : ℕ ↦ eLpNorm (Y n) 2 μ + eLpNorm (fun _ : TreeSampleSpace ↦ δ n) 2 μ)
      Filter.atTop (nhds 0) := by
    have h := (tendsto_eLpNorm_powerCenteredPathLength_div α).add hconst
    rwa [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall fun n ↦ ?_)
  have hdecomp :
      ((fun ω ↦ totalPathLength n ω / (n : ℝ) - d n) -
          fun ω ↦ c + powerLimitRandomVar α ω) =
        Y n + fun _ : TreeSampleSpace ↦ δ n := by
    ext ω
    simp only [Pi.sub_apply, Pi.add_apply, Y, δ]
    rw [sub_div]
    ring
  rw [hdecomp]
  exact eLpNorm_add_le one_le_two

/-- Supercritical pathwise convergence: for $\alpha > -1$,
$T_n / n - (\alpha + 1) \log n \to \kappa_\alpha + Z_\alpha$ almost surely. -/
theorem ae_tendsto_avgDepth_sub_log_of_gt_neg_one {α : ℝ} (hα : -1 < α) :
    ∀ᵐ ω ∂powerTreeMeasure α,
      Filter.Tendsto (fun n : ℕ ↦ totalPathLength n ω / (n : ℝ) - (α + 1) * Real.log n)
        Filter.atTop (nhds (supercritKappa α + powerLimitRandomVar α ω)) :=
  ae_tendsto_avgDepth_sub_of_tendsto_expected α (fun n ↦ (α + 1) * Real.log n)
    (supercritKappa α) (tendsto_expectedAvgDepth_sub_log_of_gt_neg_one hα)

/-- Supercritical $L^2$ convergence: for $\alpha > -1$,
$T_n / n - (\alpha + 1) \log n \to \kappa_\alpha + Z_\alpha$ in $L^2$. -/
theorem tendsto_eLpNorm_avgDepth_sub_log_of_gt_neg_one {α : ℝ} (hα : -1 < α) :
    Filter.Tendsto
      (fun n : ℕ ↦ MeasureTheory.eLpNorm
        ((fun ω ↦ totalPathLength n ω / (n : ℝ) - (α + 1) * Real.log n) -
          fun ω ↦ supercritKappa α + powerLimitRandomVar α ω)
        2 (powerTreeMeasure α))
      Filter.atTop (nhds 0) :=
  tendsto_eLpNorm_avgDepth_sub_of_tendsto_expected α (fun n ↦ (α + 1) * Real.log n)
    (supercritKappa α) (tendsto_expectedAvgDepth_sub_log_of_gt_neg_one hα)

/-- Critical pathwise convergence: at $\alpha = -1$,
$T_n / n - \log \log n \to \kappa_{-1} + Z_{-1}$ almost surely. -/
theorem ae_tendsto_avgDepth_sub_log_log_neg_one :
    ∀ᵐ ω ∂powerTreeMeasure (-1),
      Filter.Tendsto (fun n : ℕ ↦ totalPathLength n ω / (n : ℝ) - Real.log (Real.log n))
        Filter.atTop (nhds (criticalKappa + powerLimitRandomVar (-1) ω)) :=
  ae_tendsto_avgDepth_sub_of_tendsto_expected (-1) (fun n ↦ Real.log (Real.log n))
    criticalKappa tendsto_expectedAvgDepth_sub_log_log_neg_one

/-- Critical $L^2$ convergence: at $\alpha = -1$,
$T_n / n - \log \log n \to \kappa_{-1} + Z_{-1}$ in $L^2$. -/
theorem tendsto_eLpNorm_avgDepth_sub_log_log_neg_one :
    Filter.Tendsto
      (fun n : ℕ ↦ MeasureTheory.eLpNorm
        ((fun ω ↦ totalPathLength n ω / (n : ℝ) - Real.log (Real.log n)) -
          fun ω ↦ criticalKappa + powerLimitRandomVar (-1) ω)
        2 (powerTreeMeasure (-1)))
      Filter.atTop (nhds 0) :=
  tendsto_eLpNorm_avgDepth_sub_of_tendsto_expected (-1) (fun n ↦ Real.log (Real.log n))
    criticalKappa tendsto_expectedAvgDepth_sub_log_log_neg_one

/-- Old-age pathwise convergence: for $\alpha < -1$,
$T_n / n \to \mu_\alpha + Z_\alpha$ almost surely. -/
theorem ae_tendsto_avgDepth_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    ∀ᵐ ω ∂powerTreeMeasure α,
      Filter.Tendsto (fun n : ℕ ↦ totalPathLength n ω / (n : ℝ))
        Filter.atTop (nhds (oldAgeMu α + powerLimitRandomVar α ω)) := by
  have hd : Filter.Tendsto
      (fun n : ℕ ↦ (∫ ω, totalPathLength n ω ∂powerTreeMeasure α) / (n : ℝ) - 0)
      Filter.atTop (nhds (oldAgeMu α)) := by
    simpa only [sub_zero] using tendsto_expectedAvgDepth_of_lt_neg_one hα
  filter_upwards [ae_tendsto_avgDepth_sub_of_tendsto_expected α (fun _ ↦ 0) (oldAgeMu α) hd]
    with ω hω
  simpa only [sub_zero] using hω

/-- Old-age $L^2$ convergence: for $\alpha < -1$,
$T_n / n \to \mu_\alpha + Z_\alpha$ in $L^2$. -/
theorem tendsto_eLpNorm_avgDepth_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    Filter.Tendsto
      (fun n : ℕ ↦ MeasureTheory.eLpNorm
        ((fun ω ↦ totalPathLength n ω / (n : ℝ)) -
          fun ω ↦ oldAgeMu α + powerLimitRandomVar α ω)
        2 (powerTreeMeasure α))
      Filter.atTop (nhds 0) := by
  have hd : Filter.Tendsto
      (fun n : ℕ ↦ (∫ ω, totalPathLength n ω ∂powerTreeMeasure α) / (n : ℝ) - 0)
      Filter.atTop (nhds (oldAgeMu α)) := by
    simpa only [sub_zero] using tendsto_expectedAvgDepth_of_lt_neg_one hα
  simpa only [sub_zero] using
    tendsto_eLpNorm_avgDepth_sub_of_tendsto_expected α (fun _ ↦ 0) (oldAgeMu α) hd

/-- Supercritical strong law for total path length: for $\alpha > -1$,
$T_n / (n \log n) \to \alpha + 1$ almost surely. -/
theorem ae_tendsto_totalPathLength_div_mul_log_of_gt_neg_one {α : ℝ} (hα : -1 < α) :
    ∀ᵐ ω ∂powerTreeMeasure α,
      Filter.Tendsto (fun n : ℕ ↦ totalPathLength n ω / ((n : ℝ) * Real.log n))
        Filter.atTop (nhds (α + 1)) := by
  have hlog_top : Filter.Tendsto (fun n : ℕ ↦ Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_inv : Filter.Tendsto (fun n : ℕ ↦ (Real.log n)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hlog_top
  filter_upwards [ae_tendsto_avgDepth_sub_log_of_gt_neg_one hα] with ω hω
  have hmul : Filter.Tendsto
      (fun n : ℕ ↦ (totalPathLength n ω / (n : ℝ) - (α + 1) * Real.log n) *
        (Real.log n)⁻¹ + (α + 1))
      Filter.atTop (nhds (α + 1)) := by
    simpa only [mul_zero, zero_add] using (hω.mul hlog_inv).add_const (α + 1)
  refine hmul.congr' ?_
  filter_upwards [hlog_top.eventually_gt_atTop 0] with n hn
  have hne : Real.log n ≠ 0 := hn.ne'
  rw [← div_eq_mul_inv, sub_div, mul_div_cancel_right₀ _ hne, sub_add_cancel, div_div]

/-- Critical strong law for total path length: at $\alpha = -1$,
$T_n / (n \log \log n) \to 1$ almost surely. -/
theorem ae_tendsto_totalPathLength_div_mul_log_log_neg_one :
    ∀ᵐ ω ∂powerTreeMeasure (-1),
      Filter.Tendsto (fun n : ℕ ↦ totalPathLength n ω / ((n : ℝ) * Real.log (Real.log n)))
        Filter.atTop (nhds 1) := by
  have hll_top : Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hll_inv : Filter.Tendsto (fun n : ℕ ↦ (Real.log (Real.log n))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hll_top
  filter_upwards [ae_tendsto_avgDepth_sub_log_log_neg_one] with ω hω
  have hmul : Filter.Tendsto
      (fun n : ℕ ↦ (totalPathLength n ω / (n : ℝ) - Real.log (Real.log n)) *
        (Real.log (Real.log n))⁻¹ + 1)
      Filter.atTop (nhds 1) := by
    simpa only [mul_zero, zero_add] using (hω.mul hll_inv).add_const 1
  refine hmul.congr' ?_
  filter_upwards [hll_top.eventually_gt_atTop 0] with n hn
  have hne : Real.log (Real.log n) ≠ 0 := hn.ne'
  rw [← div_eq_mul_inv, sub_div, div_self hne, sub_add_cancel, div_div]

/-! ### Random Constant-Time Limit in the Summable Old-Age Phase ($\alpha < -1$) -/

/-- Infinite power-weighted depth series
$A_\infty(\omega) = \sum_{i=1}^\infty i^\alpha D_i(\omega)$. -/
noncomputable def infiniteWeightedDepth (α : ℝ) (ω : TreeSampleSpace) : ℝ :=
  ∑' i : ℕ, ((i + 1 : ℝ) ^ α) * (vertexDepth (i + 1) ω : ℝ)

/-- Unfolding identity for `infiniteWeightedDepth`. -/
theorem infiniteWeightedDepth_def (α : ℝ) (ω : TreeSampleSpace) :
    infiniteWeightedDepth α ω =
      ∑' i : ℕ, ((i + 1 : ℝ) ^ α) * (vertexDepth (i + 1) ω : ℝ) := by
  rfl

/-- Pointwise nonnegativity $A_\infty(\omega) \ge 0$ for every $\alpha \in \mathbb{R}$ and sample
$\omega$. -/
theorem infiniteWeightedDepth_nonneg (α : ℝ) (ω : TreeSampleSpace) :
    0 ≤ infiniteWeightedDepth α ω := by
  rw [infiniteWeightedDepth_def]
  exact tsum_nonneg fun i ↦ by positivity

private theorem summable_nat_succ_rpow {α : ℝ} (hα : α < -1) :
    Summable (fun i : ℕ ↦ (i + 1 : ℝ) ^ α) := by
  have hs : Summable (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) ^ α) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hα)
  simpa only [Nat.cast_add, Nat.cast_one] using hs

private theorem weightedDepthTerm_nonneg (α : ℝ) (i : ℕ) (ω : TreeSampleSpace) :
    0 ≤ ((i + 1 : ℝ) ^ α) * (vertexDepth (i + 1) ω : ℝ) := by
  positivity

private theorem integrable_weightedDepthTerm (α : ℝ) (i : ℕ) :
    Integrable (fun ω ↦ ((i + 1 : ℝ) ^ α) * (vertexDepth (i + 1) ω : ℝ))
      (powerTreeMeasure α) := by
  rw [powerTreeMeasure_def]
  exact ((memLp_vertexDepth (powerWeight α) (powerWeight_pos α) (i + 1) 1).integrable
    le_rfl).const_mul ((i + 1 : ℝ) ^ α)

private theorem integral_vertexDepth_succ_le_oldAgeMu {α : ℝ} (hα : α < -1) (i : ℕ) :
    (∫ ω, (vertexDepth (i + 1) ω : ℝ) ∂powerTreeMeasure α) ≤ oldAgeMu α := by
  rw [powerTreeMeasure_def, integral_vertexDepth_eq (powerWeight_pos α) (Nat.le_add_left 1 i),
    Nat.add_sub_cancel, sum_Icc_one_eq_sum_range_succ, oldAgeMu_def]
  have hcongr : (∑ k ∈ Finset.range i, attachmentProb (powerWeight α) (k + 1)) =
      ∑ k ∈ Finset.range i, powerAttachmentProb α (k + 1) :=
    Finset.sum_congr rfl fun k _ ↦ (powerAttachmentProb_def α (k + 1)).symm
  rw [hcongr]
  exact (summable_powerAttachmentProb_of_lt_neg_one hα).sum_le_tsum (Finset.range i) fun k _ ↦ by
    rw [powerAttachmentProb_def]
    exact (attachmentProb_pos (powerWeight_pos α) (Nat.le_add_left 1 k)).le

private theorem summable_rpow_mul_integral_vertexDepth {α : ℝ} (hα : α < -1) :
    Summable (fun i : ℕ ↦
      ((i + 1 : ℝ) ^ α) * ∫ ω, (vertexDepth (i + 1) ω : ℝ) ∂powerTreeMeasure α) := by
  refine Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (by positivity) (integral_nonneg fun _ ↦ Nat.cast_nonneg _))
    (fun i ↦ mul_le_mul_of_nonneg_left (integral_vertexDepth_succ_le_oldAgeMu hα i)
      (by positivity))
    ((summable_nat_succ_rpow hα).mul_right (oldAgeMu α))

private theorem summable_integral_weightedDepthTerm {α : ℝ} (hα : α < -1) :
    Summable (fun i : ℕ ↦
      ∫ ω, ((i + 1 : ℝ) ^ α) * (vertexDepth (i + 1) ω : ℝ) ∂powerTreeMeasure α) :=
  (summable_rpow_mul_integral_vertexDepth hα).congr fun i ↦
    (integral_const_mul ((i + 1 : ℝ) ^ α) _).symm

/-- For $\alpha < -1$, the monotone Tonelli expectation
$\mathbb{E}[\sum_{i=1}^\infty i^\alpha D_i]$ in $\mathbb{R}_{\ge 0}^\infty$ is strictly finite. -/
theorem lintegral_tsum_weightedDepth_lt_top {α : ℝ} (hα : α < -1) :
    (∫⁻ ω, ∑' i : ℕ, ENNReal.ofReal (((i + 1 : ℝ) ^ α) * (vertexDepth (i + 1) ω : ℝ))
      ∂powerTreeMeasure α) < ⊤ := by
  have hf_ae : ∀ i : ℕ, AEMeasurable
      (fun ω ↦ ENNReal.ofReal (((i + 1 : ℝ) ^ α) * (vertexDepth (i + 1) ω : ℝ)))
      (powerTreeMeasure α) :=
    fun i ↦ (integrable_weightedDepthTerm α i).aemeasurable.ennreal_ofReal
  rw [lintegral_tsum hf_ae, lt_top_iff_ne_top]
  have hterm : ∀ i : ℕ,
      (∫⁻ ω, ENNReal.ofReal (((i + 1 : ℝ) ^ α) * (vertexDepth (i + 1) ω : ℝ))
        ∂powerTreeMeasure α) =
        ENNReal.ofReal
          (∫ ω, ((i + 1 : ℝ) ^ α) * (vertexDepth (i + 1) ω : ℝ) ∂powerTreeMeasure α) :=
    fun i ↦ (ofReal_integral_eq_lintegral_ofReal (integrable_weightedDepthTerm α i)
      (Eventually.of_forall (weightedDepthTerm_nonneg α i))).symm
  simp_rw [hterm]
  exact (summable_integral_weightedDepthTerm hα).tsum_ofReal_ne_top

/-- In the summable old-age phase $\alpha < -1$, $A_\infty < \infty$ almost surely in
$\mathbb{R}_{\ge 0}^\infty$. -/
theorem ae_tsum_ennreal_weightedDepth_lt_top {α : ℝ} (hα : α < -1) :
    ∀ᵐ ω ∂powerTreeMeasure α,
      (∑' i : ℕ, ENNReal.ofReal (((i + 1 : ℝ) ^ α) * (vertexDepth (i + 1) ω : ℝ))) < ⊤ := by
  have hf_ae : ∀ i : ℕ, AEMeasurable
      (fun ω ↦ ENNReal.ofReal (((i + 1 : ℝ) ^ α) * (vertexDepth (i + 1) ω : ℝ)))
      (powerTreeMeasure α) :=
    fun i ↦ (integrable_weightedDepthTerm α i).aemeasurable.ennreal_ofReal
  exact ae_lt_top' (AEMeasurable.tsum hf_ae) (lintegral_tsum_weightedDepth_lt_top hα).ne

/-- In the summable old-age phase $\alpha < -1$, the weighted depth series
$\sum_{i=1}^\infty i^\alpha D_i$ is summable in $\mathbb{R}$ almost surely. -/
theorem ae_summable_weightedDepth_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    ∀ᵐ ω ∂powerTreeMeasure α,
      Summable (fun i : ℕ ↦ ((i + 1 : ℝ) ^ α) * (vertexDepth (i + 1) ω : ℝ)) :=
  ProbabilityTheory.ae_summable_of_summable_integral
    (integrable_weightedDepthTerm α)
    (fun i ↦ Eventually.of_forall (weightedDepthTerm_nonneg α i))
    (summable_integral_weightedDepthTerm hα)

private theorem powerWeightedDepthSum_eq_sum_range (α : ℝ) (n : ℕ) (ω : TreeSampleSpace) :
    weightedDepthSum (powerWeight α) n ω =
      ∑ i ∈ Finset.range n, ((i + 1 : ℝ) ^ α) * (vertexDepth (i + 1) ω : ℝ) := by
  rw [weightedDepthSum_def, sum_Icc_one_eq_sum_range_succ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [powerWeight_def, Nat.cast_add, Nat.cast_one]

/-- For $\alpha < -1$, the partial weighted depth sums $A_n$ converge almost surely to
$A_\infty$. -/
theorem ae_tendsto_weightedDepthSum_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    ∀ᵐ ω ∂powerTreeMeasure α,
      Filter.Tendsto (fun n : ℕ ↦ weightedDepthSum (powerWeight α) n ω)
        Filter.atTop (nhds (infiniteWeightedDepth α ω)) := by
  filter_upwards [ae_summable_weightedDepth_of_lt_neg_one hα] with ω hω
  rw [infiniteWeightedDepth_def]
  exact hω.hasSum.tendsto_sum_nat.congr fun n ↦ (powerWeightedDepthSum_eq_sum_range α n ω).symm

/-- For $\alpha < -1$, the infinite weighted depth random variable $A_\infty$ is integrable under
`powerTreeMeasure α`. -/
theorem integrable_infiniteWeightedDepth {α : ℝ} (hα : α < -1) :
    MeasureTheory.Integrable (infiniteWeightedDepth α) (powerTreeMeasure α) := by
  refine ⟨aestronglyMeasurable_of_tendsto_ae Filter.atTop
    (fun n ↦ ?_) (ae_tendsto_weightedDepthSum_of_lt_neg_one hα), ?_⟩
  · rw [powerTreeMeasure_def]
    exact (memLp_weightedDepthSum (powerWeight α) (powerWeight_pos α) n 1).aestronglyMeasurable
  · change (∫⁻ ω, ‖infiniteWeightedDepth α ω‖ₑ ∂powerTreeMeasure α) < ⊤
    refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) (lintegral_tsum_weightedDepth_lt_top hα)
    rw [← ofReal_norm, Real.norm_of_nonneg (infiniteWeightedDepth_nonneg α ω),
      infiniteWeightedDepth_def]
    by_cases hs : Summable (fun i : ℕ ↦ ((i + 1 : ℝ) ^ α) * (vertexDepth (i + 1) ω : ℝ))
    · rw [ENNReal.ofReal_tsum_of_nonneg (fun i ↦ weightedDepthTerm_nonneg α i ω) hs]
    · rw [tsum_eq_zero_of_not_summable hs, ENNReal.ofReal_zero]
      exact bot_le

/-- Tonelli expectation formula
$\mathbb{E}[A_\infty] = \sum_{i=1}^\infty i^\alpha \mathbb{E}[D_i]$ for $\alpha < -1$. -/
theorem integral_infiniteWeightedDepth_eq_tsum {α : ℝ} (hα : α < -1) :
    (∫ ω, infiniteWeightedDepth α ω ∂powerTreeMeasure α) =
      ∑' i : ℕ, ((i + 1 : ℝ) ^ α) * ∫ ω, (vertexDepth (i + 1) ω : ℝ) ∂powerTreeMeasure α := by
  have hnorm_sum : Summable (fun i : ℕ ↦
      ∫ ω, ‖((i + 1 : ℝ) ^ α) * (vertexDepth (i + 1) ω : ℝ)‖ ∂powerTreeMeasure α) := by
    refine (summable_integral_weightedDepthTerm hα).congr fun i ↦ ?_
    exact integral_congr_ae (Eventually.of_forall fun ω ↦
      (Real.norm_of_nonneg (weightedDepthTerm_nonneg α i ω)).symm)
  have htsum := (integral_tsum_of_summable_integral_norm
    (integrable_weightedDepthTerm α) hnorm_sum).symm
  rw [show (fun a : TreeSampleSpace ↦
      ∑' i : ℕ, ((i + 1 : ℝ) ^ α) * (vertexDepth (i + 1) a : ℝ)) =
      infiniteWeightedDepth α from (funext (infiniteWeightedDepth_def α)).symm] at htsum
  rw [htsum]
  exact tsum_congr fun i ↦ integral_const_mul ((i + 1 : ℝ) ^ α) _

/-- For $\alpha < -1$, $\mathbb{E}[A_n] \to \mathbb{E}[A_\infty]$ as $n \to \infty$. -/
theorem tendsto_integral_weightedDepthSum_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∫ ω, weightedDepthSum (powerWeight α) n ω ∂powerTreeMeasure α)
      Filter.atTop (nhds (∫ ω, infiniteWeightedDepth α ω ∂powerTreeMeasure α)) := by
  rw [integral_infiniteWeightedDepth_eq_tsum hα]
  refine (summable_rpow_mul_integral_vertexDepth hα).hasSum.tendsto_sum_nat.congr fun n ↦ ?_
  have hfun : weightedDepthSum (powerWeight α) n =
      fun ω ↦ ∑ i ∈ Finset.range n, ((i + 1 : ℝ) ^ α) * (vertexDepth (i + 1) ω : ℝ) :=
    funext (powerWeightedDepthSum_eq_sum_range α n)
  rw [hfun, integral_finsetSum (Finset.range n) fun i _ ↦ integrable_weightedDepthTerm α i]
  exact Finset.sum_congr rfl fun i _ ↦ (integral_const_mul ((i + 1 : ℝ) ^ α) _).symm

/-- Monotone $L^1$ convergence $A_n \to A_\infty$ in the summable old-age phase $\alpha < -1$. -/
theorem tendsto_eLpNorm_one_weightedDepthSum_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    Filter.Tendsto
      (fun n : ℕ ↦ MeasureTheory.eLpNorm
        (weightedDepthSum (powerWeight α) n - infiniteWeightedDepth α)
        1 (powerTreeMeasure α))
      Filter.atTop (nhds 0) := by
  let μ := powerTreeMeasure α
  have hdiff_tendsto : Filter.Tendsto
      (fun n : ℕ ↦ (∫ ω, infiniteWeightedDepth α ω ∂μ) -
        ∫ ω, weightedDepthSum (powerWeight α) n ω ∂μ)
      Filter.atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := ∫ ω, infiniteWeightedDepth α ω ∂powerTreeMeasure α)).sub
      (tendsto_integral_weightedDepthSum_of_lt_neg_one hα)
    rwa [sub_self] at h
  have hofReal : Filter.Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal
        ((∫ ω, infiniteWeightedDepth α ω ∂μ) -
          ∫ ω, weightedDepthSum (powerWeight α) n ω ∂μ))
      Filter.atTop (nhds 0) := by
    rw [show (0 : ℝ≥0∞) = ENNReal.ofReal 0 by simp]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hdiff_tendsto
  refine hofReal.congr fun n ↦ ?_
  have hAn_int : Integrable (weightedDepthSum (powerWeight α) n) μ := by
    rw [show μ = powerTreeMeasure α from rfl, powerTreeMeasure_def]
    exact (memLp_weightedDepthSum (powerWeight α) (powerWeight_pos α) n 1).integrable le_rfl
  have hAinf_int : Integrable (infiniteWeightedDepth α) μ := integrable_infiniteWeightedDepth hα
  have hsub_int : Integrable (weightedDepthSum (powerWeight α) n - infiniteWeightedDepth α) μ :=
    hAn_int.sub hAinf_int
  have hle_ae : weightedDepthSum (powerWeight α) n ≤ᵐ[μ] infiniteWeightedDepth α := by
    filter_upwards [ae_summable_weightedDepth_of_lt_neg_one hα] with ω hω
    rw [powerWeightedDepthSum_eq_sum_range, infiniteWeightedDepth_def]
    exact hω.sum_le_tsum (Finset.range n) fun i _ ↦ weightedDepthTerm_nonneg α i ω
  rw [← integral_sub hAinf_int hAn_int,
    (memLp_one_iff_integrable.mpr hsub_int).eLpNorm_eq_integral_rpow_norm one_ne_zero
      ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one, inv_one, Real.rpow_one]
  congr 1
  refine integral_congr_ae (hle_ae.mono fun ω hle ↦ ?_)
  dsimp only [Pi.sub_apply]
  rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]

/-- Old-age mean depth identification
$\mu_\alpha = 1 + \mathbb{E}[A_\infty] / \zeta(-\alpha)$ for $\alpha < -1$. -/
theorem oldAgeMu_eq_one_add_div_riemannZeta {α : ℝ} (hα : α < -1) :
    oldAgeMu α =
      1 + (∫ ω, infiniteWeightedDepth α ω ∂powerTreeMeasure α) /
        (riemannZeta (-(α : ℂ))).re := by
  have hζ_pos : 0 < (riemannZeta (-(α : ℂ))).re := riemannZeta_neg_re_pos hα
  have hL : Filter.Tendsto
      (fun n : ℕ ↦ ∫ ω, (vertexDepth (n + 1) ω : ℝ) ∂powerTreeMeasure α)
      Filter.atTop (nhds (oldAgeMu α)) := by
    rw [oldAgeMu_def]
    refine (summable_powerAttachmentProb_of_lt_neg_one hα).hasSum.tendsto_sum_nat.congr fun n ↦ ?_
    rw [powerTreeMeasure_def, integral_vertexDepth_eq (powerWeight_pos α) (Nat.le_add_left 1 n),
      Nat.add_sub_cancel, sum_Icc_one_eq_sum_range_succ]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [powerAttachmentProb_def]
  have hR_lim : Filter.Tendsto
      (fun n : ℕ ↦ 1 + (∫ ω, weightedDepthSum (powerWeight α) n ω ∂powerTreeMeasure α) /
        powerCumulativeWeight α n)
      Filter.atTop
      (nhds (1 + (∫ ω, infiniteWeightedDepth α ω ∂powerTreeMeasure α) /
        (riemannZeta (-(α : ℂ))).re)) :=
    tendsto_const_nhds.add ((tendsto_integral_weightedDepthSum_of_lt_neg_one hα).div
      (tendsto_powerCumulativeWeight_of_lt_neg_one hα) hζ_pos.ne')
  have hR : Filter.Tendsto
      (fun n : ℕ ↦ ∫ ω, (vertexDepth (n + 1) ω : ℝ) ∂powerTreeMeasure α)
      Filter.atTop
      (nhds (1 + (∫ ω, infiniteWeightedDepth α ω ∂powerTreeMeasure α) /
        (riemannZeta (-(α : ℂ))).re)) := by
    refine hR_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [powerTreeMeasure_def, powerCumulativeWeight_def,
      integral_vertexDepth_succ_eq_one_add_div (powerWeight_pos α) hn]
  exact tendsto_nhds_unique hL hR

/-- Old-age martingale limit identification
$Z_\alpha = (A_\infty - \mathbb{E}[A_\infty]) / \zeta(-\alpha)$ almost surely for
$\alpha < -1$. -/
theorem powerLimitRandomVar_ae_eq_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    powerLimitRandomVar α =ᵐ[powerTreeMeasure α]
      fun ω ↦ (infiniteWeightedDepth α ω -
        ∫ ω', infiniteWeightedDepth α ω' ∂powerTreeMeasure α) /
          (riemannZeta (-(α : ℂ))).re := by
  have hζ_pos : 0 < (riemannZeta (-(α : ℂ))).re := riemannZeta_neg_re_pos hα
  filter_upwards [ae_tendsto_powerWeightedDepthMartingale' α,
    ae_tendsto_weightedDepthSum_of_lt_neg_one hα] with ω hM hA
  have hnum : Filter.Tendsto
      (fun n : ℕ ↦ weightedDepthSum (powerWeight α) n ω -
        ∫ ω', weightedDepthSum (powerWeight α) n ω' ∂powerTreeMeasure α)
      Filter.atTop
      (nhds (infiniteWeightedDepth α ω -
        ∫ ω', infiniteWeightedDepth α ω' ∂powerTreeMeasure α)) :=
    hA.sub (tendsto_integral_weightedDepthSum_of_lt_neg_one hα)
  have hquot : Filter.Tendsto
      (fun n : ℕ ↦ (weightedDepthSum (powerWeight α) n ω -
        ∫ ω', weightedDepthSum (powerWeight α) n ω' ∂powerTreeMeasure α) /
          powerCumulativeWeight α n)
      Filter.atTop
      (nhds ((infiniteWeightedDepth α ω -
        ∫ ω', infiniteWeightedDepth α ω' ∂powerTreeMeasure α) /
          (riemannZeta (-(α : ℂ))).re)) :=
    hnum.div (tendsto_powerCumulativeWeight_of_lt_neg_one hα) hζ_pos.ne'
  have hM' : Filter.Tendsto
      (fun n : ℕ ↦ weightedDepthMartingale (powerWeight α) (powerWeight_pos α) n ω)
      Filter.atTop
      (nhds ((infiniteWeightedDepth α ω -
        ∫ ω', infiniteWeightedDepth α ω' ∂powerTreeMeasure α) /
          (riemannZeta (-(α : ℂ))).re)) := by
    refine hquot.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [weightedDepthMartingale_of_pos (powerWeight_pos α) hn ω, centeredWeightedDepthSum_def,
      ← powerTreeMeasure_def, ← powerCumulativeWeight_def]
  exact tendsto_nhds_unique hM hM'

/-- For $\alpha < -1$, the infinite weighted depth random variable $A_\infty$ belongs to $L^2$. -/
theorem memLp_infiniteWeightedDepth {α : ℝ} (hα : α < -1) :
    MeasureTheory.MemLp (infiniteWeightedDepth α) 2 (powerTreeMeasure α) := by
  let ζ : ℝ := (riemannZeta (-(α : ℂ))).re
  have hζ_ne : ζ ≠ 0 := (riemannZeta_neg_re_pos hα).ne'
  let c : ℝ := ∫ ω', infiniteWeightedDepth α ω' ∂powerTreeMeasure α
  have hlin : MemLp (fun ω ↦ ζ * powerLimitRandomVar α ω + c) 2 (powerTreeMeasure α) :=
    ((memLp_powerLimitRandomVar α).const_mul ζ).add (memLp_const c)
  refine hlin.ae_eq ?_
  filter_upwards [powerLimitRandomVar_ae_eq_of_lt_neg_one hα] with ω hω
  dsimp only [ζ, c] at hω ⊢
  rw [hω, mul_div_cancel₀ _ hζ_ne, sub_add_cancel]

private theorem ae_oldAgeMu_add_powerLimitRandomVar {α : ℝ} (hα : α < -1) :
    (fun ω ↦ oldAgeMu α + powerLimitRandomVar α ω) =ᵐ[powerTreeMeasure α]
      fun ω ↦ 1 + infiniteWeightedDepth α ω / (riemannZeta (-(α : ℂ))).re := by
  filter_upwards [powerLimitRandomVar_ae_eq_of_lt_neg_one hα] with ω hω
  rw [oldAgeMu_eq_one_add_div_riemannZeta hα, hω, add_assoc, ← add_div, add_sub_cancel]

/-- Concrete almost-sure constant-time limit in the summable old-age phase: for $\alpha < -1$,
$T_n / n \to 1 + A_\infty / \zeta(-\alpha)$ almost surely. -/
theorem ae_tendsto_avgDepth_eq_one_add_infiniteWeightedDepth {α : ℝ} (hα : α < -1) :
    ∀ᵐ ω ∂powerTreeMeasure α,
      Filter.Tendsto (fun n : ℕ ↦ totalPathLength n ω / (n : ℝ))
        Filter.atTop
        (nhds (1 + infiniteWeightedDepth α ω / (riemannZeta (-(α : ℂ))).re)) := by
  filter_upwards [ae_tendsto_avgDepth_of_lt_neg_one hα,
    ae_oldAgeMu_add_powerLimitRandomVar hα] with ω hlim heq
  rwa [← heq]

/-- Concrete $L^2$ constant-time limit in the summable old-age phase: for $\alpha < -1$,
$T_n / n \to 1 + A_\infty / \zeta(-\alpha)$ in $L^2$. -/
theorem tendsto_eLpNorm_avgDepth_sub_one_add_infiniteWeightedDepth {α : ℝ} (hα : α < -1) :
    Filter.Tendsto
      (fun n : ℕ ↦ MeasureTheory.eLpNorm
        ((fun ω ↦ totalPathLength n ω / (n : ℝ)) -
          fun ω ↦ 1 + infiniteWeightedDepth α ω / (riemannZeta (-(α : ℂ))).re)
        2 (powerTreeMeasure α))
      Filter.atTop (nhds 0) := by
  refine (tendsto_eLpNorm_avgDepth_of_lt_neg_one hα).congr fun n ↦ ?_
  refine eLpNorm_congr_ae ?_
  filter_upwards [ae_oldAgeMu_add_powerLimitRandomVar hα] with ω hω
  simp only [Pi.sub_apply, hω]

/-! ### Realized Conditional Root-Traversal Query Cost -/

/-- `treeQuerySigma n` is the pullback along `Prod.fst` of the natural finite-tree filtration level
`treeFiltration n` generated by $(K_2, \ldots, K_n)$. -/
theorem treeQuerySigma_eq_comap_treeFiltration (n : ℕ) :
    treeQuerySigma n = MeasurableSpace.comap Prod.fst (treeFiltration n) := by
  rw [treeQuerySigma_def, treeFiltration_def, MeasurableSpace.comap_comp]
  rfl

/-- Realized conditional expected root-traversal query cost
$\mathbb{E}(D_{U_n} \mid T_n^{(\alpha)})$ on a coupled tree sample $\omega$ at size $n$ (set to $0$
at $n = 0$). -/
noncomputable def condQueryCost (α : ℝ) (n : ℕ) (ω : TreeSampleSpace) : ℝ :=
  if h : n = 0 then 0
  else (powerQueryMeasure α n)[sampledTraversalCost n | treeQuerySigma n]
    (ω, ⟨0, Nat.pos_of_ne_zero h⟩)

/-- Unfolding identity for `condQueryCost`. -/
theorem condQueryCost_def (α : ℝ) (n : ℕ) (ω : TreeSampleSpace) :
    condQueryCost α n ω =
      if h : n = 0 then 0
      else (powerQueryMeasure α n)[sampledTraversalCost n | treeQuerySigma n]
        (ω, ⟨0, Nat.pos_of_ne_zero h⟩) := by
  rfl

/-- At size $0$, `condQueryCost` vanishes. -/
@[simp, grind =]
theorem condQueryCost_zero (α : ℝ) (ω : TreeSampleSpace) :
    condQueryCost α 0 ω = 0 := by
  simp [condQueryCost_def]

/-- For $n \ne 0$, `condQueryCost` evaluates the tree-conditioned expectation of
`sampledTraversalCost n` at sample $\omega$. -/
theorem condQueryCost_of_neZero (α : ℝ) (n : ℕ) [h : NeZero n] (ω : TreeSampleSpace) :
    condQueryCost α n ω =
      (powerQueryMeasure α n)[sampledTraversalCost n | treeQuerySigma n]
        (ω, ⟨0, Nat.pos_of_ne_zero h.out⟩) := by
  rw [condQueryCost_def]
  split_ifs with hn0
  · exact (h.out hn0).elim
  · rfl

private theorem forall_of_ae_uniformOfFinset_univ {n : ℕ} {P : Fin n → Prop}
    (h : ∀ᵐ u ∂Measure.uniformOfFinset (Finset.univ : Finset (Fin n)), P u) (u : Fin n) :
    P u := by
  by_contra hnu
  have hsub : ({u} : Set (Fin n)) ⊆ {y : Fin n | ¬ P y} := fun y hy ↦ by
    rw [Set.mem_singleton_iff.mp hy]
    exact hnu
  have hzero : Measure.uniformOfFinset (Finset.univ : Finset (Fin n)) {u} = 0 :=
    measure_mono_null hsub (ae_iff.mp h)
  rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ u), Finset.card_univ,
    Fintype.card_fin] at hzero
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n) hzero

private theorem ae_forall_fin_condExp_powerSampledTraversalCost (α : ℝ) (n : ℕ) [NeZero n] :
    ∀ᵐ ω ∂powerTreeMeasure α, ∀ u : Fin n,
      (powerQueryMeasure α n)[sampledTraversalCost n | treeQuerySigma n] (ω, u) =
        totalPathLength n ω / (n : ℝ) := by
  let ν := Measure.uniformOfFinset (Finset.univ : Finset (Fin n))
  have hprod : powerQueryMeasure α n = (powerTreeMeasure α).prod ν := by
    rw [powerQueryMeasure_def, queryMeasure_def, powerTreeMeasure_def]
  have hae : (powerQueryMeasure α n)[sampledTraversalCost n | treeQuerySigma n]
      =ᵐ[(powerTreeMeasure α).prod ν] fun p ↦ totalPathLength n p.1 / (n : ℝ) := by
    rw [← hprod]
    exact condExp_powerSampledTraversalCost_ae_eq α n
  filter_upwards [Measure.ae_ae_of_ae_prod hae] with ω hω u
  exact forall_of_ae_uniformOfFinset_univ hω u

/-- Almost surely in the coupled tree $\omega$, for every $n \in \mathbb{N}$ and every query vertex
$u \in \mathrm{Fin}\,n$, the conditional root-traversal query cost agrees with `condQueryCost α n ω`
and equals $T_n(\omega) / n$. -/
theorem ae_condExp_powerSampledTraversalCost_eq_condQueryCost (α : ℝ) :
    ∀ᵐ ω ∂powerTreeMeasure α, ∀ (n : ℕ) (u : Fin n),
      (powerQueryMeasure α n)[sampledTraversalCost n | treeQuerySigma n] (ω, u) =
        condQueryCost α n ω ∧
      condQueryCost α n ω = totalPathLength n ω / (n : ℝ) := by
  have hall : ∀ n : ℕ, ∀ᵐ ω ∂powerTreeMeasure α, ∀ (u : Fin n),
      (powerQueryMeasure α n)[sampledTraversalCost n | treeQuerySigma n] (ω, u) =
        condQueryCost α n ω ∧
      condQueryCost α n ω = totalPathLength n ω / (n : ℝ) := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0
      exact Eventually.of_forall fun _ u ↦ Fin.elim0 u
    · let h0 : NeZero n := ⟨hn0⟩
      filter_upwards [@ae_forall_fin_condExp_powerSampledTraversalCost α n h0] with ω hω u
      have hc : condQueryCost α n ω = totalPathLength n ω / (n : ℝ) := by
        rw [@condQueryCost_of_neZero α n h0 ω]
        exact hω ⟨0, Nat.pos_of_ne_zero hn0⟩
      exact ⟨(hω u).trans hc.symm, hc⟩
  exact ae_all_iff.mpr hall

/-- Almost surely in the coupled tree $\omega$, `condQueryCost α n ω = totalPathLength n ω / n`
simultaneously for all $n \in \mathbb{N}$. -/
theorem ae_forall_condQueryCost_eq_avgDepth (α : ℝ) :
    ∀ᵐ ω ∂powerTreeMeasure α, ∀ n : ℕ,
      condQueryCost α n ω = totalPathLength n ω / (n : ℝ) := by
  filter_upwards [ae_condExp_powerSampledTraversalCost_eq_condQueryCost α] with ω hω n
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · exact (hω n ⟨0, Nat.pos_of_ne_zero hn0⟩).2

/-- At every size $n \in \mathbb{N}$, `condQueryCost α n` agrees almost everywhere with the average
insertion depth $T_n / n$. -/
theorem condQueryCost_ae_eq_avgDepth (α : ℝ) (n : ℕ) :
    condQueryCost α n =ᵐ[powerTreeMeasure α] fun ω ↦ totalPathLength n ω / (n : ℝ) := by
  filter_upwards [ae_forall_condQueryCost_eq_avgDepth α] with ω hω
  exact hω n

/-- Supercritical realized conditional query-cost asymptotic: for $\alpha > -1$,
$\mathbb{E}(D_{U_n} \mid T_n^{(\alpha)}) - (\alpha + 1) \log n \to \kappa_\alpha + Z_\alpha$
almost surely. -/
theorem ae_tendsto_condQueryCost_sub_log_of_gt_neg_one {α : ℝ} (hα : -1 < α) :
    ∀ᵐ ω ∂powerTreeMeasure α,
      Filter.Tendsto (fun n : ℕ ↦ condQueryCost α n ω - (α + 1) * Real.log n)
        Filter.atTop (nhds (supercritKappa α + powerLimitRandomVar α ω)) := by
  filter_upwards [ae_tendsto_avgDepth_sub_log_of_gt_neg_one hα,
    ae_forall_condQueryCost_eq_avgDepth α] with ω hlim heq
  exact hlim.congr fun n ↦ by rw [heq n]

/-- Critical realized conditional query-cost asymptotic: at $\alpha = -1$,
$\mathbb{E}(D_{U_n} \mid T_n^{(-1)}) - \log \log n \to \kappa_{-1} + Z_{-1}$ almost surely. -/
theorem ae_tendsto_condQueryCost_sub_log_log_neg_one :
    ∀ᵐ ω ∂powerTreeMeasure (-1),
      Filter.Tendsto (fun n : ℕ ↦ condQueryCost (-1) n ω - Real.log (Real.log n))
        Filter.atTop (nhds (criticalKappa + powerLimitRandomVar (-1) ω)) := by
  filter_upwards [ae_tendsto_avgDepth_sub_log_log_neg_one,
    ae_forall_condQueryCost_eq_avgDepth (-1)] with ω hlim heq
  exact hlim.congr fun n ↦ by rw [heq n]

/-- Old-age realized conditional query-cost asymptotic: for $\alpha < -1$,
$\mathbb{E}(D_{U_n} \mid T_n^{(\alpha)}) \to \mu_\alpha + Z_\alpha$ almost surely. -/
theorem ae_tendsto_condQueryCost_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    ∀ᵐ ω ∂powerTreeMeasure α,
      Filter.Tendsto (fun n : ℕ ↦ condQueryCost α n ω)
        Filter.atTop (nhds (oldAgeMu α + powerLimitRandomVar α ω)) := by
  filter_upwards [ae_tendsto_avgDepth_of_lt_neg_one hα,
    ae_forall_condQueryCost_eq_avgDepth α] with ω hlim heq
  exact hlim.congr fun n ↦ (heq n).symm

/-- Concrete old-age realized conditional query-cost limit: for $\alpha < -1$,
$\mathbb{E}(D_{U_n} \mid T_n^{(\alpha)}) \to 1 + A_\infty / \zeta(-\alpha)$ almost surely. -/
theorem ae_tendsto_condQueryCost_eq_one_add_infiniteWeightedDepth {α : ℝ} (hα : α < -1) :
    ∀ᵐ ω ∂powerTreeMeasure α,
      Filter.Tendsto (fun n : ℕ ↦ condQueryCost α n ω)
        Filter.atTop
        (nhds (1 + infiniteWeightedDepth α ω / (riemannZeta (-(α : ℂ))).re)) := by
  filter_upwards [ae_tendsto_avgDepth_eq_one_add_infiniteWeightedDepth hα,
    ae_forall_condQueryCost_eq_avgDepth α] with ω hlim heq
  exact hlim.congr fun n ↦ (heq n).symm

end Papers.arxiv_2610_00614
