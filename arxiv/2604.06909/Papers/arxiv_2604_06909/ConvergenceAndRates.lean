module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hideaki Iiduka, "Mini-Batch Stochastic Krasnosel'skiĭ-Mann Algorithm for Nonexpansive Fixed Point
Problems", arXiv:2604.06909 (v1), https://arxiv.org/abs/2604.06909. Original paper copyright (c)
2026 Hideaki Iiduka, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2604_06909.AlgorithmAndLemmas
public import Papers.arxiv_2604_06909.BatchSchedules

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Almost-Sure Convergence and Convergence Rates of Mini-Batch Stochastic Krasnosel'skiĭ–Mann

Formalizes Theorem 1, Theorem 2, and the concrete rate
analyses in Section 3.2.1 of Hideaki Iiduka, *Mini-Batch Stochastic
Krasnosel'skiĭ-Mann Algorithm for Nonexpansive Fixed Point Problems* (`arXiv:2604.06909v1`).

## Main declarations

- **Theorem 3.1 (almost-sure convergence to a fixed point)**:
  `Papers.arxiv_2604_06909.ae_tendsto_zero_norm_sub_expectedMap_on`,
  `Papers.arxiv_2604_06909.ae_tendsto_zero_norm_sub_expectedMap`,
  `Papers.arxiv_2604_06909.ae_tendsto_fixedPoints_miniBatchKMProcess_on`,
  `Papers.arxiv_2604_06909.ae_tendsto_fixedPoints_miniBatchKMProcess`,
  `Papers.arxiv_2604_06909.ae_tendsto_fixedPoints_constStepSize_polyBatchNat`,
  `Papers.arxiv_2604_06909.ae_tendsto_fixedPoints_constStepSize_expBatchNat`,
  `Papers.arxiv_2604_06909.ae_tendsto_fixedPoints_diminishingStepSize_polyBatchNat`,
  `Papers.arxiv_2604_06909.ae_tendsto_fixedPoints_diminishingStepSize_expBatchNat`.
- **Theorem 3.2 (convergence rate bounds)**:
  `Papers.arxiv_2604_06909.integral_norm_miniBatchKMProcess_sub_fixedPt_sq_succ_le_on`,
  `Papers.arxiv_2604_06909.integral_norm_miniBatchKMProcess_sub_fixedPt_sq_succ_le`,
  `Papers.arxiv_2604_06909.sum_weighted_integral_norm_sub_expectedMap_sq_le_on`,
  `Papers.arxiv_2604_06909.sum_weighted_integral_norm_sub_expectedMap_sq_le`,
  `Papers.arxiv_2604_06909.inf_integral_norm_sub_expectedMap_sq_le_on`,
  `Papers.arxiv_2604_06909.inf_integral_norm_sub_expectedMap_sq_le`,
  `Papers.arxiv_2604_06909.inf_integral_norm_sub_expectedMap_le_of_random_init_on`,
  `Papers.arxiv_2604_06909.inf_integral_norm_sub_expectedMap_le_of_random_init`,
  `Papers.arxiv_2604_06909.inf_integral_norm_sub_expectedMap_le_on`,
  `Papers.arxiv_2604_06909.inf_integral_norm_sub_expectedMap_le`,
  `Papers.arxiv_2604_06909.isBigO_inf_integral_norm_sub_expectedMap_on`,
  `Papers.arxiv_2604_06909.isBigO_inf_integral_norm_sub_expectedMap`.
- **Section 3.2.1 concrete convergence rates**:
  `Papers.arxiv_2604_06909.inf_integral_norm_sub_expectedMap_constStepSize_le_on`,
  `Papers.arxiv_2604_06909.inf_integral_norm_sub_expectedMap_constStepSize_le`,
  `Papers.arxiv_2604_06909.isBigO_inf_integral_norm_sub_expectedMap_constStepSize_on`,
  `Papers.arxiv_2604_06909.isBigO_inf_integral_norm_sub_expectedMap_constStepSize`,
  `Papers.arxiv_2604_06909.isBigO_inf_integral_norm_sub_expectedMap_diminishing_lt_half`,
  `Papers.arxiv_2604_06909.isBigO_inf_integral_norm_sub_expectedMap_diminishing_lt_half_sharp`,
  `Papers.arxiv_2604_06909.isBigO_inf_integral_norm_sub_expectedMap_diminishing_half`,
  `Papers.arxiv_2604_06909.isBigO_inf_integral_norm_sub_expectedMap_diminishing_half_rpow`,
  `Papers.arxiv_2604_06909.isBigO_inf_integral_norm_sub_expectedMap_diminishing_half_lt`,
  `Papers.arxiv_2604_06909.isBigO_inf_integral_norm_sub_expectedMap_diminishing_one`,
  `Papers.arxiv_2604_06909.inf_integral_norm_sub_expectedMap_sq_constBatch_le`.

## Source correspondence

Read against `iiduka2026_v1.tex` (`arXiv:2604.06909v1`):

- Theorem 3.1 (lines 763–837):
  `ae_tendsto_zero_norm_sub_expectedMap`, `ae_tendsto_fixedPoints_miniBatchKMProcess`,
  `ae_tendsto_fixedPoints_constStepSize_polyBatchNat`,
  `ae_tendsto_fixedPoints_constStepSize_expBatchNat`,
  `ae_tendsto_fixedPoints_diminishingStepSize_polyBatchNat`,
  `ae_tendsto_fixedPoints_diminishingStepSize_expBatchNat` (with invariant-set versions `*_on`).
- Theorem 3.2 (lines 843–903):
  `integral_norm_miniBatchKMProcess_sub_fixedPt_sq_succ_le`,
  `sum_weighted_integral_norm_sub_expectedMap_sq_le`,
  `inf_integral_norm_sub_expectedMap_sq_le`,
  `inf_integral_norm_sub_expectedMap_le`,
  `isBigO_inf_integral_norm_sub_expectedMap` (with invariant-set versions `*_on`).
- Section 3.2.1 (lines 905–947):
  `inf_integral_norm_sub_expectedMap_constStepSize_le` (and `*_on`),
  `isBigO_inf_integral_norm_sub_expectedMap_constStepSize` (and `*_on`),
  `isBigO_inf_integral_norm_sub_expectedMap_diminishing_lt_half`,
  `isBigO_inf_integral_norm_sub_expectedMap_diminishing_lt_half_sharp`,
  `isBigO_inf_integral_norm_sub_expectedMap_diminishing_half`,
  `isBigO_inf_integral_norm_sub_expectedMap_diminishing_half_rpow`,
  `isBigO_inf_integral_norm_sub_expectedMap_diminishing_half_lt`,
  `isBigO_inf_integral_norm_sub_expectedMap_diminishing_one`,
  `inf_integral_norm_sub_expectedMap_sq_constBatch_le`.

## Formalization Notes

See `BatchSchedules.lean` and `README.md#formalization-notes` for the polynomial batch exponent
(`c > 2` vs `c > 1`),
exponential batch bound (`√δ / ((√δ - 1) √b_0)` vs `δ / ((δ - 1) b_0)`), and sharp diminishing
step-size rate (`O(1 / √(K^{1 - a}))` vs `O(1 / √(K^{1 - 2a}))` for `a ∈ (0, 1 / 2)`).
-/

public section

namespace Papers.arxiv_2604_06909

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped BigOperators InnerProductSpace ENNReal Topology

/-! ### 1. Theorem 1: Almost-Sure Convergence to a Fixed Point -/

section Theorem1

variable {Ω ι H : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
  [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Almost-sure convergence of the fixed-point residual `‖x_k - T(x_k)‖ → 0` on an invariant
set `S` (combining Lemma 3.1 and Lemma 3.2). -/
theorem ae_tendsto_zero_norm_sub_expectedMap_on
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H} (hT : IsNonexpansiveFamily T)
    {S : Set H} {σ : ℝ} (hS : HasBoundedVarianceOn S p T σ)
    (hne : (Function.fixedPoints (expectedMap p T)).Nonempty)
    {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Ioc (0 : ℝ) 1)
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    {ξ : (k : ℕ) → Fin (b k) → Ω → ι} {x₀ : Ω → H}
    (hfilt : IsMiniBatchKMFiltration P ℱ p b ξ x₀)
    (hinv : ∀ k ω, miniBatchKMProcess T α b ξ x₀ k ω ∈ S)
    (hdiv : ¬ Summable (fun k ↦ α k * (1 - α k)))
    (hsum : Summable (fun k ↦ 1 / Real.sqrt (b k : ℝ))) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖miniBatchKMProcess T α b ξ x₀ k ω -
      expectedMap p T (miniBatchKMProcess T α b ξ x₀ k ω)‖) atTop (𝓝 0) := by
  have hsum_αb : Summable (fun k ↦ α k / (b k : ℝ)) :=
    summable_div_batch_of_summable_inv_sqrt hα hb hsum
  have hliminf :=
    ae_liminf_norm_sub_expectedMap_eq_zero_on hp hT hS hα hb hfilt hinv hne hsum_αb hdiv
  have hexists := ae_exists_tendsto_norm_sub_expectedMap_on hp hT hS hα hb hfilt hinv hsum
  filter_upwards [hliminf, hexists] with ω hli ⟨L, _, hL⟩
  have hL0 : L = 0 := hL.liminf_eq.symm.trans hli
  rwa [hL0] at hL

/-- Almost-sure convergence of the fixed-point residual `‖x_k - T(x_k)‖ → 0` combining Lemma 3.1
and Lemma 3.2 (Theorem 3.1, line 775). -/
theorem ae_tendsto_zero_norm_sub_expectedMap
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H} {σ : ℝ}
    (hT : SatisfiesAssumption1 p T σ)
    (hne : (Function.fixedPoints (expectedMap p T)).Nonempty)
    {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Ioc (0 : ℝ) 1)
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    {ξ : (k : ℕ) → Fin (b k) → Ω → ι} {x₀ : Ω → H}
    (hfilt : IsMiniBatchKMFiltration P ℱ p b ξ x₀)
    (hdiv : ¬ Summable (fun k ↦ α k * (1 - α k)))
    (hsum : Summable (fun k ↦ 1 / Real.sqrt (b k : ℝ))) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖miniBatchKMProcess T α b ξ x₀ k ω -
      expectedMap p T (miniBatchKMProcess T α b ξ x₀ k ω)‖) atTop (𝓝 0) :=
  ae_tendsto_zero_norm_sub_expectedMap_on hp hT.1
    ⟨hT.2.1, fun x _ ↦ hT.2.2 x⟩ hne hα hb hfilt (fun _ _ ↦ Set.mem_univ _) hdiv hsum

/-- **Theorem 3.1 (invariant-set version)**: if `T` is nonexpansive,
`HasBoundedVarianceOn S p T σ`, every iterate stays in `S`, `Fix(T)` is nonempty,
`∑_{k=0}^∞ α_k (1 - α_k) = +∞`, and `∑_{k=0}^∞ 1 / √b_k < +∞`, then the sequence `(x_k)`
generated by `Algorithm 1` in a finite-dimensional real inner product space converges almost
surely to a fixed point of `T`. -/
theorem ae_tendsto_fixedPoints_miniBatchKMProcess_on
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H} (hT : IsNonexpansiveFamily T)
    {S : Set H} {σ : ℝ} (hS : HasBoundedVarianceOn S p T σ)
    (hne : (Function.fixedPoints (expectedMap p T)).Nonempty)
    {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Ioc (0 : ℝ) 1)
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    {ξ : (k : ℕ) → Fin (b k) → Ω → ι} {x₀ : Ω → H}
    (hfilt : IsMiniBatchKMFiltration P ℱ p b ξ x₀)
    (hinv : ∀ k ω, miniBatchKMProcess T α b ξ x₀ k ω ∈ S)
    (hdiv : ¬ Summable (fun k ↦ α k * (1 - α k)))
    (hsum : Summable (fun k ↦ 1 / Real.sqrt (b k : ℝ))) :
    ∀ᵐ ω ∂P, ∃ xStar ∈ Function.fixedPoints (expectedMap p T),
      Tendsto (fun k ↦ miniBatchKMProcess T α b ξ x₀ k ω) atTop (𝓝 xStar) := by
  have hsum_αb : Summable (fun k ↦ α k / (b k : ℝ)) :=
    summable_div_batch_of_summable_inv_sqrt hα hb hsum
  obtain ⟨xStar₀, hxStar₀⟩ := hne
  obtain ⟨hV₀, _⟩ := ae_tendsto_norm_sub_fixedPt_and_summable_weighted_residual_sq_on
    hp hT hS hα hb hfilt hinv hxStar₀ hsum_αb
  have hres0 := ae_tendsto_zero_norm_sub_expectedMap_on
    hp hT hS ⟨xStar₀, hxStar₀⟩ hα hb hfilt hinv hdiv hsum
  obtain ⟨s, hs_count, hs_dense⟩ :=
    TopologicalSpace.exists_countable_dense (Function.fixedPoints (expectedMap p T))
  have : Countable s := hs_count.to_subtype
  have hD_all : ∀ᵐ ω ∂P, ∀ z : s,
      ∃ L ≥ 0,
        Tendsto (fun k ↦ ‖miniBatchKMProcess T α b ξ x₀ k ω - (z.1 : H)‖) atTop (𝓝 L) := by
    rw [ae_all_iff]
    intro z
    exact (ae_tendsto_norm_sub_fixedPt_and_summable_weighted_residual_sq_on
      hp hT hS hα hb hfilt hinv z.1.2 hsum_αb).1
  have hT_lip : LipschitzWith 1 (expectedMap p T) := lipschitzWith_one_expectedMap hp hT
  filter_upwards [hV₀, hres0, hD_all] with ω ⟨L₀, _, hL₀⟩ hresω hDω
  -- Boundedness of `k ↦ x_k(ω)` from convergence of `‖x_k(ω) - xStar₀‖`
  obtain ⟨R, hR⟩ :
      ∃ R : ℝ, ∀ k : ℕ, miniBatchKMProcess T α b ξ x₀ k ω ∈ Metric.closedBall xStar₀ R := by
    have hball : ∀ᶠ k in atTop, dist ‖miniBatchKMProcess T α b ξ x₀ k ω - xStar₀‖ L₀ < 1 :=
      Metric.tendsto_nhds.mp hL₀ 1 zero_lt_one
    rw [Filter.eventually_atTop] at hball
    obtain ⟨N, hN⟩ := hball
    let M : ℝ :=
      max (L₀ + 1) (∑ k ∈ Finset.range (N + 1), ‖miniBatchKMProcess T α b ξ x₀ k ω - xStar₀‖)
    refine ⟨M, fun k ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_cases hk : N ≤ k
    · have h1 := hN k hk
      rw [Real.dist_eq, abs_lt] at h1
      exact (by linarith [h1.2] : ‖miniBatchKMProcess T α b ξ x₀ k ω - xStar₀‖ ≤ L₀ + 1).trans
        (le_max_left _ _)
    · push Not at hk
      have hmem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      exact (Finset.single_le_sum
        (f := fun j ↦ ‖miniBatchKMProcess T α b ξ x₀ j ω - xStar₀‖)
        (fun _ _ ↦ norm_nonneg _) hmem).trans (le_max_right _ _)
  -- Extract a convergent subsequence via compactness of closed balls in finite dimensions
  obtain ⟨x_bar, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall xStar₀ R).tendsto_subseq hR
  -- Show `x_bar ∈ Fix(T)` by continuity of `x ↦ ‖x - T x‖`
  have hcont_res : Continuous (fun v : H ↦ ‖v - expectedMap p T v‖) :=
    (continuous_id.sub hT_lip.continuous).norm
  have hsub_res1 : Tendsto (fun i ↦ ‖miniBatchKMProcess T α b ξ x₀ (φ i) ω -
      expectedMap p T (miniBatchKMProcess T α b ξ x₀ (φ i) ω)‖) atTop
      (𝓝 ‖x_bar - expectedMap p T x_bar‖) :=
    (hcont_res.tendsto x_bar).comp hφ_lim
  have hsub_res2 : Tendsto (fun i ↦ ‖miniBatchKMProcess T α b ξ x₀ (φ i) ω -
      expectedMap p T (miniBatchKMProcess T α b ξ x₀ (φ i) ω)‖) atTop (𝓝 0) :=
    hresω.comp hφ_mono.tendsto_atTop
  have hx_bar_fix : x_bar ∈ Function.fixedPoints (expectedMap p T) := by
    rw [Function.mem_fixedPoints_iff, eq_comm, ← sub_eq_zero, ← norm_eq_zero]
    exact tendsto_nhds_unique hsub_res1 hsub_res2
  -- Upgrade subsequential convergence to full convergence using countable dense subset `s`
  refine ⟨x_bar, hx_bar_fix, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hmem_cl : (⟨x_bar, hx_bar_fix⟩ : Function.fixedPoints (expectedMap p T)) ∈ closure s :=
    hs_dense _
  rw [Metric.mem_closure_iff] at hmem_cl
  obtain ⟨z, hz_mem, hz_dist⟩ := hmem_cl (ε / 3) (by linarith)
  obtain ⟨L_z, _, hLz⟩ := hDω ⟨z, hz_mem⟩
  have hsub_z : Tendsto (fun i ↦ ‖miniBatchKMProcess T α b ξ x₀ (φ i) ω - (z : H)‖) atTop
      (𝓝 ‖x_bar - (z : H)‖) :=
    ((continuous_id.sub continuous_const).norm.tendsto x_bar).comp hφ_lim
  have hLz' : Tendsto (fun k ↦ ‖miniBatchKMProcess T α b ξ x₀ k ω - (z : H)‖) atTop (𝓝 L_z) := hLz
  have hLz_eq : L_z = ‖x_bar - (z : H)‖ :=
    tendsto_nhds_unique (hLz'.comp hφ_mono.tendsto_atTop) hsub_z
  have hev_z : ∀ᶠ k in atTop, dist ‖miniBatchKMProcess T α b ξ x₀ k ω - (z : H)‖ L_z < ε / 3 :=
    Metric.tendsto_nhds.mp hLz (ε / 3) (by linarith)
  rw [Filter.eventually_atTop] at hev_z
  obtain ⟨K₀, hK₀⟩ := hev_z
  refine ⟨K₀, fun k hk ↦ ?_⟩
  have hk1 := hK₀ k hk
  rw [Real.dist_eq, abs_lt, hLz_eq] at hk1
  have hz_norm : ‖x_bar - (z : H)‖ < ε / 3 := by
    simpa [Subtype.dist_eq, dist_eq_norm] using hz_dist
  rw [dist_eq_norm]
  calc
    ‖miniBatchKMProcess T α b ξ x₀ k ω - x_bar‖
        ≤ ‖miniBatchKMProcess T α b ξ x₀ k ω - (z : H)‖ +
            ‖(z : H) - x_bar‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖miniBatchKMProcess T α b ξ x₀ k ω - (z : H)‖ + ‖x_bar - (z : H)‖ := by
        rw [norm_sub_rev (z : H) x_bar]
    _ < (‖x_bar - (z : H)‖ + ε / 3) + ‖x_bar - (z : H)‖ := by linarith [hk1.2]
    _ < ε := by linarith

/-- **Theorem 3.1** (lines 763–770): under Assumption 2.1, if `Fix(T)` is nonempty,
`∑_{k=0}^∞ α_k (1 - α_k) = +∞`, and `∑_{k=0}^∞ 1 / √b_k < +∞`, then the sequence `(x_k)`
generated by `Algorithm 1` in a finite-dimensional real inner product space converges almost
surely to a fixed point of `T`. -/
theorem ae_tendsto_fixedPoints_miniBatchKMProcess
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H} {σ : ℝ}
    (hT : SatisfiesAssumption1 p T σ)
    (hne : (Function.fixedPoints (expectedMap p T)).Nonempty)
    {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Ioc (0 : ℝ) 1)
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    {ξ : (k : ℕ) → Fin (b k) → Ω → ι} {x₀ : Ω → H}
    (hfilt : IsMiniBatchKMFiltration P ℱ p b ξ x₀)
    (hdiv : ¬ Summable (fun k ↦ α k * (1 - α k)))
    (hsum : Summable (fun k ↦ 1 / Real.sqrt (b k : ℝ))) :
    ∀ᵐ ω ∂P, ∃ xStar ∈ Function.fixedPoints (expectedMap p T),
      Tendsto (fun k ↦ miniBatchKMProcess T α b ξ x₀ k ω) atTop (𝓝 xStar) :=
  ae_tendsto_fixedPoints_miniBatchKMProcess_on hp hT.1
    ⟨hT.2.1, fun x _ ↦ hT.2.2 x⟩ hne hα hb hfilt (fun _ _ ↦ Set.mem_univ _) hdiv hsum

/-- Corollary of `Theorem 1` for constant step size `α ∈ (0, 1)` and polynomial batch schedule
`b_k = (a k + b₀)^c` (`a > 0, b₀ > 0, c ≥ 3`). -/
theorem ae_tendsto_fixedPoints_constStepSize_polyBatchNat
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H} {σ : ℝ}
    (hT : SatisfiesAssumption1 p T σ)
    (hne : (Function.fixedPoints (expectedMap p T)).Nonempty)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {a b₀ c : ℕ} (ha : 0 < a) (hb₀ : 0 < b₀) (hc : 3 ≤ c)
    {ξ : (k : ℕ) → Fin (polyBatchNat a b₀ c k) → Ω → ι} {x₀ : Ω → H}
    (hfilt : IsMiniBatchKMFiltration P ℱ p (polyBatchNat a b₀ c) ξ x₀) :
    ∀ᵐ ω ∂P, ∃ xStar ∈ Function.fixedPoints (expectedMap p T),
      Tendsto (fun k ↦ miniBatchKMProcess T (constStepSize α) (polyBatchNat a b₀ c) ξ x₀ k ω)
        atTop (𝓝 xStar) :=
  ae_tendsto_fixedPoints_miniBatchKMProcess hp hT hne
    (fun _ ↦ Set.Ioo_subset_Ioc_self hα)
    (fun k ↦ polyBatchNat_pos a hb₀ c k)
    hfilt
    (not_summable_constStepSize_mul_one_sub hα)
    (summable_inv_sqrt_polyBatchNat ha hb₀ hc)

/-- Corollary of `Theorem 1` for constant step size `α ∈ (0, 1)` and exponential batch schedule
`b_k = b₀ δ^k` (`b₀ > 0, δ > 1`). -/
theorem ae_tendsto_fixedPoints_constStepSize_expBatchNat
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H} {σ : ℝ}
    (hT : SatisfiesAssumption1 p T σ)
    (hne : (Function.fixedPoints (expectedMap p T)).Nonempty)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {b₀ δ : ℕ} (hb₀ : 0 < b₀) (hδ : 1 < δ)
    {ξ : (k : ℕ) → Fin (expBatchNat b₀ δ k) → Ω → ι} {x₀ : Ω → H}
    (hfilt : IsMiniBatchKMFiltration P ℱ p (expBatchNat b₀ δ) ξ x₀) :
    ∀ᵐ ω ∂P, ∃ xStar ∈ Function.fixedPoints (expectedMap p T),
      Tendsto (fun k ↦ miniBatchKMProcess T (constStepSize α) (expBatchNat b₀ δ) ξ x₀ k ω)
        atTop (𝓝 xStar) :=
  ae_tendsto_fixedPoints_miniBatchKMProcess hp hT hne
    (fun _ ↦ Set.Ioo_subset_Ioc_self hα)
    (fun k ↦ expBatchNat_pos hb₀ (zero_lt_one.trans hδ) k)
    hfilt
    (not_summable_constStepSize_mul_one_sub hα)
    (summable_inv_sqrt_expBatchNat hb₀ hδ)

/-- Corollary of `Theorem 1` for diminishing step size `α_k = (k + 1)^{-a}` (`a ∈ (0, 1]`) and
polynomial batch schedule `b_k = (a_b k + b₀)^c` (`a_b > 0, b₀ > 0, c ≥ 3`). -/
theorem ae_tendsto_fixedPoints_diminishingStepSize_polyBatchNat
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H} {σ : ℝ}
    (hT : SatisfiesAssumption1 p T σ)
    (hne : (Function.fixedPoints (expectedMap p T)).Nonempty)
    {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    {a_b b₀ c : ℕ} (ha_b : 0 < a_b) (hb₀ : 0 < b₀) (hc : 3 ≤ c)
    {ξ : (k : ℕ) → Fin (polyBatchNat a_b b₀ c k) → Ω → ι} {x₀ : Ω → H}
    (hfilt : IsMiniBatchKMFiltration P ℱ p (polyBatchNat a_b b₀ c) ξ x₀) :
    ∀ᵐ ω ∂P, ∃ xStar ∈ Function.fixedPoints (expectedMap p T),
      Tendsto
        (fun k ↦ miniBatchKMProcess T (diminishingStepSize a) (polyBatchNat a_b b₀ c) ξ x₀ k ω)
        atTop (𝓝 xStar) :=
  ae_tendsto_fixedPoints_miniBatchKMProcess hp hT hne
    (diminishingStepSize_mem_Ioc ha.1)
    (fun k ↦ polyBatchNat_pos a_b hb₀ c k)
    hfilt
    (not_summable_diminishingStepSize_mul_one_sub ha)
    (summable_inv_sqrt_polyBatchNat ha_b hb₀ hc)

/-- Corollary of `Theorem 1` for diminishing step size `α_k = (k + 1)^{-a}` (`a ∈ (0, 1]`) and
exponential batch schedule `b_k = b₀ δ^k` (`b₀ > 0, δ > 1`). -/
theorem ae_tendsto_fixedPoints_diminishingStepSize_expBatchNat
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H} {σ : ℝ}
    (hT : SatisfiesAssumption1 p T σ)
    (hne : (Function.fixedPoints (expectedMap p T)).Nonempty)
    {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    {b₀ δ : ℕ} (hb₀ : 0 < b₀) (hδ : 1 < δ)
    {ξ : (k : ℕ) → Fin (expBatchNat b₀ δ k) → Ω → ι} {x₀ : Ω → H}
    (hfilt : IsMiniBatchKMFiltration P ℱ p (expBatchNat b₀ δ) ξ x₀) :
    ∀ᵐ ω ∂P, ∃ xStar ∈ Function.fixedPoints (expectedMap p T),
      Tendsto
        (fun k ↦ miniBatchKMProcess T (diminishingStepSize a) (expBatchNat b₀ δ) ξ x₀ k ω)
        atTop (𝓝 xStar) :=
  ae_tendsto_fixedPoints_miniBatchKMProcess hp hT hne
    (diminishingStepSize_mem_Ioc ha.1)
    (fun k ↦ expBatchNat_pos hb₀ (zero_lt_one.trans hδ) k)
    hfilt
    (not_summable_diminishingStepSize_mul_one_sub ha)
    (summable_inv_sqrt_expBatchNat hb₀ hδ)

end Theorem1

/-! ### 2. Theorem 2: Convergence Rate Analysis -/

section Theorem2

variable {Ω ι H : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
  [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- One-step expected squared distance recursion on an invariant set `S`:
`𝔼[‖x_{k+1} - x⋆‖^2] ≤ 𝔼[‖x_k - x⋆‖^2] + σ^2 α_k / b_k - α_k (1 - α_k) 𝔼[‖x_k - T(x_k)‖^2]`. -/
theorem integral_norm_miniBatchKMProcess_sub_fixedPt_sq_succ_le_on
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H} (hT : IsNonexpansiveFamily T)
    {S : Set H} {σ : ℝ} (hS : HasBoundedVarianceOn S p T σ)
    {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Ioc (0 : ℝ) 1)
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    {ξ : (k : ℕ) → Fin (b k) → Ω → ι} {x₀ : Ω → H}
    (hfilt : IsMiniBatchKMFiltration P ℱ p b ξ x₀)
    (hinv : ∀ k ω, miniBatchKMProcess T α b ξ x₀ k ω ∈ S)
    {xStar : H} (hxStar : xStar ∈ Function.fixedPoints (expectedMap p T)) (k : ℕ) :
    ∫ ω, ‖miniBatchKMProcess T α b ξ x₀ (k + 1) ω - xStar‖ ^ 2 ∂P ≤
      (∫ ω, ‖miniBatchKMProcess T α b ξ x₀ k ω - xStar‖ ^ 2 ∂P) +
        σ ^ 2 * α k / (b k : ℝ) -
        α k * (1 - α k) * ∫ ω, ‖miniBatchKMProcess T α b ξ x₀ k ω -
          expectedMap p T (miniBatchKMProcess T α b ξ x₀ k ω)‖ ^ 2 ∂P := by
  have hint_vk : Integrable (fun ω ↦ ‖miniBatchKMProcess T α b ξ x₀ k ω - xStar‖ ^ 2) P :=
    integrable_norm_miniBatchKMProcess_sub_sq hfilt T α k xStar
  have hint_rk : Integrable (fun ω ↦ ‖miniBatchKMProcess T α b ξ x₀ k ω -
      expectedMap p T (miniBatchKMProcess T α b ξ x₀ k ω)‖ ^ 2) P :=
    integrable_norm_miniBatchKMProcess_sub_expectedMap_sq hfilt T α k
  have hint_rhs : Integrable (fun ω ↦ ‖miniBatchKMProcess T α b ξ x₀ k ω - xStar‖ ^ 2 +
      σ ^ 2 * α k / (b k : ℝ) -
      α k * (1 - α k) * ‖miniBatchKMProcess T α b ξ x₀ k ω -
        expectedMap p T (miniBatchKMProcess T α b ξ x₀ k ω)‖ ^ 2) P :=
    (hint_vk.add (integrable_const _)).sub (hint_rk.const_mul _)
  have hmono := integral_mono_ae integrable_condExp hint_rhs
    (condExp_norm_miniBatchKMProcess_sub_fixedPt_sq_le_on hp hT hS hα hb hfilt hinv hxStar k)
  rw [integral_condExp (ℱ.le k),
    integral_sub (f := fun ω ↦ ‖miniBatchKMProcess T α b ξ x₀ k ω - xStar‖ ^ 2 +
      σ ^ 2 * α k / (b k : ℝ))
      (g := fun ω ↦ α k * (1 - α k) * ‖miniBatchKMProcess T α b ξ x₀ k ω -
        expectedMap p T (miniBatchKMProcess T α b ξ x₀ k ω)‖ ^ 2)
      (hint_vk.add (integrable_const _)) (hint_rk.const_mul _),
    integral_add (f := fun ω ↦ ‖miniBatchKMProcess T α b ξ x₀ k ω - xStar‖ ^ 2)
      (g := fun _ ↦ σ ^ 2 * α k / (b k : ℝ)) hint_vk (integrable_const _),
    integral_const, probReal_univ, one_smul, integral_const_mul] at hmono
  exact hmono

/-- One-step expected squared distance recursion (Theorem 3.2, lines 861–864):
`𝔼[‖x_{k+1} - x⋆‖^2] ≤ 𝔼[‖x_k - x⋆‖^2] + σ^2 α_k / b_k - α_k (1 - α_k) 𝔼[‖x_k - T(x_k)‖^2]`. -/
theorem integral_norm_miniBatchKMProcess_sub_fixedPt_sq_succ_le
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H} {σ : ℝ}
    (hT : SatisfiesAssumption1 p T σ)
    {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Ioc (0 : ℝ) 1)
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    {ξ : (k : ℕ) → Fin (b k) → Ω → ι} {x₀ : Ω → H}
    (hfilt : IsMiniBatchKMFiltration P ℱ p b ξ x₀)
    {xStar : H} (hxStar : xStar ∈ Function.fixedPoints (expectedMap p T)) (k : ℕ) :
    ∫ ω, ‖miniBatchKMProcess T α b ξ x₀ (k + 1) ω - xStar‖ ^ 2 ∂P ≤
      (∫ ω, ‖miniBatchKMProcess T α b ξ x₀ k ω - xStar‖ ^ 2 ∂P) +
        σ ^ 2 * α k / (b k : ℝ) -
        α k * (1 - α k) * ∫ ω, ‖miniBatchKMProcess T α b ξ x₀ k ω -
          expectedMap p T (miniBatchKMProcess T α b ξ x₀ k ω)‖ ^ 2 ∂P :=
  integral_norm_miniBatchKMProcess_sub_fixedPt_sq_succ_le_on hp hT.1
    ⟨hT.2.1, fun x _ ↦ hT.2.2 x⟩ hα hb hfilt (fun _ _ ↦ Set.mem_univ _) hxStar k

/-- Telescoping weighted residual sum bound on an invariant set `S`:
`∑_{k=0}^{K-1} α_k(1 - α_k) 𝔼[‖x_k - T(x_k)‖^2] ≤ 𝔼[‖x_0 - x⋆‖^2] + σ^2 ∑_{k=0}^{K-1} α_k/b_k`. -/
theorem sum_weighted_integral_norm_sub_expectedMap_sq_le_on
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H} (hT : IsNonexpansiveFamily T)
    {S : Set H} {σ : ℝ} (hS : HasBoundedVarianceOn S p T σ)
    {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Ioc (0 : ℝ) 1)
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    {ξ : (k : ℕ) → Fin (b k) → Ω → ι} {x₀ : Ω → H}
    (hfilt : IsMiniBatchKMFiltration P ℱ p b ξ x₀)
    (hinv : ∀ k ω, miniBatchKMProcess T α b ξ x₀ k ω ∈ S)
    {xStar : H} (hxStar : xStar ∈ Function.fixedPoints (expectedMap p T)) (K : ℕ) :
    ∑ k ∈ Finset.range K, α k * (1 - α k) *
        ∫ ω, ‖miniBatchKMProcess T α b ξ x₀ k ω -
          expectedMap p T (miniBatchKMProcess T α b ξ x₀ k ω)‖ ^ 2 ∂P ≤
      (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) +
        σ ^ 2 * ∑ k ∈ Finset.range K, α k / (b k : ℝ) := by
  let V : ℕ → ℝ := fun k ↦ ∫ ω, ‖miniBatchKMProcess T α b ξ x₀ k ω - xStar‖ ^ 2 ∂P
  let D : ℕ → ℝ := fun k ↦ α k * (1 - α k) *
    ∫ ω, ‖miniBatchKMProcess T α b ξ x₀ k ω -
      expectedMap p T (miniBatchKMProcess T α b ξ x₀ k ω)‖ ^ 2 ∂P
  have hstep : ∀ k, D k ≤ V k - V (k + 1) + σ ^ 2 * α k / (b k : ℝ) := fun k ↦ by
    have h1 := integral_norm_miniBatchKMProcess_sub_fixedPt_sq_succ_le_on
      hp hT hS hα hb hfilt hinv hxStar k
    linarith
  have hsum_le : ∑ k ∈ Finset.range K, D k ≤
      ∑ k ∈ Finset.range K, (V k - V (k + 1) + σ ^ 2 * α k / (b k : ℝ)) :=
    Finset.sum_le_sum fun k _ ↦ hstep k
  rw [Finset.sum_add_distrib, Finset.sum_range_sub' V K] at hsum_le
  have hVK_nonneg : 0 ≤ V K := integral_nonneg fun _ ↦ sq_nonneg _
  have hV0 : V 0 = ∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P := rfl
  have hsum_ξ : ∑ k ∈ Finset.range K, σ ^ 2 * α k / (b k : ℝ) =
      σ ^ 2 * ∑ k ∈ Finset.range K, α k / (b k : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hV0, hsum_ξ] at hsum_le
  linarith

/-- Telescoping weighted residual sum bound (Theorem 3.2, lines 872–889):
`∑_{k=0}^{K-1} α_k(1 - α_k) 𝔼[‖x_k - T(x_k)‖^2] ≤ 𝔼[‖x_0 - x⋆‖^2] + σ^2 ∑_{k=0}^{K-1} α_k/b_k`. -/
theorem sum_weighted_integral_norm_sub_expectedMap_sq_le
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H} {σ : ℝ}
    (hT : SatisfiesAssumption1 p T σ)
    {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Ioc (0 : ℝ) 1)
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    {ξ : (k : ℕ) → Fin (b k) → Ω → ι} {x₀ : Ω → H}
    (hfilt : IsMiniBatchKMFiltration P ℱ p b ξ x₀)
    {xStar : H} (hxStar : xStar ∈ Function.fixedPoints (expectedMap p T)) (K : ℕ) :
    ∑ k ∈ Finset.range K, α k * (1 - α k) *
        ∫ ω, ‖miniBatchKMProcess T α b ξ x₀ k ω -
          expectedMap p T (miniBatchKMProcess T α b ξ x₀ k ω)‖ ^ 2 ∂P ≤
      (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) +
        σ ^ 2 * ∑ k ∈ Finset.range K, α k / (b k : ℝ) :=
  sum_weighted_integral_norm_sub_expectedMap_sq_le_on hp hT.1
    ⟨hT.2.1, fun x _ ↦ hT.2.2 x⟩ hα hb hfilt (fun _ _ ↦ Set.mem_univ _) hxStar K

/-- Finite-horizon second-moment minimum residual bound on an invariant set `S`:
`min_{k < K} 𝔼[‖x_k - T(x_k)‖^2] ≤ (𝔼[‖x_0 - x⋆‖^2] + σ^2 ∑_{k=0}^{K-1} α_k/b_k) / ∑ α_k(1-α_k)`. -/
theorem inf_integral_norm_sub_expectedMap_sq_le_on
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H} (hT : IsNonexpansiveFamily T)
    {S : Set H} {σ : ℝ} (hS : HasBoundedVarianceOn S p T σ)
    {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Ioc (0 : ℝ) 1)
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    {ξ : (k : ℕ) → Fin (b k) → Ω → ι} {x₀ : Ω → H}
    (hfilt : IsMiniBatchKMFiltration P ℱ p b ξ x₀)
    (hinv : ∀ k ω, miniBatchKMProcess T α b ξ x₀ k ω ∈ S)
    {xStar : H} (hxStar : xStar ∈ Function.fixedPoints (expectedMap p T))
    {K : ℕ} (hK : 0 < K) (hden : 0 < ∑ k ∈ Finset.range K, α k * (1 - α k)) :
    ((Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne') fun k ↦
        ∫ ω, ‖miniBatchKMProcess T α b ξ x₀ k ω -
          expectedMap p T (miniBatchKMProcess T α b ξ x₀ k ω)‖ ^ 2 ∂P) ≤
      ((∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) +
        σ ^ 2 * ∑ k ∈ Finset.range K, α k / (b k : ℝ)) /
        ∑ k ∈ Finset.range K, α k * (1 - α k) := by
  rw [le_div_iff₀ hden]
  set m₂ := (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne') fun k ↦
    ∫ ω, ‖miniBatchKMProcess T α b ξ x₀ k ω -
      expectedMap p T (miniBatchKMProcess T α b ξ x₀ k ω)‖ ^ 2 ∂P
  calc
    m₂ * ∑ k ∈ Finset.range K, α k * (1 - α k)
        = ∑ k ∈ Finset.range K, α k * (1 - α k) * m₂ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ ∑ k ∈ Finset.range K, α k * (1 - α k) *
          ∫ ω, ‖miniBatchKMProcess T α b ξ x₀ k ω -
            expectedMap p T (miniBatchKMProcess T α b ξ x₀ k ω)‖ ^ 2 ∂P := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ hk)
            (mul_nonneg (hα k).1.le (sub_nonneg.mpr (hα k).2))
    _ ≤ (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) +
          σ ^ 2 * ∑ k ∈ Finset.range K, α k / (b k : ℝ) :=
          sum_weighted_integral_norm_sub_expectedMap_sq_le_on
            hp hT hS hα hb hfilt hinv hxStar K

/-- Finite-horizon second-moment minimum residual bound (Theorem 3.2, lines 893–900, and
Section 3.2.1 constant-batch analysis, lines 939–945):
`min_{k < K} 𝔼[‖x_k - T(x_k)‖^2] ≤ (𝔼[‖x_0 - x⋆‖^2] + σ^2 ∑_{k=0}^{K-1} α_k/b_k) / ∑ α_k(1-α_k)`. -/
theorem inf_integral_norm_sub_expectedMap_sq_le
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H} {σ : ℝ}
    (hT : SatisfiesAssumption1 p T σ)
    {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Ioc (0 : ℝ) 1)
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    {ξ : (k : ℕ) → Fin (b k) → Ω → ι} {x₀ : Ω → H}
    (hfilt : IsMiniBatchKMFiltration P ℱ p b ξ x₀)
    {xStar : H} (hxStar : xStar ∈ Function.fixedPoints (expectedMap p T))
    {K : ℕ} (hK : 0 < K) (hden : 0 < ∑ k ∈ Finset.range K, α k * (1 - α k)) :
    ((Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne') fun k ↦
        ∫ ω, ‖miniBatchKMProcess T α b ξ x₀ k ω -
          expectedMap p T (miniBatchKMProcess T α b ξ x₀ k ω)‖ ^ 2 ∂P) ≤
      ((∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) +
        σ ^ 2 * ∑ k ∈ Finset.range K, α k / (b k : ℝ)) /
        ∑ k ∈ Finset.range K, α k * (1 - α k) :=
  inf_integral_norm_sub_expectedMap_sq_le_on hp hT.1
    ⟨hT.2.1, fun x _ ↦ hT.2.2 x⟩ hα hb hfilt (fun _ _ ↦ Set.mem_univ _) hxStar hK hden

private lemma sq_integral_le_integral_sq_prob_rate
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : Integrable f P) (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) :
    (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by
  set m : ℝ := ∫ ω, f ω ∂P
  have h1 : Integrable (fun ω ↦ f ω ^ 2 - 2 * m * f ω) P := hf2.sub (hf.const_mul (2 * m))
  have hnonneg : 0 ≤ ∫ ω, (f ω - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hexpand : ∫ ω, (f ω - m) ^ 2 ∂P = (∫ ω, f ω ^ 2 ∂P) - m ^ 2 := by
    have hfun : (fun ω ↦ (f ω - m) ^ 2) = fun ω ↦ (f ω ^ 2 - 2 * m * f ω) + m ^ 2 := by
      ext ω; ring
    rw [hfun, integral_add h1 (integrable_const _), integral_sub hf2 (hf.const_mul (2 * m)),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    dsimp [m]
    ring
  linarith

/-- **Theorem 3.2 (random-initialization form on an invariant set `S`)**:
if `T` is nonexpansive, `HasBoundedVarianceOn S p T σ`, every iterate stays in `S`, and
`∑ 1 / √b_k < ∞`, then for every `K > 0` with `∑_{k=0}^{K-1} α_k (1 - α_k) > 0`,
`min_{k < K} 𝔼[‖x_k - T(x_k)‖] ≤ √(𝔼[‖x_0 - x⋆‖^2] + σ^2 ∑_{k=0}^∞ α_k / b_k) / √(∑ α_k(1-α_k))`. -/
theorem inf_integral_norm_sub_expectedMap_le_of_random_init_on
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H} (hT : IsNonexpansiveFamily T)
    {S : Set H} {σ : ℝ} (hS : HasBoundedVarianceOn S p T σ)
    {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Ioc (0 : ℝ) 1)
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    {ξ : (k : ℕ) → Fin (b k) → Ω → ι} {x₀ : Ω → H}
    (hfilt : IsMiniBatchKMFiltration P ℱ p b ξ x₀)
    (hinv : ∀ k ω, miniBatchKMProcess T α b ξ x₀ k ω ∈ S)
    (hsum : Summable (fun k ↦ 1 / Real.sqrt (b k : ℝ)))
    {xStar : H} (hxStar : xStar ∈ Function.fixedPoints (expectedMap p T))
    {K : ℕ} (hK : 0 < K) (hden : 0 < ∑ k ∈ Finset.range K, α k * (1 - α k)) :
    ((Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne') fun k ↦
        ∫ ω, ‖miniBatchKMProcess T α b ξ x₀ k ω -
          expectedMap p T (miniBatchKMProcess T α b ξ x₀ k ω)‖ ∂P) ≤
      (1 / Real.sqrt (∑ k ∈ Finset.range K, α k * (1 - α k))) *
        Real.sqrt ((∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) +
          σ ^ 2 * ∑' k, α k / (b k : ℝ)) := by
  have hKne : (Finset.range K).Nonempty := Finset.nonempty_range_iff.mpr hK.ne'
  set m₁ := (Finset.range K).inf' hKne fun k ↦
    ∫ ω, ‖miniBatchKMProcess T α b ξ x₀ k ω -
      expectedMap p T (miniBatchKMProcess T α b ξ x₀ k ω)‖ ∂P
  set m₂ := (Finset.range K).inf' hKne fun k ↦
    ∫ ω, ‖miniBatchKMProcess T α b ξ x₀ k ω -
      expectedMap p T (miniBatchKMProcess T α b ξ x₀ k ω)‖ ^ 2 ∂P
  have hm₁_nonneg : 0 ≤ m₁ := by
    rw [Finset.le_inf'_iff]
    intro k _
    exact integral_nonneg fun _ ↦ norm_nonneg _
  have hm₁_sq_le_m₂ : m₁ ^ 2 ≤ m₂ := by
    rw [Finset.le_inf'_iff]
    intro k hk
    have hjensen : (∫ ω, ‖miniBatchKMProcess T α b ξ x₀ k ω -
          expectedMap p T (miniBatchKMProcess T α b ξ x₀ k ω)‖ ∂P) ^ 2 ≤
        ∫ ω, ‖miniBatchKMProcess T α b ξ x₀ k ω -
          expectedMap p T (miniBatchKMProcess T α b ξ x₀ k ω)‖ ^ 2 ∂P :=
      sq_integral_le_integral_sq_prob_rate
        (integrable_norm_miniBatchKMProcess_sub_expectedMap hfilt T α k)
        (integrable_norm_miniBatchKMProcess_sub_expectedMap_sq hfilt T α k)
    exact (pow_le_pow_left₀ hm₁_nonneg (Finset.inf'_le _ hk) 2).trans hjensen
  have hsum_αb : Summable (fun k ↦ α k / (b k : ℝ)) :=
    summable_div_batch_of_summable_inv_sqrt hα hb hsum
  have hpartial_le_tsum : ∑ k ∈ Finset.range K, α k / (b k : ℝ) ≤ ∑' k, α k / (b k : ℝ) :=
    hsum_αb.sum_le_tsum (Finset.range K) fun k _ ↦ div_nonneg (hα k).1.le (Nat.cast_nonneg _)
  have hm₂_le : m₂ ≤
      ((∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) + σ ^ 2 * ∑' k, α k / (b k : ℝ)) /
        ∑ k ∈ Finset.range K, α k * (1 - α k) := by
    refine (inf_integral_norm_sub_expectedMap_sq_le_on
      hp hT hS hα hb hfilt hinv hxStar hK hden).trans ?_
    refine div_le_div_of_nonneg_right ?_ hden.le
    have hσ2 : 0 ≤ σ ^ 2 := sq_nonneg σ
    nlinarith
  have hnum_nonneg : 0 ≤ (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) + σ ^ 2 * ∑' k, α k / (b k : ℝ) := by
    have hv0 : 0 ≤ ∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hts : 0 ≤ ∑' k, α k / (b k : ℝ) :=
      tsum_nonneg fun k ↦ div_nonneg (hα k).1.le (Nat.cast_nonneg _)
    positivity
  calc
    m₁ = Real.sqrt (m₁ ^ 2) := (Real.sqrt_sq hm₁_nonneg).symm
    _ ≤ Real.sqrt m₂ := Real.sqrt_le_sqrt hm₁_sq_le_m₂
    _ ≤ Real.sqrt (((∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) + σ ^ 2 * ∑' k, α k / (b k : ℝ)) /
          ∑ k ∈ Finset.range K, α k * (1 - α k)) := Real.sqrt_le_sqrt hm₂_le
    _ = Real.sqrt ((∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) + σ ^ 2 * ∑' k, α k / (b k : ℝ)) /
          Real.sqrt (∑ k ∈ Finset.range K, α k * (1 - α k)) := Real.sqrt_div hnum_nonneg _
    _ = (1 / Real.sqrt (∑ k ∈ Finset.range K, α k * (1 - α k))) *
          Real.sqrt ((∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) + σ ^ 2 * ∑' k, α k / (b k : ℝ)) := by ring

/-- **Theorem 3.2 (random-initialization form)** (lines 843–855):
under Assumption 2.1 and `∑ 1 / √b_k < ∞`, for every `K > 0` with `∑_{k=0}^{K-1} α_k (1 - α_k) > 0`,
`min_{k < K} 𝔼[‖x_k - T(x_k)‖] ≤ √(𝔼[‖x_0 - x⋆‖^2] + σ^2 ∑_{k=0}^∞ α_k / b_k) / √(∑ α_k(1-α_k))`. -/
theorem inf_integral_norm_sub_expectedMap_le_of_random_init
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H} {σ : ℝ}
    (hT : SatisfiesAssumption1 p T σ)
    {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Ioc (0 : ℝ) 1)
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    {ξ : (k : ℕ) → Fin (b k) → Ω → ι} {x₀ : Ω → H}
    (hfilt : IsMiniBatchKMFiltration P ℱ p b ξ x₀)
    (hsum : Summable (fun k ↦ 1 / Real.sqrt (b k : ℝ)))
    {xStar : H} (hxStar : xStar ∈ Function.fixedPoints (expectedMap p T))
    {K : ℕ} (hK : 0 < K) (hden : 0 < ∑ k ∈ Finset.range K, α k * (1 - α k)) :
    ((Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne') fun k ↦
        ∫ ω, ‖miniBatchKMProcess T α b ξ x₀ k ω -
          expectedMap p T (miniBatchKMProcess T α b ξ x₀ k ω)‖ ∂P) ≤
      (1 / Real.sqrt (∑ k ∈ Finset.range K, α k * (1 - α k))) *
        Real.sqrt ((∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) +
          σ ^ 2 * ∑' k, α k / (b k : ℝ)) :=
  inf_integral_norm_sub_expectedMap_le_of_random_init_on hp hT.1
    ⟨hT.2.1, fun x _ ↦ hT.2.2 x⟩ hα hb hfilt (fun _ _ ↦ Set.mem_univ _) hsum hxStar hK hden

/-- **Theorem 3.2 (deterministic initialization `x₀ : H` on an invariant set `S`)**:
if `T` is nonexpansive, `HasBoundedVarianceOn S p T σ`, every iterate stays in `S`, and
`∑ 1 / √b_k < ∞`, then for every `K > 0` with `∑_{k=0}^{K-1} α_k (1 - α_k) > 0`,
`min_{k < K} 𝔼[‖x_k - T(x_k)‖] ≤ √(‖x_0 - x⋆‖^2 + σ^2 ∑_{k=0}^∞ α_k / b_k) / √(∑ α_k(1-α_k))`. -/
theorem inf_integral_norm_sub_expectedMap_le_on
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H} (hT : IsNonexpansiveFamily T)
    {S : Set H} {σ : ℝ} (hS : HasBoundedVarianceOn S p T σ)
    {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Ioc (0 : ℝ) 1)
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    {ξ : (k : ℕ) → Fin (b k) → Ω → ι} {x₀ : H}
    (hfilt : IsMiniBatchKMFiltration P ℱ p b ξ (fun _ ↦ x₀))
    (hinv : ∀ k ω, miniBatchKMProcess T α b ξ (fun _ ↦ x₀) k ω ∈ S)
    (hsum : Summable (fun k ↦ 1 / Real.sqrt (b k : ℝ)))
    {xStar : H} (hxStar : xStar ∈ Function.fixedPoints (expectedMap p T))
    {K : ℕ} (hK : 0 < K) (hden : 0 < ∑ k ∈ Finset.range K, α k * (1 - α k)) :
    ((Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne') fun k ↦
        ∫ ω, ‖miniBatchKMProcess T α b ξ (fun _ ↦ x₀) k ω -
          expectedMap p T (miniBatchKMProcess T α b ξ (fun _ ↦ x₀) k ω)‖ ∂P) ≤
      (1 / Real.sqrt (∑ k ∈ Finset.range K, α k * (1 - α k))) *
        Real.sqrt (‖x₀ - xStar‖ ^ 2 + σ ^ 2 * ∑' k, α k / (b k : ℝ)) := by
  have h1 := inf_integral_norm_sub_expectedMap_le_of_random_init_on
    hp hT hS hα hb hfilt hinv hsum hxStar hK hden
  rwa [integral_const, probReal_univ, one_smul] at h1

/-- **Theorem 3.2 (deterministic initialization `x₀ : H`)** (lines 843–855):
under Assumption 2.1 and `∑ 1 / √b_k < ∞`, for every `K > 0` with `∑_{k=0}^{K-1} α_k (1 - α_k) > 0`,
`min_{k < K} 𝔼[‖x_k - T(x_k)‖] ≤ √(‖x_0 - x⋆‖^2 + σ^2 ∑_{k=0}^∞ α_k / b_k) / √(∑ α_k(1-α_k))`. -/
theorem inf_integral_norm_sub_expectedMap_le
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H} {σ : ℝ}
    (hT : SatisfiesAssumption1 p T σ)
    {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Ioc (0 : ℝ) 1)
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    {ξ : (k : ℕ) → Fin (b k) → Ω → ι} {x₀ : H}
    (hfilt : IsMiniBatchKMFiltration P ℱ p b ξ (fun _ ↦ x₀))
    (hsum : Summable (fun k ↦ 1 / Real.sqrt (b k : ℝ)))
    {xStar : H} (hxStar : xStar ∈ Function.fixedPoints (expectedMap p T))
    {K : ℕ} (hK : 0 < K) (hden : 0 < ∑ k ∈ Finset.range K, α k * (1 - α k)) :
    ((Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne') fun k ↦
        ∫ ω, ‖miniBatchKMProcess T α b ξ (fun _ ↦ x₀) k ω -
          expectedMap p T (miniBatchKMProcess T α b ξ (fun _ ↦ x₀) k ω)‖ ∂P) ≤
      (1 / Real.sqrt (∑ k ∈ Finset.range K, α k * (1 - α k))) *
        Real.sqrt (‖x₀ - xStar‖ ^ 2 + σ ^ 2 * ∑' k, α k / (b k : ℝ)) :=
  inf_integral_norm_sub_expectedMap_le_on hp hT.1
    ⟨hT.2.1, fun x _ ↦ hT.2.2 x⟩ hα hb hfilt (fun _ _ ↦ Set.mem_univ _) hsum hxStar hK hden

/-- Asymptotic `O(1 / √(∑_{k=0}^{K-1} α_k (1 - α_k)))` rate form of `Theorem 3.2` on an invariant
set `S`. -/
theorem isBigO_inf_integral_norm_sub_expectedMap_on
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H} (hT : IsNonexpansiveFamily T)
    {S : Set H} {σ : ℝ} (hS : HasBoundedVarianceOn S p T σ)
    {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Ioc (0 : ℝ) 1)
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    {ξ : (k : ℕ) → Fin (b k) → Ω → ι} {x₀ : H}
    (hfilt : IsMiniBatchKMFiltration P ℱ p b ξ (fun _ ↦ x₀))
    (hinv : ∀ k ω, miniBatchKMProcess T α b ξ (fun _ ↦ x₀) k ω ∈ S)
    (hsum : Summable (fun k ↦ 1 / Real.sqrt (b k : ℝ)))
    {xStar : H} (hxStar : xStar ∈ Function.fixedPoints (expectedMap p T))
    (hev_den : ∀ᶠ K : ℕ in atTop, 0 < ∑ k ∈ Finset.range K, α k * (1 - α k)) :
    (fun K : ℕ ↦ if hK : 0 < K then
        (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne') fun k ↦
          ∫ ω, ‖miniBatchKMProcess T α b ξ (fun _ ↦ x₀) k ω -
            expectedMap p T (miniBatchKMProcess T α b ξ (fun _ ↦ x₀) k ω)‖ ∂P
      else 0) =O[atTop]
      (fun K : ℕ ↦ 1 / Real.sqrt (∑ k ∈ Finset.range K, α k * (1 - α k))) := by
  set C := Real.sqrt (‖x₀ - xStar‖ ^ 2 + σ ^ 2 * ∑' k, α k / (b k : ℝ))
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_gt_atTop 0, hev_den] with K hK hden
  rw [dite_eq_left hK]
  have hnonneg_lhs : 0 ≤ (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne') fun k ↦
      ∫ ω, ‖miniBatchKMProcess T α b ξ (fun _ ↦ x₀) k ω -
        expectedMap p T (miniBatchKMProcess T α b ξ (fun _ ↦ x₀) k ω)‖ ∂P := by
    rw [Finset.le_inf'_iff]
    intro k _
    exact integral_nonneg fun _ ↦ norm_nonneg _
  have hnonneg_rhs : 0 ≤ 1 / Real.sqrt (∑ k ∈ Finset.range K, α k * (1 - α k)) := by positivity
  rw [Real.norm_of_nonneg hnonneg_lhs, Real.norm_of_nonneg hnonneg_rhs, mul_comm]
  exact inf_integral_norm_sub_expectedMap_le_on hp hT hS hα hb hfilt hinv hsum hxStar hK hden

/-- Asymptotic `O(1 / √(∑_{k=0}^{K-1} α_k (1 - α_k)))` rate form of `Theorem 3.2` (line 848)
whenever `∑_{k=0}^{K-1} α_k (1 - α_k)` is eventually positive. -/
theorem isBigO_inf_integral_norm_sub_expectedMap
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H} {σ : ℝ}
    (hT : SatisfiesAssumption1 p T σ)
    {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Ioc (0 : ℝ) 1)
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    {ξ : (k : ℕ) → Fin (b k) → Ω → ι} {x₀ : H}
    (hfilt : IsMiniBatchKMFiltration P ℱ p b ξ (fun _ ↦ x₀))
    (hsum : Summable (fun k ↦ 1 / Real.sqrt (b k : ℝ)))
    {xStar : H} (hxStar : xStar ∈ Function.fixedPoints (expectedMap p T))
    (hev_den : ∀ᶠ K : ℕ in atTop, 0 < ∑ k ∈ Finset.range K, α k * (1 - α k)) :
    (fun K : ℕ ↦ if hK : 0 < K then
        (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne') fun k ↦
          ∫ ω, ‖miniBatchKMProcess T α b ξ (fun _ ↦ x₀) k ω -
            expectedMap p T (miniBatchKMProcess T α b ξ (fun _ ↦ x₀) k ω)‖ ∂P
      else 0) =O[atTop]
      (fun K : ℕ ↦ 1 / Real.sqrt (∑ k ∈ Finset.range K, α k * (1 - α k))) :=
  isBigO_inf_integral_norm_sub_expectedMap_on hp hT.1
    ⟨hT.2.1, fun x _ ↦ hT.2.2 x⟩ hα hb hfilt (fun _ _ ↦ Set.mem_univ _) hsum hxStar hev_den

/-! ### 3. Section 3.2.1 Concrete Convergence Rates -/

/-- Explicit `O(1 / √K)` rate bound for a constant step size `α ∈ (0, 1)` on an invariant set `S`
with increasing batch sizes satisfying `∀ n, ∑_{k=0}^{n-1} 1 / √b_k ≤ B`. -/
theorem inf_integral_norm_sub_expectedMap_constStepSize_le_on
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H} (hT : IsNonexpansiveFamily T)
    {S : Set H} {σ B : ℝ} (hS : HasBoundedVarianceOn S p T σ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    (hB : ∀ n, ∑ k ∈ Finset.range n, 1 / Real.sqrt (b k : ℝ) ≤ B)
    {ξ : (k : ℕ) → Fin (b k) → Ω → ι} {x₀ : H}
    (hfilt : IsMiniBatchKMFiltration P ℱ p b ξ (fun _ ↦ x₀))
    (hinv : ∀ k ω, miniBatchKMProcess T (constStepSize α) b ξ (fun _ ↦ x₀) k ω ∈ S)
    {xStar : H} (hxStar : xStar ∈ Function.fixedPoints (expectedMap p T))
    {K : ℕ} (hK : 0 < K) :
    ((Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne') fun k ↦
        ∫ ω, ‖miniBatchKMProcess T (constStepSize α) b ξ (fun _ ↦ x₀) k ω -
          expectedMap p T (miniBatchKMProcess T (constStepSize α) b ξ (fun _ ↦ x₀) k ω)‖ ∂P) ≤
      Real.sqrt ((‖x₀ - xStar‖ ^ 2 + σ ^ 2 * α * B) / (α * (1 - α) * (K : ℝ))) := by
  have hsum : Summable (fun k ↦ 1 / Real.sqrt (b k : ℝ)) :=
    summable_of_sum_range_le (fun _ ↦ by positivity) hB
  have hden : 0 < ∑ k ∈ Finset.range K, constStepSize α k * (1 - constStepSize α k) :=
    sum_mul_one_sub_pos (fun _ ↦ hα) hK
  have hthm2 := inf_integral_norm_sub_expectedMap_le_on hp hT hS
    (fun _ ↦ Set.Ioo_subset_Ioc_self hα) hb hfilt hinv hsum hxStar hK hden
  have hrate := constStepSize_rate_bound_le
    (D := ‖x₀ - xStar‖ ^ 2) (σ := σ) hα (sq_nonneg _) hb hB hK
  simp only [constStepSize_apply] at hrate
  have hthm2' : ((Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne') fun k ↦
      ∫ ω, ‖miniBatchKMProcess T (fun _ ↦ α) b ξ (fun _ ↦ x₀) k ω -
        expectedMap p T (miniBatchKMProcess T (fun _ ↦ α) b ξ (fun _ ↦ x₀) k ω)‖ ∂P) ≤
    Real.sqrt (‖x₀ - xStar‖ ^ 2 + σ ^ 2 * ∑' k, α / (b k : ℝ)) /
      Real.sqrt (∑ k ∈ Finset.range K, α * (1 - α)) := by
    simpa only [constStepSize_apply, one_div, inv_mul_eq_div] using hthm2
  exact hthm2'.trans hrate

/-- Explicit `O(1 / √K)` rate bound for a constant step size `α ∈ (0, 1)` and increasing batch
sizes satisfying `∀ n, ∑_{k=0}^{n-1} 1 / √b_k ≤ B` (Eq. (27), lines 908–918). -/
theorem inf_integral_norm_sub_expectedMap_constStepSize_le
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H} {σ B : ℝ}
    (hT : SatisfiesAssumption1 p T σ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    (hB : ∀ n, ∑ k ∈ Finset.range n, 1 / Real.sqrt (b k : ℝ) ≤ B)
    {ξ : (k : ℕ) → Fin (b k) → Ω → ι} {x₀ : H}
    (hfilt : IsMiniBatchKMFiltration P ℱ p b ξ (fun _ ↦ x₀))
    {xStar : H} (hxStar : xStar ∈ Function.fixedPoints (expectedMap p T))
    {K : ℕ} (hK : 0 < K) :
    ((Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne') fun k ↦
        ∫ ω, ‖miniBatchKMProcess T (constStepSize α) b ξ (fun _ ↦ x₀) k ω -
          expectedMap p T (miniBatchKMProcess T (constStepSize α) b ξ (fun _ ↦ x₀) k ω)‖ ∂P) ≤
      Real.sqrt ((‖x₀ - xStar‖ ^ 2 + σ ^ 2 * α * B) / (α * (1 - α) * (K : ℝ))) :=
  inf_integral_norm_sub_expectedMap_constStepSize_le_on hp hT.1
    ⟨hT.2.1, fun x _ ↦ hT.2.2 x⟩ hα hb hB hfilt (fun _ _ ↦ Set.mem_univ _) hxStar hK

/-- Asymptotic `O(1 / √K)` convergence rate for a constant step size `α ∈ (0, 1)` on an invariant
set `S`. -/
theorem isBigO_inf_integral_norm_sub_expectedMap_constStepSize_on
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H} (hT : IsNonexpansiveFamily T)
    {S : Set H} {σ : ℝ} (hS : HasBoundedVarianceOn S p T σ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    {ξ : (k : ℕ) → Fin (b k) → Ω → ι} {x₀ : H}
    (hfilt : IsMiniBatchKMFiltration P ℱ p b ξ (fun _ ↦ x₀))
    (hinv : ∀ k ω, miniBatchKMProcess T (constStepSize α) b ξ (fun _ ↦ x₀) k ω ∈ S)
    (hsum : Summable (fun k ↦ 1 / Real.sqrt (b k : ℝ)))
    {xStar : H} (hxStar : xStar ∈ Function.fixedPoints (expectedMap p T)) :
    (fun K : ℕ ↦ if hK : 0 < K then
        (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne') fun k ↦
          ∫ ω, ‖miniBatchKMProcess T (constStepSize α) b ξ (fun _ ↦ x₀) k ω -
            expectedMap p T (miniBatchKMProcess T (constStepSize α) b ξ (fun _ ↦ x₀) k ω)‖ ∂P
      else 0) =O[atTop]
      (fun K : ℕ ↦ 1 / Real.sqrt (K : ℝ)) := by
  have hev_den : ∀ᶠ K : ℕ in atTop,
      0 < ∑ k ∈ Finset.range K, constStepSize α k * (1 - constStepSize α k) :=
    (eventually_gt_atTop 0).mono fun _ hK ↦ sum_mul_one_sub_pos (fun _ ↦ hα) hK
  exact (isBigO_inf_integral_norm_sub_expectedMap_on hp hT hS
    (fun _ ↦ Set.Ioo_subset_Ioc_self hα) hb hfilt hinv hsum hxStar hev_den).trans
    (isBigO_constStepSize_rate 1 hα)

/-- Asymptotic `O(1 / √K)` convergence rate for a constant step size `α ∈ (0, 1)` (Eq. (27),
line 911). -/
theorem isBigO_inf_integral_norm_sub_expectedMap_constStepSize
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H} {σ : ℝ}
    (hT : SatisfiesAssumption1 p T σ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    {ξ : (k : ℕ) → Fin (b k) → Ω → ι} {x₀ : H}
    (hfilt : IsMiniBatchKMFiltration P ℱ p b ξ (fun _ ↦ x₀))
    (hsum : Summable (fun k ↦ 1 / Real.sqrt (b k : ℝ)))
    {xStar : H} (hxStar : xStar ∈ Function.fixedPoints (expectedMap p T)) :
    (fun K : ℕ ↦ if hK : 0 < K then
        (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne') fun k ↦
          ∫ ω, ‖miniBatchKMProcess T (constStepSize α) b ξ (fun _ ↦ x₀) k ω -
            expectedMap p T (miniBatchKMProcess T (constStepSize α) b ξ (fun _ ↦ x₀) k ω)‖ ∂P
      else 0) =O[atTop]
      (fun K : ℕ ↦ 1 / Real.sqrt (K : ℝ)) :=
  isBigO_inf_integral_norm_sub_expectedMap_constStepSize_on hp hT.1
    ⟨hT.2.1, fun x _ ↦ hT.2.2 x⟩ hα hb hfilt (fun _ _ ↦ Set.mem_univ _) hsum hxStar

private lemma eventually_sum_diminishingStepSize_mul_one_sub_pos
    {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
    ∀ᶠ K : ℕ in atTop,
      0 < ∑ k ∈ Finset.range K, diminishingStepSize a k * (1 - diminishingStepSize a k) :=
  ((tendsto_sum_diminishingStepSize_mul_one_sub_atTop ha).eventually_gt_atTop 0)

/-- Stated asymptotic rate `O(1 / √(K^{1 - 2a}))` for diminishing step sizes `α_k = (k + 1)^{-a}`
with `a ∈ (0, 1 / 2)` (Section 3.2.1, line 925). -/
theorem isBigO_inf_integral_norm_sub_expectedMap_diminishing_lt_half
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H} {σ : ℝ}
    (hT : SatisfiesAssumption1 p T σ)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    {ξ : (k : ℕ) → Fin (b k) → Ω → ι} {x₀ : H}
    (hfilt : IsMiniBatchKMFiltration P ℱ p b ξ (fun _ ↦ x₀))
    (hsum : Summable (fun k ↦ 1 / Real.sqrt (b k : ℝ)))
    {xStar : H} (hxStar : xStar ∈ Function.fixedPoints (expectedMap p T)) :
    (fun K : ℕ ↦ if hK : 0 < K then
        (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne') fun k ↦
          ∫ ω, ‖miniBatchKMProcess T (diminishingStepSize a) b ξ (fun _ ↦ x₀) k ω -
            expectedMap p T (miniBatchKMProcess T (diminishingStepSize a) b ξ (fun _ ↦ x₀) k ω)‖ ∂P
      else 0) =O[atTop]
      (fun K : ℕ ↦ 1 / Real.sqrt ((K : ℝ) ^ (1 - 2 * a))) := by
  have ha_ioc : a ∈ Set.Ioc (0 : ℝ) 1 := ⟨ha.1, by linarith [ha.2]⟩
  exact (isBigO_inf_integral_norm_sub_expectedMap hp hT
    (diminishingStepSize_mem_Ioc ha.1) hb hfilt hsum hxStar
    (eventually_sum_diminishingStepSize_mul_one_sub_pos ha_ioc)).trans
    (isBigO_diminishingStepSize_rate_of_lt_half 1 ha)

/-- Sharp asymptotic rate `O(1 / √(K^{1 - a}))` for diminishing step sizes `α_k = (k + 1)^{-a}`
with `a ∈ (0, 1 / 2)` (Section 3.2.1, line 925). -/
theorem isBigO_inf_integral_norm_sub_expectedMap_diminishing_lt_half_sharp
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H} {σ : ℝ}
    (hT : SatisfiesAssumption1 p T σ)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    {ξ : (k : ℕ) → Fin (b k) → Ω → ι} {x₀ : H}
    (hfilt : IsMiniBatchKMFiltration P ℱ p b ξ (fun _ ↦ x₀))
    (hsum : Summable (fun k ↦ 1 / Real.sqrt (b k : ℝ)))
    {xStar : H} (hxStar : xStar ∈ Function.fixedPoints (expectedMap p T)) :
    (fun K : ℕ ↦ if hK : 0 < K then
        (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne') fun k ↦
          ∫ ω, ‖miniBatchKMProcess T (diminishingStepSize a) b ξ (fun _ ↦ x₀) k ω -
            expectedMap p T (miniBatchKMProcess T (diminishingStepSize a) b ξ (fun _ ↦ x₀) k ω)‖ ∂P
      else 0) =O[atTop]
      (fun K : ℕ ↦ 1 / Real.sqrt ((K : ℝ) ^ (1 - a))) := by
  have ha_ioc : a ∈ Set.Ioc (0 : ℝ) 1 := ⟨ha.1, by linarith [ha.2]⟩
  exact (isBigO_inf_integral_norm_sub_expectedMap hp hT
    (diminishingStepSize_mem_Ioc ha.1) hb hfilt hsum hxStar
    (eventually_sum_diminishingStepSize_mul_one_sub_pos ha_ioc)).trans
    (isBigO_diminishingStepSize_rate_of_lt_half_sharp 1 ha)

/-- Asymptotic rate `O(1 / √(√K - log K))` for diminishing step sizes `α_k = (k + 1)^{-1/2}`
(`a = 1 / 2`, Section 3.2.1, line 927). -/
theorem isBigO_inf_integral_norm_sub_expectedMap_diminishing_half
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H} {σ : ℝ}
    (hT : SatisfiesAssumption1 p T σ)
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    {ξ : (k : ℕ) → Fin (b k) → Ω → ι} {x₀ : H}
    (hfilt : IsMiniBatchKMFiltration P ℱ p b ξ (fun _ ↦ x₀))
    (hsum : Summable (fun k ↦ 1 / Real.sqrt (b k : ℝ)))
    {xStar : H} (hxStar : xStar ∈ Function.fixedPoints (expectedMap p T)) :
    (fun K : ℕ ↦ if hK : 0 < K then
        (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne') fun k ↦
          ∫ ω, ‖miniBatchKMProcess T (diminishingStepSize (1 / 2)) b ξ (fun _ ↦ x₀) k ω -
            expectedMap p T
              (miniBatchKMProcess T (diminishingStepSize (1 / 2)) b ξ (fun _ ↦ x₀) k ω)‖ ∂P
      else 0) =O[atTop]
      (fun K : ℕ ↦ 1 / Real.sqrt (Real.sqrt (K : ℝ) - Real.log (K : ℝ))) := by
  have ha_ioc : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact (isBigO_inf_integral_norm_sub_expectedMap hp hT
    (diminishingStepSize_mem_Ioc (by norm_num)) hb hfilt hsum hxStar
    (eventually_sum_diminishingStepSize_mul_one_sub_pos ha_ioc)).trans
    (isBigO_diminishingStepSize_rate_half 1)

/-- Power-law asymptotic rate `O(1 / K^{1 / 4})` for diminishing step sizes `α_k = (k + 1)^{-1/2}`
(`a = 1 / 2`, Section 3.2.1, line 927). -/
theorem isBigO_inf_integral_norm_sub_expectedMap_diminishing_half_rpow
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H} {σ : ℝ}
    (hT : SatisfiesAssumption1 p T σ)
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    {ξ : (k : ℕ) → Fin (b k) → Ω → ι} {x₀ : H}
    (hfilt : IsMiniBatchKMFiltration P ℱ p b ξ (fun _ ↦ x₀))
    (hsum : Summable (fun k ↦ 1 / Real.sqrt (b k : ℝ)))
    {xStar : H} (hxStar : xStar ∈ Function.fixedPoints (expectedMap p T)) :
    (fun K : ℕ ↦ if hK : 0 < K then
        (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne') fun k ↦
          ∫ ω, ‖miniBatchKMProcess T (diminishingStepSize (1 / 2)) b ξ (fun _ ↦ x₀) k ω -
            expectedMap p T
              (miniBatchKMProcess T (diminishingStepSize (1 / 2)) b ξ (fun _ ↦ x₀) k ω)‖ ∂P
      else 0) =O[atTop]
      (fun K : ℕ ↦ 1 / (K : ℝ) ^ (1 / 4 : ℝ)) := by
  have ha_ioc : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact (isBigO_inf_integral_norm_sub_expectedMap hp hT
    (diminishingStepSize_mem_Ioc (by norm_num)) hb hfilt hsum hxStar
    (eventually_sum_diminishingStepSize_mul_one_sub_pos ha_ioc)).trans
    (isBigO_diminishingStepSize_rate_half_rpow 1)

/-- Asymptotic rate `O(1 / √(K^{1 - a}))` for diminishing step sizes `α_k = (k + 1)^{-a}`
with `a ∈ (1 / 2, 1)` (Section 3.2.1, line 929). -/
theorem isBigO_inf_integral_norm_sub_expectedMap_diminishing_half_lt
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H} {σ : ℝ}
    (hT : SatisfiesAssumption1 p T σ)
    {a : ℝ} (ha : a ∈ Set.Ioo (1 / 2 : ℝ) 1)
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    {ξ : (k : ℕ) → Fin (b k) → Ω → ι} {x₀ : H}
    (hfilt : IsMiniBatchKMFiltration P ℱ p b ξ (fun _ ↦ x₀))
    (hsum : Summable (fun k ↦ 1 / Real.sqrt (b k : ℝ)))
    {xStar : H} (hxStar : xStar ∈ Function.fixedPoints (expectedMap p T)) :
    (fun K : ℕ ↦ if hK : 0 < K then
        (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne') fun k ↦
          ∫ ω, ‖miniBatchKMProcess T (diminishingStepSize a) b ξ (fun _ ↦ x₀) k ω -
            expectedMap p T (miniBatchKMProcess T (diminishingStepSize a) b ξ (fun _ ↦ x₀) k ω)‖ ∂P
      else 0) =O[atTop]
      (fun K : ℕ ↦ 1 / Real.sqrt ((K : ℝ) ^ (1 - a))) := by
  have ha_ioc : a ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [ha.1], ha.2.le⟩
  exact (isBigO_inf_integral_norm_sub_expectedMap hp hT
    (diminishingStepSize_mem_Ioc ha_ioc.1) hb hfilt hsum hxStar
    (eventually_sum_diminishingStepSize_mul_one_sub_pos ha_ioc)).trans
    (isBigO_diminishingStepSize_rate_of_half_lt 1 ha)

/-- Asymptotic rate `O(1 / √(log K))` for diminishing step sizes `α_k = (k + 1)^{-1}` (`a = 1`,
Section 3.2.1, line 931). -/
theorem isBigO_inf_integral_norm_sub_expectedMap_diminishing_one
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H} {σ : ℝ}
    (hT : SatisfiesAssumption1 p T σ)
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    {ξ : (k : ℕ) → Fin (b k) → Ω → ι} {x₀ : H}
    (hfilt : IsMiniBatchKMFiltration P ℱ p b ξ (fun _ ↦ x₀))
    (hsum : Summable (fun k ↦ 1 / Real.sqrt (b k : ℝ)))
    {xStar : H} (hxStar : xStar ∈ Function.fixedPoints (expectedMap p T)) :
    (fun K : ℕ ↦ if hK : 0 < K then
        (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne') fun k ↦
          ∫ ω, ‖miniBatchKMProcess T (diminishingStepSize 1) b ξ (fun _ ↦ x₀) k ω -
            expectedMap p T (miniBatchKMProcess T (diminishingStepSize 1) b ξ (fun _ ↦ x₀) k ω)‖ ∂P
      else 0) =O[atTop]
      (fun K : ℕ ↦ 1 / Real.sqrt (Real.log (K : ℝ))) := by
  have ha_ioc : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  exact (isBigO_inf_integral_norm_sub_expectedMap hp hT
    (diminishingStepSize_mem_Ioc zero_lt_one) hb hfilt hsum hxStar
    (eventually_sum_diminishingStepSize_mul_one_sub_pos ha_ioc)).trans
    (isBigO_diminishingStepSize_rate_one 1)

/-- Second-moment upper bound for a constant batch size `b_k = b > 0` (Section 3.2.1,
lines 939–945):
`min_{k < K} 𝔼[‖x_k - T(x_k)‖^2] ≤ (‖x_0 - x⋆‖^2 + (σ^2 / b) ∑_{k=0}^{K-1} α_k) / ∑ α_k(1-α_k)`. -/
theorem inf_integral_norm_sub_expectedMap_sq_constBatch_le
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H} {σ : ℝ}
    (hT : SatisfiesAssumption1 p T σ)
    {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Ioc (0 : ℝ) 1)
    {b_const : ℕ} (hb : 0 < b_const)
    {ξ : (k : ℕ) → Fin b_const → Ω → ι} {x₀ : H}
    (hfilt : IsMiniBatchKMFiltration P ℱ p (fun _ ↦ b_const) ξ (fun _ ↦ x₀))
    {xStar : H} (hxStar : xStar ∈ Function.fixedPoints (expectedMap p T))
    {K : ℕ} (hK : 0 < K) (hden : 0 < ∑ k ∈ Finset.range K, α k * (1 - α k)) :
    ((Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne') fun k ↦
        ∫ ω, ‖miniBatchKMProcess T α (fun _ ↦ b_const) ξ (fun _ ↦ x₀) k ω -
          expectedMap p T
            (miniBatchKMProcess T α (fun _ ↦ b_const) ξ (fun _ ↦ x₀) k ω)‖ ^ 2 ∂P) ≤
      (‖x₀ - xStar‖ ^ 2 + (σ ^ 2 / (b_const : ℝ)) * ∑ k ∈ Finset.range K, α k) /
        ∑ k ∈ Finset.range K, α k * (1 - α k) := by
  have h1 := inf_integral_norm_sub_expectedMap_sq_le hp hT hα
    (fun _ ↦ hb) hfilt hxStar hK hden
  rw [integral_const, probReal_univ, one_smul] at h1
  have hsum_eq : σ ^ 2 * ∑ k ∈ Finset.range K, α k / (b_const : ℝ) =
      (σ ^ 2 / (b_const : ℝ)) * ∑ k ∈ Finset.range K, α k := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rwa [hsum_eq] at h1

end Theorem2

end Papers.arxiv_2604_06909
