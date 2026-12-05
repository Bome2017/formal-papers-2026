module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anik Kumar Paul, Nibedita Roy, Nagesh
   Talagani, Swetha Ganesh, Gugan Thoppe, Alexandre Reiffers-Masson, "Adversary-Robust Learning
   from Fully Asynchronous Directional Derivative Estimates", arXiv:2605.09337 (v1),
   https://arxiv.org/abs/2605.09337. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09337.AlmostSureBoundedness
public import Papers.arxiv_2605_09337.DifferentialInclusion
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import PaperLib.Probability.Martingale.ConvexComposition

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Asymptotic Almost Sure Convergence of FAR-SIGN (Lemmas B.9–B.10 and Theorem 2.1)

This module formalizes the fast- and slow-timescale martingale noise tail bounds and the main
asymptotic almost sure stationarity convergence theorem (Theorem 2.1) from `arXiv:2605.09337v1`
under standard Lean axioms:

1. **Stopping times and martingale-difference decompositions**: block-end stopping times
   `stoppingBlockEnd` ($\tau^1(n, T)$ and $\tau^2(n, T)$), delayed directional residual
   `delayedResidual`, and martingale-difference noise sequences `fastNoiseDiff`, `slowNoiseDiff`.
2. **Slow-timescale noise control (Lemma B.10)**: $L^2$-bounded martingale convergence
   `ae_tendsto_slowNoiseSum` and vanishing block supremum `ae_tendsto_blockSup_slowNoiseSum`.
3. **Fast-timescale noise control (Lemma B.9)**: localized square-integrable martingale
   convergence `ae_tendsto_fastNoiseSum` and vanishing block supremum
   `ae_tendsto_blockSup_fastNoiseSum` via almost sure iterate boundedness.
4. **Main convergence theorems (Theorem 2.1)**: master almost sure stationarity theorem
   `ae_tendsto_infDist_stationarySet_master`, first-order and zeroth-order step-size
   specializations (`ae_tendsto_infDist_stationarySet_of_stepSize`,
   `ae_tendsto_infDist_stationarySet_of_zerothOrderStepSize`), and Algorithm 1 theorems
   (`ae_tendsto_infDist_stationarySet_firstOrder`, `ae_tendsto_infDist_stationarySet_zerothOrder`,
   `ae_tendsto_infDist_stationarySet_zerothOrderCoupled`), establishing both
   `Metric.infDist (x n ω) (stationarySet gradf) → 0` and `gradf (x n ω) → 0` almost surely.

## Main declarations

* `Papers.arxiv_2605_09337.exists_stoppingBlockEnd`,
  `Papers.arxiv_2605_09337.stoppingBlockEnd`, `Papers.arxiv_2605_09337.stoppingBlockEnd_def`,
  `Papers.arxiv_2605_09337.le_stoppingBlockEnd`,
  `Papers.arxiv_2605_09337.le_sum_Icc_stoppingBlockEnd`,
  `Papers.arxiv_2605_09337.sum_Icc_lt_of_lt_stoppingBlockEnd`.
* `Papers.arxiv_2605_09337.delayedResidual`,
  `Papers.arxiv_2605_09337.fastNoiseDiff`, `Papers.arxiv_2605_09337.slowNoiseDiff`,
  `Papers.arxiv_2605_09337.isMartingaleDifference_slowNoiseDiff`,
  `Papers.arxiv_2605_09337.memLp_slowNoiseDiff`,
  `Papers.arxiv_2605_09337.isMartingaleDifference_fastNoiseDiff`,
  `Papers.arxiv_2605_09337.memLp_fastNoiseDiff`.
* `Papers.arxiv_2605_09337.slowNoiseSum`,
  `Papers.arxiv_2605_09337.ae_tendsto_slowNoiseSum`,
  `Papers.arxiv_2605_09337.ae_tendsto_blockSup_slowNoiseSum`.
* `Papers.arxiv_2605_09337.fastNoiseSum`,
  `Papers.arxiv_2605_09337.ae_tendsto_fastNoiseSum`,
  `Papers.arxiv_2605_09337.ae_tendsto_blockSup_fastNoiseSum`.
* `Papers.arxiv_2605_09337.tendsto_gradf_zero_of_tendsto_infDist_stationarySet`,
  `Papers.arxiv_2605_09337.ae_tendsto_infDist_stationarySet_master`,
  `Papers.arxiv_2605_09337.ae_tendsto_infDist_stationarySet_of_stepSize`,
  `Papers.arxiv_2605_09337.ae_tendsto_infDist_stationarySet_of_zerothOrderStepSize`,
  `Papers.arxiv_2605_09337.ae_tendsto_infDist_stationarySet_firstOrder`,
  `Papers.arxiv_2605_09337.ae_tendsto_infDist_stationarySet_zerothOrder`,
  `Papers.arxiv_2605_09337.ae_tendsto_infDist_stationarySet_zerothOrderCoupled`.

## Source correspondence

* `neurips_2026.tex` (`arXiv:2605.09337v1`):
  * Stopping times (`\label{eq:tau_fast}`, lines 4747–4776):
    `stoppingBlockEnd`.
  * Lemma B.9 (`\label{Corolloary assumption on noise}`, lines 4852–4935):
    `fastNoiseDiff`, `fastNoiseSum`, `ae_tendsto_fastNoiseSum`,
    `ae_tendsto_blockSup_fastNoiseSum`.
  * Lemma B.10 (`\label{LemmaNoiseSlow}`, lines 4937–4959):
    `slowNoiseDiff`, `slowNoiseSum`, `ae_tendsto_slowNoiseSum`,
    `ae_tendsto_blockSup_slowNoiseSum`.
  * Theorem 2.1 (`\label{thm:almost.sure.conv}`, lines 737–743 and 4648–4849):
    `ae_tendsto_infDist_stationarySet_master`, `ae_tendsto_infDist_stationarySet_of_stepSize`,
    `ae_tendsto_infDist_stationarySet_of_zerothOrderStepSize`,
    `ae_tendsto_infDist_stationarySet_firstOrder`,
    `ae_tendsto_infDist_stationarySet_zerothOrder`,
    `ae_tendsto_infDist_stationarySet_zerothOrderCoupled`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory Metric Set
open scoped Topology InnerProductSpace NNReal ENNReal ProbabilityTheory

namespace Papers.arxiv_2605_09337

/-! ### 1. Block-End Stopping Times -/

/-- Existence of a block-end index $m \ge n$ with $\sum_{k=n}^{m+1} w_k \ge T$ when $w_k > 0$
and $\sum_k w_k = \infty$. -/
theorem exists_stoppingBlockEnd {w : ℕ → ℝ} (hw_pos : ∀ n, 0 < w n)
    (hw_div : ¬ Summable w) (n : ℕ) (T : ℝ) :
    ∃ m : ℕ, n ≤ m ∧ T ≤ ∑ k ∈ Finset.Icc n (m + 1), w k := by
  have htend : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, w k) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦ (hw_pos k).le).mp hw_div
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (htend.eventually_ge_atTop (T + ∑ k ∈ Finset.range n, w k))
  refine ⟨max n N, le_max_left n N, ?_⟩
  have hle : N ≤ max n N + 2 := (le_max_right n N).trans (Nat.le_add_right _ 2)
  have hN' : T + ∑ k ∈ Finset.range n, w k ≤ ∑ k ∈ Finset.range (max n N + 2), w k :=
    (hN N le_rfl).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hle))
      fun k _ _ ↦ (hw_pos k).le)
  have hIcc : Finset.Icc n (max n N + 1) = Finset.Ico n (max n N + 2) := rfl
  rw [hIcc, Finset.sum_Ico_eq_sub w (show n ≤ max n N + 2 by omega)]
  linarith

/-- Block-end stopping index $\tau(n, T) := \min \{ m \ge n \mid \sum_{k=n}^{m+1} w_k \ge T \}$
for positive non-summable step sizes $w_k > 0$. -/
noncomputable def stoppingBlockEnd (w : ℕ → ℝ) (hw_pos : ∀ n, 0 < w n)
    (hw_div : ¬ Summable w) (n : ℕ) (T : ℝ) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_stoppingBlockEnd hw_pos hw_div n T)

/-- Definitional expansion of `stoppingBlockEnd`. -/
theorem stoppingBlockEnd_def (w : ℕ → ℝ) (hw_pos : ∀ n, 0 < w n)
    (hw_div : ¬ Summable w) (n : ℕ) (T : ℝ) :
    stoppingBlockEnd w hw_pos hw_div n T =
      @Nat.find _ (Classical.decPred _) (exists_stoppingBlockEnd hw_pos hw_div n T) := by
  rfl

/-- The stopping index satisfies $n \le \tau(n, T)$. -/
theorem le_stoppingBlockEnd (w : ℕ → ℝ) (hw_pos : ∀ n, 0 < w n)
    (hw_div : ¬ Summable w) (n : ℕ) (T : ℝ) :
    n ≤ stoppingBlockEnd w hw_pos hw_div n T :=
  (@Nat.find_spec _ (Classical.decPred _) (exists_stoppingBlockEnd hw_pos hw_div n T)).1

/-- The step-size sum across `[n, stoppingBlockEnd ... + 1]` is at least `T`. -/
theorem le_sum_Icc_stoppingBlockEnd (w : ℕ → ℝ) (hw_pos : ∀ n, 0 < w n)
    (hw_div : ¬ Summable w) (n : ℕ) (T : ℝ) :
    T ≤ ∑ k ∈ Finset.Icc n (stoppingBlockEnd w hw_pos hw_div n T + 1), w k :=
  (@Nat.find_spec _ (Classical.decPred _) (exists_stoppingBlockEnd hw_pos hw_div n T)).2

/-- Minimality of `stoppingBlockEnd`: every `m` with `n ≤ m < stoppingBlockEnd ...` has step-size
sum over `[n, m + 1]` strictly less than `T`. -/
theorem sum_Icc_lt_of_lt_stoppingBlockEnd (w : ℕ → ℝ) (hw_pos : ∀ n, 0 < w n)
    (hw_div : ¬ Summable w) {n m : ℕ} (T : ℝ) (hnm : n ≤ m)
    (hm : m < stoppingBlockEnd w hw_pos hw_div n T) :
    ∑ k ∈ Finset.Icc n (m + 1), w k < T := by
  have hnot : ¬ (n ≤ m ∧ T ≤ ∑ k ∈ Finset.Icc n (m + 1), w k) :=
    @Nat.find_min _ (Classical.decPred _) (exists_stoppingBlockEnd hw_pos hw_div n T) m hm
  push Not at hnot
  exact hnot hnm

/-! ### 2. Delayed Residuals and Martingale-Difference Sequences -/

/-- Delayed directional residual
$(A^{(w)})^\top \nabla f(x_{n - \tau_n^{(w)}}) - y_n^{(w)}$ appearing in the conditional fast
drift and noise variance bound. -/
noncomputable def delayedResidual {Ω : Type*} {d N m : ℕ} (A : WorkerDictionary d N m)
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m))
    (τ_w : ℕ → Ω → Fin N → ℕ) (n : ℕ) (ω : Ω) (w : Fin N) : EuclideanSpace ℝ (Fin m) :=
  dictTranspose A w (gradf (x (n - τ_w n ω w) ω)) - y n ω w

/-- Definitional expansion of `delayedResidual`. -/
theorem delayedResidual_def {Ω : Type*} {d N m : ℕ} (A : WorkerDictionary d N m)
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m))
    (τ_w : ℕ → Ω → Fin N → ℕ) (n : ℕ) (ω : Ω) (w : Fin N) :
    delayedResidual A gradf x y τ_w n ω w =
      dictTranspose A w (gradf (x (n - τ_w n ω w) ω)) - y n ω w := by rfl

/-- Evaluation formula for `delayedResidual`. -/
@[simp, grind =]
theorem delayedResidual_apply {Ω : Type*} {d N m : ℕ} (A : WorkerDictionary d N m)
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m))
    (τ_w : ℕ → Ω → Fin N → ℕ) (n : ℕ) (ω : Ω) (w : Fin N) :
    delayedResidual A gradf x y τ_w n ω w =
      dictTranspose A w (gradf (x (n - τ_w n ω w) ω)) - y n ω w := by rfl

namespace IsTwoTimescaleDriftProcess

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
  {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)}
  {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {α β lam : ℕ → ℝ}
  {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
  {τ_w : ℕ → Ω → Fin N → ℕ} {g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)} {K1 K2 K3 K4 K4_lam K5 : ℝ}

/-- Strong $\mathcal{F}_n$-measurability of `delayedResidual` under `IsSmoothCoerciveObjective`. -/
theorem stronglyMeasurable_delayedResidual
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hf : IsSmoothCoerciveObjective f gradf L)
    (n : ℕ) (w : Fin N) :
    StronglyMeasurable[ℱ n] (fun ω ↦ delayedResidual A gradf x y τ_w n ω w) :=
  ((dictTransposeCLM A w).continuous.comp_stronglyMeasurable
    (hp.stronglyMeasurable_gradf_x_delayed hf n w)).sub (hp.adapted_y w n)

/-- Square-integrability of `delayedResidual` for honest workers $w \in \mathcal{A}^c$. -/
theorem memLp_delayedResidual [IsFiniteMeasure μ]
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hf : IsSmoothCoerciveObjective f gradf L)
    (hx₀ : MemLp (x 0) 2 μ) {w : Fin N} (hw : w ∈ A_advᶜ)
    (hy₀ : MemLp (fun ω ↦ y 0 ω w) 2 μ) (n : ℕ) :
    MemLp (fun ω ↦ delayedResidual A gradf x y τ_w n ω w) 2 μ :=
  ((dictTransposeCLM A w).comp_memLp' (hp.memLp_gradf_x_delayed hf hx₀ n w)).sub
    (hp.memLp_y hw hy₀ n)

end IsTwoTimescaleDriftProcess

/-- Fast-timescale martingale-difference noise increment
$M_{n+1}^{(1)} = \widetilde{h}^{(w)}(n) - \mathbb{E}[\widetilde{h}^{(w)}(n) \mid \mathcal{F}_n]$.
-/
noncomputable def fastNoiseDiff {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ) {N m : ℕ} (h_tilde : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m))
    (w : Fin N) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  h_tilde n ω w - μ[fun ω' ↦ h_tilde n ω' w | ℱ n] ω

/-- Definitional expansion of `fastNoiseDiff`. -/
theorem fastNoiseDiff_def {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ) {N m : ℕ} (h_tilde : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m))
    (w : Fin N) (n : ℕ) (ω : Ω) :
    fastNoiseDiff μ ℱ h_tilde w n ω =
      h_tilde n ω w - μ[fun ω' ↦ h_tilde n ω' w | ℱ n] ω := by rfl

/-- Evaluation formula for `fastNoiseDiff`. -/
@[simp, grind =]
theorem fastNoiseDiff_apply {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ) {N m : ℕ} (h_tilde : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m))
    (w : Fin N) (n : ℕ) (ω : Ω) :
    fastNoiseDiff μ ℱ h_tilde w n ω =
      h_tilde n ω w - μ[fun ω' ↦ h_tilde n ω' w | ℱ n] ω := by rfl

/-- Slow-timescale martingale-difference noise increment
$M_{n+1}^{(2)} = \widetilde{g}(n) - \mathbb{E}[\widetilde{g}(n) \mid \mathcal{F}_n]$. -/
noncomputable def slowNoiseDiff {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ) {d : ℕ} (g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  g_tilde n ω - μ[g_tilde n | ℱ n] ω

/-- Definitional expansion of `slowNoiseDiff`. -/
theorem slowNoiseDiff_def {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ) {d : ℕ} (g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (n : ℕ) (ω : Ω) :
    slowNoiseDiff μ ℱ g_tilde n ω = g_tilde n ω - μ[g_tilde n | ℱ n] ω := by rfl

/-- Evaluation formula for `slowNoiseDiff`. -/
@[simp, grind =]
theorem slowNoiseDiff_apply {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ) {d : ℕ} (g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (n : ℕ) (ω : Ω) :
    slowNoiseDiff μ ℱ g_tilde n ω = g_tilde n ω - μ[g_tilde n | ℱ n] ω := by rfl

private theorem ae_norm_condExp_slow_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
    {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {α β lam : ℕ → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {τ_w : ℕ → Ω → Fin N → ℕ} {g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)} {K1 K2 K3 K4 K4_lam K5 : ℝ}
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5) (n : ℕ) :
    ∀ᵐ ω ∂μ, ‖μ[g_tilde n | ℱ n] ω‖ ≤ K5 :=
  ae_bdd_norm_condExp_of_ae_bdd_norm (ae_of_all _ (hp.norm_g_tilde_le n))

/-- The slow-timescale noise increment `slowNoiseDiff μ ℱ g_tilde` is a martingale-difference
sequence with respect to `(ℱ, μ)`. -/
theorem isMartingaleDifference_slowNoiseDiff {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
    {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {α β lam : ℕ → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {τ_w : ℕ → Ω → Fin N → ℕ} {g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)} {K1 K2 K3 K4 K4_lam K5 : ℝ}
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5) :
    IsMartingaleDifference (slowNoiseDiff μ ℱ g_tilde) ℱ μ := by
  rw [isMartingaleDifference_iff]
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · exact (hp.stronglyMeasurable_g_tilde n).sub
      (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ n)))
  · exact ((hp.memLp_g_tilde n).integrable one_le_two).sub integrable_condExp
  · have hsub := condExp_sub ((hp.memLp_g_tilde n).integrable one_le_two)
      (integrable_condExp (μ := μ) (f := g_tilde n) (m := ℱ n)) (ℱ n)
    have hce : μ[μ[g_tilde n | ℱ n] | ℱ n] = μ[g_tilde n | ℱ n] :=
      condExp_of_stronglyMeasurable (ℱ.le n) stronglyMeasurable_condExp integrable_condExp
    filter_upwards [hsub] with ω hω
    change μ[g_tilde n - μ[g_tilde n | ℱ n] | ℱ n] ω = 0
    rw [hω, Pi.sub_apply, hce, sub_self]

/-- Square-integrability of `slowNoiseDiff μ ℱ g_tilde n` for all $n \ge 0$. -/
theorem memLp_slowNoiseDiff {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
    {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {α β lam : ℕ → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {τ_w : ℕ → Ω → Fin N → ℕ} {g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)} {K1 K2 K3 K4 K4_lam K5 : ℝ}
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5) (n : ℕ) :
    MemLp (slowNoiseDiff μ ℱ g_tilde n) 2 μ := by
  have hmeas : AEStronglyMeasurable (slowNoiseDiff μ ℱ g_tilde n) μ :=
    (((isMartingaleDifference_slowNoiseDiff hp).stronglyMeasurable_succ n).mono
      (ℱ.le (n + 1))).aestronglyMeasurable
  refine MemLp.of_bound hmeas (2 * K5) ?_
  filter_upwards [ae_norm_condExp_slow_le hp n] with ω hω
  calc ‖slowNoiseDiff μ ℱ g_tilde n ω‖
      ≤ ‖g_tilde n ω‖ + ‖μ[g_tilde n | ℱ n] ω‖ := norm_sub_le _ _
    _ ≤ K5 + K5 := add_le_add (hp.norm_g_tilde_le n ω) hω
    _ = 2 * K5 := by ring

/-- For every honest worker $w \in \mathcal{A}^c$, the fast-timescale noise increment
`fastNoiseDiff μ ℱ h_tilde w` is a martingale-difference sequence with respect to `(ℱ, μ)`. -/
theorem isMartingaleDifference_fastNoiseDiff {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
    {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {α β lam : ℕ → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {τ_w : ℕ → Ω → Fin N → ℕ} {g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)} {K1 K2 K3 K4 K4_lam K5 : ℝ}
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5) {w : Fin N} (hw : w ∈ A_advᶜ) :
    IsMartingaleDifference (fastNoiseDiff μ ℱ h_tilde w) ℱ μ := by
  rw [isMartingaleDifference_iff]
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · exact (hp.stronglyMeasurable_h_tilde n w hw).sub
      (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ n)))
  · exact ((hp.memLp_h_tilde n w hw).integrable one_le_two).sub integrable_condExp
  · have hsub := condExp_sub ((hp.memLp_h_tilde n w hw).integrable one_le_two)
      (integrable_condExp (μ := μ) (f := fun ω' ↦ h_tilde n ω' w) (m := ℱ n)) (ℱ n)
    have hce : μ[μ[fun ω' ↦ h_tilde n ω' w | ℱ n] | ℱ n] =
        μ[fun ω' ↦ h_tilde n ω' w | ℱ n] :=
      condExp_of_stronglyMeasurable (ℱ.le n) stronglyMeasurable_condExp integrable_condExp
    filter_upwards [hsub] with ω hω
    change μ[(fun ω' ↦ h_tilde n ω' w) - μ[fun ω' ↦ h_tilde n ω' w | ℱ n] | ℱ n] ω = 0
    rw [hω, Pi.sub_apply, hce, sub_self]

/-- Square-integrability of `fastNoiseDiff μ ℱ h_tilde w n` for every honest worker
$w \in \mathcal{A}^c$ and $n \ge 0$. -/
theorem memLp_fastNoiseDiff {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
    {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {α β lam : ℕ → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {τ_w : ℕ → Ω → Fin N → ℕ} {g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)} {K1 K2 K3 K4 K4_lam K5 : ℝ}
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hf : IsSmoothCoerciveObjective f gradf L)
    (hx₀ : MemLp (x 0) 2 μ) {w : Fin N} (hw : w ∈ A_advᶜ)
    (hy₀ : MemLp (fun ω ↦ y 0 ω w) 2 μ) (n : ℕ) :
    MemLp (fastNoiseDiff μ ℱ h_tilde w n) 2 μ := by
  have hB_L2 : MemLp (fun ω ↦ B_bias n ω w) 2 μ :=
    MemLp.of_bound ((hp.adapted_B_bias w hw n).mono (ℱ.le n)).aestronglyMeasurable
      (K1 * lam n) (ae_of_all _ fun ω ↦ hp.norm_B_bias_le n w hw ω)
  have hce_L2 : MemLp (μ[fun ω' ↦ h_tilde n ω' w | ℱ n]) 2 μ :=
    ((hp.memLp_delayedResidual hf hx₀ hw hy₀ n).add hB_L2).ae_eq (hp.condExp_h_tilde n w hw).symm
  exact (hp.memLp_h_tilde n w hw).sub hce_L2

/-! ### 3. Coordinatewise Martingale Convergence and Block-Supremum Helpers -/

private lemma ae_tendsto_of_euclidean_martingale_sq_bdd {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {k : ℕ}
    {S : ℕ → Ω → EuclideanSpace ℝ (Fin k)} (hS : Martingale S ℱ μ)
    (hS_L2 : ∀ n, MemLp (S n) 2 μ) {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ n, ∫ ω, ‖S n ω‖ ^ 2 ∂μ ≤ B) :
    ∀ᵐ ω ∂μ, ∃ L : EuclideanSpace ℝ (Fin k), Tendsto (fun n ↦ S n ω) atTop (𝓝 L) := by
  let C : ℝ≥0 := ⟨Real.sqrt B, Real.sqrt_nonneg B⟩
  have hcoord : ∀ j : Fin k, ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ S n ω j) atTop (𝓝 (ℱ.limitProcess (fun n ω' ↦ S n ω' j) μ ω)) := by
    intro j
    let P : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hMj : Martingale (fun n ω ↦ P (S n ω)) ℱ μ :=
      ⟨fun n ↦ P.continuous.comp_stronglyMeasurable (hS.stronglyMeasurable n), fun i m him ↦ by
        filter_upwards [P.comp_condExp_comm (m := ℱ i) (hS.integrable m),
          hS.condExp_ae_eq him] with ω hc heq
        dsimp only [Function.comp_def] at hc
        change μ[fun ω' ↦ P (S m ω') | ℱ i] ω = P (S i ω)
        rw [← hc, heq]⟩
    have hbdd : ∀ n, eLpNorm (fun ω ↦ P (S n ω)) 2 μ ≤ C := fun n ↦ by
      have hLn : MemLp (fun ω ↦ P (S n ω)) 2 μ := P.comp_memLp' (hS_L2 n)
      have hI_le : ∫ ω, ‖P (S n ω)‖ ^ 2 ∂μ ≤ B :=
        (integral_mono (hLn.integrable_norm_pow (by norm_num))
          ((hS_L2 n).integrable_norm_pow (by norm_num)) fun ω ↦
            pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (S n ω) j) 2).trans (hB n)
      have hp0 : (2 : ℝ) ≠ 0 := by norm_num
      have he_rpow : (eLpNorm (fun ω ↦ P (S n ω)) 2 μ) ^ (2 : ℝ) =
          ∫⁻ ω, ENNReal.ofReal (‖P (S n ω)‖ ^ 2) ∂μ := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          hLn.aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0, ENNReal.rpow_one]
        refine lintegral_congr fun ω ↦ ?_
        rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      have hC_rpow : (C : ℝ≥0∞) ^ (2 : ℝ) = ENNReal.ofReal B := by
        have hC_coe : (C : ℝ) = Real.sqrt B := rfl
        rw [← ENNReal.ofReal_coe_nnreal, ENNReal.rpow_two,
          ← ENNReal.ofReal_pow (NNReal.coe_nonneg C), hC_coe, Real.sq_sqrt hB_nn]
      rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2), he_rpow, hC_rpow,
        ← ofReal_integral_eq_lintegral_ofReal (hLn.integrable_norm_pow (by norm_num))
          (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hI_le
    exact hMj.ae_tendsto_limitProcess_of_eLpNorm_bdd one_le_two hbdd
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  refine ⟨WithLp.toLp 2 (fun j ↦ ℱ.limitProcess (fun n ω' ↦ S n ω' j) μ ω), ?_⟩
  exact (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr hω)

private lemma iSup_mem_Icc_le {n M : ℕ} {g : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ k ∈ Finset.Icc n M, g k ≤ B) : (⨆ k ∈ Finset.Icc n M, g k) ≤ B := by
  refine ciSup_le fun k ↦ ?_
  by_cases hk : k ∈ Finset.Icc n M
  · simpa [hk] using hg k hk
  · simpa [hk] using hB

private lemma iSup_mem_Icc_nonneg {n M : ℕ} {g : ℕ → ℝ}
    (hg : ∀ k ∈ Finset.Icc n M, 0 ≤ g k) : 0 ≤ ⨆ k ∈ Finset.Icc n M, g k :=
  Real.iSup_nonneg fun k ↦ Real.iSup_nonneg fun hk ↦ hg k hk

private lemma tendsto_blockSup_zero_of_tendsto {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {w : ℕ → ℝ} {d : ℕ → E} {S : ℕ → E} {M : ℕ → ℕ} {L : E}
    (hS_sub : ∀ {a b : ℕ}, a ≤ b → S b - S a = ∑ m ∈ Finset.Ico a b, w m • d m)
    (hS : Tendsto S atTop (𝓝 L)) :
    Tendsto (fun n ↦ ⨆ k ∈ Finset.Icc n (M n), ‖∑ m ∈ Finset.Icc n k, w m • d m‖)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hS ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hS (ε / 4) (by positivity)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (iSup_mem_Icc_nonneg fun _ _ ↦ norm_nonneg _)]
  refine (iSup_mem_Icc_le (by positivity : 0 ≤ ε / 2) fun k hk ↦ ?_).trans_lt (half_lt_self hε)
  have hnk : n ≤ k := (Finset.mem_Icc.mp hk).1
  have hsum_eq : ∑ m ∈ Finset.Icc n k, w m • d m = S (k + 1) - S n := by
    have hIcc : Finset.Icc n k = Finset.Ico n (k + 1) := rfl
    rw [hIcc, ← hS_sub (show n ≤ k + 1 by omega)]
  rw [hsum_eq]
  have h1 := (hN₀ (k + 1) (by omega)).le
  have h2 := (hN₀ n hn).le
  rw [dist_eq_norm] at h1 h2
  calc ‖S (k + 1) - S n‖
      = ‖(S (k + 1) - L) - (S n - L)‖ := by congr 1; abel
    _ ≤ ‖S (k + 1) - L‖ + ‖S n - L‖ := norm_sub_le _ _
    _ ≤ ε / 4 + ε / 4 := add_le_add h1 h2
    _ = ε / 2 := by ring

/-! ### 4. Lemma B.10: Slow-Timescale Noise Convergence -/

/-- Weighted slow-timescale martingale noise sum
$S_n^{(2)} = \sum_{k < n} \alpha_k M_{k+1}^{(2)}$. -/
noncomputable def slowNoiseSum {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (α : ℕ → ℝ)
    (g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  weightedNoiseSum (fun k _ ↦ α k) (slowNoiseDiff μ ℱ g_tilde) n ω

/-- Definitional expansion of `slowNoiseSum`. -/
theorem slowNoiseSum_def {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (α : ℕ → ℝ)
    (g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) :
    slowNoiseSum μ ℱ α g_tilde n ω =
      weightedNoiseSum (fun k _ ↦ α k) (slowNoiseDiff μ ℱ g_tilde) n ω := by rfl

@[simp, grind =]
theorem slowNoiseSum_zero {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (α : ℕ → ℝ)
    (g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    slowNoiseSum μ ℱ α g_tilde 0 ω = 0 :=
  weightedNoiseSum_zero _ _ _

@[simp, grind =]
theorem slowNoiseSum_succ {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (α : ℕ → ℝ)
    (g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) :
    slowNoiseSum μ ℱ α g_tilde (n + 1) ω =
      slowNoiseSum μ ℱ α g_tilde n ω + α n • slowNoiseDiff μ ℱ g_tilde n ω :=
  weightedNoiseSum_succ _ _ _ _

/-- Increment identity for `slowNoiseSum`. -/
theorem slowNoiseSum_sub_of_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (α : ℕ → ℝ)
    (g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {m n : ℕ} (hmn : m ≤ n) (ω : Ω) :
    slowNoiseSum μ ℱ α g_tilde n ω - slowNoiseSum μ ℱ α g_tilde m ω =
      ∑ k ∈ Finset.Ico m n, α k • slowNoiseDiff μ ℱ g_tilde k ω :=
  weightedNoiseSum_sub_of_le _ _ hmn _

/-- Almost sure convergence of the slow-timescale weighted martingale noise partial sums
$S_n^{(2)} = \sum_{k < n} \alpha_k M_{k+1}^{(2)}$ whenever $\sum_k \alpha_k^2 < \infty$. -/
theorem ae_tendsto_slowNoiseSum {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
    {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {α β lam : ℕ → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {τ_w : ℕ → Ω → Fin N → ℕ} {g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)} {K1 K2 K3 K4 K4_lam K5 : ℝ}
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5) (hα_sq : Summable (fun n ↦ α n ^ 2)) :
    ∀ᵐ ω ∂μ, ∃ L_slow : EuclideanSpace ℝ (Fin d),
      Tendsto (fun n ↦ slowNoiseSum μ ℱ α g_tilde n ω) atTop (𝓝 L_slow) := by
  have hd := isMartingaleDifference_slowNoiseDiff hp
  have hw : StronglyAdapted ℱ (fun k (_ : Ω) ↦ α k) := fun _ ↦ stronglyMeasurable_const
  have hw_L2 : ∀ k, MemLp (fun ω ↦ α k • slowNoiseDiff μ ℱ g_tilde k ω) 2 μ := fun k ↦
    (memLp_slowNoiseDiff hp k).const_smul (α k)
  have hMart : Martingale (slowNoiseSum μ ℱ α g_tilde) ℱ μ := by
    change Martingale (weightedNoiseSum (fun k (_ : Ω) ↦ α k) (slowNoiseDiff μ ℱ g_tilde)) ℱ μ
    exact hd.martingale_weightedNoiseSum hw fun k ↦ (hw_L2 k).integrable one_le_two
  have hS_L2 : ∀ n, MemLp (slowNoiseSum μ ℱ α g_tilde n) 2 μ := fun n ↦ by
    change MemLp (weightedNoiseSum (fun k (_ : Ω) ↦ α k) (slowNoiseDiff μ ℱ g_tilde) n) 2 μ
    exact memLp_weightedNoiseSum hw_L2 n
  have hB_nn : 0 ≤ μ.real Set.univ * (4 * K5 ^ 2) * ∑' k, α k ^ 2 := by
    have htsum : 0 ≤ ∑' k, α k ^ 2 := tsum_nonneg fun k ↦ sq_nonneg (α k)
    positivity
  refine ae_tendsto_of_euclidean_martingale_sq_bdd hMart hS_L2 hB_nn fun n ↦ ?_
  simp_rw [slowNoiseSum_def]
  rw [hd.integral_norm_weightedNoiseSum_sq_eq hw hw_L2 n]
  have hterm : ∀ k, ∫ ω, α k ^ 2 * ‖slowNoiseDiff μ ℱ g_tilde k ω‖ ^ 2 ∂μ ≤
      μ.real Set.univ * (4 * K5 ^ 2) * α k ^ 2 := fun k ↦ by
    have hint : Integrable (fun ω ↦ α k ^ 2 * ‖slowNoiseDiff μ ℱ g_tilde k ω‖ ^ 2) μ :=
      ((memLp_slowNoiseDiff hp k).integrable_norm_pow (by norm_num)).const_mul (α k ^ 2)
    have hae : ∀ᵐ ω ∂μ, α k ^ 2 * ‖slowNoiseDiff μ ℱ g_tilde k ω‖ ^ 2 ≤
        α k ^ 2 * (4 * K5 ^ 2) := by
      filter_upwards [ae_norm_condExp_slow_le hp k] with ω hω
      have hdiff : ‖slowNoiseDiff μ ℱ g_tilde k ω‖ ≤ 2 * K5 :=
        (norm_sub_le _ _).trans (by linarith [hp.norm_g_tilde_le k ω])
      have hsq : ‖slowNoiseDiff μ ℱ g_tilde k ω‖ ^ 2 ≤ 4 * K5 ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hdiff 2; linarith
      exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    calc ∫ ω, α k ^ 2 * ‖slowNoiseDiff μ ℱ g_tilde k ω‖ ^ 2 ∂μ
        ≤ ∫ _, α k ^ 2 * (4 * K5 ^ 2) ∂μ := integral_mono_ae hint (integrable_const _) hae
      _ = μ.real Set.univ * (4 * K5 ^ 2) * α k ^ 2 := by
          rw [integral_const, smul_eq_mul]; ring
  calc ∑ k ∈ Finset.range n, ∫ ω, α k ^ 2 * ‖slowNoiseDiff μ ℱ g_tilde k ω‖ ^ 2 ∂μ
      ≤ ∑ k ∈ Finset.range n, μ.real Set.univ * (4 * K5 ^ 2) * α k ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = μ.real Set.univ * (4 * K5 ^ 2) * ∑ k ∈ Finset.range n, α k ^ 2 := by rw [Finset.mul_sum]
    _ ≤ μ.real Set.univ * (4 * K5 ^ 2) * ∑' k, α k ^ 2 :=
        mul_le_mul_of_nonneg_left (hα_sq.sum_le_tsum (Finset.range n) fun _ _ ↦ sq_nonneg _)
          (by positivity)

/-- **Lemma B.10** (`\label{LemmaNoiseSlow}`, lines 4937–4959): for any $T > 0$,
$\sup_{n \le k \le \tau^2(n, T)} \|\sum_{m=n}^k \alpha_m M_{m+1}^{(2)}\| \to 0$ almost surely. -/
theorem ae_tendsto_blockSup_slowNoiseSum {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
    {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {α β lam : ℕ → ℝ}
    (hα_pos : ∀ n, 0 < α n) (hα_div : ¬ Summable α) (hα_sq : Summable (fun n ↦ α n ^ 2))
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {τ_w : ℕ → Ω → Fin N → ℕ} {g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)} {K1 K2 K3 K4 K4_lam K5 : ℝ}
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5) {T : ℝ} (_hT : 0 < T) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦
      ⨆ k ∈ Finset.Icc n (stoppingBlockEnd α hα_pos hα_div n T),
        ‖∑ m ∈ Finset.Icc n k, α m • slowNoiseDiff μ ℱ g_tilde m ω‖) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_slowNoiseSum hp hα_sq] with ω ⟨L_slow, hL⟩
  exact tendsto_blockSup_zero_of_tendsto (M := fun n ↦ stoppingBlockEnd α hα_pos hα_div n T)
    (fun h ↦ slowNoiseSum_sub_of_le μ ℱ α g_tilde h ω) hL

/-! ### 5. Lemma B.9: Fast-Timescale Noise Convergence -/

/-- Weighted fast-timescale martingale noise sum for honest worker $w \in \mathcal{A}^c$:
$S_n^{(1,w)} = \sum_{k < n} \beta_k M_{k+1}^{(1,w)}$. -/
noncomputable def fastNoiseSum {Ω : Type*} [mΩ : MeasurableSpace Ω] {N m : ℕ}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (β : ℕ → ℝ)
    (h_tilde : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)) (w : Fin N) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin m) :=
  weightedNoiseSum (fun k _ ↦ β k) (fastNoiseDiff μ ℱ h_tilde w) n ω

/-- Definitional expansion of `fastNoiseSum`. -/
theorem fastNoiseSum_def {Ω : Type*} [mΩ : MeasurableSpace Ω] {N m : ℕ}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (β : ℕ → ℝ)
    (h_tilde : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)) (w : Fin N) (n : ℕ) (ω : Ω) :
    fastNoiseSum μ ℱ β h_tilde w n ω =
      weightedNoiseSum (fun k _ ↦ β k) (fastNoiseDiff μ ℱ h_tilde w) n ω := by rfl

@[simp, grind =]
theorem fastNoiseSum_zero {Ω : Type*} [mΩ : MeasurableSpace Ω] {N m : ℕ}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (β : ℕ → ℝ)
    (h_tilde : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)) (w : Fin N) (ω : Ω) :
    fastNoiseSum μ ℱ β h_tilde w 0 ω = 0 :=
  weightedNoiseSum_zero _ _ _

@[simp, grind =]
theorem fastNoiseSum_succ {Ω : Type*} [mΩ : MeasurableSpace Ω] {N m : ℕ}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (β : ℕ → ℝ)
    (h_tilde : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)) (w : Fin N) (n : ℕ) (ω : Ω) :
    fastNoiseSum μ ℱ β h_tilde w (n + 1) ω =
      fastNoiseSum μ ℱ β h_tilde w n ω + β n • fastNoiseDiff μ ℱ h_tilde w n ω :=
  weightedNoiseSum_succ _ _ _ _

/-- Increment identity for `fastNoiseSum`. -/
theorem fastNoiseSum_sub_of_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {N m : ℕ}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (β : ℕ → ℝ)
    (h_tilde : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)) (w : Fin N)
    {k n : ℕ} (hkn : k ≤ n) (ω : Ω) :
    fastNoiseSum μ ℱ β h_tilde w n ω - fastNoiseSum μ ℱ β h_tilde w k ω =
      ∑ j ∈ Finset.Ico k n, β j • fastNoiseDiff μ ℱ h_tilde w j ω :=
  weightedNoiseSum_sub_of_le _ _ hkn _

private lemma summable_sq_of_nonneg {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n) (ha : Summable a) :
    Summable (fun n ↦ a n ^ 2) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ha.tendsto_atTop_zero (Iic_mem_nhds one_pos))
  rw [← summable_nat_add_iff N₀]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
    ((summable_nat_add_iff N₀).mpr ha)
  have hle1 : a (k + N₀) ≤ 1 := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
  calc a (k + N₀) ^ 2 = a (k + N₀) * a (k + N₀) := sq _
    _ ≤ 1 * a (k + N₀) := mul_le_mul_of_nonneg_right hle1 (ha_nn _)
    _ = a (k + N₀) := one_mul _

private lemma ae_tendsto_localized_fastNoiseSum {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L) {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)}
    {α β lam : ℕ → ℝ} (hstep : IsStepSizeSchedule α β)
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {τ_w : ℕ → Ω → Fin N → ℕ} {g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)} {K1 K2 K3 K4 K4_lam K5 : ℝ}
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    (hbias_sum : Summable (fun n ↦ K1 * β n * |lam n|))
    (hvar_sum : Summable (fun n ↦ K3 * (β n ^ 2 / lam n ^ 2)))
    (htaylor_sum : Summable (fun n ↦ K4_lam * (β n ^ 2 * lam n ^ 2)))
    (hx₀ : MemLp (x 0) 2 μ) {w : Fin N} (hw : w ∈ A_advᶜ)
    (hy₀ : MemLp (fun ω ↦ y 0 ω w) 2 μ) (R : ℕ) :
    ∀ᵐ ω ∂μ, ∃ L_R : EuclideanSpace ℝ (Fin m), Tendsto (fun n ↦ weightedNoiseSum
      (fun k ω' ↦ ({ω'' | ∀ j ≤ k, ‖delayedResidual A gradf x y τ_w j ω'' w‖ ≤ (R : ℝ)}).indicator
        (fun _ ↦ β k) ω')
      (fastNoiseDiff μ ℱ h_tilde w) n ω) atTop (𝓝 L_R) := by
  let eDel : ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun j ω ↦ delayedResidual A gradf x y τ_w j ω w
  let E_loc : ℕ → Set Ω := fun k ↦ {ω | ∀ j ≤ k, ‖eDel j ω‖ ≤ (R : ℝ)}
  let locW : ℕ → Ω → ℝ := fun k ω ↦ (E_loc k).indicator (fun _ ↦ β k) ω
  have hE_meas : ∀ k, MeasurableSet[ℱ k] (E_loc k) := fun k ↦ by
    have heq : E_loc k = ⋂ j ∈ Finset.range (k + 1), {ω | ‖eDel j ω‖ ≤ (R : ℝ)} := by
      ext ω; simp [E_loc]
    rw [heq]
    refine Finset.measurableSet_biInter _ fun j hj ↦ ?_
    have hmj : StronglyMeasurable[ℱ k] (eDel j) :=
      (hp.stronglyMeasurable_delayedResidual hf j w).mono
        (ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    exact hmj.norm.measurable measurableSet_Iic
  have hlocW_adp : StronglyAdapted ℱ locW := fun k ↦
    StronglyMeasurable.indicator stronglyMeasurable_const (hE_meas k)
  have hd := isMartingaleDifference_fastNoiseDiff hp hw
  have hd_L2 : ∀ k, MemLp (fastNoiseDiff μ ℱ h_tilde w k) 2 μ := fun k ↦
    memLp_fastNoiseDiff hp hf hx₀ hw hy₀ k
  have hlocW_L2 : ∀ k, MemLp (fun ω ↦ locW k ω • fastNoiseDiff μ ℱ h_tilde w k ω) 2 μ := by
    intro k
    have hβ : MemLp (fun ω ↦ β k • fastNoiseDiff μ ℱ h_tilde w k ω) 2 μ :=
      (hd_L2 k).const_smul (β k)
    refine hβ.mono ((((hlocW_adp k).mono (ℱ.le k)).smul
        ((hd.stronglyMeasurable_succ k).mono (ℱ.le (k + 1)))).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    by_cases hω : ω ∈ E_loc k <;> simp [locW, hω]
  have hMart : Martingale (weightedNoiseSum locW (fastNoiseDiff μ ℱ h_tilde w)) ℱ μ :=
    hd.martingale_weightedNoiseSum hlocW_adp fun k ↦ (hlocW_L2 k).integrable one_le_two
  let c : ℕ → ℝ := fun k ↦ 2 * μ.real Set.univ *
    ((K2 + 2) * (R : ℝ) ^ 2 * β k ^ 2 + K4 * β k ^ 2 + K3 * (β k ^ 2 / lam k ^ 2) +
      K4_lam * (β k ^ 2 * lam k ^ 2) + 2 * (K1 * β k * |lam k|) ^ 2)
  have hc_nn : ∀ k, 0 ≤ c k := fun k ↦ by
    have h1 := hp.K1_nonneg; have h2 := hp.K2_nonneg; have h3 := hp.K3_nonneg
    have h4 := hp.K4_nonneg; have h5 := hp.K4_lam_nonneg
    dsimp only [c]; positivity
  have hc_sum : Summable c := by
    have hb_sq : Summable (fun k ↦ (K1 * β k * |lam k|) ^ 2) := summable_sq_of_nonneg
      (fun k ↦ mul_nonneg (mul_nonneg hp.K1_nonneg (hstep.β_pos k).le) (abs_nonneg _)) hbias_sum
    exact (((((hstep.summable_β_sq.mul_left ((K2 + 2) * (R : ℝ) ^ 2)).add
      (hstep.summable_β_sq.mul_left K4)).add hvar_sum).add htaylor_sum).add
      (hb_sq.mul_left 2)).mul_left (2 * μ.real Set.univ)
  have hB_nn : 0 ≤ ∑' k, c k := tsum_nonneg hc_nn
  refine ae_tendsto_of_euclidean_martingale_sq_bdd hMart (memLp_weightedNoiseSum hlocW_L2)
    hB_nn fun n ↦ ?_
  rw [hd.integral_norm_weightedNoiseSum_sq_eq hlocW_adp hlocW_L2 n]
  have hterm : ∀ k, ∫ ω, locW k ω ^ 2 * ‖fastNoiseDiff μ ℱ h_tilde w k ω‖ ^ 2 ∂μ ≤ c k := by
    intro k
    have hpt_ind : (fun ω ↦ locW k ω ^ 2 * ‖fastNoiseDiff μ ℱ h_tilde w k ω‖ ^ 2) =
        (E_loc k).indicator (fun ω ↦ β k ^ 2 * ‖fastNoiseDiff μ ℱ h_tilde w k ω‖ ^ 2) := by
      ext ω; by_cases hω : ω ∈ E_loc k <;> simp [locW, hω]
    have h_int_h : Integrable (fun ω ↦ ‖h_tilde k ω w‖ ^ 2) μ :=
      (hp.memLp_h_tilde k w hw).integrable_norm_pow (by norm_num)
    have h_int_ce : Integrable (fun ω ↦ ‖μ[fun ω' ↦ h_tilde k ω' w | ℱ k] ω‖ ^ 2) μ := by
      have hB_L2 : MemLp (fun ω ↦ B_bias k ω w) 2 μ :=
        MemLp.of_bound ((hp.adapted_B_bias w hw k).mono (ℱ.le k)).aestronglyMeasurable
          (K1 * lam k) (ae_of_all _ fun ω ↦ hp.norm_B_bias_le k w hw ω)
      exact (((hp.memLp_delayedResidual hf hx₀ hw hy₀ k).add hB_L2).ae_eq
        (hp.condExp_h_tilde k w hw).symm).integrable_norm_pow (by norm_num)
    have h_ce_bd : ∫ ω in E_loc k, ‖h_tilde k ω w‖ ^ 2 ∂μ ≤ μ.real Set.univ *
        (K2 * (R : ℝ) ^ 2 + K3 / lam k ^ 2 + K4 + K4_lam * lam k ^ 2) := by
      rw [← setIntegral_condExp (ℱ.le k) h_int_h (hE_meas k)]
      have hint_ce : Integrable (μ[fun ω' ↦ ‖h_tilde k ω' w‖ ^ 2 | ℱ k]) μ := integrable_condExp
      have hae_E : ∀ᵐ ω ∂(μ.restrict (E_loc k)),
          μ[fun ω' ↦ ‖h_tilde k ω' w‖ ^ 2 | ℱ k] ω ≤
            K2 * (R : ℝ) ^ 2 + K3 / lam k ^ 2 + K4 + K4_lam * lam k ^ 2 := by
        filter_upwards [ae_restrict_of_ae (hp.condExp_norm_sq_h_tilde_le k w hw),
          ae_restrict_mem (ℱ.le k (E_loc k) (hE_meas k))] with ω hce hω
        have hmul : K2 * ‖eDel k ω‖ ^ 2 ≤ K2 * (R : ℝ) ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hω k le_rfl) 2) hp.K2_nonneg
        simp only [eDel, delayedResidual_apply] at hmul
        linarith
      calc ∫ ω in E_loc k, μ[fun ω' ↦ ‖h_tilde k ω' w‖ ^ 2 | ℱ k] ω ∂μ
          ≤ ∫ _ in E_loc k,
              K2 * (R : ℝ) ^ 2 + K3 / lam k ^ 2 + K4 + K4_lam * lam k ^ 2 ∂μ :=
            integral_mono_ae hint_ce.integrableOn (integrable_const _) hae_E
        _ = μ.real (E_loc k) *
              (K2 * (R : ℝ) ^ 2 + K3 / lam k ^ 2 + K4 + K4_lam * lam k ^ 2) := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ μ.real Set.univ *
              (K2 * (R : ℝ) ^ 2 + K3 / lam k ^ 2 + K4 + K4_lam * lam k ^ 2) := by
            refine mul_le_mul_of_nonneg_right (measureReal_mono (Set.subset_univ _)) ?_
            have h2 := hp.K2_nonneg; have h3 := hp.K3_nonneg; have h4 := hp.K4_nonneg
            have h5 := hp.K4_lam_nonneg; positivity
    have h_ce_mean_bd : ∫ ω in E_loc k, ‖μ[fun ω' ↦ h_tilde k ω' w | ℱ k] ω‖ ^ 2 ∂μ ≤
        μ.real Set.univ * (2 * (R : ℝ) ^ 2 + 2 * (K1 * |lam k|) ^ 2) := by
      have hae_m : ∀ᵐ ω ∂(μ.restrict (E_loc k)),
          ‖μ[fun ω' ↦ h_tilde k ω' w | ℱ k] ω‖ ^ 2 ≤
            2 * (R : ℝ) ^ 2 + 2 * (K1 * |lam k|) ^ 2 := by
        filter_upwards [ae_restrict_of_ae (hp.condExp_h_tilde k w hw),
          ae_restrict_mem (ℱ.le k (E_loc k) (hE_meas k))] with ω hce hω
        have hBk : ‖B_bias k ω w‖ ≤ K1 * |lam k| := (hp.norm_B_bias_le k w hw ω).trans
          (mul_le_mul_of_nonneg_left (le_abs_self _) hp.K1_nonneg)
        have hnorm : ‖μ[fun ω' ↦ h_tilde k ω' w | ℱ k] ω‖ ≤ (R : ℝ) + K1 * |lam k| := by
          rw [hce]; exact (norm_add_le _ _).trans (add_le_add (hω k le_rfl) hBk)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        nlinarith [sq_nonneg ((R : ℝ) - K1 * |lam k|)]
      calc ∫ ω in E_loc k, ‖μ[fun ω' ↦ h_tilde k ω' w | ℱ k] ω‖ ^ 2 ∂μ
          ≤ ∫ _ in E_loc k, 2 * (R : ℝ) ^ 2 + 2 * (K1 * |lam k|) ^ 2 ∂μ :=
            integral_mono_ae h_int_ce.integrableOn (integrable_const _) hae_m
        _ = μ.real (E_loc k) * (2 * (R : ℝ) ^ 2 + 2 * (K1 * |lam k|) ^ 2) := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ μ.real Set.univ * (2 * (R : ℝ) ^ 2 + 2 * (K1 * |lam k|) ^ 2) :=
            mul_le_mul_of_nonneg_right (measureReal_mono (Set.subset_univ _)) (by positivity)
    have h_diff_sq : ∀ ω, ‖fastNoiseDiff μ ℱ h_tilde w k ω‖ ^ 2 ≤
        2 * ‖h_tilde k ω w‖ ^ 2 + 2 * ‖μ[fun ω' ↦ h_tilde k ω' w | ℱ k] ω‖ ^ 2 := fun ω ↦ by
      rw [fastNoiseDiff_apply]
      have h2 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_sub_le (h_tilde k ω w) (μ[fun ω' ↦ h_tilde k ω' w | ℱ k] ω)) 2
      nlinarith [sq_nonneg (‖h_tilde k ω w‖ - ‖μ[fun ω' ↦ h_tilde k ω' w | ℱ k] ω‖)]
    have h_sum_int : Integrable (fun ω ↦
        2 * ‖h_tilde k ω w‖ ^ 2 + 2 * ‖μ[fun ω' ↦ h_tilde k ω' w | ℱ k] ω‖ ^ 2) μ :=
      (h_int_h.const_mul 2).add (h_int_ce.const_mul 2)
    calc ∫ ω, locW k ω ^ 2 * ‖fastNoiseDiff μ ℱ h_tilde w k ω‖ ^ 2 ∂μ
        = ∫ ω in E_loc k, β k ^ 2 * ‖fastNoiseDiff μ ℱ h_tilde w k ω‖ ^ 2 ∂μ := by
          rw [hpt_ind, integral_indicator (ℱ.le k (E_loc k) (hE_meas k))]
      _ = β k ^ 2 * ∫ ω in E_loc k, ‖fastNoiseDiff μ ℱ h_tilde w k ω‖ ^ 2 ∂μ :=
          integral_const_mul _ _
      _ ≤ β k ^ 2 * ∫ ω in E_loc k,
            2 * ‖h_tilde k ω w‖ ^ 2 + 2 * ‖μ[fun ω' ↦ h_tilde k ω' w | ℱ k] ω‖ ^ 2 ∂μ :=
          mul_le_mul_of_nonneg_left (integral_mono_ae
            ((hd_L2 k).integrable_norm_pow (by norm_num)).integrableOn
            h_sum_int.integrableOn (ae_of_all _ h_diff_sq)) (sq_nonneg _)
      _ = β k ^ 2 * (2 * ∫ ω in E_loc k, ‖h_tilde k ω w‖ ^ 2 ∂μ +
            2 * ∫ ω in E_loc k, ‖μ[fun ω' ↦ h_tilde k ω' w | ℱ k] ω‖ ^ 2 ∂μ) := by
          rw [integral_add (h_int_h.const_mul 2).integrableOn
            (h_int_ce.const_mul 2).integrableOn, integral_const_mul, integral_const_mul]
      _ ≤ β k ^ 2 * (2 * (μ.real Set.univ *
            (K2 * (R : ℝ) ^ 2 + K3 / lam k ^ 2 + K4 + K4_lam * lam k ^ 2)) +
            2 * (μ.real Set.univ * (2 * (R : ℝ) ^ 2 + 2 * (K1 * |lam k|) ^ 2))) := by gcongr
      _ = c k := by dsimp only [c]; ring
  calc ∑ k ∈ Finset.range n, ∫ ω, locW k ω ^ 2 * ‖fastNoiseDiff μ ℱ h_tilde w k ω‖ ^ 2 ∂μ
      ≤ ∑ k ∈ Finset.range n, c k := Finset.sum_le_sum fun k _ ↦ hterm k
    _ ≤ ∑' k, c k := hc_sum.sum_le_tsum (Finset.range n) fun k _ ↦ hc_nn k

/-- Almost sure convergence of the fast-timescale weighted martingale noise partial sums
$S_n^{(1, w)} = \sum_{k < n} \beta_k M_{k+1}^{(1, w)}$ for any honest worker
$w \in \mathcal{A}^c$. -/
theorem ae_tendsto_fastNoiseSum {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)}
    (hrob : SatisfiesDirectionalRobustness A A_adv)
    {α β lam : ℕ → ℝ} (hstep : IsStepSizeSchedule α β)
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {τ_w : ℕ → Ω → Fin N → ℕ} {τ : Ω → ℕ} (hτ : IsL2DominatedStaleness μ τ_w τ)
    {g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)} {K1 K2 K3 K4 K4_lam K5 : ℝ}
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    (hbias_sum : Summable (fun n ↦ K1 * β n * |lam n|))
    (hvar_sum : Summable (fun n ↦ K3 * (β n ^ 2 / lam n ^ 2)))
    (htaylor_sum : Summable (fun n ↦ K4_lam * (β n ^ 2 * lam n ^ 2)))
    (hx₀ : MemLp (x 0) 2 μ) {w : Fin N} (hw : w ∈ A_advᶜ)
    (hy₀ : ∀ u ∈ A_advᶜ, MemLp (fun ω ↦ y 0 ω u) 2 μ) :
    ∀ᵐ ω ∂μ, ∃ L_fast : EuclideanSpace ℝ (Fin m),
      Tendsto (fun n ↦ fastNoiseSum μ ℱ β h_tilde w n ω) atTop (𝓝 L_fast) := by
  have hloc := ae_tendsto_localized_fastNoiseSum hf hstep hp hbias_sum hvar_sum htaylor_sum
    hx₀ hw (hy₀ w hw)
  have hbdd := ae_bddAbove_iterates hf hrob hstep hτ hp hbias_sum hvar_sum htaylor_sum hx₀ hy₀
  let A_bar : ℝ := canonicalDictBound A
  have hA : IsDictionaryBound A A_bar := isDictionaryBound_canonicalDictBound A
  filter_upwards [ae_all_iff.mpr hloc, hbdd.2.1, hbdd.2.2 w hw] with ω hR ⟨Rx, hRx⟩ ⟨Ry, hRy⟩
  have heDel_bdd : ∀ j, ‖delayedResidual A gradf x y τ_w j ω w‖ ≤
      A_bar * (‖gradf 0‖ + L * max 0 Rx) + max 0 Ry := fun j ↦ by
    have hxj : ‖x (j - τ_w j ω w) ω‖ ≤ max 0 Rx :=
      (hRx (Set.mem_range_self _)).trans (le_max_right 0 Rx)
    have hgrad : ‖gradf (x (j - τ_w j ω w) ω)‖ ≤ ‖gradf 0‖ + L * max 0 Rx := by
      have h1 : ‖gradf (x (j - τ_w j ω w) ω)‖ ≤
          ‖gradf 0‖ + ‖gradf (x (j - τ_w j ω w) ω) - gradf 0‖ := by
        simpa only [add_sub_cancel] using
          norm_add_le (gradf 0) (gradf (x (j - τ_w j ω w) ω) - gradf 0)
      have h2 : ‖gradf (x (j - τ_w j ω w) ω) - gradf 0‖ ≤ L * ‖x (j - τ_w j ω w) ω‖ := by
        simpa only [sub_zero] using hf.lipschitz_grad _ 0
      have h3 : L * ‖x (j - τ_w j ω w) ω‖ ≤ L * max 0 Rx :=
        mul_le_mul_of_nonneg_left hxj hf.L_pos.le
      linarith
    have hdt : ‖dictTranspose A w (gradf (x (j - τ_w j ω w) ω))‖ ≤
        A_bar * (‖gradf 0‖ + L * max 0 Rx) :=
      (hA.norm_dictTranspose_le w _).trans (mul_le_mul_of_nonneg_left hgrad hA.pos.le)
    have hyj : ‖y j ω w‖ ≤ max 0 Ry := (hRy (Set.mem_range_self j)).trans (le_max_right 0 Ry)
    exact (norm_sub_le _ _).trans (add_le_add hdt hyj)
  obtain ⟨R, hR_ge⟩ := exists_nat_ge (A_bar * (‖gradf 0‖ + L * max 0 Rx) + max 0 Ry)
  obtain ⟨L_R, hL_R⟩ := hR R
  refine ⟨L_R, hL_R.congr fun n ↦ ?_⟩
  simp only [fastNoiseSum_def, weightedNoiseSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : ω ∈ {ω' | ∀ j ≤ k, ‖delayedResidual A gradf x y τ_w j ω' w‖ ≤ (R : ℝ)} :=
    fun j _ ↦ (heDel_bdd j).trans hR_ge
  rw [Set.indicator_of_mem hk]

/-- **Lemma B.9** (`\label{Corolloary assumption on noise}`, lines 4852–4935): for any honest
worker $w \in \mathcal{A}^c$ and any $T > 0$,
$\sup_{n \le k \le \tau^1(n, T)} \|\sum_{m=n}^k \beta_m M_{m+1}^{(1, w)}\| \to 0$ almost surely.
-/
theorem ae_tendsto_blockSup_fastNoiseSum {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)}
    (hrob : SatisfiesDirectionalRobustness A A_adv)
    {α β lam : ℕ → ℝ} (hstep : IsStepSizeSchedule α β)
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {τ_w : ℕ → Ω → Fin N → ℕ} {τ : Ω → ℕ} (hτ : IsL2DominatedStaleness μ τ_w τ)
    {g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)} {K1 K2 K3 K4 K4_lam K5 : ℝ}
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    (hbias_sum : Summable (fun n ↦ K1 * β n * |lam n|))
    (hvar_sum : Summable (fun n ↦ K3 * (β n ^ 2 / lam n ^ 2)))
    (htaylor_sum : Summable (fun n ↦ K4_lam * (β n ^ 2 * lam n ^ 2)))
    (hx₀ : MemLp (x 0) 2 μ) {w : Fin N} (hw : w ∈ A_advᶜ)
    (hy₀ : ∀ u ∈ A_advᶜ, MemLp (fun ω ↦ y 0 ω u) 2 μ) {T : ℝ} (_hT : 0 < T) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦
      ⨆ k ∈ Finset.Icc n (stoppingBlockEnd β hstep.β_pos hstep.not_summable_β n T),
        ‖∑ j ∈ Finset.Icc n k, β j • fastNoiseDiff μ ℱ h_tilde w j ω‖) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_fastNoiseSum hf hrob hstep hτ hp hbias_sum hvar_sum htaylor_sum hx₀
    hw hy₀] with ω ⟨L_fast, hL⟩
  exact tendsto_blockSup_zero_of_tendsto
    (M := fun n ↦ stoppingBlockEnd β hstep.β_pos hstep.not_summable_β n T)
    (fun h ↦ fastNoiseSum_sub_of_le μ ℱ β h_tilde w h ω) hL

/-! ### 6. Theorem 2.1: Almost Sure Stationarity Convergence -/

/-- Under $L$-smoothness and nonemptiness of `stationarySet gradf`, convergence
`Metric.infDist (x n) (stationarySet gradf) → 0` implies `gradf (x n) → 0`. -/
theorem tendsto_gradf_zero_of_tendsto_infDist_stationarySet {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L) {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hinf : Tendsto (fun n ↦ Metric.infDist (x n) (stationarySet gradf)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ gradf (x n)) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hbd : ∀ n, ‖gradf (x n)‖ ≤ L * Metric.infDist (x n) (stationarySet gradf) := fun n ↦ by
    have hdiv : ‖gradf (x n)‖ / L ≤ Metric.infDist (x n) (stationarySet gradf) := by
      refine (Metric.le_infDist hf.stationarySet_nonempty).mpr fun z hz ↦ ?_
      rw [div_le_iff₀ hf.L_pos, mul_comm, dist_eq_norm]
      have hz0 : gradf z = 0 := hz
      simpa only [hz0, sub_zero] using hf.lipschitz_grad (x n) z
    calc ‖gradf (x n)‖ = L * (‖gradf (x n)‖ / L) := (mul_div_cancel₀ _ hf.L_pos.ne').symm
      _ ≤ L * Metric.infDist (x n) (stationarySet gradf) :=
          mul_le_mul_of_nonneg_left hdiv hf.L_pos.le
  have hmul : Tendsto (fun n ↦ L * Metric.infDist (x n) (stationarySet gradf)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hinf.const_mul L
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
    (fun _ ↦ norm_nonneg _) hbd

/-- **Master Theorem 2.1** (`\label{thm:almost.sure.conv}`, lines 737–743): for any unified
`IsTwoTimescaleDriftProcess` satisfying `IsSmoothCoerciveObjective`,
`SatisfiesDirectionalRobustness`, `IsStepSizeSchedule α β`, `IsL2DominatedStaleness`, summable
fast-drift bias/variance bounds, and square-integrable initialization, the slow iterates converge
almost surely to `stationarySet gradf` and `gradf (x n ω) → 0` almost surely. -/
theorem ae_tendsto_infDist_stationarySet_master {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)}
    (hrob : SatisfiesDirectionalRobustness A A_adv)
    {α β lam : ℕ → ℝ} (hstep : IsStepSizeSchedule α β)
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {τ_w : ℕ → Ω → Fin N → ℕ} {τ : Ω → ℕ} (hτ : IsL2DominatedStaleness μ τ_w τ)
    {g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)} {K1 K2 K3 K4 K4_lam K5 : ℝ}
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    (hbias_sum : Summable (fun n ↦ K1 * β n * |lam n|))
    (hvar_sum : Summable (fun n ↦ K3 * (β n ^ 2 / lam n ^ 2)))
    (htaylor_sum : Summable (fun n ↦ K4_lam * (β n ^ 2 * lam n ^ 2)))
    (hx₀ : MemLp (x 0) 2 μ) (hy₀ : ∀ w ∈ A_advᶜ, MemLp (fun ω ↦ y 0 ω w) 2 μ) :
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ Metric.infDist (x n ω) (stationarySet gradf)) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ gradf (x n ω)) atTop (𝓝 0)) := by
  have hbdd := ae_bddAbove_iterates hf hrob hstep hτ hp hbias_sum hvar_sum htaylor_sum hx₀ hy₀
  have hobj := ae_tendsto_f_and_summable_gradf hf hrob hstep hτ hp
    hbias_sum hvar_sum htaylor_sum hx₀ hy₀
  have htrack_all : ∀ᵐ ω ∂μ, ∀ w ∈ A_advᶜ,
      Tendsto (fun n ↦ y n ω w - dictTranspose A w (gradf (x n ω))) atTop (𝓝 0) := by
    rw [eventually_all]; intro w
    by_cases hw : w ∈ A_advᶜ
    · filter_upwards [(ae_tracking_and_summable_master hf hstep hτ hp
        hbias_sum hvar_sum htaylor_sum hx₀ hw (hy₀ w hw)).1] with ω hω _
      simpa only [trackingError_def] using hω
    · exact ae_of_all _ fun _ h ↦ False.elim (hw h)
  have hslow := ae_tendsto_slowNoiseSum hp hstep.summable_α_sq
  have hce : ∀ᵐ ω ∂μ, ∀ n, μ[g_tilde n | ℱ n] ω =
      idealSlowDrift A A_adv gradf (x n ω) (y n ω) +
        biasSlowDrift A A_adv gradf (x n ω) (y n ω) :=
    ae_all_iff.mpr hp.condExp_g_tilde
  have hinf : ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ Metric.infDist (x n ω) (stationarySet gradf)) atTop (𝓝 0) := by
    filter_upwards [hbdd.2.1, hobj.1, htrack_all, hslow, hce] with
      ω hbdd_x hf_conv htrack ⟨L_slow, hL_slow⟩ hce_ω
    let r : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ L_slow - slowNoiseSum μ ℱ α g_tilde n ω
    let v : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ μ[g_tilde n | ℱ n] ω
    have hr_zero : Tendsto r atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := L_slow)).sub hL_slow
    have hstep_pert : ∀ n, x (n + 1) ω + r (n + 1) = (x n ω + r n) + α n • v n := fun n ↦ by
      dsimp only [r, v]
      rw [hp.step_x n ω, slowNoiseSum_succ, slowNoiseDiff_apply, smul_sub]; abel
    have hv_mem : ∀ n, v n ∈ slowInclusionMap A A_adv (x n ω) (y n ω) := fun n ↦ by
      dsimp only [v]; rw [hce_ω n]
      exact idealSlowDrift_add_biasSlowDrift_mem_slowInclusionMap A A_adv gradf (x n ω) (y n ω)
    exact tendsto_infDist_stationarySet_of_perturbed_twoTimescale hf hrob
      hstep.α_pos hstep.not_summable_α hstep.tendsto_α_zero hbdd_x hf_conv htrack hr_zero
      hstep_pert hv_mem
  exact ⟨hinf, hinf.mono fun _ h ↦ tendsto_gradf_zero_of_tendsto_infDist_stationarySet hf h⟩

/-- **First-order step-size specialization of Theorem 2.1**: under `K1 = K3 = K4_lam = 0` and
`IsStepSizeSchedule α β`, the iterates converge almost surely to `stationarySet gradf` and
`gradf (x n ω) → 0` almost surely. -/
theorem ae_tendsto_infDist_stationarySet_of_stepSize {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)}
    (hrob : SatisfiesDirectionalRobustness A A_adv)
    {α β lam : ℕ → ℝ} (hstep : IsStepSizeSchedule α β)
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {τ_w : ℕ → Ω → Fin N → ℕ} {τ : Ω → ℕ} (hτ : IsL2DominatedStaleness μ τ_w τ)
    {g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)} {K1 K2 K3 K4 K4_lam K5 : ℝ}
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    (hK1 : K1 = 0) (hK3 : K3 = 0) (hK4_lam : K4_lam = 0)
    (hx₀ : MemLp (x 0) 2 μ) (hy₀ : ∀ w ∈ A_advᶜ, MemLp (fun ω ↦ y 0 ω w) 2 μ) :
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ Metric.infDist (x n ω) (stationarySet gradf)) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ gradf (x n ω)) atTop (𝓝 0)) :=
  ae_tendsto_infDist_stationarySet_master hf hrob hstep hτ hp
    (by simp [hK1]) (by simp [hK3]) (by simp [hK4_lam]) hx₀ hy₀

/-- **Zeroth-order step-size specialization of Theorem 2.1**: under
`IsZerothOrderStepSizeSchedule α β lam`, the iterates converge almost surely to
`stationarySet gradf` and `gradf (x n ω) → 0` almost surely. -/
theorem ae_tendsto_infDist_stationarySet_of_zerothOrderStepSize {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}
    {d N m : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)}
    (hrob : SatisfiesDirectionalRobustness A A_adv)
    {α β lam : ℕ → ℝ} (hzo : IsZerothOrderStepSizeSchedule α β lam)
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {τ_w : ℕ → Ω → Fin N → ℕ} {τ : Ω → ℕ} (hτ : IsL2DominatedStaleness μ τ_w τ)
    {g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)} {K1 K2 K3 K4 K4_lam K5 : ℝ}
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    (hx₀ : MemLp (x 0) 2 μ) (hy₀ : ∀ w ∈ A_advᶜ, MemLp (fun ω ↦ y 0 ω w) 2 μ) :
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ Metric.infDist (x n ω) (stationarySet gradf)) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ gradf (x n ω)) atTop (𝓝 0)) := by
  have hbias : Summable (fun n ↦ K1 * β n * |lam n|) := by
    have heq : (fun n ↦ K1 * β n * |lam n|) = fun n ↦ K1 * (β n * lam n) := by
      ext n; rw [abs_of_pos (hzo.lam_pos n)]; ring
    exact heq ▸ hzo.summable_β_mul_lam.mul_left K1
  exact ae_tendsto_infDist_stationarySet_master hf hrob hzo.toIsStepSizeSchedule hτ hp
    hbias (hzo.summable_β_sq_div_lam_sq.mul_left K3)
    (hzo.summable_β_sq_mul_lam_sq.mul_left K4_lam) hx₀ hy₀

/-- **Theorem 2.1 (First-order Algorithm 1)**: an asynchronous
execution of Algorithm 1 (`farSignStepX` / `farSignStepY`) with uniform worker-direction arrivals,
first-order honest gradient estimates (`gradEst`), smooth coercive objective `f`, directional
robustness, $L^2$-dominated staleness, and two-timescale step sizes
`IsStepSizeSchedule α_alg β_alg` converges almost surely to `stationarySet gradf` and satisfies
`gradf (x n ω) → 0` almost surely. -/
theorem ae_tendsto_infDist_stationarySet_firstOrder {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ 𝒢 : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)}
    (hrob : SatisfiesDirectionalRobustness A A_adv)
    (hFG : ∀ n, ℱ n ≤ 𝒢 n) (hGF : ∀ n, 𝒢 n ≤ ℱ (n + 1))
    {α_alg β_alg : ℕ → ℝ} (hstep : IsStepSizeSchedule α_alg β_alg)
    {l : ℕ → Ω → Fin N} {i : ℕ → Ω → Fin m} (hunif : HasUniformArrival μ 𝒢 l i)
    (hl_meas : ∀ n, Measurable[ℱ (n + 1)] (l n)) (hi_meas : ∀ n, Measurable[ℱ (n + 1)] (i n))
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {τ_w : ℕ → Ω → Fin N → ℕ} {τ : Ω → ℕ} (hτ : IsL2DominatedStaleness μ τ_w τ)
    (gradEst : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin d))
    (Y_adv : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)) {σ : ℝ} (hσ : 0 < σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] (x 0))
    (hy₀_meas : ∀ w, StronglyMeasurable[ℱ 0] (fun ω ↦ y 0 ω w))
    (hx₀_L2 : MemLp (x 0) 2 μ) (hy₀_L2 : ∀ w ∈ A_advᶜ, MemLp (fun ω ↦ y 0 ω w) 2 μ)
    (hτ_adp : ∀ w, StronglyAdapted ℱ (fun n ω ↦ τ_w n ω w)) (hτ_le : ∀ n ω w, τ_w n ω w ≤ n)
    (hgradEst_meas : ∀ n, ∀ w ∈ A_advᶜ, StronglyMeasurable[𝒢 n] (fun ω ↦ gradEst n ω w))
    (hgradEst_L2 : ∀ n, ∀ w ∈ A_advᶜ, MemLp (fun ω ↦ gradEst n ω w) 2 μ)
    (hgradEst_mean : ∀ n, ∀ w ∈ A_advᶜ,
      μ[fun ω ↦ gradEst n ω w | ℱ n] =ᵐ[μ] fun ω ↦ gradf (x (n - τ_w n ω w) ω))
    (hgradEst_var : ∀ n, ∀ w ∈ A_advᶜ,
      μ[fun ω ↦ ‖gradEst n ω w - gradf (x (n - τ_w n ω w) ω)‖ ^ 2 | ℱ n] ≤ᵐ[μ]
        fun _ ↦ σ ^ 2)
    (hYadv_meas : ∀ n, ∀ w ∈ A_adv, StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ Y_adv n ω w))
    (hstepX : ∀ n ω, x (n + 1) ω =
      farSignStepX A {l n ω} (fun _ ↦ {i n ω}) (α_alg n) (x n ω) (y n ω))
    (hstepY : ∀ n ω w, y (n + 1) ω w =
      farSignStepY {l n ω} (fun _ ↦ {i n ω}) (β_alg n) (y n ω)
        (farSignFirstOrderResp A A_adv (gradEst n ω) (Y_adv n ω)) w) :
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ Metric.infDist (x n ω) (stationarySet gradf)) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ gradf (x n ω)) atTop (𝓝 0)) := by
  have hmN : 0 < (m : ℝ) * (N : ℝ) := by
    have := hunif.m_pos; have := hunif.N_pos; positivity
  exact ae_tendsto_infDist_stationarySet_of_stepSize hf hrob
    (isStepSizeSchedule_div_const hstep hmN) hτ
    (IsTwoTimescaleDriftProcess.ofFirstOrder hf (isDictionaryBound_canonicalDictBound A)
      A_adv hFG hGF α_alg β_alg (fun _ ↦ 1) l i hunif hl_meas hi_meas x y τ_w gradEst Y_adv
      hσ hx₀_meas hy₀_meas hx₀_L2 hy₀_L2 hτ_adp hτ_le hgradEst_meas hgradEst_L2 hgradEst_mean
      hgradEst_var hYadv_meas hstepX hstepY)
    rfl rfl rfl hx₀_L2 hy₀_L2

/-- **Theorem 2.1 (Zeroth-order Algorithm 1)**: an asynchronous
execution of Algorithm 1 (`farSignStepX` / `farSignStepY`) with uniform worker-direction arrivals,
two-point finite-difference oracle noise `(ζ₁, ζ₂)`, smooth coercive objective `f`, directional
robustness, $L^2$-dominated staleness, and zeroth-order schedule
`IsZerothOrderStepSizeSchedule α_alg β_alg lam` converges almost surely to `stationarySet gradf`
and satisfies `gradf (x n ω) → 0` almost surely. -/
theorem ae_tendsto_infDist_stationarySet_zerothOrder {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ 𝒢 : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)}
    (hrob : SatisfiesDirectionalRobustness A A_adv)
    (hFG : ∀ n, ℱ n ≤ 𝒢 n) (hGF : ∀ n, 𝒢 n ≤ ℱ (n + 1))
    {α_alg β_alg lam : ℕ → ℝ} (hzo : IsZerothOrderStepSizeSchedule α_alg β_alg lam)
    {l : ℕ → Ω → Fin N} {i : ℕ → Ω → Fin m} (hunif : HasUniformArrival μ 𝒢 l i)
    (hl_meas : ∀ n, Measurable[ℱ (n + 1)] (l n)) (hi_meas : ∀ n, Measurable[ℱ (n + 1)] (i n))
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {τ_w : ℕ → Ω → Fin N → ℕ} {τ : Ω → ℕ} (hτ : IsL2DominatedStaleness μ τ_w τ)
    (ζ₁ ζ₂ : ℕ → Ω → Fin N → Fin m → ℝ) (Y_adv : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m))
    {K : ℝ} (hK : 0 < K)
    (hx₀_meas : StronglyMeasurable[ℱ 0] (x 0))
    (hy₀_meas : ∀ w, StronglyMeasurable[ℱ 0] (fun ω ↦ y 0 ω w))
    (hx₀_L2 : MemLp (x 0) 2 μ) (hy₀_L2 : ∀ w ∈ A_advᶜ, MemLp (fun ω ↦ y 0 ω w) 2 μ)
    (hτ_adp : ∀ w, StronglyAdapted ℱ (fun n ω ↦ τ_w n ω w)) (hτ_le : ∀ n ω w, τ_w n ω w ≤ n)
    (hζ₁_meas : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, StronglyMeasurable[𝒢 n] (fun ω ↦ ζ₁ n ω w j))
    (hζ₂_meas : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, StronglyMeasurable[𝒢 n] (fun ω ↦ ζ₂ n ω w j))
    (hζ₁_L2 : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, MemLp (fun ω ↦ ζ₁ n ω w j) 2 μ)
    (hζ₂_L2 : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, MemLp (fun ω ↦ ζ₂ n ω w j) 2 μ)
    (hζ₁_mean : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, μ[fun ω ↦ ζ₁ n ω w j | ℱ n] =ᵐ[μ] 0)
    (hζ₂_mean : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, μ[fun ω ↦ ζ₂ n ω w j | ℱ n] =ᵐ[μ] 0)
    (hζ₁_var : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, μ[fun ω ↦ (ζ₁ n ω w j) ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ K)
    (hζ₂_var : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, μ[fun ω ↦ (ζ₂ n ω w j) ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ K)
    (hYadv_meas : ∀ n, ∀ w ∈ A_adv, StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ Y_adv n ω w))
    (hstepX : ∀ n ω, x (n + 1) ω =
      farSignStepX A {l n ω} (fun _ ↦ {i n ω}) (α_alg n) (x n ω) (y n ω))
    (hstepY : ∀ n ω w, y (n + 1) ω w =
      farSignStepY {l n ω} (fun _ ↦ {i n ω}) (β_alg n) (y n ω)
        (farSignZerothOrderResp f A A_adv (fun u ↦ x (n - τ_w n ω u) ω) (lam n)
          (ζ₁ n ω) (ζ₂ n ω) (Y_adv n ω)) w) :
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ Metric.infDist (x n ω) (stationarySet gradf)) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ gradf (x n ω)) atTop (𝓝 0)) := by
  have hmN : 0 < (m : ℝ) * (N : ℝ) := by
    have := hunif.m_pos; have := hunif.N_pos; positivity
  exact ae_tendsto_infDist_stationarySet_of_zerothOrderStepSize hf hrob
    (isZerothOrderStepSizeSchedule_div_const hzo hmN) hτ
    (IsTwoTimescaleDriftProcess.ofZerothOrder hf (isDictionaryBound_canonicalDictBound A)
      A_adv hFG hGF α_alg β_alg lam hzo.lam_pos l i hunif hl_meas hi_meas x y τ_w ζ₁ ζ₂ Y_adv
      hK hx₀_meas hy₀_meas hx₀_L2 hy₀_L2 hτ_adp hτ_le hζ₁_meas hζ₂_meas hζ₁_L2 hζ₂_L2
      hζ₁_mean hζ₂_mean hζ₁_var hζ₂_var hYadv_meas hstepX hstepY)
    hx₀_L2 hy₀_L2

/-- **Theorem 2.1 (Coupled zeroth-order Algorithm 1)**: when both
two-point evaluations share the same additive noise $\zeta$, the iterates converge almost surely to
`stationarySet gradf` and satisfy `gradf (x n ω) → 0` almost surely under
`IsZerothOrderStepSizeSchedule`. -/
theorem ae_tendsto_infDist_stationarySet_zerothOrderCoupled {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ 𝒢 : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)}
    (hrob : SatisfiesDirectionalRobustness A A_adv)
    (hFG : ∀ n, ℱ n ≤ 𝒢 n) (hGF : ∀ n, 𝒢 n ≤ ℱ (n + 1))
    {α_alg β_alg lam : ℕ → ℝ} (hzo : IsZerothOrderStepSizeSchedule α_alg β_alg lam)
    {l : ℕ → Ω → Fin N} {i : ℕ → Ω → Fin m} (hunif : HasUniformArrival μ 𝒢 l i)
    (hl_meas : ∀ n, Measurable[ℱ (n + 1)] (l n)) (hi_meas : ∀ n, Measurable[ℱ (n + 1)] (i n))
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {τ_w : ℕ → Ω → Fin N → ℕ} {τ : Ω → ℕ} (hτ : IsL2DominatedStaleness μ τ_w τ)
    (ζ : ℕ → Ω → Fin N → Fin m → ℝ) (Y_adv : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m))
    {K : ℝ} (hK : 0 < K)
    (hx₀_meas : StronglyMeasurable[ℱ 0] (x 0))
    (hy₀_meas : ∀ w, StronglyMeasurable[ℱ 0] (fun ω ↦ y 0 ω w))
    (hx₀_L2 : MemLp (x 0) 2 μ) (hy₀_L2 : ∀ w ∈ A_advᶜ, MemLp (fun ω ↦ y 0 ω w) 2 μ)
    (hτ_adp : ∀ w, StronglyAdapted ℱ (fun n ω ↦ τ_w n ω w)) (hτ_le : ∀ n ω w, τ_w n ω w ≤ n)
    (hζ_meas : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, StronglyMeasurable[𝒢 n] (fun ω ↦ ζ n ω w j))
    (hζ_L2 : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, MemLp (fun ω ↦ ζ n ω w j) 2 μ)
    (hζ_mean : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, μ[fun ω ↦ ζ n ω w j | ℱ n] =ᵐ[μ] 0)
    (hζ_var : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, μ[fun ω ↦ (ζ n ω w j) ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ K)
    (hYadv_meas : ∀ n, ∀ w ∈ A_adv, StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ Y_adv n ω w))
    (hstepX : ∀ n ω, x (n + 1) ω =
      farSignStepX A {l n ω} (fun _ ↦ {i n ω}) (α_alg n) (x n ω) (y n ω))
    (hstepY : ∀ n ω w, y (n + 1) ω w =
      farSignStepY {l n ω} (fun _ ↦ {i n ω}) (β_alg n) (y n ω)
        (farSignZerothOrderResp f A A_adv (fun u ↦ x (n - τ_w n ω u) ω) (lam n)
          (ζ n ω) (ζ n ω) (Y_adv n ω)) w) :
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ Metric.infDist (x n ω) (stationarySet gradf)) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ gradf (x n ω)) atTop (𝓝 0)) := by
  have hmN : 0 < (m : ℝ) * (N : ℝ) := by
    have := hunif.m_pos; have := hunif.N_pos; positivity
  exact ae_tendsto_infDist_stationarySet_of_zerothOrderStepSize hf hrob
    (isZerothOrderStepSizeSchedule_div_const hzo hmN) hτ
    (IsTwoTimescaleDriftProcess.ofZerothOrderCoupled hf (isDictionaryBound_canonicalDictBound A)
      A_adv hFG hGF α_alg β_alg lam hzo.lam_pos l i hunif hl_meas hi_meas x y τ_w ζ Y_adv
      hK hx₀_meas hy₀_meas hx₀_L2 hy₀_L2 hτ_adp hτ_le hζ_meas hζ_L2 hζ_mean hζ_var
      hYadv_meas hstepX hstepY)
    hx₀_L2 hy₀_L2

end Papers.arxiv_2605_09337
