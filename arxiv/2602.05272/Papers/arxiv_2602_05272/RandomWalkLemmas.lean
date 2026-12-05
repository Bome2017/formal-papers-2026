module

/- Source paper attribution (adapted work):
Title: Asymptotically optimal sequential change detection for bounded means
Authors: Ashwin Ram, Aaditya Ramdas
Source: arXiv:2602.05272 (v1), https://arxiv.org/abs/2602.05272
Copyright: Copyright (c) 2026 Ashwin Ram, Aaditya Ramdas
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Statistics.Sequential.WaldIdentity

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.StrongLaw

/-!
# Maximal Strong Law, Parameter Calibration Asymptotics, and Bounded-Drift Walk Hitting Times

This module formalizes the random-walk and asymptotic calibration lemmas of Ashwin Ram and
Aaditya Ramdas (`arXiv:2602.05272v1`) underlying both the universal conditional average detection
delay (CADD) lower bound and the bounded-mean sequential change detector:

- **Maximal Strong Law of Large Numbers**: `Papers.arxiv_2602_05272.maxPartialSum` models the
  running maximum $\max_{1 \le m \le n} S_m(\omega)$ of cumulative sums
  $S_m = \sum_{i=0}^{m-1} Y_i$. For pairwise independent (and mutually independent) identically
  distributed integrable real increments with nonnegative expectation $\mu = \int Y_0 \, dP \ge 0$,
  the normalized running maxima $\max_{1 \le m \le n} S_m / n$ converge $P$-almost everywhere to
  $\mu$ (hence their `EReal`- and `ℝ`-valued $\limsup$ equal $\mu$ almost everywhere), and the
  upper-tail probabilities $P\{\max_{1 \le m \le n} S_m > b_n\}$ vanish whenever
  $b_n / n \to \mu + \eta$ (or eventually $b_n / n \ge \mu + \eta$) with $\eta > 0$.
- **Lower-bound block-length and threshold asymptotics**:
  `Papers.arxiv_2602_05272.blockLenParam` and `Papers.arxiv_2602_05272.logThresholdParam`
  formalize the ARL-block window length
  $f_\gamma = \lfloor (1 - \varepsilon) \log \gamma / I_\delta \rfloor$ and log-likelihood
  threshold $c_\gamma = b \log \gamma$, establishing integer-floor agreement for $\gamma \ge 1$,
  existence of admissible $b \in ((1 - \varepsilon)\mu_\delta / I_\delta, 1)$, and the limits
  $f_\gamma / \log \gamma \to (1 - \varepsilon) / I_\delta$,
  $c_\gamma / f_\gamma \to (b / (1 - \varepsilon)) I_\delta > \mu_\delta$, and
  $e^{c_\gamma} f_\gamma / \gamma \to 0$ as $\gamma \to \infty$.
- **Bounded-increment positive-drift hitting times**:
  `Papers.arxiv_2602_05272.walkCrossingTime` models the positive-time crossing
  $\tau_u = \inf \{n \ge 1 : S_n \ge u\}$. For mutually independent identically distributed
  increments bounded almost surely in $[a, b]$ with positive drift $\mu = \int Y_0 \, dP > 0$ and
  threshold $u > 0$, we establish almost-sure finiteness, finite expectation, Wald's stopped-sum
  identity $\int S_{\tau_u} \, dP = \mu \, \mathbb{E}[\tau_u]$, the two-sided overshoot bounds
  $u / \mu \le \mathbb{E}[\tau_u] \le (u + b) / \mu$, and the first-order asymptotic ratio
  $\mathbb{E}[\tau_u] / u \to 1 / \mu$ as $u \to \infty$.

## Main declarations

- `Papers.arxiv_2602_05272.maxPartialSum`, `Papers.arxiv_2602_05272.maxPartialSum_def`,
  `Papers.arxiv_2602_05272.maxPartialSum_zero`,
  `Papers.arxiv_2602_05272.maxPartialSum_of_one_le`,
  `Papers.arxiv_2602_05272.partialSumProcess_le_maxPartialSum`,
  `Papers.arxiv_2602_05272.le_maxPartialSum_iff`,
  `Papers.arxiv_2602_05272.maxPartialSum_le_iff`,
  `Papers.arxiv_2602_05272.measurable_maxPartialSum`.
- `Papers.arxiv_2602_05272.ae_tendsto_maxPartialSum_div`,
  `Papers.arxiv_2602_05272.ae_tendsto_maxPartialSum_div_of_iIndepFun`,
  `Papers.arxiv_2602_05272.ae_limsup_ereal_maxPartialSum_div`,
  `Papers.arxiv_2602_05272.ae_limsup_ereal_maxPartialSum_div_of_iIndepFun`,
  `Papers.arxiv_2602_05272.ae_limsup_maxPartialSum_div`,
  `Papers.arxiv_2602_05272.ae_limsup_maxPartialSum_div_of_iIndepFun`,
  `Papers.arxiv_2602_05272.tendsto_measure_maxPartialSum_gt_of_eventually_div_ge`,
  `Papers.arxiv_2602_05272.tendsto_measureReal_maxPartialSum_gt_of_eventually_div_ge`,
  `Papers.arxiv_2602_05272.tendsto_measure_maxPartialSum_gt`,
  `Papers.arxiv_2602_05272.tendsto_measureReal_maxPartialSum_gt`,
  `Papers.arxiv_2602_05272.tendsto_measure_maxPartialSum_gt_of_iIndepFun`,
  `Papers.arxiv_2602_05272.tendsto_measureReal_maxPartialSum_gt_of_iIndepFun`.
- `Papers.arxiv_2602_05272.blockLenParam`, `Papers.arxiv_2602_05272.blockLenParam_def`,
  `Papers.arxiv_2602_05272.intCast_blockLenParam_eq_floor`,
  `Papers.arxiv_2602_05272.logThresholdParam`,
  `Papers.arxiv_2602_05272.logThresholdParam_def`,
  `Papers.arxiv_2602_05272.one_sub_mul_div_lt_one`,
  `Papers.arxiv_2602_05272.exists_param_b`,
  `Papers.arxiv_2602_05272.tendsto_blockLenParam_div_log`,
  `Papers.arxiv_2602_05272.tendsto_blockLenParam_atTop`,
  `Papers.arxiv_2602_05272.mu_lt_div_mul_I`,
  `Papers.arxiv_2602_05272.tendsto_logThresholdParam_div_blockLenParam`,
  `Papers.arxiv_2602_05272.tendsto_exp_logThresholdParam_mul_div_zero`,
  `Papers.arxiv_2602_05272.exists_eventually_logThresholdParam_div_ge`,
  `Papers.arxiv_2602_05272.exists_param_b_add_delta`,
  `Papers.arxiv_2602_05272.lower_bound_param_asymptotics_add_delta`.
- `Papers.arxiv_2602_05272.walkCrossingTime`, `Papers.arxiv_2602_05272.walkCrossingTime_def`,
  `Papers.arxiv_2602_05272.walkCrossingTime_eq_hittingAfter_one`,
  `Papers.arxiv_2602_05272.walkCrossingTime_eq_hittingAfter_of_pos`,
  `Papers.arxiv_2602_05272.one_le_walkCrossingTime`,
  `Papers.arxiv_2602_05272.isStoppingTime_walkCrossingTime`,
  `Papers.arxiv_2602_05272.walkCrossingTime_le_iff`,
  `Papers.arxiv_2602_05272.walkCrossingTime_eq_top_iff`,
  `Papers.arxiv_2602_05272.stoppedValue_ge_of_walkCrossingTime_ne_top`,
  `Papers.arxiv_2602_05272.partialSumProcess_lt_of_lt_walkCrossingTime`,
  `Papers.arxiv_2602_05272.partialSumProcess_lt_of_one_le_of_lt_walkCrossingTime`,
  `Papers.arxiv_2602_05272.lintegral_walkCrossingTime_lt_top`,
  `Papers.arxiv_2602_05272.ae_walkCrossingTime_ne_top`,
  `Papers.arxiv_2602_05272.integrable_stoppedValue_walkCrossingTime`,
  `Papers.arxiv_2602_05272.integral_stoppedValue_walkCrossingTime`,
  `Papers.arxiv_2602_05272.lintegral_walkCrossingTime_bounds`,
  `Papers.arxiv_2602_05272.walkCrossingTime_expectation_bounds`,
  `Papers.arxiv_2602_05272.tendsto_walkCrossingTime_expectation_div`.

## Source correspondence

Anchored to `arXiv:2602.05272v1`:

- `\label{lem:maxSLLN}` (`colt2026-MAIN.tex`, proof in `colt_appendix/omitted_proofs.tex`):
  `maxPartialSum`, `ae_tendsto_maxPartialSum_div`, `ae_tendsto_maxPartialSum_div_of_iIndepFun`,
  `ae_limsup_ereal_maxPartialSum_div`, `ae_limsup_ereal_maxPartialSum_div_of_iIndepFun`,
  `ae_limsup_maxPartialSum_div`, `ae_limsup_maxPartialSum_div_of_iIndepFun`,
  `tendsto_measure_maxPartialSum_gt_of_eventually_div_ge`,
  `tendsto_measureReal_maxPartialSum_gt_of_eventually_div_ge`, `tendsto_measure_maxPartialSum_gt`,
  `tendsto_measureReal_maxPartialSum_gt`, `tendsto_measure_maxPartialSum_gt_of_iIndepFun`,
  `tendsto_measureReal_maxPartialSum_gt_of_iIndepFun`.
- `\label{lem:par-asymp}` (`colt2026-MAIN.tex`, proof in `colt_appendix/omitted_proofs.tex`):
  `blockLenParam`, `intCast_blockLenParam_eq_floor`, `logThresholdParam`, `one_sub_mul_div_lt_one`,
  `exists_param_b`, `tendsto_blockLenParam_div_log`, `tendsto_blockLenParam_atTop`,
  `mu_lt_div_mul_I`, `tendsto_logThresholdParam_div_blockLenParam`,
  `tendsto_exp_logThresholdParam_mul_div_zero`, `exists_eventually_logThresholdParam_div_ge`,
  `exists_param_b_add_delta`, `lower_bound_param_asymptotics_add_delta`.
- `\label{lem:bm-hit}`, `\label{eq:wald-hit}`
  (`miscellaneous/bounded_mean.tex` and `colt_appendix/omitted_proofs.tex`): `walkCrossingTime`,
  `one_le_walkCrossingTime`, `walkCrossingTime_eq_hittingAfter_of_pos`,
  `isStoppingTime_walkCrossingTime`, `walkCrossingTime_le_iff`,
  `stoppedValue_ge_of_walkCrossingTime_ne_top`, `partialSumProcess_lt_of_lt_walkCrossingTime`,
  `ae_walkCrossingTime_ne_top`, `lintegral_walkCrossingTime_lt_top`,
  `integral_stoppedValue_walkCrossingTime`, `lintegral_walkCrossingTime_bounds`,
  `walkCrossingTime_expectation_bounds`, `tendsto_walkCrossingTime_expectation_div`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_05272

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Maximal Strong Law of Large Numbers -/

section MaxPartialSumBasic

variable {Ω : Type*}

/-- Running maximum $\max_{1 \le m \le n} S_m(\omega)$ of the cumulative partial-sum process
`partialSumProcess Y m ω`, conventioned to `0` at horizon `n = 0`. -/
noncomputable def maxPartialSum (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  if hn : 1 ≤ n then
    (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun m ↦ partialSumProcess Y m ω)
  else 0

/-- Definitional formula for `maxPartialSum`. -/
theorem maxPartialSum_def (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    maxPartialSum Y n ω =
      if hn : 1 ≤ n then
        (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun m ↦ partialSumProcess Y m ω)
      else 0 := by
  rw [maxPartialSum]

@[simp, grind =]
theorem maxPartialSum_zero (Y : ℕ → Ω → ℝ) (ω : Ω) : maxPartialSum Y 0 ω = 0 := by
  simp [maxPartialSum]

/-- Evaluation of `maxPartialSum Y n ω` as a `Finset.sup'` over `Finset.Icc 1 n` when `1 ≤ n`. -/
theorem maxPartialSum_of_one_le (Y : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    maxPartialSum Y n ω =
      (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun m ↦ partialSumProcess Y m ω) := by
  simp [maxPartialSum, hn]

/-- Every cumulative partial sum `S_m(ω)` with `1 ≤ m ≤ n` is bounded above by
`maxPartialSum Y n ω`. -/
theorem partialSumProcess_le_maxPartialSum (Y : ℕ → Ω → ℝ) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (ω : Ω) : partialSumProcess Y m ω ≤ maxPartialSum Y n ω := by
  rw [maxPartialSum_of_one_le Y (hm.trans hmn)]
  exact Finset.le_sup' (fun k ↦ partialSumProcess Y k ω) (Finset.mem_Icc.mpr ⟨hm, hmn⟩)

/-- For `1 ≤ n`, `c ≤ maxPartialSum Y n ω` holds if and only if `c ≤ partialSumProcess Y m ω`
for some index `m` with `1 ≤ m ≤ n`. -/
theorem le_maxPartialSum_iff (Y : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) {c : ℝ} {ω : Ω} :
    c ≤ maxPartialSum Y n ω ↔ ∃ m, 1 ≤ m ∧ m ≤ n ∧ c ≤ partialSumProcess Y m ω := by
  rw [maxPartialSum_of_one_le Y hn, Finset.le_sup'_iff]
  exact ⟨fun ⟨m, hm, hcm⟩ ↦ ⟨m, (Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2, hcm⟩,
    fun ⟨m, hm1, hmn, hcm⟩ ↦ ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmn⟩, hcm⟩⟩

/-- For `1 ≤ n`, `maxPartialSum Y n ω ≤ c` holds if and only if `partialSumProcess Y m ω ≤ c`
for every index `m` with `1 ≤ m ≤ n`. -/
theorem maxPartialSum_le_iff (Y : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) {c : ℝ} {ω : Ω} :
    maxPartialSum Y n ω ≤ c ↔ ∀ m, 1 ≤ m → m ≤ n → partialSumProcess Y m ω ≤ c := by
  rw [maxPartialSum_of_one_le Y hn, Finset.sup'_le_iff]
  exact ⟨fun h m hm1 hmn ↦ h m (Finset.mem_Icc.mpr ⟨hm1, hmn⟩),
    fun h m hm ↦ h m (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2⟩

/-- If every increment `Y i` is measurable, then `maxPartialSum Y n` is measurable for each `n`. -/
theorem measurable_maxPartialSum [MeasurableSpace Ω] {Y : ℕ → Ω → ℝ}
    (hY : ∀ i, Measurable (Y i)) (n : ℕ) :
    Measurable (maxPartialSum Y n) := by
  have hS : ∀ m, Measurable (partialSumProcess Y m) := fun m ↦ by
    rw [partialSumProcess_def]
    exact Finset.measurable_sum (Finset.range m) fun k _ ↦ hY k
  by_cases hn : 1 ≤ n
  · have heq : maxPartialSum Y n =
        (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (partialSumProcess Y) := by
      ext ω
      rw [maxPartialSum_of_one_le Y hn, Finset.sup'_apply]
    rw [heq]
    exact Finset.measurable_sup' (Finset.nonempty_Icc.mpr hn) fun m _ ↦ hS m
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    have heq : maxPartialSum Y 0 = fun _ ↦ 0 := funext (maxPartialSum_zero Y)
    rw [heq]
    exact measurable_const

end MaxPartialSumBasic

section MaxStrongLawAE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma aemeasurable_sup'_finset {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, AEMeasurable (f i) P) :
    AEMeasurable (fun ω ↦ s.sup' hs (fun i ↦ f i ω)) P := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat htne ih =>
    have hsup : (fun ω ↦ (Finset.cons a t hat).sup' (Finset.cons_nonempty hat) (fun i ↦ f i ω)) =
        fun ω ↦ max (f a ω) (t.sup' htne (fun i ↦ f i ω)) :=
      funext fun ω ↦ Finset.sup'_cons htne (fun i ↦ f i ω)
    rw [hsup]
    exact (hf a (Finset.mem_cons_self a t)).max
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma aemeasurable_maxPartialSum {Y : ℕ → Ω → ℝ}
    (hY : ∀ i, AEMeasurable (Y i) P) (n : ℕ) :
    AEMeasurable (maxPartialSum Y n) P := by
  have hS : ∀ m, AEMeasurable (partialSumProcess Y m) P := fun m ↦ by
    have heq : partialSumProcess Y m = ∑ k ∈ Finset.range m, Y k := by
      ext ω; simp [partialSumProcess_def]
    rw [heq]
    exact Finset.aemeasurable_sum (Finset.range m) fun k _ ↦ hY k
  by_cases hn : 1 ≤ n
  · have heq : maxPartialSum Y n = fun ω ↦
        (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun m ↦ partialSumProcess Y m ω) :=
      funext (maxPartialSum_of_one_le Y hn)
    rw [heq]
    exact aemeasurable_sup'_finset (Finset.nonempty_Icc.mpr hn) fun m _ ↦ hS m
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    have heq : maxPartialSum Y 0 = fun _ ↦ 0 := funext (maxPartialSum_zero Y)
    rw [heq]
    exact aemeasurable_const

private lemma tendsto_maxPartialSum_div_of_tendsto {Ω : Type*} {Y : ℕ → Ω → ℝ} {ω : Ω} {μ : ℝ}
    (hμ : 0 ≤ μ) (hlim : Tendsto (fun n : ℕ ↦ partialSumProcess Y n ω / (n : ℝ)) atTop (𝓝 μ)) :
    Tendsto (fun n : ℕ ↦ maxPartialSum Y n ω / (n : ℝ)) atTop (𝓝 μ) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 2) (half_pos hε)
  let N : ℕ := max 1 N₀
  let C : ℝ := (Finset.range N).sup' (by simp [N]) (fun m ↦ partialSumProcess Y m ω)
  have hC_ge0 : 0 ≤ C := by
    simpa [partialSumProcess_zero] using
      Finset.le_sup' (fun m ↦ partialSumProcess Y m ω) (by simp [N] : 0 ∈ Finset.range N)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨max N N₁, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := (le_max_left N N₁).trans hn
  have hnN₁ : N₁ ≤ n := (le_max_right N N₁).trans hn
  have hn1 : 1 ≤ n := (le_max_left 1 N₀).trans hnN
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hnN₀ : N₀ ≤ n := (le_max_right 1 N₀).trans hnN
  have hlow : μ - ε < maxPartialSum Y n ω / (n : ℝ) := by
    have hle := div_le_div_of_nonneg_right (partialSumProcess_le_maxPartialSum Y hn1 le_rfl ω)
      hn_pos.le
    linarith [(abs_lt.mp (hN₀ n hnN₀)).1]
  have hhigh : maxPartialSum Y n ω / (n : ℝ) < μ + ε := by
    have hmax_le : maxPartialSum Y n ω ≤ C + (μ + ε / 2) * (n : ℝ) := by
      rw [maxPartialSum_le_iff Y hn1]; intro m hm1 hmn
      by_cases hmN : m < N
      · have hleC : partialSumProcess Y m ω ≤ C :=
          Finset.le_sup' (fun k ↦ partialSumProcess Y k ω) (Finset.mem_range.mpr hmN)
        have hpos_term : 0 ≤ (μ + ε / 2) * (n : ℝ) := by positivity
        linarith
      · have hmN₀ : N₀ ≤ m := (le_max_right 1 N₀).trans (not_lt.mp hmN)
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
        have hSm : partialSumProcess Y m ω / (m : ℝ) < μ + ε / 2 := by
          linarith [(abs_lt.mp (hN₀ m hmN₀)).2]
        have hSm' : partialSumProcess Y m ω ≤ (μ + ε / 2) * (m : ℝ) :=
          ((div_lt_iff₀ hm_pos).mp hSm).le
        have hmul_le : (μ + ε / 2) * (m : ℝ) ≤ (μ + ε / 2) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmn) (by linarith)
        linarith
    have hdiv_le : maxPartialSum Y n ω / (n : ℝ) ≤ C / (n : ℝ) + (μ + ε / 2) := by
      calc maxPartialSum Y n ω / (n : ℝ)
          ≤ (C + (μ + ε / 2) * (n : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right hmax_le hn_pos.le
        _ = C / (n : ℝ) + (μ + ε / 2) := by rw [add_div, mul_div_cancel_right₀ _ hn_pos.ne']
    have hCn_lt : C / (n : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hn_pos]
      have hmul := (div_lt_iff₀ hε).mp (hN₁.trans_le (Nat.cast_le.mpr hnN₁))
      linarith
    linarith
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- **Maximal Strong Law of Large Numbers (almost-sure convergence).** For pairwise independent,
identically distributed integrable real random variables with nonnegative expectation
`0 ≤ ∫ x, Y 0 x ∂P`, the normalized running maxima `maxPartialSum Y n ω / n` converge
`P`-almost everywhere to `∫ x, Y 0 x ∂P`. -/
theorem ae_tendsto_maxPartialSum_div {Y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ Y i ⟂ᵢ[P] Y j) (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hint : Integrable (Y 0) P) (hμ : 0 ≤ ∫ x, Y 0 x ∂P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ maxPartialSum Y n ω / (n : ℝ)) atTop (𝓝 (∫ x, Y 0 x ∂P)) := by
  filter_upwards [strong_law_ae_real Y hint hindep hident] with ω hω
  exact tendsto_maxPartialSum_div_of_tendsto hμ hω

/-- Specialization of `ae_tendsto_maxPartialSum_div` to mutually independent increments
(`iIndepFun Y P`). -/
theorem ae_tendsto_maxPartialSum_div_of_iIndepFun {Y : ℕ → Ω → ℝ} (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hint : Integrable (Y 0) P)
    (hμ : 0 ≤ ∫ x, Y 0 x ∂P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ maxPartialSum Y n ω / (n : ℝ)) atTop (𝓝 (∫ x, Y 0 x ∂P)) :=
  ae_tendsto_maxPartialSum_div (fun _ _ hij ↦ hindep.indepFun hij) hident hint hμ

/-- **Maximal Strong Law of Large Numbers (`EReal` `limsup` form).** For pairwise independent,
identically distributed integrable real random variables with `0 ≤ ∫ x, Y 0 x ∂P`, the
`EReal`-valued `limsup` of `maxPartialSum Y n ω / n` equals `∫ x, Y 0 x ∂P` `P`-almost
everywhere. -/
theorem ae_limsup_ereal_maxPartialSum_div {Y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ Y i ⟂ᵢ[P] Y j) (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hint : Integrable (Y 0) P) (hμ : 0 ≤ ∫ x, Y 0 x ∂P) :
    ∀ᵐ ω ∂P, Filter.limsup (fun n : ℕ ↦ ((maxPartialSum Y n ω / (n : ℝ) : ℝ) : EReal)) atTop =
      ((∫ x, Y 0 x ∂P : ℝ) : EReal) := by
  filter_upwards [ae_tendsto_maxPartialSum_div hindep hident hint hμ] with ω hω
  exact (continuous_coe_real_ereal.continuousAt.tendsto.comp hω).limsup_eq

/-- Specialization of `ae_limsup_ereal_maxPartialSum_div` to mutually independent increments
(`iIndepFun Y P`). -/
theorem ae_limsup_ereal_maxPartialSum_div_of_iIndepFun {Y : ℕ → Ω → ℝ} (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hint : Integrable (Y 0) P)
    (hμ : 0 ≤ ∫ x, Y 0 x ∂P) :
    ∀ᵐ ω ∂P, Filter.limsup (fun n : ℕ ↦ ((maxPartialSum Y n ω / (n : ℝ) : ℝ) : EReal)) atTop =
      ((∫ x, Y 0 x ∂P : ℝ) : EReal) :=
  ae_limsup_ereal_maxPartialSum_div (fun _ _ hij ↦ hindep.indepFun hij) hident hint hμ

/-- **Maximal Strong Law of Large Numbers (`ℝ` `limsup` form).** For pairwise independent,
identically distributed integrable real random variables with `0 ≤ ∫ x, Y 0 x ∂P`, the
real-valued `limsup` of `maxPartialSum Y n ω / n` equals `∫ x, Y 0 x ∂P` `P`-almost everywhere. -/
theorem ae_limsup_maxPartialSum_div {Y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ Y i ⟂ᵢ[P] Y j) (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hint : Integrable (Y 0) P) (hμ : 0 ≤ ∫ x, Y 0 x ∂P) :
    ∀ᵐ ω ∂P, Filter.limsup (fun n : ℕ ↦ maxPartialSum Y n ω / (n : ℝ)) atTop =
      ∫ x, Y 0 x ∂P := by
  filter_upwards [ae_tendsto_maxPartialSum_div hindep hident hint hμ] with ω hω
  exact hω.limsup_eq

/-- Specialization of `ae_limsup_maxPartialSum_div` to mutually independent increments
(`iIndepFun Y P`). -/
theorem ae_limsup_maxPartialSum_div_of_iIndepFun {Y : ℕ → Ω → ℝ} (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hint : Integrable (Y 0) P)
    (hμ : 0 ≤ ∫ x, Y 0 x ∂P) :
    ∀ᵐ ω ∂P, Filter.limsup (fun n : ℕ ↦ maxPartialSum Y n ω / (n : ℝ)) atTop =
      ∫ x, Y 0 x ∂P :=
  ae_limsup_maxPartialSum_div (fun _ _ hij ↦ hindep.indepFun hij) hident hint hμ

end MaxStrongLawAE

section MaxStrongLawTail

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Tail-probability decay for `maxPartialSum` under an eventual normalized threshold gap
`∀ᶠ n in atTop, ∫ x, Y 0 x ∂P + η ≤ b n / n` (`0 < η`). -/
theorem tendsto_measure_maxPartialSum_gt_of_eventually_div_ge {Y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ Y i ⟂ᵢ[P] Y j) (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hint : Integrable (Y 0) P) (hμ : 0 ≤ ∫ x, Y 0 x ∂P) {b : ℕ → ℝ} {η : ℝ} (hη : 0 < η)
    (hb : ∀ᶠ n in atTop, ∫ x, Y 0 x ∂P + η ≤ b n / (n : ℝ)) :
    Tendsto (fun n : ℕ ↦ P {ω | b n < maxPartialSum Y n ω}) atTop (𝓝 0) := by
  let s : ℕ → Set Ω := fun n ↦ {ω | b n < maxPartialSum Y n ω}
  have hY_aem : ∀ i, AEMeasurable (Y i) P := fun i ↦
    ((hident i).aestronglyMeasurable_iff.mpr hint.aestronglyMeasurable).aemeasurable
  have hs_nm : ∀ n, NullMeasurableSet (s n) P := fun n ↦
    (aemeasurable_maxPartialSum hY_aem n).nullMeasurable measurableSet_Ioi
  let U : ℕ → Set Ω := fun N ↦ ⋃ n ≥ N, s n
  have hU_nm : ∀ N, NullMeasurableSet (U N) P := fun N ↦
    NullMeasurableSet.biUnion (Set.to_countable _) fun n _ ↦ hs_nm n
  have hU_anti : Antitone U := fun M N hMN ω hω ↦ by
    rcases mem_iUnion₂.mp hω with ⟨n, hnN, hωs⟩
    exact mem_iUnion₂.mpr ⟨n, hMN.trans hnN, hωs⟩
  have hae_not : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ s n := by
    filter_upwards [ae_tendsto_maxPartialSum_div hindep hident hint hμ] with ω hω
    have hlt : ∀ᶠ n in atTop, maxPartialSum Y n ω / (n : ℝ) < ∫ x, Y 0 x ∂P + η :=
      hω.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hlt, hb, eventually_ge_atTop 1] with n hn_lt hn_ge hn1 hmem
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hdiv_lt : b n / (n : ℝ) < maxPartialSum Y n ω / (n : ℝ) :=
      div_lt_div_of_pos_right hmem hn_pos
    linarith
  have hinter_zero : P (⋂ N, U N) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae_not)
    intro h_ev
    obtain ⟨N, hN⟩ := eventually_atTop.mp h_ev
    rcases mem_iUnion₂.mp (mem_iInter.mp hω N) with ⟨n, hnN, hωs⟩
    exact hN n hnN hωs
  have hU_lim : Tendsto (P ∘ U) atTop (𝓝 0) := by
    simpa [hinter_zero] using tendsto_measure_iInter_atTop hU_nm hU_anti ⟨0, measure_ne_top P _⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU_lim
    (fun _ ↦ bot_le) fun n ↦ measure_mono fun ω hω ↦ mem_iUnion₂.mpr ⟨n, le_rfl, hω⟩

/-- Real-valued probability form (`Measure.real`) of
`tendsto_measure_maxPartialSum_gt_of_eventually_div_ge`. -/
theorem tendsto_measureReal_maxPartialSum_gt_of_eventually_div_ge {Y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ Y i ⟂ᵢ[P] Y j) (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hint : Integrable (Y 0) P) (hμ : 0 ≤ ∫ x, Y 0 x ∂P) {b : ℕ → ℝ} {η : ℝ} (hη : 0 < η)
    (hb : ∀ᶠ n in atTop, ∫ x, Y 0 x ∂P + η ≤ b n / (n : ℝ)) :
    Tendsto (fun n : ℕ ↦ P.real {ω | b n < maxPartialSum Y n ω}) atTop (𝓝 0) := by
  simp_rw [measureReal_def]
  exact ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_measure_maxPartialSum_gt_of_eventually_div_ge hindep hident hint hμ hη hb)).congr
    fun _ ↦ rfl

/-- **Maximal Strong Law tail probability convergence.** If `b n / n → ∫ x, Y 0 x ∂P + η` with
`0 < η`, then `P {ω | b n < maxPartialSum Y n ω} → 0` as `n → ∞`. -/
theorem tendsto_measure_maxPartialSum_gt {Y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ Y i ⟂ᵢ[P] Y j) (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hint : Integrable (Y 0) P) (hμ : 0 ≤ ∫ x, Y 0 x ∂P) {b : ℕ → ℝ} {η : ℝ} (hη : 0 < η)
    (hb : Tendsto (fun n : ℕ ↦ b n / (n : ℝ)) atTop (𝓝 (∫ x, Y 0 x ∂P + η))) :
    Tendsto (fun n : ℕ ↦ P {ω | b n < maxPartialSum Y n ω}) atTop (𝓝 0) :=
  tendsto_measure_maxPartialSum_gt_of_eventually_div_ge hindep hident hint hμ (half_pos hη)
    (hb.eventually (Ici_mem_nhds (by linarith)))

/-- Real-valued probability form (`Measure.real`) of `tendsto_measure_maxPartialSum_gt`. -/
theorem tendsto_measureReal_maxPartialSum_gt {Y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ Y i ⟂ᵢ[P] Y j) (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hint : Integrable (Y 0) P) (hμ : 0 ≤ ∫ x, Y 0 x ∂P) {b : ℕ → ℝ} {η : ℝ} (hη : 0 < η)
    (hb : Tendsto (fun n : ℕ ↦ b n / (n : ℝ)) atTop (𝓝 (∫ x, Y 0 x ∂P + η))) :
    Tendsto (fun n : ℕ ↦ P.real {ω | b n < maxPartialSum Y n ω}) atTop (𝓝 0) :=
  tendsto_measureReal_maxPartialSum_gt_of_eventually_div_ge hindep hident hint hμ (half_pos hη)
    (hb.eventually (Ici_mem_nhds (by linarith)))

/-- Specialization of `tendsto_measure_maxPartialSum_gt` to mutually independent increments
(`iIndepFun Y P`). -/
theorem tendsto_measure_maxPartialSum_gt_of_iIndepFun {Y : ℕ → Ω → ℝ} (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hint : Integrable (Y 0) P)
    (hμ : 0 ≤ ∫ x, Y 0 x ∂P) {b : ℕ → ℝ} {η : ℝ} (hη : 0 < η)
    (hb : Tendsto (fun n : ℕ ↦ b n / (n : ℝ)) atTop (𝓝 (∫ x, Y 0 x ∂P + η))) :
    Tendsto (fun n : ℕ ↦ P {ω | b n < maxPartialSum Y n ω}) atTop (𝓝 0) :=
  tendsto_measure_maxPartialSum_gt (fun _ _ hij ↦ hindep.indepFun hij) hident hint hμ hη hb

/-- Specialization of `tendsto_measureReal_maxPartialSum_gt` to mutually independent increments
(`iIndepFun Y P`). -/
theorem tendsto_measureReal_maxPartialSum_gt_of_iIndepFun {Y : ℕ → Ω → ℝ} (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hint : Integrable (Y 0) P)
    (hμ : 0 ≤ ∫ x, Y 0 x ∂P) {b : ℕ → ℝ} {η : ℝ} (hη : 0 < η)
    (hb : Tendsto (fun n : ℕ ↦ b n / (n : ℝ)) atTop (𝓝 (∫ x, Y 0 x ∂P + η))) :
    Tendsto (fun n : ℕ ↦ P.real {ω | b n < maxPartialSum Y n ω}) atTop (𝓝 0) :=
  tendsto_measureReal_maxPartialSum_gt (fun _ _ hij ↦ hindep.indepFun hij) hident hint hμ hη hb

end MaxStrongLawTail

/-! ### 2. Lower-Bound Parameter Calibration Asymptotics -/

section ParameterAsymptotics

/-- ARL block-window length parameter $f_\gamma = \lfloor (1 - \varepsilon) \log \gamma / I_\delta
\rfloor_+$ used in the CADD lower-bound proof. -/
noncomputable def blockLenParam (ε I_δ γ : ℝ) : ℕ := ⌊(1 - ε) * Real.log γ / I_δ⌋₊

/-- Definitional formula for `blockLenParam`. -/
theorem blockLenParam_def (ε I_δ γ : ℝ) :
    blockLenParam ε I_δ γ = ⌊(1 - ε) * Real.log γ / I_δ⌋₊ := by
  rw [blockLenParam]

@[simp, grind =]
theorem blockLenParam_one (ε I_δ : ℝ) : blockLenParam ε I_δ 1 = 0 := by simp [blockLenParam]

/-- Whenever `1 ≤ γ`, `ε ≤ 1`, and `0 ≤ I_δ`, the `ℕ`-valued floor `blockLenParam ε I_δ γ`
coincides upon integer coercion with the `ℤ`-valued floor `⌊(1 - ε) * Real.log γ / I_δ⌋`. -/
theorem intCast_blockLenParam_eq_floor {ε I_δ γ : ℝ} (hγ : 1 ≤ γ) (hε : ε ≤ 1) (hI : 0 ≤ I_δ) :
    ((blockLenParam ε I_δ γ : ℕ) : ℤ) = ⌊(1 - ε) * Real.log γ / I_δ⌋ :=
  Int.natCast_floor_eq_floor (div_nonneg (mul_nonneg (sub_nonneg.mpr hε) (Real.log_nonneg hγ)) hI)

/-- Log-likelihood threshold parameter $c_\gamma = b \log \gamma$ used in the CADD lower-bound
change-of-measure split. -/
noncomputable def logThresholdParam (b γ : ℝ) : ℝ := b * Real.log γ

/-- Definitional formula for `logThresholdParam`. -/
theorem logThresholdParam_def (b γ : ℝ) : logThresholdParam b γ = b * Real.log γ := by
  rw [logThresholdParam]

@[simp, grind =]
theorem logThresholdParam_one (b : ℝ) : logThresholdParam b 1 = 0 := by simp [logThresholdParam]

/-- For `ε ∈ (0, 1)`, `0 < I_δ`, and `μ_δ ≤ I_δ`, the lower threshold bound
`(1 - ε) * μ_δ / I_δ` is strictly less than `1`. -/
theorem one_sub_mul_div_lt_one {ε I_δ μ_δ : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hI : 0 < I_δ) (hμ_le : μ_δ ≤ I_δ) :
    (1 - ε) * μ_δ / I_δ < 1 := by
  rw [div_lt_one hI]
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
  calc (1 - ε) * μ_δ
      ≤ (1 - ε) * I_δ := mul_le_mul_of_nonneg_left hμ_le h1ε.le
    _ < 1 * I_δ := mul_lt_mul_of_pos_right (by linarith [hε.1]) hI
    _ = I_δ := one_mul I_δ

/-- Existence of a valid threshold multiplier `b` satisfying `(1 - ε) * μ_δ / I_δ < b < 1`
whenever `ε ∈ (0, 1)`, `0 < I_δ`, and `μ_δ ≤ I_δ`. -/
theorem exists_param_b {ε I_δ μ_δ : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hI : 0 < I_δ) (hμ_le : μ_δ ≤ I_δ) :
    ∃ b : ℝ, (1 - ε) * μ_δ / I_δ < b ∧ b < 1 :=
  exists_between (one_sub_mul_div_lt_one hε hI hμ_le)

/-- First parameter asymptotic: `(blockLenParam ε I_δ γ : ℝ) / Real.log γ → (1 - ε) / I_δ`
as `γ → ∞` for `ε ∈ (0, 1)` and `0 < I_δ`. -/
theorem tendsto_blockLenParam_div_log {ε I_δ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hI : 0 < I_δ) :
    Tendsto (fun γ : ℝ ↦ (blockLenParam ε I_δ γ : ℝ) / Real.log γ) atTop (𝓝 ((1 - ε) / I_δ)) := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
  have hinv_log : Tendsto (fun γ : ℝ ↦ (Real.log γ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).congr fun _ ↦ rfl
  have hlow_lim : Tendsto (fun γ : ℝ ↦ (1 - ε) / I_δ - (Real.log γ)⁻¹)
      atTop (𝓝 ((1 - ε) / I_δ)) := by simpa using tendsto_const_nhds.sub hinv_log
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with γ hγ
    have hlog_pos : 0 < Real.log γ := Real.log_pos hγ
    have hsub_lt : (1 - ε) * Real.log γ / I_δ - 1 < (blockLenParam ε I_δ γ : ℝ) :=
      Nat.sub_one_lt_floor _
    calc (1 - ε) / I_δ - (Real.log γ)⁻¹
        = ((1 - ε) * Real.log γ / I_δ - 1) / Real.log γ := by field_simp [hlog_pos.ne', hI.ne']
      _ ≤ (blockLenParam ε I_δ γ : ℝ) / Real.log γ :=
          div_le_div_of_nonneg_right hsub_lt.le hlog_pos.le
  · filter_upwards [eventually_gt_atTop 1] with γ hγ
    have hlog_pos : 0 < Real.log γ := Real.log_pos hγ
    have hfloor_le : (blockLenParam ε I_δ γ : ℝ) ≤ (1 - ε) * Real.log γ / I_δ :=
      Nat.floor_le (div_nonneg (mul_nonneg h1ε.le hlog_pos.le) hI.le)
    calc (blockLenParam ε I_δ γ : ℝ) / Real.log γ
        ≤ ((1 - ε) * Real.log γ / I_δ) / Real.log γ :=
          div_le_div_of_nonneg_right hfloor_le hlog_pos.le
      _ = (1 - ε) / I_δ := by field_simp [hlog_pos.ne', hI.ne']

/-- The block-length parameter `blockLenParam ε I_δ γ` diverges to `∞` as `γ → ∞` whenever
`ε ∈ (0, 1)` and `0 < I_δ`. -/
theorem tendsto_blockLenParam_atTop {ε I_δ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hI : 0 < I_δ) :
    Tendsto (fun γ : ℝ ↦ blockLenParam ε I_δ γ) atTop atTop := by
  have hc : 0 < (1 - ε) / I_δ := div_pos (sub_pos.mpr hε.2) hI
  have hlin : Tendsto (fun γ : ℝ ↦ (1 - ε) * Real.log γ / I_δ) atTop atTop := by
    have heq : (fun γ : ℝ ↦ (1 - ε) * Real.log γ / I_δ) =
        fun γ : ℝ ↦ ((1 - ε) / I_δ) * Real.log γ := by ext γ; ring
    exact heq ▸ Filter.Tendsto.const_mul_atTop hc Real.tendsto_log_atTop
  exact tendsto_nat_floor_atTop.comp hlin

/-- When `ε ∈ (0, 1)`, `0 < I_δ`, and `(1 - ε) * μ_δ / I_δ < b`, the asymptotic threshold-to-block
ratio `(b / (1 - ε)) * I_δ` strictly exceeds `μ_δ`. -/
theorem mu_lt_div_mul_I {ε I_δ μ_δ b : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hI : 0 < I_δ)
    (hb_lo : (1 - ε) * μ_δ / I_δ < b) : μ_δ < (b / (1 - ε)) * I_δ := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
  have hmul : (1 - ε) * μ_δ < b * I_δ := (div_lt_iff₀ hI).mp hb_lo
  rw [div_mul_eq_mul_div, lt_div_iff₀ h1ε]; linarith

/-- Second parameter asymptotic: `logThresholdParam b γ / blockLenParam ε I_δ γ →
(b / (1 - ε)) * I_δ` as `γ → ∞` for `ε ∈ (0, 1)` and `0 < I_δ`. -/
theorem tendsto_logThresholdParam_div_blockLenParam {ε I_δ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hI : 0 < I_δ) (b : ℝ) :
    Tendsto (fun γ : ℝ ↦ logThresholdParam b γ / (blockLenParam ε I_δ γ : ℝ))
      atTop (𝓝 ((b / (1 - ε)) * I_δ)) := by
  have h1ε_ne : 1 - ε ≠ 0 := (sub_pos.mpr hε.2).ne'
  have hdiv : Tendsto (fun γ : ℝ ↦ b / ((blockLenParam ε I_δ γ : ℝ) / Real.log γ))
      atTop (𝓝 (b / ((1 - ε) / I_δ))) :=
    tendsto_const_nhds.div (tendsto_blockLenParam_div_log hε hI) (div_ne_zero h1ε_ne hI.ne')
  have hval : b / ((1 - ε) / I_δ) = (b / (1 - ε)) * I_δ := by field_simp [h1ε_ne, hI.ne']
  rw [← hval]
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with γ hγ
  have hlog_ne : Real.log γ ≠ 0 := (Real.log_pos hγ).ne'
  rw [logThresholdParam_def]; field_simp [hlog_ne]

/-- Third parameter asymptotic: `Real.exp (logThresholdParam b γ) * blockLenParam ε I_δ γ / γ → 0`
as `γ → ∞` whenever `ε ∈ (0, 1)`, `0 < I_δ`, and `b < 1`. -/
theorem tendsto_exp_logThresholdParam_mul_div_zero {ε I_δ b : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hI : 0 < I_δ) (hb_hi : b < 1) :
    Tendsto (fun γ : ℝ ↦ Real.exp (logThresholdParam b γ) * (blockLenParam ε I_δ γ : ℝ) / γ)
      atTop (𝓝 0) := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
  have h1b : 0 < 1 - b := sub_pos.mpr hb_hi
  let u : ℝ → ℝ := fun γ ↦ (1 - b) * Real.log γ
  have hu_atTop : Tendsto u atTop atTop :=
    Filter.Tendsto.const_mul_atTop h1b Real.tendsto_log_atTop
  have hexp_lim : Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) atTop (𝓝 0) := by
    simpa [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  let K : ℝ := (1 - ε) / (I_δ * (1 - b))
  have hupper_lim : Tendsto (fun γ : ℝ ↦ K * (u γ * Real.exp (-u γ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := K)).mul (hexp_lim.comp hu_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with γ hγ
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
      (zero_lt_one.trans hγ).le
  · filter_upwards [eventually_gt_atTop 1] with γ hγ
    have hγ_pos : 0 < γ := zero_lt_one.trans hγ
    have hfloor_le : (blockLenParam ε I_δ γ : ℝ) ≤ (1 - ε) * Real.log γ / I_δ :=
      Nat.floor_le (div_nonneg (mul_nonneg h1ε.le (Real.log_pos hγ).le) hI.le)
    have hexp_div : Real.exp (logThresholdParam b γ) / γ = Real.exp (-u γ) := by
      have hsub : logThresholdParam b γ - Real.log γ = -u γ := by
        rw [logThresholdParam_def]; change b * Real.log γ - Real.log γ = -((1 - b) * Real.log γ)
        ring
      rw [← hsub, Real.exp_sub, Real.exp_log hγ_pos]
    calc Real.exp (logThresholdParam b γ) * (blockLenParam ε I_δ γ : ℝ) / γ
        = (blockLenParam ε I_δ γ : ℝ) * (Real.exp (logThresholdParam b γ) / γ) := by ring
      _ ≤ ((1 - ε) * Real.log γ / I_δ) * Real.exp (-u γ) := by
          rw [hexp_div]; exact mul_le_mul_of_nonneg_right hfloor_le (Real.exp_pos _).le
      _ = K * (u γ * Real.exp (-u γ)) := by simp only [K, u]; field_simp [hI.ne', h1b.ne']

/-- Eventual strict gap above `μ_δ`: for `ε ∈ (0, 1)`, `0 < I_δ`, and
`(1 - ε) * μ_δ / I_δ < b`, there exist `η > 0` and `γ₀ > 1` such that for all `γ ≥ γ₀`,
`1 ≤ blockLenParam ε I_δ γ` and `μ_δ + η ≤ logThresholdParam b γ / blockLenParam ε I_δ γ`. -/
theorem exists_eventually_logThresholdParam_div_ge {ε I_δ μ_δ b : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hI : 0 < I_δ) (hb_lo : (1 - ε) * μ_δ / I_δ < b) :
    ∃ η > 0, ∃ γ₀ : ℝ, 1 < γ₀ ∧ ∀ γ ≥ γ₀,
      1 ≤ blockLenParam ε I_δ γ ∧
        μ_δ + η ≤ logThresholdParam b γ / (blockLenParam ε I_δ γ : ℝ) := by
  let L : ℝ := (b / (1 - ε)) * I_δ
  have hL : μ_δ < L := mu_lt_div_mul_I hε hI hb_lo
  let η : ℝ := (L - μ_δ) / 2
  have hη : 0 < η := by change 0 < (L - μ_δ) / 2; linarith
  have hev_ratio : ∀ᶠ γ : ℝ in atTop,
      μ_δ + η ≤ logThresholdParam b γ / (blockLenParam ε I_δ γ : ℝ) :=
    (tendsto_logThresholdParam_div_blockLenParam hε hI b).eventually
      (Ici_mem_nhds (by change μ_δ + (L - μ_δ) / 2 < L; linarith))
  have hev_one : ∀ᶠ γ : ℝ in atTop, 1 ≤ blockLenParam ε I_δ γ :=
    (tendsto_blockLenParam_atTop hε hI).eventually (eventually_ge_atTop 1)
  obtain ⟨γ₁, hγ₁⟩ := eventually_atTop.mp (hev_one.and hev_ratio)
  exact ⟨η, hη, max 2 γ₁, by norm_num, fun γ hγ ↦ hγ₁ γ ((le_max_right 2 γ₁).trans hγ)⟩

/-- Specialization of `exists_param_b` to `I_δ = I_base + δ` for `0 ≤ I_base` and `δ ∈ (0, 1)`. -/
theorem exists_param_b_add_delta {ε δ I_base μ_δ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hI_base : 0 ≤ I_base) (hμ_le : μ_δ ≤ I_base + δ) :
    ∃ b : ℝ, (1 - ε) * μ_δ / (I_base + δ) < b ∧ b < 1 :=
  exists_param_b hε (add_pos_of_nonneg_of_pos hI_base hδ.1) hμ_le

/-- Combined calibration-parameter asymptotics specialized to `I_δ = I_base + δ` with `0 ≤ I_base`,
`ε, δ ∈ (0, 1)`, and `(1 - ε) * μ_δ / (I_base + δ) < b < 1`. -/
theorem lower_bound_param_asymptotics_add_delta {ε δ I_base μ_δ b : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hI_base : 0 ≤ I_base)
    (hb_lo : (1 - ε) * μ_δ / (I_base + δ) < b) (hb_hi : b < 1) :
    Tendsto (fun γ : ℝ ↦ (blockLenParam ε (I_base + δ) γ : ℝ) / Real.log γ)
        atTop (𝓝 ((1 - ε) / (I_base + δ))) ∧
      Tendsto (fun γ : ℝ ↦ logThresholdParam b γ / (blockLenParam ε (I_base + δ) γ : ℝ))
        atTop (𝓝 ((b / (1 - ε)) * (I_base + δ))) ∧
      μ_δ < (b / (1 - ε)) * (I_base + δ) ∧
      Tendsto (fun γ : ℝ ↦
        Real.exp (logThresholdParam b γ) * (blockLenParam ε (I_base + δ) γ : ℝ) / γ)
        atTop (𝓝 0) ∧
      ∃ η > 0, ∃ γ₀ : ℝ, 1 < γ₀ ∧ ∀ γ ≥ γ₀,
        1 ≤ blockLenParam ε (I_base + δ) γ ∧
          μ_δ + η ≤ logThresholdParam b γ / (blockLenParam ε (I_base + δ) γ : ℝ) := by
  have hI : 0 < I_base + δ := add_pos_of_nonneg_of_pos hI_base hδ.1
  exact ⟨tendsto_blockLenParam_div_log hε hI, tendsto_logThresholdParam_div_blockLenParam hε hI b,
    mu_lt_div_mul_I hε hI hb_lo, tendsto_exp_logThresholdParam_mul_div_zero hε hI hb_hi,
    exists_eventually_logThresholdParam_div_ge hε hI hb_lo⟩

end ParameterAsymptotics

/-! ### 3. Bounded-Increment Positive-Drift Random-Walk Hitting Times -/

section WalkCrossingBasic

variable {Ω : Type*}

private lemma natCast_eq_some : ∀ m : ℕ, (m : WithTop ℕ) = WithTop.some m
  | 0 => rfl
  | m + 1 => by rw [Nat.cast_succ, natCast_eq_some m]; rfl

/-- First positive-time crossing $\tau_u(\omega) = \inf \{n \ge 1 : u \le S_n(\omega)\}$ of
`partialSumProcess Y` above level `u`, valued in `WithTop ℕ`. -/
noncomputable def walkCrossingTime (Y : ℕ → Ω → ℝ) (u : ℝ) (ω : Ω) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ u ≤ partialSumProcess Y n ω})

/-- Definitional formula for `walkCrossingTime`. -/
theorem walkCrossingTime_def (Y : ℕ → Ω → ℝ) (u : ℝ) (ω : Ω) :
    walkCrossingTime Y u ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ u ≤ partialSumProcess Y n ω}) := by
  rw [walkCrossingTime]

/-- `walkCrossingTime Y u` coincides for every threshold `u : ℝ` with
`MeasureTheory.hittingAfter (partialSumProcess Y) (Set.Ici u) 1`. -/
theorem walkCrossingTime_eq_hittingAfter_one (Y : ℕ → Ω → ℝ) (u : ℝ) :
    walkCrossingTime Y u = hittingAfter (partialSumProcess Y) (Set.Ici u) 1 := by
  ext ω
  classical
  rw [walkCrossingTime_def, hittingAfter_def]
  simp only [mem_Ici]
  split_ifs with h
  · refine le_antisymm ?_ (le_sInf ?_)
    · exact natCast_eq_some _ ▸
        sInf_le (mem_image_of_mem (Nat.cast : ℕ → WithTop ℕ) (Nat.sInf_mem h))
    · rintro _ ⟨k, hk, rfl⟩
      exact natCast_eq_some k ▸ WithTop.coe_le_coe.mpr (Nat.sInf_le hk)
  · have hemp : {n : ℕ | 1 ≤ n ∧ u ≤ partialSumProcess Y n ω} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun n hn ↦ h ⟨n, hn⟩
    simp [hemp]

/-- When `0 < u`, `partialSumProcess Y 0 = 0 < u`, so `walkCrossingTime Y u` coincides with
`MeasureTheory.hittingAfter (partialSumProcess Y) (Set.Ici u) 0`. -/
theorem walkCrossingTime_eq_hittingAfter_of_pos (Y : ℕ → Ω → ℝ) {u : ℝ} (hu : 0 < u) :
    walkCrossingTime Y u = hittingAfter (partialSumProcess Y) (Set.Ici u) 0 := by
  ext ω
  classical
  rw [walkCrossingTime_eq_hittingAfter_one, hittingAfter_def, hittingAfter_def]
  have hset : {i : ℕ | 1 ≤ i ∧ partialSumProcess Y i ω ∈ Set.Ici u} =
      {i : ℕ | 0 ≤ i ∧ partialSumProcess Y i ω ∈ Set.Ici u} := by
    ext i
    simp only [mem_ofPred_eq, Nat.zero_le, true_and, mem_Ici, and_iff_right_iff_imp]
    intro hi
    by_contra hi0
    have h0 : i = 0 := Nat.eq_zero_of_not_pos hi0
    subst h0
    rw [partialSumProcess_zero] at hi
    linarith
  have hex : (∃ j, 1 ≤ j ∧ partialSumProcess Y j ω ∈ Set.Ici u) ↔
      ∃ j, 0 ≤ j ∧ partialSumProcess Y j ω ∈ Set.Ici u := by
    constructor
    · rintro ⟨j, hj1, hju⟩
      exact ⟨j, Nat.zero_le j, hju⟩
    · rintro ⟨j, _, hju⟩
      refine ⟨j, ?_, hju⟩
      by_contra hj0
      have h0 : j = 0 := Nat.eq_zero_of_not_pos hj0
      subst h0
      simp only [mem_Ici, partialSumProcess_zero] at hju
      linarith
  by_cases h : ∃ j, 1 ≤ j ∧ partialSumProcess Y j ω ∈ Set.Ici u
  · dsimp only
    rw [ite_eq_left h, ite_eq_left (hex.mp h), hset]
  · dsimp only
    rw [ite_eq_right h, ite_eq_right (mt hex.mpr h)]

/-- Every positive-time walk crossing satisfies `1 ≤ walkCrossingTime Y u ω`. -/
theorem one_le_walkCrossingTime (Y : ℕ → Ω → ℝ) (u : ℝ) (ω : Ω) :
    (1 : WithTop ℕ) ≤ walkCrossingTime Y u ω := by
  rw [walkCrossingTime_eq_hittingAfter_one]
  exact le_hittingAfter ω

/-- When every increment `Y i` is measurable, `walkCrossingTime Y u` is a stopping time with
respect to `prefixFiltration Y hY`. -/
theorem isStoppingTime_walkCrossingTime {mΩ : MeasurableSpace Ω} {Y : ℕ → Ω → ℝ}
    (hY : ∀ i, Measurable (Y i)) (u : ℝ) :
    IsStoppingTime (prefixFiltration Y hY) (walkCrossingTime Y u) := by
  rw [walkCrossingTime_eq_hittingAfter_one]
  have hadp := (stronglyAdapted_partialSumProcess fun k ↦
    (measurable_prefixFiltration_succ Y hY k).stronglyMeasurable).adapted
  exact hadp.isStoppingTime_hittingAfter measurableSet_Ici

@[simp, grind =]
theorem walkCrossingTime_le_iff {Y : ℕ → Ω → ℝ} {u : ℝ} {n : ℕ} {ω : Ω} :
    walkCrossingTime Y u ω ≤ (n : WithTop ℕ) ↔
      ∃ k, 1 ≤ k ∧ k ≤ n ∧ u ≤ partialSumProcess Y k ω := by
  rw [walkCrossingTime_eq_hittingAfter_one, natCast_eq_some, hittingAfter_le_iff]
  simp only [mem_Icc, mem_Ici]
  exact ⟨fun ⟨k, ⟨hk1, hkn⟩, hku⟩ ↦ ⟨k, hk1, hkn, hku⟩,
    fun ⟨k, hk1, hkn, hku⟩ ↦ ⟨k, ⟨hk1, hkn⟩, hku⟩⟩

@[simp, grind =]
theorem walkCrossingTime_eq_top_iff {Y : ℕ → Ω → ℝ} {u : ℝ} {ω : Ω} :
    walkCrossingTime Y u ω = ⊤ ↔ ∀ n, 1 ≤ n → partialSumProcess Y n ω < u := by
  rw [walkCrossingTime_eq_hittingAfter_one, hittingAfter_eq_top_iff]; simp

/-- At any sample path where `walkCrossingTime Y u ω ≠ ⊤`, the stopped partial sum is at least
`u`. -/
theorem stoppedValue_ge_of_walkCrossingTime_ne_top {Y : ℕ → Ω → ℝ} {u : ℝ} {ω : Ω}
    (hne : walkCrossingTime Y u ω ≠ ⊤) :
    u ≤ stoppedValue (partialSumProcess Y) (walkCrossingTime Y u) ω := by
  rw [walkCrossingTime_eq_hittingAfter_one] at hne ⊢
  exact hittingAfter_mem_set_of_ne_top hne

/-- For any positive index `1 ≤ k` strictly prior to `walkCrossingTime Y u ω`, the partial sum
`partialSumProcess Y k ω` lies strictly below `u`. -/
theorem partialSumProcess_lt_of_one_le_of_lt_walkCrossingTime {Y : ℕ → Ω → ℝ} {u : ℝ} {k : ℕ}
    {ω : Ω} (hk1 : 1 ≤ k) (hk : (k : WithTop ℕ) < walkCrossingTime Y u ω) :
    partialSumProcess Y k ω < u := by
  rw [walkCrossingTime_eq_hittingAfter_one, natCast_eq_some] at hk
  exact not_le.mp (notMem_of_lt_hittingAfter hk hk1)

/-- When `0 < u`, for every index `k : ℕ` (including `k = 0`) strictly prior to
`walkCrossingTime Y u ω`, `partialSumProcess Y k ω < u`. -/
theorem partialSumProcess_lt_of_lt_walkCrossingTime {Y : ℕ → Ω → ℝ} {u : ℝ} {k : ℕ} {ω : Ω}
    (hu : 0 < u) (hk : (k : WithTop ℕ) < walkCrossingTime Y u ω) :
    partialSumProcess Y k ω < u := by
  rw [walkCrossingTime_eq_hittingAfter_of_pos Y hu, natCast_eq_some] at hk
  exact not_le.mp (notMem_of_lt_hittingAfter hk (Nat.zero_le k))

end WalkCrossingBasic

section WalkCrossingDriftBounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

private lemma integrable_and_pos_upper_of_ae_mem_Icc {Y : ℕ → Ω → ℝ} {a b : ℝ}
    (hY : ∀ i, Measurable (Y i)) (hμ : 0 < ∫ ω, Y 0 ω ∂P) (hbdd : ∀ᵐ ω ∂P, Y 0 ω ∈ Set.Icc a b) :
    Integrable (Y 0) P ∧ a ≤ b ∧ 0 < b := by
  have hint : Integrable (Y 0) P := by
    refine Integrable.of_bound (hY 0).aestronglyMeasurable (max |a| |b|) ?_
    filter_upwards [hbdd] with ω hω
    rw [Real.norm_eq_abs]
    rcases abs_cases (Y 0 ω) with ⟨hval, _⟩ | ⟨hval, _⟩
    · rw [hval]; exact hω.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))
    · rw [hval]; exact (neg_le_neg hω.1).trans ((neg_le_abs a).trans (le_max_left |a| |b|))
  have hae_neBot : (ae P).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P)
  obtain ⟨ω₀, hω₀⟩ := hbdd.exists
  have hle_b : ∫ ω, Y 0 ω ∂P ≤ b := by
    simpa using integral_mono_ae hint (integrable_const b) (hbdd.mono fun _ hω ↦ hω.2)
  exact ⟨hint, hω₀.1.trans hω₀.2, hμ.trans_le hle_b⟩

omit [IsProbabilityMeasure P] in
private lemma ae_all_mem_Icc_of_identDistrib {Y : ℕ → Ω → ℝ} {a b : ℝ}
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hbdd : ∀ᵐ ω ∂P, Y 0 ω ∈ Set.Icc a b) :
    ∀ᵐ ω ∂P, ∀ i : ℕ, Y i ω ∈ Set.Icc a b :=
  ae_all_iff.mpr fun i ↦
    (hident i).symm.ae_snd (p := fun x ↦ x ∈ Set.Icc a b) measurableSet_Icc hbdd

private lemma stoppedValue_min_walkCrossingTime_lt_add {Y : ℕ → Ω → ℝ} {a b u : ℝ}
    (hu : 0 < u) (hb : 0 < b) (N : ℕ) {ω : Ω} (hω : ∀ i : ℕ, Y i ω ∈ Set.Icc a b) :
    stoppedValue (partialSumProcess Y) (fun ω' ↦ min (walkCrossingTime Y u ω') N) ω < u + b := by
  by_cases hle : walkCrossingTime Y u ω ≤ (N : WithTop ℕ)
  · have hmin : min (walkCrossingTime Y u ω) (N : WithTop ℕ) = walkCrossingTime Y u ω :=
      min_eq_left hle
    have hfin : walkCrossingTime Y u ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
    have h1 : (1 : WithTop ℕ) ≤ walkCrossingTime Y u ω := one_le_walkCrossingTime Y u ω
    lift walkCrossingTime Y u ω to ℕ using hfin with k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp
      (WithTop.coe_le_coe.mp h1))
    have hm_lt : (m : WithTop ℕ) < walkCrossingTime Y u ω :=
      hk ▸ WithTop.coe_lt_coe.mpr (Nat.lt_succ_self m)
    have hSm : partialSumProcess Y m ω < u := partialSumProcess_lt_of_lt_walkCrossingTime hu hm_lt
    have hYm : Y m ω ≤ b := (hω m).2
    have hval : stoppedValue (partialSumProcess Y)
        (fun ω' ↦ min (walkCrossingTime Y u ω') N) ω = partialSumProcess Y (m + 1) ω := by
      change partialSumProcess Y (min (walkCrossingTime Y u ω) (N : WithTop ℕ)).untopA ω =
        partialSumProcess Y (m + 1) ω
      rw [← hk, hmin]; rfl
    rw [hval, partialSumProcess_succ]; linarith
  · have hlt : (N : WithTop ℕ) < walkCrossingTime Y u ω := not_le.mp hle
    have hSN : partialSumProcess Y N ω < u := partialSumProcess_lt_of_lt_walkCrossingTime hu hlt
    have hval : stoppedValue (partialSumProcess Y)
        (fun ω' ↦ min (walkCrossingTime Y u ω') N) ω = partialSumProcess Y N ω := by
      change partialSumProcess Y (min (walkCrossingTime Y u ω) (N : WithTop ℕ)).untopA ω =
        partialSumProcess Y N ω
      rw [min_eq_right hlt.le]; rfl
    rw [hval]; linarith

private lemma lintegral_walkCrossingTime_le_ofReal {Y : ℕ → Ω → ℝ} {a b u : ℝ}
    (hY : ∀ i, Measurable (Y i)) (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hμ : 0 < ∫ ω, Y 0 ω ∂P)
    (hbdd : ∀ᵐ ω ∂P, Y 0 ω ∈ Set.Icc a b) (hu : 0 < u) :
    ∫⁻ ω, ENat.toENNReal (walkCrossingTime Y u ω) ∂P ≤
      ENNReal.ofReal ((u + b) / ∫ ω, Y 0 ω ∂P) := by
  obtain ⟨hY0_int, -, hb_pos⟩ := integrable_and_pos_upper_of_ae_mem_Icc hY hμ hbdd
  have hae_all := ae_all_mem_Icc_of_identDistrib hident hbdd
  have hτ : IsStoppingTime (prefixFiltration Y hY) (walkCrossingTime Y u) :=
    isStoppingTime_walkCrossingTime hY u
  have hN_le : ∀ N : ℕ,
      ∫⁻ ω, ENat.toENNReal (min (walkCrossingTime Y u ω) (N : WithTop ℕ)) ∂P ≤
        ENNReal.ofReal ((u + b) / ∫ ω, Y 0 ω ∂P) := by
    intro N
    have hτN : IsStoppingTime (prefixFiltration Y hY)
        (fun ω ↦ min (walkCrossingTime Y u ω) (N : WithTop ℕ)) := hτ.min_const N
    have hτN_bdd : ∀ ω, min (walkCrossingTime Y u ω) (N : WithTop ℕ) ≤ (N : WithTop ℕ) :=
      fun _ ↦ min_le_right _ _
    have hτN_lt : ∫⁻ ω, ENat.toENNReal (min (walkCrossingTime Y u ω) (N : WithTop ℕ)) ∂P < ⊤ := by
      calc ∫⁻ ω, ENat.toENNReal (min (walkCrossingTime Y u ω) (N : WithTop ℕ)) ∂P
          ≤ ∫⁻ _, (N : ℝ≥0∞) ∂P := lintegral_mono fun ω ↦ by
            rw [← ENat.toENNReal_coe N]
            exact ENat.toENNReal_mono (hτN_bdd ω)
        _ = (N : ℝ≥0∞) := by simp
        _ < ⊤ := ENNReal.natCast_lt_top N
    have hwald := integral_stoppedValue_partialSumProcess_of_iIndepFun hY hindep hident hY0_int
      hτN hτN_lt.ne
    have hS_int := integrable_stoppedValue_partialSumProcess_of_iIndepFun hY hindep hident hY0_int
      hτN hτN_lt.ne
    have hS_le : ∫ ω, stoppedValue (partialSumProcess Y)
        (fun ω' ↦ min (walkCrossingTime Y u ω') (N : WithTop ℕ)) ω ∂P ≤ u + b := by
      calc ∫ ω, stoppedValue (partialSumProcess Y)
              (fun ω' ↦ min (walkCrossingTime Y u ω') (N : WithTop ℕ)) ω ∂P
          ≤ ∫ _, (u + b) ∂P := integral_mono_ae hS_int (integrable_const (u + b))
              (hae_all.mono fun ω hω ↦
                (stoppedValue_min_walkCrossingTime_lt_add hu hb_pos N hω).le)
        _ = u + b := by simp
    have htoReal_le :
        (∫⁻ ω, ENat.toENNReal (min (walkCrossingTime Y u ω) (N : WithTop ℕ)) ∂P).toReal ≤
          (u + b) / ∫ ω, Y 0 ω ∂P := by
      rw [le_div_iff₀ hμ, mul_comm]
      exact hwald.symm.trans_le hS_le
    rw [← ENNReal.ofReal_toReal hτN_lt.ne]
    exact ENNReal.ofReal_le_ofReal htoReal_le
  exact le_of_tendsto (hτ.tendsto_lintegral_min_toENNReal P) (Eventually.of_forall hN_le)

/-- For mutually independent, identically distributed increments bounded almost surely in `[a, b]`
with positive expectation `0 < ∫ ω, Y 0 ω ∂P`, the positive-time crossing `walkCrossingTime Y u`
has finite expectation for every `0 < u`. -/
theorem lintegral_walkCrossingTime_lt_top {Y : ℕ → Ω → ℝ} {a b u : ℝ}
    (hY : ∀ i, Measurable (Y i)) (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hμ : 0 < ∫ ω, Y 0 ω ∂P)
    (hbdd : ∀ᵐ ω ∂P, Y 0 ω ∈ Set.Icc a b) (hu : 0 < u) :
    ∫⁻ ω, ENat.toENNReal (walkCrossingTime Y u ω) ∂P < ⊤ :=
  (lintegral_walkCrossingTime_le_ofReal hY hindep hident hμ hbdd hu).trans_lt ENNReal.ofReal_lt_top

/-- Under positive drift `0 < ∫ ω, Y 0 ω ∂P` and almost-surely bounded i.i.d. increments in
`[a, b]`, `walkCrossingTime Y u` is `P`-almost everywhere finite for every `0 < u`. -/
theorem ae_walkCrossingTime_ne_top {Y : ℕ → Ω → ℝ} {a b u : ℝ}
    (hY : ∀ i, Measurable (Y i)) (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hμ : 0 < ∫ ω, Y 0 ω ∂P)
    (hbdd : ∀ᵐ ω ∂P, Y 0 ω ∈ Set.Icc a b) (hu : 0 < u) :
    ∀ᵐ ω ∂P, walkCrossingTime Y u ω ≠ ⊤ :=
  (isStoppingTime_walkCrossingTime hY u).ae_ne_top_of_lintegral_toENNReal_ne_top
    (lintegral_walkCrossingTime_lt_top hY hindep hident hμ hbdd hu).ne

/-- Under positive drift `0 < ∫ ω, Y 0 ω ∂P` and almost-surely bounded i.i.d. increments in
`[a, b]`, the stopped partial sum at `walkCrossingTime Y u` is `P`-integrable for every `0 < u`. -/
theorem integrable_stoppedValue_walkCrossingTime {Y : ℕ → Ω → ℝ} {a b u : ℝ}
    (hY : ∀ i, Measurable (Y i)) (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hμ : 0 < ∫ ω, Y 0 ω ∂P)
    (hbdd : ∀ᵐ ω ∂P, Y 0 ω ∈ Set.Icc a b) (hu : 0 < u) :
    Integrable (stoppedValue (partialSumProcess Y) (walkCrossingTime Y u)) P :=
  integrable_stoppedValue_partialSumProcess_of_iIndepFun hY hindep hident
    (integrable_and_pos_upper_of_ae_mem_Icc hY hμ hbdd).1
    (isStoppingTime_walkCrossingTime hY u)
    (lintegral_walkCrossingTime_lt_top hY hindep hident hμ hbdd hu).ne

/-- **Wald's Identity for Bounded-Increment Walk Crossing Times.** Under positive drift
`0 < ∫ ω, Y 0 ω ∂P` and almost-surely bounded i.i.d. increments in `[a, b]`, for every `0 < u`,
`∫ ω, stoppedValue (partialSumProcess Y) (walkCrossingTime Y u) ω ∂P = (∫ Y 0 ∂P) * E[τ_u]`. -/
theorem integral_stoppedValue_walkCrossingTime {Y : ℕ → Ω → ℝ} {a b u : ℝ}
    (hY : ∀ i, Measurable (Y i)) (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hμ : 0 < ∫ ω, Y 0 ω ∂P)
    (hbdd : ∀ᵐ ω ∂P, Y 0 ω ∈ Set.Icc a b) (hu : 0 < u) :
    ∫ ω, stoppedValue (partialSumProcess Y) (walkCrossingTime Y u) ω ∂P =
      (∫ ω, Y 0 ω ∂P) * (∫⁻ ω, ENat.toENNReal (walkCrossingTime Y u ω) ∂P).toReal :=
  integral_stoppedValue_partialSumProcess_of_iIndepFun hY hindep hident
    (integrable_and_pos_upper_of_ae_mem_Icc hY hμ hbdd).1
    (isStoppingTime_walkCrossingTime hY u)
    (lintegral_walkCrossingTime_lt_top hY hindep hident hμ hbdd hu).ne

/-- **Two-sided expectation bounds for `walkCrossingTime` (real form).** Under positive drift
`0 < ∫ ω, Y 0 ω ∂P` and almost-surely bounded i.i.d. increments in `[a, b]`, for every `0 < u`,
`u / μ ≤ E[τ_u] ≤ (u + b) / μ` where `μ = ∫ ω, Y 0 ω ∂P`. -/
theorem walkCrossingTime_expectation_bounds {Y : ℕ → Ω → ℝ} {a b u : ℝ}
    (hY : ∀ i, Measurable (Y i)) (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hμ : 0 < ∫ ω, Y 0 ω ∂P)
    (hbdd : ∀ᵐ ω ∂P, Y 0 ω ∈ Set.Icc a b) (hu : 0 < u) :
    u / (∫ ω, Y 0 ω ∂P) ≤ (∫⁻ ω, ENat.toENNReal (walkCrossingTime Y u ω) ∂P).toReal ∧
      (∫⁻ ω, ENat.toENNReal (walkCrossingTime Y u ω) ∂P).toReal ≤
        (u + b) / (∫ ω, Y 0 ω ∂P) := by
  obtain ⟨-, -, hb_pos⟩ := integrable_and_pos_upper_of_ae_mem_Icc hY hμ hbdd
  have hS_int := integrable_stoppedValue_walkCrossingTime hY hindep hident hμ hbdd hu
  have hwald := integral_stoppedValue_walkCrossingTime hY hindep hident hμ hbdd hu
  have hu_le_S : u ≤ ∫ ω, stoppedValue (partialSumProcess Y) (walkCrossingTime Y u) ω ∂P := by
    simpa using integral_mono_ae (integrable_const u) hS_int
      ((ae_walkCrossingTime_ne_top hY hindep hident hμ hbdd hu).mono fun _ hfin ↦
        stoppedValue_ge_of_walkCrossingTime_ne_top hfin)
  have hlow : u / (∫ ω, Y 0 ω ∂P) ≤
      (∫⁻ ω, ENat.toENNReal (walkCrossingTime Y u ω) ∂P).toReal := by
    rw [div_le_iff₀ hμ, mul_comm]; exact hu_le_S.trans_eq hwald
  have hhigh_enn := lintegral_walkCrossingTime_le_ofReal hY hindep hident hμ hbdd hu
  have hhigh : (∫⁻ ω, ENat.toENNReal (walkCrossingTime Y u ω) ∂P).toReal ≤
      (u + b) / (∫ ω, Y 0 ω ∂P) := by
    have hnn : 0 ≤ (u + b) / (∫ ω, Y 0 ω ∂P) := div_nonneg (by linarith) hμ.le
    simpa [ENNReal.toReal_ofReal hnn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hhigh_enn
  exact ⟨hlow, hhigh⟩

/-- **Two-sided expectation bounds for `walkCrossingTime` (`ℝ≥0∞` form).** -/
theorem lintegral_walkCrossingTime_bounds {Y : ℕ → Ω → ℝ} {a b u : ℝ}
    (hY : ∀ i, Measurable (Y i)) (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hμ : 0 < ∫ ω, Y 0 ω ∂P)
    (hbdd : ∀ᵐ ω ∂P, Y 0 ω ∈ Set.Icc a b) (hu : 0 < u) :
    ENNReal.ofReal (u / ∫ ω, Y 0 ω ∂P) ≤ ∫⁻ ω, ENat.toENNReal (walkCrossingTime Y u ω) ∂P ∧
      ∫⁻ ω, ENat.toENNReal (walkCrossingTime Y u ω) ∂P ≤
        ENNReal.ofReal ((u + b) / ∫ ω, Y 0 ω ∂P) := by
  have hlt_top := lintegral_walkCrossingTime_lt_top hY hindep hident hμ hbdd hu
  have hlow_real := (walkCrossingTime_expectation_bounds hY hindep hident hμ hbdd hu).1
  refine ⟨?_, lintegral_walkCrossingTime_le_ofReal hY hindep hident hμ hbdd hu⟩
  rw [← ENNReal.ofReal_toReal hlt_top.ne]; exact ENNReal.ofReal_le_ofReal hlow_real

/-- **First-order asymptotic expectation of `walkCrossingTime`.** Under positive drift
`0 < ∫ ω, Y 0 ω ∂P` and almost-surely bounded i.i.d. increments in `[a, b]`,
`E[τ_u] / u → 1 / ∫ ω, Y 0 ω ∂P` as `u → ∞`. -/
theorem tendsto_walkCrossingTime_expectation_div {Y : ℕ → Ω → ℝ} {a b : ℝ}
    (hY : ∀ i, Measurable (Y i)) (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hμ : 0 < ∫ ω, Y 0 ω ∂P)
    (hbdd : ∀ᵐ ω ∂P, Y 0 ω ∈ Set.Icc a b) :
    Tendsto (fun u : ℝ ↦ (∫⁻ ω, ENat.toENNReal (walkCrossingTime Y u ω) ∂P).toReal / u)
      atTop (𝓝 (1 / ∫ ω, Y 0 ω ∂P)) := by
  let μ : ℝ := ∫ ω, Y 0 ω ∂P
  have hup_lim : Tendsto (fun u : ℝ ↦ 1 / μ + (b / μ) * u⁻¹) atTop (𝓝 (1 / μ)) := by
    simpa using (tendsto_const_nhds (x := 1 / μ)).add
      ((tendsto_const_nhds (x := b / μ)).mul tendsto_inv_atTop_zero)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with u hu
    have hlow := (walkCrossingTime_expectation_bounds hY hindep hident hμ hbdd hu).1
    calc 1 / μ = (u / μ) / u := by field_simp [hu.ne', hμ.ne']
      _ ≤ (∫⁻ ω, ENat.toENNReal (walkCrossingTime Y u ω) ∂P).toReal / u :=
          div_le_div_of_nonneg_right hlow hu.le
  · filter_upwards [eventually_gt_atTop 0] with u hu
    have hhigh := (walkCrossingTime_expectation_bounds hY hindep hident hμ hbdd hu).2
    calc (∫⁻ ω, ENat.toENNReal (walkCrossingTime Y u ω) ∂P).toReal / u
        ≤ ((u + b) / μ) / u := div_le_div_of_nonneg_right hhigh hu.le
      _ = 1 / μ + (b / μ) * u⁻¹ := by field_simp [hu.ne', hμ.ne']

end WalkCrossingDriftBounds

end Papers.arxiv_2602_05272
