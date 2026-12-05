module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Kobayashi, Masakiyo Miyazawa,
   Yutaka Sakuma, "Diffusion limit for the stationary distribution of a history-dependent
   two-level M/M/1 queue", arXiv:2601.02705, https://arxiv.org/abs/2601.02705. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2601_02705.Stationary

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# History-Dependent Two-Level M/M/1 Queue: Stationary Measures and Scaling Law

This module constructs the stationary probability measure on `QueueState`, the diffusion-scaled
queue-length random variable $L / \sqrt{n}$, and its pushforward probability measure $\nu^{(n)}$
on $\mathbb{R}$ (`arXiv:2601.02705`), together with partition integration identities and exponential
and first-moment integrability criteria.

## Main declarations

- `Papers.«arxiv-2601.02705».stationaryMeasure`: counting-measure density realization of
  `stationaryPi`.
- `Papers.«arxiv-2601.02705».stationaryProbMeasure`: `ProbabilityMeasure (QueueState ℓd ℓu)`.
- `Papers.«arxiv-2601.02705».scaledQueueLengthRV`,
  `Papers.«arxiv-2601.02705».scaledQueueLengthMeasure`,
  `Papers.«arxiv-2601.02705».scaledQueueLengthProbMeasure`: diffusion-scaled queue length
  $L / \sqrt{n}$ and its probability law $\nu^{(n)}$ on $\mathbb{R}$.
- `Papers.«arxiv-2601.02705».setIntegral_stationaryMeasure_S11Set`,
  `Papers.«arxiv-2601.02705».setIntegral_stationaryMeasure_S21Set`,
  `Papers.«arxiv-2601.02705».setIntegral_stationaryMeasure_S12Set`,
  `Papers.«arxiv-2601.02705».setIntegral_stationaryMeasure_S22Set`,
  `Papers.«arxiv-2601.02705».integral_stationaryMeasure_eq_sum_setIntegrals`: regionwise
  expectation decomposition over $S_{1,1}, S_{2,1}, S_{1,2}, S_{2,2}$.
- `Papers.«arxiv-2601.02705».integrable_exp_level_stationaryMeasure_iff`,
  `Papers.«arxiv-2601.02705».integrable_exp_scaledQueueLengthMeasure_iff`,
  `Papers.«arxiv-2601.02705».integrable_level_stationaryMeasure`,
  `Papers.«arxiv-2601.02705».integrable_id_scaledQueueLengthMeasure`: exponential-moment and
  first-moment integrability criteria.

## Source correspondence

- Section 2 and Section 3 (`\nu^{(n)}(E) = \mathbb{P}(L^{(n)}/\sqrt{n} \in E)`):
  `stationaryMeasure`, `stationaryProbMeasure`, `scaledQueueLengthRV`,
  `scaledQueueLengthMeasure`, `scaledQueueLengthProbMeasure`.
- Section 4 and Section 5 expectation decompositions: `setIntegral_stationaryMeasure_S11Set`,
  `setIntegral_stationaryMeasure_S21Set`, `setIntegral_stationaryMeasure_S12Set`,
  `setIntegral_stationaryMeasure_S22Set`, `integral_stationaryMeasure_eq_sum_setIntegrals`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_02705

open Filter Finset MeasureTheory Set
open scoped Topology

private lemma measurable_of_queueState {α : Type*} [MeasurableSpace α] {ℓd ℓu : ℕ}
    (f : QueueState ℓd ℓu → α) : Measurable f := fun _ _ ↦ trivial

private lemma measurableSet_of_queueState {ℓd ℓu : ℕ} (s : Set (QueueState ℓd ℓu)) :
    MeasurableSet s := trivial

/-- Stationary measure on `QueueState ℓd ℓu` defined as counting measure with density
`ENNReal.ofReal ∘ stationaryPi`. -/
noncomputable def stationaryMeasure (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) :
    Measure (QueueState ℓd ℓu) :=
  Measure.count.withDensity (fun x ↦ ENNReal.ofReal (stationaryPi ℓd ℓu lam1 lam2 mu1 mu2 x))

lemma stationaryMeasure_apply_singleton (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ)
    (x : QueueState ℓd ℓu) :
    stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2 {x} =
      ENNReal.ofReal (stationaryPi ℓd ℓu lam1 lam2 mu1 mu2 x) := by
  rw [stationaryMeasure, withDensity_apply _ (measurableSet_singleton x),
    Measure.restrict_singleton, Measure.count_singleton x, one_smul, lintegral_dirac]

lemma stationaryMeasure_singleton_real {ℓd ℓu : ℕ} (hℓd : 0 < ℓd)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1)
    (x : QueueState ℓd ℓu) :
    (stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2).real {x} =
      stationaryPi ℓd ℓu lam1 lam2 mu1 mu2 x := by
  rw [measureReal_def, stationaryMeasure_apply_singleton,
    ENNReal.toReal_ofReal (stationaryPi_nonneg hℓd hlam1 hlam2 hmu1 hmu2 hr2 x)]

/-- `stationaryMeasure` is a probability measure under the stability condition $\rho_2 < 1$. -/
theorem isProbabilityMeasure_stationaryMeasure {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) :
    IsProbabilityMeasure (stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2) := by
  refine ⟨?_⟩
  rw [stationaryMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_count]
  have hsum := hasSum_stationaryPi hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2
  have hnn : ∀ x : QueueState ℓd ℓu, 0 ≤ stationaryPi ℓd ℓu lam1 lam2 mu1 mu2 x :=
    stationaryPi_nonneg hℓd hlam1 hlam2 hmu1 hmu2 hr2
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable, hsum.tsum_eq, ENNReal.ofReal_one]

/-- Stationary distribution packaged as a `ProbabilityMeasure (QueueState ℓd ℓu)`. -/
noncomputable def stationaryProbMeasure (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ)
    (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu) (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) :
    ProbabilityMeasure (QueueState ℓd ℓu) :=
  ⟨stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2,
    isProbabilityMeasure_stationaryMeasure hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2⟩

/-- Diffusion-scaled queue length random variable $x \mapsto \ell / \sqrt{n}$. -/
noncomputable def scaledQueueLengthRV (n : ℕ) {ℓd ℓu : ℕ} (x : QueueState ℓd ℓu) : ℝ :=
  (x.level : ℝ) / Real.sqrt n

lemma scaledQueueLengthRV_def (n : ℕ) {ℓd ℓu : ℕ} (x : QueueState ℓd ℓu) :
    scaledQueueLengthRV n x = (x.level : ℝ) / Real.sqrt n := rfl

lemma measurable_scaledQueueLengthRV (n ℓd ℓu : ℕ) :
    Measurable (scaledQueueLengthRV n (ℓd := ℓd) (ℓu := ℓu)) := measurable_of_queueState _

lemma scaledQueueLengthRV_nonneg (n : ℕ) {ℓd ℓu : ℕ} (x : QueueState ℓd ℓu) :
    0 ≤ scaledQueueLengthRV n x :=
  div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

/-- Law of the diffusion-scaled queue length $L / \sqrt{n}$ under the stationary measure. -/
noncomputable def scaledQueueLengthMeasure (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) : Measure ℝ :=
  (stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2).map (scaledQueueLengthRV n)

lemma scaledQueueLengthMeasure_def (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) :
    scaledQueueLengthMeasure n ℓd ℓu lam1 lam2 mu1 mu2 =
      (stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2).map (scaledQueueLengthRV n) := rfl

theorem isProbabilityMeasure_scaledQueueLengthMeasure (n : ℕ) {ℓd ℓu : ℕ}
    (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu) {lam1 lam2 mu1 mu2 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hmu1 : 0 < mu1) (hmu2 : 0 < mu2)
    (hr2 : rho2 lam2 mu2 < 1) :
    IsProbabilityMeasure (scaledQueueLengthMeasure n ℓd ℓu lam1 lam2 mu1 mu2) := by
  have hprob : IsProbabilityMeasure (stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2) :=
    isProbabilityMeasure_stationaryMeasure hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2
  rw [scaledQueueLengthMeasure_def]; exact inferInstance

/-- Law of the diffusion-scaled queue length $L / \sqrt{n}$ packaged as a
`ProbabilityMeasure ℝ`. -/
noncomputable def scaledQueueLengthProbMeasure (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ)
    (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu) (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) :
    ProbabilityMeasure ℝ :=
  ⟨scaledQueueLengthMeasure n ℓd ℓu lam1 lam2 mu1 mu2,
    isProbabilityMeasure_scaledQueueLengthMeasure n hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2⟩

@[simp]
lemma coe_scaledQueueLengthProbMeasure (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ)
    (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu) (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) :
    ((scaledQueueLengthProbMeasure n ℓd ℓu lam1 lam2 mu1 mu2
        hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2 : ProbabilityMeasure ℝ) : Measure ℝ) =
      scaledQueueLengthMeasure n ℓd ℓu lam1 lam2 mu1 mu2 := rfl

/-- The scaled stationary queue length measure assigns zero mass to $(-\infty, 0)$. -/
theorem scaledQueueLengthMeasure_Iio_zero (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) :
    scaledQueueLengthMeasure n ℓd ℓu lam1 lam2 mu1 mu2 (Set.Iio 0) = 0 := by
  rw [scaledQueueLengthMeasure_def, Measure.map_apply (measurable_scaledQueueLengthRV n ℓd ℓu)
    measurableSet_Iio]
  have hemp : scaledQueueLengthRV n (ℓd := ℓd) (ℓu := ℓu) ⁻¹' Set.Iio 0 = ∅ := by
    ext x; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
    exact scaledQueueLengthRV_nonneg n x
  rw [hemp, measure_empty]

/-- Integrability under `stationaryMeasure` in terms of norm-weighted summability. -/
theorem integrable_stationaryMeasure_iff {ℓd ℓu : ℕ} (hℓd : 0 < ℓd)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1)
    (g : QueueState ℓd ℓu → ℝ) :
    Integrable g (stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2) ↔
      Summable (fun x ↦ stationaryPi ℓd ℓu lam1 lam2 mu1 mu2 x * ‖g x‖) := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal (stationaryPi ℓd ℓu lam1 lam2 mu1 mu2 x)) :=
    measurable_of_queueState _
  have hlt : ∀ᵐ x ∂Measure.count,
      ENNReal.ofReal (stationaryPi ℓd ℓu lam1 lam2 mu1 mu2 x) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [stationaryMeasure, integrable_withDensity_iff_integrable_smul' hm hlt, integrable_count_iff]
  refine iff_of_eq (congrArg Summable (funext fun x ↦ ?_))
  have hnn := stationaryPi_nonneg hℓd hlam1 hlam2 hmu1 hmu2 hr2 x
  rw [ENNReal.toReal_ofReal hnn, smul_eq_mul, norm_mul, Real.norm_of_nonneg hnn]

/-- Integrability under `stationaryMeasure` is equivalent to summability of the
`stationaryPi`-weighted sequence. -/
theorem integrable_stationaryMeasure_iff_summable {ℓd ℓu : ℕ} (hℓd : 0 < ℓd)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1)
    (g : QueueState ℓd ℓu → ℝ) :
    Integrable g (stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2) ↔
      Summable (fun x ↦ stationaryPi ℓd ℓu lam1 lam2 mu1 mu2 x * g x) := by
  rw [integrable_stationaryMeasure_iff hℓd hlam1 hlam2 hmu1 hmu2 hr2 g]
  trans Summable (fun x ↦ |stationaryPi ℓd ℓu lam1 lam2 mu1 mu2 x * g x|)
  · refine iff_of_eq (congrArg Summable (funext fun x ↦ ?_))
    have hnn := stationaryPi_nonneg hℓd hlam1 hlam2 hmu1 hmu2 hr2 x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
  · exact summable_abs_iff

/-- Expectation under `stationaryMeasure` equals the infinite sum weighted by `stationaryPi`. -/
theorem integral_stationaryMeasure_eq_tsum {ℓd ℓu : ℕ} (hℓd : 0 < ℓd)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1)
    (g : QueueState ℓd ℓu → ℝ) :
    (∫ x, g x ∂(stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2)) =
      ∑' x : QueueState ℓd ℓu, stationaryPi ℓd ℓu lam1 lam2 mu1 mu2 x * g x := by
  by_cases hg : Integrable g (stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2)
  · rw [integral_countable hg]
    exact tsum_congr fun x ↦ by
      rw [stationaryMeasure_singleton_real hℓd hlam1 hlam2 hmu1 hmu2 hr2 x, smul_eq_mul]
  · have hns : ¬ Summable (fun x ↦ stationaryPi ℓd ℓu lam1 lam2 mu1 mu2 x * g x) := by
      rwa [← integrable_stationaryMeasure_iff_summable hℓd hlam1 hlam2 hmu1 hmu2 hr2 g]
    rw [integral_undef hg, tsum_eq_zero_of_not_summable hns]

private lemma setIntegral_stationaryMeasure_split {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1)
    (S : Set (QueueState ℓd ℓu)) (g : QueueState ℓd ℓu → ℝ)
    (hs : Summable (fun x ↦ stationaryPi ℓd ℓu lam1 lam2 mu1 mu2 x * S.indicator g x)) :
    (∫ x in S, g x ∂(stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2)) =
      (∑ ℓ ∈ (range ℓd).attach, stationaryPi ℓd ℓu lam1 lam2 mu1 mu2
          (QueueState.mk1 ℓ.1 (le_trans (mem_range.mp ℓ.2).le hℓ.le)) *
          S.indicator g (QueueState.mk1 ℓ.1 (le_trans (mem_range.mp ℓ.2).le hℓ.le))) +
        (∑ ℓ ∈ (Finset.Icc ℓd ℓu).attach, stationaryPi ℓd ℓu lam1 lam2 mu1 mu2
          (QueueState.mk1 ℓ.1 (Finset.mem_Icc.mp ℓ.2).2) *
          S.indicator g (QueueState.mk1 ℓ.1 (Finset.mem_Icc.mp ℓ.2).2)) +
        (∑ ℓ ∈ (Finset.Icc ℓd ℓu).attach, stationaryPi ℓd ℓu lam1 lam2 mu1 mu2
          (QueueState.mk2 ℓ.1 (Finset.mem_Icc.mp ℓ.2).1) *
          S.indicator g (QueueState.mk2 ℓ.1 (Finset.mem_Icc.mp ℓ.2).1)) +
        ∑' m : ℕ, stationaryPi ℓd ℓu lam1 lam2 mu1 mu2
          (QueueState.mk2 (ℓu + 1 + m) (by omega)) *
          S.indicator g (QueueState.mk2 (ℓu + 1 + m) (by omega)) := by
  rw [← integral_indicator (measurableSet_of_queueState S),
    integral_stationaryMeasure_eq_tsum hℓd hlam1 hlam2 hmu1 hmu2 hr2, tsum_queueState_eq hℓ.le hs]

/-- Expectation over $S_{1,1}$ for functions of queue level `h x.level`. -/
theorem setIntegral_stationaryMeasure_S11Set {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) (h : ℕ → ℝ) :
    (∫ x in S11Set ℓd ℓu, h x.level ∂(stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2)) =
      ∑ ℓ ∈ range ℓd, (rho1 lam1 mu1) ^ ℓ * piZero ℓd ℓu lam1 lam2 mu1 mu2 * h ℓ := by
  have hz : ∀ m : ℕ, stationaryPi ℓd ℓu lam1 lam2 mu1 mu2
      (QueueState.mk2 (ℓu + 1 + m) (by omega)) * (S11Set ℓd ℓu).indicator (fun y ↦ h y.level)
        (QueueState.mk2 (ℓu + 1 + m) (by omega)) = 0 := fun m ↦ by
    rw [indicator_of_notMem (fun hm ↦ by cases ((mem_S11Set).mp hm).1), mul_zero]
  have h12 : ∑ ℓ ∈ (Finset.Icc ℓd ℓu).attach, stationaryPi ℓd ℓu lam1 lam2 mu1 mu2
      (QueueState.mk2 ℓ.1 (Finset.mem_Icc.mp ℓ.2).1) * (S11Set ℓd ℓu).indicator (fun y ↦ h y.level)
        (QueueState.mk2 ℓ.1 (Finset.mem_Icc.mp ℓ.2).1) = 0 := sum_eq_zero fun ℓ _ ↦ by
    rw [indicator_of_notMem (fun hm ↦ by cases ((mem_S11Set).mp hm).1), mul_zero]
  have h21 : ∑ ℓ ∈ (Finset.Icc ℓd ℓu).attach, stationaryPi ℓd ℓu lam1 lam2 mu1 mu2
      (QueueState.mk1 ℓ.1 (Finset.mem_Icc.mp ℓ.2).2) * (S11Set ℓd ℓu).indicator (fun y ↦ h y.level)
        (QueueState.mk1 ℓ.1 (Finset.mem_Icc.mp ℓ.2).2) = 0 := sum_eq_zero fun ℓ _ ↦ by
    rw [indicator_of_notMem (fun hm ↦
      Nat.not_lt.mpr (Finset.mem_Icc.mp ℓ.2).1 ((mem_S11Set).mp hm).2), mul_zero]
  rw [setIntegral_stationaryMeasure_split hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2 _ _
    ((summable_queueState_iff hℓ.le _).mpr (summable_zero.congr fun m ↦ (hz m).symm)),
    tsum_congr hz, tsum_zero, h12, h21, add_zero, add_zero, add_zero,
    sum_congr rfl fun ℓ _ ↦ by
      rw [indicator_of_mem ((mem_S11Set).mpr ⟨rfl, mem_range.mp ℓ.2⟩),
        stationaryPi_mk1_lt _ _ _ _ (mem_range.mp ℓ.2), QueueState.mk1_level],
    sum_attach (range ℓd) (fun ℓ ↦ (rho1 lam1 mu1) ^ ℓ * piZero ℓd ℓu lam1 lam2 mu1 mu2 * h ℓ)]

/-- Expectation over $S_{2,1}$ for functions of queue level `h x.level`. -/
theorem setIntegral_stationaryMeasure_S21Set {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) (h : ℕ → ℝ) :
    (∫ x in S21Set ℓd ℓu, h x.level ∂(stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2)) =
      ∑ ℓ ∈ Finset.Icc ℓd ℓu,
        ((phiAux (rho1 lam1 mu1) ℓu - phiAux (rho1 lam1 mu1) (ℓ - 1)) /
          phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1)) * piZero ℓd ℓu lam1 lam2 mu1 mu2 * h ℓ := by
  have hz : ∀ m : ℕ, stationaryPi ℓd ℓu lam1 lam2 mu1 mu2
      (QueueState.mk2 (ℓu + 1 + m) (by omega)) * (S21Set ℓd ℓu).indicator (fun y ↦ h y.level)
        (QueueState.mk2 (ℓu + 1 + m) (by omega)) = 0 := fun m ↦ by
    rw [indicator_of_notMem (fun hm ↦ by cases ((mem_S21Set).mp hm).1), mul_zero]
  have h11 : ∑ ℓ ∈ (range ℓd).attach, stationaryPi ℓd ℓu lam1 lam2 mu1 mu2
      (QueueState.mk1 ℓ.1 (le_trans (mem_range.mp ℓ.2).le hℓ.le)) *
      (S21Set ℓd ℓu).indicator (fun y ↦ h y.level)
        (QueueState.mk1 ℓ.1 (le_trans (mem_range.mp ℓ.2).le hℓ.le)) = 0 := sum_eq_zero fun ℓ _ ↦ by
    rw [indicator_of_notMem (fun hm ↦
      Nat.not_le.mpr (mem_range.mp ℓ.2) ((mem_S21Set).mp hm).2), mul_zero]
  have h12 : ∑ ℓ ∈ (Finset.Icc ℓd ℓu).attach, stationaryPi ℓd ℓu lam1 lam2 mu1 mu2
      (QueueState.mk2 ℓ.1 (Finset.mem_Icc.mp ℓ.2).1) * (S21Set ℓd ℓu).indicator (fun y ↦ h y.level)
        (QueueState.mk2 ℓ.1 (Finset.mem_Icc.mp ℓ.2).1) = 0 := sum_eq_zero fun ℓ _ ↦ by
    rw [indicator_of_notMem (fun hm ↦ by cases ((mem_S21Set).mp hm).1), mul_zero]
  rw [setIntegral_stationaryMeasure_split hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2 _ _
    ((summable_queueState_iff hℓ.le _).mpr (summable_zero.congr fun m ↦ (hz m).symm)),
    tsum_congr hz, tsum_zero, h11, h12, zero_add, add_zero, add_zero,
    sum_congr rfl fun ℓ _ ↦ by
      rw [indicator_of_mem ((mem_S21Set).mpr ⟨rfl, (Finset.mem_Icc.mp ℓ.2).1⟩),
        stationaryPi_mk1_ge _ _ _ _ (Finset.mem_Icc.mp ℓ.2).1, QueueState.mk1_level],
    sum_attach (Finset.Icc ℓd ℓu) fun ℓ ↦
      ((phiAux (rho1 lam1 mu1) ℓu - phiAux (rho1 lam1 mu1) (ℓ - 1)) /
        phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1)) * piZero ℓd ℓu lam1 lam2 mu1 mu2 * h ℓ]

/-- Expectation over $S_{1,2}$ for functions of queue level `h x.level`. -/
theorem setIntegral_stationaryMeasure_S12Set {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) (h : ℕ → ℝ) :
    (∫ x in S12Set ℓd ℓu, h x.level ∂(stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2)) =
      ∑ ℓ ∈ Finset.Icc ℓd ℓu,
        (rho1 lam1 mu1 ^ ℓu / phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1)) *
          ((1 - rho2 lam2 mu2 ^ (ℓ - (ℓd - 1))) / (1 - rho2 lam2 mu2)) *
          rho12 lam1 mu2 * piZero ℓd ℓu lam1 lam2 mu1 mu2 * h ℓ := by
  have hz : ∀ m : ℕ, stationaryPi ℓd ℓu lam1 lam2 mu1 mu2
      (QueueState.mk2 (ℓu + 1 + m) (by omega)) * (S12Set ℓd ℓu).indicator (fun y ↦ h y.level)
        (QueueState.mk2 (ℓu + 1 + m) (by omega)) = 0 := fun m ↦ by
    rw [indicator_of_notMem (fun hm ↦ by
      have hle := ((mem_S12Set).mp hm).2; simp only [QueueState.mk2_level] at hle; omega), mul_zero]
  have h11 : ∑ ℓ ∈ (range ℓd).attach, stationaryPi ℓd ℓu lam1 lam2 mu1 mu2
      (QueueState.mk1 ℓ.1 (le_trans (mem_range.mp ℓ.2).le hℓ.le)) *
      (S12Set ℓd ℓu).indicator (fun y ↦ h y.level)
        (QueueState.mk1 ℓ.1 (le_trans (mem_range.mp ℓ.2).le hℓ.le)) = 0 := sum_eq_zero fun ℓ _ ↦ by
    rw [indicator_of_notMem (fun hm ↦ by cases ((mem_S12Set).mp hm).1), mul_zero]
  have h21 : ∑ ℓ ∈ (Finset.Icc ℓd ℓu).attach, stationaryPi ℓd ℓu lam1 lam2 mu1 mu2
      (QueueState.mk1 ℓ.1 (Finset.mem_Icc.mp ℓ.2).2) * (S12Set ℓd ℓu).indicator (fun y ↦ h y.level)
        (QueueState.mk1 ℓ.1 (Finset.mem_Icc.mp ℓ.2).2) = 0 := sum_eq_zero fun ℓ _ ↦ by
    rw [indicator_of_notMem (fun hm ↦ by cases ((mem_S12Set).mp hm).1), mul_zero]
  rw [setIntegral_stationaryMeasure_split hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2 _ _
    ((summable_queueState_iff hℓ.le _).mpr (summable_zero.congr fun m ↦ (hz m).symm)),
    tsum_congr hz, tsum_zero, h11, h21, zero_add, zero_add, add_zero,
    sum_congr rfl fun ℓ _ ↦ by
      rw [indicator_of_mem ((mem_S12Set).mpr ⟨rfl, (Finset.mem_Icc.mp ℓ.2).2⟩),
        stationaryPi_mk2_le _ _ _ _ _ (Finset.mem_Icc.mp ℓ.2).2, QueueState.mk2_level],
    sum_attach (Finset.Icc ℓd ℓu) (fun ℓ ↦
      (rho1 lam1 mu1 ^ ℓu / phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1)) *
        ((1 - rho2 lam2 mu2 ^ (ℓ - (ℓd - 1))) / (1 - rho2 lam2 mu2)) *
        rho12 lam1 mu2 * piZero ℓd ℓu lam1 lam2 mu1 mu2 * h ℓ)]

/-- Expectation over $S_{2,2}$ for integrable functions of queue level `h x.level`. -/
theorem setIntegral_stationaryMeasure_S22Set {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) {h : ℕ → ℝ}
    (hh : Integrable (fun x : QueueState ℓd ℓu ↦ h x.level)
      (stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2)) :
    (∫ x in S22Set ℓd ℓu, h x.level ∂(stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2)) =
      ∑' m : ℕ,
        (rho1 lam1 mu1 ^ ℓu / phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1)) *
          ((1 - rho2 lam2 mu2 ^ (ℓu - ℓd + 2)) / (1 - rho2 lam2 mu2)) *
          rho12 lam1 mu2 * rho2 lam2 mu2 ^ m * piZero ℓd ℓu lam1 lam2 mu1 mu2 *
          h (ℓu + 1 + m) := by
  have hs_all := (integrable_stationaryMeasure_iff_summable hℓd hlam1 hlam2 hmu1 hmu2 hr2 _).mp hh
  have hs : Summable (fun x ↦ stationaryPi ℓd ℓu lam1 lam2 mu1 mu2 x *
      (S22Set ℓd ℓu).indicator (fun y ↦ h y.level) x) :=
    (summable_queueState_iff hℓ.le _).mpr (((summable_queueState_iff hℓ.le _).mp hs_all).congr
      fun m ↦ by rw [indicator_of_mem ((mem_S22Set).mpr ⟨rfl, by
        simp only [QueueState.mk2_level]; omega⟩)])
  have h11 : ∑ ℓ ∈ (range ℓd).attach, stationaryPi ℓd ℓu lam1 lam2 mu1 mu2
      (QueueState.mk1 ℓ.1 (le_trans (mem_range.mp ℓ.2).le hℓ.le)) *
      (S22Set ℓd ℓu).indicator (fun y ↦ h y.level)
        (QueueState.mk1 ℓ.1 (le_trans (mem_range.mp ℓ.2).le hℓ.le)) = 0 := sum_eq_zero fun ℓ _ ↦ by
    rw [indicator_of_notMem (fun hm ↦ by cases ((mem_S22Set).mp hm).1), mul_zero]
  have h21 : ∑ ℓ ∈ (Finset.Icc ℓd ℓu).attach, stationaryPi ℓd ℓu lam1 lam2 mu1 mu2
      (QueueState.mk1 ℓ.1 (Finset.mem_Icc.mp ℓ.2).2) * (S22Set ℓd ℓu).indicator (fun y ↦ h y.level)
        (QueueState.mk1 ℓ.1 (Finset.mem_Icc.mp ℓ.2).2) = 0 := sum_eq_zero fun ℓ _ ↦ by
    rw [indicator_of_notMem (fun hm ↦ by cases ((mem_S22Set).mp hm).1), mul_zero]
  have h12 : ∑ ℓ ∈ (Finset.Icc ℓd ℓu).attach, stationaryPi ℓd ℓu lam1 lam2 mu1 mu2
      (QueueState.mk2 ℓ.1 (Finset.mem_Icc.mp ℓ.2).1) * (S22Set ℓd ℓu).indicator (fun y ↦ h y.level)
        (QueueState.mk2 ℓ.1 (Finset.mem_Icc.mp ℓ.2).1) = 0 := sum_eq_zero fun ℓ _ ↦ by
    rw [indicator_of_notMem (fun hm ↦
      Nat.not_lt.mpr (Finset.mem_Icc.mp ℓ.2).2 ((mem_S22Set).mp hm).2), mul_zero]
  rw [setIntegral_stationaryMeasure_split hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2 _ _ hs,
    h11, h21, h12, add_zero, zero_add, zero_add]
  exact tsum_congr fun m ↦ by
    rw [indicator_of_mem ((mem_S22Set).mpr ⟨rfl, by simp only [QueueState.mk2_level]; omega⟩),
      stationaryPi_mk2_gt _ _ _ _ (by omega) (by omega), QueueState.mk2_level,
      show ℓu + 1 + m - (ℓu + 1) = m by omega]

/-- Partition decomposition of an expectation under `stationaryMeasure` across the four regions
$S_{1,1}, S_{2,1}, S_{1,2}, S_{2,2}$. -/
theorem integral_stationaryMeasure_eq_sum_setIntegrals {ℓd ℓu : ℕ} {lam1 lam2 mu1 mu2 : ℝ}
    {g : QueueState ℓd ℓu → ℝ} (hg : Integrable g (stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2)) :
    (∫ x, g x ∂(stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2)) =
      (∫ x in S11Set ℓd ℓu, g x ∂(stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2)) +
        (∫ x in S21Set ℓd ℓu, g x ∂(stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2)) +
        (∫ x in S12Set ℓd ℓu, g x ∂(stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2)) +
        (∫ x in S22Set ℓd ℓu, g x ∂(stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2)) := by
  have h1 := setIntegral_union (disjoint_S11Set_S21Set ℓd ℓu)
    (measurableSet_of_queueState (S21Set ℓd ℓu)) hg.integrableOn hg.integrableOn
  have h2 := setIntegral_union ((disjoint_S11Set_S12Set ℓd ℓu).union_left
    (disjoint_S21Set_S12Set ℓd ℓu)) (measurableSet_of_queueState (S12Set ℓd ℓu))
    hg.integrableOn hg.integrableOn
  have h3 := setIntegral_union (((disjoint_S11Set_S22Set ℓd ℓu).union_left
    (disjoint_S21Set_S22Set ℓd ℓu)).union_left (disjoint_S12Set_S22Set ℓd ℓu))
    (measurableSet_of_queueState (S22Set ℓd ℓu)) hg.integrableOn hg.integrableOn
  rw [s11_union_s21_union_s12_union_s22, setIntegral_univ] at h3
  rw [h3, h2, h1]

theorem integrable_scaledQueueLengthMeasure_iff {n ℓd ℓu : ℕ} {lam1 lam2 mu1 mu2 : ℝ}
    {h : ℝ → ℝ}
    (hh : AEStronglyMeasurable h (scaledQueueLengthMeasure n ℓd ℓu lam1 lam2 mu1 mu2)) :
    Integrable h (scaledQueueLengthMeasure n ℓd ℓu lam1 lam2 mu1 mu2) ↔
      Integrable (fun x ↦ h (scaledQueueLengthRV n x))
        (stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2) :=
  integrable_map_measure hh (measurable_scaledQueueLengthRV n ℓd ℓu).aemeasurable

theorem integral_scaledQueueLengthMeasure {n ℓd ℓu : ℕ} {lam1 lam2 mu1 mu2 : ℝ}
    {h : ℝ → ℝ}
    (hh : AEStronglyMeasurable h (scaledQueueLengthMeasure n ℓd ℓu lam1 lam2 mu1 mu2)) :
    (∫ y, h y ∂(scaledQueueLengthMeasure n ℓd ℓu lam1 lam2 mu1 mu2)) =
      ∫ x, h (scaledQueueLengthRV n x) ∂(stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2) :=
  integral_map (measurable_scaledQueueLengthRV n ℓd ℓu).aemeasurable hh

/-- Integrability criterion for the exponential moment $\mathbb{E}[e^{\theta L}]$ under
`stationaryMeasure`. -/
theorem integrable_exp_level_stationaryMeasure_iff {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) (θ : ℝ) :
    Integrable (fun x : QueueState ℓd ℓu ↦ Real.exp (θ * (x.level : ℝ)))
        (stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2) ↔
      rho2 lam2 mu2 * Real.exp θ < 1 := by
  rw [integrable_stationaryMeasure_iff_summable hℓd hlam1 hlam2 hmu1 hmu2 hr2,
    summable_queueState_iff hℓ.le]
  set r2 := rho2 lam2 mu2
  set c := (rho1 lam1 mu1 ^ ℓu / phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1)) *
    ((1 - r2 ^ (ℓu - ℓd + 2)) / (1 - r2)) * rho12 lam1 mu2 *
    piZero ℓd ℓu lam1 lam2 mu1 mu2 * Real.exp (θ * ((ℓu + 1 : ℕ) : ℝ))
  have hc_pos : 0 < c := by
    have hr1_pos : 0 < rho1 lam1 mu1 := div_pos hlam1 hmu1
    have hr2_pos : 0 < r2 := div_pos hlam2 hmu2
    have hr12_pos : 0 < rho12 lam1 mu2 := div_pos hlam1 hmu2
    have hpow : r2 ^ (ℓu - ℓd + 2) < 1 := pow_lt_one₀ hr2_pos.le hr2 (by omega)
    have hpi0 : 0 < piZero ℓd ℓu lam1 lam2 mu1 mu2 := piZero_pos hℓd hlam1 hmu1 hmu2 hr2
    have hexp := Real.exp_pos (θ * ((ℓu + 1 : ℕ) : ℝ))
    have h1 := div_pos (pow_pos hr1_pos ℓu) (phiAux_pos hr1_pos.le (ℓu - ℓd + 1))
    have h2 := div_pos (sub_pos.mpr hpow) (sub_pos.mpr hr2)
    positivity
  have hrew : (fun m : ℕ ↦ stationaryPi ℓd ℓu lam1 lam2 mu1 mu2
      (QueueState.mk2 (ℓu + 1 + m) (by omega)) *
      Real.exp (θ * ((QueueState.mk2 (ℓd := ℓd) (ℓu := ℓu) (ℓu + 1 + m) (by omega)).level : ℝ))) =
      fun m : ℕ ↦ c * (r2 * Real.exp θ) ^ m := by
    ext m
    rw [stationaryPi_mk2_gt lam1 lam2 mu1 mu2 (by omega) (by omega), QueueState.mk2_level,
      show ℓu + 1 + m - (ℓu + 1) = m by omega, Nat.cast_add, mul_add, Real.exp_add,
      show θ * (m : ℝ) = (m : ℝ) * θ by ring, Real.exp_nat_mul, mul_pow]
    dsimp only [c, r2]; ring
  rw [hrew]
  have hiff : Summable (fun m : ℕ ↦ c * (r2 * Real.exp θ) ^ m) ↔
      Summable (fun m : ℕ ↦ (r2 * Real.exp θ) ^ m) :=
    ⟨fun hs ↦ (hs.mul_left c⁻¹).congr fun m ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul], fun hs ↦ hs.mul_left c⟩
  rw [hiff, summable_geometric_iff_norm_lt_one, Real.norm_of_nonneg]
  exact mul_nonneg (div_pos hlam2 hmu2).le (Real.exp_pos θ).le

/-- Integrability criterion for the exponential moment of `scaledQueueLengthRV n` under
`stationaryMeasure`. -/
theorem integrable_exp_scaledQueueLength_stationaryMeasure_iff (n : ℕ)
    {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) (θ : ℝ) :
    Integrable (fun x : QueueState ℓd ℓu ↦ Real.exp (θ * scaledQueueLengthRV n x))
        (stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2) ↔
      rho2 lam2 mu2 * Real.exp (θ / Real.sqrt n) < 1 := by
  have hfun : (fun x : QueueState ℓd ℓu ↦ Real.exp (θ * scaledQueueLengthRV n x)) =
      fun x : QueueState ℓd ℓu ↦ Real.exp ((θ / Real.sqrt n) * (x.level : ℝ)) := by
    ext x; rw [scaledQueueLengthRV_def, mul_div_assoc', div_mul_eq_mul_div]
  rw [hfun]
  exact integrable_exp_level_stationaryMeasure_iff hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2
    (θ / Real.sqrt n)

/-- Integrability criterion for the exponential moment $\mathbb{E}[e^{\theta L / \sqrt{n}}]$
directly under `scaledQueueLengthMeasure`. -/
theorem integrable_exp_scaledQueueLengthMeasure_iff (n : ℕ)
    {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) (θ : ℝ) :
    Integrable (fun y : ℝ ↦ Real.exp (θ * y))
        (scaledQueueLengthMeasure n ℓd ℓu lam1 lam2 mu1 mu2) ↔
      rho2 lam2 mu2 * Real.exp (θ / Real.sqrt n) < 1 := by
  rw [integrable_scaledQueueLengthMeasure_iff (by fun_prop)]
  exact integrable_exp_scaledQueueLength_stationaryMeasure_iff n hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2 θ

/-- Integrability of the queue level $x \mapsto \ell$ under `stationaryMeasure` whenever
$\rho_2 < 1$. -/
theorem integrable_level_stationaryMeasure {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) :
    Integrable (fun x : QueueState ℓd ℓu ↦ (x.level : ℝ))
      (stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2) := by
  have hr2_nn : 0 ≤ rho2 lam2 mu2 := (div_pos hlam2 hmu2).le
  have hgeom : Summable (fun m : ℕ ↦ (m : ℝ) * (rho2 lam2 mu2) ^ m) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (r := rho2 lam2 mu2)
      (by rwa [Real.norm_of_nonneg hr2_nn])).summable
  have h1 : Summable (fun m : ℕ ↦ (ℓu + 1 + m : ℕ) * (rho2 lam2 mu2) ^ m) := by
    have ha : (fun m : ℕ ↦ ((ℓu + 1 + m : ℕ) : ℝ) * (rho2 lam2 mu2) ^ m) =
        fun m : ℕ ↦ ((ℓu + 1 : ℕ) : ℝ) * (rho2 lam2 mu2) ^ m +
          (m : ℝ) * (rho2 lam2 mu2) ^ m := by
      ext m; push_cast; ring
    rw [ha]
    exact ((summable_geometric_of_lt_one hr2_nn hr2).mul_left _).add hgeom
  rw [integrable_stationaryMeasure_iff_summable hℓd hlam1 hlam2 hmu1 hmu2 hr2,
    summable_queueState_iff hℓ.le]
  set c := (rho1 lam1 mu1 ^ ℓu / phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1)) *
    ((1 - rho2 lam2 mu2 ^ (ℓu - ℓd + 2)) / (1 - rho2 lam2 mu2)) *
    rho12 lam1 mu2 * piZero ℓd ℓu lam1 lam2 mu1 mu2
  refine (h1.mul_left c).congr fun m ↦ ?_
  rw [stationaryPi_mk2_gt lam1 lam2 mu1 mu2 (by omega) (by omega), QueueState.mk2_level,
    show ℓu + 1 + m - (ℓu + 1) = m by omega]
  dsimp only [c]; ring

/-- Integrability of the identity $y \mapsto y$ under `scaledQueueLengthMeasure` whenever
$\rho_2 < 1$. -/
theorem integrable_id_scaledQueueLengthMeasure (n : ℕ) {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) :
    Integrable (fun y : ℝ ↦ y) (scaledQueueLengthMeasure n ℓd ℓu lam1 lam2 mu1 mu2) := by
  rw [integrable_scaledQueueLengthMeasure_iff (h := fun y : ℝ ↦ y) aestronglyMeasurable_id]
  have heq : (fun x : QueueState ℓd ℓu ↦ scaledQueueLengthRV n x) =
      fun x ↦ (x.level : ℝ) / Real.sqrt n := rfl
  rw [heq]
  exact (integrable_level_stationaryMeasure hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2).div_const _

/-- Scaling identity $\mathbb{E}[L / \sqrt{n}] = \mathbb{E}[L] / \sqrt{n}$ under the stationary
law. -/
theorem integral_id_scaledQueueLengthMeasure (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) :
    (∫ y : ℝ, y ∂(scaledQueueLengthMeasure n ℓd ℓu lam1 lam2 mu1 mu2)) =
      (∫ x : QueueState ℓd ℓu, (x.level : ℝ) ∂(stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2)) /
        Real.sqrt n := by
  rw [integral_scaledQueueLengthMeasure (h := fun y : ℝ ↦ y) aestronglyMeasurable_id]
  have heq : (fun x : QueueState ℓd ℓu ↦ scaledQueueLengthRV n x) =
      fun x ↦ (x.level : ℝ) / Real.sqrt n := rfl
  rw [heq, integral_div]

end Papers.arxiv_2601_02705
