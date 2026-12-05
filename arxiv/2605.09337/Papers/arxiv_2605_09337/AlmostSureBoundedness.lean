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

public import Papers.arxiv_2605_09337.BoundednessAndTracking

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Almost Sure Gradient Tracking, Objective Descent, and Iterate Boundedness

This module formalizes Lemma B.8, Theorem B.7, the repaired Lemma B.9, Remark B.10, and Theorem B.5
from Appendix B.3 of `arXiv:2605.09337v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_09337.lintegral_tsum_trackingDelaySum_le`,
  `Papers.arxiv_2605_09337.tsum_integral_trackingDelaySum_le`,
  `Papers.arxiv_2605_09337.ae_summable_trackingDelaySum`,
  `Papers.arxiv_2605_09337.ae_summable_trackingDelayTermD`.
* `Papers.arxiv_2605_09337.IsZerothOrderStepSizeSchedule.summable_β_sq_mul_lam_sq`,
  `Papers.arxiv_2605_09337.ae_tracking_and_summable_master`,
  `Papers.arxiv_2605_09337.ae_tracking_and_summable_of_stepSize`,
  `Papers.arxiv_2605_09337.ae_tracking_and_summable_of_zerothOrderStepSize`.
* `Papers.arxiv_2605_09337.IsTwoTimescaleDriftProcess.stronglyMeasurable_f_x`,
  `Papers.arxiv_2605_09337.IsTwoTimescaleDriftProcess.integrable_f_x`,
  `Papers.arxiv_2605_09337.condExp_f_succ_le`,
  `Papers.arxiv_2605_09337.condExp_f_succ_le_of_robust`.
* `Papers.arxiv_2605_09337.ae_tendsto_f_and_summable_gradf`,
  `Papers.arxiv_2605_09337.ae_tendsto_f_and_summable_gradf_of_stepSize`,
  `Papers.arxiv_2605_09337.ae_tendsto_f_and_summable_gradf_of_zerothOrderStepSize`,
  `Papers.arxiv_2605_09337.ae_bddAbove_iterates`,
  `Papers.arxiv_2605_09337.ae_bddAbove_iterates_of_stepSize`,
  `Papers.arxiv_2605_09337.ae_bddAbove_iterates_of_zerothOrderStepSize`.

## Source correspondence

* `neurips_2026.tex` (`arXiv:2605.09337v1`):
  * Lemma B.8 (`\label{lem:delay-summable}`, lines 4210–4349):
    `lintegral_tsum_trackingDelaySum_le`, `tsum_integral_trackingDelaySum_le`,
    `ae_summable_trackingDelaySum`, `ae_summable_trackingDelayTermD`.
  * Theorem B.7 (`\label{Corol:grdioent trachking}`, lines 3973–4208):
    `ae_tracking_and_summable_master`, `ae_tracking_and_summable_of_stepSize`,
    `ae_tracking_and_summable_of_zerothOrderStepSize`.
  * Lemma B.9 (`\label{descentineq}`, lines 4352–4586):
    `condExp_f_succ_le`, `condExp_f_succ_le_of_robust`.
  * Remark B.10 (lines 4588–4602):
    `ae_tendsto_f_and_summable_gradf`, `ae_tendsto_f_and_summable_gradf_of_stepSize`,
    `ae_tendsto_f_and_summable_gradf_of_zerothOrderStepSize`.
  * Theorem B.5 (`\label{thm:almst boundeness}`, lines 3632–3648 and 4606–4643):
    `ae_bddAbove_iterates`, `ae_bddAbove_iterates_of_stepSize`,
    `ae_bddAbove_iterates_of_zerothOrderStepSize`.

## Formalization notes

* Lemma B.9 (`\label{descentineq}`, line 4360; repeated on line 4618) writes
  $2 \alpha_n |\mathcal{A}^c| \|e_n^{(w)}\|_1$ with an unquantified worker index $w$, whereas Step 2
  of its proof (lines 4555–4565) bounds $\langle \nabla f(x_n), b(x_n, y_n) \rangle$ by
  $2 \sum_{w \in \mathcal{A}^c} \|e_n^{(w)}\|_1$; `condExp_f_succ_le` formalizes the repaired sum
  $2 \alpha_n \sum_{w \in \mathcal{A}^c} \|e_n^{(w)}\|_1$.
-/

public section

open Filter Finset Function MeasureTheory Metric Set
open scoped Topology InnerProductSpace NNReal ENNReal ProbabilityTheory

namespace Papers.arxiv_2605_09337

/-! ### 1. Lemma B.8: Summability of Delayed Step-Size Perturbations (`lem:delay-summable`) -/

private theorem integrable_trackingDelaySum {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (α : ℕ → ℝ) (n : ℕ)
    {τ_n : Ω → ℕ} (hτ_meas : Measurable τ_n) (hτ_le : ∀ ω, τ_n ω ≤ n) :
    Integrable (fun ω ↦ trackingDelaySum α n (τ_n ω)) μ := by
  have hm : StronglyMeasurable (fun ω ↦ trackingDelaySum α n (τ_n ω)) :=
    ((measurable_of_countable _).comp hτ_meas).stronglyMeasurable
  refine Integrable.of_bound hm.aestronglyMeasurable
    ((n : ℝ) * ∑ k ∈ Finset.range n, α k ^ 2) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (trackingDelaySum_nonneg α n (τ_n ω)), trackingDelaySum_def]
  exact mul_le_mul (by exact_mod_cast hτ_le ω)
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2) fun _ _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg n)

private theorem ofReal_trackingDelaySum_succ_eq_tsum (α : ℕ → ℝ) {n t : ℕ} (ht : t ≤ n + 1) :
    ENNReal.ofReal (trackingDelaySum α (n + 1) t) =
      ∑' k : ℕ, ENNReal.ofReal (α k ^ 2) *
        (if k ≤ n ∧ n + 1 - k ≤ t then (t : ℝ≥0∞) else 0) := by
  rw [trackingDelaySum_def, ENNReal.ofReal_mul (Nat.cast_nonneg t), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _), Finset.mul_sum,
    tsum_eq_sum (s := Finset.Ico (n + 1 - t) (n + 1))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n ∧ n + 1 - k ≤ t := by have := Finset.mem_Ico.mp hk; omega
    simp [hk', mul_comm]
  · intro k hk
    have hk' : ¬ (k ≤ n ∧ n + 1 - k ≤ t) := by rw [Finset.mem_Ico] at hk; omega
    simp only [hk', ↓reduceIte, mul_zero]

private theorem tsum_indicator_nat_eq_sq (T : ℕ) :
    (∑' m : ℕ, if m + 1 ≤ T then (T : ℝ≥0∞) else 0) = (T : ℝ≥0∞) ^ 2 := by
  rw [tsum_eq_sum (s := Finset.range T)]
  · have hcongr : ∑ m ∈ Finset.range T, (if m + 1 ≤ T then (T : ℝ≥0∞) else 0) =
        ∑ _m ∈ Finset.range T, (T : ℝ≥0∞) :=
      Finset.sum_congr rfl fun m hm ↦ by simp [Nat.succ_le_of_lt (Finset.mem_range.mp hm)]
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq]
  · intro m hm; have hnot : ¬ (m + 1 ≤ T) := by rw [Finset.mem_range] at hm; omega
    simp [hnot]

private theorem ennreal_tsum_shift_zero_eq (f : ℕ → ℝ≥0∞) (hf0 : f 0 = 0) :
    ∑' n : ℕ, f n = ∑' n : ℕ, f (n + 1) := by
  symm; refine Nat.succ_injective.tsum_eq ?_
  intro n hn; rcases n with _ | k
  · exact False.elim (hn hf0)
  · exact Set.mem_range.mpr ⟨k, rfl⟩

/-- Tonelli lower-integral bound for the cumulative squared-delay step-size sum: under
`IsL2DominatedStaleness μ τ_w τ`, causal delays $\tau_n^{(w)} \le n$, and square-summable step
sizes $\sum_k \alpha_k^2 < \infty$, the Lebesgue integral of
$\sum_n \tau_n^{(w)} \sum_{k = n - \tau_n^{(w)}}^{n - 1} \alpha_k^2$ is bounded by
$\mathbb{E}[\tau^2] \sum_k \alpha_k^2$. -/
theorem lintegral_tsum_trackingDelaySum_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N : ℕ}
    {τ_w : ℕ → Ω → Fin N → ℕ} {τ : Ω → ℕ} (hτ : IsL2DominatedStaleness μ τ_w τ)
    (hτ_meas : ∀ n w, Measurable (fun ω ↦ τ_w n ω w)) (hτ_le : ∀ n ω w, τ_w n ω w ≤ n)
    {α : ℕ → ℝ} (hα_sq : Summable (fun k ↦ α k ^ 2)) (w : Fin N) :
    ∫⁻ ω, (∑' n, ENNReal.ofReal (trackingDelaySum α n (τ_w n ω w))) ∂μ ≤
      ENNReal.ofReal ((∫ ω, (τ ω : ℝ) ^ 2 ∂μ) * ∑' k, α k ^ 2) := by
  obtain ⟨hτ_m, _, hτ_dom⟩ := isL2DominatedStaleness_iff.mp hτ
  have hshift : ∀ ω, (∑' n, ENNReal.ofReal (trackingDelaySum α n (τ_w n ω w))) =
      ∑' n, ENNReal.ofReal (trackingDelaySum α (n + 1) (τ_w (n + 1) ω w)) := fun ω ↦
    ennreal_tsum_shift_zero_eq _ (by simp)
  have hm_term : ∀ n, AEMeasurable
      (fun ω ↦ ENNReal.ofReal (trackingDelaySum α (n + 1) (τ_w (n + 1) ω w))) μ := fun n ↦
    (ENNReal.measurable_ofReal.comp
      ((measurable_of_countable _).comp (hτ_meas (n + 1) w))).aemeasurable
  let g : ℕ → ℕ → Ω → ℝ≥0∞ := fun n k ω ↦ ENNReal.ofReal (α k ^ 2) *
    (if k ≤ n ∧ n + 1 - k ≤ τ_w (n + 1) ω w then (τ_w (n + 1) ω w : ℝ≥0∞) else 0)
  have hg_meas : ∀ n k, AEMeasurable (g n k) μ := fun n k ↦
    (((measurable_of_countable (fun t ↦ if k ≤ n ∧ n + 1 - k ≤ t then (t : ℝ≥0∞) else 0)).comp
      (hτ_meas (n + 1) w)).const_mul _).aemeasurable
  have hn_eq : ∀ n, ∫⁻ ω, ENNReal.ofReal (trackingDelaySum α (n + 1) (τ_w (n + 1) ω w)) ∂μ =
      ∑' k, ∫⁻ ω, g n k ω ∂μ := fun n ↦ by
    have hpt : (fun ω ↦ ENNReal.ofReal (trackingDelaySum α (n + 1) (τ_w (n + 1) ω w))) =
        fun ω ↦ ∑' k, g n k ω :=
      funext fun ω ↦ ofReal_trackingDelaySum_succ_eq_tsum α (hτ_le (n + 1) ω w)
    rw [hpt, lintegral_tsum (hg_meas n)]
  simp_rw [hshift]; rw [lintegral_tsum hm_term]; simp_rw [hn_eq]; rw [tsum_comm]
  have hk_bound : ∀ k : ℕ, (∑' n, ∫⁻ ω, g n k ω ∂μ) ≤
      ENNReal.ofReal (α k ^ 2) * ENNReal.ofReal (∫ ω, (τ ω : ℝ) ^ 2 ∂μ) := fun k ↦ by
    let f_k : ℕ → ℝ≥0∞ := fun n ↦
      ∫⁻ ω, (if k ≤ n ∧ n + 1 - k ≤ τ_w (n + 1) ω w then (τ_w (n + 1) ω w : ℝ≥0∞) else 0) ∂μ
    have hpull : ∀ n, ∫⁻ ω, g n k ω ∂μ = ENNReal.ofReal (α k ^ 2) * f_k n := fun n ↦
      lintegral_const_mul _
        ((measurable_of_countable
          (fun t : ℕ ↦ if k ≤ n ∧ n + 1 - k ≤ t then (t : ℝ≥0∞) else 0)).comp
          (hτ_meas (n + 1) w))
    simp_rw [hpull, ENNReal.tsum_mul_left]
    have hreindex : ∑' m : ℕ, f_k (k + m) = ∑' n : ℕ, f_k n := by
      refine (add_right_injective k).tsum_eq fun n hn ↦ ?_
      by_cases hkn : k ≤ n
      · exact Set.mem_range.mpr ⟨n - k, Nat.add_sub_of_le hkn⟩
      · exact False.elim (hn (by simp [f_k, hkn]))
    have hm_dom : ∀ m : ℕ, f_k (k + m) ≤
        ∫⁻ ω, (if m + 1 ≤ τ ω then (τ ω : ℝ≥0∞) else 0) ∂μ := fun m ↦ by
      refine lintegral_mono_ae ?_
      filter_upwards [hτ_dom w (k + m + 1) (Nat.succ_pos _)] with ω hω
      have hsub : k + m + 1 - k = m + 1 := by omega
      simp only [Nat.le_add_right k m, hsub, true_and]
      split_ifs with h1 h2
      · exact_mod_cast hω
      · exact False.elim (h2 (h1.trans hω))
      · exact bot_le
      · exact le_rfl
    have hm_meas : ∀ m : ℕ, AEMeasurable
        (fun ω ↦ if m + 1 ≤ τ ω then (τ ω : ℝ≥0∞) else 0) μ := fun m ↦
      ((measurable_of_countable
        (fun t : ℕ ↦ if m + 1 ≤ t then (t : ℝ≥0∞) else 0)).comp hτ_m).aemeasurable
    have hfk_le : ∑' n : ℕ, f_k n ≤ ENNReal.ofReal (∫ ω, (τ ω : ℝ) ^ 2 ∂μ) := calc
      ∑' n : ℕ, f_k n = ∑' m : ℕ, f_k (k + m) := hreindex.symm
      _ ≤ ∑' m : ℕ, ∫⁻ ω, (if m + 1 ≤ τ ω then (τ ω : ℝ≥0∞) else 0) ∂μ := tsum_le_tsum hm_dom
      _ = ∫⁻ ω, (∑' m : ℕ, if m + 1 ≤ τ ω then (τ ω : ℝ≥0∞) else 0) ∂μ :=
          (lintegral_tsum hm_meas).symm
      _ = ∫⁻ ω, ENNReal.ofReal ((τ ω : ℝ) ^ 2) ∂μ := lintegral_congr fun ω ↦ by
          rw [tsum_indicator_nat_eq_sq, ENNReal.ofReal_pow (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal (∫ ω, (τ ω : ℝ) ^ 2 ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hτ.integrable_sq
            (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
    exact mul_le_mul_right hfk_le _
  calc ∑' k, ∑' n, ∫⁻ ω, g n k ω ∂μ
      ≤ ∑' k, ENNReal.ofReal (α k ^ 2) * ENNReal.ofReal (∫ ω, (τ ω : ℝ) ^ 2 ∂μ) :=
        tsum_le_tsum hk_bound
    _ = (∑' k, ENNReal.ofReal (α k ^ 2)) * ENNReal.ofReal (∫ ω, (τ ω : ℝ) ^ 2 ∂μ) :=
        ENNReal.tsum_mul_right
    _ = ENNReal.ofReal (∑' k, α k ^ 2) * ENNReal.ofReal (∫ ω, (τ ω : ℝ) ^ 2 ∂μ) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ sq_nonneg _) hα_sq]
    _ = ENNReal.ofReal ((∫ ω, (τ ω : ℝ) ^ 2 ∂μ) * ∑' k, α k ^ 2) := by
        rw [mul_comm, ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- Expectation series bound for the cumulative squared-delay step-size sum: under
`IsL2DominatedStaleness μ τ_w τ`, causal delays $\tau_n^{(w)} \le n$, and square-summable step
sizes $\sum_k \alpha_k^2 < \infty$, the expectation series
$\sum_{n \ge 0} \mathbb{E}[\tau_{n+1}^{(w)} \sum_{k = n + 1 - \tau_{n+1}^{(w)}}^{n} \alpha_k^2]$
is summable and bounded above by $\mathbb{E}[\tau^2] \sum_{k \ge 0} \alpha_k^2$. -/
theorem tsum_integral_trackingDelaySum_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {N : ℕ}
    {τ_w : ℕ → Ω → Fin N → ℕ} {τ : Ω → ℕ} (hτ : IsL2DominatedStaleness μ τ_w τ)
    (hτ_meas : ∀ n w, Measurable (fun ω ↦ τ_w n ω w)) (hτ_le : ∀ n ω w, τ_w n ω w ≤ n)
    {α : ℕ → ℝ} (hα_sq : Summable (fun k ↦ α k ^ 2)) (w : Fin N) :
    Summable (fun n ↦ ∫ ω, trackingDelaySum α (n + 1) (τ_w (n + 1) ω w) ∂μ) ∧
      (∑' n, ∫ ω, trackingDelaySum α (n + 1) (τ_w (n + 1) ω w) ∂μ) ≤
        (∫ ω, (τ ω : ℝ) ^ 2 ∂μ) * ∑' k, α k ^ 2 := by
  let I : ℕ → ℝ := fun n ↦ ∫ ω, trackingDelaySum α (n + 1) (τ_w (n + 1) ω w) ∂μ
  have hI_nn : ∀ n, 0 ≤ I n := fun n ↦
    integral_nonneg fun ω ↦ trackingDelaySum_nonneg α (n + 1) (τ_w (n + 1) ω w)
  have hofReal_I : ∀ n, ENNReal.ofReal (I n) =
      ∫⁻ ω, ENNReal.ofReal (trackingDelaySum α (n + 1) (τ_w (n + 1) ω w)) ∂μ := fun n ↦
    ofReal_integral_eq_lintegral_ofReal
      (integrable_trackingDelaySum α (n + 1) (hτ_meas (n + 1) w) fun ω ↦ hτ_le (n + 1) ω w)
      (ae_of_all _ fun ω ↦ trackingDelaySum_nonneg α (n + 1) (τ_w (n + 1) ω w))
  have hm_term : ∀ n, AEMeasurable
      (fun ω ↦ ENNReal.ofReal (trackingDelaySum α (n + 1) (τ_w (n + 1) ω w))) μ := fun n ↦
    (ENNReal.measurable_ofReal.comp
      ((measurable_of_countable _).comp (hτ_meas (n + 1) w))).aemeasurable
  have htsum_le : (∑' n, ENNReal.ofReal (I n)) ≤
      ENNReal.ofReal ((∫ ω, (τ ω : ℝ) ^ 2 ∂μ) * ∑' k, α k ^ 2) := by
    simp_rw [hofReal_I]; rw [← lintegral_tsum hm_term]
    have hshift : ∀ ω, (∑' n, ENNReal.ofReal (trackingDelaySum α (n + 1) (τ_w (n + 1) ω w))) =
        ∑' n, ENNReal.ofReal (trackingDelaySum α n (τ_w n ω w)) := fun ω ↦
      (ennreal_tsum_shift_zero_eq
        (fun n ↦ ENNReal.ofReal (trackingDelaySum α n (τ_w n ω w))) (by simp)).symm
    simp_rw [hshift]
    exact lintegral_tsum_trackingDelaySum_le hτ hτ_meas hτ_le hα_sq w
  have hne_top : (∑' n, ENNReal.ofReal (I n)) ≠ ⊤ :=
    (htsum_le.trans_lt ENNReal.ofReal_lt_top).ne
  have hsum_nnreal : Summable (fun n ↦ Real.toNNReal (I n)) := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]
    simpa [ENNReal.ofReal] using hne_top
  have hsum_I : Summable I := by
    have heq : I = fun n ↦ (Real.toNNReal (I n) : ℝ) :=
      funext fun n ↦ (Real.coe_toNNReal (I n) (hI_nn n)).symm
    exact heq ▸ NNReal.summable_coe.mpr hsum_nnreal
  refine ⟨hsum_I, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hI_nn hsum_I] at htsum_le
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _))).mp
    htsum_le

/-- Under `IsL2DominatedStaleness μ τ_w τ`, causal delays $\tau_n^{(w)} \le n$, and square-summable
step sizes $\sum_k \alpha_k^2 < \infty$, the random series
$\sum_{n \ge 0} \tau_n^{(w)} \sum_{k = n - \tau_n^{(w)}}^{n - 1} \alpha_k^2$ converges almost
surely. -/
theorem ae_summable_trackingDelaySum {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {N : ℕ}
    {τ_w : ℕ → Ω → Fin N → ℕ} {τ : Ω → ℕ} (hτ : IsL2DominatedStaleness μ τ_w τ)
    (hτ_meas : ∀ n w, Measurable (fun ω ↦ τ_w n ω w)) (hτ_le : ∀ n ω w, τ_w n ω w ≤ n)
    {α : ℕ → ℝ} (hα_sq : Summable (fun k ↦ α k ^ 2)) (w : Fin N) :
    ∀ᵐ ω ∂μ, Summable (fun n ↦ trackingDelaySum α n (τ_w n ω w)) := by
  have hae := ae_summable_of_nonneg_of_summable_integral
    (fun n ↦ integrable_trackingDelaySum α (n + 1) (hτ_meas (n + 1) w) fun ω ↦ hτ_le (n + 1) ω w)
    (fun n ↦ ae_of_all _ fun ω ↦ trackingDelaySum_nonneg α (n + 1) (τ_w (n + 1) ω w))
    (tsum_integral_trackingDelaySum_le hτ hτ_meas hτ_le hα_sq w).1
  filter_upwards [hae] with ω hω
  exact (summable_nat_add_iff 1).mp hω

/-- Almost sure summability of the fast-timescale delay perturbation term `trackingDelayTermD` when
$K_2 \ge 0$, $(\beta_n^2)$ is bounded above, $\tau_n^{(w)}$ is $L^2$-dominated and causal, and
$\sum_k \alpha_k^2 < \infty$. -/
theorem ae_summable_trackingDelayTermD {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {N : ℕ}
    {τ_w : ℕ → Ω → Fin N → ℕ} {τ : Ω → ℕ} (hτ : IsL2DominatedStaleness μ τ_w τ)
    (hτ_meas : ∀ n w, Measurable (fun ω ↦ τ_w n ω w)) (hτ_le : ∀ n ω w, τ_w n ω w ≤ n)
    {K2 : ℝ} (hK2 : 0 ≤ K2) (L A_bar K5 : ℝ) {α β : ℕ → ℝ}
    (hα_sq : Summable (fun k ↦ α k ^ 2))
    (hβ_bdd : BddAbove (Set.range fun n ↦ β n ^ 2)) (w : Fin N) :
    ∀ᵐ ω ∂μ, Summable (fun n ↦ trackingDelayTermD K2 L A_bar K5 α (β n) n (τ_w n ω w)) := by
  obtain ⟨M, hM⟩ := hβ_bdd
  let C : ℝ := 4 * K2 * L ^ 2 * A_bar ^ 2 * K5 ^ 2 * max M 0 + L ^ 2 * A_bar ^ 2 * K5 ^ 2
  filter_upwards [ae_summable_trackingDelaySum hτ hτ_meas hτ_le hα_sq w] with ω hω
  refine Summable.of_nonneg_of_le
    (fun n ↦ trackingDelayTermD_nonneg hK2 L A_bar K5 α (β n) n (τ_w n ω w))
    (fun n ↦ ?_) (hω.mul_left C)
  rw [trackingDelayTermD_apply]
  refine mul_le_mul_of_nonneg_right ?_ (trackingDelaySum_nonneg α n (τ_w n ω w))
  have hβ_le : β n ^ 2 ≤ max M 0 := (hM (Set.mem_range_self n)).trans (le_max_left M 0)
  dsimp only [C]; gcongr

/-! ### 2. Theorem B.7: Almost Sure Fast-Timescale Gradient Tracking -/

/-- Under `IsZerothOrderStepSizeSchedule α β lam`, the squared product $\beta_n^2 \lambda_n^2$ is
summable since $\beta_n \lambda_n \ge 0$ is summable and therefore eventually at most $1$. -/
theorem IsZerothOrderStepSizeSchedule.summable_β_sq_mul_lam_sq {α β lam : ℕ → ℝ}
    (h : IsZerothOrderStepSizeSchedule α β lam) :
    Summable (fun n ↦ β n ^ 2 * lam n ^ 2) := by
  have hnn : ∀ n, 0 ≤ β n * lam n := fun n ↦ mul_nonneg (h.β_pos n).le (h.lam_pos n).le
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (h.summable_β_mul_lam.tendsto_atTop_zero
    (Iic_mem_nhds one_pos))
  rw [← summable_nat_add_iff N₀]
  refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun m ↦ ?_)
    ((summable_nat_add_iff N₀).mpr h.summable_β_mul_lam)
  have hle1 : β (m + N₀) * lam (m + N₀) ≤ 1 := hN₀ (m + N₀) (Nat.le_add_left N₀ m)
  calc β (m + N₀) ^ 2 * lam (m + N₀) ^ 2
      = (β (m + N₀) * lam (m + N₀)) * (β (m + N₀) * lam (m + N₀)) := by ring
    _ ≤ 1 * (β (m + N₀) * lam (m + N₀)) := mul_le_mul_of_nonneg_right hle1 (hnn (m + N₀))
    _ = β (m + N₀) * lam (m + N₀) := one_mul _

private theorem summable_bias_of_zerothOrder {α β lam : ℕ → ℝ}
    (hzo : IsZerothOrderStepSizeSchedule α β lam) (K1 : ℝ) :
    Summable (fun n ↦ K1 * β n * |lam n|) := by
  have heq : (fun n ↦ K1 * β n * |lam n|) = fun n ↦ K1 * (β n * lam n) := by
    ext n; rw [abs_of_pos (hzo.lam_pos n)]; ring
  exact heq ▸ hzo.summable_β_mul_lam.mul_left K1

private theorem ae_tracking_conclusions_of_robbinsSiegmund {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m : ℕ} {α β : ℕ → ℝ} (hstep : IsStepSizeSchedule α β) (c_s : ℝ)
    {e : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hconv : ∀ᵐ ω ∂μ, ∃ x_lim ≥ 0, Tendsto (fun n ↦ ‖e n ω‖ ^ 2) atTop (𝓝 x_lim))
    (hsum : ∀ᵐ ω ∂μ, Summable (fun n ↦ β n * (‖e n ω‖ - c_s * α n / β n) ^ 2)) :
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ e n ω) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ ‖e n ω‖) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Summable (fun n ↦ α n * ‖e n ω‖)) ∧
      (∀ᵐ ω ∂μ, Summable (fun n ↦ α n * l1Norm (e n ω))) := by
  have hall : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ e n ω) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖e n ω‖) atTop (𝓝 0) ∧
      Summable (fun n ↦ α n * ‖e n ω‖) ∧ Summable (fun n ↦ α n * l1Norm (e n ω)) := by
    filter_upwards [hconv, hsum] with ω ⟨x_lim, _, hx_lim⟩ hy_sum
    have hnorm_tend : Tendsto (fun n ↦ ‖e n ω‖) atTop (𝓝 (Real.sqrt x_lim)) := by
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
        (Real.continuous_sqrt.tendsto x_lim).comp hx_lim
    have hratio : Tendsto (fun n ↦ c_s * α n / β n) atTop (𝓝 0) := by
      simpa [mul_div_assoc] using hstep.tendsto_ratio_zero.const_mul c_s
    have hd_tend : Tendsto (fun n ↦ (‖e n ω‖ - c_s * α n / β n) ^ 2)
        atTop (𝓝 (Real.sqrt x_lim ^ 2)) := by
      simpa using (hnorm_tend.sub hratio).pow 2
    have hsqrt_zero : Real.sqrt x_lim = 0 := by
      by_contra hne
      have hpos : 0 < Real.sqrt x_lim ^ 2 / 2 := half_pos (sq_pos_of_ne_zero hne)
      have hlt : Real.sqrt x_lim ^ 2 / 2 < Real.sqrt x_lim ^ 2 := by linarith
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hd_tend (Ici_mem_nhds hlt))
      have hβ_shift : Summable (fun k ↦ (Real.sqrt x_lim ^ 2 / 2) * β (k + N₀)) :=
        Summable.of_nonneg_of_le (fun k ↦ mul_nonneg hpos.le (hstep.β_pos (k + N₀)).le)
          (fun k ↦ mul_le_mul_of_nonneg_right (hN₀ (k + N₀) (Nat.le_add_left N₀ k))
            (hstep.β_pos (k + N₀)).le |>.trans_eq (mul_comm _ _))
          ((summable_nat_add_iff N₀).mpr hy_sum)
      have hβ_sum_N₀ : Summable (fun k ↦ β (k + N₀)) :=
        (hβ_shift.mul_left (Real.sqrt x_lim ^ 2 / 2)⁻¹).congr fun k ↦ by
          field_simp [hpos.ne']
      exact hstep.not_summable_β ((summable_nat_add_iff N₀).mp hβ_sum_N₀)
    rw [hsqrt_zero] at hnorm_tend
    have hα_e_sum : Summable (fun n ↦ α n * ‖e n ω‖) := by
      refine Summable.of_nonneg_of_le
        (fun n ↦ mul_nonneg (hstep.α_pos n).le (norm_nonneg _)) (fun n ↦ ?_)
        (hy_sum.add (hstep.summable_sq_div.mul_left (1 / 2 + c_s ^ 2)))
      have hβ_pos := hstep.β_pos n
      have hβ_ne : β n ≠ 0 := hβ_pos.ne'
      let s := c_s * α n / β n
      have hy1 : α n * ‖e n ω‖ ≤ (1 / 2) * β n * ‖e n ω‖ ^ 2 + (1 / 2) * (α n ^ 2 / β n) := by
        rw [← mul_le_mul_iff_right₀ (by positivity : 0 < 2 * β n)]
        have hrew : ((1 / 2) * β n * ‖e n ω‖ ^ 2 + (1 / 2) * (α n ^ 2 / β n)) * (2 * β n) =
            (β n * ‖e n ω‖) ^ 2 + α n ^ 2 := by field_simp [hβ_ne]
        nlinarith [sq_nonneg (β n * ‖e n ω‖ - α n)]
      have hy2 : (1 / 2) * β n * ‖e n ω‖ ^ 2 ≤
          β n * (‖e n ω‖ - s) ^ 2 + c_s ^ 2 * (α n ^ 2 / β n) := by
        have hsq2 : ‖e n ω‖ ^ 2 ≤ 2 * (‖e n ω‖ - s) ^ 2 + 2 * s ^ 2 := by
          nlinarith [sq_nonneg (‖e n ω‖ - 2 * s)]
        have hmul := mul_le_mul_of_nonneg_left hsq2 (by positivity : 0 ≤ (1 / 2) * β n)
        have hs_eq : (1 / 2) * β n * (2 * s ^ 2) = c_s ^ 2 * (α n ^ 2 / β n) := by
          dsimp only [s]; field_simp [hβ_ne]
        linarith
      linarith
    have hα_l1_sum : Summable (fun n ↦ α n * l1Norm (e n ω)) :=
      Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hstep.α_pos n).le (l1Norm_nonneg _))
        (fun n ↦ (mul_le_mul_of_nonneg_left (l1Norm_le_sqrt_mul_norm _)
          (hstep.α_pos n).le).trans_eq (by ring))
        (hα_e_sum.mul_left (Real.sqrt m))
    exact ⟨tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tend, hnorm_tend, hα_e_sum, hα_l1_sum⟩
  exact ⟨hall.mono fun _ h ↦ h.1, hall.mono fun _ h ↦ h.2.1,
    hall.mono fun _ h ↦ h.2.2.1, hall.mono fun _ h ↦ h.2.2.2⟩

/-- Master fast-timescale gradient tracking and error-summability theorem unifying the first-order
and zeroth-order regimes: for every honest worker $w \in \mathcal{A}^c$, the tracking error
$e_n^{(w)} = y_n^{(w)} - (A^{(w)})^\top \nabla f(x_n)$ converges to $0$ almost surely and both
$\sum_n \alpha_n \|e_n^{(w)}\|$ and $\sum_n \alpha_n \|e_n^{(w)}\|_1$ are finite almost surely. -/
theorem ae_tracking_and_summable_master {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)}
    {α β lam : ℕ → ℝ} (hstep : IsStepSizeSchedule α β)
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {τ_w : ℕ → Ω → Fin N → ℕ} {τ : Ω → ℕ} (hτ : IsL2DominatedStaleness μ τ_w τ)
    {g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {K1 K2 K3 K4 K4_lam K5 : ℝ}
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    (hbias_sum : Summable (fun n ↦ K1 * β n * |lam n|))
    (hvar_sum : Summable (fun n ↦ K3 * (β n ^ 2 / lam n ^ 2)))
    (htaylor_sum : Summable (fun n ↦ K4_lam * (β n ^ 2 * lam n ^ 2)))
    (hx₀ : MemLp (x 0) 2 μ) {w : Fin N} (hw : w ∈ A_advᶜ)
    (hy₀ : MemLp (fun ω ↦ y 0 ω w) 2 μ) :
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ trackingError A gradf (x n ω) (y n ω) w) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ ‖trackingError A gradf (x n ω) (y n ω) w‖) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Summable (fun n ↦ α n * ‖trackingError A gradf (x n ω) (y n ω) w‖)) ∧
      (∀ᵐ ω ∂μ, Summable (fun n ↦ α n * l1Norm (trackingError A gradf (x n ω) (y n ω) w))) := by
  let A_bar : ℝ := canonicalDictBound A
  have hA : IsDictionaryBound A A_bar := isDictionaryBound_canonicalDictBound A
  let e : ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun n ω ↦ trackingError A gradf (x n ω) (y n ω) w
  let X : ℕ → Ω → ℝ := fun n ω ↦ ‖e n ω‖ ^ 2
  let a : ℕ → ℝ := fun n ↦ (4 * K2 + 1) * β n ^ 2 + K1 * β n * |lam n|
  let Y : ℕ → Ω → ℝ := fun n ω ↦ β n * (‖e n ω‖ - A_bar * L * K5 * α n / β n) ^ 2
  let c_det : ℕ → ℝ := fun n ↦ K1 * β n * |lam n| + 2 * (K3 * (β n ^ 2 / lam n ^ 2)) +
    2 * L ^ 2 * A_bar ^ 2 * K5 ^ 2 * α n ^ 2 + 2 * K4 * β n ^ 2 +
    2 * (K4_lam * (β n ^ 2 * lam n ^ 2)) + A_bar ^ 2 * L ^ 2 * K5 ^ 2 * (α n ^ 2 / β n)
  let Z : ℕ → Ω → ℝ := fun n ω ↦
    c_det n + trackingDelayTermD K2 L A_bar K5 α (β n) n (τ_w n ω w)
  have hK1 := hp.K1_nonneg; have hK2 := hp.K2_nonneg
  have hK3 := hp.K3_nonneg; have hK4 := hp.K4_nonneg; have hK4_lam := hp.K4_lam_nonneg
  have hX_adp : StronglyAdapted ℱ X := fun n ↦ ((hp.adapted_trackingError hf w n).norm).pow 2
  have hY_adp : StronglyAdapted ℱ Y := fun n ↦
    ((((hp.adapted_trackingError hf w n).norm).sub stronglyMeasurable_const).pow 2).const_mul (β n)
  have hZ_adp : StronglyAdapted ℱ Z := fun n ↦ stronglyMeasurable_const.add
    (((measurable_of_countable _).comp (hp.adapted_τ w n).measurable).stronglyMeasurable)
  have hc_nn : ∀ n, 0 ≤ c_det n := fun n ↦ by
    have hα_nn := (hstep.α_pos n).le; have hβ_nn := (hstep.β_pos n).le
    dsimp only [c_det]; positivity
  have ha_nn : ∀ n, 0 ≤ a n := fun n ↦ by
    have hβ_nn := (hstep.β_pos n).le; dsimp only [a]; positivity
  have hc_sum : Summable c_det :=
    (((((hbias_sum.add (hvar_sum.mul_left 2)).add
      (hstep.summable_α_sq.mul_left (2 * L ^ 2 * A_bar ^ 2 * K5 ^ 2))).add
      (hstep.summable_β_sq.mul_left (2 * K4))).add (htaylor_sum.mul_left 2)).add
      (hstep.summable_sq_div.mul_left (A_bar ^ 2 * L ^ 2 * K5 ^ 2)))
  have hD_sum : ∀ᵐ ω ∂μ, Summable (fun n ↦
      trackingDelayTermD K2 L A_bar K5 α (β n) n (τ_w n ω w)) :=
    ae_summable_trackingDelayTermD hτ (fun n u ↦ ((hp.adapted_τ u n).mono (ℱ.le n)).measurable)
      hp.τ_le hK2 L A_bar K5 hstep.summable_α_sq
      hstep.summable_β_sq.tendsto_atTop_zero.bddAbove_range w
  have hrec : ∀ n, μ[X (n + 1) | ℱ n] ≤ᵐ[μ] fun ω ↦ (1 + a n) * X n ω - Y n ω + Z n ω := by
    intro n
    have hβ_pos := hstep.β_pos n
    have hβ_ne : β n ≠ 0 := hβ_pos.ne'
    filter_upwards [condExp_norm_sq_trackingError_succ_master hf hA hp hx₀ hw hy₀
      (fun k ↦ (hstep.α_pos k).le) hβ_pos.le] with ω hω
    have hbias_young : 2 * β n * inner ℝ (e n ω) (B_bias n ω w) ≤
        (K1 * β n * |lam n|) * ‖e n ω‖ ^ 2 + K1 * β n * |lam n| := by
      have hB_le : ‖B_bias n ω w‖ ≤ K1 * |lam n| :=
        (hp.norm_B_bias_le n w hw ω).trans (mul_le_mul_of_nonneg_left (le_abs_self (lam n)) hK1)
      have hcs : inner ℝ (e n ω) (B_bias n ω w) ≤ ‖e n ω‖ * (K1 * |lam n|) :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hB_le (norm_nonneg _))
      have h1 := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * β n)
      have h2 := mul_le_mul_of_nonneg_left
        (show 2 * ‖e n ω‖ ≤ ‖e n ω‖ ^ 2 + 1 by nlinarith [sq_nonneg (‖e n ω‖ - 1)])
        (by positivity : 0 ≤ K1 * β n * |lam n|)
      linarith
    have hcomp_sq : -2 * β n * ‖e n ω‖ ^ 2 + trackingCoeffB A_bar L K5 (α n) * ‖e n ω‖ ≤
        -Y n ω + A_bar ^ 2 * L ^ 2 * K5 ^ 2 * (α n ^ 2 / β n) := by
      have hid : -β n * ‖e n ω‖ ^ 2 + 2 * A_bar * L * K5 * α n * ‖e n ω‖ =
          -β n * (‖e n ω‖ - A_bar * L * K5 * α n / β n) ^ 2 +
            A_bar ^ 2 * L ^ 2 * K5 ^ 2 * (α n ^ 2 / β n) := by field_simp [hβ_ne]; ring
      have hdrop : -2 * β n * ‖e n ω‖ ^ 2 ≤ -β n * ‖e n ω‖ ^ 2 := by nlinarith [sq_nonneg ‖e n ω‖]
      rw [trackingCoeffB_apply]; dsimp only [Y]; linarith
    have hdiv_eq : 2 * K3 * β n ^ 2 / lam n ^ 2 = 2 * (K3 * (β n ^ 2 / lam n ^ 2)) := by ring
    dsimp only [X, a, Z, c_det, e] at hω hbias_young hcomp_sq ⊢
    linarith
  obtain ⟨hconv_sq, hsum_Y⟩ := robbins_siegmund_ae_converges_and_summable
    hX_adp hY_adp hZ_adp (fun n ↦ (hp.memLp_trackingError hf hx₀ hw hy₀ n).norm.integrable_sq)
    (fun _ ↦ ae_of_all _ fun _ ↦ sq_nonneg _)
    (fun n ↦ ae_of_all _ fun _ ↦ mul_nonneg (hstep.β_pos n).le (sq_nonneg _))
    (fun n ↦ ae_of_all _ fun ω ↦
      add_nonneg (hc_nn n) (trackingDelayTermD_nonneg hK2 L A_bar K5 α (β n) n (τ_w n ω w)))
    ha_nn ((hstep.summable_β_sq.mul_left (4 * K2 + 1)).add hbias_sum)
    (hD_sum.mono fun _ hω ↦ hc_sum.add hω) hrec
  exact ae_tracking_conclusions_of_robbinsSiegmund hstep (A_bar * L * K5) hconv_sq hsum_Y

/-- Almost sure fast-timescale gradient tracking and error summability in the first-order regime
(`K1 = K3 = K4_lam = 0`) under `IsStepSizeSchedule α β` and $L^2$-dominated staleness. -/
theorem ae_tracking_and_summable_of_stepSize {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)}
    {α β lam : ℕ → ℝ} (hstep : IsStepSizeSchedule α β)
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {τ_w : ℕ → Ω → Fin N → ℕ} {τ : Ω → ℕ} (hτ : IsL2DominatedStaleness μ τ_w τ)
    {g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {K1 K2 K3 K4 K4_lam K5 : ℝ}
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    (hK1 : K1 = 0) (hK3 : K3 = 0) (hK4_lam : K4_lam = 0)
    (hx₀ : MemLp (x 0) 2 μ) {w : Fin N} (hw : w ∈ A_advᶜ)
    (hy₀ : MemLp (fun ω ↦ y 0 ω w) 2 μ) :
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ trackingError A gradf (x n ω) (y n ω) w) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ ‖trackingError A gradf (x n ω) (y n ω) w‖) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Summable (fun n ↦ α n * ‖trackingError A gradf (x n ω) (y n ω) w‖)) ∧
      (∀ᵐ ω ∂μ, Summable (fun n ↦ α n * l1Norm (trackingError A gradf (x n ω) (y n ω) w))) :=
  ae_tracking_and_summable_master hf hstep hτ hp
    (by simp [hK1]) (by simp [hK3]) (by simp [hK4_lam]) hx₀ hw hy₀

/-- Almost sure fast-timescale gradient tracking and error summability in the zeroth-order regime
under `IsZerothOrderStepSizeSchedule α β lam` and $L^2$-dominated staleness. -/
theorem ae_tracking_and_summable_of_zerothOrderStepSize {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)}
    {α β lam : ℕ → ℝ} (hzo : IsZerothOrderStepSizeSchedule α β lam)
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {τ_w : ℕ → Ω → Fin N → ℕ} {τ : Ω → ℕ} (hτ : IsL2DominatedStaleness μ τ_w τ)
    {g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {K1 K2 K3 K4 K4_lam K5 : ℝ}
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    (hx₀ : MemLp (x 0) 2 μ) {w : Fin N} (hw : w ∈ A_advᶜ)
    (hy₀ : MemLp (fun ω ↦ y 0 ω w) 2 μ) :
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ trackingError A gradf (x n ω) (y n ω) w) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ ‖trackingError A gradf (x n ω) (y n ω) w‖) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Summable (fun n ↦ α n * ‖trackingError A gradf (x n ω) (y n ω) w‖)) ∧
      (∀ᵐ ω ∂μ, Summable (fun n ↦ α n * l1Norm (trackingError A gradf (x n ω) (y n ω) w))) :=
  ae_tracking_and_summable_master hf hzo.toIsStepSizeSchedule hτ hp
    (summable_bias_of_zerothOrder hzo K1) (hzo.summable_β_sq_div_lam_sq.mul_left K3)
    (hzo.summable_β_sq_mul_lam_sq.mul_left K4_lam) hx₀ hw hy₀

/-! ### 3. Repaired Lemma B.9: Slow-Timescale Conditional Descent (`descentineq`) -/

namespace IsTwoTimescaleDriftProcess

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
  {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)}
  {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {α β lam : ℕ → ℝ}
  {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
  {τ_w : ℕ → Ω → Fin N → ℕ} {g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
  {K1 K2 K3 K4 K4_lam K5 : ℝ}

/-- Strong $\mathcal{F}_n$-measurability of the objective value $f(x_n)$ under
`IsSmoothCoerciveObjective`. -/
theorem stronglyMeasurable_f_x
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L) (n : ℕ) :
    StronglyMeasurable[ℱ n] (fun ω ↦ f (x n ω)) :=
  hf.continuous_f.comp_stronglyMeasurable (hp.adapted_x n)

/-- Integrability of $f(x_n)$ for every $n \ge 0$ under a finite measure $\mu$,
`IsSmoothCoerciveObjective`, and square-integrable initialization `MemLp (x 0) 2 μ`. -/
theorem integrable_f_x [IsFiniteMeasure μ]
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L) (hx₀ : MemLp (x 0) 2 μ) (n : ℕ) :
    Integrable (fun ω ↦ f (x n ω)) μ := by
  let c₀ : ℝ := |sInf (Set.range f)| + |f 0|
  refine (((integrable_const c₀).add ((hp.integrable_x hx₀ n).norm.const_mul ‖gradf 0‖)).add
    ((hp.memLp_x hx₀ n).norm.integrable_sq.const_mul (L / 2))).mono'
    ((hp.stronglyMeasurable_f_x hf n).mono (ℱ.le n)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  have hlow : sInf (Set.range f) ≤ f (x n ω) := hf.sInf_range_le (x n ω)
  have hup : f (x n ω) ≤ f 0 + ‖gradf 0‖ * ‖x n ω‖ + (L / 2) * ‖x n ω‖ ^ 2 := by
    have hq := hf.apply_le_quadratic 0 (x n ω)
    have hcs : inner ℝ (gradf 0) (x n ω - 0) ≤ ‖gradf 0‖ * ‖x n ω‖ := by
      simpa using real_inner_le_norm (gradf 0) (x n ω)
    rw [sub_zero] at hq hcs; linarith
  have hterm_nn : 0 ≤ ‖gradf 0‖ * ‖x n ω‖ + (L / 2) * ‖x n ω‖ ^ 2 := by
    have := hf.L_pos.le; positivity
  rw [Real.norm_eq_abs, abs_le]
  have h1 : -c₀ ≤ f (x n ω) := by
    have := neg_abs_le (sInf (Set.range f)); have := abs_nonneg (f 0); dsimp only [c₀]; linarith
  have h2 : f (x n ω) ≤ c₀ + ‖gradf 0‖ * ‖x n ω‖ + (L / 2) * ‖x n ω‖ ^ 2 := by
    have := le_abs_self (f 0); have := abs_nonneg (sInf (Set.range f)); dsimp only [c₀]; linarith
  refine ⟨?_, ?_⟩
  · change -(c₀ + ‖gradf 0‖ * ‖x n ω‖ + (L / 2) * ‖x n ω‖ ^ 2) ≤ f (x n ω); linarith
  · change f (x n ω) ≤ c₀ + ‖gradf 0‖ * ‖x n ω‖ + (L / 2) * ‖x n ω‖ ^ 2; exact h2

end IsTwoTimescaleDriftProcess

private theorem condExp_inner_gradf_g_tilde {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {d n : ℕ}
    {u v : Ω → EuclideanSpace ℝ (Fin d)}
    (hu_meas : StronglyMeasurable[ℱ n] u) (hu_L2 : MemLp u 2 μ) (hv_L2 : MemLp v 2 μ) :
    μ[fun ω ↦ inner ℝ (u ω) (v ω) | ℱ n] =ᵐ[μ] fun ω ↦ inner ℝ (u ω) (μ[v | ℱ n] ω) := by
  have hcmul_int : ∀ j : Fin d, Integrable (fun ω ↦ u ω j * v ω j) μ := fun j ↦
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp' hu_L2).integrable_mul
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp' hv_L2)
  have hc_ce : ∀ j : Fin d,
      μ[fun ω ↦ u ω j * v ω j | ℱ n] =ᵐ[μ] fun ω ↦ u ω j * (μ[v | ℱ n] ω) j := fun j ↦ by
    have hpull := condExp_mul_of_stronglyMeasurable_left
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp_stronglyMeasurable
        hu_meas)
      (hcmul_int j)
      (((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp' hv_L2).integrable
        one_le_two)
    have hproj := (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_condExp_comm
      (m := ℱ n) (hv_L2.integrable one_le_two)
    filter_upwards [hpull, hproj] with ω hp hpr
    change μ[(fun ω' ↦ (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (u ω')) *
      (fun ω' ↦ v ω' j) | ℱ n] ω = _
    rw [hp, Pi.mul_apply]; exact congr_arg _ hpr.symm
  have hinner_eq : (fun ω ↦ inner ℝ (u ω) (v ω)) = ∑ j : Fin d, fun ω ↦ u ω j * v ω j := by
    ext ω; simp [PiLp.inner_apply, Finset.sum_apply, mul_comm]
  rw [hinner_eq]
  filter_upwards [condExp_finsetSum (s := Finset.univ) (f := fun j ω ↦ u ω j * v ω j)
      (fun j _ ↦ hcmul_int j) (ℱ n), eventuallyEq_sum fun j _ ↦ hc_ce j] with ω hs ha
  rw [hs, ha]; simp [PiLp.inner_apply, Finset.sum_apply, mul_comm]

/-- Slow-timescale conditional descent inequality under quantitative directional margin
`HasDirectionalMargin A A_adv η`: for all $n$ with $\alpha_n \ge 0$,
$\mathbb{E}[f(x_{n+1}) \mid \mathcal{F}_n] \le f(x_n) - \alpha_n \eta \|\nabla f(x_n)\|_1 +
2 \alpha_n \sum_{w \in \mathcal{A}^c} \|e_n^{(w)}\|_1 + \frac{L}{2} \alpha_n^2 K_5^2$ almost
surely. -/
theorem condExp_f_succ_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)} {η : ℝ}
    (hmargin : HasDirectionalMargin A A_adv η) {α β lam : ℕ → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {τ_w : ℕ → Ω → Fin N → ℕ} {g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {K1 K2 K3 K4 K4_lam K5 : ℝ}
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    (hx₀ : MemLp (x 0) 2 μ) {n : ℕ} (hα : 0 ≤ α n) :
    μ[fun ω ↦ f (x (n + 1) ω) | ℱ n] ≤ᵐ[μ]
      fun ω ↦ f (x n ω) - α n * η * l1Norm (gradf (x n ω)) +
        2 * α n * (∑ w ∈ A_advᶜ, l1Norm (trackingError A gradf (x n ω) (y n ω) w)) +
        (L / 2) * α n ^ 2 * K5 ^ 2 := by
  have hgrad_meas := hp.stronglyMeasurable_gradf_x hf n
  have hgrad_L2 := hp.memLp_gradf_x hf hx₀ n
  have hg_L2 := hp.memLp_g_tilde n
  have hinner_int : Integrable (fun ω ↦ inner ℝ (gradf (x n ω)) (g_tilde n ω)) μ := by
    have heq : (fun ω ↦ inner ℝ (gradf (x n ω)) (g_tilde n ω)) =
        fun ω ↦ ∑ j : Fin d, gradf (x n ω) j * g_tilde n ω j := by
      ext ω; simp [PiLp.inner_apply, mul_comm]
    exact heq ▸ integrable_finsetSum _ fun j _ ↦
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp'
        hgrad_L2).integrable_mul
        ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp' hg_L2)
  let F_base : Ω → ℝ := fun ω ↦ f (x n ω) + (L / 2) * α n ^ 2 * K5 ^ 2
  have hF_meas : StronglyMeasurable[ℱ n] F_base :=
    (hp.stronglyMeasurable_f_x hf n).add stronglyMeasurable_const
  have hF_int : Integrable F_base μ := (hp.integrable_f_x hf hx₀ n).add (integrable_const _)
  have hpt : ∀ ω, f (x (n + 1) ω) ≤ F_base ω + α n * inner ℝ (gradf (x n ω)) (g_tilde n ω) := by
    intro ω
    have hquad := hf.apply_le_quadratic (x n ω) (x (n + 1) ω)
    rw [show x (n + 1) ω - x n ω = α n • g_tilde n ω by rw [hp.step_x n ω, add_sub_cancel_left],
      real_inner_smul_right, norm_smul, Real.norm_of_nonneg hα, mul_pow] at hquad
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hp.norm_g_tilde_le n ω) 2
    have hL_sq : (L / 2) * (α n ^ 2 * ‖g_tilde n ω‖ ^ 2) ≤ (L / 2) * α n ^ 2 * K5 ^ 2 := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (sq_nonneg (α n)))
        (half_pos hf.L_pos).le
      linarith
    dsimp only [F_base]; linarith
  have hmono : μ[fun ω ↦ f (x (n + 1) ω) | ℱ n] ≤ᵐ[μ]
      μ[F_base + (α n) • (fun ω ↦ inner ℝ (gradf (x n ω)) (g_tilde n ω)) | ℱ n] :=
    condExp_mono (hp.integrable_f_x hf hx₀ (n + 1)) (hF_int.add (hinner_int.smul (α n)))
      (ae_of_all _ hpt)
  have hF_ce : μ[F_base | ℱ n] = F_base := condExp_of_stronglyMeasurable (ℱ.le n) hF_meas hF_int
  filter_upwards [hmono, condExp_add hF_int (hinner_int.smul (α n)) (ℱ n),
    condExp_smul (μ := μ) (α n) (fun ω ↦ inner ℝ (gradf (x n ω)) (g_tilde n ω)) (ℱ n),
    condExp_inner_gradf_g_tilde hgrad_meas hgrad_L2 hg_L2,
    hp.condExp_g_tilde n] with ω hle hadd hsmul hcin hg_ce
  have hexp : μ[F_base + (α n) • (fun ω' ↦ inner ℝ (gradf (x n ω')) (g_tilde n ω')) | ℱ n] ω =
      F_base ω + α n * (inner ℝ (gradf (x n ω)) (idealSlowDrift A A_adv gradf (x n ω) (y n ω)) +
        inner ℝ (gradf (x n ω)) (biasSlowDrift A A_adv gradf (x n ω) (y n ω))) := by
    rw [hadd, Pi.add_apply, hF_ce, hsmul, Pi.smul_apply, smul_eq_mul, hcin, hg_ce, inner_add_right]
  have hideal := inner_gradf_idealSlowDrift_le hmargin gradf (x n ω) (y n ω)
  have hbias' : inner ℝ (gradf (x n ω)) (biasSlowDrift A A_adv gradf (x n ω) (y n ω)) ≤
      2 * ∑ w ∈ A_advᶜ, l1Norm (trackingError A gradf (x n ω) (y n ω) w) := by
    simpa only [trackingError_def] using inner_gradf_biasSlowDrift_le A A_adv gradf (x n ω) (y n ω)
  have hmul := mul_le_mul_of_nonneg_left (add_le_add hideal hbias') hα
  dsimp only [F_base] at hexp; linarith

/-- Slow-timescale conditional descent inequality directly from `SatisfiesDirectionalRobustness`:
there exists a uniform positive margin $\eta > 0$ such that the conditional descent bound holds at
every step $n$ with $\alpha_n \ge 0$. -/
theorem condExp_f_succ_le_of_robust {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)}
    (hrob : SatisfiesDirectionalRobustness A A_adv) {α β lam : ℕ → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {τ_w : ℕ → Ω → Fin N → ℕ} {g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {K1 K2 K3 K4 K4_lam K5 : ℝ}
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    (hx₀ : MemLp (x 0) 2 μ) :
    ∃ η > 0, ∀ {n : ℕ}, 0 ≤ α n →
      μ[fun ω ↦ f (x (n + 1) ω) | ℱ n] ≤ᵐ[μ]
        fun ω ↦ f (x n ω) - α n * η * l1Norm (gradf (x n ω)) +
          2 * α n * (∑ w ∈ A_advᶜ, l1Norm (trackingError A gradf (x n ω) (y n ω) w)) +
          (L / 2) * α n ^ 2 * K5 ^ 2 := by
  obtain ⟨η, hη_pos, hmargin⟩ := exists_hasDirectionalMargin_all hrob
  exact ⟨η, hη_pos, fun hα ↦ condExp_f_succ_le hf hmargin hp hx₀ hα⟩

/-! ### 4. Remark B.10 and Theorem B.5: Objective Convergence and Almost Sure Boundedness -/

/-- Master almost sure objective convergence and gradient-norm summability theorem: under smooth
coercive $f$, directional robustness, $L^2$-dominated staleness, and summable fast-drift bias and
variance series, $f(x_n)$ converges almost surely to a finite random variable and
$\sum_n \alpha_n \|\nabla f(x_n)\|_1 < \infty$ almost surely. -/
theorem ae_tendsto_f_and_summable_gradf {Ω : Type*} [mΩ : MeasurableSpace Ω]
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
    {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {K1 K2 K3 K4 K4_lam K5 : ℝ}
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    (hbias_sum : Summable (fun n ↦ K1 * β n * |lam n|))
    (hvar_sum : Summable (fun n ↦ K3 * (β n ^ 2 / lam n ^ 2)))
    (htaylor_sum : Summable (fun n ↦ K4_lam * (β n ^ 2 * lam n ^ 2)))
    (hx₀ : MemLp (x 0) 2 μ) (hy₀ : ∀ w ∈ A_advᶜ, MemLp (fun ω ↦ y 0 ω w) 2 μ) :
    (∀ᵐ ω ∂μ, ∃ f_lim : ℝ, Tendsto (fun n ↦ f (x n ω)) atTop (𝓝 f_lim)) ∧
      (∀ᵐ ω ∂μ, Summable (fun n ↦ α n * l1Norm (gradf (x n ω)))) := by
  obtain ⟨η, hη_pos, hmargin⟩ := exists_hasDirectionalMargin_all hrob
  let f_inf : ℝ := sInf (Set.range f)
  let X : ℕ → Ω → ℝ := fun n ω ↦ f (x n ω) - f_inf
  let Y : ℕ → Ω → ℝ := fun n ω ↦ α n * η * l1Norm (gradf (x n ω))
  let Z : ℕ → Ω → ℝ := fun n ω ↦
    2 * α n * (∑ w ∈ A_advᶜ, l1Norm (trackingError A gradf (x n ω) (y n ω) w)) +
      (L / 2) * α n ^ 2 * K5 ^ 2
  have herr_all : ∀ᵐ ω ∂μ, ∀ w ∈ A_advᶜ,
      Summable (fun n ↦ α n * l1Norm (trackingError A gradf (x n ω) (y n ω) w)) := by
    rw [eventually_all]; intro w
    by_cases hw : w ∈ A_advᶜ
    · filter_upwards [(ae_tracking_and_summable_master hf hstep hτ hp
        hbias_sum hvar_sum htaylor_sum hx₀ hw (hy₀ w hw)).2.2.2] with ω hω _; exact hω
    · exact ae_of_all _ fun _ h ↦ False.elim (hw h)
  have hZ_sum : ∀ᵐ ω ∂μ, Summable (fun n ↦ Z n ω) := by
    filter_upwards [herr_all] with ω hω
    have heq : (fun n ↦ 2 * α n * ∑ w ∈ A_advᶜ, l1Norm (trackingError A gradf (x n ω) (y n ω) w)) =
        fun n ↦ 2 * ∑ w ∈ A_advᶜ, α n * l1Norm (trackingError A gradf (x n ω) (y n ω) w) := by
      ext n; rw [mul_assoc, Finset.mul_sum]
    exact (heq ▸ (summable_sum fun w hw ↦ hω w hw).mul_left 2).add
      ((hstep.summable_α_sq.mul_left (L / 2)).mul_right (K5 ^ 2))
  have hrec : ∀ n, μ[X (n + 1) | ℱ n] ≤ᵐ[μ] fun ω ↦ (1 + 0) * X n ω - Y n ω + Z n ω := fun n ↦ by
    have hsub := condExp_sub (hp.integrable_f_x hf hx₀ (n + 1)) (integrable_const f_inf) (ℱ n)
    have hconst : μ[fun _ : Ω ↦ f_inf | ℱ n] = fun _ : Ω ↦ f_inf := condExp_const (ℱ.le n) f_inf
    filter_upwards [hsub, condExp_f_succ_le hf hmargin hp hx₀ (hstep.α_pos n).le] with ω hs hdesc
    have hs' : μ[X (n + 1) | ℱ n] ω = μ[fun ω' ↦ f (x (n + 1) ω') | ℱ n] ω - f_inf := by
      change μ[(fun ω' ↦ f (x (n + 1) ω')) - (fun _ ↦ f_inf) | ℱ n] ω = _
      rw [hs, Pi.sub_apply, hconst]
    rw [hs']; dsimp only [X, Y, Z]; linarith
  have hZ_nn : ∀ n, 0 ≤ᵐ[μ] Z n := fun n ↦ ae_of_all _ fun ω ↦ by
    have h1 : 0 ≤ ∑ w ∈ A_advᶜ, l1Norm (trackingError A gradf (x n ω) (y n ω) w) :=
      Finset.sum_nonneg fun _ _ ↦ l1Norm_nonneg _
    have hα_nn := (hstep.α_pos n).le; have hL_nn := hf.L_pos.le; dsimp only [Z]; positivity
  obtain ⟨hconv_X, hsum_Y⟩ := robbins_siegmund_ae_converges_and_summable
    (fun n ↦ (hp.stronglyMeasurable_f_x hf n).sub stronglyMeasurable_const)
    (fun n ↦ (continuous_l1Norm.comp_stronglyMeasurable
      (hp.stronglyMeasurable_gradf_x hf n)).const_mul (α n * η))
    (fun n ↦ ((Finset.stronglyMeasurable_fun_sum A_advᶜ fun w _ ↦
      continuous_l1Norm.comp_stronglyMeasurable (hp.adapted_trackingError hf w n)).const_mul
      (2 * α n)).add stronglyMeasurable_const)
    (fun n ↦ (hp.integrable_f_x hf hx₀ n).sub (integrable_const f_inf))
    (fun n ↦ ae_of_all _ fun ω ↦ sub_nonneg.mpr (hf.sInf_range_le (x n ω)))
    (fun n ↦ ae_of_all _ fun ω ↦ mul_nonneg (mul_nonneg (hstep.α_pos n).le hη_pos.le)
      (l1Norm_nonneg _))
    hZ_nn (fun _ ↦ le_rfl) summable_zero hZ_sum hrec
  refine ⟨hconv_X.mono fun ω ⟨x_lim, _, hx_lim⟩ ↦ ⟨x_lim + f_inf, ?_⟩, hsum_Y.mono fun ω hω ↦ ?_⟩
  · have heq : (fun n ↦ f (x n ω)) = fun n ↦ X n ω + f_inf := funext fun n ↦ by
      dsimp only [X]; ring
    rw [heq]; exact hx_lim.add_const f_inf
  · have heq : (fun n ↦ η⁻¹ * Y n ω) = fun n ↦ α n * l1Norm (gradf (x n ω)) := by
      ext n; dsimp only [Y]; field_simp [hη_pos.ne']
    exact heq ▸ hω.mul_left η⁻¹

/-- First-order specialization of almost sure objective convergence and gradient-norm summability
(`K1 = K3 = K4_lam = 0`) under `IsStepSizeSchedule α β`. -/
theorem ae_tendsto_f_and_summable_gradf_of_stepSize {Ω : Type*} [mΩ : MeasurableSpace Ω]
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
    {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {K1 K2 K3 K4 K4_lam K5 : ℝ}
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    (hK1 : K1 = 0) (hK3 : K3 = 0) (hK4_lam : K4_lam = 0)
    (hx₀ : MemLp (x 0) 2 μ) (hy₀ : ∀ w ∈ A_advᶜ, MemLp (fun ω ↦ y 0 ω w) 2 μ) :
    (∀ᵐ ω ∂μ, ∃ f_lim : ℝ, Tendsto (fun n ↦ f (x n ω)) atTop (𝓝 f_lim)) ∧
      (∀ᵐ ω ∂μ, Summable (fun n ↦ α n * l1Norm (gradf (x n ω)))) :=
  ae_tendsto_f_and_summable_gradf hf hrob hstep hτ hp
    (by simp [hK1]) (by simp [hK3]) (by simp [hK4_lam]) hx₀ hy₀

/-- Zeroth-order specialization of almost sure objective convergence and gradient-norm summability
under `IsZerothOrderStepSizeSchedule α β lam`. -/
theorem ae_tendsto_f_and_summable_gradf_of_zerothOrderStepSize {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)}
    (hrob : SatisfiesDirectionalRobustness A A_adv)
    {α β lam : ℕ → ℝ} (hzo : IsZerothOrderStepSizeSchedule α β lam)
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {τ_w : ℕ → Ω → Fin N → ℕ} {τ : Ω → ℕ} (hτ : IsL2DominatedStaleness μ τ_w τ)
    {g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {K1 K2 K3 K4 K4_lam K5 : ℝ}
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    (hx₀ : MemLp (x 0) 2 μ) (hy₀ : ∀ w ∈ A_advᶜ, MemLp (fun ω ↦ y 0 ω w) 2 μ) :
    (∀ᵐ ω ∂μ, ∃ f_lim : ℝ, Tendsto (fun n ↦ f (x n ω)) atTop (𝓝 f_lim)) ∧
      (∀ᵐ ω ∂μ, Summable (fun n ↦ α n * l1Norm (gradf (x n ω)))) :=
  ae_tendsto_f_and_summable_gradf hf hrob hzo.toIsStepSizeSchedule hτ hp
    (summable_bias_of_zerothOrder hzo K1) (hzo.summable_β_sq_div_lam_sq.mul_left K3)
    (hzo.summable_β_sq_mul_lam_sq.mul_left K4_lam) hx₀ hy₀

/-- Master almost sure iterate boundedness theorem: under smooth coercive $f$, directional
robustness, $L^2$-dominated staleness, and summable fast-drift bias and variance series, the
objective sequence $f(x_n)$ stays in a compact sublevel set almost surely, the global iterate
sequence $(\|x_n\|)$ is almost surely bounded above, and for every honest worker
$w \in \mathcal{A}^c$ the auxiliary iterate sequence $(\|y_n^{(w)}\|)$ is almost surely bounded
above. -/
theorem ae_bddAbove_iterates {Ω : Type*} [mΩ : MeasurableSpace Ω]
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
    {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {K1 K2 K3 K4 K4_lam K5 : ℝ}
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    (hbias_sum : Summable (fun n ↦ K1 * β n * |lam n|))
    (hvar_sum : Summable (fun n ↦ K3 * (β n ^ 2 / lam n ^ 2)))
    (htaylor_sum : Summable (fun n ↦ K4_lam * (β n ^ 2 * lam n ^ 2)))
    (hx₀ : MemLp (x 0) 2 μ) (hy₀ : ∀ w ∈ A_advᶜ, MemLp (fun ω ↦ y 0 ω w) 2 μ) :
    (∀ᵐ ω ∂μ, ∃ c : ℝ, ∀ n, f (x n ω) ≤ c) ∧
      (∀ᵐ ω ∂μ, BddAbove (Set.range fun n ↦ ‖x n ω‖)) ∧
      (∀ w ∈ A_advᶜ, ∀ᵐ ω ∂μ, BddAbove (Set.range fun n ↦ ‖y n ω w‖)) := by
  have hf_bdd : ∀ᵐ ω ∂μ, ∃ c : ℝ, ∀ n, f (x n ω) ≤ c := by
    filter_upwards [(ae_tendsto_f_and_summable_gradf hf hrob hstep hτ hp
      hbias_sum hvar_sum htaylor_sum hx₀ hy₀).1] with ω ⟨_, hf_lim⟩
    obtain ⟨c, hc⟩ := hf_lim.bddAbove_range
    exact ⟨c, fun n ↦ hc (Set.mem_range_self n)⟩
  have hx_bdd : ∀ᵐ ω ∂μ, BddAbove (Set.range fun n ↦ ‖x n ω‖) := by
    filter_upwards [hf_bdd] with ω ⟨c, hc⟩
    obtain ⟨R, hR⟩ := (hf.isCompact_sublevel c).isBounded.exists_norm_le
    exact ⟨R, by rintro _ ⟨n, rfl⟩; exact hR (x n ω) (hc n)⟩
  refine ⟨hf_bdd, hx_bdd, fun w hw ↦ ?_⟩
  let A_bar : ℝ := canonicalDictBound A
  have hA : IsDictionaryBound A A_bar := isDictionaryBound_canonicalDictBound A
  filter_upwards [hx_bdd, (ae_tracking_and_summable_master hf hstep hτ hp
    hbias_sum hvar_sum htaylor_sum hx₀ hw (hy₀ w hw)).2.1] with ω ⟨R_x, hR_x⟩ he_lim
  obtain ⟨R_e, hR_e⟩ := he_lim.bddAbove_range
  refine ⟨R_e + A_bar * (‖gradf 0‖ + L * R_x), ?_⟩
  rintro _ ⟨n, rfl⟩
  have hgrad_le : ‖gradf (x n ω)‖ ≤ ‖gradf 0‖ + L * R_x := by
    have h1 : ‖gradf (x n ω)‖ ≤ ‖gradf 0‖ + ‖gradf (x n ω) - gradf 0‖ := by
      simpa only [add_sub_cancel] using norm_add_le (gradf 0) (gradf (x n ω) - gradf 0)
    have h2 : ‖gradf (x n ω) - gradf 0‖ ≤ L * ‖x n ω‖ := by
      simpa only [sub_zero] using hf.lipschitz_grad (x n ω) 0
    have h3 : L * ‖x n ω‖ ≤ L * R_x :=
      mul_le_mul_of_nonneg_left (hR_x (Set.mem_range_self n)) hf.L_pos.le
    linarith
  have hy_le : ‖y n ω w‖ ≤
      ‖trackingError A gradf (x n ω) (y n ω) w‖ + ‖dictTranspose A w (gradf (x n ω))‖ := by
    simpa only [trackingError_def, sub_add_cancel] using
      norm_add_le (trackingError A gradf (x n ω) (y n ω) w) (dictTranspose A w (gradf (x n ω)))
  have hdt_le : ‖dictTranspose A w (gradf (x n ω))‖ ≤ A_bar * (‖gradf 0‖ + L * R_x) :=
    (hA.norm_dictTranspose_le w _).trans (mul_le_mul_of_nonneg_left hgrad_le hA.pos.le)
  have he_le : ‖trackingError A gradf (x n ω) (y n ω) w‖ ≤ R_e := hR_e (Set.mem_range_self n)
  linarith

/-- First-order specialization of almost sure iterate boundedness (`K1 = K3 = K4_lam = 0`) under
`IsStepSizeSchedule α β`. -/
theorem ae_bddAbove_iterates_of_stepSize {Ω : Type*} [mΩ : MeasurableSpace Ω]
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
    {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {K1 K2 K3 K4 K4_lam K5 : ℝ}
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    (hK1 : K1 = 0) (hK3 : K3 = 0) (hK4_lam : K4_lam = 0)
    (hx₀ : MemLp (x 0) 2 μ) (hy₀ : ∀ w ∈ A_advᶜ, MemLp (fun ω ↦ y 0 ω w) 2 μ) :
    (∀ᵐ ω ∂μ, ∃ c : ℝ, ∀ n, f (x n ω) ≤ c) ∧
      (∀ᵐ ω ∂μ, BddAbove (Set.range fun n ↦ ‖x n ω‖)) ∧
      (∀ w ∈ A_advᶜ, ∀ᵐ ω ∂μ, BddAbove (Set.range fun n ↦ ‖y n ω w‖)) :=
  ae_bddAbove_iterates hf hrob hstep hτ hp
    (by simp [hK1]) (by simp [hK3]) (by simp [hK4_lam]) hx₀ hy₀

/-- Zeroth-order specialization of almost sure iterate boundedness under
`IsZerothOrderStepSizeSchedule α β lam`. -/
theorem ae_bddAbove_iterates_of_zerothOrderStepSize {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)}
    (hrob : SatisfiesDirectionalRobustness A A_adv)
    {α β lam : ℕ → ℝ} (hzo : IsZerothOrderStepSizeSchedule α β lam)
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {τ_w : ℕ → Ω → Fin N → ℕ} {τ : Ω → ℕ} (hτ : IsL2DominatedStaleness μ τ_w τ)
    {g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {K1 K2 K3 K4 K4_lam K5 : ℝ}
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    (hx₀ : MemLp (x 0) 2 μ) (hy₀ : ∀ w ∈ A_advᶜ, MemLp (fun ω ↦ y 0 ω w) 2 μ) :
    (∀ᵐ ω ∂μ, ∃ c : ℝ, ∀ n, f (x n ω) ≤ c) ∧
      (∀ᵐ ω ∂μ, BddAbove (Set.range fun n ↦ ‖x n ω‖)) ∧
      (∀ w ∈ A_advᶜ, ∀ᵐ ω ∂μ, BddAbove (Set.range fun n ↦ ‖y n ω w‖)) :=
  ae_bddAbove_iterates hf hrob hzo.toIsStepSizeSchedule hτ hp
    (summable_bias_of_zerothOrder hzo K1) (hzo.summable_β_sq_div_lam_sq.mul_left K3)
    (hzo.summable_β_sq_mul_lam_sq.mul_left K4_lam) hx₀ hy₀

end Papers.arxiv_2605_09337
