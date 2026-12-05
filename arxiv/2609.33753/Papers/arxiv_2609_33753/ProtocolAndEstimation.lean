module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Yuan Shen, "Concurrent Coded
   Signal-Multiplexing Ranging for Half-Duplex Asynchronous Networks", arXiv:2609.33753 (v1),
   https://arxiv.org/abs/2609.33753. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2609.33753/README.md.
-/

public import Papers.arxiv_2609_33753.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Protocol Mechanics, Synchronization Interval, and Range Estimation

Formalizes clock-offset cancellation, uniform ML synchronization interval estimation, full-network
CC-SM-NR coverage, reciprocal events, noiseless ToF / weighted range estimation, and the
`N = 10`, `R = 5` Table I schedule under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.33753».observedTimeInterval_observedTimestamp`,
  `Papers.«arxiv-2609.33753».observedTimeInterval_observedTimestamp_noiseless`: offset
  cancellation (`\label{eq:D_definition}`).
* `Papers.«arxiv-2609.33753».observedSyncInterval`, `Papers.«arxiv-2609.33753».syncLikelihood`,
  `Papers.«arxiv-2609.33753».uniformSyncLikelihood`,
  `Papers.«arxiv-2609.33753».closedUniformSyncLikelihood`,
  `Papers.«arxiv-2609.33753».uniformSyncEst`: ML synchronization interval optimality over `0 < T`.
* `Papers.«arxiv-2609.33753».protocolDirObsCount_pos_of_bidirectionallyFeasible`: full-network
  bidirectional observation coverage including reference node `0`.
* `Papers.«arxiv-2609.33753».IsReciprocalProtocolRounds`, `Papers.«arxiv-2609.33753».tofEstimate`,
  `Papers.«arxiv-2609.33753».rangeEstimate`, `Papers.«arxiv-2609.33753».combinedRangeEstimate`:
  reciprocal events, ToF recovery, and weighted range estimation.
* `Papers.«arxiv-2609.33753».table1Schedule`: concrete `5 × 9` schedule for `N = 10`, `R = 5`.

## Source correspondence

* `arXiv:2609.33753v1`, `CC_SMNR_v8.tex`, Section II-B (`\label{eq:D_definition}`),
  Section III-A--C (`\label{eq:T_observed}`, `\label{eq:T_ML_generic}`, `\label{eq:T_uniform}`,
  `\label{tab:schedule_example}`), and Section III-D (`\label{eq:ToF_identity}`,
  `\label{eq:ToF_estimator}`, `\label{eq:weighted_ToF}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_33753

open Finset

/-! ### Section II-B: Clock-Offset Cancellation -/

/-- Timestamp differences cancel the clock offset `θ`, leaving the scaled true interval plus the
difference of measurement errors. -/
theorem observedTimeInterval_observedTimestamp (e θ t₁ t₂ w₁ w₂ : ℝ) :
    observedTimeInterval (observedTimestamp e θ t₁ w₁) (observedTimestamp e θ t₂ w₂) =
      clockSkew e * trueTimeInterval t₁ t₂ + (w₂ - w₁) := by
  simp only [observedTimeInterval_apply, observedTimestamp_apply, trueTimeInterval_apply,
    clockSkew_apply]
  ring

/-- In the noiseless regime, the observed timestamp interval equals `clockSkew e` times the true
time interval. -/
theorem observedTimeInterval_observedTimestamp_noiseless (e θ t₁ t₂ : ℝ) :
    observedTimeInterval (observedTimestamp e θ t₁ 0) (observedTimestamp e θ t₂ 0) =
      clockSkew e * trueTimeInterval t₁ t₂ := by
  rw [observedTimeInterval_observedTimestamp]; ring

/-- Observed timestamp differences are invariant under changes of the clock offset `θ`. -/
theorem observedTimeInterval_observedTimestamp_offset_independent
    (e θ₁ θ₂ t₁ t₂ w₁ w₂ : ℝ) :
    observedTimeInterval (observedTimestamp e θ₁ t₁ w₁) (observedTimestamp e θ₁ t₂ w₂) =
      observedTimeInterval (observedTimestamp e θ₂ t₁ w₁) (observedTimestamp e θ₂ t₂ w₂) := by
  rw [observedTimeInterval_observedTimestamp, observedTimeInterval_observedTimestamp]

/-! ### Section III-B: Synchronization Interval and Uniform ML Estimation -/

/-- Synchronization interval `k * T = (1 + e) * T` measured at frequency deviation `e`. -/
def observedSyncInterval (e T : ℝ) : ℝ := clockSkew e * T

theorem observedSyncInterval_def : observedSyncInterval = fun e T ↦ clockSkew e * T := by rfl

@[simp]
theorem observedSyncInterval_apply (e T : ℝ) :
    observedSyncInterval e T = clockSkew e * T := by rfl

/-- Both reference broadcasts share propagation delay `d`, so their noiseless timestamp
difference equals `observedSyncInterval e T`. -/
theorem observedSyncInterval_eq_timestamp_diff (e θ t₀ d T : ℝ) :
    observedTimeInterval (observedTimestamp e θ (t₀ + d) 0)
        (observedTimestamp e θ (t₀ + T + d) 0) =
      observedSyncInterval e T := by
  rw [observedTimeInterval_observedTimestamp_noiseless, observedSyncInterval_apply,
    trueTimeInterval_apply]; ring

/-- Induced joint likelihood `∏_n T⁻¹ * h_n (T_obs n / T - 1)` of `T` under per-node
frequency-deviation densities `h`. -/
noncomputable def syncLikelihood {N : ℕ} (h : Fin N → ℝ → ℝ) (T_obs : Fin N → ℝ) (T : ℝ) : ℝ :=
  ∏ n : Fin N, T⁻¹ * h n (T_obs n / T - 1)

theorem syncLikelihood_def {N : ℕ} (h : Fin N → ℝ → ℝ) (T_obs : Fin N → ℝ) :
    syncLikelihood h T_obs = fun T ↦ ∏ n : Fin N, T⁻¹ * h n (T_obs n / T - 1) := by rfl

@[simp]
theorem syncLikelihood_apply {N : ℕ} (h : Fin N → ℝ → ℝ) (T_obs : Fin N → ℝ) (T : ℝ) :
    syncLikelihood h T_obs T = ∏ n : Fin N, T⁻¹ * h n (T_obs n / T - 1) := by rfl

/-- Induced uniform likelihood of `T` on `(-eMax, eMax]` via
`TauCeti.Probability.uniformPDFReal`. -/
noncomputable def uniformSyncLikelihood {N : ℕ} (eMax : ℝ) (T_obs : Fin N → ℝ) (T : ℝ) : ℝ :=
  ∏ n : Fin N, T⁻¹ * TauCeti.Probability.uniformPDFReal (-eMax) eMax (T_obs n / T - 1)

theorem uniformSyncLikelihood_def {N : ℕ} (eMax : ℝ) (T_obs : Fin N → ℝ) :
    uniformSyncLikelihood eMax T_obs = fun T ↦ ∏ n : Fin N,
      T⁻¹ * TauCeti.Probability.uniformPDFReal (-eMax) eMax (T_obs n / T - 1) := by rfl

@[simp]
theorem uniformSyncLikelihood_apply {N : ℕ} (eMax : ℝ) (T_obs : Fin N → ℝ) (T : ℝ) :
    uniformSyncLikelihood eMax T_obs T = ∏ n : Fin N,
      T⁻¹ * TauCeti.Probability.uniformPDFReal (-eMax) eMax (T_obs n / T - 1) := by rfl

/-- `uniformSyncLikelihood` equals `syncLikelihood` for `uniformPDFReal (-eMax) eMax`. -/
theorem uniformSyncLikelihood_eq_syncLikelihood {N : ℕ} (eMax : ℝ) (T_obs : Fin N → ℝ) (T : ℝ) :
    uniformSyncLikelihood eMax T_obs T =
      syncLikelihood (fun _ ↦ TauCeti.Probability.uniformPDFReal (-eMax) eMax) T_obs T := by rfl

/-- Real-valued uniform density on the closed interval `[a, b]`. -/
noncomputable def closedUniformPDFReal (a b x : ℝ) : ℝ :=
  if x ∈ Set.Icc a b then (b - a)⁻¹ else 0

theorem closedUniformPDFReal_def (a b : ℝ) :
    closedUniformPDFReal a b = fun x ↦ if x ∈ Set.Icc a b then (b - a)⁻¹ else 0 := by rfl

@[simp]
theorem closedUniformPDFReal_of_mem {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    closedUniformPDFReal a b x = (b - a)⁻¹ := by simp [closedUniformPDFReal, hx]

@[simp]
theorem closedUniformPDFReal_of_notMem {a b x : ℝ} (hx : x ∉ Set.Icc a b) :
    closedUniformPDFReal a b x = 0 := by simp [closedUniformPDFReal, hx]

/-- Away from the left endpoint `a`, `closedUniformPDFReal a b` agrees pointwise with
`TauCeti.Probability.uniformPDFReal a b`. -/
theorem closedUniformPDFReal_eq_uniformPDFReal_of_ne_left {a b x : ℝ} (hx : x ≠ a) :
    closedUniformPDFReal a b x = TauCeti.Probability.uniformPDFReal a b x := by
  by_cases hIcc : x ∈ Set.Icc a b
  · rw [closedUniformPDFReal_of_mem hIcc,
      TauCeti.Probability.uniformPDFReal_of_mem ⟨lt_of_le_of_ne hIcc.1 hx.symm, hIcc.2⟩]
  · rw [closedUniformPDFReal_of_notMem hIcc,
      TauCeti.Probability.uniformPDFReal_of_notMem fun h ↦ hIcc (Set.Ioc_subset_Icc_self h)]

/-- Induced uniform likelihood of `T` on the closed interval `[-eMax, eMax]`. -/
noncomputable def closedUniformSyncLikelihood {N : ℕ}
    (eMax : ℝ) (T_obs : Fin N → ℝ) (T : ℝ) : ℝ :=
  ∏ n : Fin N, T⁻¹ * closedUniformPDFReal (-eMax) eMax (T_obs n / T - 1)

theorem closedUniformSyncLikelihood_def {N : ℕ} (eMax : ℝ) (T_obs : Fin N → ℝ) :
    closedUniformSyncLikelihood eMax T_obs = fun T ↦
      ∏ n : Fin N, T⁻¹ * closedUniformPDFReal (-eMax) eMax (T_obs n / T - 1) := by rfl

@[simp]
theorem closedUniformSyncLikelihood_apply {N : ℕ} (eMax : ℝ) (T_obs : Fin N → ℝ) (T : ℝ) :
    closedUniformSyncLikelihood eMax T_obs T =
      ∏ n : Fin N, T⁻¹ * closedUniformPDFReal (-eMax) eMax (T_obs n / T - 1) := by rfl

/-- `closedUniformSyncLikelihood` equals `syncLikelihood` for `closedUniformPDFReal`. -/
theorem closedUniformSyncLikelihood_eq_syncLikelihood {N : ℕ}
    (eMax : ℝ) (T_obs : Fin N → ℝ) (T : ℝ) :
    closedUniformSyncLikelihood eMax T_obs T =
      syncLikelihood (fun _ ↦ closedUniformPDFReal (-eMax) eMax) T_obs T := by rfl

/-- ML estimator `(max_n T_obs n) / (1 + eMax)` of the synchronization interval under uniform
frequency deviations. -/
noncomputable def uniformSyncEst {N : ℕ} [NeZero N] (eMax : ℝ) (T_obs : Fin N → ℝ) : ℝ :=
  (univ.sup' univ_nonempty T_obs) / (1 + eMax)

theorem uniformSyncEst_def {N : ℕ} [NeZero N] (eMax : ℝ) :
    uniformSyncEst (N := N) eMax =
      fun T_obs ↦ (univ.sup' univ_nonempty T_obs) / (1 + eMax) := by rfl

@[simp]
theorem uniformSyncEst_apply {N : ℕ} [NeZero N] (eMax : ℝ) (T_obs : Fin N → ℝ) :
    uniformSyncEst eMax T_obs = (univ.sup' univ_nonempty T_obs) / (1 + eMax) := by rfl

/-- Under `uniformMeasure (-eMax) eMax` with `0 < eMax`, `uniformPDFReal (-eMax) eMax` is almost
surely strictly positive. -/
theorem ae_uniformPDFReal_pos {eMax : ℝ} (heMax : 0 < eMax) :
    ∀ᵐ x ∂TauCeti.Probability.uniformMeasure (-eMax) eMax,
      0 < TauCeti.Probability.uniformPDFReal (-eMax) eMax x := by
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := -eMax) (b := eMax)]
    with x hx
  rw [TauCeti.Probability.uniformPDFReal_of_mem hx]
  exact inv_pos.mpr (by linarith)

private theorem density_likelihood_pos {N : ℕ} {s : Set ℝ} {f : ℝ → ℝ}
    {eMax T : ℝ} {T_obs : Fin N → ℝ} (heMax : 0 < eMax) (hT : 0 < T)
    (hf_mem : ∀ x ∈ s, f x = (2 * eMax)⁻¹) (hmem : ∀ n, T_obs n / T - 1 ∈ s) :
    0 < ∏ n : Fin N, T⁻¹ * f (T_obs n / T - 1) :=
  prod_pos fun n _ ↦ by rw [hf_mem _ (hmem n)]; positivity

private theorem density_likelihood_le_and_lt {N : ℕ} [NeZero N] {s : Set ℝ} {f : ℝ → ℝ}
    {eMax T : ℝ} {T_obs : Fin N → ℝ} (hs : s ⊆ Set.Icc (-eMax) eMax) (heMax_pos : 0 < eMax)
    (hf_mem : ∀ x ∈ s, f x = (2 * eMax)⁻¹) (hf_notMem : ∀ x ∉ s, f x = 0)
    (hmem_est : ∀ n, T_obs n / uniformSyncEst eMax T_obs - 1 ∈ s)
    (hT_hat_pos : 0 < uniformSyncEst eMax T_obs) (hT : 0 < T) :
    (∏ n : Fin N, T⁻¹ * f (T_obs n / T - 1)) ≤
      (∏ n : Fin N,
        (uniformSyncEst eMax T_obs)⁻¹ * f (T_obs n / uniformSyncEst eMax T_obs - 1)) ∧
      (T ≠ uniformSyncEst eMax T_obs →
        (∏ n : Fin N, T⁻¹ * f (T_obs n / T - 1)) <
          (∏ n : Fin N, (uniformSyncEst eMax T_obs)⁻¹ *
            f (T_obs n / uniformSyncEst eMax T_obs - 1))) := by
  have hL_hat_pos := density_likelihood_pos heMax_pos hT_hat_pos hf_mem hmem_est
  have hval_hat : (∏ n : Fin N, (uniformSyncEst eMax T_obs)⁻¹ *
      f (T_obs n / uniformSyncEst eMax T_obs - 1)) =
      ((uniformSyncEst eMax T_obs)⁻¹ * (2 * eMax)⁻¹) ^ N := by
    rw [prod_congr rfl fun n _ ↦ by rw [hf_mem _ (hmem_est n)]]; simp [prod_const]
  by_cases hmem : ∀ n, T_obs n / T - 1 ∈ s
  · have hsup_le : univ.sup' univ_nonempty T_obs ≤ (1 + eMax) * T :=
      sup'_le univ_nonempty _ fun n _ ↦ (div_le_iff₀ hT).mp (by linarith [(hs (hmem n)).2])
    have h_hat_le : uniformSyncEst eMax T_obs ≤ T := by
      rw [uniformSyncEst_apply, div_le_iff₀ (by linarith : 0 < 1 + eMax)]; linarith [hsup_le]
    have hval : (∏ n : Fin N, T⁻¹ * f (T_obs n / T - 1)) = (T⁻¹ * (2 * eMax)⁻¹) ^ N := by
      rw [prod_congr rfl fun n _ ↦ by rw [hf_mem _ (hmem n)]]; simp [prod_const]
    have hbase_nonneg : 0 ≤ T⁻¹ * (2 * eMax)⁻¹ := by positivity
    refine ⟨?_, fun hne ↦ ?_⟩
    · rw [hval, hval_hat]
      exact pow_le_pow_left₀ hbase_nonneg
        (mul_le_mul_of_nonneg_right (inv_anti₀ hT_hat_pos h_hat_le) (by positivity)) N
    · rw [hval, hval_hat]
      exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_right
        (inv_strictAnti₀ hT_hat_pos (lt_of_le_of_ne h_hat_le hne.symm)) (by positivity))
        hbase_nonneg (NeZero.ne N)
  · push Not at hmem; rcases hmem with ⟨n₀, hn₀⟩
    rw [prod_eq_zero (mem_univ n₀) (by rw [hf_notMem _ hn₀, mul_zero])]
    exact ⟨hL_hat_pos.le, fun _ ↦ hL_hat_pos⟩

private lemma uniformSyncEst_upper_bound {N : ℕ} [NeZero N] {eMax T₀ : ℝ}
    {T_obs : Fin N → ℝ} (heMax_pos : 0 < eMax) (hT₀_pos : 0 < T₀)
    (hT_hat_pos : 0 < uniformSyncEst eMax T_obs) (hhigh : ∀ n, T_obs n / T₀ - 1 ≤ eMax) :
    uniformSyncEst eMax T_obs ≤ T₀ ∧
      ∀ n, T_obs n / uniformSyncEst eMax T_obs - 1 ≤ eMax := by
  have h1pe : 0 < 1 + eMax := by linarith
  have hsup_le : univ.sup' univ_nonempty T_obs ≤ (1 + eMax) * T₀ :=
    sup'_le univ_nonempty _ fun n _ ↦ (div_le_iff₀ hT₀_pos).mp (by linarith [hhigh n])
  refine ⟨by rw [uniformSyncEst_apply, div_le_iff₀ h1pe]; linarith [hsup_le], fun n ↦ ?_⟩
  have hmul : (1 + eMax) * uniformSyncEst eMax T_obs = univ.sup' univ_nonempty T_obs := by
    rw [uniformSyncEst_apply]; exact mul_div_cancel₀ _ h1pe.ne'
  have hle : T_obs n ≤ (1 + eMax) * uniformSyncEst eMax T_obs :=
    (le_sup' T_obs (mem_univ n)).trans_eq hmul.symm
  linarith [(div_le_iff₀ hT_hat_pos).mpr hle]

/-- When a feasible `T₀ > 0` places every `T_obs n / T₀ - 1` inside `(-eMax, eMax]`,
`uniformSyncEst eMax T_obs` is positive and keeps every `T_obs n / T_hat - 1` inside
`(-eMax, eMax]`. -/
theorem uniformSyncEst_pos_and_mem_Ioc {N : ℕ} [NeZero N] {eMax : ℝ} {T_obs : Fin N → ℝ}
    (heMax_pos : 0 < eMax) (heMax_lt : eMax < 1)
    (hfeas : ∃ T₀ > 0, ∀ n, T_obs n / T₀ - 1 ∈ Set.Ioc (-eMax) eMax) :
    0 < uniformSyncEst eMax T_obs ∧
      ∀ n, T_obs n / uniformSyncEst eMax T_obs - 1 ∈ Set.Ioc (-eMax) eMax := by
  rcases hfeas with ⟨T₀, hT₀_pos, hT₀_mem⟩
  have h1me : 0 < 1 - eMax := by linarith
  have h_low : ∀ n, (1 - eMax) * T₀ < T_obs n := fun n ↦
    (lt_div_iff₀ hT₀_pos).mp (by linarith [(hT₀_mem n).1])
  obtain ⟨n₀, _⟩ := exists_mem_eq_sup' univ_nonempty T_obs
  have hT_hat_pos : 0 < uniformSyncEst eMax T_obs := div_pos (lt_of_lt_of_le
    (lt_trans (mul_pos h1me hT₀_pos) (h_low n₀)) (le_sup' T_obs (mem_univ n₀))) (by linarith)
  obtain ⟨hT_hat_le, hhigh⟩ :=
    uniformSyncEst_upper_bound heMax_pos hT₀_pos hT_hat_pos fun n ↦ (hT₀_mem n).2
  exact ⟨hT_hat_pos, fun n ↦ ⟨by linarith [(lt_div_iff₀ hT_hat_pos).mpr (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left hT_hat_le h1me.le) (h_low n))], hhigh n⟩⟩

private lemma uniformPDFReal_mem_val {eMax x : ℝ} (hx : x ∈ Set.Ioc (-eMax) eMax) :
    TauCeti.Probability.uniformPDFReal (-eMax) eMax x = (2 * eMax)⁻¹ := by
  rw [TauCeti.Probability.uniformPDFReal_of_mem hx]; ring_nf

private lemma closedUniformPDFReal_mem_val {eMax x : ℝ} (hx : x ∈ Set.Icc (-eMax) eMax) :
    closedUniformPDFReal (-eMax) eMax x = (2 * eMax)⁻¹ := by
  rw [closedUniformPDFReal_of_mem hx]; ring_nf

/-- `uniformSyncLikelihood` is strictly positive at `uniformSyncEst eMax T_obs`. -/
theorem uniformSyncLikelihood_pos_at_est {N : ℕ} [NeZero N] {eMax : ℝ} {T_obs : Fin N → ℝ}
    (heMax_pos : 0 < eMax) (heMax_lt : eMax < 1)
    (hfeas : ∃ T₀ > 0, ∀ n, T_obs n / T₀ - 1 ∈ Set.Ioc (-eMax) eMax) :
    0 < uniformSyncLikelihood eMax T_obs (uniformSyncEst eMax T_obs) := by
  obtain ⟨hpos, hmem⟩ := uniformSyncEst_pos_and_mem_Ioc heMax_pos heMax_lt hfeas
  rw [uniformSyncLikelihood_apply]
  exact density_likelihood_pos heMax_pos hpos (fun _ hx ↦ uniformPDFReal_mem_val hx) hmem

/-- Global optimality of `uniformSyncEst` for `uniformSyncLikelihood` (induced density with
`TauCeti.Probability.uniformPDFReal` on `Set.Ioc (-eMax) eMax`). -/
theorem uniformSyncLikelihood_le_uniformSyncEst {N : ℕ} [NeZero N] {eMax : ℝ}
    {T_obs : Fin N → ℝ} (heMax_pos : 0 < eMax) (heMax_lt : eMax < 1)
    (hfeas : ∃ T₀ > 0, ∀ n, T_obs n / T₀ - 1 ∈ Set.Ioc (-eMax) eMax)
    {T : ℝ} (hT : 0 < T) :
    uniformSyncLikelihood eMax T_obs T ≤
      uniformSyncLikelihood eMax T_obs (uniformSyncEst eMax T_obs) := by
  obtain ⟨hpos, hmem⟩ := uniformSyncEst_pos_and_mem_Ioc heMax_pos heMax_lt hfeas
  simpa only [uniformSyncLikelihood_apply] using
    (density_likelihood_le_and_lt Set.Ioc_subset_Icc_self heMax_pos
      (fun _ hx ↦ uniformPDFReal_mem_val hx)
      (fun _ hx ↦ TauCeti.Probability.uniformPDFReal_of_notMem hx) hmem hpos hT).1

/-- Strict uniqueness of the global maximizer `uniformSyncEst` for `uniformSyncLikelihood` over
`0 < T`. -/
theorem uniformSyncLikelihood_lt_uniformSyncEst {N : ℕ} [NeZero N] {eMax : ℝ}
    {T_obs : Fin N → ℝ} (heMax_pos : 0 < eMax) (heMax_lt : eMax < 1)
    (hfeas : ∃ T₀ > 0, ∀ n, T_obs n / T₀ - 1 ∈ Set.Ioc (-eMax) eMax)
    {T : ℝ} (hT : 0 < T) (hne : T ≠ uniformSyncEst eMax T_obs) :
    uniformSyncLikelihood eMax T_obs T <
      uniformSyncLikelihood eMax T_obs (uniformSyncEst eMax T_obs) := by
  obtain ⟨hpos, hmem⟩ := uniformSyncEst_pos_and_mem_Ioc heMax_pos heMax_lt hfeas
  simpa only [uniformSyncLikelihood_apply] using
    (density_likelihood_le_and_lt Set.Ioc_subset_Icc_self heMax_pos
      (fun _ hx ↦ uniformPDFReal_mem_val hx)
      (fun _ hx ↦ TauCeti.Probability.uniformPDFReal_of_notMem hx) hmem hpos hT).2 hne

/-- Characterization of global maximizers of `uniformSyncLikelihood` over `0 < T`. -/
theorem uniformSyncLikelihood_eq_max_iff {N : ℕ} [NeZero N] {eMax : ℝ} {T_obs : Fin N → ℝ}
    (heMax_pos : 0 < eMax) (heMax_lt : eMax < 1)
    (hfeas : ∃ T₀ > 0, ∀ n, T_obs n / T₀ - 1 ∈ Set.Ioc (-eMax) eMax)
    {T : ℝ} (hT : 0 < T) :
    uniformSyncLikelihood eMax T_obs T =
        uniformSyncLikelihood eMax T_obs (uniformSyncEst eMax T_obs) ↔
      T = uniformSyncEst eMax T_obs :=
  ⟨fun heq ↦ by_contradiction fun hne ↦
    (uniformSyncLikelihood_lt_uniformSyncEst heMax_pos heMax_lt hfeas hT hne).ne heq,
   fun heq ↦ heq ▸ rfl⟩

/-- When `e n ≤ eMax` and `T_obs n = observedSyncInterval (e n) T_true`, `uniformSyncEst` does
not exceed `T_true`. -/
theorem uniformSyncEst_le_of_observed {N : ℕ} [NeZero N] {eMax T_true : ℝ}
    {e T_obs : Fin N → ℝ} (heMax_pos : 0 < eMax) (hT_pos : 0 < T_true)
    (he : ∀ n, e n ≤ eMax) (hobs : ∀ n, T_obs n = observedSyncInterval (e n) T_true) :
    uniformSyncEst eMax T_obs ≤ T_true := by
  rw [uniformSyncEst_apply, div_le_iff₀ (by linarith : 0 < 1 + eMax)]
  have hsup : univ.sup' univ_nonempty T_obs ≤ (1 + eMax) * T_true := sup'_le univ_nonempty _
    fun n _ ↦ by rw [hobs n, observedSyncInterval_apply, clockSkew_apply]; nlinarith [he n]
  linarith [hsup]

/-- Generative model optimality for `uniformSyncLikelihood`: when `e n ∈ (-eMax, eMax]` and
`T_obs n = observedSyncInterval (e n) T_true`, `uniformSyncEst eMax T_obs ≤ T_true` and uniquely
maximizes `uniformSyncLikelihood eMax T_obs` over `0 < T`. -/
theorem uniformSyncEst_maximizes_uniformSyncLikelihood_of_observed {N : ℕ} [NeZero N]
    {eMax T_true : ℝ} {e T_obs : Fin N → ℝ}
    (heMax_pos : 0 < eMax) (heMax_lt : eMax < 1) (hT_pos : 0 < T_true)
    (he : ∀ n, e n ∈ Set.Ioc (-eMax) eMax)
    (hobs : ∀ n, T_obs n = observedSyncInterval (e n) T_true) :
    0 < uniformSyncEst eMax T_obs ∧ uniformSyncEst eMax T_obs ≤ T_true ∧
      (∀ T, 0 < T → uniformSyncLikelihood eMax T_obs T ≤
        uniformSyncLikelihood eMax T_obs (uniformSyncEst eMax T_obs)) ∧
      (∀ T, 0 < T → T ≠ uniformSyncEst eMax T_obs →
        uniformSyncLikelihood eMax T_obs T <
          uniformSyncLikelihood eMax T_obs (uniformSyncEst eMax T_obs)) := by
  have hfeas : ∃ T₀ > 0, ∀ n, T_obs n / T₀ - 1 ∈ Set.Ioc (-eMax) eMax := ⟨T_true, hT_pos,
    fun n ↦ by rw [hobs n, observedSyncInterval_apply, clockSkew_apply,
      mul_div_cancel_right₀ _ hT_pos.ne']; simpa using he n⟩
  exact ⟨(uniformSyncEst_pos_and_mem_Ioc heMax_pos heMax_lt hfeas).1,
    uniformSyncEst_le_of_observed heMax_pos hT_pos (fun n ↦ (he n).2) hobs,
    fun _ hT ↦ uniformSyncLikelihood_le_uniformSyncEst heMax_pos heMax_lt hfeas hT,
    fun _ hT hne ↦ uniformSyncLikelihood_lt_uniformSyncEst heMax_pos heMax_lt hfeas hT hne⟩

/-- Closed-interval counterpart: when a feasible `T₀ > 0` places every `T_obs n / T₀ - 1` inside
`[-eMax, eMax]`, `uniformSyncEst eMax T_obs` is positive and keeps every `T_obs n / T_hat - 1`
inside `[-eMax, eMax]`. -/
theorem uniformSyncEst_pos_and_mem_Icc {N : ℕ} [NeZero N] {eMax : ℝ} {T_obs : Fin N → ℝ}
    (heMax_pos : 0 < eMax) (heMax_lt : eMax < 1)
    (hfeas : ∃ T₀ > 0, ∀ n, T_obs n / T₀ - 1 ∈ Set.Icc (-eMax) eMax) :
    0 < uniformSyncEst eMax T_obs ∧
      ∀ n, T_obs n / uniformSyncEst eMax T_obs - 1 ∈ Set.Icc (-eMax) eMax := by
  rcases hfeas with ⟨T₀, hT₀_pos, hT₀_mem⟩
  have h1me : 0 < 1 - eMax := by linarith
  have h_low : ∀ n, (1 - eMax) * T₀ ≤ T_obs n := fun n ↦
    (le_div_iff₀ hT₀_pos).mp (by linarith [(hT₀_mem n).1])
  obtain ⟨n₀, _⟩ := exists_mem_eq_sup' univ_nonempty T_obs
  have hT_hat_pos : 0 < uniformSyncEst eMax T_obs := div_pos (lt_of_lt_of_le
    (mul_pos h1me hT₀_pos) (le_trans (h_low n₀) (le_sup' T_obs (mem_univ n₀)))) (by linarith)
  obtain ⟨hT_hat_le, hhigh⟩ :=
    uniformSyncEst_upper_bound heMax_pos hT₀_pos hT_hat_pos fun n ↦ (hT₀_mem n).2
  exact ⟨hT_hat_pos, fun n ↦ ⟨by linarith [(le_div_iff₀ hT_hat_pos).mpr (le_trans
    (mul_le_mul_of_nonneg_left hT_hat_le h1me.le) (h_low n))], hhigh n⟩⟩

/-- Global optimality of `uniformSyncEst` for `closedUniformSyncLikelihood` over `0 < T`. -/
theorem closedUniformSyncLikelihood_le_uniformSyncEst {N : ℕ} [NeZero N] {eMax : ℝ}
    {T_obs : Fin N → ℝ} (heMax_pos : 0 < eMax) (heMax_lt : eMax < 1)
    (hfeas : ∃ T₀ > 0, ∀ n, T_obs n / T₀ - 1 ∈ Set.Icc (-eMax) eMax)
    {T : ℝ} (hT : 0 < T) :
    closedUniformSyncLikelihood eMax T_obs T ≤
      closedUniformSyncLikelihood eMax T_obs (uniformSyncEst eMax T_obs) := by
  obtain ⟨hpos, hmem⟩ := uniformSyncEst_pos_and_mem_Icc heMax_pos heMax_lt hfeas
  simpa only [closedUniformSyncLikelihood_apply] using
    (density_likelihood_le_and_lt Set.Subset.rfl heMax_pos (fun _ hx ↦
      closedUniformPDFReal_mem_val hx) (fun _ hx ↦ closedUniformPDFReal_of_notMem hx)
      hmem hpos hT).1

/-- Strict uniqueness of `uniformSyncEst` for `closedUniformSyncLikelihood` over `0 < T`. -/
theorem closedUniformSyncLikelihood_lt_uniformSyncEst {N : ℕ} [NeZero N] {eMax : ℝ}
    {T_obs : Fin N → ℝ} (heMax_pos : 0 < eMax) (heMax_lt : eMax < 1)
    (hfeas : ∃ T₀ > 0, ∀ n, T_obs n / T₀ - 1 ∈ Set.Icc (-eMax) eMax)
    {T : ℝ} (hT : 0 < T) (hne : T ≠ uniformSyncEst eMax T_obs) :
    closedUniformSyncLikelihood eMax T_obs T <
      closedUniformSyncLikelihood eMax T_obs (uniformSyncEst eMax T_obs) := by
  obtain ⟨hpos, hmem⟩ := uniformSyncEst_pos_and_mem_Icc heMax_pos heMax_lt hfeas
  simpa only [closedUniformSyncLikelihood_apply] using
    (density_likelihood_le_and_lt Set.Subset.rfl heMax_pos (fun _ hx ↦
      closedUniformPDFReal_mem_val hx) (fun _ hx ↦ closedUniformPDFReal_of_notMem hx)
      hmem hpos hT).2 hne

/-- Characterization of global maximizers of `closedUniformSyncLikelihood` over `0 < T`. -/
theorem closedUniformSyncLikelihood_eq_max_iff {N : ℕ} [NeZero N] {eMax : ℝ} {T_obs : Fin N → ℝ}
    (heMax_pos : 0 < eMax) (heMax_lt : eMax < 1)
    (hfeas : ∃ T₀ > 0, ∀ n, T_obs n / T₀ - 1 ∈ Set.Icc (-eMax) eMax)
    {T : ℝ} (hT : 0 < T) :
    closedUniformSyncLikelihood eMax T_obs T =
        closedUniformSyncLikelihood eMax T_obs (uniformSyncEst eMax T_obs) ↔
      T = uniformSyncEst eMax T_obs :=
  ⟨fun heq ↦ by_contradiction fun hne ↦
    (closedUniformSyncLikelihood_lt_uniformSyncEst heMax_pos heMax_lt hfeas hT hne).ne heq,
   fun heq ↦ heq ▸ rfl⟩

/-- Relative synchronization-interval estimation error bound when `e n ∈ [-eMax, eMax]`. -/
theorem abs_uniformSyncEst_div_sub_one_le {N : ℕ} [NeZero N] {eMax T_true : ℝ}
    {e T_obs : Fin N → ℝ} (heMax_pos : 0 < eMax) (heMax_lt : eMax < 1) (hT_pos : 0 < T_true)
    (he : ∀ n, e n ∈ Set.Icc (-eMax) eMax)
    (hobs : ∀ n, T_obs n = observedSyncInterval (e n) T_true) :
    |uniformSyncEst eMax T_obs / T_true - 1| ≤ 2 * eMax / (1 + eMax) := by
  have h1pe : 0 < 1 + eMax := by linarith
  obtain ⟨n₀, _⟩ := exists_mem_eq_sup' univ_nonempty T_obs
  have hlow_sup : (1 - eMax) * T_true ≤ univ.sup' univ_nonempty T_obs := le_trans
    (by rw [hobs n₀, observedSyncInterval_apply, clockSkew_apply]; nlinarith [(he n₀).1])
    (le_sup' T_obs (mem_univ n₀))
  have h_est_le := uniformSyncEst_le_of_observed heMax_pos hT_pos (fun n ↦ (he n).2) hobs
  have h_est_ge : ((1 - eMax) / (1 + eMax)) * T_true ≤ uniformSyncEst eMax T_obs := by
    rw [uniformSyncEst_apply, div_mul_eq_mul_div, div_le_div_iff_of_pos_right h1pe]
    exact hlow_sup
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one hT_pos).mpr h_est_le))]
  have hdiv_ge := (le_div_iff₀ hT_pos).mpr h_est_ge
  have hid : 1 - (1 - eMax) / (1 + eMax) = 2 * eMax / (1 + eMax) := by field_simp [h1pe.ne']; ring
  linarith [hdiv_ge, hid, heMax_pos, heMax_lt]

/-- Closed-interval generative model theorem: when `e n ∈ [-eMax, eMax]` and
`T_obs n = observedSyncInterval (e n) T_true`, `uniformSyncEst eMax T_obs` uniquely maximizes
`closedUniformSyncLikelihood eMax T_obs` over `0 < T` and satisfies the relative error bound. -/
theorem uniformSyncEst_maximizes_closedUniformSyncLikelihood_of_observed {N : ℕ} [NeZero N]
    {eMax T_true : ℝ} {e T_obs : Fin N → ℝ}
    (heMax_pos : 0 < eMax) (heMax_lt : eMax < 1) (hT_pos : 0 < T_true)
    (he : ∀ n, e n ∈ Set.Icc (-eMax) eMax)
    (hobs : ∀ n, T_obs n = observedSyncInterval (e n) T_true) :
    0 < uniformSyncEst eMax T_obs ∧ uniformSyncEst eMax T_obs ≤ T_true ∧
      |uniformSyncEst eMax T_obs / T_true - 1| ≤ 2 * eMax / (1 + eMax) ∧
      (∀ T, 0 < T → closedUniformSyncLikelihood eMax T_obs T ≤
        closedUniformSyncLikelihood eMax T_obs (uniformSyncEst eMax T_obs)) ∧
      (∀ T, 0 < T → T ≠ uniformSyncEst eMax T_obs →
        closedUniformSyncLikelihood eMax T_obs T <
          closedUniformSyncLikelihood eMax T_obs (uniformSyncEst eMax T_obs)) := by
  have hfeas : ∃ T₀ > 0, ∀ n, T_obs n / T₀ - 1 ∈ Set.Icc (-eMax) eMax := ⟨T_true, hT_pos,
    fun n ↦ by rw [hobs n, observedSyncInterval_apply, clockSkew_apply,
      mul_div_cancel_right₀ _ hT_pos.ne']; simpa using he n⟩
  exact ⟨(uniformSyncEst_pos_and_mem_Icc heMax_pos heMax_lt hfeas).1,
    uniformSyncEst_le_of_observed heMax_pos hT_pos (fun n ↦ (he n).2) hobs,
    abs_uniformSyncEst_div_sub_one_le heMax_pos heMax_lt hT_pos he hobs,
    fun _ hT ↦ closedUniformSyncLikelihood_le_uniformSyncEst heMax_pos heMax_lt hfeas hT,
    fun _ hT hne ↦ closedUniformSyncLikelihood_lt_uniformSyncEst heMax_pos heMax_lt hfeas hT hne⟩

/-! ### Section III-A & III-C: Full-Network Bidirectional Coverage Including Reference Node -/

private lemma sum_fin_add_two {R : ℕ} (f : Fin (R + 2) → ℕ) :
    ∑ r : Fin (R + 2), f r = f 0 + (∑ r : Fin R, f r.castSucc.succ) + f (Fin.last (R + 1)) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.succ_last]; ring

/-- A node has zero directional transmit--listen opportunities to itself in the full protocol. -/
theorem protocolDirObsCount_self {R M : ℕ}
    (X : Matrix (Fin R) (Fin M) (Fin 2)) (n : Fin (M + 1)) :
    protocolDirObsCount X n n = 0 := by
  rw [protocolDirObsCount_apply]
  exact sum_eq_zero fun r _ ↦ by
    rcases (by omega : protocolSchedule X r n = 0 ∨ protocolSchedule X r n = 1) with h | h <;>
      simp [h]

/-- Reference node `0` provides two transmit--listen opportunities to every non-reference node
`j.succ` via the initial and final reference broadcasts. -/
theorem protocolDirObsCount_zero_succ {R M : ℕ}
    (X : Matrix (Fin R) (Fin M) (Fin 2)) (j : Fin M) :
    protocolDirObsCount X 0 j.succ = 2 := by
  rw [protocolDirObsCount_apply, sum_fin_add_two]
  simp only [protocolSchedule_zero, ↓reduceIte, Fin.succ_ne_zero, Fin.val_one, Fin.val_zero,
    tsub_zero, mul_one, protocolSchedule_middle_zero, protocolSchedule_middle_succ, zero_mul,
    sum_const_zero, add_zero, protocolSchedule_last]

/-- Between non-reference nodes `j₁.succ` and `j₂.succ`, full-protocol directional opportunities
coincide with `dirObsCount X j₁ j₂`. -/
theorem protocolDirObsCount_succ_succ {R M : ℕ}
    (X : Matrix (Fin R) (Fin M) (Fin 2)) (j₁ j₂ : Fin M) :
    protocolDirObsCount X j₁.succ j₂.succ = dirObsCount X j₁ j₂ := by
  rw [protocolDirObsCount_apply, sum_fin_add_two, dirObsCount_apply]
  simp only [protocolSchedule_zero, Fin.succ_ne_zero, ↓reduceIte, Fin.val_zero, zero_mul,
    protocolSchedule_middle_succ, protocolSchedule_last, zero_add, add_zero]

/-- From non-reference node `j.succ` to reference node `0`, full-protocol directional
opportunities equal the transmit-round support size of `j`. -/
theorem protocolDirObsCount_succ_zero {R M : ℕ}
    (X : Matrix (Fin R) (Fin M) (Fin 2)) (j : Fin M) :
    protocolDirObsCount X j.succ 0 = #(codewordSupport (nodeCodeword X j)) := by
  rw [protocolDirObsCount_apply, sum_fin_add_two]
  simp only [protocolSchedule_zero, Fin.succ_ne_zero, ↓reduceIte, Fin.val_zero,
    protocolSchedule_middle_succ, protocolSchedule_middle_zero, tsub_zero, mul_one, zero_mul,
    protocolSchedule_last, zero_add, add_zero]
  rw [codewordSupport_def]; dsimp only
  simp only [nodeCodeword_apply, Finset.card_filter]
  exact sum_congr rfl fun r _ ↦ by
    rcases (by omega : X r j = 0 ∨ X r j = 1) with h | h <;> simp [h]

/-- `1 ≤ protocolDirObsCount X n₁ n₂` iff there is a full-protocol round in which `n₁` transmits
and `n₂` listens. -/
theorem one_le_protocolDirObsCount_iff {R M : ℕ}
    (X : Matrix (Fin R) (Fin M) (Fin 2)) (n₁ n₂ : Fin (M + 1)) :
    1 ≤ protocolDirObsCount X n₁ n₂ ↔
      ∃ r : Fin (R + 2), protocolSchedule X r n₁ = 1 ∧ protocolSchedule X r n₂ = 0 := by
  rw [protocolDirObsCount_apply]
  refine ⟨fun h ↦ ?_, fun ⟨r, hr1, hr2⟩ ↦ le_trans (by simp [hr1, hr2]) (single_le_sum
    (f := fun s : Fin (R + 2) ↦
      (protocolSchedule X s n₁ : ℕ) * (1 - (protocolSchedule X s n₂ : ℕ)))
    (fun _ _ ↦ Nat.zero_le _) (mem_univ r))⟩
  by_contra hnone; push Not at hnone
  have hzero : (∑ r : Fin (R + 2),
      (protocolSchedule X r n₁ : ℕ) * (1 - (protocolSchedule X r n₂ : ℕ))) = 0 :=
    sum_eq_zero fun r _ ↦ by
      rcases (by omega : protocolSchedule X r n₁ = 0 ∨ protocolSchedule X r n₁ = 1) with h1 | h1
      · simp [h1]
      · have h2 : protocolSchedule X r n₂ = 1 := by have := hnone r h1; omega
        simp [h1, h2]
  omega

/-- Any non-reference node with a directional opportunity to another non-reference node has an
outgoing opportunity to reference node `0`. -/
theorem one_le_protocolDirObsCount_succ_zero_of_exists {R M : ℕ}
    (X : Matrix (Fin R) (Fin M) (Fin 2)) {j₁ j₂ : Fin M} (h : 1 ≤ dirObsCount X j₁ j₂) :
    1 ≤ protocolDirObsCount X j₁.succ 0 := by
  obtain ⟨r, hr1, _⟩ := (one_le_dirObsCount_iff X j₁ j₂).mp h
  exact (one_le_protocolDirObsCount_iff X j₁.succ 0).mpr ⟨r.castSucc.succ, by simp [hr1], by simp⟩

/-- In any network with `N ≥ 3` nodes (`M ≥ 2`), bidirectional feasibility on non-reference nodes
guarantees bidirectional coverage across all distinct node pairs, including reference node `0`. -/
theorem protocolDirObsCount_pos_of_bidirectionallyFeasible {R M : ℕ} (hM : 2 ≤ M)
    {X : Matrix (Fin R) (Fin M) (Fin 2)} (hX : IsBidirectionallyFeasible X) :
    ∀ n₁ n₂ : Fin (M + 1), n₁ ≠ n₂ → 1 ≤ protocolDirObsCount X n₁ n₂ := by
  intro n₁ n₂ hne
  rcases Fin.eq_zero_or_eq_succ n₁ with rfl | ⟨j₁, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ n₂ with rfl | ⟨j₂, rfl⟩
  · exact False.elim (hne rfl)
  · rw [protocolDirObsCount_zero_succ]; omega
  · let j₂ : Fin M := ⟨if (j₁ : ℕ) = 0 then 1 else 0, by split_ifs <;> omega⟩
    have hjne : j₁ ≠ j₂ := fun heq ↦ by
      have hv : (j₁ : ℕ) = (j₂ : ℕ) := congrArg Fin.val heq
      dsimp [j₂] at hv; split_ifs at hv <;> omega
    exact one_le_protocolDirObsCount_succ_zero_of_exists X
      (isBidirectionallyFeasible_iff.mp hX j₁ j₂ hjne)
  · rw [protocolDirObsCount_succ_succ]
    exact isBidirectionallyFeasible_iff.mp hX j₁ j₂ fun heq ↦ hne (congrArg Fin.succ heq)

/-- CC-SM-NR uses strictly fewer total rounds than `q`-redundant SM-NR whenever `R < M * q`. -/
theorem protocolCycleRounds_lt_smnrCycleRounds {R M q : ℕ} (h : R < M * q) :
    protocolCycleRounds R < smnrCycleRounds M q := by
  rw [protocolCycleRounds_apply, smnrCycleRounds_apply]; omega

/-! ### Section III-D: Reciprocal Events, Noiseless ToF Identity, and Weighted Range Estimation -/

/-- A pair `(r₁, r₂)` of transmit--listen rounds is reciprocal for `(j₁, j₂)` in `X` if `j₁`
transmits while `j₂` listens in `r₁`, and `j₂` transmits while `j₁` listens in `r₂`. -/
def IsReciprocalScheduleRounds {R M : ℕ} (X : Matrix (Fin R) (Fin M) (Fin 2))
    (j₁ j₂ : Fin M) (r₁ r₂ : Fin R) : Prop :=
  X r₁ j₁ = 1 ∧ X r₁ j₂ = 0 ∧ X r₂ j₂ = 1 ∧ X r₂ j₁ = 0

theorem isReciprocalScheduleRounds_def {R M : ℕ} (X : Matrix (Fin R) (Fin M) (Fin 2))
    (j₁ j₂ : Fin M) (r₁ r₂ : Fin R) :
    IsReciprocalScheduleRounds X j₁ j₂ r₁ r₂ =
      (X r₁ j₁ = 1 ∧ X r₁ j₂ = 0 ∧ X r₂ j₂ = 1 ∧ X r₂ j₁ = 0) := by rfl

@[simp]
theorem isReciprocalScheduleRounds_iff {R M : ℕ} {X : Matrix (Fin R) (Fin M) (Fin 2)}
    {j₁ j₂ : Fin M} {r₁ r₂ : Fin R} :
    IsReciprocalScheduleRounds X j₁ j₂ r₁ r₂ ↔
      X r₁ j₁ = 1 ∧ X r₁ j₂ = 0 ∧ X r₂ j₂ = 1 ∧ X r₂ j₁ = 0 := by rfl

/-- Bidirectional feasibility yields reciprocal transmit--listen rounds for every distinct pair of
non-reference nodes. -/
theorem exists_reciprocalScheduleRounds_of_bidirectionallyFeasible {R M : ℕ}
    {X : Matrix (Fin R) (Fin M) (Fin 2)} (hX : IsBidirectionallyFeasible X)
    {j₁ j₂ : Fin M} (hne : j₁ ≠ j₂) :
    ∃ r₁ r₂ : Fin R, IsReciprocalScheduleRounds X j₁ j₂ r₁ r₂ := by
  rw [isBidirectionallyFeasible_iff] at hX
  obtain ⟨r₁, hr₁⟩ := (one_le_dirObsCount_iff X j₁ j₂).mp (hX j₁ j₂ hne)
  obtain ⟨r₂, hr₂⟩ := (one_le_dirObsCount_iff X j₂ j₁).mp (hX j₂ j₁ hne.symm)
  exact ⟨r₁, r₂, hr₁.1, hr₁.2, hr₂.1, hr₂.2⟩

/-- A pair `(r₁, r₂)` of full-protocol rounds is reciprocal for `(n₁, n₂)` in `protocolSchedule X`
if `n₁` transmits while `n₂` listens in `r₁`, and `n₂` transmits while `n₁` listens in `r₂`. -/
def IsReciprocalProtocolRounds {R M : ℕ} (X : Matrix (Fin R) (Fin M) (Fin 2))
    (n₁ n₂ : Fin (M + 1)) (r₁ r₂ : Fin (R + 2)) : Prop :=
  protocolSchedule X r₁ n₁ = 1 ∧ protocolSchedule X r₁ n₂ = 0 ∧
    protocolSchedule X r₂ n₂ = 1 ∧ protocolSchedule X r₂ n₁ = 0

theorem isReciprocalProtocolRounds_def {R M : ℕ} (X : Matrix (Fin R) (Fin M) (Fin 2))
    (n₁ n₂ : Fin (M + 1)) (r₁ r₂ : Fin (R + 2)) :
    IsReciprocalProtocolRounds X n₁ n₂ r₁ r₂ =
      (protocolSchedule X r₁ n₁ = 1 ∧ protocolSchedule X r₁ n₂ = 0 ∧
        protocolSchedule X r₂ n₂ = 1 ∧ protocolSchedule X r₂ n₁ = 0) := by rfl

@[simp]
theorem isReciprocalProtocolRounds_iff {R M : ℕ} {X : Matrix (Fin R) (Fin M) (Fin 2)}
    {n₁ n₂ : Fin (M + 1)} {r₁ r₂ : Fin (R + 2)} :
    IsReciprocalProtocolRounds X n₁ n₂ r₁ r₂ ↔
      protocolSchedule X r₁ n₁ = 1 ∧ protocolSchedule X r₁ n₂ = 0 ∧
        protocolSchedule X r₂ n₂ = 1 ∧ protocolSchedule X r₂ n₁ = 0 := by rfl

/-- Reciprocal protocol rounds must involve distinct nodes. -/
theorem IsReciprocalProtocolRounds.ne_nodes {R M : ℕ} {X : Matrix (Fin R) (Fin M) (Fin 2)}
    {n₁ n₂ : Fin (M + 1)} {r₁ r₂ : Fin (R + 2)}
    (h : IsReciprocalProtocolRounds X n₁ n₂ r₁ r₂) : n₁ ≠ n₂ := by
  rintro rfl; simp only [isReciprocalProtocolRounds_iff] at h; omega

/-- Reciprocal protocol rounds must occur in distinct rounds. -/
theorem IsReciprocalProtocolRounds.ne_rounds {R M : ℕ} {X : Matrix (Fin R) (Fin M) (Fin 2)}
    {n₁ n₂ : Fin (M + 1)} {r₁ r₂ : Fin (R + 2)}
    (h : IsReciprocalProtocolRounds X n₁ n₂ r₁ r₂) : r₁ ≠ r₂ := by
  rintro rfl; simp only [isReciprocalProtocolRounds_iff] at h; omega

/-- Symmetry of reciprocal protocol rounds under swapping the node pair and round pair. -/
theorem IsReciprocalProtocolRounds.symm {R M : ℕ} {X : Matrix (Fin R) (Fin M) (Fin 2)}
    {n₁ n₂ : Fin (M + 1)} {r₁ r₂ : Fin (R + 2)}
    (h : IsReciprocalProtocolRounds X n₁ n₂ r₁ r₂) :
    IsReciprocalProtocolRounds X n₂ n₁ r₂ r₁ := by
  simp only [isReciprocalProtocolRounds_iff] at h ⊢; exact ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩

/-- For `M ≥ 2`, bidirectional feasibility yields reciprocal protocol rounds for every pair of
distinct network nodes, including reference node `0`. -/
theorem exists_reciprocalProtocolRounds_of_bidirectionallyFeasible {R M : ℕ} (hM : 2 ≤ M)
    {X : Matrix (Fin R) (Fin M) (Fin 2)} (hX : IsBidirectionallyFeasible X)
    {n₁ n₂ : Fin (M + 1)} (hne : n₁ ≠ n₂) :
    ∃ r₁ r₂ : Fin (R + 2), IsReciprocalProtocolRounds X n₁ n₂ r₁ r₂ := by
  have hcov := protocolDirObsCount_pos_of_bidirectionallyFeasible hM hX
  obtain ⟨r₁, hr₁⟩ := (one_le_protocolDirObsCount_iff X n₁ n₂).mp (hcov n₁ n₂ hne)
  obtain ⟨r₂, hr₂⟩ := (one_le_protocolDirObsCount_iff X n₂ n₁).mp (hcov n₂ n₁ hne.symm)
  exact ⟨r₁, r₂, hr₁.1, hr₁.2, hr₂.1, hr₂.2⟩

/-- ML time-of-flight estimator `(T_hat / 2) * (D₁ / T₁ - D₂ / T₂)`. -/
noncomputable def tofEstimate (T_hat D₁ D₂ T₁ T₂ : ℝ) : ℝ := (T_hat / 2) * (D₁ / T₁ - D₂ / T₂)

theorem tofEstimate_def :
    tofEstimate = fun T_hat D₁ D₂ T₁ T₂ ↦ (T_hat / 2) * (D₁ / T₁ - D₂ / T₂) := by rfl

@[simp]
theorem tofEstimate_apply (T_hat D₁ D₂ T₁ T₂ : ℝ) :
    tofEstimate T_hat D₁ D₂ T₁ T₂ = (T_hat / 2) * (D₁ / T₁ - D₂ / T₂) := by rfl

/-- ML range estimator `c * tofEstimate T_hat D₁ D₂ T₁ T₂`. -/
noncomputable def rangeEstimate (c T_hat D₁ D₂ T₁ T₂ : ℝ) : ℝ :=
  c * tofEstimate T_hat D₁ D₂ T₁ T₂

theorem rangeEstimate_def :
    rangeEstimate = fun c T_hat D₁ D₂ T₁ T₂ ↦ c * tofEstimate T_hat D₁ D₂ T₁ T₂ := by rfl

@[simp]
theorem rangeEstimate_apply (c T_hat D₁ D₂ T₁ T₂ : ℝ) :
    rangeEstimate c T_hat D₁ D₂ T₁ T₂ = c * tofEstimate T_hat D₁ D₂ T₁ T₂ := by rfl

/-- In the noiseless regime, `tofEstimate` equals `(T_hat / T)` times the true time of flight. -/
theorem tofEstimate_eq_scaled_tof {N : ℕ}
    (pos : Fin N → EuclideanSpace ℝ (Fin 2)) (c : ℝ) (n₁ n₂ : Fin N)
    {e₁ e₂ θ₁ θ₂ T T_hat t₁_μ t₂_μ t₁_ν t₂_ν : ℝ}
    (ht_μ : t₂_μ = t₁_μ + timeOfFlight pos c n₁ n₂)
    (ht_ν : t₁_ν = t₂_ν + timeOfFlight pos c n₁ n₂)
    (hk₁ : clockSkew e₁ ≠ 0) (hk₂ : clockSkew e₂ ≠ 0) (hT : T ≠ 0) :
    tofEstimate T_hat
        (observedTimeInterval (observedTimestamp e₁ θ₁ t₁_μ 0) (observedTimestamp e₁ θ₁ t₁_ν 0))
        (observedTimeInterval (observedTimestamp e₂ θ₂ t₂_μ 0) (observedTimestamp e₂ θ₂ t₂_ν 0))
        (observedSyncInterval e₁ T) (observedSyncInterval e₂ T) =
      (T_hat / T) * timeOfFlight pos c n₁ n₂ := by
  rw [tofEstimate_apply, observedTimeInterval_observedTimestamp_noiseless,
    observedTimeInterval_observedTimestamp_noiseless, observedSyncInterval_apply,
    observedSyncInterval_apply, trueTimeInterval_apply, trueTimeInterval_apply, ht_μ, ht_ν]
  field_simp [hk₁, hk₂, hT]; ring

/-- Evaluating `tofEstimate` at `T` recovers `timeOfFlight pos c n₁ n₂` exactly. -/
theorem tofEstimate_eq_true_tof {N : ℕ}
    (pos : Fin N → EuclideanSpace ℝ (Fin 2)) (c : ℝ) (n₁ n₂ : Fin N)
    {e₁ e₂ θ₁ θ₂ T t₁_μ t₂_μ t₁_ν t₂_ν : ℝ}
    (ht_μ : t₂_μ = t₁_μ + timeOfFlight pos c n₁ n₂)
    (ht_ν : t₁_ν = t₂_ν + timeOfFlight pos c n₁ n₂)
    (hk₁ : clockSkew e₁ ≠ 0) (hk₂ : clockSkew e₂ ≠ 0) (hT : T ≠ 0) :
    tofEstimate T
        (observedTimeInterval (observedTimestamp e₁ θ₁ t₁_μ 0) (observedTimestamp e₁ θ₁ t₁_ν 0))
        (observedTimeInterval (observedTimestamp e₂ θ₂ t₂_μ 0) (observedTimestamp e₂ θ₂ t₂_ν 0))
        (observedSyncInterval e₁ T) (observedSyncInterval e₂ T) =
      timeOfFlight pos c n₁ n₂ := by
  rw [tofEstimate_eq_scaled_tof pos c n₁ n₂ ht_μ ht_ν hk₁ hk₂ hT, div_self hT, one_mul]

/-- In the noiseless regime (`c ≠ 0`), `rangeEstimate` equals `(T_hat / T) * pairwiseRange`. -/
theorem rangeEstimate_eq_scaled_range {N : ℕ}
    (pos : Fin N → EuclideanSpace ℝ (Fin 2)) {c : ℝ} (hc : c ≠ 0) (n₁ n₂ : Fin N)
    {e₁ e₂ θ₁ θ₂ T T_hat t₁_μ t₂_μ t₁_ν t₂_ν : ℝ}
    (ht_μ : t₂_μ = t₁_μ + timeOfFlight pos c n₁ n₂)
    (ht_ν : t₁_ν = t₂_ν + timeOfFlight pos c n₁ n₂)
    (hk₁ : clockSkew e₁ ≠ 0) (hk₂ : clockSkew e₂ ≠ 0) (hT : T ≠ 0) :
    rangeEstimate c T_hat
        (observedTimeInterval (observedTimestamp e₁ θ₁ t₁_μ 0) (observedTimestamp e₁ θ₁ t₁_ν 0))
        (observedTimeInterval (observedTimestamp e₂ θ₂ t₂_μ 0) (observedTimestamp e₂ θ₂ t₂_ν 0))
        (observedSyncInterval e₁ T) (observedSyncInterval e₂ T) =
      (T_hat / T) * pairwiseRange pos n₁ n₂ := by
  rw [rangeEstimate_apply, tofEstimate_eq_scaled_tof pos c n₁ n₂ ht_μ ht_ν hk₁ hk₂ hT,
    ← mul_timeOfFlight_eq_pairwiseRange pos hc n₁ n₂]; ring

/-- Evaluating `rangeEstimate` at `T_hat = T` recovers `pairwiseRange pos n₁ n₂` exactly. -/
theorem rangeEstimate_eq_pairwiseRange {N : ℕ}
    (pos : Fin N → EuclideanSpace ℝ (Fin 2)) {c : ℝ} (hc : c ≠ 0) (n₁ n₂ : Fin N)
    {e₁ e₂ θ₁ θ₂ T t₁_μ t₂_μ t₁_ν t₂_ν : ℝ}
    (ht_μ : t₂_μ = t₁_μ + timeOfFlight pos c n₁ n₂)
    (ht_ν : t₁_ν = t₂_ν + timeOfFlight pos c n₁ n₂)
    (hk₁ : clockSkew e₁ ≠ 0) (hk₂ : clockSkew e₂ ≠ 0) (hT : T ≠ 0) :
    rangeEstimate c T
        (observedTimeInterval (observedTimestamp e₁ θ₁ t₁_μ 0) (observedTimestamp e₁ θ₁ t₁_ν 0))
        (observedTimeInterval (observedTimestamp e₂ θ₂ t₂_μ 0) (observedTimestamp e₂ θ₂ t₂_ν 0))
        (observedSyncInterval e₁ T) (observedSyncInterval e₂ T) =
      pairwiseRange pos n₁ n₂ := by
  rw [rangeEstimate_eq_scaled_range pos hc n₁ n₂ ht_μ ht_ν hk₁ hk₂ hT, div_self hT, one_mul]

/-- Exact absolute ranging error induced by synchronization-interval mismatch `T_hat / T`. -/
theorem abs_rangeEstimate_sub_pairwiseRange {N : ℕ}
    (pos : Fin N → EuclideanSpace ℝ (Fin 2)) {c : ℝ} (hc : c ≠ 0) (n₁ n₂ : Fin N)
    {e₁ e₂ θ₁ θ₂ T T_hat t₁_μ t₂_μ t₁_ν t₂_ν : ℝ}
    (ht_μ : t₂_μ = t₁_μ + timeOfFlight pos c n₁ n₂)
    (ht_ν : t₁_ν = t₂_ν + timeOfFlight pos c n₁ n₂)
    (hk₁ : clockSkew e₁ ≠ 0) (hk₂ : clockSkew e₂ ≠ 0) (hT : T ≠ 0) :
    |rangeEstimate c T_hat
        (observedTimeInterval (observedTimestamp e₁ θ₁ t₁_μ 0) (observedTimestamp e₁ θ₁ t₁_ν 0))
        (observedTimeInterval (observedTimestamp e₂ θ₂ t₂_μ 0) (observedTimestamp e₂ θ₂ t₂_ν 0))
        (observedSyncInterval e₁ T) (observedSyncInterval e₂ T) -
      pairwiseRange pos n₁ n₂| = |T_hat / T - 1| * pairwiseRange pos n₁ n₂ := by
  rw [rangeEstimate_eq_scaled_range pos hc n₁ n₂ ht_μ ht_ν hk₁ hk₂ hT,
    show (T_hat / T) * pairwiseRange pos n₁ n₂ - pairwiseRange pos n₁ n₂ =
      (T_hat / T - 1) * pairwiseRange pos n₁ n₂ by ring,
    abs_mul, abs_of_nonneg (pairwiseRange_nonneg pos n₁ n₂)]

/-- End-to-end noiseless ranging error bound using `uniformSyncEst` (`e n ∈ [-eMax, eMax]`). -/
theorem abs_rangeEstimate_sub_pairwiseRange_le_of_uniformSyncEst {N : ℕ} [NeZero N]
    (pos : Fin N → EuclideanSpace ℝ (Fin 2)) {c : ℝ} (hc : c ≠ 0) (n₁ n₂ : Fin N)
    {eMax T θ₁ θ₂ t₁_μ t₂_μ t₁_ν t₂_ν : ℝ} {e T_obs : Fin N → ℝ}
    (heMax_pos : 0 < eMax) (heMax_lt : eMax < 1) (hT_pos : 0 < T)
    (he : ∀ n, e n ∈ Set.Icc (-eMax) eMax)
    (hobs : ∀ n, T_obs n = observedSyncInterval (e n) T)
    (ht_μ : t₂_μ = t₁_μ + timeOfFlight pos c n₁ n₂)
    (ht_ν : t₁_ν = t₂_ν + timeOfFlight pos c n₁ n₂) :
    |rangeEstimate c (uniformSyncEst eMax T_obs)
        (observedTimeInterval (observedTimestamp (e n₁) θ₁ t₁_μ 0)
          (observedTimestamp (e n₁) θ₁ t₁_ν 0))
        (observedTimeInterval (observedTimestamp (e n₂) θ₂ t₂_μ 0)
          (observedTimestamp (e n₂) θ₂ t₂_ν 0))
        (T_obs n₁) (T_obs n₂) -
      pairwiseRange pos n₁ n₂| ≤ (2 * eMax / (1 + eMax)) * pairwiseRange pos n₁ n₂ := by
  have hk₁ : clockSkew (e n₁) ≠ 0 := (clockSkew_pos_of_mem_Icc (he n₁) heMax_lt).ne'
  have hk₂ : clockSkew (e n₂) ≠ 0 := (clockSkew_pos_of_mem_Icc (he n₂) heMax_lt).ne'
  rw [hobs n₁, hobs n₂,
    abs_rangeEstimate_sub_pairwiseRange pos hc n₁ n₂ ht_μ ht_ν hk₁ hk₂ hT_pos.ne']
  exact mul_le_mul_of_nonneg_right
    (abs_uniformSyncEst_div_sub_one_le heMax_pos heMax_lt hT_pos he hobs)
    (pairwiseRange_nonneg pos n₁ n₂)

/-- Combined weighted range estimator across a finite index set `P` of reciprocal event pairs. -/
def combinedRangeEstimate {ι : Type*} (P : Finset ι) (β d_est : ι → ℝ) : ℝ :=
  ∑ p ∈ P, β p * d_est p

theorem combinedRangeEstimate_def {ι : Type*} (P : Finset ι) :
    combinedRangeEstimate P = fun β d_est ↦ ∑ p ∈ P, β p * d_est p := by rfl

@[simp]
theorem combinedRangeEstimate_apply {ι : Type*} (P : Finset ι) (β d_est : ι → ℝ) :
    combinedRangeEstimate P β d_est = ∑ p ∈ P, β p * d_est p := by rfl

/-- Convex combination preserves exact range values when weights sum to `1`. -/
theorem combinedRangeEstimate_eq_of_eq {ι : Type*} {P : Finset ι} {β d_est : ι → ℝ} {d : ℝ}
    (hsum : ∑ p ∈ P, β p = 1) (hval : ∀ p ∈ P, d_est p = d) :
    combinedRangeEstimate P β d_est = d := by
  rw [combinedRangeEstimate_apply]
  exact (sum_congr rfl fun p hp ↦ by rw [hval p hp]).trans (by rw [← sum_mul, hsum, one_mul])

/-- Nonnegative normalized weighted averages preserve pairwise range error bounds. -/
theorem abs_combinedRangeEstimate_sub_le {ι : Type*} {P : Finset ι} {β d_est : ι → ℝ} {d ε : ℝ}
    (hnonneg : ∀ p ∈ P, 0 ≤ β p) (hsum : ∑ p ∈ P, β p = 1)
    (herr : ∀ p ∈ P, |d_est p - d| ≤ ε) :
    |combinedRangeEstimate P β d_est - d| ≤ ε := by
  rw [combinedRangeEstimate_apply]
  have hsub : (∑ p ∈ P, β p * d_est p) - d = ∑ p ∈ P, β p * (d_est p - d) := by
    calc (∑ p ∈ P, β p * d_est p) - d
      _ = (∑ p ∈ P, β p * d_est p) - ∑ p ∈ P, β p * d := by rw [← sum_mul, hsum, one_mul]
      _ = ∑ p ∈ P, β p * (d_est p - d) := by
          rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
  rw [hsub]
  calc |∑ p ∈ P, β p * (d_est p - d)|
    _ ≤ ∑ p ∈ P, |β p * (d_est p - d)| := abs_sum_le_sum_abs _ _
    _ = ∑ p ∈ P, β p * |d_est p - d| :=
        sum_congr rfl fun p hp ↦ by rw [abs_mul, abs_of_nonneg (hnonneg p hp)]
    _ ≤ ∑ p ∈ P, β p * ε :=
        sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left (herr p hp) (hnonneg p hp)
    _ = ε := by rw [← sum_mul, hsum, one_mul]

/-- Equal-weight specialization of `combinedRangeEstimate` equals the arithmetic mean. -/
theorem combinedRangeEstimate_equalWeights {ι : Type*} {P : Finset ι} (d_est : ι → ℝ) :
    combinedRangeEstimate P (fun _ ↦ (#P : ℝ)⁻¹) d_est = (∑ p ∈ P, d_est p) / (#P : ℝ) := by
  rw [combinedRangeEstimate_apply, ← mul_sum, inv_mul_eq_div]

/-- Uniform error preservation for the equal-weight combined range estimator on a nonempty set. -/
theorem abs_combinedRangeEstimate_equalWeights_sub_le {ι : Type*} {P : Finset ι}
    (hP : P.Nonempty) {d_est : ι → ℝ} {d ε : ℝ} (herr : ∀ p ∈ P, |d_est p - d| ≤ ε) :
    |combinedRangeEstimate P (fun _ ↦ (#P : ℝ)⁻¹) d_est - d| ≤ ε := by
  refine abs_combinedRangeEstimate_sub_le (fun _ _ ↦ by positivity) ?_ herr
  rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hP.card_pos.ne')]

/-! ### Section III-C Benchmark: Table I (`N = 10`, `R = 5`) -/

/-- Transmit--listen schedule matrix `X : Matrix (Fin 5) (Fin 9) (Fin 2)` from Table I for
`N = 10` nodes (`M = 9` non-reference nodes) and `R = 5` concurrent rounds. -/
def table1Schedule : Matrix (Fin 5) (Fin 9) (Fin 2) :=
  Matrix.of fun r j ↦
    let p : Fin 5 × Fin 5 := match j with
      | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4) | 4 => (1, 2)
      | 5 => (1, 3) | 6 => (1, 4) | 7 => (2, 3) | 8 => (2, 4)
    if r = p.1 ∨ r = p.2 then 1 else 0

theorem table1Schedule_def :
    table1Schedule = Matrix.of fun r j ↦
      let p : Fin 5 × Fin 5 := match j with
        | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4) | 4 => (1, 2)
        | 5 => (1, 3) | 6 => (1, 4) | 7 => (2, 3) | 8 => (2, 4)
      if r = p.1 ∨ r = p.2 then 1 else 0 := by rfl

@[simp]
theorem table1Schedule_apply (r : Fin 5) (j : Fin 9) :
    table1Schedule r j =
      let p : Fin 5 × Fin 5 := match j with
        | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4) | 4 => (1, 2)
        | 5 => (1, 3) | 6 => (1, 4) | 7 => (2, 3) | 8 => (2, 4)
      if r = p.1 ∨ r = p.2 then 1 else 0 := by rfl

/-- `table1Schedule` satisfies the bidirectional feasibility condition. -/
theorem table1Schedule_bidirectionallyFeasible : IsBidirectionallyFeasible table1Schedule := by
  rw [isBidirectionallyFeasible_iff]; simp only [dirObsCount_apply]; decide

/-- Every non-reference node in `table1Schedule` has constant codeword weight `2`. -/
theorem table1Schedule_constantWeight : IsConstantWeight 2 table1Schedule := by
  rw [isConstantWeight_iff]; simp only [codewordSupport_def, nodeCodeword_apply]; decide

/-- Per-round concurrent transmission loads of `table1Schedule` equal `[4, 4, 4, 3, 3]`. -/
theorem table1Schedule_roundLoad : List.ofFn (roundLoad table1Schedule) = [4, 4, 4, 3, 3] := by
  simp only [roundLoad_def]; decide

/-- Each round of `table1Schedule` has at most `4` simultaneous transmitters. -/
theorem table1Schedule_roundLoad_le_four (r : Fin 5) : roundLoad table1Schedule r ≤ 4 := by
  rw [roundLoad_apply]; revert r; decide

/-- Nodes `2` and `3` (`j = 0` and `j = 1`) have directional counts `1` in both directions. -/
theorem table1Schedule_dirObsCount_nodes23 :
    dirObsCount table1Schedule 0 1 = 1 ∧ dirObsCount table1Schedule 1 0 = 1 := by
  simp only [dirObsCount_apply]; decide

/-- Rounds `r = 2` (`1`) and `r = 3` (`2`) form a reciprocal round pair for nodes `2` and `3`. -/
theorem table1Schedule_reciprocal_nodes23 :
    IsReciprocalScheduleRounds table1Schedule 0 1 1 2 := by
  rw [isReciprocalScheduleRounds_iff]; decide

/-- `table1Schedule` provides bidirectional coverage across all distinct pairs of the `10`
network nodes, including reference node `0`. -/
theorem table1Schedule_full_coverage :
    ∀ n₁ n₂ : Fin 10, n₁ ≠ n₂ → 1 ≤ protocolDirObsCount table1Schedule n₁ n₂ :=
  protocolDirObsCount_pos_of_bidirectionallyFeasible (by decide)
    table1Schedule_bidirectionallyFeasible

/-- Full cycle length comparison for Table I: `7` rounds in CC-SM-NR vs `11` rounds in SM-NR. -/
theorem table1Schedule_cycleRounds_lt_smnr :
    protocolCycleRounds 5 = 7 ∧ smnrCycleRounds 9 1 = 11 ∧
      protocolCycleRounds 5 < smnrCycleRounds 9 1 := by
  simp [protocolCycleRounds_apply, smnrCycleRounds_apply]

end Papers.arxiv_2609_33753
