module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Lodhi, "Variance Reduction Note 2:
   The Convergence of SPIDER", arXiv:2610.25304, https://arxiv.org/abs/2610.25304v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25304.Convergence

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Oracle Complexity of SPIDER-SFO and Concrete Non-Vacuity Witness

This module formalizes the online and finite-sum oracle complexity bounds at the end of Section 3
of Alina Lodhi, *"Variance Reduction Note 2: The Convergence of SPIDER"* (`arXiv:2610.25304v1`),
and provides a concrete non-degenerate instantiation witnessing all hypotheses of the main
convergence theorems simultaneously:

1. **Online oracle complexity (`eq:online`, `eq:online-cost`)**:
   With `B = max {1, ⌈2 σ^2 / δ^2⌉}`, `q = max {1, ⌈σ / δ⌉}`, `b = 2 q`, `δ = ε / 4`, and
   `T = max {1, ⌈4 L Δ / δ^2⌉}`, the budget condition `σ^2 / B + q δ^2 / b ≤ δ^2` holds
   (including the deterministic limit `σ = 0`, where `q = B = 1` and `b = 2`), so
   `E‖∇F(x_R)‖ ≤ ε` with total stochastic gradient evaluations
   `N_on = m B + 2 b (T - m) ≤ B + (B / q + 2 b) T = O(1 + σ^2 / ε^2 + (1 + σ / ε) L Δ / ε^2)`.
2. **Finite-sum oracle complexity (`eq:finite-cost`)**:
   With exact full-gradient refreshes (`ν = 0`) and `q = b = ⌈√n⌉`, `E‖∇F(x_R)‖ ≤ ε` holds
   without a bounded-variance assumption using
   `N_fin = m n + 2 b (T - m) ≤ n + (n / q + 2 b) T = O(n + √n L Δ / ε^2)` component
   gradient evaluations.
3. **Concrete non-vacuity witness**:
   A non-degenerate 1-dimensional quadratic objective with Rademacher gradient noise satisfying
   `IsStochasticGradientOracle`, `HasBoundedGradientVariance`, positive initial suboptimality
   `F(x_0) - F_⋆ > 0`, and the SPIDER variance budget simultaneously.

## Main declarations

* `Papers.arxiv_2610_25304.numRefreshes`,
  `Papers.arxiv_2610_25304.onlineOracleCalls`,
  `Papers.arxiv_2610_25304.finiteSumOracleCalls`: refresh count `m = ⌈T / q⌉` and total
  gradient evaluation counts `N_on` and `N_fin`.
* `Papers.arxiv_2610_25304.onlineBatchB`,
  `Papers.arxiv_2610_25304.onlinePeriodQ`,
  `Papers.arxiv_2610_25304.onlineInnerBatchB`: online hyperparameter choices (`eq:online`).
* `Papers.arxiv_2610_25304.online_budget_le`,
  `Papers.arxiv_2610_25304.online_zero_noise_params`,
  `Papers.arxiv_2610_25304.onlineOracleCalls_le`,
  `Papers.arxiv_2610_25304.onlineOracleCalls_complexity_le`,
  `Papers.arxiv_2610_25304.theorem_online_spider_complexity`: online `O(ε^{-3})` complexity
  guarantee (`eq:online`, `eq:online-cost`).
* `Papers.arxiv_2610_25304.finiteSumPeriodQ`,
  `Papers.arxiv_2610_25304.finiteSum_budget_eq`,
  `Papers.arxiv_2610_25304.finiteSumOracleCalls_le`,
  `Papers.arxiv_2610_25304.finiteSumOracleCalls_complexity_le`,
  `Papers.arxiv_2610_25304.theorem_finiteSum_spider_complexity`: finite-sum
  `O(n + √n ε^{-2})` complexity guarantee (`eq:finite-cost`).
* `Papers.arxiv_2610_25304.exists_nontrivial_spider_sfo_instance`: non-vacuity witness for
  all assumptions of `lemma1_error_accumulation`, `lemma2_descent`, and
  `theorem1_expected_stationarity`.

## Source correspondence

From `main.tex` (`arXiv:2610.25304v1`):

* Section 3 (`eq:online`, `eq:online-cost`, lines 220–239): `numRefreshes`, `onlineBatchB`,
  `onlinePeriodQ`, `onlineInnerBatchB`, `onlineOracleCalls`, `online_budget_le`,
  `online_zero_noise_params`, `onlineOracleCalls_le`, `onlineOracleCalls_complexity_le`,
  `theorem_online_spider_complexity`.
* Section 3 (`eq:finite-cost`, lines 240–251): `finiteSumPeriodQ`, `finiteSumOracleCalls`,
  `finiteSum_budget_eq`, `finiteSumOracleCalls_le`, `finiteSumOracleCalls_complexity_le`,
  `theorem_finiteSum_spider_complexity`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2610_25304

/-! ### Refresh counts and oracle evaluation counts -/

section Counts

/-- Number of gradient refreshes `m = ⌈T / q⌉` during a horizon of `T` steps with epoch length
`q` (`eq:online-cost`, `eq:finite-cost`). -/
def numRefreshes (T q : ℕ) : ℕ :=
  ⌈(T : ℝ) / (q : ℝ)⌉₊

/-- Total stochastic gradient evaluations `N_on = m * B + 2 * b * (T - m)` in the online setting
(`eq:online-cost`), where `m = numRefreshes T q`. -/
def onlineOracleCalls (T q B b : ℕ) : ℕ :=
  numRefreshes T q * B + 2 * b * (T - numRefreshes T q)

/-- Total component gradient evaluations `N_fin = m * n + 2 * b * (T - m)` in the finite-sum
setting (`eq:finite-cost`), where `m = numRefreshes T q`. -/
def finiteSumOracleCalls (T q n b : ℕ) : ℕ :=
  numRefreshes T q * n + 2 * b * (T - numRefreshes T q)

/-- Definitional expansion of `numRefreshes`. -/
theorem numRefreshes_def (T q : ℕ) :
    numRefreshes T q = ⌈(T : ℝ) / (q : ℝ)⌉₊ :=
  rfl

/-- Definitional expansion of `onlineOracleCalls`. -/
theorem onlineOracleCalls_def (T q B b : ℕ) :
    onlineOracleCalls T q B b = numRefreshes T q * B + 2 * b * (T - numRefreshes T q) :=
  rfl

/-- Definitional expansion of `finiteSumOracleCalls`. -/
theorem finiteSumOracleCalls_def (T q n b : ℕ) :
    finiteSumOracleCalls T q n b = numRefreshes T q * n + 2 * b * (T - numRefreshes T q) :=
  rfl

/-- For `1 ≤ q`, the number of refreshes `⌈T / q⌉` never exceeds `T`. -/
theorem numRefreshes_le_self (T : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    numRefreshes T q ≤ T := by
  rw [numRefreshes, Nat.ceil_le]
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  exact div_le_self (Nat.cast_nonneg T) hq1

/-- Upper bound `numRefreshes T q ≤ 1 + T / q` in `ℝ`. -/
theorem numRefreshes_cast_le (T q : ℕ) :
    (numRefreshes T q : ℝ) ≤ 1 + (T : ℝ) / (q : ℝ) := by
  have hlt := Nat.ceil_lt_add_one (a := (T : ℝ) / (q : ℝ)) (by positivity)
  dsimp only [numRefreshes]
  linarith

/-- General upper bound `m * R + 2 * b * (T - m) ≤ R + (R / q + 2 * b) * T` for `1 ≤ q`. -/
private lemma amortized_calls_le (T : ℕ) {q : ℕ} (hq : 1 ≤ q) (R b : ℕ) :
    ((numRefreshes T q * R + 2 * b * (T - numRefreshes T q) : ℕ) : ℝ) ≤
      (R : ℝ) + ((R : ℝ) / (q : ℝ) + 2 * (b : ℝ)) * (T : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hm_le : numRefreshes T q ≤ T := numRefreshes_le_self T hq
  have hrem_le : ((T - numRefreshes T q : ℕ) : ℝ) ≤ (T : ℝ) :=
    Nat.cast_le.mpr (Nat.sub_le T _)
  have hm_cast : (numRefreshes T q : ℝ) ≤ 1 + (T : ℝ) / (q : ℝ) := numRefreshes_cast_le T q
  push_cast
  have hterm1 : (numRefreshes T q : ℝ) * (R : ℝ) ≤ (1 + (T : ℝ) / (q : ℝ)) * (R : ℝ) :=
    mul_le_mul_of_nonneg_right hm_cast (Nat.cast_nonneg R)
  have hterm2 : 2 * (b : ℝ) * ((T - numRefreshes T q : ℕ) : ℝ) ≤ 2 * (b : ℝ) * (T : ℝ) :=
    mul_le_mul_of_nonneg_left hrem_le (by positivity)
  have hrewrite :
      (1 + (T : ℝ) / (q : ℝ)) * (R : ℝ) + 2 * (b : ℝ) * (T : ℝ) =
        (R : ℝ) + ((R : ℝ) / (q : ℝ) + 2 * (b : ℝ)) * (T : ℝ) := by
    field_simp [hq_pos.ne']
    ring
  linarith

/-- Online oracle call bound `N_on ≤ B + (B / q + 2 * b) * T` (`eq:online-cost`). -/
theorem onlineOracleCalls_le (T : ℕ) {q : ℕ} (hq : 1 ≤ q) (B b : ℕ) :
    (onlineOracleCalls T q B b : ℝ) ≤
      (B : ℝ) + ((B : ℝ) / (q : ℝ) + 2 * (b : ℝ)) * (T : ℝ) := by
  rw [onlineOracleCalls]
  exact amortized_calls_le T hq B b

/-- Finite-sum oracle call bound `N_fin ≤ n + (n / q + 2 * b) * T` (`eq:finite-cost`). -/
theorem finiteSumOracleCalls_le (T : ℕ) {q : ℕ} (hq : 1 ≤ q) (n b : ℕ) :
    (finiteSumOracleCalls T q n b : ℝ) ≤
      (n : ℝ) + ((n : ℝ) / (q : ℝ) + 2 * (b : ℝ)) * (T : ℝ) := by
  rw [finiteSumOracleCalls]
  exact amortized_calls_le T hq n b

end Counts

/-! ### Online oracle complexity (`eq:online`, `eq:online-cost`) -/

section OnlineComplexity

/-- Online refresh batch size `B = max {1, ⌈2 σ^2 / δ^2⌉}` (`eq:online`). -/
def onlineBatchB (σ δ : ℝ) : ℕ :=
  max 1 ⌈2 * σ ^ 2 / δ ^ 2⌉₊

/-- Online refresh period `q = max {1, ⌈σ / δ⌉}` (`eq:online`). -/
def onlinePeriodQ (σ δ : ℝ) : ℕ :=
  max 1 ⌈σ / δ⌉₊

/-- Online inner batch size `b = 2 q` (`eq:online`). -/
def onlineInnerBatchB (σ δ : ℝ) : ℕ :=
  2 * onlinePeriodQ σ δ

/-- `1 ≤ onlineBatchB σ δ`. -/
theorem one_le_onlineBatchB (σ δ : ℝ) : 1 ≤ onlineBatchB σ δ :=
  le_max_left 1 _

/-- `1 ≤ onlinePeriodQ σ δ`. -/
theorem one_le_onlinePeriodQ (σ δ : ℝ) : 1 ≤ onlinePeriodQ σ δ :=
  le_max_left 1 _

/-- `1 ≤ onlineInnerBatchB σ δ`. -/
theorem one_le_onlineInnerBatchB (σ δ : ℝ) : 1 ≤ onlineInnerBatchB σ δ := by
  have hq := one_le_onlinePeriodQ σ δ
  unfold onlineInnerBatchB
  omega

/-- Zero-noise (`σ = 0`) specialization: `q = B = 1` and `b = 2` (lines 237–238). -/
theorem online_zero_noise_params (δ : ℝ) :
    onlineBatchB 0 δ = 1 ∧ onlinePeriodQ 0 δ = 1 ∧ onlineInnerBatchB 0 δ = 2 := by
  simp [onlineBatchB, onlinePeriodQ, onlineInnerBatchB]

/-- Refresh variance bound `σ^2 / B ≤ δ^2 / 2` under `eq:online`. -/
theorem online_refresh_variance_le {σ δ : ℝ} (hδ : 0 < δ) :
    σ ^ 2 / (onlineBatchB σ δ : ℝ) ≤ δ ^ 2 / 2 := by
  have hB1 : (1 : ℝ) ≤ (onlineBatchB σ δ : ℝ) := Nat.one_le_cast.mpr (one_le_onlineBatchB σ δ)
  have hB_pos : (0 : ℝ) < (onlineBatchB σ δ : ℝ) := by positivity
  have hceil : 2 * σ ^ 2 / δ ^ 2 ≤ (onlineBatchB σ δ : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  rw [div_le_div_iff₀ hB_pos (by norm_num)]
  have hmul : 2 * σ ^ 2 ≤ (onlineBatchB σ δ : ℝ) * δ ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hδ)).mp hceil
  linarith

/-- Inner-step variance identity `q * δ^2 / b = δ^2 / 2` under `eq:online`. -/
theorem online_inner_variance_eq (σ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (onlinePeriodQ σ δ : ℝ) * δ ^ 2 / (onlineInnerBatchB σ δ : ℝ) = δ ^ 2 / 2 := by
  have hq_pos : (0 : ℝ) < (onlinePeriodQ σ δ : ℝ) :=
    Nat.cast_pos.mpr (one_le_onlinePeriodQ σ δ)
  unfold onlineInnerBatchB
  push_cast
  field_simp [hq_pos.ne', hδ.ne']

/-- Total error budget satisfaction `ν^2 + q * δ^2 / b ≤ δ^2` under `eq:online`. -/
theorem online_budget_le {σ δ : ℝ} (hδ : 0 < δ) :
    spiderRefreshVarianceBound false σ (onlineBatchB σ δ) +
      (onlinePeriodQ σ δ : ℝ) * δ ^ 2 / (onlineInnerBatchB σ δ : ℝ) ≤
      δ ^ 2 := by
  rw [spiderRefreshVarianceBound_def]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h1 := online_refresh_variance_le (σ := σ) hδ
  have h2 := online_inner_variance_eq σ hδ
  linarith

/-- Upper bound on `onlineBatchB σ (ε / 4)` in terms of `1` and `σ^2 / ε^2`. -/
theorem onlineBatchB_cast_le (σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (onlineBatchB σ (ε / 4) : ℝ) ≤ 1 + 32 * σ ^ 2 / ε ^ 2 := by
  have hlt : (⌈2 * σ ^ 2 / (ε / 4) ^ 2⌉₊ : ℝ) < 2 * σ ^ 2 / (ε / 4) ^ 2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hmax : (onlineBatchB σ (ε / 4) : ℝ) ≤ max 1 (2 * σ ^ 2 / (ε / 4) ^ 2 + 1) := by
    unfold onlineBatchB
    push_cast
    exact max_le_max le_rfl hlt.le
  have harg : 2 * σ ^ 2 / (ε / 4) ^ 2 + 1 = 1 + 32 * σ ^ 2 / ε ^ 2 := by
    field_simp [hε.ne']
    ring
  rw [harg] at hmax
  have hnonneg : 0 ≤ 32 * σ ^ 2 / ε ^ 2 := by positivity
  exact hmax.trans (max_le (by linarith) le_rfl)

/-- Upper bound on `onlinePeriodQ σ (ε / 4)` in terms of `1` and `σ / ε`. -/
theorem onlinePeriodQ_cast_le {σ ε : ℝ} (hσ : 0 ≤ σ) (hε : 0 < ε) :
    (onlinePeriodQ σ (ε / 4) : ℝ) ≤ 1 + 4 * σ / ε := by
  have hlt : (⌈σ / (ε / 4)⌉₊ : ℝ) < σ / (ε / 4) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hmax : (onlinePeriodQ σ (ε / 4) : ℝ) ≤ max 1 (σ / (ε / 4) + 1) := by
    unfold onlinePeriodQ
    push_cast
    exact max_le_max le_rfl hlt.le
  have harg : σ / (ε / 4) + 1 = 1 + 4 * σ / ε := by
    field_simp [hε.ne']
    ring
  rw [harg] at hmax
  have hnonneg : 0 ≤ 4 * σ / ε := by positivity
  exact hmax.trans (max_le (by linarith) le_rfl)

/-- Upper bound on the amortized refresh ratio `B / q ≤ 1 + 8 * σ / ε`. -/
theorem onlineBatchB_div_onlinePeriodQ_le {σ ε : ℝ} (hσ : 0 ≤ σ) (hε : 0 < ε) :
    (onlineBatchB σ (ε / 4) : ℝ) / (onlinePeriodQ σ (ε / 4) : ℝ) ≤ 1 + 8 * σ / ε := by
  set δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  have hq1 : (1 : ℝ) ≤ (onlinePeriodQ σ δ : ℝ) := Nat.one_le_cast.mpr (one_le_onlinePeriodQ σ δ)
  have hq_pos : (0 : ℝ) < (onlinePeriodQ σ δ : ℝ) := by positivity
  have hB_lt : (onlineBatchB σ δ : ℝ) ≤ 1 + 2 * σ ^ 2 / δ ^ 2 := by
    have hlt : (⌈2 * σ ^ 2 / δ ^ 2⌉₊ : ℝ) < 2 * σ ^ 2 / δ ^ 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hmax : (onlineBatchB σ δ : ℝ) ≤ max 1 (2 * σ ^ 2 / δ ^ 2 + 1) := by
      unfold onlineBatchB
      push_cast
      exact max_le_max le_rfl hlt.le
    have hnonneg : 0 ≤ 2 * σ ^ 2 / δ ^ 2 := by positivity
    exact hmax.trans (max_le (by linarith) (by linarith))
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have hzero := online_zero_noise_params δ
    simp [hzero.1, hzero.2.1]
  · have hq_ge : σ / δ ≤ (onlinePeriodQ σ δ : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hratio1 : (1 : ℝ) / (onlinePeriodQ σ δ : ℝ) ≤ 1 := div_le_one_of_le₀ hq1 hq_pos.le
    have hratio2 : (2 * σ ^ 2 / δ ^ 2) / (onlinePeriodQ σ δ : ℝ) ≤ 2 * σ / δ := by
      have hsd_pos : 0 < σ / δ := div_pos hσ_pos hδ
      calc (2 * σ ^ 2 / δ ^ 2) / (onlinePeriodQ σ δ : ℝ)
          ≤ (2 * σ ^ 2 / δ ^ 2) / (σ / δ) :=
            div_le_div_of_nonneg_left (by positivity) hsd_pos hq_ge
        _ = 2 * σ / δ := by field_simp [hσ_pos.ne', hδ.ne']
    have h2σδ : 2 * σ / δ = 8 * σ / ε := by
      dsimp only [δ]
      field_simp [hε.ne']
      ring
    calc (onlineBatchB σ δ : ℝ) / (onlinePeriodQ σ δ : ℝ)
        ≤ (1 + 2 * σ ^ 2 / δ ^ 2) / (onlinePeriodQ σ δ : ℝ) :=
          div_le_div_of_nonneg_right hB_lt hq_pos.le
      _ = 1 / (onlinePeriodQ σ δ : ℝ) + (2 * σ ^ 2 / δ ^ 2) / (onlinePeriodQ σ δ : ℝ) :=
          add_div _ _ _
      _ ≤ 1 + 2 * σ / δ := by linarith
      _ = 1 + 8 * σ / ε := by rw [h2σδ]

/-- Explicit `O(1 + σ^2 / ε^2 + (1 + σ / ε) * L * Δ / ε^2)` upper bound on `N_on`
(`eq:online-cost`). For fixed `L, Δ, σ`, every term scales at most as `ε^{-3}` as `ε ↓ 0`. -/
theorem onlineOracleCalls_complexity_le {L Δ σ ε : ℝ}
    (hL : 0 < L) (hΔ : 0 ≤ Δ) (hσ : 0 ≤ σ) (hε : 0 < ε) :
    let δ := ε / 4
    let T := spiderTargetSteps L Δ δ
    let B := onlineBatchB σ δ
    let q := onlinePeriodQ σ δ
    let b := onlineInnerBatchB σ δ
    (onlineOracleCalls T q B b : ℝ) ≤
      31 + 57 * (σ ^ 2 / ε ^ 2) + 1600 * (1 + σ / ε) * (L * Δ / ε ^ 2) := by
  intro δ T B q b
  have hδ : 0 < δ := by positivity
  have hT_le : (T : ℝ) ≤ 1 + 64 * L * Δ / ε ^ 2 := by
    have hlt : (⌈4 * L * Δ / δ ^ 2⌉₊ : ℝ) < 4 * L * Δ / δ ^ 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hmax : (T : ℝ) ≤ max 1 (4 * L * Δ / δ ^ 2 + 1) := by
      dsimp only [T]
      rw [spiderTargetSteps_def]
      push_cast
      exact max_le_max le_rfl hlt.le
    have harg : 4 * L * Δ / δ ^ 2 + 1 = 1 + 64 * L * Δ / ε ^ 2 := by
      dsimp only [δ]
      field_simp [hε.ne']
      ring
    rw [harg] at hmax
    have hnonneg : 0 ≤ 64 * L * Δ / ε ^ 2 := by positivity
    exact hmax.trans (max_le (by linarith) le_rfl)
  have hB_le : (B : ℝ) ≤ 1 + 32 * (σ ^ 2 / ε ^ 2) := by
    have h0 := onlineBatchB_cast_le σ hε
    have h0' : 32 * σ ^ 2 / ε ^ 2 = 32 * (σ ^ 2 / ε ^ 2) := by ring
    linarith
  have hq_le : (q : ℝ) ≤ 1 + 4 * σ / ε := onlinePeriodQ_cast_le hσ hε
  have hb_le : (b : ℝ) ≤ 2 + 8 * σ / ε := by
    have hb2q : (b : ℝ) = 2 * (q : ℝ) := by
      dsimp only [b, onlineInnerBatchB]; push_cast; ring
    calc (b : ℝ) = 2 * (q : ℝ) := hb2q
      _ ≤ 2 * (1 + 4 * σ / ε) := by linarith
      _ = 2 + 8 * σ / ε := by ring
  have hBq_le : (B : ℝ) / (q : ℝ) ≤ 1 + 8 * σ / ε := onlineBatchB_div_onlinePeriodQ_le hσ hε
  have hrate_le : (B : ℝ) / (q : ℝ) + 2 * (b : ℝ) ≤ 5 * (1 + 5 * (σ / ε)) := by
    have h1 : (B : ℝ) / (q : ℝ) + 2 * (b : ℝ) ≤ 5 + 24 * (σ / ε) := by
      have : 8 * σ / ε = 8 * (σ / ε) := mul_div_assoc 8 σ ε
      linarith
    have h2 : 0 ≤ σ / ε := div_nonneg hσ hε.le
    linarith
  have hbase : (onlineOracleCalls T q B b : ℝ) ≤
      (B : ℝ) + ((B : ℝ) / (q : ℝ) + 2 * (b : ℝ)) * (T : ℝ) :=
    onlineOracleCalls_le T (one_le_onlinePeriodQ σ δ) B b
  have hT_nn : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
  have hprod :
      ((B : ℝ) / (q : ℝ) + 2 * (b : ℝ)) * (T : ℝ) ≤
        5 * (1 + 5 * (σ / ε)) * (1 + 64 * (L * Δ / ε ^ 2)) := by
    have hT_le' : (T : ℝ) ≤ 1 + 64 * (L * Δ / ε ^ 2) := by
      have : 64 * L * Δ / ε ^ 2 = 64 * (L * Δ / ε ^ 2) := by ring
      linarith
    exact mul_le_mul hrate_le hT_le' hT_nn (by positivity)
  have hse_sq : σ / ε ≤ 1 + σ ^ 2 / ε ^ 2 := by
    have hsq : 0 ≤ (σ / ε - 1) ^ 2 := sq_nonneg _
    have hdiv : (σ / ε) ^ 2 = σ ^ 2 / ε ^ 2 := div_pow σ ε 2
    nlinarith
  have hcross : (1 + 5 * (σ / ε)) * (L * Δ / ε ^ 2) ≤ 5 * ((1 + σ / ε) * (L * Δ / ε ^ 2)) := by
    have hld_nn : 0 ≤ L * Δ / ε ^ 2 := by positivity
    have hse_nn : 0 ≤ σ / ε := div_nonneg hσ hε.le
    nlinarith
  have h1 : 5 * (1 + 5 * (σ / ε)) * (1 + 64 * (L * Δ / ε ^ 2)) =
      5 + 25 * (σ / ε) + 320 * ((1 + 5 * (σ / ε)) * (L * Δ / ε ^ 2)) := by
    ring
  linarith

/-- Combined online SPIDER-SFO complexity and `ε`-stationarity theorem (`thm:main`, `eq:online`,
`eq:online-cost`). -/
theorem theorem_online_spider_complexity {Ω E Ξ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ}
    {F : E → ℝ} {gradF : E → E} {g : E → Ξ → E} {L σ FStar ε : ℝ}
    (horacle : IsStochasticGradientOracle F gradF g μ L)
    (hvar : HasBoundedGradientVariance gradF g μ σ)
    (hFStar : ∀ x : E, FStar ≤ F x) (hε : 0 < ε)
    (x₀ : E)
    {ζ : ℕ → Fin (onlineBatchB σ (ε / 4)) → Ω → Ξ}
    {ξ : ℕ → Fin (onlineInnerBatchB σ (ε / 4)) → Ω → Ξ}
    (hζ : IsIndependentBatchStream ℱ P μ ζ) (hξ : IsIndependentBatchStream ℱ P μ ξ)
    {R : Ω → Fin (spiderTargetSteps L (F x₀ - FStar) (ε / 4))}
    (hR_meas : Measurable R)
    (hR_unif : ∀ k : Fin (spiderTargetSteps L (F x₀ - FStar) (ε / 4)),
      P {ω | R ω = k} = ENNReal.ofReal ((spiderTargetSteps L (F x₀ - FStar) (ε / 4) : ℝ)⁻¹))
    (hR_indep : ∀ k : Fin (spiderTargetSteps L (F x₀ - FStar) (ε / 4)),
      IndepFun R
        (fun ω ↦ ‖gradF (spiderIterate false gradF g L (ε / 4)
          (onlinePeriodQ σ (ε / 4)) (onlineBatchB σ (ε / 4))
          (onlineInnerBatchB σ (ε / 4)) x₀ ζ ξ k ω)‖) P) :
    ∫ ω, ‖gradF (spiderIterate false gradF g L (ε / 4)
        (onlinePeriodQ σ (ε / 4)) (onlineBatchB σ (ε / 4))
        (onlineInnerBatchB σ (ε / 4)) x₀ ζ ξ (R ω) ω)‖ ∂P ≤ ε ∧
      (onlineOracleCalls (spiderTargetSteps L (F x₀ - FStar) (ε / 4))
        (onlinePeriodQ σ (ε / 4)) (onlineBatchB σ (ε / 4))
        (onlineInnerBatchB σ (ε / 4)) : ℝ) ≤
        31 + 57 * (σ ^ 2 / ε ^ 2) +
          1600 * (1 + σ / ε) * (L * (F x₀ - FStar) / ε ^ 2) := by
  have hδ : 0 < ε / 4 := by positivity
  refine ⟨?_, ?_⟩
  · exact theorem1_target_accuracy false horacle (fun _ ↦ hvar) hFStar hε
      (one_le_onlinePeriodQ σ (ε / 4)) (fun _ ↦ one_le_onlineBatchB σ (ε / 4))
      (one_le_onlineInnerBatchB σ (ε / 4)) x₀ (online_budget_le hδ) hζ hξ
      hR_meas hR_unif hR_indep
  · exact onlineOracleCalls_complexity_le horacle.pos (sub_nonneg.mpr (hFStar x₀)) hvar.1 hε

end OnlineComplexity

/-! ### Finite-sum oracle complexity (`eq:finite-cost`) -/

section FiniteSumComplexity

/-- Finite-sum refresh period and inner batch size `q = b = ⌈√n⌉` (line 241). -/
def finiteSumPeriodQ (n : ℕ) : ℕ :=
  ⌈Real.sqrt (n : ℝ)⌉₊

/-- `1 ≤ finiteSumPeriodQ n` whenever `1 ≤ n`. -/
theorem one_le_finiteSumPeriodQ {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ finiteSumPeriodQ n := by
  rw [finiteSumPeriodQ, Nat.one_le_iff_ne_zero]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  exact (Nat.ceil_pos.mpr (Real.sqrt_pos.mpr hn_pos)).ne'

/-- Exact equality `ν^2 + q * δ^2 / b = δ^2` for exact refreshes with `q = b = ⌈√n⌉` (line 242). -/
theorem finiteSum_budget_eq (σ : ℝ) {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n) :
    spiderRefreshVarianceBound true σ 0 +
      (finiteSumPeriodQ n : ℝ) * δ ^ 2 / (finiteSumPeriodQ n : ℝ) =
      δ ^ 2 := by
  have hq_pos : (0 : ℝ) < (finiteSumPeriodQ n : ℝ) :=
    Nat.cast_pos.mpr (one_le_finiteSumPeriodQ hn)
  rw [spiderRefreshVarianceBound_def]
  simp only [↓reduceIte, zero_add]
  field_simp [hq_pos.ne', hδ.ne']

/-- Upper bound `n / q ≤ √n` for `q = ⌈√n⌉` and `1 ≤ n` (line 249). -/
theorem nat_div_finiteSumPeriodQ_le_sqrt {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / (finiteSumPeriodQ n : ℝ) ≤ Real.sqrt (n : ℝ) := by
  have hq_pos : (0 : ℝ) < (finiteSumPeriodQ n : ℝ) :=
    Nat.cast_pos.mpr (one_le_finiteSumPeriodQ hn)
  have hq_ge : Real.sqrt (n : ℝ) ≤ (finiteSumPeriodQ n : ℝ) := Nat.le_ceil _
  rw [div_le_iff₀ hq_pos]
  calc (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
        (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
    _ ≤ Real.sqrt (n : ℝ) * (finiteSumPeriodQ n : ℝ) :=
        mul_le_mul_of_nonneg_left hq_ge (Real.sqrt_nonneg _)

/-- Upper bound `q ≤ 2 √n` for `q = ⌈√n⌉` and `1 ≤ n` (line 249). -/
theorem finiteSumPeriodQ_cast_le_two_sqrt {n : ℕ} (hn : 1 ≤ n) :
    (finiteSumPeriodQ n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hsqrt1 : 1 ≤ Real.sqrt (n : ℝ) := by
    simpa using Real.sqrt_le_sqrt hn1
  have hlt : (finiteSumPeriodQ n : ℝ) < Real.sqrt (n : ℝ) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  linarith

/-- Explicit `O(n + √n * L * Δ / ε^2)` upper bound on `N_fin` (`eq:finite-cost`, lines 244–250). -/
theorem finiteSumOracleCalls_complexity_le {n : ℕ} (hn : 1 ≤ n) {L Δ ε : ℝ}
    (hL : 0 < L) (hΔ : 0 ≤ Δ) (hε : 0 < ε) :
    let δ := ε / 4
    let T := spiderTargetSteps L Δ δ
    let q := finiteSumPeriodQ n
    (finiteSumOracleCalls T q n q : ℝ) ≤
      6 * (n : ℝ) + 320 * Real.sqrt (n : ℝ) * (L * Δ / ε ^ 2) := by
  intro δ T q
  have hq1 : 1 ≤ q := one_le_finiteSumPeriodQ hn
  have hbase : (finiteSumOracleCalls T q n q : ℝ) ≤
      (n : ℝ) + ((n : ℝ) / (q : ℝ) + 2 * (q : ℝ)) * (T : ℝ) :=
    finiteSumOracleCalls_le T hq1 n q
  have hdiv_le : (n : ℝ) / (q : ℝ) ≤ Real.sqrt (n : ℝ) := nat_div_finiteSumPeriodQ_le_sqrt hn
  have hq_le : (q : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := finiteSumPeriodQ_cast_le_two_sqrt hn
  have hrate : (n : ℝ) / (q : ℝ) + 2 * (q : ℝ) ≤ 5 * Real.sqrt (n : ℝ) := by linarith
  have hT_le : (T : ℝ) ≤ 1 + 64 * (L * Δ / ε ^ 2) := by
    have hlt : (⌈4 * L * Δ / δ ^ 2⌉₊ : ℝ) < 4 * L * Δ / δ ^ 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hmax : (T : ℝ) ≤ max 1 (4 * L * Δ / δ ^ 2 + 1) := by
      dsimp only [T]
      rw [spiderTargetSteps_def]
      push_cast
      exact max_le_max le_rfl hlt.le
    have harg : 4 * L * Δ / δ ^ 2 + 1 = 1 + 64 * (L * Δ / ε ^ 2) := by
      dsimp only [δ]
      field_simp [hε.ne']
      ring
    rw [harg] at hmax
    have hnonneg : 0 ≤ 64 * (L * Δ / ε ^ 2) := by positivity
    exact hmax.trans (max_le (by linarith) le_rfl)
  have hT_nn : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
  have hprod :
      ((n : ℝ) / (q : ℝ) + 2 * (q : ℝ)) * (T : ℝ) ≤
        5 * Real.sqrt (n : ℝ) * (1 + 64 * (L * Δ / ε ^ 2)) :=
    mul_le_mul hrate hT_le hT_nn (by positivity)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hsqrt_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    calc Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
          le_mul_of_one_le_right (Real.sqrt_nonneg _) (by simpa using Real.sqrt_le_sqrt hn1)
      _ = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
  linarith

/-- Combined finite-sum SPIDER-SFO complexity and `ε`-stationarity theorem (`thm:main`,
`eq:finite-cost`) without a bounded-variance assumption. -/
theorem theorem_finiteSum_spider_complexity {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {n : ℕ} (hn : 1 ≤ n)
    {f : Fin n → E → ℝ} {gradf : Fin n → E → E} {L FStar ε : ℝ}
    (hL : 0 < L)
    (hf : ∀ i : Fin n, ∀ x : E, HasFDerivAt (f i) (innerSL ℝ (gradf i x)) x)
    (hgrad_cont : ∀ i : Fin n, Continuous (gradf i))
    (hmss : ∀ x y : E,
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradf i x - gradf i y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2)
    (hFStar : ∀ x : E, FStar ≤ finiteSumObj f x) (hε : 0 < ε)
    (x₀ : E)
    {ζ : ℕ → Fin 0 → Ω → Fin n}
    {ξ : ℕ → Fin (finiteSumPeriodQ n) → Ω → Fin n}
    (hζ : IsIndependentBatchStream ℱ P (uniformFinMeasure n hn) ζ)
    (hξ : IsIndependentBatchStream ℱ P (uniformFinMeasure n hn) ξ)
    {R : Ω → Fin (spiderTargetSteps L (finiteSumObj f x₀ - FStar) (ε / 4))}
    (hR_meas : Measurable R)
    (hR_unif : ∀ k : Fin (spiderTargetSteps L (finiteSumObj f x₀ - FStar) (ε / 4)),
      P {ω | R ω = k} =
        ENNReal.ofReal
          ((spiderTargetSteps L (finiteSumObj f x₀ - FStar) (ε / 4) : ℝ)⁻¹))
    (hR_indep : ∀ k : Fin (spiderTargetSteps L (finiteSumObj f x₀ - FStar) (ε / 4)),
      IndepFun R
        (fun ω ↦ ‖finiteSumGrad gradf (spiderIterate true (finiteSumGrad gradf)
          (fun x i ↦ gradf i x) L (ε / 4) (finiteSumPeriodQ n) 0
          (finiteSumPeriodQ n) x₀ ζ ξ k ω)‖) P) :
    ∫ ω, ‖finiteSumGrad gradf (spiderIterate true (finiteSumGrad gradf)
        (fun x i ↦ gradf i x) L (ε / 4) (finiteSumPeriodQ n) 0
        (finiteSumPeriodQ n) x₀ ζ ξ (R ω) ω)‖ ∂P ≤ ε ∧
      (finiteSumOracleCalls
        (spiderTargetSteps L (finiteSumObj f x₀ - FStar) (ε / 4))
        (finiteSumPeriodQ n) n (finiteSumPeriodQ n) : ℝ) ≤
        6 * (n : ℝ) +
          320 * Real.sqrt (n : ℝ) * (L * (finiteSumObj f x₀ - FStar) / ε ^ 2) := by
  have hδ : 0 < ε / 4 := by positivity
  have horacle := isStochasticGradientOracle_finiteSum hn hL hf hgrad_cont hmss
  refine ⟨?_, ?_⟩
  · exact theorem1_target_accuracy true horacle (fun h ↦ by simp at h) hFStar hε
      (one_le_finiteSumPeriodQ hn) (fun h ↦ by simp at h)
      (one_le_finiteSumPeriodQ hn) x₀
      (le_of_eq (finiteSum_budget_eq 0 hδ hn)) hζ hξ hR_meas hR_unif hR_indep
  · exact finiteSumOracleCalls_complexity_le hn hL (sub_nonneg.mpr (hFStar x₀)) hε

end FiniteSumComplexity

/-! ### Concrete non-vacuity instantiation witness -/

section NonVacuity

/-- **Non-vacuity witness**: a concrete, non-degenerate `1`-dimensional smooth quadratic
objective `F(x) = x^2 / 2` (`L = 1`, `F_⋆ = 0`, `x_0 = 1` with initial suboptimality
`F(x_0) - F_⋆ = 1 / 2 > 0`) paired with a 2-point Rademacher stochastic gradient oracle
`g(x, 0) = x + 1`, `g(x, 1) = x - 1` (`σ = 1`) over `uniformFinMeasure 2` and parameters
`δ = 1`, `q = 2`, `B = 2`, `b = 4`, witnessing that all hypotheses of
`lemma1_error_accumulation`, `lemma2_descent`, and `theorem1_expected_stationarity` hold
simultaneously on a non-trivial instance. -/
theorem exists_nontrivial_spider_sfo_instance :
    ∃ (μ : Measure (Fin 2)) (_ : IsProbabilityMeasure μ)
      (F : ℝ → ℝ) (gradF : ℝ → ℝ) (g : ℝ → Fin 2 → ℝ)
      (L σ δ FStar : ℝ) (q B b : ℕ) (x₀ : ℝ),
      IsStochasticGradientOracle F gradF g μ L ∧
      HasBoundedGradientVariance gradF g μ σ ∧
      (∀ x, FStar ≤ F x) ∧
      0 < δ ∧ 1 ≤ q ∧ 1 ≤ B ∧ 1 ≤ b ∧
      0 < F x₀ - FStar ∧
      spiderRefreshVarianceBound false σ B + (q : ℝ) * δ ^ 2 / (b : ℝ) ≤ δ ^ 2 := by
  let f : Fin 2 → ℝ → ℝ := ![fun x ↦ x ^ 2 / 2 + x, fun x ↦ x ^ 2 / 2 - x]
  let gradf : Fin 2 → ℝ → ℝ := ![fun x ↦ x + 1, fun x ↦ x - 1]
  have hhalf : ∀ x : ℝ, HasFDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (innerSL ℝ x) x := by
    intro x
    have h0 := (TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)).hasFDerivAt x
    have heq : (fun t : ℝ ↦ ‖t‖ ^ 2 / 2) = fun t : ℝ ↦ t ^ 2 / 2 := by
      ext t; simp [Real.norm_eq_abs, sq_abs]
    rw [heq] at h0
    exact h0
  have hclm1 : ContinuousLinearMap.id ℝ ℝ = innerSL ℝ (1 : ℝ) := by
    ext; simp [innerSL_apply_apply]
  have hid_fderiv : ∀ x : ℝ, HasFDerivAt (fun t : ℝ ↦ t) (innerSL ℝ (1 : ℝ)) x := by
    intro x
    have h0 : HasFDerivAt (fun t : ℝ ↦ t) (ContinuousLinearMap.id ℝ ℝ) x := hasFDerivAt_id x
    rwa [hclm1] at h0
  have hf : ∀ i : Fin 2, ∀ x : ℝ, HasFDerivAt (f i) (innerSL ℝ (gradf i x)) x := by
    intro i x
    fin_cases i
    · simpa [f, gradf, map_add] using (hhalf x).fun_add (hid_fderiv x)
    · simpa [f, gradf, map_sub] using (hhalf x).fun_sub (hid_fderiv x)
  have hcont : ∀ i : Fin 2, Continuous (gradf i) := by
    intro i; fin_cases i <;> dsimp [gradf] <;> continuity
  have hmss : ∀ x y : ℝ,
      ((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2, ‖gradf i x - gradf i y‖ ^ 2 ≤ 1 ^ 2 * ‖x - y‖ ^ 2 := by
    intro x y
    simp only [Fin.sum_univ_two, gradf, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    nlinarith
  have horacle := isStochasticGradientOracle_finiteSum (by norm_num) zero_lt_one hf hcont hmss
  refine ⟨uniformFinMeasure 2 (by norm_num), inferInstance, finiteSumObj f, finiteSumGrad gradf,
    (fun x (i : Fin 2) ↦ gradf i x), 1, 1, 1, 0, 2, 2, 4, 1, horacle, ?_, ?_,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · refine ⟨zero_le_one, fun x ↦ ?_⟩
    dsimp only
    rw [integral_uniformFinMeasure (N := 2) (by norm_num)]
    simp only [Fin.sum_univ_two, finiteSumGrad_def, gradf, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    nlinarith
  · intro x
    simp only [finiteSumObj_def, f, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg x]
  · simp only [finiteSumObj_def, f, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · rw [spiderRefreshVarianceBound_def]
    simp only [Bool.false_eq_true, ↓reduceIte]
    norm_num

end NonVacuity

end Papers.arxiv_2610_25304
