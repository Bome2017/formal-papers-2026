module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marek Gałązka and Hanna Wdowicka, "Robust and Learned Online Matching in Growing Trees",
arXiv:2609.40077 (v1), https://arxiv.org/abs/2609.40077v1. Original paper copyright (c) 2026
Marek Gałązka and Hanna Wdowicka, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2609_40077.BellmanSensitivity
public import Papers.arxiv_2609_40077.LeafEstimation

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity

/-!
# Geometric-Epoch Online Policy, True-Model Telescoping, and Finite-Horizon Regret

This module formalizes the geometric-update online matching policy, true-model Bellman potential
telescoping, and finite-horizon regret analysis from Section 7.3 of Gałązka and Wdowicka,
*Robust and Learned Online Matching in Growing Trees* (`arXiv:2609.40077v1`).

Rather than committing to a single parameter estimate after a fixed pilot horizon, the
geometric-update policy `geoUpdatePolicy` updates its parameter estimate at dyadic geometric times
`k ∈ {4, 8, 16, ...}` and follows the degree-threshold schedule for the most recent epoch estimate
`\kappa(t) = 2^{\lfloor \log_2 t \rfloor}` while retaining all previously matched edges:

1. **Geometric update times and epoch estimation error**: `lastEpoch` defines the most recent
   dyadic epoch `\kappa(t) = 2^{\lfloor \log_2 t \rfloor}`, and `epochErrorBound` defines the
   epoch root-mean-square estimation bound
   `\epsilon_{k,n} = \min\{1, \frac{4\sqrt{k - 2}}{k - 3} + \frac{1}{n}\}`
   with upper bound `epochErrorBound_lastEpoch_le`.
2. **Geometric-update policies**: `geoUpdatePolicy` formalizes `A^{\mathrm{geo}}` for an arbitrary
   `[0, 1]`-valued epoch estimator family, `canonicalGeoUpdatePolicy` specializes it to the ideal
   clipped inverse leaf-count estimator `clippedLeafEstimator`, and `bisectGeoUpdatePolicy`
   specializes it to the computable rational bisection estimator `bisectLeafEstimator` at tolerance
   `\eta = 1 / n`.
3. **True-model potential telescoping and finite-horizon regret**: using the true-model Bellman
   value function `bellmanValue` as a fixed potential and applying Cauchy--Schwarz
   (`expect_mul_le_sqrt_expect_sq`) to couple the dependent epoch estimation error with the
   conditional expected parent degree, we establish the finite-horizon regret bound
   `geoRegretBound` for `geoUpdatePolicy`, `canonicalGeoUpdatePolicy`, and `bisectGeoUpdatePolicy`.

## Main declarations

* `Papers.arxiv_2609_40077.lastEpoch`: most recent dyadic update epoch
  `\kappa(t) = 2^{\lfloor \log_2 t \rfloor}`.
* `Papers.arxiv_2609_40077.epochErrorBound`,
  `Papers.arxiv_2609_40077.epochErrorBound_lastEpoch_le`: epoch root-mean-square estimation error
  bound `\epsilon_{k,n}` and its dyadic bound `16 / \sqrt{t} + 1 / n`.
* `Papers.arxiv_2609_40077.geoUpdatePolicy`,
  `Papers.arxiv_2609_40077.canonicalGeoUpdatePolicy`,
  `Papers.arxiv_2609_40077.bisectGeoUpdatePolicy`: geometric-update online matching policy
  `A^{\mathrm{geo}}`, ideal inverse specialization, and rational bisection specialization.
* `Papers.arxiv_2609_40077.optContValue_mixtureLaw_eq_bellmanValue`,
  `Papers.arxiv_2609_40077.optOn_mixtureLaw_eq_bellmanInitValue`,
  `Papers.arxiv_2609_40077.bellmanValue_sub_sum_parentProb_eq`: true-model Bellman
  representations and one-step expected drift identity under `mixtureLaw`.
* `Papers.arxiv_2609_40077.geoRegretBound`,
  `Papers.arxiv_2609_40077.optOn_sub_expectedMatchingCard_geoUpdatePolicy_le`,
  `Papers.arxiv_2609_40077.optOn_sub_expectedMatchingCard_canonicalGeoUpdatePolicy_le`,
  `Papers.arxiv_2609_40077.optOn_sub_expectedMatchingCard_bisectGeoUpdatePolicy_le`:
  finite-horizon regret bound `3 + \sum_{t=4}^{n-1} \epsilon_{\kappa(t),n} K_{t+1,n}
  (4 + \sqrt{3}\, H_{t-1})` and regret guarantees for all three policy variants.

## Source correspondence

* `\label{sec:epoch}` (Section 7.3): `lastEpoch`, `epochErrorBound`, `geoUpdatePolicy`,
  `canonicalGeoUpdatePolicy`, `bisectGeoUpdatePolicy`, `geoRegretBound`.
* `\label{eq:epoch-error}`: `lastEpoch`, `epochErrorBound`, `epochErrorBound_eq_estErrorBound`,
  `epochErrorBound_lastEpoch_le`.
* `\label{thm:epoch}` (Theorem 7.3), `\label{eq:epoch-finite}`: `geoRegretBound`,
  `optOn_sub_expectedMatchingCard_geoUpdatePolicy_le`,
  `optOn_sub_expectedMatchingCard_canonicalGeoUpdatePolicy_le`,
  `optOn_sub_expectedMatchingCard_bisectGeoUpdatePolicy_le`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_40077

/-! ### 1. Geometric update times `\kappa(t)` and epoch estimation error `\epsilon_{k,n}` -/

/-- Most recent dyadic update epoch `\kappa(t) = 2^{\lfloor \log_2 t \rfloor}` at arrival step
`t`. -/
def lastEpoch (t : ℕ) : ℕ := 2 ^ Nat.log 2 t

/-- Definitional expansion of `lastEpoch`. -/
theorem lastEpoch_def (t : ℕ) : lastEpoch t = 2 ^ Nat.log 2 t := by
  unfold lastEpoch
  rfl

/-- The dyadic epoch `lastEpoch t` is always strictly positive. -/
theorem lastEpoch_pos (t : ℕ) : 0 < lastEpoch t := by
  rw [lastEpoch_def]
  exact Nat.pow_pos (by decide)

/-- For every `t ≥ 1`, the most recent dyadic epoch satisfies `\kappa(t) \le t`. -/
theorem lastEpoch_le {t : ℕ} (ht : 1 ≤ t) : lastEpoch t ≤ t := by
  rw [lastEpoch_def]
  exact Nat.pow_log_le_self 2 (by omega)

/-- For every `t ≥ 1`, the arrival time satisfies `t < 2 \kappa(t)`. -/
theorem lt_two_mul_lastEpoch {t : ℕ} (_ht : 1 ≤ t) : t < 2 * lastEpoch t := by
  rw [lastEpoch_def]
  have hlt : t < 2 ^ (Nat.log 2 t).succ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) t
  rw [Nat.pow_succ, mul_comm] at hlt
  exact hlt

/-- For every `t ≥ 4`, the most recent dyadic epoch satisfies `4 \le \kappa(t)`. -/
theorem four_le_lastEpoch {t : ℕ} (ht4 : 4 ≤ t) : 4 ≤ lastEpoch t := by
  rw [lastEpoch_def]
  have hlog4 : Nat.log 2 4 = 2 := by decide
  have hmono : 2 ≤ Nat.log 2 t := by
    rw [← hlog4]
    exact Nat.log_mono_right ht4
  calc
    4 = 2 ^ 2 := by decide
    _ ≤ 2 ^ Nat.log 2 t := Nat.pow_le_pow_right (by decide : 0 < 2) hmono

/-- Root-mean-square parameter estimation error bound
`\epsilon_{k,n} = \min\{1, \frac{4 \sqrt{k - 2}}{k - 3} + \frac{1}{n}\}` at epoch size `k` and
horizon `n`. -/
noncomputable def epochErrorBound (k n : ℕ) : ℝ :=
  min 1 (4 * Real.sqrt ((k : ℝ) - 2) / ((k : ℝ) - 3) + 1 / (n : ℝ))

/-- Definitional expansion of `epochErrorBound`. -/
theorem epochErrorBound_def (k n : ℕ) :
    epochErrorBound k n =
      min 1 (4 * Real.sqrt ((k : ℝ) - 2) / ((k : ℝ) - 3) + 1 / (n : ℝ)) := by
  unfold epochErrorBound
  rfl

/-- `epochErrorBound k n` coincides with `estErrorBound k (1 / (n : ℝ))`. -/
theorem epochErrorBound_eq_estErrorBound (k n : ℕ) :
    epochErrorBound k n = estErrorBound k (1 / (n : ℝ)) := by
  rw [epochErrorBound_def, estErrorBound_def]

/-- For `k ≥ 4`, the epoch estimation error bound `epochErrorBound k n` is nonnegative. -/
theorem epochErrorBound_nonneg {k : ℕ} (hk4 : 4 ≤ k) (n : ℕ) :
    0 ≤ epochErrorBound k n := by
  rw [epochErrorBound_eq_estErrorBound]
  exact estErrorBound_nonneg hk4 (by positivity)

/-- The epoch estimation error bound `epochErrorBound k n` is at most `1`. -/
theorem epochErrorBound_le_one (k n : ℕ) : epochErrorBound k n ≤ 1 := by
  rw [epochErrorBound_def]
  exact min_le_left _ _

/-- The epoch estimation error bound `epochErrorBound k n` is bounded above by its unclipped
expression `\frac{4 \sqrt{k - 2}}{k - 3} + \frac{1}{n}`. -/
theorem epochErrorBound_le_add (k n : ℕ) :
    epochErrorBound k n ≤ 4 * Real.sqrt ((k : ℝ) - 2) / ((k : ℝ) - 3) + 1 / (n : ℝ) := by
  rw [epochErrorBound_def]
  exact min_le_right _ _

/-- For every `t ≥ 4` and `n : ℕ`, the epoch estimation error bound at `\kappa(t) = lastEpoch t`
satisfies `\epsilon_{\kappa(t),n} \le \frac{16}{\sqrt{t}} + \frac{1}{n}`. -/
theorem epochErrorBound_lastEpoch_le {t n : ℕ} (ht4 : 4 ≤ t) :
    epochErrorBound (lastEpoch t) n ≤ 16 / Real.sqrt (t : ℝ) + 1 / (n : ℝ) := by
  set k := lastEpoch t
  have hk4 : 4 ≤ k := four_le_lastEpoch ht4
  have htk : t < 2 * k := lt_two_mul_lastEpoch (by omega)
  have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
  have ht_real : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht4
  have htk_real : (t : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (le_of_lt htk)
  have hk2_nonneg : 0 ≤ (k : ℝ) - 2 := by linarith
  have hk3_pos : 0 < (k : ℝ) - 3 := by linarith
  have h2k_pos : 0 < 2 * (k : ℝ) := by linarith
  have ht_pos : 0 < (t : ℝ) := by linarith
  have hsq_le :
      (4 * Real.sqrt ((k : ℝ) - 2) / ((k : ℝ) - 3)) ^ 2 ≤
        (16 / Real.sqrt (2 * (k : ℝ))) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hk2_nonneg, div_pow, Real.sq_sqrt h2k_pos.le]
    rw [div_le_div_iff₀ (pow_pos hk3_pos 2) h2k_pos]
    have hdiff :
        16 ^ 2 * ((k : ℝ) - 3) ^ 2 - 4 ^ 2 * ((k : ℝ) - 2) * (2 * (k : ℝ)) =
          32 * ((k : ℝ) - 4) * (7 * (k : ℝ) - 18) := by ring
    have hnonneg : 0 ≤ 32 * ((k : ℝ) - 4) * (7 * (k : ℝ) - 18) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
    linarith
  have h1 : 4 * Real.sqrt ((k : ℝ) - 2) / ((k : ℝ) - 3) ≤ 16 / Real.sqrt (2 * (k : ℝ)) := by
    have hlhs_nonneg : 0 ≤ 4 * Real.sqrt ((k : ℝ) - 2) / ((k : ℝ) - 3) := by positivity
    have hrhs_nonneg : 0 ≤ 16 / Real.sqrt (2 * (k : ℝ)) := by positivity
    rw [← Real.sqrt_sq hlhs_nonneg, ← Real.sqrt_sq hrhs_nonneg]
    exact Real.sqrt_le_sqrt hsq_le
  have h2 : 16 / Real.sqrt (2 * (k : ℝ)) ≤ 16 / Real.sqrt (t : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr ht_pos) (Real.sqrt_le_sqrt htk_real)
  refine le_trans (epochErrorBound_le_add k n) ?_
  linarith

/-! ### 2. Geometric-update online matching policies -/

/-- The geometric-update online matching policy `A^{\mathrm{geo}}` on horizon `n`, which accepts
the seed edge, uses Greedy at arrival steps `t < 4`, and at each arrival step `t ≥ 4` applies the
threshold rule for `mixtureForecast n` evaluated at the most recent geometric epoch estimate
`θhat (lastEpoch t)` computed from the truncated tree history at time `lastEpoch t`. -/
noncomputable def geoUpdatePolicy (n : ℕ) (θhat : ∀ (k : ℕ), TreeHistory k → ℝ)
    (hθhat0 : ∀ k h, 0 ≤ θhat k h) (hθhat1 : ∀ k h, θhat k h ≤ 1) : OnlinePolicy where
  seedProb := 1
  seedProb_nonneg := zero_le_one
  seedProb_le_one := le_rfl
  acceptProb t h U v :=
    if ht4 : 4 ≤ t then
      let k := lastEpoch t
      let hk := truncateHistory k (lastEpoch_le (by omega)) h
      (thresholdPolicy (mixtureForecast n (θhat k hk) (hθhat0 k hk) (hθhat1 k hk))).acceptProb
        t h U v
    else 1
  acceptProb_nonneg t h U v := by
    dsimp
    split_ifs
    · exact OnlinePolicy.acceptProb_nonneg _ t h U v
    · exact zero_le_one
  acceptProb_le_one t h U v := by
    dsimp
    split_ifs
    · exact OnlinePolicy.acceptProb_le_one _ t h U v
    · exact le_rfl

/-- The geometric-update policy accepts the initial seed edge with probability `1`. -/
@[simp]
theorem geoUpdatePolicy_seedProb (n : ℕ) (θhat : ∀ (k : ℕ), TreeHistory k → ℝ)
    (hθhat0 : ∀ k h, 0 ≤ θhat k h) (hθhat1 : ∀ k h, θhat k h ≤ 1) :
    (geoUpdatePolicy n θhat hθhat0 hθhat1).seedProb = 1 := by
  unfold geoUpdatePolicy
  rfl

/-- At arrival steps `t < 4`, `geoUpdatePolicy` uses the Greedy acceptance probability `1`. -/
theorem geoUpdatePolicy_acceptProb_of_lt (n : ℕ) (θhat : ∀ (k : ℕ), TreeHistory k → ℝ)
    (hθhat0 : ∀ k h, 0 ≤ θhat k h) (hθhat1 : ∀ k h, θhat k h ≤ 1)
    {t : ℕ} (ht : t < 4) (h : TreeHistory t) (U : Finset (Fin t)) (v : Fin t) :
    (geoUpdatePolicy n θhat hθhat0 hθhat1).acceptProb t h U v = 1 := by
  unfold geoUpdatePolicy
  exact dite_eq_right_iff.mpr (fun ht4 ↦ (not_le.mpr ht ht4).elim)

/-- At arrival steps `t ≥ 4`, `geoUpdatePolicy` applies the `thresholdPolicy` acceptance rule for
the mixture forecast parameterized by the most recent epoch estimate at `lastEpoch t`. -/
theorem geoUpdatePolicy_acceptProb_of_ge (n : ℕ) (θhat : ∀ (k : ℕ), TreeHistory k → ℝ)
    (hθhat0 : ∀ k h, 0 ≤ θhat k h) (hθhat1 : ∀ k h, θhat k h ≤ 1)
    {t : ℕ} (ht4 : 4 ≤ t) (h : TreeHistory t) (U : Finset (Fin t)) (v : Fin t) :
    (geoUpdatePolicy n θhat hθhat0 hθhat1).acceptProb t h U v =
      (thresholdPolicy
        (mixtureForecast n
          (θhat (lastEpoch t) (truncateHistory (lastEpoch t) (lastEpoch_le (by omega)) h))
          (hθhat0 (lastEpoch t) (truncateHistory (lastEpoch t) (lastEpoch_le (by omega)) h))
          (hθhat1 (lastEpoch t)
            (truncateHistory (lastEpoch t) (lastEpoch_le (by omega)) h)))).acceptProb t h U v := by
  unfold geoUpdatePolicy
  dsimp only
  split_ifs
  rfl

/-- Canonical geometric-update online matching policy on horizon `n` using the ideal clipped
inverse leaf-count estimator `clippedLeafEstimator k (leafCount h : ℝ)` at each geometric epoch
`k = lastEpoch t`. -/
noncomputable def canonicalGeoUpdatePolicy (n : ℕ) : OnlinePolicy :=
  geoUpdatePolicy n
    (fun k h ↦ clippedLeafEstimator k (leafCount h : ℝ))
    (fun k h ↦ clippedLeafEstimator_nonneg k (leafCount h : ℝ))
    (fun k h ↦ clippedLeafEstimator_le_one k (leafCount h : ℝ))

/-- Definitional expansion of `canonicalGeoUpdatePolicy`. -/
theorem canonicalGeoUpdatePolicy_def (n : ℕ) :
    canonicalGeoUpdatePolicy n =
      geoUpdatePolicy n
        (fun k h ↦ clippedLeafEstimator k (leafCount h : ℝ))
        (fun k h ↦ clippedLeafEstimator_nonneg k (leafCount h : ℝ))
        (fun k h ↦ clippedLeafEstimator_le_one k (leafCount h : ℝ)) := by
  unfold canonicalGeoUpdatePolicy
  rfl

/-- Constructive geometric-update online matching policy on horizon `n` using the computable
rational bisection leaf-count estimator `bisectLeafEstimator k (leafCount h : ℚ) (1 / (n : ℚ))`
at each geometric epoch `k = lastEpoch t`. -/
noncomputable def bisectGeoUpdatePolicy (n : ℕ) : OnlinePolicy :=
  geoUpdatePolicy n
    (fun k h ↦ (bisectLeafEstimator k (leafCount h : ℚ) (1 / (n : ℚ)) : ℝ))
    (fun k h ↦ by exact_mod_cast bisectLeafEstimator_nonneg k (leafCount h : ℚ) (1 / (n : ℚ)))
    (fun k h ↦ by exact_mod_cast bisectLeafEstimator_le_one k (leafCount h : ℚ) (1 / (n : ℚ)))

/-- Definitional expansion of `bisectGeoUpdatePolicy`. -/
theorem bisectGeoUpdatePolicy_def (n : ℕ) :
    bisectGeoUpdatePolicy n =
      geoUpdatePolicy n
        (fun k h ↦ (bisectLeafEstimator k (leafCount h : ℚ) (1 / (n : ℚ)) : ℝ))
        (fun k h ↦ by exact_mod_cast bisectLeafEstimator_nonneg k (leafCount h : ℚ) (1 / (n : ℚ)))
        (fun k h ↦ by
          exact_mod_cast bisectLeafEstimator_le_one k (leafCount h : ℚ) (1 / (n : ℚ))) := by
  unfold bisectGeoUpdatePolicy
  rfl

/-! ### 3. True-model Bellman potential telescoping and one-step drift -/

/-- The degree kernel of `mixtureForecast n θ hθ0 hθ1` at vertex `v` coincides with the conditional
parent attachment probability of `mixtureLaw θ hθ0 hθ1`. -/
theorem mixtureForecast_kernel_deg_eq_parentProb (n : ℕ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (t : ℕ) (h : TreeHistory t) (v : Fin t) :
    (mixtureForecast n θ hθ0 hθ1).kernel t (deg h v) =
      (mixtureLaw θ hθ0 hθ1).parentProb t h v := by
  rw [mixtureForecast_kernel, mixtureLaw_parentProb]

/-- Under `mixtureLaw θ hθ0 hθ1`, the true optimal continuation value `optContValue` at any state
with `2 ≤ t ≤ n` coincides with `bellmanValue (mixtureForecast n θ hθ0 hθ1) t h U`. -/
theorem optContValue_mixtureLaw_eq_bellmanValue {n : ℕ} (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {t : ℕ} (ht2 : 2 ≤ t) (htn : t ≤ n) (h : TreeHistory t) (U : Finset (Fin t)) :
    optContValue (mixtureLaw θ hθ0 hθ1) n t h U =
      bellmanValue (mixtureForecast n θ hθ0 hθ1) t h U := by
  rcases eq_or_lt_of_le htn with rfl | hlt
  · simp
  · rw [optContValue_of_lt (mixtureLaw θ hθ0 hθ1) hlt,
      ← sum_kernel_max_bellmanValue (mixtureForecast n θ hθ0 hθ1) ht2 hlt h U]
    refine Finset.sum_congr rfl (fun v _ ↦ ?_)
    rw [mixtureForecast_kernel_deg_eq_parentProb]
    have ht2' : 2 ≤ t + 1 := Nat.le_succ_of_le ht2
    have htn' : t + 1 ≤ n := Nat.succ_le_of_lt hlt
    rw [optContValue_mixtureLaw_eq_bellmanValue θ hθ0 hθ1 ht2' htn'
        (extendHistory h v) (acceptUnmatched U v),
      optContValue_mixtureLaw_eq_bellmanValue θ hθ0 hθ1 ht2' htn'
        (extendHistory h v) (rejectUnmatched U)]
termination_by n - t

/-- Under `mixtureLaw θ hθ0 hθ1` for `2 ≤ n`, the online oracle benchmark `optOn` equals
`bellmanInitValue (mixtureForecast n θ hθ0 hθ1)`. -/
theorem optOn_mixtureLaw_eq_bellmanInitValue {n : ℕ} (hn2 : 2 ≤ n)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    optOn (mixtureLaw θ hθ0 hθ1) n = bellmanInitValue (mixtureForecast n θ hθ0 hθ1) := by
  rw [optOn_eq_optInitValue', optInitValue_def _ hn2, bellmanInitValue_def]
  rw [optContValue_mixtureLaw_eq_bellmanValue θ hθ0 hθ1 le_rfl hn2 initHistory ∅,
    optContValue_mixtureLaw_eq_bellmanValue θ hθ0 hθ1 le_rfl hn2 initHistory Finset.univ,
    bellmanValue_two_empty, bellmanValue_two_univ]
  rcases le_total (1 : ℝ) (2 * bellmanB (mixtureForecast n θ hθ0 hθ1) 2 1) with hle | hle
  · rw [max_eq_right hle, max_eq_right (by linarith)]
  · rw [max_eq_left hle, max_eq_left (by linarith)]; ring

/-- Exact expression for the one-step Bellman action gap at an unmatched parent `v ∈ U` in terms
of the acceptance advantage `acceptAdvantage`. -/
theorem max_bellmanValue_sub_action_eq_acceptAdvantage {n : ℕ} (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {t : ℕ} (ht2 : 2 ≤ t) (h : TreeHistory t) (U : Finset (Fin t))
    {v : Fin t} (hv : v ∈ U) (a : ℝ) :
    max (1 + bellmanValue (mixtureForecast n θ hθ0 hθ1) (t + 1)
        (extendHistory h v) (acceptUnmatched U v))
      (bellmanValue (mixtureForecast n θ hθ0 hθ1) (t + 1)
        (extendHistory h v) (rejectUnmatched U)) -
    (a * (1 + bellmanValue (mixtureForecast n θ hθ0 hθ1) (t + 1)
        (extendHistory h v) (acceptUnmatched U v)) +
      (1 - a) * bellmanValue (mixtureForecast n θ hθ0 hθ1) (t + 1)
        (extendHistory h v) (rejectUnmatched U)) =
    max 0 (acceptAdvantage n θ hθ0 hθ1 t (deg h v)) -
      a * acceptAdvantage n θ hθ0 hθ1 t (deg h v) := by
  set Qθ := mixtureForecast n θ hθ0 hθ1
  rw [one_add_bellmanValue_extendHistory_accept_of_mem Qθ ht2 h U hv,
    bellmanValue_extendHistory_reject_of_mem Qθ ht2 h U hv, acceptAdvantage_def,
    mixtureBellmanB_def, mixtureBellmanB_def]
  rcases le_total 0
      (1 - bellmanB Qθ (t + 1) (deg h v + 1) - bellmanB Qθ (t + 1) 1) with hle | hle
  · rw [max_eq_left (by linarith), max_eq_right hle]; ring
  · rw [max_eq_right (by linarith), max_eq_left hle]; ring

/-- For any policy `π : OnlinePolicy` and any state `(t, h, U)` with `2 ≤ t < n`, the one-step
expected Bellman drift of `bellmanValue (mixtureForecast n θ hθ0 hθ1)` under `mixtureLaw θ hθ0 hθ1`
equals the conditionally expected local advantage loss across unmatched parents `v ∈ U`. -/
theorem bellmanValue_sub_sum_parentProb_eq {n : ℕ} (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (π : OnlinePolicy) {t : ℕ} (ht2 : 2 ≤ t) (htn : t < n)
    (h : TreeHistory t) (U : Finset (Fin t)) :
    bellmanValue (mixtureForecast n θ hθ0 hθ1) t h U -
      ∑ v : Fin t, (mixtureLaw θ hθ0 hθ1).parentProb t h v *
        (if v ∈ U then
          π.acceptProb t h U v *
              (1 + bellmanValue (mixtureForecast n θ hθ0 hθ1) (t + 1)
                (extendHistory h v) (acceptUnmatched U v)) +
            (1 - π.acceptProb t h U v) *
              bellmanValue (mixtureForecast n θ hθ0 hθ1) (t + 1)
                (extendHistory h v) (rejectUnmatched U)
        else
          bellmanValue (mixtureForecast n θ hθ0 hθ1) (t + 1)
            (extendHistory h v) (rejectUnmatched U)) =
    ∑ v : Fin t, (mixtureLaw θ hθ0 hθ1).parentProb t h v *
      (if v ∈ U then
        max 0 (acceptAdvantage n θ hθ0 hθ1 t (deg h v)) -
          π.acceptProb t h U v * acceptAdvantage n θ hθ0 hθ1 t (deg h v)
      else 0) := by
  set Qθ := mixtureForecast n θ hθ0 hθ1
  rw [← sum_kernel_max_bellmanValue Qθ ht2 htn h U, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun v _ ↦ ?_)
  rw [mixtureForecast_kernel_deg_eq_parentProb, ← mul_sub]
  congr 1
  split_ifs with hv
  · exact max_bellmanValue_sub_action_eq_acceptAdvantage θ hθ0 hθ1 ht2 h U hv
      (π.acceptProb t h U v)
  · exact sub_self _

/-- For `2 ≤ t < n`, `1 ≤ d < t`, and `a ∈ [0, 1]`, the vertex action gap
`max 0 (acceptAdvantage n θ hθ0 hθ1 t d) - a * acceptAdvantage n θ hθ0 hθ1 t d` is at most `1`. -/
theorem max_acceptAdvantage_sub_mul_le_one {n : ℕ} (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {t d : ℕ} (ht2 : 2 ≤ t) (htn : t < n) (hd1 : 1 ≤ d) (hdt : d < t)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    max 0 (acceptAdvantage n θ hθ0 hθ1 t d) - a * acceptAdvantage n θ hθ0 hθ1 t d ≤ 1 := by
  rw [acceptAdvantage_def]
  have ht2' : 2 ≤ t + 1 := Nat.le_succ_of_le ht2
  have htn' : t + 1 ≤ n := Nat.succ_le_of_lt htn
  have h1_lo := mixtureBellmanB_nonneg θ hθ0 hθ1 ht2' htn' (by omega) (Nat.succ_lt_succ hdt)
  have h1_hi := mixtureBellmanB_le_one θ hθ0 hθ1 ht2' htn' (by omega) (Nat.succ_lt_succ hdt)
  have h2_lo := mixtureBellmanB_nonneg θ hθ0 hθ1 ht2' htn' le_rfl (by omega)
  have h2_hi := mixtureBellmanB_le_one θ hθ0 hθ1 ht2' htn' le_rfl (by omega)
  set Δ := 1 - mixtureBellmanB n θ hθ0 hθ1 (t + 1) (d + 1) -
    mixtureBellmanB n θ hθ0 hθ1 (t + 1) 1
  have hΔ_lo : -1 ≤ Δ := by dsimp [Δ]; linarith
  have hΔ_hi : Δ ≤ 1 := by dsimp [Δ]; linarith
  rcases le_total 0 Δ with hle | hle
  · rw [max_eq_right hle]; nlinarith
  · rw [max_eq_left hle]; nlinarith

private noncomputable def suffixStepLoss (P : GrowthLaw) (stepLoss : ∀ s, TreeHistory s → ℝ)
    (n : ℕ) : ∀ (t : ℕ), TreeHistory t → ℝ
  | t, h =>
    if t < n then
      stepLoss t h +
        ∑ v : Fin t, P.parentProb t h v * suffixStepLoss P stepLoss n (t + 1) (extendHistory h v)
    else 0
termination_by t => n - t

@[simp]
private lemma suffixStepLoss_of_le (P : GrowthLaw) (stepLoss : ∀ s, TreeHistory s → ℝ)
    {n t : ℕ} (hnt : n ≤ t) (h : TreeHistory t) :
    suffixStepLoss P stepLoss n t h = 0 := by
  rw [suffixStepLoss, ite_eq_right_iff.mpr (fun hlt ↦ (not_lt_of_ge hnt hlt).elim)]

private lemma suffixStepLoss_of_lt (P : GrowthLaw) (stepLoss : ∀ s, TreeHistory s → ℝ)
    {n t : ℕ} (htn : t < n) (h : TreeHistory t) :
    suffixStepLoss P stepLoss n t h =
      stepLoss t h +
        ∑ v : Fin t, P.parentProb t h v *
          suffixStepLoss P stepLoss n (t + 1) (extendHistory h v) := by
  conv_lhs => rw [suffixStepLoss]
  exact ite_eq_left_iff.mpr (fun hnot ↦ (hnot htn).elim)

private lemma expect_suffixStepLoss (P : GrowthLaw) (stepLoss : ∀ s, TreeHistory s → ℝ)
    {n t : ℕ} (ht2 : 2 ≤ t) (htn : t ≤ n) :
    P.expect (suffixStepLoss P stepLoss n t) =
      ∑ s ∈ Finset.Ico t n, P.expect (stepLoss s) := by
  rcases eq_or_lt_of_le htn with rfl | hlt
  · have hzero : suffixStepLoss P stepLoss t t = fun _ ↦ 0 :=
      funext (suffixStepLoss_of_le P stepLoss le_rfl)
    rw [hzero, expect_const, Finset.Ico_self, Finset.sum_empty]
  · have hpoint :
        suffixStepLoss P stepLoss n t =
          fun h : TreeHistory t ↦
            stepLoss t h +
              ∑ v : Fin t, P.parentProb t h v *
                suffixStepLoss P stepLoss n (t + 1) (extendHistory h v) := by
      ext h
      exact suffixStepLoss_of_lt P stepLoss hlt h
    rw [hpoint, expect_add, ← expect_succ ht2 P (suffixStepLoss P stepLoss n (t + 1)),
      expect_suffixStepLoss P stepLoss (Nat.le_succ_of_le ht2) (Nat.succ_le_of_lt hlt)]
    have hIco : Finset.Ico t n = insert t (Finset.Ico (t + 1) n) := by
      ext s
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hIco, Finset.sum_insert (by simp)]
termination_by n - t

private lemma bellmanValue_sub_policyContValue_le_suffixStepLoss {n : ℕ}
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (π : OnlinePolicy)
    (stepLoss : ∀ s, TreeHistory s → ℝ)
    (hstep : ∀ t, 2 ≤ t → t < n → ∀ (h : TreeHistory t) (U : Finset (Fin t)),
      ∑ v : Fin t, (mixtureLaw θ hθ0 hθ1).parentProb t h v *
        (if v ∈ U then
          max 0 (acceptAdvantage n θ hθ0 hθ1 t (deg h v)) -
            π.acceptProb t h U v * acceptAdvantage n θ hθ0 hθ1 t (deg h v)
        else 0) ≤ stepLoss t h)
    {t : ℕ} (ht2 : 2 ≤ t) (htn : t ≤ n) (h : TreeHistory t) (U : Finset (Fin t)) :
    bellmanValue (mixtureForecast n θ hθ0 hθ1) t h U -
        policyContValue (mixtureLaw θ hθ0 hθ1) π n t h U ≤
      suffixStepLoss (mixtureLaw θ hθ0 hθ1) stepLoss n t h := by
  set Qθ := mixtureForecast n θ hθ0 hθ1
  set Pθ := mixtureLaw θ hθ0 hθ1
  rcases eq_or_lt_of_le htn with rfl | hlt
  · simp
  · rw [suffixStepLoss_of_lt Pθ stepLoss hlt h]
    let B : Fin t → ℝ := fun v ↦
      if v ∈ U then
        π.acceptProb t h U v *
            (1 + bellmanValue Qθ (t + 1) (extendHistory h v) (acceptUnmatched U v)) +
          (1 - π.acceptProb t h U v) *
            bellmanValue Qθ (t + 1) (extendHistory h v) (rejectUnmatched U)
      else
        bellmanValue Qθ (t + 1) (extendHistory h v) (rejectUnmatched U)
    have hdrift :
        bellmanValue Qθ t h U - ∑ v : Fin t, Pθ.parentProb t h v * B v ≤ stepLoss t h := by
      dsimp [B]
      rw [bellmanValue_sub_sum_parentProb_eq θ hθ0 hθ1 π ht2 hlt h U]
      exact hstep t ht2 hlt h U
    have hcont :
        (∑ v : Fin t, Pθ.parentProb t h v * B v) - policyContValue Pθ π n t h U ≤
          ∑ v : Fin t, Pθ.parentProb t h v *
            suffixStepLoss Pθ stepLoss n (t + 1) (extendHistory h v) := by
      rw [policyContValue_of_lt Pθ π hlt h U, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum (fun v _ ↦ ?_)
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (Pθ.parentProb_nonneg ht2 h v)
      have ht2' : 2 ≤ t + 1 := Nat.le_succ_of_le ht2
      have htn' : t + 1 ≤ n := Nat.succ_le_of_lt hlt
      have hrej := bellmanValue_sub_policyContValue_le_suffixStepLoss θ hθ0 hθ1 π stepLoss hstep
        ht2' htn' (extendHistory h v) (rejectUnmatched U)
      dsimp [B]
      split_ifs with hv
      · have hacc := bellmanValue_sub_policyContValue_le_suffixStepLoss θ hθ0 hθ1 π stepLoss hstep
          ht2' htn' (extendHistory h v) (acceptUnmatched U v)
        have ha0 := π.acceptProb_nonneg t h U v
        have ha1 := π.acceptProb_le_one t h U v
        nlinarith
      · exact hrej
    linarith
termination_by n - t

/-! ### 4. Finite-horizon regret bounds for geometric epoch learning -/

/-- Finite-horizon upper bound
`3 + \sum_{t=4}^{n-1} \epsilon_{\kappa(t),n} K_{t+1,n} (4 + \sqrt{3}\, H_{t-1})`
on the expected oracle regret of the geometric-update policy at horizon `n`. -/
noncomputable def geoRegretBound (n : ℕ) : ℝ :=
  3 + ∑ t ∈ Finset.Ico 4 n,
    epochErrorBound (lastEpoch t) n * sensitivityFactor (t + 1) n *
      (4 + Real.sqrt 3 * (harmonic (t - 1) : ℝ))

/-- Definitional expansion of `geoRegretBound`. -/
theorem geoRegretBound_def (n : ℕ) :
    geoRegretBound n =
      3 + ∑ t ∈ Finset.Ico 4 n,
        epochErrorBound (lastEpoch t) n * sensitivityFactor (t + 1) n *
          (4 + Real.sqrt 3 * (harmonic (t - 1) : ℝ)) := by
  unfold geoRegretBound
  rfl

/-- The geometric-update regret bound `geoRegretBound n` is nonnegative for every `n : ℕ`. -/
theorem geoRegretBound_nonneg (n : ℕ) : 0 ≤ geoRegretBound n := by
  rw [geoRegretBound_def]
  refine add_nonneg (by norm_num) (Finset.sum_nonneg (fun t ht ↦ ?_))
  have ht4 : 4 ≤ t := (Finset.mem_Ico.mp ht).1
  have h1 : 0 ≤ epochErrorBound (lastEpoch t) n :=
    epochErrorBound_nonneg (four_le_lastEpoch ht4) n
  have h2 : 0 ≤ sensitivityFactor (t + 1) n :=
    sensitivityFactor_nonneg (by omega)
  have h3 : 0 ≤ 4 + Real.sqrt 3 * (harmonic (t - 1) : ℝ) :=
    add_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (harmonic_real_nonneg _))
  positivity

/-- Finite-horizon oracle regret guarantee for `geoUpdatePolicy`: for every `n ≥ 4`, unknown true
parameter `θ ∈ [0, 1]`, and `[0, 1]`-valued epoch estimator family `θhat` within numerical
tolerance `1 / n` of `clippedLeafEstimator k (leafCount h : ℝ)` at all epochs `k ≥ 4`,
`\mathrm{OPT}_{\mathrm{on}}(P_\theta) - \mathbb{E}_\theta |M_n^{A^{\mathrm{geo}}}| \le
\mathrm{geoRegretBound}(n)`. -/
theorem optOn_sub_expectedMatchingCard_geoUpdatePolicy_le {n : ℕ} (hn4 : 4 ≤ n)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (θhat : ∀ k, TreeHistory k → ℝ)
    (hθhat0 : ∀ k h, 0 ≤ θhat k h) (hθhat1 : ∀ k h, θhat k h ≤ 1)
    (hη : ∀ k, 4 ≤ k → ∀ h : TreeHistory k,
      |θhat k h - clippedLeafEstimator k (leafCount h : ℝ)| ≤ 1 / (n : ℝ)) :
    optOn (mixtureLaw θ hθ0 hθ1) n -
        expectedMatchingCard (mixtureLaw θ hθ0 hθ1) (geoUpdatePolicy n θhat hθhat0 hθhat1) n ≤
      geoRegretBound n := by
  set Pθ := mixtureLaw θ hθ0 hθ1
  set Qθ := mixtureForecast n θ hθ0 hθ1
  set π := geoUpdatePolicy n θhat hθhat0 hθhat1
  let stepLoss : ∀ s, TreeHistory s → ℝ := fun t h ↦
    if ht4 : 4 ≤ t then
      let k := lastEpoch t
      let hk := truncateHistory k (lastEpoch_le (by omega)) h
      sensitivityFactor (t + 1) n *
        (|θhat k hk - θ| * (condExpectedParentDeg θ hθ0 hθ1 h + 4))
    else 1
  have hstep : ∀ t, 2 ≤ t → t < n → ∀ (h : TreeHistory t) (U : Finset (Fin t)),
      ∑ v : Fin t, Pθ.parentProb t h v *
        (if v ∈ U then
          max 0 (acceptAdvantage n θ hθ0 hθ1 t (deg h v)) -
            π.acceptProb t h U v * acceptAdvantage n θ hθ0 hθ1 t (deg h v)
        else 0) ≤ stepLoss t h := by
    intro t ht2 htn h U
    by_cases ht4 : 4 ≤ t
    · dsimp [stepLoss]
      simp only [ht4, ↓reduceDIte]
      set k := lastEpoch t
      set hkt : k ≤ t := lastEpoch_le (by omega)
      set hk := truncateHistory k hkt h
      have hpoint : ∀ v : Fin t,
          Pθ.parentProb t h v *
            (if v ∈ U then
              max 0 (acceptAdvantage n θ hθ0 hθ1 t (deg h v)) -
                π.acceptProb t h U v * acceptAdvantage n θ hθ0 hθ1 t (deg h v)
            else 0) ≤
          Pθ.parentProb t h v *
            (sensitivityFactor (t + 1) n * (|θhat k hk - θ| * ((deg h v : ℝ) + 4))) := by
        intro v
        refine mul_le_mul_of_nonneg_left ?_ (Pθ.parentProb_nonneg ht2 h v)
        have hloss_le :
            localActionLoss n θ hθ0 hθ1 (θhat k hk) (hθhat0 k hk) (hθhat1 k hk) t (deg h v) ≤
              sensitivityFactor (t + 1) n * (|θhat k hk - θ| * ((deg h v : ℝ) + 4)) := by
          have h1 := localActionLoss_le θ (θhat k hk) hθ0 hθ1 (hθhat0 k hk) (hθhat1 k hk)
            ht2 htn (deg_pos ht2 h v) (deg_lt ht2 h v)
          rw [abs_sub_comm] at h1
          linarith
        split_ifs with hv
        · have hacc : π.acceptProb t h U v =
              (thresholdPolicy
                (mixtureForecast n (θhat k hk) (hθhat0 k hk) (hθhat1 k hk))).acceptProb
                t h U v :=
            geoUpdatePolicy_acceptProb_of_ge n θhat hθhat0 hθhat1 ht4 h U v
          have heq :
              max 0 (acceptAdvantage n θ hθ0 hθ1 t (deg h v)) -
                π.acceptProb t h U v * acceptAdvantage n θ hθ0 hθ1 t (deg h v) =
              localActionLoss n θ hθ0 hθ1 (θhat k hk) (hθhat0 k hk) (hθhat1 k hk) t (deg h v) := by
            rw [← max_bellmanValue_sub_action_eq_acceptAdvantage θ hθ0 hθ1 ht2 h U hv,
              hacc, max_bellmanValue_sub_thresholdPolicy_eq_localActionLoss
                θ (θhat k hk) hθ0 hθ1 (hθhat0 k hk) (hθhat1 k hk) ht2 h U hv]
          rw [heq]
          exact hloss_le
        · exact le_trans
            (localActionLoss_nonneg n θ hθ0 hθ1 (θhat k hk) (hθhat0 k hk) (hθhat1 k hk) t (deg h v))
            hloss_le
      refine le_trans (Finset.sum_le_sum (fun v _ ↦ hpoint v)) ?_
      have hsum_eq :
          (∑ v : Fin t,
            Pθ.parentProb t h v *
              (sensitivityFactor (t + 1) n * (|θhat k hk - θ| * ((deg h v : ℝ) + 4)))) =
          sensitivityFactor (t + 1) n *
            (|θhat k hk - θ| * (condExpectedParentDeg θ hθ0 hθ1 h + 4)) := by
        have hrew : ∀ v : Fin t,
            Pθ.parentProb t h v *
              (sensitivityFactor (t + 1) n * (|θhat k hk - θ| * ((deg h v : ℝ) + 4))) =
            sensitivityFactor (t + 1) n * |θhat k hk - θ| *
              (Pθ.parentProb t h v * (deg h v : ℝ) + Pθ.parentProb t h v * 4) := fun _ ↦ by ring
        simp_rw [hrew, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
          Pθ.sum_parentProb ht2 h]
        rw [← condExpectedParentDeg_def]
        ring
      linarith
    · dsimp [stepLoss]
      rw [dite_eq_right_iff.mpr (fun hmem ↦ (ht4 hmem).elim)]
      have hpoint : ∀ v : Fin t,
          Pθ.parentProb t h v *
            (if v ∈ U then
              max 0 (acceptAdvantage n θ hθ0 hθ1 t (deg h v)) -
                π.acceptProb t h U v * acceptAdvantage n θ hθ0 hθ1 t (deg h v)
            else 0) ≤ Pθ.parentProb t h v * 1 := by
        intro v
        refine mul_le_mul_of_nonneg_left ?_ (Pθ.parentProb_nonneg ht2 h v)
        split_ifs with hv
        · exact max_acceptAdvantage_sub_mul_le_one θ hθ0 hθ1 ht2 htn
            (deg_pos ht2 h v) (deg_lt ht2 h v)
            (π.acceptProb_nonneg t h U v) (π.acceptProb_le_one t h U v)
        · exact zero_le_one
      refine le_trans (Finset.sum_le_sum (fun v _ ↦ hpoint v)) ?_
      rw [← Finset.sum_mul, Pθ.sum_parentProb ht2 h, mul_one]
  have hcont_bound :
      bellmanValue Qθ 2 initHistory ∅ - policyContValue Pθ π n 2 initHistory ∅ ≤
        ∑ t ∈ Finset.Ico 2 n, Pθ.expect (stepLoss t) := by
    have h1 := bellmanValue_sub_policyContValue_le_suffixStepLoss θ hθ0 hθ1 π stepLoss hstep
      le_rfl (by omega : 2 ≤ n) initHistory ∅
    have h2 := expect_suffixStepLoss Pθ stepLoss (by omega : 2 ≤ 2) (by omega : 2 ≤ n)
    rw [expect_two] at h2
    linarith
  have hseed_bound :
      optOn Pθ n - expectedMatchingCard Pθ π n ≤
        1 + (bellmanValue Qθ 2 initHistory ∅ - policyContValue Pθ π n 2 initHistory ∅) := by
    rw [optOn_mixtureLaw_eq_bellmanInitValue (by omega) θ hθ0 hθ1, bellmanInitValue_def,
      expectedMatchingCard_def Pθ π (by omega), geoUpdatePolicy_seedProb, one_mul, sub_self,
      zero_mul, add_zero, bellmanValue_two_empty]
    have hb2_le : bellmanB Qθ 2 1 ≤ 1 :=
      bellmanB_le_one Qθ le_rfl (by omega) le_rfl (by omega)
    have hmax_le : max 1 (2 * bellmanB Qθ 2 1) ≤ 2 := max_le (by norm_num) (by linarith)
    linarith
  have hIco_split :
      ∑ t ∈ Finset.Ico 2 n, Pθ.expect (stepLoss t) =
        Pθ.expect (stepLoss 2) + Pθ.expect (stepLoss 3) +
          ∑ t ∈ Finset.Ico 4 n, Pθ.expect (stepLoss t) := by
    have h2 : Finset.Ico 2 n = insert 2 (Finset.Ico 3 n) := by
      ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have h3 : Finset.Ico 3 n = insert 3 (Finset.Ico 4 n) := by
      ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [h2, Finset.sum_insert (by simp), h3, Finset.sum_insert (by simp), add_assoc]
  have hstep2 : Pθ.expect (stepLoss 2) = 1 := by
    have hfun : stepLoss 2 = fun _ ↦ (1 : ℝ) := by ext h; rfl
    rw [hfun, expect_const]
  have hstep3 : Pθ.expect (stepLoss 3) = 1 := by
    have hfun : stepLoss 3 = fun _ ↦ (1 : ℝ) := by ext h; rfl
    rw [hfun, expect_const]
  have hstep_ge4 : ∀ t ∈ Finset.Ico 4 n,
      Pθ.expect (stepLoss t) ≤
        epochErrorBound (lastEpoch t) n * sensitivityFactor (t + 1) n *
          (4 + Real.sqrt 3 * (harmonic (t - 1) : ℝ)) := by
    intro t ht
    have ht4 : 4 ≤ t := (Finset.mem_Ico.mp ht).1
    set k := lastEpoch t
    have hk4 : 4 ≤ k := four_le_lastEpoch ht4
    have hkt : k ≤ t := lastEpoch_le (by omega)
    let δ : TreeHistory t → ℝ := fun h ↦ |θhat k (truncateHistory k hkt h) - θ|
    let μ : TreeHistory t → ℝ := fun h ↦ condExpectedParentDeg θ hθ0 hθ1 h
    have hfun :
        stepLoss t = fun h : TreeHistory t ↦ sensitivityFactor (t + 1) n * (δ h * (μ h + 4)) := by
      ext h
      dsimp [stepLoss, δ, μ, k]
      simp only [ht4, ↓reduceDIte]
    rw [hfun, expect_const_mul]
    have hexp_split :
        Pθ.expect (fun h ↦ δ h * (μ h + 4)) =
          Pθ.expect (fun h ↦ δ h * μ h) + 4 * Pθ.expect δ := by
      have hpt : (fun h : TreeHistory t ↦ δ h * (μ h + 4)) = fun h ↦ δ h * μ h + 4 * δ h := by
        ext h; ring
      rw [hpt, expect_add, expect_const_mul]
    have hcs1 := expect_mul_le_sqrt_expect_sq Pθ δ μ
    have hcs2 := expect_le_sqrt_expect_sq Pθ δ
    have hδ_trunc :
        Pθ.expect (fun h : TreeHistory t ↦ (δ h) ^ 2) =
          Pθ.expect (fun hk : TreeHistory k ↦ |θhat k hk - θ| ^ 2) :=
      expect_comp_truncateHistory hkt Pθ (fun hk : TreeHistory k ↦ |θhat k hk - θ| ^ 2)
    have hδ_rms :
        Real.sqrt (Pθ.expect (fun h : TreeHistory t ↦ (δ h) ^ 2)) ≤ epochErrorBound k n := by
      rw [hδ_trunc, epochErrorBound_eq_estErrorBound]
      exact sqrt_expect_sq_sub_le_estErrorBound hk4 θ hθ0 hθ1 (by positivity)
        (θhat k) (hθhat0 k) (hθhat1 k) (hη k hk4)
    have hμ_rms :
        Real.sqrt (Pθ.expect (fun h : TreeHistory t ↦ (μ h) ^ 2)) ≤
          Real.sqrt 3 * (harmonic (t - 1) : ℝ) :=
      sqrt_expect_sq_condExpectedParentDeg_le (by omega) θ hθ0 hθ1
    have hδ_rms_nonneg : 0 ≤ Real.sqrt (Pθ.expect (fun h : TreeHistory t ↦ (δ h) ^ 2)) :=
      Real.sqrt_nonneg _
    have hμ_bound :
        Real.sqrt (Pθ.expect (fun h : TreeHistory t ↦ (μ h) ^ 2)) + 4 ≤
          4 + Real.sqrt 3 * (harmonic (t - 1) : ℝ) := by linarith
    have hcomb :
        Pθ.expect (fun h ↦ δ h * (μ h + 4)) ≤
          epochErrorBound k n * (4 + Real.sqrt 3 * (harmonic (t - 1) : ℝ)) := by
      calc
        Pθ.expect (fun h ↦ δ h * (μ h + 4))
            = Pθ.expect (fun h ↦ δ h * μ h) + 4 * Pθ.expect δ := hexp_split
        _ ≤ Real.sqrt (Pθ.expect (fun h ↦ (δ h) ^ 2)) *
              Real.sqrt (Pθ.expect (fun h ↦ (μ h) ^ 2)) +
            4 * Real.sqrt (Pθ.expect (fun h ↦ (δ h) ^ 2)) := by linarith
        _ = Real.sqrt (Pθ.expect (fun h ↦ (δ h) ^ 2)) *
              (Real.sqrt (Pθ.expect (fun h ↦ (μ h) ^ 2)) + 4) := by ring
        _ ≤ epochErrorBound k n * (4 + Real.sqrt 3 * (harmonic (t - 1) : ℝ)) :=
              mul_le_mul hδ_rms hμ_bound (by positivity) (epochErrorBound_nonneg hk4 n)
    have hK_nonneg : 0 ≤ sensitivityFactor (t + 1) n := sensitivityFactor_nonneg (by omega)
    have hmul := mul_le_mul_of_nonneg_left hcomb hK_nonneg
    linarith
  have hsum_le :
      ∑ t ∈ Finset.Ico 4 n, Pθ.expect (stepLoss t) ≤
        ∑ t ∈ Finset.Ico 4 n,
          epochErrorBound (lastEpoch t) n * sensitivityFactor (t + 1) n *
            (4 + Real.sqrt 3 * (harmonic (t - 1) : ℝ)) :=
    Finset.sum_le_sum hstep_ge4
  rw [geoRegretBound_def]
  linarith

/-- Finite-horizon oracle regret guarantee for `canonicalGeoUpdatePolicy`: for every `n ≥ 4` and
`θ ∈ [0, 1]`,
`\mathrm{OPT}_{\mathrm{on}}(P_\theta) - \mathbb{E}_\theta |M_n^{A^{\mathrm{geo}}}| \le
\mathrm{geoRegretBound}(n)`. -/
theorem optOn_sub_expectedMatchingCard_canonicalGeoUpdatePolicy_le {n : ℕ} (hn4 : 4 ≤ n)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    optOn (mixtureLaw θ hθ0 hθ1) n -
        expectedMatchingCard (mixtureLaw θ hθ0 hθ1) (canonicalGeoUpdatePolicy n) n ≤
      geoRegretBound n := by
  rw [canonicalGeoUpdatePolicy_def]
  refine optOn_sub_expectedMatchingCard_geoUpdatePolicy_le hn4 θ hθ0 hθ1 _ _ _ (fun k _ h ↦ ?_)
  rw [sub_self, abs_zero]
  positivity

/-- Finite-horizon oracle regret guarantee for the computable rational bisection policy
`bisectGeoUpdatePolicy`: for every `n ≥ 4` and `θ ∈ [0, 1]`,
`\mathrm{OPT}_{\mathrm{on}}(P_\theta) - \mathbb{E}_\theta |M_n^{A^{\mathrm{bisect}}}| \le
\mathrm{geoRegretBound}(n)`. -/
theorem optOn_sub_expectedMatchingCard_bisectGeoUpdatePolicy_le {n : ℕ} (hn4 : 4 ≤ n)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    optOn (mixtureLaw θ hθ0 hθ1) n -
        expectedMatchingCard (mixtureLaw θ hθ0 hθ1) (bisectGeoUpdatePolicy n) n ≤
      geoRegretBound n := by
  rw [bisectGeoUpdatePolicy_def]
  refine optOn_sub_expectedMatchingCard_geoUpdatePolicy_le hn4 θ hθ0 hθ1 _ _ _ (fun k hk4 h ↦ ?_)
  have hn_pos : (0 : ℚ) < 1 / (n : ℚ) := by
    have : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
    exact one_div_pos.mpr this
  have h1 := abs_bisectLeafEstimator_sub_clippedLeafEstimator_le hk4 (leafCount h : ℚ) hn_pos
  have hcastL : ((leafCount h : ℚ) : ℝ) = (leafCount h : ℝ) := by push_cast; rfl
  have hcastN : ((1 / (n : ℚ) : ℚ) : ℝ) = 1 / (n : ℝ) := by push_cast; rfl
  rwa [hcastL, hcastN] at h1

end Papers.arxiv_2609_40077

end
