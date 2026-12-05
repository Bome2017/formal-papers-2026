module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Uri Yechiali,
   "Equilibrium Joining Strategies for Queues in Two-Phase Random Environment",
   arXiv:2609.32345 (v1), https://arxiv.org/abs/2609.32345v1. Original paper copyright (c) 2026
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_2609_32345.FullyObservable

/-!
# Queue-Observable Two-Phase Queue: Palm Utility, Monotonicity, and Perturbation Limits

Expected joining utility under Palm conditioning on observed queue length, monotonicity of the
joining utility under the monotone likelihood ratio (MLR) order, threshold structure of symmetric
equilibrium strategies on the Palm support, and rapid-oscillation and slow-transition
singular-perturbation limits for an `M/M/1`-type queue in a two-phase continuous-time Markov
environment when only the queue length is observable upon arrival.

## Main declarations

* **General QO expected sojourn time and joining utility**:
  `qoExpectedSojourn`, `qoExpectedSojourn_eq_div`, `qoUtility`, `qoUtility_eq_div`,
  `qoUtility_eq_sub_mul_qoExpectedSojourn`.
* **Monotonicity under the monotone likelihood ratio order and equilibrium thresholds**:
  `qoPosterior_succ_sub`, `qoPosterior_le_succ_of_mlr`, `qoExpectedSojourn_succ_sub_eq`,
  `qoExpectedSojourn_lt_succ_of_mlr`, `qoUtility_succ_lt_of_mlr`,
  `qoUtility_strictAntiOn_palmSupport`, `qoEquilibrium_threshold_of_mlr`,
  `qoEquilibrium_eq_one_of_lt_of_pos`, `mlr_iff_condProb_ratio_le`,
  `mlr_iff_palmCondProb_ratio_le`.
* **Rapid-oscillation limit**:
  `qoRapidDist`, `qoRapidDist_eq_of_ne_one`, `qoRapidUtility`, `qoUtility_qoRapidDist`,
  `tendsto_qoUtility_rapid`, `qoRapidThreshold_spec`.
* **Slow-transition limit**:
  `qoSlowStrategyDist`, `qoSlowStrategyDist_mlr_diff_eq`, `qoSlowStrategyDist_mlr_iff`,
  `qoSlowStrategyDist_mlr_of_primitive`, `qoSlowStrategyDist_eq_qoSlowThresholdDist`,
  `qoSlowThresholdDist`, `qoSlowThresholdDist_eq_of_ne_one`, `qoSlowThresholdUtility`,
  `tendsto_qoUtility_slow_threshold`, `qoSlowThresholdEquilibrium_iff`,
  `qoSlowThresholdEquilibrium_zero_iff`, `qoSlowThresholdUtility_of_mu_eq`,
  `twoPhasePalmPosterior_qoSlowThresholdDist_of_rho_eq`, `qoSlowThresholdUtility_of_rho_eq`.

## Source correspondence

Corresponds to Konstantin Avrachenkov and Uri Yechiali, *"Equilibrium Joining Strategies for Queues
in Two-Phase Random Environment"*, `arXiv:2609.32345v1` (`StrategicEnvConfarxiv.tex`):
* Section 3 (`QO case: only the queue length is observable`, lines 271–308):
  `qoExpectedSojourn`, `qoExpectedSojourn_eq_div`, `qoUtility`, `qoUtility_eq_div`.
* Proposition 2 (`\label{prop:QO-monotonicity}`, lines 315–432): `qoPosterior_succ_sub`,
  `qoPosterior_le_succ_of_mlr`, `qoExpectedSojourn_succ_sub_eq`,
  `qoExpectedSojourn_lt_succ_of_mlr`, `qoUtility_succ_lt_of_mlr`,
  `qoUtility_strictAntiOn_palmSupport`, `qoEquilibrium_threshold_of_mlr`,
  `mlr_iff_condProb_ratio_le`, `mlr_iff_palmCondProb_ratio_le`.
* Subsection 3.1 (`QO case: rapid oscillations of the environment`,
  lines 447–486): `qoRapidDist`, `qoRapidDist_eq_of_ne_one`, `qoRapidUtility`,
  `qoUtility_qoRapidDist`, `tendsto_qoUtility_rapid`, `qoRapidThreshold_spec`.
* Subsection 3.2 (`QO case: very slow transitions between the environment phases`, lines
  487–552): `qoSlowStrategyDist`,
  `qoSlowStrategyDist_mlr_diff_eq`, `qoSlowStrategyDist_mlr_iff`,
  `qoSlowStrategyDist_mlr_of_primitive`, `qoSlowThresholdDist`,
  `qoSlowThresholdDist_eq_of_ne_one`, `qoSlowThresholdUtility`,
  `tendsto_qoUtility_slow_threshold`, `qoSlowThresholdEquilibrium_iff`,
  `qoSlowThresholdUtility_of_mu_eq`, `qoSlowThresholdUtility_of_rho_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_32345

open Filter Finset ProbabilityTheory
open scoped Topology

private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

/-! ### 1. Expected sojourn time and joining utility in the queue-observable system -/

section GeneralQOUtility

/-- Conditional expected sojourn time
`σ(n) = α_n s_0(n) + (1 - α_n) s_1(n)` of an arriving customer in the queue-observable system who
joins upon observing queue length `n` without observing the environment phase. -/
@[expose] noncomputable def qoExpectedSojourn (lam mu eta : Fin 2 → ℝ) (p : Fin 2 → ℕ → ℝ)
    (n : ℕ) : ℝ :=
  twoPhasePalmPosterior lam p 0 n * twoPhaseSojourn mu eta 0 n +
    twoPhasePalmPosterior lam p 1 n * twoPhaseSojourn mu eta 1 n

/-- Definitional unfolding of `qoExpectedSojourn`. -/
theorem qoExpectedSojourn_def (lam mu eta : Fin 2 → ℝ) (p : Fin 2 → ℕ → ℝ) :
    qoExpectedSojourn lam mu eta p = fun n ↦
      twoPhasePalmPosterior lam p 0 n * twoPhaseSojourn mu eta 0 n +
        twoPhasePalmPosterior lam p 1 n * twoPhaseSojourn mu eta 1 n := rfl

/-- Pointwise evaluation of `qoExpectedSojourn`. -/
@[simp, grind =] theorem qoExpectedSojourn_apply (lam mu eta : Fin 2 → ℝ) (p : Fin 2 → ℕ → ℝ)
    (n : ℕ) :
    qoExpectedSojourn lam mu eta p n =
      twoPhasePalmPosterior lam p 0 n * twoPhaseSojourn mu eta 0 n +
        twoPhasePalmPosterior lam p 1 n * twoPhaseSojourn mu eta 1 n := rfl

/-- Rational representation `(λ₀ p_{0,n} s₀(n) + λ₁ p_{1,n} s₁(n)) / (λ₀ p_{0,n} + λ₁ p_{1,n})`
of `qoExpectedSojourn`. -/
theorem qoExpectedSojourn_eq_div (lam mu eta : Fin 2 → ℝ) (p : Fin 2 → ℕ → ℝ) (n : ℕ) :
    qoExpectedSojourn lam mu eta p n =
      (lam 0 * p 0 n * twoPhaseSojourn mu eta 0 n +
        lam 1 * p 1 n * twoPhaseSojourn mu eta 1 n) / (lam 0 * p 0 n + lam 1 * p 1 n) := by
  rw [qoExpectedSojourn_apply, twoPhasePalmPosterior_apply, twoPhasePalmPosterior_apply,
    div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]

/-- Expected joining utility
`R - c_w (α_n s_0(n) + (1 - α_n) s_1(n))` of an arriving customer in the queue-observable system
who observes queue length `n` without observing the environment phase. -/
@[expose] noncomputable def qoUtility (R cw : ℝ) (lam mu eta : Fin 2 → ℝ) (p : Fin 2 → ℕ → ℝ)
    (n : ℕ) : ℝ :=
  R - cw * (twoPhasePalmPosterior lam p 0 n * twoPhaseSojourn mu eta 0 n +
    twoPhasePalmPosterior lam p 1 n * twoPhaseSojourn mu eta 1 n)

/-- Definitional unfolding of `qoUtility`. -/
theorem qoUtility_def (R cw : ℝ) (lam mu eta : Fin 2 → ℝ) (p : Fin 2 → ℕ → ℝ) :
    qoUtility R cw lam mu eta p = fun n ↦
      R - cw * (twoPhasePalmPosterior lam p 0 n * twoPhaseSojourn mu eta 0 n +
        twoPhasePalmPosterior lam p 1 n * twoPhaseSojourn mu eta 1 n) := rfl

/-- Pointwise evaluation of `qoUtility`. -/
@[simp, grind =] theorem qoUtility_apply (R cw : ℝ) (lam mu eta : Fin 2 → ℝ)
    (p : Fin 2 → ℕ → ℝ) (n : ℕ) :
    qoUtility R cw lam mu eta p n =
      R - cw * (twoPhasePalmPosterior lam p 0 n * twoPhaseSojourn mu eta 0 n +
        twoPhasePalmPosterior lam p 1 n * twoPhaseSojourn mu eta 1 n) := rfl

/-- Expresses `qoUtility R cw lam mu eta p n` in terms of `qoExpectedSojourn`. -/
theorem qoUtility_eq_sub_mul_qoExpectedSojourn (R cw : ℝ) (lam mu eta : Fin 2 → ℝ)
    (p : Fin 2 → ℕ → ℝ) (n : ℕ) :
    qoUtility R cw lam mu eta p n = R - cw * qoExpectedSojourn lam mu eta p n := rfl

/-- Explicit rational formula
`R - c_w (λ₀ p_{0,n} s₀(n) + λ₁ p_{1,n} s₁(n)) / (λ₀ p_{0,n} + λ₁ p_{1,n})`
for the queue-observable expected joining utility. -/
theorem qoUtility_eq_div (R cw : ℝ) (lam mu eta : Fin 2 → ℝ) (p : Fin 2 → ℕ → ℝ) (n : ℕ) :
    qoUtility R cw lam mu eta p n =
      R - cw * ((lam 0 * p 0 n * twoPhaseSojourn mu eta 0 n +
        lam 1 * p 1 n * twoPhaseSojourn mu eta 1 n) / (lam 0 * p 0 n + lam 1 * p 1 n)) := by
  rw [qoUtility_eq_sub_mul_qoExpectedSojourn, qoExpectedSojourn_eq_div]

end GeneralQOUtility

/-! ### 2. Monotonicity under the monotone likelihood ratio order and threshold equilibria -/

section QOMonotonicity

/-- Exact cross-multiplication identity for the increment `α_{n + 1} - α_n` of the Palm posterior
probability of phase `0`. -/
theorem qoPosterior_succ_sub {lam : Fin 2 → ℝ} {p : Fin 2 → ℕ → ℝ} {n : ℕ}
    (hd0 : lam 0 * p 0 n + lam 1 * p 1 n ≠ 0)
    (hd1 : lam 0 * p 0 (n + 1) + lam 1 * p 1 (n + 1) ≠ 0) :
    twoPhasePalmPosterior lam p 0 (n + 1) - twoPhasePalmPosterior lam p 0 n =
      lam 0 * lam 1 * (p 0 (n + 1) * p 1 n - p 0 n * p 1 (n + 1)) /
        ((lam 0 * p 0 (n + 1) + lam 1 * p 1 (n + 1)) * (lam 0 * p 0 n + lam 1 * p 1 n)) := by
  rw [twoPhasePalmPosterior_apply, twoPhasePalmPosterior_apply, div_sub_div _ _ hd1 hd0]
  congr 1; ring

/-- Monotonicity `α_n ≤ α_{n + 1}` of the Palm posterior probability of phase `0` under the
monotone likelihood ratio inequality `p_{0, n} p_{1, n + 1} ≤ p_{0, n + 1} p_{1, n}`. -/
theorem qoPosterior_le_succ_of_mlr {lam : Fin 2 → ℝ} {p : Fin 2 → ℕ → ℝ} {n : ℕ}
    (hlam : ∀ i, 0 < lam i) (hd0 : 0 < lam 0 * p 0 n + lam 1 * p 1 n)
    (hd1 : 0 < lam 0 * p 0 (n + 1) + lam 1 * p 1 (n + 1))
    (hmlr : p 0 n * p 1 (n + 1) ≤ p 0 (n + 1) * p 1 n) :
    twoPhasePalmPosterior lam p 0 n ≤ twoPhasePalmPosterior lam p 0 (n + 1) := by
  refine sub_nonneg.mp ?_
  rw [qoPosterior_succ_sub hd0.ne' hd1.ne']
  exact div_nonneg
    (mul_nonneg (mul_nonneg (hlam 0).le (hlam 1).le) (sub_nonneg.mpr hmlr))
    (mul_nonneg hd1.le hd0.le)

/-- Three-term decomposition of the conditional expected sojourn increment
`σ(n + 1) - σ(n) = α_{n + 1} (s₀(n + 1) - s₀(n)) + (1 - α_{n + 1}) (s₁(n + 1) - s₁(n)) +
(α_{n + 1} - α_n) (s₀(n) - s₁(n))`. -/
theorem qoExpectedSojourn_succ_sub_eq {lam mu eta : Fin 2 → ℝ} {p : Fin 2 → ℕ → ℝ} {n : ℕ}
    (hd0 : lam 0 * p 0 n + lam 1 * p 1 n ≠ 0)
    (hd1 : lam 0 * p 0 (n + 1) + lam 1 * p 1 (n + 1) ≠ 0) :
    qoExpectedSojourn lam mu eta p (n + 1) - qoExpectedSojourn lam mu eta p n =
      twoPhasePalmPosterior lam p 0 (n + 1) *
          (twoPhaseSojourn mu eta 0 (n + 1) - twoPhaseSojourn mu eta 0 n) +
        (1 - twoPhasePalmPosterior lam p 0 (n + 1)) *
          (twoPhaseSojourn mu eta 1 (n + 1) - twoPhaseSojourn mu eta 1 n) +
        (twoPhasePalmPosterior lam p 0 (n + 1) - twoPhasePalmPosterior lam p 0 n) *
          (twoPhaseSojourn mu eta 0 n - twoPhaseSojourn mu eta 1 n) := by
  have hp0 : twoPhasePalmPosterior lam p 1 n = 1 - twoPhasePalmPosterior lam p 0 n :=
    eq_sub_of_add_eq' (twoPhasePalmPosterior_zero_add_one hd0)
  have hp1 : twoPhasePalmPosterior lam p 1 (n + 1) = 1 - twoPhasePalmPosterior lam p 0 (n + 1) :=
    eq_sub_of_add_eq' (twoPhasePalmPosterior_zero_add_one hd1)
  rw [qoExpectedSojourn_apply, qoExpectedSojourn_apply, hp0, hp1]
  ring

/-- Strict queue-length monotonicity `σ(n) < σ(n + 1)` of the conditional expected sojourn time
when `mu 0 ≤ mu 1` and the stationary distribution satisfies the MLR inequality at `(n, n + 1)`. -/
theorem qoExpectedSojourn_lt_succ_of_mlr {lam mu eta : Fin 2 → ℝ} {p : Fin 2 → ℕ → ℝ} {n : ℕ}
    (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (heta : ∀ i, 0 ≤ eta i)
    (hmu_le : mu 0 ≤ mu 1) (hp1 : ∀ i, 0 ≤ p i (n + 1))
    (hd0 : 0 < lam 0 * p 0 n + lam 1 * p 1 n)
    (hd1 : 0 < lam 0 * p 0 (n + 1) + lam 1 * p 1 (n + 1))
    (hmlr : p 0 n * p 1 (n + 1) ≤ p 0 (n + 1) * p 1 n) :
    qoExpectedSojourn lam mu eta p n < qoExpectedSojourn lam mu eta p (n + 1) := by
  refine sub_pos.mp ?_
  rw [qoExpectedSojourn_succ_sub_eq hd0.ne' hd1.ne']
  have hα0 : 0 ≤ twoPhasePalmPosterior lam p 0 (n + 1) :=
    div_nonneg (mul_nonneg (hlam 0).le (hp1 0)) hd1.le
  have hα1 : 0 ≤ 1 - twoPhasePalmPosterior lam p 0 (n + 1) := by
    rw [← eq_sub_of_add_eq' (twoPhasePalmPosterior_zero_add_one hd1.ne')]
    exact div_nonneg (mul_nonneg (hlam 1).le (hp1 1)) hd1.le
  have hs0 : 0 < twoPhaseSojourn mu eta 0 (n + 1) - twoPhaseSojourn mu eta 0 n :=
    sub_pos.mpr (twoPhaseSojourn_lt_succ hmu heta 0 n)
  have hs1 : 0 < twoPhaseSojourn mu eta 1 (n + 1) - twoPhaseSojourn mu eta 1 n :=
    sub_pos.mpr (twoPhaseSojourn_lt_succ hmu heta 1 n)
  have hterm3 : 0 ≤ (twoPhasePalmPosterior lam p 0 (n + 1) - twoPhasePalmPosterior lam p 0 n) *
      (twoPhaseSojourn mu eta 0 n - twoPhaseSojourn mu eta 1 n) :=
    mul_nonneg (sub_nonneg.mpr (qoPosterior_le_succ_of_mlr hlam hd0 hd1 hmlr))
      (sub_nonneg.mpr (twoPhaseSojourn_one_le_zero hmu heta hmu_le n))
  have hsum12 : 0 < twoPhasePalmPosterior lam p 0 (n + 1) *
      (twoPhaseSojourn mu eta 0 (n + 1) - twoPhaseSojourn mu eta 0 n) +
      (1 - twoPhasePalmPosterior lam p 0 (n + 1)) *
        (twoPhaseSojourn mu eta 1 (n + 1) - twoPhaseSojourn mu eta 1 n) := by
    rcases lt_or_eq_of_le hα0 with hpos0 | hzero0
    · linarith [mul_pos hpos0 hs0, mul_nonneg hα1 hs1.le]
    · rw [← hzero0, sub_zero, zero_mul, zero_add, one_mul]; exact hs1
  linarith

/-- One-step strict decrease `U_{n + 1} < U_n` of the queue-observable expected joining utility
under `mu 0 ≤ mu 1` and the MLR inequality at `(n, n + 1)`. -/
theorem qoUtility_succ_lt_of_mlr (R : ℝ) {cw : ℝ} {lam mu eta : Fin 2 → ℝ}
    {p : Fin 2 → ℕ → ℝ} {n : ℕ} (hcw : 0 < cw) (hlam : ∀ i, 0 < lam i)
    (hmu : ∀ i, 0 < mu i) (heta : ∀ i, 0 ≤ eta i) (hmu_le : mu 0 ≤ mu 1)
    (hp1 : ∀ i, 0 ≤ p i (n + 1)) (hd0 : 0 < lam 0 * p 0 n + lam 1 * p 1 n)
    (hd1 : 0 < lam 0 * p 0 (n + 1) + lam 1 * p 1 (n + 1))
    (hmlr : p 0 n * p 1 (n + 1) ≤ p 0 (n + 1) * p 1 n) :
    qoUtility R cw lam mu eta p (n + 1) < qoUtility R cw lam mu eta p n := by
  rw [qoUtility_eq_sub_mul_qoExpectedSojourn, qoUtility_eq_sub_mul_qoExpectedSojourn]
  linarith [mul_lt_mul_of_pos_left
    (qoExpectedSojourn_lt_succ_of_mlr hlam hmu heta hmu_le hp1 hd0 hd1 hmlr) hcw]

/-- **Proposition 2**: for a stationary distribution `p` induced
by a joining strategy `a` under `mu 0 ≤ mu 1` and satisfying the MLR order across adjacent levels
of the Palm support, the expected joining utility `n ↦ qoUtility R cw lam mu eta p n` is strictly
decreasing on `{n : ℕ | 0 < lam 0 * p 0 n + lam 1 * p 1 n}`. -/
theorem qoUtility_strictAntiOn_palmSupport (R : ℝ) {cw : ℝ} {lam mu eta : Fin 2 → ℝ}
    {a : Fin 2 → ℕ → ℝ} {p : Fin 2 → ℕ → ℝ} (hp : IsTwoPhaseQueueStationary lam mu eta a p)
    (hcw : 0 < cw) (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (heta : ∀ i, 0 ≤ eta i)
    (hmu_le : mu 0 ≤ mu 1)
    (hmlr : ∀ n, 0 < lam 0 * p 0 n + lam 1 * p 1 n →
      0 < lam 0 * p 0 (n + 1) + lam 1 * p 1 (n + 1) →
      p 0 n * p 1 (n + 1) ≤ p 0 (n + 1) * p 1 n) :
    StrictAntiOn (qoUtility R cw lam mu eta p) {n : ℕ | 0 < lam 0 * p 0 n + lam 1 * p 1 n} := by
  intro m hm n hn hmn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn.le
  cases d with
  | zero => omega
  | succ d =>
    induction d with
    | zero =>
      exact qoUtility_succ_lt_of_mlr R hcw hlam hmu heta hmu_le (fun i ↦ hp.nonneg i (m + 1))
        hm hn (hmlr m hm hn)
    | succ d ih =>
      have hn_mem : 0 < lam 0 * p 0 (m + (d + 1 + 1)) + lam 1 * p 1 (m + (d + 1 + 1)) := hn
      have hn' : 0 < lam 0 * p 0 (m + d + 1 + 1) + lam 1 * p 1 (m + d + 1 + 1) := by
        simpa only [Nat.add_assoc] using hn_mem
      have hmid : 0 < lam 0 * p 0 (m + d + 1) + lam 1 * p 1 (m + d + 1) :=
        hp.palm_denom_pos_of_le hlam hmu (by omega) hn'
      have hstep := qoUtility_succ_lt_of_mlr R hcw hlam hmu heta hmu_le
        (fun i ↦ hp.nonneg i (m + d + 2)) hmid hn' (hmlr (m + d + 1) hmid hn')
      have hmid_mem : m + (d + 1) ∈ {n : ℕ | 0 < lam 0 * p 0 n + lam 1 * p 1 n} := by
        change 0 < lam 0 * p 0 (m + (d + 1)) + lam 1 * p 1 (m + (d + 1))
        simpa only [Nat.add_assoc] using hmid
      have hprev := ih hmid_mem (by omega)
      rw [← Nat.add_assoc] at hprev ⊢
      exact hstep.trans hprev

/-- Threshold structure of a symmetric equilibrium strategy `a : ℕ → ℝ` on the Palm support when
the induced stationary distribution satisfies the MLR inequality and `mu 0 ≤ mu 1`: if `m < n` are
both in the Palm support and `a m < 1`, then `a n = 0`. -/
theorem qoEquilibrium_threshold_of_mlr {R cw : ℝ} {lam mu eta : Fin 2 → ℝ} {a : ℕ → ℝ}
    {p : Fin 2 → ℕ → ℝ} (hp : IsTwoPhaseQueueStationary lam mu eta (fun _ k ↦ a k) p)
    (hcw : 0 < cw) (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (heta : ∀ i, 0 ≤ eta i)
    (hmu_le : mu 0 ≤ mu 1)
    (hmlr : ∀ n, 0 < lam 0 * p 0 n + lam 1 * p 1 n →
      0 < lam 0 * p 0 (n + 1) + lam 1 * p 1 (n + 1) →
      p 0 n * p 1 (n + 1) ≤ p 0 (n + 1) * p 1 n)
    (ha_mem : ∀ n, 0 < lam 0 * p 0 n + lam 1 * p 1 n → a n ∈ Set.Icc (0 : ℝ) 1)
    (hbr : ∀ n, 0 < lam 0 * p 0 n + lam 1 * p 1 n → ∀ b ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ (a n - b) * qoUtility R cw lam mu eta p n)
    {m n : ℕ} (hm : 0 < lam 0 * p 0 m + lam 1 * p 1 m)
    (hn : 0 < lam 0 * p 0 n + lam 1 * p 1 n) (hmn : m < n) (ham : a m < 1) :
    a n = 0 := by
  have hu_lt : qoUtility R cw lam mu eta p n < qoUtility R cw lam mu eta p m :=
    qoUtility_strictAntiOn_palmSupport R hp hcw hlam hmu heta hmu_le hmlr hm hn hmn
  have hbr_m := hbr m hm 1 ⟨zero_le_one, le_rfl⟩
  have hum_le : qoUtility R cw lam mu eta p m ≤ 0 := by
    nlinarith
  have hun_lt : qoUtility R cw lam mu eta p n < 0 := hu_lt.trans_le hum_le
  have hbr_n := hbr n hn 0 ⟨le_rfl, zero_le_one⟩
  rw [sub_zero] at hbr_n
  have han_le : a n ≤ 0 := by nlinarith
  exact le_antisymm han_le (ha_mem n hn).1

/-- Contrapositive threshold corollary on the Palm support: if `m < n` are both in the Palm support
and `0 < a n`, then `a m = 1`. -/
theorem qoEquilibrium_eq_one_of_lt_of_pos {R cw : ℝ} {lam mu eta : Fin 2 → ℝ} {a : ℕ → ℝ}
    {p : Fin 2 → ℕ → ℝ} (hp : IsTwoPhaseQueueStationary lam mu eta (fun _ k ↦ a k) p)
    (hcw : 0 < cw) (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (heta : ∀ i, 0 ≤ eta i)
    (hmu_le : mu 0 ≤ mu 1)
    (hmlr : ∀ n, 0 < lam 0 * p 0 n + lam 1 * p 1 n →
      0 < lam 0 * p 0 (n + 1) + lam 1 * p 1 (n + 1) →
      p 0 n * p 1 (n + 1) ≤ p 0 (n + 1) * p 1 n)
    (ha_mem : ∀ n, 0 < lam 0 * p 0 n + lam 1 * p 1 n → a n ∈ Set.Icc (0 : ℝ) 1)
    (hbr : ∀ n, 0 < lam 0 * p 0 n + lam 1 * p 1 n → ∀ b ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ (a n - b) * qoUtility R cw lam mu eta p n)
    {m n : ℕ} (hm : 0 < lam 0 * p 0 m + lam 1 * p 1 m)
    (hn : 0 < lam 0 * p 0 n + lam 1 * p 1 n) (hmn : m < n) (han : 0 < a n) :
    a m = 1 := by
  by_contra hne
  have ham_lt : a m < 1 := lt_of_le_of_ne (ha_mem m hm).2 hne
  exact han.ne' (qoEquilibrium_threshold_of_mlr hp hcw hlam hmu heta hmu_le hmlr ha_mem hbr
    hm hn hmn ham_lt)

/-- Likelihood-ratio stochastic order characterization: nondecrease of the conditional queue-length
likelihood ratio `(p_{0, n} / pEnv_0) / (p_{1, n} / pEnv_1)` is equivalent to the cross-product
inequality `p_{0, n} p_{1, n + 1} ≤ p_{0, n + 1} p_{1, n}`. -/
theorem mlr_iff_condProb_ratio_le {p : Fin 2 → ℕ → ℝ} {pEnv : Fin 2 → ℝ} {n : ℕ}
    (hpEnv0 : 0 < pEnv 0) (hpEnv1 : 0 < pEnv 1)
    (hp10 : 0 < p 1 n) (hp11 : 0 < p 1 (n + 1)) :
    (p 0 n / pEnv 0) / (p 1 n / pEnv 1) ≤ (p 0 (n + 1) / pEnv 0) / (p 1 (n + 1) / pEnv 1) ↔
      p 0 n * p 1 (n + 1) ≤ p 0 (n + 1) * p 1 n := by
  have hd0 : 0 < pEnv 0 * p 1 n := mul_pos hpEnv0 hp10
  have hd1 : 0 < pEnv 0 * p 1 (n + 1) := mul_pos hpEnv0 hp11
  rw [div_div_div_eq, div_div_div_eq, div_le_div_iff₀ hd0 hd1]
  have hscale : 0 < pEnv 0 * pEnv 1 := mul_pos hpEnv0 hpEnv1
  constructor
  · intro h
    have hmul : (pEnv 0 * pEnv 1) * (p 0 n * p 1 (n + 1)) ≤
        (pEnv 0 * pEnv 1) * (p 0 (n + 1) * p 1 n) := by linarith
    exact le_of_mul_le_mul_left hmul hscale
  · intro h
    have hmul : (pEnv 0 * pEnv 1) * (p 0 n * p 1 (n + 1)) ≤
        (pEnv 0 * pEnv 1) * (p 0 (n + 1) * p 1 n) := mul_le_mul_of_nonneg_left h hscale.le
    linarith

/-- Palm-conditioned version of `mlr_iff_condProb_ratio_le` via conditional PASTA. -/
theorem mlr_iff_palmCondProb_ratio_le {lam : Fin 2 → ℝ} {p : Fin 2 → ℕ → ℝ} {pEnv : Fin 2 → ℝ}
    {n : ℕ} (hlam : ∀ i, 0 < lam i) (hpEnv0 : 0 < pEnv 0) (hpEnv1 : 0 < pEnv 1)
    (hp10 : 0 < p 1 n) (hp11 : 0 < p 1 (n + 1)) :
    (twoPhasePalmDist lam pEnv p 0 n / twoPhasePalmPhaseMarginal lam pEnv 0) /
        (twoPhasePalmDist lam pEnv p 1 n / twoPhasePalmPhaseMarginal lam pEnv 1) ≤
      (twoPhasePalmDist lam pEnv p 0 (n + 1) / twoPhasePalmPhaseMarginal lam pEnv 0) /
        (twoPhasePalmDist lam pEnv p 1 (n + 1) / twoPhasePalmPhaseMarginal lam pEnv 1) ↔
      p 0 n * p 1 (n + 1) ≤ p 0 (n + 1) * p 1 n := by
  have havg : avgRate pEnv lam ≠ 0 :=
    (avgRate_pos (fun i ↦ by rcases fin_two_cases i with rfl | rfl <;> assumption) hlam).ne'
  rw [twoPhasePalmDist_div_phaseMarginal p n (hlam 0).ne' hpEnv0.ne' havg,
    twoPhasePalmDist_div_phaseMarginal p n (hlam 1).ne' hpEnv1.ne' havg,
    twoPhasePalmDist_div_phaseMarginal p (n + 1) (hlam 0).ne' hpEnv0.ne' havg,
    twoPhasePalmDist_div_phaseMarginal p (n + 1) (hlam 1).ne' hpEnv1.ne' havg,
    mlr_iff_condProb_ratio_le hpEnv0 hpEnv1 hp10 hp11]

end QOMonotonicity

/-! ### 3. Subsection 3.1: QO rapid oscillations of the environment -/

section QORapidOscillations

/-- Limiting stationary joint distribution
`p_{i, n} = p_{i•} * truncGeomDist (ρ̄) nBar n`
of the queue-observable system under rapid environment oscillations (`η₀, η₁ → ∞`, `η₀ / η₁ → C`),
where `ρ̄ = avgRate (ratioEnvMarginal C) lam / avgRate (ratioEnvMarginal C) mu`. -/
@[expose] noncomputable def qoRapidDist (lam mu : Fin 2 → ℝ) (C : ℝ) (nBar : ℕ)
    (i : Fin 2) (n : ℕ) : ℝ :=
  ratioEnvMarginal C i *
    truncGeomDist (avgRate (ratioEnvMarginal C) lam / avgRate (ratioEnvMarginal C) mu) nBar n

/-- Definitional unfolding of `qoRapidDist`. -/
theorem qoRapidDist_def (lam mu : Fin 2 → ℝ) (C : ℝ) (nBar : ℕ) :
    qoRapidDist lam mu C nBar = fun i n ↦ ratioEnvMarginal C i *
      truncGeomDist (avgRate (ratioEnvMarginal C) lam / avgRate (ratioEnvMarginal C) mu) nBar n :=
  rfl

/-- Pointwise evaluation of `qoRapidDist`. -/
@[simp, grind =] theorem qoRapidDist_apply (lam mu : Fin 2 → ℝ) (C : ℝ) (nBar : ℕ)
    (i : Fin 2) (n : ℕ) :
    qoRapidDist lam mu C nBar i n = ratioEnvMarginal C i *
      truncGeomDist (avgRate (ratioEnvMarginal C) lam / avgRate (ratioEnvMarginal C) mu) nBar n :=
  rfl

/-- Closed-form geometric formula `p_{i•} ((1 - ρ̄) / (1 - ρ̄^{nBar + 1})) ρ̄^n` for `qoRapidDist`
when `ρ̄ ≠ 1` and `n ≤ nBar`. -/
theorem qoRapidDist_eq_of_ne_one {lam mu : Fin 2 → ℝ} {C : ℝ}
    (hρ : avgRate (ratioEnvMarginal C) lam / avgRate (ratioEnvMarginal C) mu ≠ 1)
    {nBar n : ℕ} (hn : n ≤ nBar) (i : Fin 2) :
    qoRapidDist lam mu C nBar i n =
      let ρBar := avgRate (ratioEnvMarginal C) lam / avgRate (ratioEnvMarginal C) mu
      ratioEnvMarginal C i * ((1 - ρBar) / (1 - ρBar ^ (nBar + 1)) * ρBar ^ n) := by
  rw [qoRapidDist_apply, truncGeomDist_eq_div_of_ne_one hρ hn]

/-- Limiting expected joining utility `R - c_w * ((n + 1) / μ̄)` in the queue-observable system
under rapid environment oscillations (`η₀, η₁ → ∞`, `η₀ / η₁ → C`), matching Naor's classical
model with averaged service rate `μ̄ = avgRate (ratioEnvMarginal C) mu`. -/
@[expose] noncomputable def qoRapidUtility (R cw : ℝ) (mu : Fin 2 → ℝ) (C : ℝ) (n : ℕ) : ℝ :=
  R - cw * ((n + 1 : ℝ) / avgRate (ratioEnvMarginal C) mu)

/-- Definitional unfolding of `qoRapidUtility`. -/
theorem qoRapidUtility_def (R cw : ℝ) (mu : Fin 2 → ℝ) (C : ℝ) :
    qoRapidUtility R cw mu C = fun n : ℕ ↦
      R - cw * ((n + 1 : ℝ) / avgRate (ratioEnvMarginal C) mu) := rfl

/-- Pointwise evaluation of `qoRapidUtility`. -/
@[simp, grind =] theorem qoRapidUtility_apply (R cw : ℝ) (mu : Fin 2 → ℝ) (C : ℝ) (n : ℕ) :
    qoRapidUtility R cw mu C n =
      R - cw * ((n + 1 : ℝ) / avgRate (ratioEnvMarginal C) mu) := rfl

private lemma qoRapidDist_pos {lam mu : Fin 2 → ℝ} {C : ℝ} (hlam : ∀ i, 0 < lam i)
    (hmu : ∀ i, 0 < mu i) (hC : 0 < C) {nBar n : ℕ} (hn : n ≤ nBar) (i : Fin 2) :
    0 < qoRapidDist lam mu C nBar i n := by
  have hpEnv := ratioEnvMarginal_pos hC
  exact mul_pos (hpEnv i)
    (truncGeomDist_pos (div_pos (avgRate_pos hpEnv hlam) (avgRate_pos hpEnv hmu)) hn)

/-- Algebraic utility identity when both phase sojourn times equal the rapid-limit value
`(n + 1) / μ̄` on `qoRapidDist`. -/
theorem qoUtility_qoRapidDist (R cw : ℝ) {lam mu : Fin 2 → ℝ} {C : ℝ} (hlam : ∀ i, 0 < lam i)
    (hmu : ∀ i, 0 < mu i) (hC : 0 < C) {nBar n : ℕ} (hn : n ≤ nBar) :
    R - cw * (twoPhasePalmPosterior lam (qoRapidDist lam mu C nBar) 0 n *
        ((n + 1 : ℝ) / avgRate (ratioEnvMarginal C) mu) +
      twoPhasePalmPosterior lam (qoRapidDist lam mu C nBar) 1 n *
        ((n + 1 : ℝ) / avgRate (ratioEnvMarginal C) mu)) =
      qoRapidUtility R cw mu C n := by
  have hd : lam 0 * qoRapidDist lam mu C nBar 0 n + lam 1 * qoRapidDist lam mu C nBar 1 n ≠ 0 :=
    (add_pos (mul_pos (hlam 0) (qoRapidDist_pos hlam hmu hC hn 0))
      (mul_pos (hlam 1) (qoRapidDist_pos hlam hmu hC hn 1))).ne'
  rw [← add_mul, twoPhasePalmPosterior_zero_add_one hd, one_mul, qoRapidUtility_apply]

/-- **Rapid-oscillation limit of QO joining utility**: under a threshold policy `nBar`, as
`etaFam x 1 → ∞` with `etaFam x 0 / etaFam x 1 → C > 0`, the finite-buffer queue-observable joining
utility at queue length `n ≤ nBar` converges to `qoRapidUtility R cw mu C n`. -/
theorem tendsto_qoUtility_rapid {α : Type*} {l : Filter α} (R cw : ℝ) {lam mu : Fin 2 → ℝ}
    {etaFam : α → Fin 2 → ℝ} {a : ℕ → ℝ} {C : ℝ} {nBar n : ℕ}
    (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hC : 0 < C) (hn : n ≤ nBar)
    (ha : ∀ k < nBar, a k = 1) (heta_pos : ∀ᶠ x in l, ∀ i, 0 < etaFam x i)
    (heta_top : Tendsto (fun x ↦ etaFam x 1) l atTop)
    (heta_ratio : Tendsto (fun x ↦ etaFam x 0 / etaFam x 1) l (𝓝 C)) :
    Tendsto (fun x ↦ qoUtility R cw lam mu (etaFam x)
        (twoPhaseFinBufferStationary lam mu (etaFam x) a nBar) n) l
      (𝓝 (qoRapidUtility R cw mu C n)) := by
  have hp0 := tendsto_twoPhaseFinBufferStationary_rapid hlam hmu hC ha heta_pos heta_top
    heta_ratio 0 n
  have hp1 := tendsto_twoPhaseFinBufferStationary_rapid hlam hmu hC ha heta_pos heta_top
    heta_ratio 1 n
  have hs0 := tendsto_twoPhaseSojourn_rapid hmu hC heta_top heta_ratio 0 n
  have hs1 := tendsto_twoPhaseSojourn_rapid hmu hC heta_top heta_ratio 1 n
  let pLim := qoRapidDist lam mu C nBar
  let sLim := (n + 1 : ℝ) / avgRate (ratioEnvMarginal C) mu
  have hd_pos : 0 < lam 0 * pLim 0 n + lam 1 * pLim 1 n :=
    add_pos (mul_pos (hlam 0) (qoRapidDist_pos hlam hmu hC hn 0))
      (mul_pos (hlam 1) (qoRapidDist_pos hlam hmu hC hn 1))
  have hnum : Tendsto (fun x ↦
      lam 0 * twoPhaseFinBufferStationary lam mu (etaFam x) a nBar 0 n *
        twoPhaseSojourn mu (etaFam x) 0 n +
      lam 1 * twoPhaseFinBufferStationary lam mu (etaFam x) a nBar 1 n *
        twoPhaseSojourn mu (etaFam x) 1 n) l
      (𝓝 (lam 0 * pLim 0 n * sLim + lam 1 * pLim 1 n * sLim)) :=
    ((tendsto_const_nhds.mul hp0).mul hs0).add ((tendsto_const_nhds.mul hp1).mul hs1)
  have hden : Tendsto (fun x ↦
      lam 0 * twoPhaseFinBufferStationary lam mu (etaFam x) a nBar 0 n +
      lam 1 * twoPhaseFinBufferStationary lam mu (etaFam x) a nBar 1 n) l
      (𝓝 (lam 0 * pLim 0 n + lam 1 * pLim 1 n)) :=
    (tendsto_const_nhds.mul hp0).add (tendsto_const_nhds.mul hp1)
  have hlim_val : R - cw * ((lam 0 * pLim 0 n * sLim + lam 1 * pLim 1 n * sLim) /
      (lam 0 * pLim 0 n + lam 1 * pLim 1 n)) = qoRapidUtility R cw mu C n := by
    rw [← qoUtility_qoRapidDist R cw hlam hmu hC hn, twoPhasePalmPosterior_apply,
      twoPhasePalmPosterior_apply, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  rw [← hlim_val]
  simp_rw [qoUtility_eq_div]
  exact tendsto_const_nhds.sub (tendsto_const_nhds.mul (hnum.div hden hd_pos.ne'))

/-- Naor-type balking threshold characterization in the rapid-oscillation limit: for `0 ≤ R`,
`0 < cw`, `0 < C`, and `0 < mu i`, `0 ≤ qoRapidUtility R cw mu C n` holds if and only if
`n < Nat.floor (R * avgRate (ratioEnvMarginal C) mu / cw)`. -/
theorem qoRapidThreshold_spec {R cw : ℝ} {mu : Fin 2 → ℝ} {C : ℝ} (hR : 0 ≤ R) (hcw : 0 < cw)
    (hmu : ∀ i, 0 < mu i) (hC : 0 < C) (n : ℕ) :
    0 ≤ qoRapidUtility R cw mu C n ↔
      n < Nat.floor (R * avgRate (ratioEnvMarginal C) mu / cw) := by
  have hmuBar : 0 < avgRate (ratioEnvMarginal C) mu := avgRate_pos (ratioEnvMarginal_pos hC) hmu
  have hx : 0 ≤ R * avgRate (ratioEnvMarginal C) mu / cw :=
    div_nonneg (mul_nonneg hR hmuBar.le) hcw.le
  rw [qoRapidUtility_apply, sub_nonneg, ← le_div_iff₀' hcw, div_le_iff₀ hmuBar,
    div_mul_eq_mul_div, ← Nat.cast_add_one, ← Nat.le_floor_iff hx, Nat.succ_le_iff]

end QORapidOscillations

/-! ### 4. Subsection 3.2: QO very slow transitions between environment phases -/

section QOSlowTransitions

/-- Limiting stationary joint distribution
`p_{i, n}(a) = p_{i•} * truncStrategyProdDist (lam i / mu i) a nBar n`
of the queue-observable system under a general joining strategy `a` in the slow-transition limit
(`η₀, η₁ → 0`, `η₀ / η₁ → C`). -/
@[expose] noncomputable def qoSlowStrategyDist (lam mu : Fin 2 → ℝ) (C : ℝ) (a : ℕ → ℝ) (nBar : ℕ)
    (i : Fin 2) (n : ℕ) : ℝ :=
  ratioEnvMarginal C i * truncStrategyProdDist (lam i / mu i) a nBar n

/-- Definitional unfolding of `qoSlowStrategyDist`. -/
theorem qoSlowStrategyDist_def (lam mu : Fin 2 → ℝ) (C : ℝ) (a : ℕ → ℝ) (nBar : ℕ) :
    qoSlowStrategyDist lam mu C a nBar = fun i n ↦
      ratioEnvMarginal C i * truncStrategyProdDist (lam i / mu i) a nBar n := rfl

/-- Pointwise evaluation of `qoSlowStrategyDist`. -/
@[simp, grind =] theorem qoSlowStrategyDist_apply (lam mu : Fin 2 → ℝ) (C : ℝ) (a : ℕ → ℝ)
    (nBar : ℕ) (i : Fin 2) (n : ℕ) :
    qoSlowStrategyDist lam mu C a nBar i n =
      ratioEnvMarginal C i * truncStrategyProdDist (lam i / mu i) a nBar n := rfl

private lemma sum_strategyProd_pos {ρ : ℝ} (hρ : 0 ≤ ρ) {a : ℕ → ℝ} {nBar : ℕ}
    (ha : ∀ k < nBar, 0 ≤ a k) :
    0 < ∑ m ∈ range (nBar + 1), (ρ ^ m * ∏ k ∈ range m, a k) := by
  have hnn : ∀ m ∈ range (nBar + 1), 0 ≤ ρ ^ m * ∏ k ∈ range m, a k := fun m hm ↦
    mul_nonneg (pow_nonneg hρ m) (prod_nonneg fun k hk ↦
      ha k (lt_of_lt_of_le (mem_range.mp hk) (Nat.lt_succ_iff.mp (mem_range.mp hm))))
  have h0 : (1 : ℝ) ≤ ∑ m ∈ range (nBar + 1), (ρ ^ m * ∏ k ∈ range m, a k) := by
    simpa using single_le_sum hnn (mem_range.mpr (Nat.succ_pos nBar))
  linarith

/-- Cross-product sign factorization in the slow-transition limit: for `n < nBar`,
`p_{0, n + 1}(a) p_{1, n}(a) - p_{0, n}(a) p_{1, n + 1}(a)` equals a strictly positive prefactor
times `ρ_0 - ρ_1 = lam 0 / mu 0 - lam 1 / mu 1`. -/
theorem qoSlowStrategyDist_mlr_diff_eq {lam mu : Fin 2 → ℝ} {C : ℝ} {a : ℕ → ℝ} {nBar n : ℕ}
    (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hC : 0 < C)
    (ha_nn : ∀ k < nBar, 0 ≤ a k) (ha_pos : ∀ k ≤ n, 0 < a k) (hn : n < nBar) :
    ∃ c : ℝ, 0 < c ∧
      qoSlowStrategyDist lam mu C a nBar 0 (n + 1) * qoSlowStrategyDist lam mu C a nBar 1 n -
        qoSlowStrategyDist lam mu C a nBar 0 n * qoSlowStrategyDist lam mu C a nBar 1 (n + 1) =
        c * (lam 0 / mu 0 - lam 1 / mu 1) := by
  let ρ0 := lam 0 / mu 0
  let ρ1 := lam 1 / mu 1
  let Z0 := ∑ m ∈ range (nBar + 1), (ρ0 ^ m * ∏ k ∈ range m, a k)
  let Z1 := ∑ m ∈ range (nBar + 1), (ρ1 ^ m * ∏ k ∈ range m, a k)
  let A := ∏ k ∈ range n, a k
  have hρ0_pos : 0 < ρ0 := div_pos (hlam 0) (hmu 0)
  have hρ1_pos : 0 < ρ1 := div_pos (hlam 1) (hmu 1)
  have hZ0_pos : 0 < Z0 := sum_strategyProd_pos hρ0_pos.le ha_nn
  have hZ1_pos : 0 < Z1 := sum_strategyProd_pos hρ1_pos.le ha_nn
  have hA_pos : 0 < A := prod_pos fun k hk ↦ ha_pos k (le_of_lt (mem_range.mp hk))
  refine ⟨(ratioEnvMarginal C 0 / Z0) * (ratioEnvMarginal C 1 / Z1) *
    (ρ0 ^ n * ρ1 ^ n * (A ^ 2 * a n)), ?_, ?_⟩
  · exact mul_pos
      (mul_pos (div_pos (ratioEnvMarginal_pos hC 0) hZ0_pos)
        (div_pos (ratioEnvMarginal_pos hC 1) hZ1_pos))
      (mul_pos (mul_pos (pow_pos hρ0_pos n) (pow_pos hρ1_pos n))
        (mul_pos (sq_pos_of_pos hA_pos) (ha_pos n le_rfl)))
  · simp only [qoSlowStrategyDist_apply, truncStrategyProdDist_of_le _ _ hn.le,
      truncStrategyProdDist_of_le _ _ (Nat.succ_le_of_lt hn), pow_succ, prod_range_succ]
    change (ratioEnvMarginal C 0 * ((ρ0 ^ n * ρ0 * (A * a n)) / Z0)) *
        (ratioEnvMarginal C 1 * ((ρ1 ^ n * A) / Z1)) -
      (ratioEnvMarginal C 0 * ((ρ0 ^ n * A) / Z0)) *
        (ratioEnvMarginal C 1 * ((ρ1 ^ n * ρ1 * (A * a n)) / Z1)) = _
    ring

/-- Equivalence between the MLR inequality for `qoSlowStrategyDist` at `(n, n + 1)` (`n < nBar`)
and the traffic-intensity ordering `lam 1 / mu 1 ≤ lam 0 / mu 0`. -/
theorem qoSlowStrategyDist_mlr_iff {lam mu : Fin 2 → ℝ} {C : ℝ} {a : ℕ → ℝ} {nBar n : ℕ}
    (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hC : 0 < C)
    (ha_nn : ∀ k < nBar, 0 ≤ a k) (ha_pos : ∀ k ≤ n, 0 < a k) (hn : n < nBar) :
    qoSlowStrategyDist lam mu C a nBar 0 n * qoSlowStrategyDist lam mu C a nBar 1 (n + 1) ≤
      qoSlowStrategyDist lam mu C a nBar 0 (n + 1) * qoSlowStrategyDist lam mu C a nBar 1 n ↔
      lam 1 / mu 1 ≤ lam 0 / mu 0 := by
  obtain ⟨c, hc, heq⟩ := qoSlowStrategyDist_mlr_diff_eq hlam hmu hC ha_nn ha_pos hn
  rw [← sub_nonneg, heq, mul_nonneg_iff_of_pos_left hc, sub_nonneg]

/-- Primitive sufficient condition `(mu 0 - mu 1) * (lam 0 / mu 0 - lam 1 / mu 1) ≤ 0` with
`mu 0 < mu 1` for `qoSlowStrategyDist` to satisfy the MLR inequality. -/
theorem qoSlowStrategyDist_mlr_of_primitive {lam mu : Fin 2 → ℝ} {C : ℝ} {a : ℕ → ℝ}
    {nBar n : ℕ} (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hC : 0 < C)
    (hmu_lt : mu 0 < mu 1) (hprim : (mu 0 - mu 1) * (lam 0 / mu 0 - lam 1 / mu 1) ≤ 0)
    (ha_nn : ∀ k < nBar, 0 ≤ a k) (ha_pos : ∀ k ≤ n, 0 < a k) (hn : n < nBar) :
    qoSlowStrategyDist lam mu C a nBar 0 n * qoSlowStrategyDist lam mu C a nBar 1 (n + 1) ≤
      qoSlowStrategyDist lam mu C a nBar 0 (n + 1) * qoSlowStrategyDist lam mu C a nBar 1 n := by
  rw [qoSlowStrategyDist_mlr_iff hlam hmu hC ha_nn ha_pos hn]
  have hneg : mu 0 - mu 1 < 0 := sub_neg.mpr hmu_lt
  nlinarith

/-- Limiting stationary joint distribution
`p_{i, n} = p_{i•} * truncGeomDist (lam i / mu i) nBar n`
of the queue-observable system under a threshold policy `nBar` in the slow-transition limit
(`η₀, η₁ → 0`, `η₀ / η₁ → C`). -/
@[expose] noncomputable def qoSlowThresholdDist (lam mu : Fin 2 → ℝ) (C : ℝ) (nBar : ℕ)
    (i : Fin 2) (n : ℕ) : ℝ :=
  ratioEnvMarginal C i * truncGeomDist (lam i / mu i) nBar n

/-- Definitional unfolding of `qoSlowThresholdDist`. -/
theorem qoSlowThresholdDist_def (lam mu : Fin 2 → ℝ) (C : ℝ) (nBar : ℕ) :
    qoSlowThresholdDist lam mu C nBar = fun i n ↦
      ratioEnvMarginal C i * truncGeomDist (lam i / mu i) nBar n := rfl

/-- Pointwise evaluation of `qoSlowThresholdDist`. -/
@[simp, grind =] theorem qoSlowThresholdDist_apply (lam mu : Fin 2 → ℝ) (C : ℝ) (nBar : ℕ)
    (i : Fin 2) (n : ℕ) :
    qoSlowThresholdDist lam mu C nBar i n =
      ratioEnvMarginal C i * truncGeomDist (lam i / mu i) nBar n := rfl

/-- Under a pure threshold policy (`∀ k < nBar, a k = 1`), `qoSlowStrategyDist` specializes to
`qoSlowThresholdDist`. -/
theorem qoSlowStrategyDist_eq_qoSlowThresholdDist (lam mu : Fin 2 → ℝ) (C : ℝ) {a : ℕ → ℝ}
    {nBar : ℕ} (ha : ∀ k < nBar, a k = 1) (i : Fin 2) (n : ℕ) :
    qoSlowStrategyDist lam mu C a nBar i n = qoSlowThresholdDist lam mu C nBar i n := by
  rw [qoSlowStrategyDist_apply, qoSlowThresholdDist_apply,
    truncStrategyProdDist_eq_truncGeomDist _ ha n]

/-- Closed-form geometric expression `p_{i•} ((1 - ρ_i) / (1 - ρ_i^{nBar + 1})) ρ_i^n` for
`qoSlowThresholdDist` when `ρ_i = lam i / mu i ≠ 1` and `n ≤ nBar`. -/
theorem qoSlowThresholdDist_eq_of_ne_one {lam mu : Fin 2 → ℝ} {C : ℝ} {i : Fin 2}
    (hρ : lam i / mu i ≠ 1) {nBar n : ℕ} (hn : n ≤ nBar) :
    qoSlowThresholdDist lam mu C nBar i n =
      ratioEnvMarginal C i * ((1 - lam i / mu i) / (1 - (lam i / mu i) ^ (nBar + 1)) *
        (lam i / mu i) ^ n) := by
  rw [qoSlowThresholdDist_apply, truncGeomDist_eq_div_of_ne_one hρ hn]

private lemma qoSlowThresholdDist_pos {lam mu : Fin 2 → ℝ} {C : ℝ} (hlam : ∀ i, 0 < lam i)
    (hmu : ∀ i, 0 < mu i) (hC : 0 < C) {nBar n : ℕ} (hn : n ≤ nBar) (i : Fin 2) :
    0 < qoSlowThresholdDist lam mu C nBar i n :=
  mul_pos (ratioEnvMarginal_pos hC i) (truncGeomDist_pos (div_pos (hlam i) (hmu i)) hn)

/-- Limiting expected joining utility
`U_{L=n}^{(nBar)} = R - c_w (n + 1) (α_n^{(nBar)} / μ_0 + (1 - α_n^{(nBar)}) / μ_1)`
against a threshold policy `nBar` in the slow-transition limit (`η₀, η₁ → 0`, `η₀ / η₁ → C`). -/
@[expose] noncomputable def qoSlowThresholdUtility (R cw : ℝ) (lam mu : Fin 2 → ℝ) (C : ℝ)
    (nBar n : ℕ) : ℝ :=
  R - cw * (n + 1 : ℝ) *
    (twoPhasePalmPosterior lam (qoSlowThresholdDist lam mu C nBar) 0 n / mu 0 +
      twoPhasePalmPosterior lam (qoSlowThresholdDist lam mu C nBar) 1 n / mu 1)

/-- Definitional unfolding of `qoSlowThresholdUtility`. -/
theorem qoSlowThresholdUtility_def (R cw : ℝ) (lam mu : Fin 2 → ℝ) (C : ℝ) (nBar : ℕ) :
    qoSlowThresholdUtility R cw lam mu C nBar = fun n : ℕ ↦
      R - cw * (n + 1 : ℝ) *
        (twoPhasePalmPosterior lam (qoSlowThresholdDist lam mu C nBar) 0 n / mu 0 +
          twoPhasePalmPosterior lam (qoSlowThresholdDist lam mu C nBar) 1 n / mu 1) := rfl

/-- Pointwise evaluation of `qoSlowThresholdUtility`. -/
@[simp, grind =] theorem qoSlowThresholdUtility_apply (R cw : ℝ) (lam mu : Fin 2 → ℝ) (C : ℝ)
    (nBar n : ℕ) :
    qoSlowThresholdUtility R cw lam mu C nBar n =
      R - cw * (n + 1 : ℝ) *
        (twoPhasePalmPosterior lam (qoSlowThresholdDist lam mu C nBar) 0 n / mu 0 +
          twoPhasePalmPosterior lam (qoSlowThresholdDist lam mu C nBar) 1 n / mu 1) := rfl

/-- **Slow-transition limit of QO joining utility**: under a threshold policy `nBar`, as
`etaFam x 1 → 0` with `etaFam x 0 / etaFam x 1 → C > 0`, the finite-buffer queue-observable joining
utility at queue length `n ≤ nBar` converges to `qoSlowThresholdUtility R cw lam mu C nBar n`. -/
theorem tendsto_qoUtility_slow_threshold {α : Type*} {l : Filter α} (R cw : ℝ)
    {lam mu : Fin 2 → ℝ} {etaFam : α → Fin 2 → ℝ} {a : ℕ → ℝ} {C : ℝ} {nBar n : ℕ}
    (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hC : 0 < C) (hn : n ≤ nBar)
    (ha : ∀ k < nBar, a k = 1) (heta_pos : ∀ᶠ x in l, ∀ i, 0 < etaFam x i)
    (heta_zero : Tendsto (fun x ↦ etaFam x 1) l (𝓝 0))
    (heta_ratio : Tendsto (fun x ↦ etaFam x 0 / etaFam x 1) l (𝓝 C)) :
    Tendsto (fun x ↦ qoUtility R cw lam mu (etaFam x)
        (twoPhaseFinBufferStationary lam mu (etaFam x) a nBar) n) l
      (𝓝 (qoSlowThresholdUtility R cw lam mu C nBar n)) := by
  have hp0 := tendsto_twoPhaseFinBufferStationary_slow_threshold hlam hmu hC ha heta_pos
    heta_zero heta_ratio 0 n
  have hp1 := tendsto_twoPhaseFinBufferStationary_slow_threshold hlam hmu hC ha heta_pos
    heta_zero heta_ratio 1 n
  have hs0 := tendsto_twoPhaseSojourn_slow_of_tendsto_div hmu heta_pos heta_zero heta_ratio 0 n
  have hs1 := tendsto_twoPhaseSojourn_slow_of_tendsto_div hmu heta_pos heta_zero heta_ratio 1 n
  let pLim := qoSlowThresholdDist lam mu C nBar
  have hd_pos : 0 < lam 0 * pLim 0 n + lam 1 * pLim 1 n :=
    add_pos (mul_pos (hlam 0) (qoSlowThresholdDist_pos hlam hmu hC hn 0))
      (mul_pos (hlam 1) (qoSlowThresholdDist_pos hlam hmu hC hn 1))
  have hnum : Tendsto (fun x ↦
      lam 0 * twoPhaseFinBufferStationary lam mu (etaFam x) a nBar 0 n *
        twoPhaseSojourn mu (etaFam x) 0 n +
      lam 1 * twoPhaseFinBufferStationary lam mu (etaFam x) a nBar 1 n *
        twoPhaseSojourn mu (etaFam x) 1 n) l
      (𝓝 (lam 0 * pLim 0 n * ((n + 1 : ℝ) / mu 0) +
        lam 1 * pLim 1 n * ((n + 1 : ℝ) / mu 1))) :=
    ((tendsto_const_nhds.mul hp0).mul hs0).add ((tendsto_const_nhds.mul hp1).mul hs1)
  have hden : Tendsto (fun x ↦
      lam 0 * twoPhaseFinBufferStationary lam mu (etaFam x) a nBar 0 n +
      lam 1 * twoPhaseFinBufferStationary lam mu (etaFam x) a nBar 1 n) l
      (𝓝 (lam 0 * pLim 0 n + lam 1 * pLim 1 n)) :=
    (tendsto_const_nhds.mul hp0).add (tendsto_const_nhds.mul hp1)
  have hlim_val : R - cw * ((lam 0 * pLim 0 n * ((n + 1 : ℝ) / mu 0) +
      lam 1 * pLim 1 n * ((n + 1 : ℝ) / mu 1)) / (lam 0 * pLim 0 n + lam 1 * pLim 1 n)) =
      qoSlowThresholdUtility R cw lam mu C nBar n := by
    rw [qoSlowThresholdUtility_apply, twoPhasePalmPosterior_apply, twoPhasePalmPosterior_apply]
    ring
  rw [← hlim_val]
  simp_rw [qoUtility_eq_div]
  exact tendsto_const_nhds.sub (tendsto_const_nhds.mul (hnum.div hden hd_pos.ne'))

/-- Equilibrium threshold inequalities in the slow-transition limit for `1 ≤ nBar`: nonnegativity
of `qoSlowThresholdUtility` at `nBar - 1` and strict negativity at `nBar` hold if and only if
`nBar * (α_{nBar - 1} / μ_0 + (1 - α_{nBar - 1}) / μ_1) ≤ R / c_w` and
`(nBar + 1) * (α_{nBar} / μ_0 + (1 - α_{nBar}) / μ_1) > R / c_w`. -/
theorem qoSlowThresholdEquilibrium_iff {R cw : ℝ} {lam mu : Fin 2 → ℝ} {C : ℝ} {nBar : ℕ}
    (hcw : 0 < cw) (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hC : 0 < C)
    (hnBar : 1 ≤ nBar) :
    (0 ≤ qoSlowThresholdUtility R cw lam mu C nBar (nBar - 1) ∧
        qoSlowThresholdUtility R cw lam mu C nBar nBar < 0) ↔
      (nBar : ℝ) *
          (twoPhasePalmPosterior lam (qoSlowThresholdDist lam mu C nBar) 0 (nBar - 1) / mu 0 +
            (1 - twoPhasePalmPosterior lam (qoSlowThresholdDist lam mu C nBar) 0 (nBar - 1)) /
              mu 1) ≤ R / cw ∧
        R / cw < (nBar + 1 : ℝ) *
          (twoPhasePalmPosterior lam (qoSlowThresholdDist lam mu C nBar) 0 nBar / mu 0 +
            (1 - twoPhasePalmPosterior lam (qoSlowThresholdDist lam mu C nBar) 0 nBar) / mu 1) := by
  have hd_prev : lam 0 * qoSlowThresholdDist lam mu C nBar 0 (nBar - 1) +
      lam 1 * qoSlowThresholdDist lam mu C nBar 1 (nBar - 1) ≠ 0 :=
    (add_pos (mul_pos (hlam 0) (qoSlowThresholdDist_pos hlam hmu hC (Nat.sub_le nBar 1) 0))
      (mul_pos (hlam 1) (qoSlowThresholdDist_pos hlam hmu hC (Nat.sub_le nBar 1) 1))).ne'
  have hd_curr : lam 0 * qoSlowThresholdDist lam mu C nBar 0 nBar +
      lam 1 * qoSlowThresholdDist lam mu C nBar 1 nBar ≠ 0 :=
    (add_pos (mul_pos (hlam 0) (qoSlowThresholdDist_pos hlam hmu hC le_rfl 0))
      (mul_pos (hlam 1) (qoSlowThresholdDist_pos hlam hmu hC le_rfl 1))).ne'
  have hp_prev : twoPhasePalmPosterior lam (qoSlowThresholdDist lam mu C nBar) 1 (nBar - 1) =
      1 - twoPhasePalmPosterior lam (qoSlowThresholdDist lam mu C nBar) 0 (nBar - 1) :=
    eq_sub_of_add_eq' (twoPhasePalmPosterior_zero_add_one hd_prev)
  have hp_curr : twoPhasePalmPosterior lam (qoSlowThresholdDist lam mu C nBar) 1 nBar =
      1 - twoPhasePalmPosterior lam (qoSlowThresholdDist lam mu C nBar) 0 nBar :=
    eq_sub_of_add_eq' (twoPhasePalmPosterior_zero_add_one hd_curr)
  have hcast : ((nBar - 1 : ℕ) : ℝ) + 1 = (nBar : ℝ) := by
    rw [Nat.cast_sub hnBar, Nat.cast_one, sub_add_cancel]
  rw [qoSlowThresholdUtility_apply, qoSlowThresholdUtility_apply, hp_prev, hp_curr, hcast,
    sub_nonneg, sub_lt_zero, mul_assoc cw, mul_assoc cw, ← le_div_iff₀' hcw, ← div_lt_iff₀' hcw]

/-- Zero-threshold equilibrium condition in the slow-transition limit (`nBar = 0`): all customers
balk (`qoSlowThresholdUtility R cw lam mu C 0 0 < 0`) if and only if
`R / cw < α_0^{(0)} / mu 0 + (1 - α_0^{(0)}) / mu 1`. -/
theorem qoSlowThresholdEquilibrium_zero_iff {R cw : ℝ} {lam mu : Fin 2 → ℝ} {C : ℝ}
    (hcw : 0 < cw) (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hC : 0 < C) :
    qoSlowThresholdUtility R cw lam mu C 0 0 < 0 ↔
      R / cw <
        twoPhasePalmPosterior lam (qoSlowThresholdDist lam mu C 0) 0 0 / mu 0 +
          (1 - twoPhasePalmPosterior lam (qoSlowThresholdDist lam mu C 0) 0 0) / mu 1 := by
  have hd : lam 0 * qoSlowThresholdDist lam mu C 0 0 0 +
      lam 1 * qoSlowThresholdDist lam mu C 0 1 0 ≠ 0 :=
    (add_pos (mul_pos (hlam 0) (qoSlowThresholdDist_pos hlam hmu hC le_rfl 0))
      (mul_pos (hlam 1) (qoSlowThresholdDist_pos hlam hmu hC le_rfl 1))).ne'
  have hp1 : twoPhasePalmPosterior lam (qoSlowThresholdDist lam mu C 0) 1 0 =
      1 - twoPhasePalmPosterior lam (qoSlowThresholdDist lam mu C 0) 0 0 :=
    eq_sub_of_add_eq' (twoPhasePalmPosterior_zero_add_one hd)
  rw [qoSlowThresholdUtility_apply, hp1, Nat.cast_zero, zero_add, mul_one, sub_lt_zero,
    ← div_lt_iff₀' hcw]

/-- Special case `mu 0 = mu 1` in the slow-transition limit: `qoSlowThresholdUtility` reduces to
Naor's classical utility `R - c_w (n + 1) / μ_0`. -/
theorem qoSlowThresholdUtility_of_mu_eq (R cw : ℝ) {lam mu : Fin 2 → ℝ} {C : ℝ} {nBar n : ℕ}
    (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hC : 0 < C) (hn : n ≤ nBar)
    (hmu_eq : mu 0 = mu 1) :
    qoSlowThresholdUtility R cw lam mu C nBar n = R - cw * ((n + 1 : ℝ) / mu 0) := by
  have hd : lam 0 * qoSlowThresholdDist lam mu C nBar 0 n +
      lam 1 * qoSlowThresholdDist lam mu C nBar 1 n ≠ 0 :=
    (add_pos (mul_pos (hlam 0) (qoSlowThresholdDist_pos hlam hmu hC hn 0))
      (mul_pos (hlam 1) (qoSlowThresholdDist_pos hlam hmu hC hn 1))).ne'
  rw [qoSlowThresholdUtility_apply, ← hmu_eq, ← add_div,
    twoPhasePalmPosterior_zero_add_one hd, one_div]
  ring

/-- When traffic intensities match (`lam 0 / mu 0 = lam 1 / mu 1`), the Palm posterior under
`qoSlowThresholdDist` at any `n ≤ nBar` coincides with the unconditional Palm phase marginal
`twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C)`. -/
theorem twoPhasePalmPosterior_qoSlowThresholdDist_of_rho_eq {lam mu : Fin 2 → ℝ} (C : ℝ)
    {nBar n : ℕ} (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hn : n ≤ nBar)
    (hrho : lam 0 / mu 0 = lam 1 / mu 1) (i : Fin 2) :
    twoPhasePalmPosterior lam (qoSlowThresholdDist lam mu C nBar) i n =
      twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) i := by
  let g := truncGeomDist (lam 0 / mu 0) nBar n
  have hg_ne : g ≠ 0 := (truncGeomDist_pos (div_pos (hlam 0) (hmu 0)) hn).ne'
  have hp0 : qoSlowThresholdDist lam mu C nBar 0 n = ratioEnvMarginal C 0 * g := rfl
  have hp1 : qoSlowThresholdDist lam mu C nBar 1 n = ratioEnvMarginal C 1 * g := by
    rw [qoSlowThresholdDist_apply, ← hrho]
  have hpi : qoSlowThresholdDist lam mu C nBar i n = ratioEnvMarginal C i * g := by
    rcases fin_two_cases i with rfl | rfl; exacts [hp0, hp1]
  rw [twoPhasePalmPosterior_apply, hpi, hp0, hp1, twoPhasePalmPhaseMarginal_apply, avgRate_def]
  have hnum : lam i * (ratioEnvMarginal C i * g) = (lam i * ratioEnvMarginal C i) * g := by ring
  have hden : lam 0 * (ratioEnvMarginal C 0 * g) + lam 1 * (ratioEnvMarginal C 1 * g) =
      (ratioEnvMarginal C 0 * lam 0 + ratioEnvMarginal C 1 * lam 1) * g := by ring
  rw [hnum, hden, mul_div_mul_right _ _ hg_ne]

/-- Special case `lam 0 / mu 0 = lam 1 / mu 1` in the slow-transition limit:
`qoSlowThresholdUtility` equals Naor's utility with arrival-conditioned mean service time
`(λ₀ p_{0•} / μ₀ + λ₁ p_{1•} / μ₁) / (λ₀ p_{0•} + λ₁ p_{1•})`. -/
theorem qoSlowThresholdUtility_of_rho_eq (R cw : ℝ) {lam mu : Fin 2 → ℝ} {C : ℝ} {nBar n : ℕ}
    (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hn : n ≤ nBar)
    (hrho : lam 0 / mu 0 = lam 1 / mu 1) :
    qoSlowThresholdUtility R cw lam mu C nBar n =
      R - cw * ((lam 0 * ratioEnvMarginal C 0 / mu 0 + lam 1 * ratioEnvMarginal C 1 / mu 1) /
        (lam 0 * ratioEnvMarginal C 0 + lam 1 * ratioEnvMarginal C 1)) * (n + 1 : ℝ) := by
  rw [qoSlowThresholdUtility_apply,
    twoPhasePalmPosterior_qoSlowThresholdDist_of_rho_eq C hlam hmu hn hrho 0,
    twoPhasePalmPosterior_qoSlowThresholdDist_of_rho_eq C hlam hmu hn hrho 1,
    twoPhasePalmPhaseMarginal_apply, twoPhasePalmPhaseMarginal_apply,
    div_div, div_div, div_mul_eq_div_div_swap, div_mul_eq_div_div_swap, ← add_div, avgRate_def]
  have hden : ratioEnvMarginal C 0 * lam 0 + ratioEnvMarginal C 1 * lam 1 =
      lam 0 * ratioEnvMarginal C 0 + lam 1 * ratioEnvMarginal C 1 := by ring
  rw [hden]; ring

end QOSlowTransitions

end Papers.arxiv_2609_32345
