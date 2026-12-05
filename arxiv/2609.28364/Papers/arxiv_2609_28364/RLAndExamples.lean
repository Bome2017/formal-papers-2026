module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oswin So, Eric Yu, Chuchu Fan, "LEAP-CBF: A
   Safety Filter for Uncertain Systems with Least-Effort Adversarial Potentials",
   arXiv:2609.28364 (v1), https://arxiv.org/abs/2609.28364. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2609_28364.BudgetQP

/-!
# Section V (Deep RL Objectives) and Section VI (Simulation Dynamics and Disturbance Models)

Formalizes the mathematical structures of Section V (*Solving LEAP with Deep Reinforcement
Learning*, Eqs. 16–18) and the analytical simulation dynamics and stochastic disturbance models of
Section VI (*Simulation Experiments*, Eqs. 19–20) of *LEAP-CBF: A Safety Filter for Uncertain
Systems with Least-Effort Adversarial Potentials* (`arXiv:2609.28364v1`):

1. **Section V — Discretized Rollouts, Alternating RL Objectives, and Deployed LEAP Estimator**:
   - One-step discretized dynamics rollout $x_{t+1} = F_{\Delta t}(x_t, u_t, d_t)$
     (`discreteRollout`, Eqs. 16b, 17b).
   - Adversary cumulative discounted effort objective (Eq. 16a, `\label{eq:rl_adv_obj}`)
     $\sum_{t=0}^{T-1} \gamma^t \ell(d_t) \Delta t$ (`adversaryDiscountedEffort`), non-negativity,
     undiscounted ($\gamma = 1$) Riemann-sum reduction, and Bochner-integral expectation identities
     (`expected_adversaryDiscountedEffort_eq_sum`, `expected_adversaryDiscountedEffort_nonneg`).
   - Fallback worst-case critic objective (Eq. 17a, `\label{eq:rl_fb_obj}`) and minimax duality
     $\sup_{t \in S} (-J^{\pi_{\mathrm{fb}}}(x_t)) = -\inf_{t \in S} J^{\pi_{\mathrm{fb}}}(x_t)$
     (`fallbackObjective_sSup_neg_eq_neg_sInf`, `fallbackObjective_finset_sup'_neg_eq_neg_inf'`,
     `expected_fallbackObjective_finset_sup'_neg`).
   - Deployed refined LEAP estimator (Eq. 18, lines 499–508)
     $\widehat{J}_{\pi_{\mathrm{fb}}}(x) = \mathbf{1}\{s_\eta(x) < \tau_s\}
     [c_\phi(x)(-V_{\mathrm{feas}}(x)) + (1 - c_\phi(x)) J_{\mathrm{cap}}]$
     (`deployedLEAPEstimate`) with boundary regimes and range bounds.
2. **Section VI — Simulation Dynamics and Disturbance Models**:
   - Unit interval clipping operator $\mathrm{clip}(z, -1, 1)$ (`clipUnit`).
   - Noisy Dubins Reach-Avoid car dynamics (`dubinsDynamics`, `dubinsDynamics_noise_eq`) and
     AR(1) time-correlated Gaussian steering noise model (Section VI-A, Eq. 19,
     `\label{eq:dubins_eval_noise}`) with stationary variance invariance
     $\rho^2 \sigma^2 + \sigma^2 (1 - \rho^2) = \sigma^2$ (`dubinsAR1Step`,
     `dubinsAR1_stationary_variance_invariance`, `dubinsAR1Step_variance`,
     `dubinsAR1Step_stationary_variance`, `standardGaussian_variance_one`).
   - Position-swapping first-order actuator tracking-latency model
     (Section VI-C, Eq. 20, `\label{eq:posswap_latency_dynamics}`) (`latencyFactor`,
     `executedAccelStep`, `executedAccelStep_zero_latency`, `executedAccelStep_error_norm`).

Concrete continuous-time intended-domain system instantiations of Definition 1, Theorems 1–4,
Corollary 1, and the quadratic-effort QP reduction are formalized in
`Papers.«arxiv-2609.28364».ConcreteSystems`.

## Main declarations

* `Papers.«arxiv-2609.28364».discreteRollout`,
  `Papers.«arxiv-2609.28364».adversaryDiscountedEffort`,
  `Papers.«arxiv-2609.28364».expected_adversaryDiscountedEffort_eq_sum`,
  `Papers.«arxiv-2609.28364».expected_adversaryDiscountedEffort_nonneg`
* `Papers.«arxiv-2609.28364».fallbackObjective_sSup_neg_eq_neg_sInf`,
  `Papers.«arxiv-2609.28364».fallbackObjective_finset_sup'_neg_eq_neg_inf'`,
  `Papers.«arxiv-2609.28364».expected_fallbackObjective_finset_sup'_neg`
* `Papers.«arxiv-2609.28364».deployedLEAPEstimate`,
  `Papers.«arxiv-2609.28364».deployedLEAPEstimate_bounds`
* `Papers.«arxiv-2609.28364».clipUnit`, `Papers.«arxiv-2609.28364».dubinsDynamics`,
  `Papers.«arxiv-2609.28364».dubinsDynamics_noise_eq`,
  `Papers.«arxiv-2609.28364».dubinsCorrelationCoeff`, `Papers.«arxiv-2609.28364».dubinsAR1Step`,
  `Papers.«arxiv-2609.28364».dubinsAR1_stationary_variance_invariance`,
  `Papers.«arxiv-2609.28364».dubinsAR1Step_variance`,
  `Papers.«arxiv-2609.28364».dubinsAR1Step_stationary_variance`,
  `Papers.«arxiv-2609.28364».standardGaussian_variance_one`
* `Papers.«arxiv-2609.28364».latencyFactor`, `Papers.«arxiv-2609.28364».executedAccelStep`
-/

public section

namespace Papers.arxiv_2609_28364

open Set Filter Topology
open scoped Pointwise

variable {X_type U_type D_type : Type*}

/-! ## Section V: Discretized Rollouts and Alternating RL Objectives (Eqs. 16–18) -/

/-- Discrete-time trajectory recursion $x_{t+1} = F_{\Delta t}(x_t, u_t, d_t)$ starting at
$x_0$ under control sequence `u` and disturbance sequence `d` (Section V, Eqs. 16b, 17b). -/
def discreteRollout (F_dt : X_type → U_type → D_type → X_type)
    (x₀ : X_type) (u : ℕ → U_type) (d : ℕ → D_type) : ℕ → X_type
  | 0 => x₀
  | t + 1 => F_dt (discreteRollout F_dt x₀ u d t) (u t) (d t)

@[simp]
theorem discreteRollout_zero (F_dt : X_type → U_type → D_type → X_type)
    (x₀ : X_type) (u : ℕ → U_type) (d : ℕ → D_type) :
    discreteRollout F_dt x₀ u d 0 = x₀ := by rfl

@[simp]
theorem discreteRollout_succ (F_dt : X_type → U_type → D_type → X_type)
    (x₀ : X_type) (u : ℕ → U_type) (d : ℕ → D_type) (t : ℕ) :
    discreteRollout F_dt x₀ u d (t + 1) =
      F_dt (discreteRollout F_dt x₀ u d t) (u t) (d t) := by rfl

/-- Adversary discounted cumulative effort objective along a discrete rollout up to first hitting
step `T` (Section V, Eq. 16a, `\label{eq:rl_adv_obj}`):
$$\sum_{t=0}^{T-1} \gamma^t \ell(d_t) \Delta t.$$ -/
def adversaryDiscountedEffort (ℓ : D_type → ℝ) (γ Δt : ℝ) (d : ℕ → D_type) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, γ ^ t * ℓ (d t) * Δt

theorem adversaryDiscountedEffort_def (ℓ : D_type → ℝ) (γ Δt : ℝ) (d : ℕ → D_type) (T : ℕ) :
    adversaryDiscountedEffort ℓ γ Δt d T = ∑ t ∈ Finset.range T, γ ^ t * ℓ (d t) * Δt := by rfl

@[simp]
theorem adversaryDiscountedEffort_zero (ℓ : D_type → ℝ) (γ Δt : ℝ) (d : ℕ → D_type) :
    adversaryDiscountedEffort ℓ γ Δt d 0 = 0 := by
  simp [adversaryDiscountedEffort]

theorem adversaryDiscountedEffort_succ (ℓ : D_type → ℝ) (γ Δt : ℝ) (d : ℕ → D_type) (T : ℕ) :
    adversaryDiscountedEffort ℓ γ Δt d (T + 1) =
      adversaryDiscountedEffort ℓ γ Δt d T + γ ^ T * ℓ (d T) * Δt := by
  simp [adversaryDiscountedEffort, Finset.sum_range_succ]

/-- For non-negative discount factor $\gamma \geq 0$, time step $\Delta t \geq 0$, and effort rate
$\ell(d_t) \geq 0$, the adversary discounted cumulative effort (Eq. 16a) is non-negative. -/
theorem adversaryDiscountedEffort_nonneg {ℓ : D_type → ℝ} {γ Δt : ℝ} {d : ℕ → D_type} {T : ℕ}
    (hγ : 0 ≤ γ) (hΔt : 0 ≤ Δt) (hℓ : ∀ t < T, 0 ≤ ℓ (d t)) :
    0 ≤ adversaryDiscountedEffort ℓ γ Δt d T := by
  refine Finset.sum_nonneg fun t ht ↦ ?_
  exact mul_nonneg (mul_nonneg (pow_nonneg hγ t) (hℓ t (Finset.mem_range.mp ht))) hΔt

/-- In the undiscounted limit $\gamma = 1$, the adversary cumulative objective (Eq. 16a) reduces
to the Riemann sum $\sum_{t=0}^{T-1} \ell(d_t) \Delta t$ of the continuous-time LEAP objective
(Eq. 5). -/
@[simp]
theorem adversaryDiscountedEffort_gamma_one (ℓ : D_type → ℝ) (Δt : ℝ) (d : ℕ → D_type) (T : ℕ) :
    adversaryDiscountedEffort ℓ 1 Δt d T = ∑ t ∈ Finset.range T, ℓ (d t) * Δt := by
  simp [adversaryDiscountedEffort]

private theorem integrable_adversaryDiscountedEffort
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (ℓ : D_type → ℝ) (γ Δt : ℝ) (D_seq : ℕ → Ω → D_type) (T : ℕ)
    (h_int : ∀ t < T, MeasureTheory.Integrable (fun ω ↦ ℓ (D_seq t ω)) μ) :
    MeasureTheory.Integrable
      (fun ω ↦ adversaryDiscountedEffort ℓ γ Δt (fun t ↦ D_seq t ω) T) μ := by
  induction T with
  | zero => simp
  | succ T ih =>
    simp_rw [adversaryDiscountedEffort_succ]
    exact (ih fun t ht ↦ h_int t (Nat.lt_succ_of_lt ht)).add
      (((h_int T (Nat.lt_succ_self T)).const_mul (γ ^ T)).mul_const Δt)

/-- Expected adversary cumulative discounted effort along a stochastic rollout
(Section V, Eq. 16a):
$$\mathbb{E}\!\left[\sum_{t=0}^{T-1} \gamma^t \ell(d_t) \Delta t\right] =
  \sum_{t=0}^{T-1} \gamma^t \mathbb{E}[\ell(d_t)] \Delta t.$$ -/
theorem expected_adversaryDiscountedEffort_eq_sum
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (ℓ : D_type → ℝ) (γ Δt : ℝ) (D_seq : ℕ → Ω → D_type) (T : ℕ)
    (h_int : ∀ t < T, MeasureTheory.Integrable (fun ω ↦ ℓ (D_seq t ω)) μ) :
    (∫ ω, adversaryDiscountedEffort ℓ γ Δt (fun t ↦ D_seq t ω) T ∂μ) =
      ∑ t ∈ Finset.range T, γ ^ t * (∫ ω, ℓ (D_seq t ω) ∂μ) * Δt := by
  induction T with
  | zero =>
    simp
  | succ T ih =>
    have hT_int : ∀ t < T, MeasureTheory.Integrable (fun ω ↦ ℓ (D_seq t ω)) μ :=
      fun t ht ↦ h_int t (Nat.lt_succ_of_lt ht)
    have hprev_int := integrable_adversaryDiscountedEffort ℓ γ Δt D_seq T hT_int
    have hlast_int : MeasureTheory.Integrable (fun ω ↦ γ ^ T * ℓ (D_seq T ω) * Δt) μ :=
      ((h_int T (Nat.lt_succ_self T)).const_mul (γ ^ T)).mul_const Δt
    simp_rw [adversaryDiscountedEffort_succ, Finset.sum_range_succ]
    rw [MeasureTheory.integral_add hprev_int hlast_int, ih hT_int,
      MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]

/-- Non-negativity of the expected adversary cumulative discounted effort (Section V, Eq. 16a)
when $\gamma \geq 0$, $\Delta t \geq 0$, and $\ell(d_t) \geq 0$ almost surely at each step. -/
theorem expected_adversaryDiscountedEffort_nonneg
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {ℓ : D_type → ℝ} {γ Δt : ℝ} {D_seq : ℕ → Ω → D_type} {T : ℕ}
    (hγ : 0 ≤ γ) (hΔt : 0 ≤ Δt)
    (h_int : ∀ t < T, MeasureTheory.Integrable (fun ω ↦ ℓ (D_seq t ω)) μ)
    (h_nonneg : ∀ t < T, ∀ᵐ ω ∂μ, 0 ≤ ℓ (D_seq t ω)) :
    0 ≤ ∫ ω, adversaryDiscountedEffort ℓ γ Δt (fun t ↦ D_seq t ω) T ∂μ := by
  rw [expected_adversaryDiscountedEffort_eq_sum μ ℓ γ Δt D_seq T h_int]
  refine Finset.sum_nonneg fun t ht ↦ ?_
  have hint_nonneg : 0 ≤ ∫ ω, ℓ (D_seq t ω) ∂μ :=
    MeasureTheory.integral_nonneg_of_ae (h_nonneg t (Finset.mem_range.mp ht))
  exact mul_nonneg (mul_nonneg (pow_nonneg hγ t) hint_nonneg) hΔt

/-- **Fallback objective minimax duality** (Section V, Eq. 17):
When the adversary critic satisfies $V^{\mathrm{adv}}(x) = -J^{\pi_{\mathrm{fb}}}(x)$, the
worst-case critic value $\sup_{t \in S} V^{\mathrm{adv}}(x_t)$ encountered along a rollout equals
the negative of the minimum disturbance effort $\inf_{t \in S} J^{\pi_{\mathrm{fb}}}(x_t)$ required
to cause failure from any state along the rollout. -/
theorem fallbackObjective_sSup_neg_eq_neg_sInf (J : X_type → ℝ) (x : ℕ → X_type) (S : Set ℕ) :
    sSup ((fun t ↦ -J (x t)) '' S) = -sInf ((fun t ↦ J (x t)) '' S) := by
  have himg : (fun t ↦ -J (x t)) '' S = -((fun t ↦ J (x t)) '' S) := by
    ext y
    simp only [mem_image, Set.mem_neg]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, by ring⟩
    · rintro ⟨t, ht, hy⟩
      exact ⟨t, ht, by linarith⟩
  rw [himg, Real.sSup_neg]

/-- Finite-horizon counterpart of `fallbackObjective_sSup_neg_eq_neg_sInf` for non-empty finite
sets of rollout steps. -/
theorem fallbackObjective_finset_sup'_neg_eq_neg_inf'
    (J : X_type → ℝ) (x : ℕ → X_type) {S : Finset ℕ} (hS : S.Nonempty) :
    S.sup' hS (fun t ↦ -J (x t)) = -S.inf' hS (fun t ↦ J (x t)) := by
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]
    intro t ht
    rw [neg_le_neg_iff]
    exact Finset.inf'_le (fun s ↦ J (x s)) ht
  · rw [neg_le, Finset.le_inf'_iff]
    intro t ht
    rw [neg_le]
    exact Finset.le_sup' (fun s ↦ -J (x s)) ht

private theorem integrable_finset_inf'
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {S : Finset ℕ} (hS : S.Nonempty) {f : ℕ → Ω → ℝ}
    (hf : ∀ t ∈ S, MeasureTheory.Integrable (f t) μ) :
    MeasureTheory.Integrable (fun ω ↦ S.inf' hS (fun t ↦ f t ω)) μ := by
  induction S using Finset.cons_induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hS)
  | cons a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hf a (Finset.mem_singleton_self a)
    · have hfun : (fun ω ↦ (Finset.cons a s ha).inf' hS (fun t ↦ f t ω)) =
          fun ω ↦ f a ω ⊓ s.inf' hs (fun t ↦ f t ω) := by
        ext ω
        rw [Finset.inf'_cons]
      rw [hfun]
      exact (hf a (Finset.mem_cons_self a s)).inf
        (ih hs fun t ht ↦ hf t (Finset.mem_cons_of_mem ht))

/-- Expectation form of finite-horizon fallback minimax duality (Section V, Eq. 17):
$$\mathbb{E}\!\left[\max_{t \in S} \bigl(-J^{\pi_{\mathrm{fb}}}(x_t)\bigr)\right] =
  -\mathbb{E}\!\left[\min_{t \in S} J^{\pi_{\mathrm{fb}}}(x_t)\right].$$ -/
theorem expected_fallbackObjective_finset_sup'_neg
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {S : Finset ℕ} (hS : S.Nonempty) (J : X_type → ℝ) (X_seq : ℕ → Ω → X_type)
    (h_int : ∀ t ∈ S, MeasureTheory.Integrable (fun ω ↦ J (X_seq t ω)) μ) :
    (∫ ω, S.sup' hS (fun t ↦ -J (X_seq t ω)) ∂μ) =
      -∫ ω, S.inf' hS (fun t ↦ J (X_seq t ω)) ∂μ := by
  have hg_int : MeasureTheory.Integrable (fun ω ↦ S.inf' hS (fun t ↦ J (X_seq t ω))) μ :=
    integrable_finset_inf' hS h_int
  have hf_int : MeasureTheory.Integrable (fun ω ↦ S.sup' hS (fun t ↦ -J (X_seq t ω))) μ := by
    have h_eq : (fun ω ↦ S.sup' hS (fun t ↦ -J (X_seq t ω))) =
        fun ω ↦ -S.inf' hS (fun t ↦ J (X_seq t ω)) := by
      ext ω
      exact fallbackObjective_finset_sup'_neg_eq_neg_inf' J (fun t ↦ X_seq t ω) hS
    rw [h_eq]
    exact hg_int.neg
  have h_sum_zero :
      (∫ ω, S.sup' hS (fun t ↦ -J (X_seq t ω)) ∂μ) +
        (∫ ω, S.inf' hS (fun t ↦ J (X_seq t ω)) ∂μ) = 0 := by
    rw [← MeasureTheory.integral_add hf_int hg_int]
    have h_zero : (fun ω ↦ S.sup' hS (fun t ↦ -J (X_seq t ω)) +
        S.inf' hS (fun t ↦ J (X_seq t ω))) = fun _ ↦ 0 := by
      ext ω
      rw [fallbackObjective_finset_sup'_neg_eq_neg_inf' J (fun t ↦ X_seq t ω) hS]
      ring
    rw [h_zero, MeasureTheory.integral_zero]
  exact eq_neg_of_add_eq_zero_left h_sum_zero

/-- **Deployed refined LEAP estimator** (Section V, Eq. 18, lines 499–507):
$$\widehat{J}_{\pi_{\mathrm{fb}}}(x) = \mathbf{1}\{s_\eta(x) < \tau_s\}
\bigl[c_\phi(x)(-V_{\mathrm{feas}}(x)) + (1 - c_\phi(x)) J_{\mathrm{cap}}\bigr].$$ -/
noncomputable def deployedLEAPEstimate
    (s_η : X_type → ℝ) (τ_s : ℝ) (c_φ V_feas : X_type → ℝ) (J_cap : ℝ) (x : X_type) : ℝ :=
  if s_η x < τ_s then c_φ x * (-V_feas x) + (1 - c_φ x) * J_cap else 0

theorem deployedLEAPEstimate_def
    (s_η : X_type → ℝ) (τ_s : ℝ) (c_φ V_feas : X_type → ℝ) (J_cap : ℝ) (x : X_type) :
    deployedLEAPEstimate s_η τ_s c_φ V_feas J_cap x =
      if s_η x < τ_s then c_φ x * (-V_feas x) + (1 - c_φ x) * J_cap else 0 := by rfl

/-- States predicted fallback-unsafe ($s_\eta(x) \geq \tau_s$) receive zero estimated LEAP effort
(Section V, lines 497, 508). -/
theorem deployedLEAPEstimate_of_fallback_unsafe
    {s_η : X_type → ℝ} {τ_s : ℝ} {c_φ V_feas : X_type → ℝ} {J_cap : ℝ} {x : X_type}
    (h_unsafe : τ_s ≤ s_η x) :
    deployedLEAPEstimate s_η τ_s c_φ V_feas J_cap x = 0 := by
  rw [deployedLEAPEstimate_def, ite_eq_right (not_lt.mpr h_unsafe)]

/-- Fallback-safe states ($s_\eta(x) < \tau_s$) predicted unreachable by the adversary
($c_\phi(x) = 0$) receive the finite cost cap $J_{\mathrm{cap}}$ (Section V, line 508). -/
theorem deployedLEAPEstimate_of_unreachable
    {s_η : X_type → ℝ} {τ_s : ℝ} {c_φ V_feas : X_type → ℝ} {J_cap : ℝ} {x : X_type}
    (h_safe : s_η x < τ_s) (h_unreach : c_φ x = 0) :
    deployedLEAPEstimate s_η τ_s c_φ V_feas J_cap x = J_cap := by
  rw [deployedLEAPEstimate_def, ite_eq_left h_safe, h_unreach]
  ring

/-- Fallback-safe states ($s_\eta(x) < \tau_s$) predicted deterministically reachable by the
adversary ($c_\phi(x) = 1$) receive $-V_{\mathrm{feas}}(x)$ (Section V, Eq. 18). -/
theorem deployedLEAPEstimate_of_reachable
    {s_η : X_type → ℝ} {τ_s : ℝ} {c_φ V_feas : X_type → ℝ} {J_cap : ℝ} {x : X_type}
    (h_safe : s_η x < τ_s) (h_reach : c_φ x = 1) :
    deployedLEAPEstimate s_η τ_s c_φ V_feas J_cap x = -V_feas x := by
  rw [deployedLEAPEstimate_def, ite_eq_left h_safe, h_reach]
  ring

/-- When $c_\phi(x) \in [0, 1]$, $V_{\mathrm{feas}}(x) \leq 0$ (trained on negative disturbance
costs), and $J_{\mathrm{cap}} \geq 0$, the deployed LEAP estimator (Eq. 18) is non-negative and
bounded above by $\max(-V_{\mathrm{feas}}(x), J_{\mathrm{cap}})$. -/
theorem deployedLEAPEstimate_bounds
    {s_η : X_type → ℝ} {τ_s : ℝ} {c_φ V_feas : X_type → ℝ} {J_cap : ℝ} {x : X_type}
    (hc : c_φ x ∈ Icc (0 : ℝ) 1) (hV : V_feas x ≤ 0) (hJ : 0 ≤ J_cap) :
    0 ≤ deployedLEAPEstimate s_η τ_s c_φ V_feas J_cap x ∧
      deployedLEAPEstimate s_η τ_s c_φ V_feas J_cap x ≤ max (-V_feas x) J_cap := by
  have hnegV : 0 ≤ -V_feas x := neg_nonneg.mpr hV
  have hmax_nonneg : 0 ≤ max (-V_feas x) J_cap := le_trans hnegV (le_max_left _ _)
  rw [deployedLEAPEstimate_def]
  split_ifs with h
  · constructor
    · exact add_nonneg (mul_nonneg hc.1 hnegV) (mul_nonneg (sub_nonneg.mpr hc.2) hJ)
    · calc
        c_φ x * (-V_feas x) + (1 - c_φ x) * J_cap
          ≤ c_φ x * max (-V_feas x) J_cap + (1 - c_φ x) * max (-V_feas x) J_cap := by
            gcongr
            · exact hc.1
            · exact le_max_left _ _
            · exact sub_nonneg.mpr hc.2
            · exact le_max_right _ _
        _ = max (-V_feas x) J_cap := by ring
  · exact ⟨le_rfl, hmax_nonneg⟩

/-! ## Section VI: Simulation Dynamics and Disturbance Models (Eqs. 19–20) -/

/-- Unit-interval saturation $\mathrm{clip}(z, -1, 1) \coloneqq \max(-1, \min(z, 1))$
used in the Dubins car steering dynamics (Section VI-A, Eq. 19). -/
def clipUnit (z : ℝ) : ℝ :=
  max (-1) (min z 1)

theorem clipUnit_def (z : ℝ) : clipUnit z = max (-1) (min z 1) := by rfl

theorem clipUnit_mem_Icc (z : ℝ) : clipUnit z ∈ Icc (-1 : ℝ) 1 := by
  refine ⟨le_max_left (-1) (min z 1), max_le (by norm_num) (min_le_right z 1)⟩

theorem abs_clipUnit_le_one (z : ℝ) : |clipUnit z| ≤ 1 :=
  abs_le.mpr (clipUnit_mem_Icc z)

@[simp]
theorem clipUnit_eq_self {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) : clipUnit z = z := by
  rw [clipUnit_def, min_eq_left hz.2, max_eq_right hz.1]

/-- Constant-speed Dubins car dynamics (Section VI-A, line 563):
for state $x = (p_x, p_y, \theta) \in \mathbb{R}^3$, speed $v$, maximum yaw rate $\omega_{\max}$,
and disturbance scaling $d_{\max}$,
$$\dot{p}_x = v \cos\theta, \quad \dot{p}_y = v \sin\theta, \quad
\dot{\theta} = \omega_{\max} \mathrm{clip}(u + d_{\max} d, -1, 1).$$ -/
noncomputable def dubinsDynamics (v ω_max d_max : ℝ)
    (x : ℝ × ℝ × ℝ) (u d : ℝ) : ℝ × ℝ × ℝ :=
  (v * Real.cos x.2.2, v * Real.sin x.2.2, ω_max * clipUnit (u + d_max * d))

theorem dubinsDynamics_def (v ω_max d_max : ℝ) (x : ℝ × ℝ × ℝ) (u d : ℝ) :
    dubinsDynamics v ω_max d_max x u d =
      (v * Real.cos x.2.2, v * Real.sin x.2.2, ω_max * clipUnit (u + d_max * d)) := by rfl

/-- The Dubins car planar speed satisfies $\dot{p}_x^2 + \dot{p}_y^2 = v^2$, and the angular rate
satisfies $|\dot{\theta}| \leq \omega_{\max}$ whenever $\omega_{\max} \geq 0$. -/
theorem dubinsDynamics_speed_and_yawRate_bound
    {v ω_max d_max : ℝ} (hω : 0 ≤ ω_max) (x : ℝ × ℝ × ℝ) (u d : ℝ) :
    (dubinsDynamics v ω_max d_max x u d).1 ^ 2 +
        (dubinsDynamics v ω_max d_max x u d).2.1 ^ 2 = v ^ 2 ∧
      |(dubinsDynamics v ω_max d_max x u d).2.2| ≤ ω_max := by
  refine ⟨?_, ?_⟩
  · dsimp [dubinsDynamics]
    calc
      (v * Real.cos x.2.2) ^ 2 + (v * Real.sin x.2.2) ^ 2
        = v ^ 2 * (Real.cos x.2.2 ^ 2 + Real.sin x.2.2 ^ 2) := by ring
      _ = v ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  · dsimp [dubinsDynamics]
    rw [abs_mul, abs_of_nonneg hω]
    exact mul_le_of_le_one_right hω (abs_clipUnit_le_one _)

/-- At unit disturbance gain $d_{\max} = 1$, the Dubins car dynamics under additive steering
noise $e$ satisfy $\dot{\theta} = \omega_{\max} \mathrm{clip}(u + e, -1, 1)$
(Section VI-A, Eq. 19). -/
theorem dubinsDynamics_noise_eq (v ω_max : ℝ) (x : ℝ × ℝ × ℝ) (u e : ℝ) :
    dubinsDynamics v ω_max 1 x u e =
      (v * Real.cos x.2.2, v * Real.sin x.2.2, ω_max * clipUnit (u + e)) := by
  simp [dubinsDynamics_def]

/-- Time-correlated steering noise correlation factor $\rho = \exp(-\Delta t / \tau)$
(Section VI-A, Eq. 19, `\label{eq:dubins_eval_noise}`). -/
noncomputable def dubinsCorrelationCoeff (Δt τ : ℝ) : ℝ :=
  Real.exp (-Δt / τ)

theorem dubinsCorrelationCoeff_mem_Ioo {Δt τ : ℝ} (hΔt : 0 < Δt) (hτ : 0 < τ) :
    dubinsCorrelationCoeff Δt τ ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
  rw [neg_div, neg_lt_zero]
  exact div_pos hΔt hτ

/-- One-step AR(1) steering-noise update (Section VI-A, Eq. 19):
$$e_t = \rho e_{t-1} + \sigma \sqrt{1 - \rho^2} \, \xi_t.$$ -/
noncomputable def dubinsAR1Step (ρ σ e_prev ξ : ℝ) : ℝ :=
  ρ * e_prev + σ * Real.sqrt (1 - ρ ^ 2) * ξ

theorem dubinsAR1Step_def (ρ σ e_prev ξ : ℝ) :
    dubinsAR1Step ρ σ e_prev ξ = ρ * e_prev + σ * Real.sqrt (1 - ρ ^ 2) * ξ := by rfl

/-- **Algebraic stationary-variance identity for the AR(1) steering-noise coefficients**
(Section VI-A, Eq. 19): for $|\rho| \leq 1$, the autoregressive and innovation variance weights in
$e_t = \rho e_{t-1} + \sigma \sqrt{1 - \rho^2}\, \xi_t$ satisfy
$\rho^2 \sigma^2 + \bigl(\sigma \sqrt{1 - \rho^2}\bigr)^2 = \sigma^2$. -/
theorem dubinsAR1_stationary_variance_invariance {ρ σ : ℝ} (hρ : |ρ| ≤ 1) :
    ρ ^ 2 * σ ^ 2 + (σ * Real.sqrt (1 - ρ ^ 2)) ^ 2 = σ ^ 2 := by
  have hρ2 : ρ ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg ρ]
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hρ2)]
  ring

/-- **One-step variance propagation of the AR(1) steering-noise process**
(Section VI-A, Eq. 19): for independent square-integrable previous state $e_{t-1}$ and
innovation $\xi_t$ with $|\rho| \leq 1$,
$$\mathrm{Var}(e_t) = \rho^2 \mathrm{Var}(e_{t-1}) + \sigma^2 (1 - \rho^2) \mathrm{Var}(\xi_t).$$ -/
theorem dubinsAR1Step_variance
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {ρ σ : ℝ} {e_prev ξ : Ω → ℝ}
    (he : MeasureTheory.MemLp e_prev 2 μ) (hξ : MeasureTheory.MemLp ξ 2 μ)
    (hindep : ProbabilityTheory.IndepFun e_prev ξ μ) (hρ : |ρ| ≤ 1) :
    ProbabilityTheory.variance (fun ω ↦ dubinsAR1Step ρ σ (e_prev ω) (ξ ω)) μ =
      ρ ^ 2 * ProbabilityTheory.variance e_prev μ +
        σ ^ 2 * (1 - ρ ^ 2) * ProbabilityTheory.variance ξ μ := by
  let c : ℝ := σ * Real.sqrt (1 - ρ ^ 2)
  have hstep : (fun ω ↦ dubinsAR1Step ρ σ (e_prev ω) (ξ ω)) =
      fun ω ↦ ρ * e_prev ω + c * ξ ω := by
    ext ω
    exact dubinsAR1Step_def ρ σ (e_prev ω) (ξ ω)
  have he' : MeasureTheory.MemLp (fun ω ↦ ρ * e_prev ω) 2 μ := he.const_mul ρ
  have hξ' : MeasureTheory.MemLp (fun ω ↦ c * ξ ω) 2 μ := hξ.const_mul c
  have hindep' : ProbabilityTheory.IndepFun (fun ω ↦ ρ * e_prev ω) (fun ω ↦ c * ξ ω) μ :=
    hindep.comp (measurable_const_mul ρ) (measurable_const_mul c)
  have hρ2 : ρ ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg ρ]
  rw [hstep, hindep'.variance_fun_add he' hξ',
    ProbabilityTheory.variance_const_mul, ProbabilityTheory.variance_const_mul]
  have hc2 : c ^ 2 = σ ^ 2 * (1 - ρ ^ 2) := by
    dsimp [c]
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hρ2)]
  rw [hc2]

/-- **Stationary variance invariance of the AR(1) steering-noise process**
(Section VI-A, Eq. 19): when $\mathrm{Var}(e_{t-1}) = \sigma^2$, $\mathrm{Var}(\xi_t) = 1$,
$e_{t-1} \perp\!\!\!\perp \xi_t$, and $|\rho| \leq 1$, the updated steering noise satisfies
$\mathrm{Var}(e_t) = \sigma^2$. -/
theorem dubinsAR1Step_stationary_variance
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {ρ σ : ℝ} {e_prev ξ : Ω → ℝ}
    (he : MeasureTheory.MemLp e_prev 2 μ) (hξ : MeasureTheory.MemLp ξ 2 μ)
    (hindep : ProbabilityTheory.IndepFun e_prev ξ μ) (hρ : |ρ| ≤ 1)
    (he_var : ProbabilityTheory.variance e_prev μ = σ ^ 2)
    (hξ_var : ProbabilityTheory.variance ξ μ = 1) :
    ProbabilityTheory.variance (fun ω ↦ dubinsAR1Step ρ σ (e_prev ω) (ξ ω)) μ = σ ^ 2 := by
  rw [dubinsAR1Step_variance μ he hξ hindep hρ, he_var, hξ_var]
  ring

/-- The standard real Gaussian distribution $\mathcal{N}(0, 1)$ has unit variance
(Section VI-A, Eq. 19, $\xi_t \sim \mathcal{N}(0, 1)$). -/
theorem standardGaussian_variance_one :
    ProbabilityTheory.variance id (ProbabilityTheory.gaussianReal 0 1) = 1 := by
  simp

/-- First-order actuator tracking-latency factor $\lambda_\tau$
(Section VI-C, Eq. 20, `\label{eq:posswap_latency_dynamics}`):
$$\lambda_\tau = \begin{cases} 0, & \tau \leq 0, \\ e^{-\Delta t / \tau}, & \tau > 0.
\end{cases}$$ -/
noncomputable def latencyFactor (Δt τ : ℝ) : ℝ :=
  if 0 < τ then Real.exp (-Δt / τ) else 0

theorem latencyFactor_def (Δt τ : ℝ) :
    latencyFactor Δt τ = if 0 < τ then Real.exp (-Δt / τ) else 0 := by rfl

@[simp]
theorem latencyFactor_zero (Δt : ℝ) : latencyFactor Δt 0 = 0 := by
  simp [latencyFactor]

theorem latencyFactor_of_nonpos (Δt : ℝ) {τ : ℝ} (hτ : τ ≤ 0) :
    latencyFactor Δt τ = 0 := by
  rw [latencyFactor_def, ite_eq_right (not_lt.mpr hτ)]

theorem latencyFactor_mem_Ioo_of_pos {Δt τ : ℝ} (hΔt : 0 < Δt) (hτ : 0 < τ) :
    latencyFactor Δt τ ∈ Ioo (0 : ℝ) 1 := by
  rw [latencyFactor_def, ite_eq_left hτ]
  exact dubinsCorrelationCoeff_mem_Ioo hΔt hτ

theorem latencyFactor_mem_Ico {Δt τ : ℝ} (hΔt : 0 < Δt) :
    latencyFactor Δt τ ∈ Ico (0 : ℝ) 1 := by
  by_cases hτ : 0 < τ
  · exact Ioo_subset_Ico_self (latencyFactor_mem_Ioo_of_pos hΔt hτ)
  · rw [latencyFactor_of_nonpos Δt (not_lt.mp hτ)]
    exact ⟨le_rfl, zero_lt_one⟩

/-- First-order actuator acceleration update under tracking latency $\tau \geq 0$
(Section VI-C, Eq. 20):
$$a_{i,t+1}^{\mathrm{exec}} = \lambda_\tau a_{i,t}^{\mathrm{exec}} +
  (1 - \lambda_\tau) a_{i,t}^{\mathrm{cmd}}.$$ -/
noncomputable def executedAccelStep {E_acc : Type*} [AddCommGroup E_acc] [Module ℝ E_acc]
    (Δt τ : ℝ) (a_exec a_cmd : E_acc) : E_acc :=
  latencyFactor Δt τ • a_exec + (1 - latencyFactor Δt τ) • a_cmd

theorem executedAccelStep_def {E_acc : Type*} [AddCommGroup E_acc] [Module ℝ E_acc]
    (Δt τ : ℝ) (a_exec a_cmd : E_acc) :
    executedAccelStep Δt τ a_exec a_cmd =
      latencyFactor Δt τ • a_exec + (1 - latencyFactor Δt τ) • a_cmd := by rfl

/-- At zero latency ($\tau = 0$), executed acceleration immediately tracks the commanded
acceleration: $a_{i,t+1}^{\mathrm{exec}} = a_{i,t}^{\mathrm{cmd}}$ (Section VI-C, line 636). -/
@[simp]
theorem executedAccelStep_zero_latency {E_acc : Type*} [AddCommGroup E_acc] [Module ℝ E_acc]
    (Δt : ℝ) (a_exec a_cmd : E_acc) :
    executedAccelStep Δt 0 a_exec a_cmd = a_cmd := by
  simp [executedAccelStep]

/-- Tracking error contracts by the factor $\lambda_\tau \in [0, 1)$ at each step for
$\Delta t > 0$:
$\|a_{t+1}^{\mathrm{exec}} - a^{\mathrm{cmd}}\| = \lambda_\tau \|a_t^{\mathrm{exec}} -
a^{\mathrm{cmd}}\|$. -/
theorem executedAccelStep_error_norm {E_acc : Type*} [NormedAddCommGroup E_acc]
    [NormedSpace ℝ E_acc] {Δt : ℝ} (hΔt : 0 < Δt) (τ : ℝ) (a_exec a_cmd : E_acc) :
    ‖executedAccelStep Δt τ a_exec a_cmd - a_cmd‖ =
      latencyFactor Δt τ * ‖a_exec - a_cmd‖ := by
  have hdiff : executedAccelStep Δt τ a_exec a_cmd - a_cmd =
      latencyFactor Δt τ • (a_exec - a_cmd) := by
    rw [executedAccelStep_def, sub_smul, one_smul, smul_sub]
    abel
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (latencyFactor_mem_Ico hΔt).1]

end Papers.arxiv_2609_28364
