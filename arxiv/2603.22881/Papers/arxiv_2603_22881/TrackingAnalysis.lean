module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evagoras Makridis, Themistoklis
   Charalambous, "Cooperative Bandit Learning in Directed Networks with Arm-Access Constraints",
   arXiv:2603.22881 (v1), https://arxiv.org/abs/2603.22881. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_22881.RatioConsensus

/-!
# Running Ratio Consensus Dynamic Tracking and Empirical Mean Error Analysis

Formalizes Sections 4.1 and 4.2 of Evagoras Makridis and Themistoklis Charalambous, *Cooperative
Bandit Learning in Directed Networks with Arm-Access Constraints* (`arXiv:2603.22881v1`):

1. **Disagreement recursion and subspace invariance (Section 4.1)**:
   For any running consensus process `\hat{s}(t)` driven by a column-stochastic matrix `P` with
   right Perron eigenvector `\phi` (`P *ᵥ \phi = \phi`, `\sum_i \phi_i = 1`) and cumulative input
   `s(t) = \sum_{\tau < t} r(\tau)` (`cumInput`), the disagreement vector
   `e(t) := \hat{s}(t) - \phi \mathbf{1}^\top s(t)` (`disagreementVec`) satisfies the recursion
   `e(t + 1) = P *ᵥ e(t) + (I - \phi \mathbf{1}^\top) *ᵥ r(t)`
   (`disagreementVec_succ`), preserves `\mathbf{1}^\top e(t)
   = \mathbf{1}^\top e(0)` (vanishing identically when `\hat{s}(0) = 0`,
   `sum_disagreementVec_zero_eq_zero`), and expands as
   `e(t) = P^t *ᵥ e(0) + \sum_{\tau < t} P^{t - 1 - \tau} *ᵥ (I - \phi \mathbf{1}^\top) *ᵥ r(\tau)`
   (`disagreementVec_eq_pow_add_sum`).
2. **Dynamic tracking of running ratio consensus**:
   Exponential contraction of `P^t` on the disagreement subspace `\{x \mid \mathbf{1}^\top x = 0\}`
   (`exists_disagreement_contraction_of_isPrimitive`), explicit geometric-series bound
   `\|e(t)\|_\infty \le \sigma \rho^t \|e(0)\|_\infty + \sigma \|I - \phi \mathbf{1}^\top\|_\infty
   \frac{1 - \rho^t}{1 - \rho}` (`norm_disagreementVec_le_geom_sum`), uniform tracking bound
   `\|e(t)\|_\infty \le c_P` (`dynamic_tracking_uniform_bound`, `rewardEstimate_tracking_bound`,
   `pullEstimate_tracking_bound`), and exponential decay `\|e(t)\|_\infty \le \sigma \rho^{t - t_0}
   \|e(t_0)\|_\infty \to 0` when innovations vanish for `t \ge t_0`
   (`dynamic_tracking_exponential_decay`).
3. **Network empirical mean and local tracking error**:
   Algebraic ratio-perturbation bound `|\hat{s}/\hat{n} - \bar{s}/\bar{n}| \le 2 c_P / (\bar{n} -
   c_P)` (`abs_div_sub_div_le_two_mul_div_sub`), sharp repaired tracking error bound
   `|\hat{\mu}_i^k(t) - \mu_{\mathrm{emp}}^k(t)| \le 2 c_P / (\phi_i n^k(t) - c_P)` against the
   unweighted network empirical mean `\mu_{\mathrm{emp}}^k(t) = s^k(t) / n^k(t) =
   (\phi_i s^k(t)) / (\phi_i n^k(t))` (`consensus_tracking_error_repaired`), balanced-network
   specialization (`\phi_i = 1 / N`) where `\phi_i s^k(t) = \bar{s}^k(t)` and `\phi_i n^k(t) =
   \bar{n}^k(t)` (`consensus_tracking_error_balanced`), and a compiling counterexample on a
   3-agent strongly connected unbalanced network (`unbalancedThreeDigraph`,
   `counterexample_lemma2_unbalanced`) showing that on unbalanced networks `\hat{\mu}_i^k(t) \to
   1 / 2` while `\bar{\mu}^k(t) = \bar{s}^k(t) / \bar{n}^k(t) = 2 / 5 \ne 1 / 2`.

## Main declarations

* `Papers.arxiv_2603_22881.cumInput`, `Papers.arxiv_2603_22881.disagreementVec`,
  `Papers.arxiv_2603_22881.disagreementVec_succ`,
  `Papers.arxiv_2603_22881.sum_disagreementVec_zero_eq_zero`,
  `Papers.arxiv_2603_22881.disagreementVec_eq_pow_add_sum`
* `Papers.arxiv_2603_22881.exists_disagreement_contraction_of_isPrimitive`,
  `Papers.arxiv_2603_22881.trackingConstant`,
  `Papers.arxiv_2603_22881.norm_disagreementVec_le_geom_sum`,
  `Papers.arxiv_2603_22881.dynamic_tracking_uniform_bound`,
  `Papers.arxiv_2603_22881.dynamic_tracking_exponential_decay`,
  `Papers.arxiv_2603_22881.dynamic_tracking_of_isStronglyConnected`,
  `Papers.arxiv_2603_22881.rewardEstimate_tracking_bound`,
  `Papers.arxiv_2603_22881.pullEstimate_tracking_bound`
* `Papers.arxiv_2603_22881.weightedCumReward`, `Papers.arxiv_2603_22881.weightedPullCount`,
  `Papers.arxiv_2603_22881.weightedEmpiricalMean`,
  `Papers.arxiv_2603_22881.perronScaledReward`, `Papers.arxiv_2603_22881.perronScaledPull`,
  `Papers.arxiv_2603_22881.networkEmpiricalMean`,
  `Papers.arxiv_2603_22881.consensus_tracking_error_repaired`,
  `Papers.arxiv_2603_22881.consensus_tracking_error_balanced`,
  `Papers.arxiv_2603_22881.consensus_tracking_error_of_isStronglyConnected`
* `Papers.arxiv_2603_22881.unbalancedThreeDigraph`,
  `Papers.arxiv_2603_22881.counterexample_lemma2_unbalanced`,
  `Papers.arxiv_2603_22881.disproof_lemma2_tracking_error`

## Source correspondence

* Section 4.1 (`main.tex`, lines 464–509):
  `\label{lem:dynamic_tracking}`, `\label{eq:error_dynamics_corrected}` →
  `disagreementVec_succ`, `sum_disagreementVec_zero_eq_zero`, `disagreementVec_eq_pow_add_sum`,
  `exists_disagreement_contraction_of_isPrimitive`, `norm_disagreementVec_le_geom_sum`,
  `trackingConstant`, `dynamic_tracking_uniform_bound`, `dynamic_tracking_exponential_decay`,
  `dynamic_tracking_of_isStronglyConnected`.
* Section 4.2 (lines 513–550):
  `\label{eq:weighted_true_vars}` → `weightedCumReward`, `weightedPullCount`,
  `weightedEmpiricalMean`, `perronScaledReward`, `perronScaledPull`, `networkEmpiricalMean`;
  `\label{lem:tracking_error}` → `consensus_tracking_error_repaired`,
  `consensus_tracking_error_balanced`, `consensus_tracking_error_of_isStronglyConnected`,
  `counterexample_lemma2_unbalanced`, `disproof_lemma2_tracking_error`.

## Formalization notes

In `arXiv:2603.22881v1`, Lemma 1 bounds the disagreement vector
`e(t) = \hat{s}(t) - \phi \mathbf{1}^\top s(t)` whose `i`-th entry is
`\hat{s}_i^k(t) - \phi_i \sum_{j \in \mathcal{V}} s_j^k(t)`. In Section 4.2, the proof invokes
Lemma 1 as if it
bounded `\hat{s}_i^k(t) - \sum_{j \in \mathcal{V}} \phi_j s_j^k(t)`. Because `P` is
column-stochastic (`P^t \to \phi \mathbf{1}^\top`), the ratio `\hat{s}_i^k(t) / \hat{n}_i^k(t)`
cancels `\phi_i` and tracks the unweighted network empirical mean
`\mu_{\mathrm{emp}}^k(t) = (\phi_i s^k(t)) / (\phi_i n^k(t)) = s^k(t) / n^k(t)` with denominator
`\phi_i n^k(t) - c_P` (`consensus_tracking_error_repaired`,
`consensus_tracking_error_of_isStronglyConnected`), coinciding with `\bar{\mu}^k(t)` and
`\bar{n}^k(t) - c_P` when `\phi_i = 1 / N` is uniform (`consensus_tracking_error_balanced`). On
an unbalanced strongly connected digraph where `\phi` is non-uniform,
`disproof_lemma2_tracking_error` refutes the literal bound of Lemma 2 directly on
`empiricalMeanEstimate` for every `c_P > 0` and every agent `i`. See
`Papers/arxiv_2603_22881/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2603_22881

open Filter Finset Function Matrix Relation
open scoped Matrix Topology Matrix.Norms.Operator

/-! ### 1. Disagreement Dynamics and Subspace Contraction (Section 4.1, Lemma 1) -/

section DynamicTracking

variable {V : Type*}

/-- Cumulative innovation vector `s(t) := \sum_{\tau = 0}^{t - 1} r(\tau)`. -/
def cumInput (r : ℕ → V → ℝ) (t : ℕ) : V → ℝ :=
  ∑ τ ∈ Finset.range t, r τ

@[simp, grind =]
theorem cumInput_zero (r : ℕ → V → ℝ) : cumInput r 0 = 0 := by
  simp [cumInput]

@[simp, grind =]
theorem cumInput_succ (r : ℕ → V → ℝ) (t : ℕ) :
    cumInput r (t + 1) = cumInput r t + r t := by
  simp [cumInput, Finset.sum_range_succ]

theorem cumInput_apply (r : ℕ → V → ℝ) (t : ℕ) (i : V) :
    cumInput r t i = ∑ τ ∈ Finset.range t, r τ i := by
  simp [cumInput]

variable [Fintype V]

/-- Running consensus disagreement vector `e(t) := \hat{s}(t) - \phi \mathbf{1}^\top s(t)`. -/
def disagreementVec (φ : V → ℝ) (x₀ : V → ℝ) (P : Matrix V V ℝ) (r : ℕ → V → ℝ)
    (t : ℕ) : V → ℝ :=
  runningConsensusFrom P x₀ r t - vecMulVec φ 1 *ᵥ cumInput r t

theorem disagreementVec_def (φ : V → ℝ) (x₀ : V → ℝ) (P : Matrix V V ℝ) (r : ℕ → V → ℝ)
    (t : ℕ) :
    disagreementVec φ x₀ P r t =
      runningConsensusFrom P x₀ r t - vecMulVec φ 1 *ᵥ cumInput r t := rfl

@[simp]
theorem disagreementVec_zero (φ : V → ℝ) (x₀ : V → ℝ) (P : Matrix V V ℝ) (r : ℕ → V → ℝ) :
    disagreementVec φ x₀ P r 0 = x₀ := by
  simp [disagreementVec]

private lemma vecMulVec_one_mulVec_apply (φ v : V → ℝ) (i : V) :
    (vecMulVec φ 1 *ᵥ v) i = φ i * ∑ j : V, v j := by
  simp [mulVec, dotProduct, vecMulVec_apply, ← Finset.mul_sum]

/-- Entrywise formula for the disagreement vector:
`e_i(t) = \hat{s}_i(t) - \phi_i \sum_{j \in \mathcal{V}} s_j(t)`. -/
theorem disagreementVec_apply (φ : V → ℝ) (x₀ : V → ℝ) (P : Matrix V V ℝ) (r : ℕ → V → ℝ)
    (t : ℕ) (i : V) :
    disagreementVec φ x₀ P r t i =
      runningConsensusFrom P x₀ r t i - φ i * ∑ j : V, cumInput r t j := by
  rw [disagreementVec_def, Pi.sub_apply, vecMulVec_one_mulVec_apply]

/-- Disagreement evolution equation (`\label{eq:error_dynamics_corrected}`, Eq. (19)):
when `P *ᵥ \phi = \phi`, `e(t + 1) = P *ᵥ e(t) + (1 - \phi \mathbf{1}^\top) *ᵥ r(t)`. -/
theorem disagreementVec_succ [DecidableEq V] {φ : V → ℝ} {P : Matrix V V ℝ}
    (hPφ : P *ᵥ φ = φ) (x₀ : V → ℝ) (r : ℕ → V → ℝ) (t : ℕ) :
    disagreementVec φ x₀ P r (t + 1) =
      P *ᵥ disagreementVec φ x₀ P r t + ((1 : Matrix V V ℝ) - vecMulVec φ 1) *ᵥ r t := by
  have hP_proj : P * vecMulVec φ (1 : V → ℝ) = vecMulVec φ (1 : V → ℝ) := by
    rw [mul_vecMulVec, hPφ]
  rw [disagreementVec_def, runningConsensusFrom_succ, cumInput_succ, mulVec_add,
    disagreementVec_def, mulVec_sub, sub_mulVec, one_mulVec, mulVec_mulVec, hP_proj]
  abel

/-- For any vector `v` and normalized `\phi` (`\sum_i \phi_i = 1`), `(I - \phi \mathbf{1}^\top) v`
lies in the zero-sum disagreement subspace `\{x \mid \mathbf{1}^\top x = 0\}`. -/
theorem sum_one_sub_vecMulVec_mulVec_eq_zero [DecidableEq V] {φ : V → ℝ}
    (hφ : ∑ i : V, φ i = 1) (v : V → ℝ) :
    ∑ i : V, (((1 : Matrix V V ℝ) - vecMulVec φ 1) *ᵥ v) i = 0 := by
  simp only [sub_mulVec, one_mulVec, Pi.sub_apply, Finset.sum_sub_distrib,
    vecMulVec_one_mulVec_apply, ← Finset.sum_mul, hφ, one_mul, sub_self]

/-- Coordinate sum invariance of `disagreementVec`: when `P` is column-stochastic and
`\sum_i \phi_i = 1`, `\mathbf{1}^\top e(t) = \mathbf{1}^\top x_0` for all `t \ge 0`. -/
theorem sum_disagreementVec_eq [DecidableEq V] {φ : V → ℝ} {P : Matrix V V ℝ}
    (hP : P ∈ colStochastic ℝ V) (hφ : ∑ i : V, φ i = 1) (x₀ : V → ℝ) (r : ℕ → V → ℝ) (t : ℕ) :
    ∑ i : V, disagreementVec φ x₀ P r t i = ∑ i : V, x₀ i := by
  simp only [disagreementVec_apply, Finset.sum_sub_distrib, ← Finset.sum_mul, hφ, one_mul,
    sum_runningConsensusFrom_eq hP, cumInput_apply]
  rw [Finset.sum_comm (s := Finset.univ)]
  ring

/-- When `\hat{s}(0) = 0`, the disagreement vector `e(t)` lies in the disagreement subspace
`\{x \in \mathbb{R}^V \mid \mathbf{1}^\top x = 0\}` for all `t \ge 0`. -/
theorem sum_disagreementVec_zero_eq_zero [DecidableEq V] {φ : V → ℝ} {P : Matrix V V ℝ}
    (hP : P ∈ colStochastic ℝ V) (hφ : ∑ i : V, φ i = 1) (r : ℕ → V → ℝ) (t : ℕ) :
    ∑ i : V, disagreementVec φ 0 P r t i = 0 := by
  simpa using sum_disagreementVec_eq hP hφ 0 r t

/-- Iterated closed-form expansion of the disagreement vector (`\label{lem:dynamic_tracking}`,
Eq. (20)):
`e(t) = P^t *ᵥ e(0) + \sum_{\tau = 0}^{t - 1} P^{t - 1 - \tau} *ᵥ (I - \phi \mathbf{1}^\top) *ᵥ
r(\tau)`. -/
theorem disagreementVec_eq_pow_add_sum [DecidableEq V] {φ : V → ℝ} {P : Matrix V V ℝ}
    (hPφ : P *ᵥ φ = φ) (x₀ : V → ℝ) (r : ℕ → V → ℝ) (t : ℕ) :
    disagreementVec φ x₀ P r t =
      (P ^ t) *ᵥ disagreementVec φ x₀ P r 0 +
        ∑ τ ∈ Finset.range t,
          (P ^ (t - 1 - τ)) *ᵥ (((1 : Matrix V V ℝ) - vecMulVec φ 1) *ᵥ r τ) := by
  have heq : disagreementVec φ x₀ P r t =
      runningConsensusFrom P x₀ (fun τ ↦ ((1 : Matrix V V ℝ) - vecMulVec φ 1) *ᵥ r τ) t := by
    induction t with
    | zero => simp
    | succ t ih => rw [disagreementVec_succ hPφ, ih, runningConsensusFrom_succ]
  rw [heq, disagreementVec_zero, runningConsensusFrom_eq_pow_add_sum]

/-- On the disagreement subspace `\{x \in \mathbb{R}^V \mid \sum_i x_i = 0\}`, the rank-one Perron
projection `\phi \mathbf{1}^\top` acts as zero. -/
theorem vecMulVec_one_mulVec_eq_zero_of_sum_eq_zero (φ : V → ℝ) {x : V → ℝ}
    (hx : ∑ i : V, x i = 0) : vecMulVec φ 1 *ᵥ x = 0 := by
  ext i
  rw [vecMulVec_one_mulVec_apply, hx, mul_zero, Pi.zero_apply]

/-- Exponential contraction of a primitive column-stochastic matrix `P` on the disagreement
subspace `\{x \in \mathbb{R}^V \mid \mathbf{1}^\top x = 0\}` (Section 4.1, line 480):
there exist `\sigma > 0` and `\rho \in (0, 1)` such that
`\|P^t - \phi \mathbf{1}^\top\|_\infty \le \sigma \rho^t` for all `t \in \mathbb{N}`, and for every
`x` with `\sum_i x_i = 0`, `\|P^t *ᵥ x\|_\infty \le \sigma \rho^t \|x\|_\infty`. -/
theorem exists_disagreement_contraction_of_isPrimitive [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} (hP : P ∈ colStochastic ℝ V) (hprim : P.IsPrimitive) :
    ∃ σ > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      (∀ t : ℕ, ‖P ^ t - vecMulVec (perronVec hP hprim.isIrreducible) 1‖ ≤ σ * ρ ^ t) ∧
      ∀ t : ℕ, ∀ x : V → ℝ, ∑ i : V, x i = 0 → ‖(P ^ t) *ᵥ x‖ ≤ σ * ρ ^ t * ‖x‖ := by
  set φ := perronVec hP hprim.isIrreducible
  have h1 : Pᵀ *ᵥ (1 : V → ℝ) = (1 : ℝ) • (1 : V → ℝ) := by
    rw [mulVec_transpose, one_smul]
    exact one_vecMul_of_mem_colStochastic hP
  have hφ : P *ᵥ φ = (1 : ℝ) • φ := by rw [one_smul, mulVec_perronVec]
  obtain ⟨ρ, hρ, C, hC, hexp, _⟩ :=
    hprim.exists_norm_pow_sub_vecMulVec_le zero_lt_one (perronVec_pos hP hprim.isIrreducible)
      hφ h1 (one_dotProduct_perronVec hP hprim.isIrreducible)
  let σ : ℝ := max C ‖(1 : Matrix V V ℝ) - vecMulVec φ 1‖
  have hσ_pos : 0 < σ := lt_of_lt_of_le hC (le_max_left _ _)
  have hmat : ∀ t : ℕ, ‖P ^ t - vecMulVec φ 1‖ ≤ σ * ρ ^ t := by
    intro t
    cases t with
    | zero =>
      rw [pow_zero, pow_zero, mul_one]
      exact le_max_right _ _
    | succ t =>
      have ht := (hexp (t + 1) (Nat.succ_pos t)).1
      simp only [inv_one, one_smul] at ht
      exact ht.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hρ.1.le _))
  refine ⟨σ, hσ_pos, ρ, hρ, hmat, fun t x hx ↦ ?_⟩
  have hzero : vecMulVec φ 1 *ᵥ x = 0 := vecMulVec_one_mulVec_eq_zero_of_sum_eq_zero φ hx
  have hsub : (P ^ t) *ᵥ x = (P ^ t - vecMulVec φ 1) *ᵥ x := by
    rw [sub_mulVec, hzero, sub_zero]
  rw [hsub]
  exact (linfty_opNorm_mulVec (P ^ t - vecMulVec φ 1) x).trans
    (mul_le_mul_of_nonneg_right (hmat t) (norm_nonneg x))

/-- Explicit uniform tracking constant (`\label{lem:dynamic_tracking}`, Eq. (23), line 502):
`c_P := \sigma \|e(0)\|_\infty + \frac{\sigma \|I - \phi \mathbf{1}^\top\|_\infty}{1 - \rho}`. -/
noncomputable def trackingConstant [DecidableEq V] (φ : V → ℝ) (e₀ : V → ℝ) (σ ρ : ℝ) : ℝ :=
  σ * ‖e₀‖ + σ * ‖(1 : Matrix V V ℝ) - vecMulVec φ 1‖ / (1 - ρ)

theorem trackingConstant_def [DecidableEq V] (φ : V → ℝ) (e₀ : V → ℝ) (σ ρ : ℝ) :
    trackingConstant φ e₀ σ ρ =
      σ * ‖e₀‖ + σ * ‖(1 : Matrix V V ℝ) - vecMulVec φ 1‖ / (1 - ρ) := rfl

/-- Geometric-series disagreement bound (`\label{lem:dynamic_tracking}`, Eq. (22), lines 495–499):
when `0 \le r_i(\tau) \le 1` and `e(0)` lies in the disagreement subspace,
`\|e(t)\|_\infty \le \sigma \rho^t \|e(0)\|_\infty + \sigma \|I - \phi \mathbf{1}^\top\|_\infty
\frac{1 - \rho^t}{1 - \rho}`. -/
theorem norm_disagreementVec_le_geom_sum [DecidableEq V] {φ : V → ℝ} {P : Matrix V V ℝ}
    (hPφ : P *ᵥ φ = φ) (hφ : ∑ i : V, φ i = 1) {σ ρ : ℝ} (hσ : 0 < σ)
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hcontr : ∀ t : ℕ, ∀ x : V → ℝ, ∑ i : V, x i = 0 → ‖(P ^ t) *ᵥ x‖ ≤ σ * ρ ^ t * ‖x‖)
    {x₀ : V → ℝ} (hx₀ : ∑ i : V, x₀ i = 0) {r : ℕ → V → ℝ}
    (hr : ∀ τ i, 0 ≤ r τ i ∧ r τ i ≤ 1) (t : ℕ) :
    ‖disagreementVec φ x₀ P r t‖ ≤
      σ * ρ ^ t * ‖disagreementVec φ x₀ P r 0‖ +
        σ * ‖(1 : Matrix V V ℝ) - vecMulVec φ 1‖ * ((1 - ρ ^ t) / (1 - ρ)) := by
  set M : Matrix V V ℝ := (1 : Matrix V V ℝ) - vecMulVec φ 1
  have hr_norm : ∀ τ : ℕ, ‖r τ‖ ≤ 1 := fun τ ↦
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hr τ i).1]
      exact (hr τ i).2
  have hMr_norm : ∀ τ : ℕ, ‖M *ᵥ r τ‖ ≤ ‖M‖ := fun τ ↦ by
    calc ‖M *ᵥ r τ‖ ≤ ‖M‖ * ‖r τ‖ := linfty_opNorm_mulVec M (r τ)
      _ ≤ ‖M‖ * 1 := mul_le_mul_of_nonneg_left (hr_norm τ) (norm_nonneg M)
      _ = ‖M‖ := mul_one _
  have hterm : ∀ τ ∈ Finset.range t,
      ‖(P ^ (t - 1 - τ)) *ᵥ (M *ᵥ r τ)‖ ≤ σ * ‖M‖ * ρ ^ (t - 1 - τ) := by
    intro τ _
    have hsum0 : ∑ i : V, (M *ᵥ r τ) i = 0 := sum_one_sub_vecMulVec_mulVec_eq_zero hφ (r τ)
    calc ‖(P ^ (t - 1 - τ)) *ᵥ (M *ᵥ r τ)‖
        ≤ σ * ρ ^ (t - 1 - τ) * ‖M *ᵥ r τ‖ := hcontr (t - 1 - τ) (M *ᵥ r τ) hsum0
      _ ≤ σ * ρ ^ (t - 1 - τ) * ‖M‖ :=
        mul_le_mul_of_nonneg_left (hMr_norm τ) (mul_nonneg hσ.le (pow_nonneg hρ.1.le _))
      _ = σ * ‖M‖ * ρ ^ (t - 1 - τ) := by ring
  have hreindex : ∑ τ ∈ Finset.range t, ρ ^ (t - 1 - τ) = (1 - ρ ^ t) / (1 - ρ) := by
    have hrev : ∑ τ ∈ Finset.range t, ρ ^ (t - 1 - τ) = ∑ τ ∈ Finset.range t, ρ ^ τ :=
      Finset.sum_range_reflect (fun k ↦ ρ ^ k) t
    rw [hrev, geom_sum_eq hρ.2.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
  rw [disagreementVec_eq_pow_add_sum hPφ]
  have he0 : ‖(P ^ t) *ᵥ disagreementVec φ x₀ P r 0‖ ≤
      σ * ρ ^ t * ‖disagreementVec φ x₀ P r 0‖ := by
    rw [disagreementVec_zero]
    exact hcontr t x₀ hx₀
  calc ‖(P ^ t) *ᵥ disagreementVec φ x₀ P r 0 +
        ∑ τ ∈ Finset.range t, (P ^ (t - 1 - τ)) *ᵥ (M *ᵥ r τ)‖
      ≤ ‖(P ^ t) *ᵥ disagreementVec φ x₀ P r 0‖ +
          ‖∑ τ ∈ Finset.range t, (P ^ (t - 1 - τ)) *ᵥ (M *ᵥ r τ)‖ := norm_add_le _ _
    _ ≤ σ * ρ ^ t * ‖disagreementVec φ x₀ P r 0‖ +
          ∑ τ ∈ Finset.range t, ‖(P ^ (t - 1 - τ)) *ᵥ (M *ᵥ r τ)‖ :=
        add_le_add he0 (norm_sum_le _ _)
    _ ≤ σ * ρ ^ t * ‖disagreementVec φ x₀ P r 0‖ +
          ∑ τ ∈ Finset.range t, (σ * ‖M‖ * ρ ^ (t - 1 - τ)) :=
        add_le_add le_rfl (Finset.sum_le_sum hterm)
    _ = σ * ρ ^ t * ‖disagreementVec φ x₀ P r 0‖ +
          σ * ‖M‖ * ((1 - ρ ^ t) / (1 - ρ)) := by
        rw [← Finset.mul_sum, hreindex]

/-- **Lemma 1 (Dynamic tracking of running ratio consensus — uniform bound)**:
Under the contraction hypothesis of a primitive column-stochastic matrix `P` and bounded inputs
`0 \le r_i(\tau) \le 1`, the disagreement `e(t)` satisfies `\|e(t)\|_\infty \le c_P` (and
entrywise `|e_i(t)| \le c_P`) for all `t \ge 0`. -/
theorem dynamic_tracking_uniform_bound [DecidableEq V] {φ : V → ℝ} {P : Matrix V V ℝ}
    (hPφ : P *ᵥ φ = φ) (hφ : ∑ i : V, φ i = 1) {σ ρ : ℝ} (hσ : 0 < σ)
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hcontr : ∀ t : ℕ, ∀ x : V → ℝ, ∑ i : V, x i = 0 → ‖(P ^ t) *ᵥ x‖ ≤ σ * ρ ^ t * ‖x‖)
    {x₀ : V → ℝ} (hx₀ : ∑ i : V, x₀ i = 0) {r : ℕ → V → ℝ}
    (hr : ∀ τ i, 0 ≤ r τ i ∧ r τ i ≤ 1) (t : ℕ) :
    ‖disagreementVec φ x₀ P r t‖ ≤ trackingConstant φ (disagreementVec φ x₀ P r 0) σ ρ ∧
      ∀ i : V, |disagreementVec φ x₀ P r t i| ≤
        trackingConstant φ (disagreementVec φ x₀ P r 0) σ ρ := by
  have hgeom := norm_disagreementVec_le_geom_sum hPφ hφ hσ hρ hcontr hx₀ hr t
  have hpow_le : ρ ^ t ≤ 1 := pow_le_one₀ hρ.1.le hρ.2.le
  have hpow_nn : 0 ≤ ρ ^ t := pow_nonneg hρ.1.le t
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hterm1 : σ * ρ ^ t * ‖disagreementVec φ x₀ P r 0‖ ≤
      σ * ‖disagreementVec φ x₀ P r 0‖ := by
    calc σ * ρ ^ t * ‖disagreementVec φ x₀ P r 0‖
        ≤ σ * 1 * ‖disagreementVec φ x₀ P r 0‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hσ.le) (norm_nonneg _)
      _ = σ * ‖disagreementVec φ x₀ P r 0‖ := by ring
  have hterm2 : σ * ‖(1 : Matrix V V ℝ) - vecMulVec φ 1‖ * ((1 - ρ ^ t) / (1 - ρ)) ≤
      σ * ‖(1 : Matrix V V ℝ) - vecMulVec φ 1‖ / (1 - ρ) := by
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ h1ρ.le
    calc σ * ‖(1 : Matrix V V ℝ) - vecMulVec φ 1‖ * (1 - ρ ^ t)
        ≤ σ * ‖(1 : Matrix V V ℝ) - vecMulVec φ 1‖ * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hσ.le (norm_nonneg _))
      _ = σ * ‖(1 : Matrix V V ℝ) - vecMulVec φ 1‖ := mul_one _
  have hnorm : ‖disagreementVec φ x₀ P r t‖ ≤
      trackingConstant φ (disagreementVec φ x₀ P r 0) σ ρ := by
    rw [trackingConstant_def]
    exact hgeom.trans (add_le_add hterm1 hterm2)
  refine ⟨hnorm, fun i ↦ ?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (disagreementVec φ x₀ P r t) i).trans hnorm

/-- **Lemma 1 (Dynamic tracking of running ratio consensus — exponential decay in the absence of
innovations)**:
If `r(t) = 0` for all `t \ge t_0`, then for all `t \ge t_0`,
`e(t) = P^{t - t_0} *ᵥ e(t_0)`, `\|e(t)\|_\infty \le \sigma \rho^{t - t_0} \|e(t_0)\|_\infty`,
and `e(t) \to 0` as `t \to \infty`. -/
theorem dynamic_tracking_exponential_decay [DecidableEq V] {φ : V → ℝ} {P : Matrix V V ℝ}
    (hP : P ∈ colStochastic ℝ V) (hPφ : P *ᵥ φ = φ) (hφ : ∑ i : V, φ i = 1)
    {σ ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hcontr : ∀ t : ℕ, ∀ x : V → ℝ, ∑ i : V, x i = 0 → ‖(P ^ t) *ᵥ x‖ ≤ σ * ρ ^ t * ‖x‖)
    {x₀ : V → ℝ} (hx₀ : ∑ i : V, x₀ i = 0) {r : ℕ → V → ℝ} {t₀ : ℕ}
    (hr₀ : ∀ t ≥ t₀, r t = 0) :
    (∀ t ≥ t₀,
      disagreementVec φ x₀ P r t = (P ^ (t - t₀)) *ᵥ disagreementVec φ x₀ P r t₀ ∧
      ‖disagreementVec φ x₀ P r t‖ ≤ σ * ρ ^ (t - t₀) * ‖disagreementVec φ x₀ P r t₀‖) ∧
      Tendsto (fun t : ℕ ↦ disagreementVec φ x₀ P r t) atTop (𝓝 0) := by
  have hstep : ∀ k : ℕ,
      disagreementVec φ x₀ P r (t₀ + k) = (P ^ k) *ᵥ disagreementVec φ x₀ P r t₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, disagreementVec_succ hPφ, ih, hr₀ (t₀ + k) (Nat.le_add_right t₀ k),
        mulVec_zero, add_zero, mulVec_mulVec, ← pow_succ']
  have hsum_t₀ : ∑ i : V, disagreementVec φ x₀ P r t₀ i = 0 := by
    rw [sum_disagreementVec_eq hP hφ, hx₀]
  have hbound : ∀ t ≥ t₀,
      disagreementVec φ x₀ P r t = (P ^ (t - t₀)) *ᵥ disagreementVec φ x₀ P r t₀ ∧
      ‖disagreementVec φ x₀ P r t‖ ≤ σ * ρ ^ (t - t₀) * ‖disagreementVec φ x₀ P r t₀‖ := by
    intro t ht
    have heq : disagreementVec φ x₀ P r t = (P ^ (t - t₀)) *ᵥ disagreementVec φ x₀ P r t₀ := by
      have h1 := hstep (t - t₀)
      rwa [Nat.add_sub_of_le ht] at h1
    refine ⟨heq, ?_⟩
    rw [heq]
    exact hcontr (t - t₀) (disagreementVec φ x₀ P r t₀) hsum_t₀
  refine ⟨hbound, ?_⟩
  have hlim0 : Tendsto (fun k : ℕ ↦ σ * ρ ^ k * ‖disagreementVec φ x₀ P r t₀‖) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2
    simpa using (hpow.const_mul σ).mul_const ‖disagreementVec φ x₀ P r t₀‖
  have hshift : Tendsto (fun t : ℕ ↦ σ * ρ ^ (t - t₀) * ‖disagreementVec φ x₀ P r t₀‖)
      atTop (𝓝 0) := hlim0.comp (tendsto_sub_atTop_nat t₀)
  exact squeeze_zero_norm'
    (by
      filter_upwards [eventually_ge_atTop t₀] with t ht
      exact (hbound t ht).2)
    hshift

/-- When `|V| \ge 2`, `\phi_i > 0` for all `i`, `\sigma > 0`, and `\rho \in (0, 1)`, the
zero-initialized tracking constant `c_P = \sigma \|I - \phi \mathbf{1}^\top\|_\infty / (1 - \rho)`
is strictly positive. -/
theorem trackingConstant_pos_of_nontrivial [DecidableEq V] [Nontrivial V] {φ : V → ℝ}
    (hφ_pos : ∀ i : V, 0 < φ i) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < trackingConstant φ 0 σ ρ := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne V
  have hM_pos : 0 < ‖(1 : Matrix V V ℝ) - vecMulVec φ 1‖ := by
    have hnorm_pos : 0 < ‖((1 : Matrix V V ℝ) - vecMulVec φ 1) *ᵥ Pi.single j (1 : ℝ)‖ := by
      have hi : (((1 : Matrix V V ℝ) - vecMulVec φ 1) *ᵥ Pi.single j (1 : ℝ)) i = -φ i := by
        rw [sub_mulVec, one_mulVec, Pi.sub_apply, vecMulVec_one_mulVec_apply,
          Pi.single_eq_of_ne hij]
        simp
      have hle := norm_le_pi_norm
        (((1 : Matrix V V ℝ) - vecMulVec φ 1) *ᵥ Pi.single j (1 : ℝ)) i
      rw [hi, Real.norm_eq_abs, abs_neg, abs_of_pos (hφ_pos i)] at hle
      exact lt_of_lt_of_le (hφ_pos i) hle
    have h1 : ‖(Pi.single j (1 : ℝ) : V → ℝ)‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ by
        by_cases hk : k = j
        · subst hk; simp
        · simp [Pi.single_eq_of_ne hk]
    have hmul := linfty_opNorm_mulVec ((1 : Matrix V V ℝ) - vecMulVec φ 1) (Pi.single j (1 : ℝ))
    have hle1 : ‖(1 : Matrix V V ℝ) - vecMulVec φ 1‖ * ‖(Pi.single j (1 : ℝ) : V → ℝ)‖ ≤
        ‖(1 : Matrix V V ℝ) - vecMulVec φ 1‖ := by
      calc ‖(1 : Matrix V V ℝ) - vecMulVec φ 1‖ * ‖(Pi.single j (1 : ℝ) : V → ℝ)‖
          ≤ ‖(1 : Matrix V V ℝ) - vecMulVec φ 1‖ * 1 :=
            mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = ‖(1 : Matrix V V ℝ) - vecMulVec φ 1‖ := mul_one _
    exact lt_of_lt_of_le hnorm_pos (hmul.trans hle1)
  rw [trackingConstant_def, norm_zero, mul_zero, zero_add]
  exact div_pos (mul_pos hσ hM_pos) (sub_pos.mpr hρ.2)

/-- **Lemma 1 (Dynamic tracking of running ratio consensus — direct Assumption 3 statement,
`main.tex:468-508`)**:
For any strongly connected communication digraph `G` on `N \ge 2` agents with out-degree
column-stochastic weight matrix `P = outDegreeWeightMatrix G` and Perron eigenvector `\phi`,
there exist constants `c_P > 0`, `\sigma > 0`, and `\rho \in (0, 1)` depending only on `G` such
that for every `[0, 1]`-bounded innovation sequence `r` (with `\hat{s}(0) = 0`),
1. `\|e(t)\|_\infty \le c_P` for all `t \ge 0`, and
2. if `r(t) = 0` for all `t \ge t_0`, then `\|e(t)\|_\infty \le \sigma \rho^{t - t_0}
   \|e(t_0)\|_\infty` for all `t \ge t_0` and `e(t) \to 0` as `t \to \infty`. -/
theorem dynamic_tracking_of_isStronglyConnected [DecidableEq V] [Nontrivial V]
    (G : Digraph V) (hG : G.IsStronglyConnected) :
    let P := outDegreeWeightMatrix G
    let hP := outDegreeWeightMatrix_mem_colStochastic G
    let hprim := isPrimitive_outDegreeWeightMatrix hG
    let φ := perronVec hP hprim.isIrreducible
    ∃ c_P > 0, ∃ σ > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      (∀ (r : ℕ → V → ℝ), (∀ τ i, 0 ≤ r τ i ∧ r τ i ≤ 1) → ∀ t : ℕ,
        ‖disagreementVec φ 0 P r t‖ ≤ c_P) ∧
      (∀ (r : ℕ → V → ℝ) (t₀ : ℕ), (∀ t ≥ t₀, r t = 0) →
        (∀ t ≥ t₀, ‖disagreementVec φ 0 P r t‖ ≤
          σ * ρ ^ (t - t₀) * ‖disagreementVec φ 0 P r t₀‖) ∧
        Tendsto (fun t : ℕ ↦ disagreementVec φ 0 P r t) atTop (𝓝 0)) := by
  intro P hP hprim φ
  obtain ⟨σ, hσ, ρ, hρ, _, hcontr⟩ := exists_disagreement_contraction_of_isPrimitive hP hprim
  have hc_pos : 0 < trackingConstant φ 0 σ ρ :=
    trackingConstant_pos_of_nontrivial (perronVec_pos hP hprim.isIrreducible) hσ hρ
  refine ⟨trackingConstant φ 0 σ ρ, hc_pos, σ, hσ, ρ, hρ, ?_, ?_⟩
  · intro r hr t
    have h1 := (dynamic_tracking_uniform_bound (mulVec_perronVec hP hprim.isIrreducible)
      (sum_perronVec hP hprim.isIrreducible) hσ hρ hcontr (x₀ := 0) (by simp) hr t).1
    simpa [disagreementVec_zero] using h1
  · intro r t₀ hr₀
    have h2 := dynamic_tracking_exponential_decay hP (mulVec_perronVec hP hprim.isIrreducible)
      (sum_perronVec hP hprim.isIrreducible) hρ hcontr (x₀ := 0) (by simp) hr₀
    exact ⟨fun t ht ↦ (h2.1 t ht).2, h2.2⟩

end DynamicTracking

/-! ### 2. Network Empirical Mean and Local Tracking Error (Section 4.2, Lemma 2) -/

section TrackingError

variable {V K : Type*} [Fintype V]

/-- Perron-weighted cumulative reward `\bar{s}^k(t) := \sum_{i \in \mathcal{V}} \phi_i s_i^k(t)`. -/
noncomputable def weightedCumReward (φ : V → ℝ) (a : ℕ → V → K) (r : ℕ → V → ℝ)
    (k : K) (t : ℕ) : ℝ :=
  ∑ i : V, φ i * localCumReward a r t i k

theorem weightedCumReward_def (φ : V → ℝ) (a : ℕ → V → K) (r : ℕ → V → ℝ) (k : K) (t : ℕ) :
    weightedCumReward φ a r k t = ∑ i : V, φ i * localCumReward a r t i k := rfl

/-- Perron-weighted pull count `\bar{n}^k(t) := \sum_{i \in \mathcal{V}} \phi_i n_i^k(t)`. -/
noncomputable def weightedPullCount (φ : V → ℝ) (a : ℕ → V → K) (k : K) (t : ℕ) : ℝ :=
  ∑ i : V, φ i * localPullCount a t i k

theorem weightedPullCount_def (φ : V → ℝ) (a : ℕ → V → K) (k : K) (t : ℕ) :
    weightedPullCount φ a k t = ∑ i : V, φ i * localPullCount a t i k := rfl

/-- Perron-weighted network empirical mean `\bar{\mu}^k(t) := \bar{s}^k(t) / \bar{n}^k(t)`. -/
noncomputable def weightedEmpiricalMean (φ : V → ℝ) (a : ℕ → V → K) (r : ℕ → V → ℝ)
    (k : K) (t : ℕ) : ℝ :=
  weightedCumReward φ a r k t / weightedPullCount φ a k t

theorem weightedEmpiricalMean_def (φ : V → ℝ) (a : ℕ → V → K) (r : ℕ → V → ℝ) (k : K) (t : ℕ) :
    weightedEmpiricalMean φ a r k t =
      weightedCumReward φ a r k t / weightedPullCount φ a k t := rfl

/-- Local Perron-projected cumulative reward target `\tilde{s}_i^k(t) := (\phi \mathbf{1}^\top
s^k(t))_i = \phi_i \sum_{j \in \mathcal{V}} s_j^k(t)` tracked by `\hat{s}_i^k(t)` in Lemma 1. -/
noncomputable def perronScaledReward (φ : V → ℝ) (a : ℕ → V → K) (r : ℕ → V → ℝ)
    (k : K) (t : ℕ) (i : V) : ℝ :=
  φ i * networkCumReward a r t k

theorem perronScaledReward_def (φ : V → ℝ) (a : ℕ → V → K) (r : ℕ → V → ℝ)
    (k : K) (t : ℕ) (i : V) :
    perronScaledReward φ a r k t i = φ i * networkCumReward a r t k := rfl

/-- Local Perron-projected pull-count target `\tilde{n}_i^k(t) := (\phi \mathbf{1}^\top n^k(t))_i
= \phi_i \sum_{j \in \mathcal{V}} n_j^k(t)` tracked by `\hat{n}_i^k(t)` in Lemma 1. -/
noncomputable def perronScaledPull (φ : V → ℝ) (a : ℕ → V → K) (k : K) (t : ℕ) (i : V) : ℝ :=
  φ i * networkPullCount a t k

theorem perronScaledPull_def (φ : V → ℝ) (a : ℕ → V → K) (k : K) (t : ℕ) (i : V) :
    perronScaledPull φ a k t i = φ i * networkPullCount a t k := rfl

/-- Unweighted network-wide empirical mean `\mu_{\mathrm{emp}}^k(t) := s^k(t) / n^k(t) =
\tilde{s}_i^k(t) / \tilde{n}_i^k(t)`. -/
noncomputable def networkEmpiricalMean (a : ℕ → V → K) (r : ℕ → V → ℝ) (k : K) (t : ℕ) : ℝ :=
  networkCumReward a r t k / networkPullCount a t k

theorem networkEmpiricalMean_def (a : ℕ → V → K) (r : ℕ → V → ℝ) (k : K) (t : ℕ) :
    networkEmpiricalMean a r k t = networkCumReward a r t k / networkPullCount a t k := rfl

/-- Because `\phi_i > 0` cancels between numerator and denominator, the ratio of the Perron-scaled
network totals `\tilde{s}_i^k(t) / \tilde{n}_i^k(t)` equals the unweighted network empirical mean
`\mu_{\mathrm{emp}}^k(t) = s^k(t) / n^k(t)`. -/
theorem perronScaledReward_div_perronScaledPull {φ : V → ℝ} {i : V} (hφi : φ i ≠ 0)
    (a : ℕ → V → K) (r : ℕ → V → ℝ) (k : K) (t : ℕ) :
    perronScaledReward φ a r k t i / perronScaledPull φ a k t i =
      networkEmpiricalMean a r k t :=
  mul_div_mul_left (networkCumReward a r t k) (networkPullCount a t k) hφi

/-- On a balanced network (`\phi_i = 1 / N` for all `i \in \mathcal{V}`), the Perron-scaled totals
`\tilde{s}_i^k(t)` and `\tilde{n}_i^k(t)` coincide with `\bar{s}^k(t)` and `\bar{n}^k(t)`, and
`\mu_{\mathrm{emp}}^k(t) = \bar{\mu}^k(t)`. -/
theorem perronScaled_eq_weighted_of_uniform [Nonempty V] {φ : V → ℝ}
    (hφ_unif : ∀ j : V, φ j = (Fintype.card V : ℝ)⁻¹) (a : ℕ → V → K) (r : ℕ → V → ℝ)
    (k : K) (t : ℕ) (i : V) :
    perronScaledReward φ a r k t i = weightedCumReward φ a r k t ∧
      perronScaledPull φ a k t i = weightedPullCount φ a k t ∧
      networkEmpiricalMean a r k t = weightedEmpiricalMean φ a r k t := by
  have hN : (Fintype.card V : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hs : perronScaledReward φ a r k t i = weightedCumReward φ a r k t := by
    simp only [perronScaledReward_def, weightedCumReward_def, networkCumReward_def, hφ_unif,
      Finset.mul_sum]
  have hn : perronScaledPull φ a k t i = weightedPullCount φ a k t := by
    simp only [perronScaledPull_def, weightedPullCount_def, networkPullCount_def, hφ_unif,
      Finset.mul_sum]
  refine ⟨hs, hn, ?_⟩
  rw [weightedEmpiricalMean_def, ← hs, ← hn,
    perronScaledReward_div_perronScaledPull (by rw [hφ_unif i]; exact hN)]

/-- Specialization of Lemma 1 to the cumulative reward estimate
`\hat{s}_i^k(t)` and Perron-scaled target `\tilde{s}_i^k(t) = \phi_i s^k(t)`. -/
theorem rewardEstimate_tracking_bound [DecidableEq V] {φ : V → ℝ} {P : Matrix V V ℝ}
    (hPφ : P *ᵥ φ = φ) (hφ : ∑ i : V, φ i = 1) {σ ρ : ℝ} (hσ : 0 < σ)
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hcontr : ∀ t : ℕ, ∀ x : V → ℝ, ∑ i : V, x i = 0 → ‖(P ^ t) *ᵥ x‖ ≤ σ * ρ ^ t * ‖x‖)
    (a : ℕ → V → K) {r : ℕ → V → ℝ} (hr : ∀ τ i, 0 ≤ r τ i ∧ r τ i ≤ 1)
    (k : K) (t : ℕ) (i : V) :
    |rewardEstimate P a r k t i - perronScaledReward φ a r k t i| ≤
      trackingConstant φ 0 σ ρ := by
  have h1 := (dynamic_tracking_uniform_bound hPφ hφ hσ hρ hcontr (x₀ := 0) (by simp)
    (r := fun τ j ↦ pullIndicator a τ j k * r τ j)
    (fun τ j ↦ ⟨mul_nonneg (pullIndicator_nonneg a τ j k) (hr τ j).1,
      (mul_le_of_le_one_right (pullIndicator_nonneg a τ j k) (hr τ j).2).trans
        (pullIndicator_le_one a τ j k)⟩) t).2 i
  have heq : disagreementVec φ 0 P (fun τ j ↦ pullIndicator a τ j k * r τ j) t i =
      rewardEstimate P a r k t i - perronScaledReward φ a r k t i := by
    rw [disagreementVec_apply, rewardEstimate_def, runningConsensus_def, perronScaledReward_def,
      networkCumReward_def]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cumInput_apply, localCumReward_eq_sum]
  rwa [disagreementVec_zero, heq] at h1

/-- Specialization of Lemma 1 to the pull-count estimate
`\hat{n}_i^k(t)` and Perron-scaled target `\tilde{n}_i^k(t) = \phi_i n^k(t)`. -/
theorem pullEstimate_tracking_bound [DecidableEq V] {φ : V → ℝ} {P : Matrix V V ℝ}
    (hPφ : P *ᵥ φ = φ) (hφ : ∑ i : V, φ i = 1) {σ ρ : ℝ} (hσ : 0 < σ)
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hcontr : ∀ t : ℕ, ∀ x : V → ℝ, ∑ i : V, x i = 0 → ‖(P ^ t) *ᵥ x‖ ≤ σ * ρ ^ t * ‖x‖)
    (a : ℕ → V → K) (k : K) (t : ℕ) (i : V) :
    |pullEstimate P a k t i - perronScaledPull φ a k t i| ≤ trackingConstant φ 0 σ ρ := by
  have h1 := (dynamic_tracking_uniform_bound hPφ hφ hσ hρ hcontr (x₀ := 0) (by simp)
    (r := fun τ j ↦ pullIndicator a τ j k)
    (fun τ j ↦ ⟨pullIndicator_nonneg a τ j k, pullIndicator_le_one a τ j k⟩) t).2 i
  have heq : disagreementVec φ 0 P (fun τ j ↦ pullIndicator a τ j k) t i =
      pullEstimate P a k t i - perronScaledPull φ a k t i := by
    rw [disagreementVec_apply, pullEstimate_def, runningConsensus_def, perronScaledPull_def,
      networkPullCount_def]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cumInput_apply, localPullCount_eq_sum]
  rwa [disagreementVec_zero, heq] at h1

private lemma abs_div_sub_div_le_two_mul_div_sub {s_hat n_hat s_bar n_bar c_P : ℝ}
    (hs0 : 0 ≤ s_bar) (hsn : s_bar ≤ n_bar) (hds : |s_hat - s_bar| ≤ c_P)
    (hdn : |n_hat - n_bar| ≤ c_P) (hgt : c_P < n_bar) :
    |s_hat / n_hat - s_bar / n_bar| ≤ 2 * c_P / (n_bar - c_P) := by
  have hc_nn : 0 ≤ c_P := (abs_nonneg _).trans hds
  have hn_sub_pos : 0 < n_bar - c_P := sub_pos.mpr hgt
  have hn_bar_pos : 0 < n_bar := lt_of_le_of_lt hc_nn hgt
  have hn_hat_ge : n_bar - c_P ≤ n_hat := by
    have h := (abs_le.mp hdn).1
    linarith
  have hn_hat_pos : 0 < n_hat := lt_of_lt_of_le hn_sub_pos hn_hat_ge
  have hident : s_hat / n_hat - s_bar / n_bar =
      ((s_hat - s_bar) * n_bar - s_bar * (n_hat - n_bar)) / (n_bar * n_hat) := by
    field_simp [hn_hat_pos.ne', hn_bar_pos.ne']
    ring
  rw [hident, abs_div, abs_of_pos (mul_pos hn_bar_pos hn_hat_pos)]
  have hnum : |(s_hat - s_bar) * n_bar - s_bar * (n_hat - n_bar)| ≤ 2 * c_P * n_bar := by
    calc |(s_hat - s_bar) * n_bar - s_bar * (n_hat - n_bar)|
        ≤ |(s_hat - s_bar) * n_bar| + |s_bar * (n_hat - n_bar)| := abs_sub _ _
      _ = |s_hat - s_bar| * n_bar + s_bar * |n_hat - n_bar| := by
          rw [abs_mul, abs_mul, abs_of_pos hn_bar_pos, abs_of_nonneg hs0]
      _ ≤ c_P * n_bar + n_bar * c_P :=
          add_le_add (mul_le_mul_of_nonneg_right hds hn_bar_pos.le)
            (mul_le_mul hsn hdn (abs_nonneg _) hn_bar_pos.le)
      _ = 2 * c_P * n_bar := by ring
  calc |(s_hat - s_bar) * n_bar - s_bar * (n_hat - n_bar)| / (n_bar * n_hat)
      ≤ (2 * c_P * n_bar) / (n_bar * n_hat) :=
        div_le_div_of_nonneg_right hnum (mul_pos hn_bar_pos hn_hat_pos).le
    _ = 2 * c_P / n_hat := by
        rw [mul_comm n_bar n_hat]
        exact mul_div_mul_right (2 * c_P) n_hat hn_bar_pos.ne'
    _ ≤ 2 * c_P / (n_bar - c_P) :=
        div_le_div_of_nonneg_left (by linarith) hn_sub_pos hn_hat_ge

/-- **Lemma 2 Repaired (Consensus tracking error against the network empirical mean)**:
For any primitive column-stochastic matrix `P` with Perron vector `\phi`, bounded rewards
`0 \le r_i(\tau) \le 1`, and tracking constant `c_P = trackingConstant \phi 0 \sigma \rho`,
whenever `\tilde{n}_i^k(t) = \phi_i n^k(t) \ge c_P + 1` (so `\hat{n}_i^k(t) \ge 1` and
`\tilde{n}_i^k(t) > c_P`),
`|\hat{\mu}_i^k(t) - \mu_{\mathrm{emp}}^k(t)| \le \frac{2 c_P}{\phi_i n^k(t) - c_P}`. -/
theorem consensus_tracking_error_repaired [DecidableEq V] {φ : V → ℝ} (hφ_pos : ∀ i, 0 < φ i)
    {P : Matrix V V ℝ} (hPφ : P *ᵥ φ = φ) (hφ : ∑ i : V, φ i = 1) {σ ρ : ℝ} (hσ : 0 < σ)
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hcontr : ∀ t : ℕ, ∀ x : V → ℝ, ∑ i : V, x i = 0 → ‖(P ^ t) *ᵥ x‖ ≤ σ * ρ ^ t * ‖x‖)
    (a : ℕ → V → K) {r : ℕ → V → ℝ} (hr : ∀ τ i, 0 ≤ r τ i ∧ r τ i ≤ 1)
    (k : K) (t : ℕ) (i : V)
    (hn : trackingConstant φ 0 σ ρ + 1 ≤ perronScaledPull φ a k t i) :
    |empiricalMeanEstimate P a r k t i - networkEmpiricalMean a r k t| ≤
      2 * trackingConstant φ 0 σ ρ /
        (perronScaledPull φ a k t i - trackingConstant φ 0 σ ρ) := by
  set c_P := trackingConstant φ 0 σ ρ
  have hds := rewardEstimate_tracking_bound hPφ hφ hσ hρ hcontr a hr k t i
  have hdn := pullEstimate_tracking_bound hPφ hφ hσ hρ hcontr a k t i
  have hn_hat_ge1 : 1 ≤ pullEstimate P a k t i := by
    have h1 := (abs_le.mp hdn).1
    linarith
  rw [empiricalMeanEstimate_of_one_le hn_hat_ge1,
    ← perronScaledReward_div_perronScaledPull (hφ_pos i).ne' a r k t]
  have hs0 : 0 ≤ perronScaledReward φ a r k t i := by
    rw [perronScaledReward_def, networkCumReward_def]
    exact mul_nonneg (hφ_pos i).le (Finset.sum_nonneg fun j _ ↦
      (localCumReward_bounds a (fun τ _ ↦ hr τ j) k).1)
  have hsn : perronScaledReward φ a r k t i ≤ perronScaledPull φ a k t i := by
    rw [perronScaledReward_def, perronScaledPull_def]
    refine mul_le_mul_of_nonneg_left ?_ (hφ_pos i).le
    rw [networkCumReward_def, networkPullCount_def]
    exact Finset.sum_le_sum fun j _ ↦ (localCumReward_bounds a (fun τ _ ↦ hr τ j) k).2
  exact abs_div_sub_div_le_two_mul_div_sub hs0 hsn hds hdn (by linarith)

/-- **Balanced-Network Lemma 2 (`\label{lem:tracking_error}` for uniform Perron vector
`\phi_i = 1 / N`)**:
When `\phi_i = 1 / N` for all `i \in \mathcal{V}` and `\bar{n}^k(t) \ge c_P + 1`,
`|\hat{\mu}_i^k(t) - \bar{\mu}^k(t)| \le \frac{2 c_P}{\bar{n}^k(t) - c_P}`. -/
theorem consensus_tracking_error_balanced [DecidableEq V] [Nonempty V] {φ : V → ℝ}
    (hφ_unif : ∀ j : V, φ j = (Fintype.card V : ℝ)⁻¹)
    {P : Matrix V V ℝ} (hPφ : P *ᵥ φ = φ) (hφ : ∑ i : V, φ i = 1) {σ ρ : ℝ} (hσ : 0 < σ)
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hcontr : ∀ t : ℕ, ∀ x : V → ℝ, ∑ i : V, x i = 0 → ‖(P ^ t) *ᵥ x‖ ≤ σ * ρ ^ t * ‖x‖)
    (a : ℕ → V → K) {r : ℕ → V → ℝ} (hr : ∀ τ i, 0 ≤ r τ i ∧ r τ i ≤ 1)
    (k : K) (t : ℕ) (i : V)
    (hn : trackingConstant φ 0 σ ρ + 1 ≤ weightedPullCount φ a k t) :
    |empiricalMeanEstimate P a r k t i - weightedEmpiricalMean φ a r k t| ≤
      2 * trackingConstant φ 0 σ ρ /
        (weightedPullCount φ a k t - trackingConstant φ 0 σ ρ) := by
  have hφ_pos : ∀ j : V, 0 < φ j := fun j ↦ by
    rw [hφ_unif j]
    exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  obtain ⟨_, hpull, hmean⟩ := perronScaled_eq_weighted_of_uniform hφ_unif a r k t i
  rw [← hmean, ← hpull]
  exact consensus_tracking_error_repaired hφ_pos hPφ hφ hσ hρ hcontr a hr k t i (hpull.symm ▸ hn)

/-- **Lemma 2 Repaired — Direct Assumption 3 statement**:
For any strongly connected communication digraph `G` on `N \ge 2` agents with out-degree weight
matrix `P = outDegreeWeightMatrix G` and Perron eigenvector `\phi`, there exists a constant
`c_P > 0` depending only on `G` such that for every action schedule `a`, `[0, 1]`-bounded reward
sequence `r`, arm `k`, time `t`, and agent `i` satisfying `\phi_i n^k(t) \ge c_P + 1`,
`|\hat{\mu}_i^k(t) - \mu_{\mathrm{emp}}^k(t)| \le \frac{2 c_P}{\phi_i n^k(t) - c_P}`. -/
theorem consensus_tracking_error_of_isStronglyConnected [DecidableEq V] [Nontrivial V]
    (G : Digraph V) (hG : G.IsStronglyConnected) :
    let P := outDegreeWeightMatrix G
    let hP := outDegreeWeightMatrix_mem_colStochastic G
    let hprim := isPrimitive_outDegreeWeightMatrix hG
    let φ := perronVec hP hprim.isIrreducible
    ∃ c_P > 0, ∀ (a : ℕ → V → K) (r : ℕ → V → ℝ),
      (∀ τ j, 0 ≤ r τ j ∧ r τ j ≤ 1) →
      ∀ (k : K) (t : ℕ) (i : V),
        c_P + 1 ≤ perronScaledPull φ a k t i →
        |empiricalMeanEstimate P a r k t i - networkEmpiricalMean a r k t| ≤
          2 * c_P / (perronScaledPull φ a k t i - c_P) := by
  intro P hP hprim φ
  obtain ⟨σ, hσ, ρ, hρ, _, hcontr⟩ := exists_disagreement_contraction_of_isPrimitive hP hprim
  have hc_pos : 0 < trackingConstant φ 0 σ ρ :=
    trackingConstant_pos_of_nontrivial (perronVec_pos hP hprim.isIrreducible) hσ hρ
  refine ⟨trackingConstant φ 0 σ ρ, hc_pos, fun a r hr k t i hn ↦ ?_⟩
  exact consensus_tracking_error_repaired (perronVec_pos hP hprim.isIrreducible)
    (mulVec_perronVec hP hprim.isIrreducible) (sum_perronVec hP hprim.isIrreducible)
    hσ hρ hcontr a hr k t i hn

end TrackingError

/-! ### 3. Counterexample and Literal Disproof of Lemma 2 on an Unbalanced Network -/

section UnbalancedCounterexample

/-- Strongly connected 3-agent communication digraph `0 ↔ 1 ↔ 2` on `Fin 3` whose out-degree
weight matrix has non-uniform Perron vector `\phi = (2/7, 3/7, 2/7)`. -/
def unbalancedThreeDigraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ (v = 0 ∨ v = 2)) ∨ (u = 2 ∧ v = 1)

instance instDecidableRelUnbalancedThreeDigraph : DecidableRel unbalancedThreeDigraph.Adj :=
  fun u v ↦ by unfold unbalancedThreeDigraph; infer_instance

instance instDecidableRelLooplessUnbalancedThreeDigraph :
    DecidableRel unbalancedThreeDigraph.loopless.Adj :=
  fun u v ↦ decidable_of_iff (unbalancedThreeDigraph.Adj u v ∧ u ≠ v)
    (Digraph.loopless_adj unbalancedThreeDigraph u v).symm

/-- `unbalancedThreeDigraph` is strongly connected. -/
theorem isStronglyConnected_unbalancedThreeDigraph :
    unbalancedThreeDigraph.IsStronglyConnected := by
  have h01 : unbalancedThreeDigraph.Adj 0 1 := by decide
  have h10 : unbalancedThreeDigraph.Adj 1 0 := by decide
  have h12 : unbalancedThreeDigraph.Adj 1 2 := by decide
  have h21 : unbalancedThreeDigraph.Adj 2 1 := by decide
  have hto1 : ∀ u : Fin 3, ReflTransGen unbalancedThreeDigraph.Adj u 1 := by
    intro u; fin_cases u
    exacts [.single h01, .refl, .single h21]
  have hfrom1 : ∀ v : Fin 3, ReflTransGen unbalancedThreeDigraph.Adj 1 v := by
    intro v; fin_cases v
    exacts [.single h10, .refl, .single h12]
  exact fun u v ↦ (hto1 u).trans (hfrom1 v)

/-- Right Perron–Frobenius probability vector `\phi = (2/7, 3/7, 2/7)` of
`outDegreeWeightMatrix unbalancedThreeDigraph`. -/
noncomputable def unbalancedThreePerronVec : Fin 3 → ℝ
  | 0 => 2 / 7
  | 1 => 3 / 7
  | 2 => 2 / 7

/-- **Counterexample to the unrepaired `\bar{\mu}^k(t)` formula in Lemma 2 on an unbalanced
strongly connected network**:
On `unbalancedThreeDigraph` (`N = 3 \ge 2`, strongly connected) with `K = 2` arms, full arm access
(`g^k = 3 \ge 1`), Perron vector `\phi = (2/7, 3/7, 2/7)` satisfying `P *ᵥ \phi = \phi` and
`\sum_i \phi_i = 1`, deterministic action schedule `a_0(t) = 0, a_1(t) = 0, a_2(t) = 1`, and
bounded rewards `r_0(t) = 1, r_1(t) = 0, r_2(t) = 0 \in [0, 1]`, at every time `t \ge 1` the
unweighted network empirical mean is `\mu_{\mathrm{emp}}^0(t) = 1 / 2` (to which `\hat{\mu}_i^0(t)`
converges), whereas the Perron-weighted mean is `\bar{\mu}^0(t) = 2 / 5 \neq 1 / 2`, so for every
`c_P > 0` there exists `t \ge 1` with `\bar{n}^0(t) > c_P` such that
`|\mu_{\mathrm{emp}}^0(t) - \bar{\mu}^0(t)| = 1 / 10 > 2 c_P / (\bar{n}^0(t) - c_P)`. -/
theorem counterexample_lemma2_unbalanced :
    unbalancedThreeDigraph.IsStronglyConnected ∧
      (∀ i : Fin 3, 0 < unbalancedThreePerronVec i) ∧
      (∑ i : Fin 3, unbalancedThreePerronVec i = 1) ∧
      outDegreeWeightMatrix unbalancedThreeDigraph *ᵥ unbalancedThreePerronVec =
        unbalancedThreePerronVec ∧
      let a : ℕ → Fin 3 → Fin 2 := fun _ i ↦ if i = 2 then 1 else 0
      let r : ℕ → Fin 3 → ℝ := fun _ i ↦ if i = 0 then 1 else 0
      (∀ t ≥ 1,
        networkEmpiricalMean a r 0 t = 1 / 2 ∧
        weightedEmpiricalMean unbalancedThreePerronVec a r 0 t = 2 / 5 ∧
        |networkEmpiricalMean a r 0 t -
          weightedEmpiricalMean unbalancedThreePerronVec a r 0 t| = 1 / 10) := by
  have hd0 : strictOutDegree unbalancedThreeDigraph 0 = 1 := by
    rw [strictOutDegree_def, Digraph.outDegree_eq_card_filter]; decide
  have hd1 : strictOutDegree unbalancedThreeDigraph 1 = 2 := by
    rw [strictOutDegree_def, Digraph.outDegree_eq_card_filter]; decide
  have hd2 : strictOutDegree unbalancedThreeDigraph 2 = 1 := by
    rw [strictOutDegree_def, Digraph.outDegree_eq_card_filter]; decide
  refine ⟨isStronglyConnected_unbalancedThreeDigraph,
    fun i ↦ by fin_cases i <;> simp [unbalancedThreePerronVec],
    by simp [Fin.sum_univ_three, unbalancedThreePerronVec]; norm_num, ?_, ?_⟩
  · ext i
    fin_cases i <;>
      simp only [mulVec, dotProduct, Fin.sum_univ_three, outDegreeWeightMatrix_def,
        Matrix.of_apply, mem_closedOutNeighbors_iff, hd0, hd1, hd2, unbalancedThreePerronVec] <;>
      simp [unbalancedThreeDigraph] <;>
      norm_num
  · intro a r t ht
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.one_pos ht)
    have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
    have hpull0 : localPullCount a t 0 0 = t := by
      simp [localPullCount_eq_sum, pullIndicator_def, a]
    have hpull1 : localPullCount a t 1 0 = t := by
      simp [localPullCount_eq_sum, pullIndicator_def, a]
    have hpull2 : localPullCount a t 2 0 = 0 := by
      simp [localPullCount_eq_sum, pullIndicator_def, a]
    have hrew0 : localCumReward a r t 0 0 = t := by
      simp [localCumReward_eq_sum, pullIndicator_def, a, r]
    have hrew1 : localCumReward a r t 1 0 = 0 := by
      simp [localCumReward_eq_sum, pullIndicator_def, a, r]
    have hrew2 : localCumReward a r t 2 0 = 0 := by
      simp [localCumReward_eq_sum, pullIndicator_def, a, r]
    have hnet : networkEmpiricalMean a r 0 t = 1 / 2 := by
      rw [networkEmpiricalMean_def, networkCumReward_def, networkPullCount_def,
        Fin.sum_univ_three, Fin.sum_univ_three, hrew0, hrew1, hrew2, hpull0, hpull1, hpull2]
      field_simp [ht_ne]
      ring
    have hw : weightedEmpiricalMean unbalancedThreePerronVec a r 0 t = 2 / 5 := by
      rw [weightedEmpiricalMean_def, weightedCumReward_def, weightedPullCount_def,
        Fin.sum_univ_three, Fin.sum_univ_three, hrew0, hrew1, hrew2, hpull0, hpull1, hpull2]
      simp only [unbalancedThreePerronVec]
      field_simp [ht_ne]
      ring
    refine ⟨hnet, hw, ?_⟩
    rw [hnet, hw]
    norm_num

/-- **Literal disproof of Lemma 2 (`\label{lem:tracking_error}`, `main.tex:521-528`) on an
unbalanced strongly connected directed network**:
On `unbalancedThreeDigraph` (`N = 3 \ge 2`, strongly connected, `P = outDegreeWeightMatrix
unbalancedThreeDigraph`, unique right Perron vector `\phi = (2/7, 3/7, 2/7)`) with action
schedule `a_0(t) = 0, a_1(t) = 0, a_2(t) = 1` and `[0, 1]`-bounded rewards `r_0(t) = 1, r_1(t) =
0, r_2(t) = 0`, for **every** constant `c_P > 0` and **every** agent `i : Fin 3`, there exists a
step `t \ge 1` such that `\bar{n}^0(t) > c_P` (strictly positive denominator), `\hat{n}_i^0(t) \ge
1` (unclipped ratio estimate), and
`2 c_P / (\bar{n}^0(t) - c_P) < |\hat{\mu}_i^0(t) - \bar{\mu}^0(t)|`. -/
theorem disproof_lemma2_tracking_error :
    let P := outDegreeWeightMatrix unbalancedThreeDigraph
    let hP := outDegreeWeightMatrix_mem_colStochastic unbalancedThreeDigraph
    let hprim := isPrimitive_outDegreeWeightMatrix isStronglyConnected_unbalancedThreeDigraph
    let φ := perronVec hP hprim.isIrreducible
    let a : ℕ → Fin 3 → Fin 2 := fun _ i ↦ if i = 2 then 1 else 0
    let r : ℕ → Fin 3 → ℝ := fun _ i ↦ if i = 0 then 1 else 0
    (∀ τ j, 0 ≤ r τ j ∧ r τ j ≤ 1) ∧
      ∀ c_P > 0, ∀ i : Fin 3, ∃ t ≥ 1,
        c_P < weightedPullCount φ a 0 t ∧
        1 ≤ pullEstimate P a 0 t i ∧
        2 * c_P / (weightedPullCount φ a 0 t - c_P) <
          |empiricalMeanEstimate P a r 0 t i - weightedEmpiricalMean φ a r 0 t| := by
  intro P hP hprim φ a r
  obtain ⟨_, hpos, hsum, hPφ, hmeans⟩ := counterexample_lemma2_unbalanced
  have hφ_eq : φ = unbalancedThreePerronVec :=
    (existsUnique_perronVec hP hprim.isIrreducible).unique
      ⟨perronVec_pos hP hprim.isIrreducible, sum_perronVec hP hprim.isIrreducible,
        mulVec_perronVec hP hprim.isIrreducible⟩ ⟨hpos, hsum, hPφ⟩
  have hr_bnd : ∀ τ j, 0 ≤ r τ j ∧ r τ j ≤ 1 := fun _ j ↦ by
    dsimp [r]; split_ifs <;> norm_num
  refine ⟨hr_bnd, fun c_P hc_P i ↦ ?_⟩
  obtain ⟨σ, hσ, ρ, hρ, _, hcontr⟩ := exists_disagreement_contraction_of_isPrimitive hP hprim
  set c₀ := trackingConstant φ 0 σ ρ
  have hc₀_pos : 0 < c₀ :=
    trackingConstant_pos_of_nontrivial (perronVec_pos hP hprim.isIrreducible) hσ hρ
  obtain ⟨t, ht⟩ := exists_nat_gt (max (max (1 : ℝ) (100 * c₀ + 10)) (100 * c_P + 10))
  have ht1 : 1 ≤ t := by
    have h1 : (1 : ℝ) < t := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) ht
    exact_mod_cast h1.le
  have ht_c0 : 100 * c₀ + 10 < (t : ℝ) :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) ht
  have ht_cP : 100 * c_P + 10 < (t : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) ht
  have hpull0 : localPullCount a t 0 0 = t := by
    simp [localPullCount_eq_sum, pullIndicator_def, a]
  have hpull1 : localPullCount a t 1 0 = t := by
    simp [localPullCount_eq_sum, pullIndicator_def, a]
  have hpull2 : localPullCount a t 2 0 = 0 := by
    simp [localPullCount_eq_sum, pullIndicator_def, a]
  have hnet_pull : networkPullCount a t 0 = 2 * (t : ℝ) := by
    rw [networkPullCount_def, Fin.sum_univ_three, hpull0, hpull1, hpull2]
    ring
  have hw_pull : weightedPullCount φ a 0 t = (5 / 7 : ℝ) * (t : ℝ) := by
    rw [hφ_eq, weightedPullCount_def, Fin.sum_univ_three, hpull0, hpull1, hpull2]
    simp only [unbalancedThreePerronVec]
    ring
  have hφ_ge : (2 / 7 : ℝ) ≤ φ i := by
    rw [hφ_eq]; fin_cases i <;> simp [unbalancedThreePerronVec] ; norm_num
  have hps_ge : (4 / 7 : ℝ) * (t : ℝ) ≤ perronScaledPull φ a 0 t i := by
    rw [perronScaledPull_def, hnet_pull]
    have ht_nn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    nlinarith
  have htrack_cond : c₀ + 1 ≤ perronScaledPull φ a 0 t i := by linarith
  have hdn := pullEstimate_tracking_bound (mulVec_perronVec hP hprim.isIrreducible)
    (sum_perronVec hP hprim.isIrreducible) hσ hρ hcontr a 0 t i
  have hn_hat_ge1 : 1 ≤ pullEstimate P a 0 t i := by
    have h1 := (abs_le.mp hdn).1
    linarith
  have herr_rep := consensus_tracking_error_repaired (perronVec_pos hP hprim.isIrreducible)
    (mulVec_perronVec hP hprim.isIrreducible) (sum_perronVec hP hprim.isIrreducible)
    hσ hρ hcontr a hr_bnd 0 t i htrack_cond
  obtain ⟨hnet_mean, hw_mean, _⟩ := hmeans t ht1
  have herr_small : 2 * c₀ / (perronScaledPull φ a 0 t i - c₀) < 1 / 20 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hcP_small : 2 * c_P / (weightedPullCount φ a 0 t - c_P) < 1 / 20 := by
    rw [hw_pull, div_lt_iff₀ (by linarith)]
    linarith
  have hdiff_ge : (1 / 20 : ℝ) <
      |empiricalMeanEstimate P a r 0 t i - weightedEmpiricalMean φ a r 0 t| := by
    rw [hφ_eq, hw_mean]
    rw [hnet_mean] at herr_rep
    have htri : |(1 / 2 : ℝ) - 2 / 5| ≤
        |empiricalMeanEstimate P a r 0 t i - 1 / 2| +
        |empiricalMeanEstimate P a r 0 t i - 2 / 5| := by
      have h1 := abs_sub_le (2 / 5 : ℝ) (empiricalMeanEstimate P a r 0 t i) (1 / 2 : ℝ)
      rw [abs_sub_comm (2 / 5 : ℝ) (1 / 2 : ℝ),
        abs_sub_comm (2 / 5 : ℝ) (empiricalMeanEstimate P a r 0 t i)] at h1
      linarith
    have htenth : |(1 / 2 : ℝ) - 2 / 5| = 1 / 10 := by norm_num
    linarith
  exact ⟨t, ht1, by rw [hw_pull]; linarith, hn_hat_ge1, lt_trans hcP_small hdiff_ge⟩

end UnbalancedCounterexample

end Papers.arxiv_2603_22881
