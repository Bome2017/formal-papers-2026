module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang Lin, Christian Moya, Di Qi, Xuda Ye,
   "Jeffreys Flow: Robust Boltzmann Generators for Rare Event Sampling via Parallel Tempering
   Distillation", arXiv:2604.05303 (v1), https://arxiv.org/abs/2604.05303. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Finset.Powerset
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.Topology.Algebra.Module.Determinant

/-!
# Sequential Parallel Tempering Distillation and Replica Exchange SGLD

This module formalizes the sequential multi-step Parallel Tempering (PT) distillation pipeline and
its application to finite-sum potentials via Replica Exchange Stochastic Gradient Langevin Dynamics
(reSGLD) for the Jeffreys Flow Boltzmann generator framework. All results in this module are proved
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2604.05303».ladderPotential`: the interpolated temperature-ladder potential
  $U_k(x) = \lambda_k U_M(x) + (1 - \lambda_k) U_0(x)$ bridging base potential $U_0$ and target
  potential $U_M$.
* `Papers.«arxiv-2604.05303».ptSwapEnergyDiff` and `Papers.«arxiv-2604.05303».ptSwapAcceptProb`:
  the Parallel Tempering replica-exchange energy difference
  $\Delta H_k = U_{k-1}(x_k) + U_k(x_{k-1}) - U_{k-1}(x_{k-1}) - U_k(x_k)$ and Metropolis-Hastings
  acceptance probability $\min(1, e^{-\Delta H_k})$.
* `Papers.«arxiv-2604.05303».ptSwap_detailed_balance`: detailed balance of the Parallel Tempering
  configuration swap with respect to the product Boltzmann weight
  $\exp(-U_{k-1}(x_{k-1}) - U_k(x_k))$.
* `Papers.«arxiv-2604.05303».seqFlowTrajectory`, `Papers.«arxiv-2604.05303».seqFlowMap`,
  `Papers.«arxiv-2604.05303».seqReweightedMeasure`, and
  `Papers.«arxiv-2604.05303».seqReweightedMeasure_eq_target`: sequential multi-step flow
  composition and unbiasedness of iterated pushforward-and-reweighting along target measures
  $\{\pi_k\}_{k=0}^M$.
* `Papers.«arxiv-2604.05303».seqLogImportanceWeight`,
  `Papers.«arxiv-2604.05303».sum_seqLogImportanceWeight_telescope`,
  `Papers.«arxiv-2604.05303».hasFDerivAt_seqFlowMap`,
  `Papers.«arxiv-2604.05303».log_abs_det_fderiv_seqFlowMap`, and
  `Papers.«arxiv-2604.05303».sum_seqLogImportanceWeight_fderiv_telescope`: per-step log-importance
  weights, telescoping cumulative weight identity, and its Fréchet chain-rule Jacobian
  specialization.
* `Papers.«arxiv-2604.05303».finiteSumPotential` and
  `Papers.«arxiv-2604.05303».miniBatchPotential`: the finite-sum target potential
  $U_M(x) = \frac{1}{L} \sum_{i=1}^L V^i(x)$ and the shared mini-batch interpolated potential
  $U_k^{\mathcal{B}}(x) = (1 - \lambda_k) U_0(x) + \frac{\lambda_k}{|\mathcal{B}|}
  \sum_{i \in \mathcal{B}} V^i(x)$.
* `Papers.«arxiv-2604.05303».avg_miniBatchPotential_eq_ladderPotential` and
  `Papers.«arxiv-2604.05303».avg_miniBatchSwapEnergyDiff_eq`: exact unbiasedness of the uniform
  mini-batch potential and replica-exchange energy difference over all subsets of size $b$.
* `Papers.«arxiv-2604.05303».exp_neg_ptSwapEnergyDiff_le_avg_exp_neg_miniBatch` and
  `Papers.«arxiv-2604.05303».exists_miniBatchSwapAcceptProb_strict_bias`: Jensen inequality bound
  and concrete strict-bias witness on $\mathbb{R}$ for the nonlinear mini-batch Metropolis
  acceptance probability $\alpha_k^{\mathcal{B}} = \min(1, e^{-\Delta H_k^{\mathcal{B}}})$.
* `Papers.«arxiv-2604.05303».avg_miniBatchJeffreysIntegrand_eq_exact`: exactness (unbiasedness) of
  the mini-batch Jeffreys Flow training objective due to its affine dependence on the potentials.
* `Papers.«arxiv-2604.05303».residualMatchingIntegrand`,
  `Papers.«arxiv-2604.05303».paperResidualLogWeightSurrogate`,
  `Papers.«arxiv-2604.05303».paperResidualLogWeightSurrogate_eq_neg_exact_of_opt`,
  `Papers.«arxiv-2604.05303».exists_paperResidualLogWeightSurrogate_ne_exact_of_opt`,
  `Papers.«arxiv-2604.05303».residualLogWeightSurrogate`,
  `Papers.«arxiv-2604.05303».avg_miniBatch_residualMatchingIntegrand_decomp`, and
  `Papers.«arxiv-2604.05303».residualLogWeightSurrogate_eq_exact_of_opt`: the $L^2$ residual
  matching surrogate for log-importance weights, sign-discrepancy counterexample on $\mathbb{R}$,
  mini-batch bias-variance decomposition, and recovery of the exact log-importance weight via the
  sign-corrected surrogate.
* `Papers.«arxiv-2604.05303».reSGLDSvrgEstimator`,
  `Papers.«arxiv-2604.05303».reSGLDSvrgGradEstimator`, and
  `Papers.«arxiv-2604.05303».avg_reSGLDSvrgGradEstimator_eq_finiteSum`: scalar and general
  real-vector-space SVRG control-variate estimators and exact unbiasedness.

## Source correspondence

* Section IV (`\label{section: sequential distillation}`), Eq. (17): `ladderPotential`,
  `ladderPotential_zero`, `ladderPotential_one`, `ladderPotential_sub_ladderPotential`.
* Section IV.A, Parallel Tempering swap acceptance: `ptSwapEnergyDiff`, `ptSwapAcceptProb`,
  `ptSwapEnergyDiff_ladderPotential`, `ptSwap_detailed_balance`.
* Section IV.B, Algorithm 1 (`\label{algorithm}`): `seqFlowTrajectory`, `seqFlowMap`,
  `seqPushforwardMeasure_eq_map_seqFlowMap`, `seqReweightedMeasure`,
  `seqReweightedMeasure_eq_target`, `seqLogImportanceWeight`,
  `sum_seqLogImportanceWeight_telescope`, `hasFDerivAt_seqFlowMap`,
  `log_abs_det_fderiv_seqFlowMap`, `sum_seqLogImportanceWeight_fderiv_telescope`,
  `seqAdaptiveWeightUpdate`.
* Section V (`\label{section: reSGLD}`), Eqs. (18)-(19): `finiteSumPotential`,
  `miniBatchPotential`, `avg_miniBatchPotential_eq_ladderPotential`,
  `avg_miniBatchSwapEnergyDiff_eq`.
* Section V, Eq. (20) (`\label{eq: akB}`): `miniBatchSwapAcceptProb`,
  `exp_neg_ptSwapEnergyDiff_le_avg_exp_neg_miniBatch`,
  `exists_miniBatchSwapAcceptProb_strict_bias`, `avg_miniBatchJeffreysIntegrand_eq_exact`.
* Section V, SVRG rejuvenation: `reSGLDSvrgEstimator`, `avg_reSGLDSvrgEstimator_eq_finiteSum`,
  `miniBatchAvgVec`, `finiteSumVec`, `reSGLDSvrgGradEstimator`,
  `avg_reSGLDSvrgGradEstimator_eq_finiteSum`.
* Section V, Residual matching $L^2$ loss: `residualMatchingIntegrand`,
  `paperResidualLogWeightSurrogate`, `paperResidualLogWeightSurrogate_eq_neg_exact_of_opt`,
  `exists_paperResidualLogWeightSurrogate_ne_exact_of_opt`, `residualLogWeightSurrogate`,
  `avg_miniBatch_residualMatchingIntegrand_decomp`, `residualLogWeightSurrogate_eq_exact_of_opt`.

## Formalization notes

* Section V (`main.tex:479`, `arXiv:2604.05303v1`): the $L^2$ residual matching loss
  (`main.tex:476-477`) minimizes $(U_k(F_k(x)) - U_{k-1}(x) + \phi(x) - \psi(F_k(x)))^2$, so at
  convergence $\psi(F_k(x)) - \phi(x) = U_k(F_k(x)) - U_{k-1}(x)$. However, `main.tex:479` writes
  $\psi(y) - \phi(x) - \log |\det \nabla F_k(x)|$ (`paperResidualLogWeightSurrogate`) as the
  surrogate for $\log w_k(y) = -U_k(y) + U_{k-1}(x) + \log |\det \nabla F_k(x)|$ (`main.tex:301`).
  At the minimizer, the literal formula equals $-\log w_k(y)$ rather than $+\log w_k(y)$
  (`paperResidualLogWeightSurrogate_eq_neg_exact_of_opt`, witnessed on $\mathbb{R}$ by
  `exists_paperResidualLogWeightSurrogate_ne_exact_of_opt`). The sign-corrected surrogate
  $-(\psi(F_k(x)) - \phi(x) - \log |\det \nabla F_k(x)|)$ (`residualLogWeightSurrogate`) recovers
  the exact log-importance weight (`residualLogWeightSurrogate_eq_exact_of_opt`).
-/

public section

open MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2604_05303

variable {α : Type*}

/-! ### Temperature Ladder and Parallel Tempering Replica Exchanges -/

/-- The interpolated potential $U_k(x) = \lambda U_M(x) + (1 - \lambda) U_0(x)$ along a temperature
ladder between base potential $U_0$ and target potential $U_M$ at pacing parameter
$\lambda \in [0, 1]$. -/
def ladderPotential (U₀ U_M : α → ℝ) (lam : ℝ) (x : α) : ℝ :=
  lam * U_M x + (1 - lam) * U₀ x

theorem ladderPotential_def (U₀ U_M : α → ℝ) (lam : ℝ) (x : α) :
    ladderPotential U₀ U_M lam x = lam * U_M x + (1 - lam) * U₀ x := by
  rfl

/-- At pacing parameter $\lambda = 0$, the ladder potential recovers the base potential $U_0$. -/
@[simp, grind =]
theorem ladderPotential_zero (U₀ U_M : α → ℝ) (x : α) :
    ladderPotential U₀ U_M 0 x = U₀ x := by
  simp [ladderPotential]

/-- At pacing parameter $\lambda = 1$, the ladder potential recovers the target potential $U_M$. -/
@[simp, grind =]
theorem ladderPotential_one (U₀ U_M : α → ℝ) (x : α) :
    ladderPotential U₀ U_M 1 x = U_M x := by
  simp [ladderPotential]

/-- When the base and target potentials coincide, the ladder potential is constant across all
pacing parameters. -/
@[simp, grind =]
theorem ladderPotential_self (U₀ : α → ℝ) (lam : ℝ) (x : α) :
    ladderPotential U₀ U₀ lam x = U₀ x := by
  dsimp [ladderPotential]
  ring

/-- Base-plus-increment decomposition $U_\lambda(x) = U_0(x) + \lambda (U_M(x) - U_0(x))$ of the
ladder potential. -/
theorem ladderPotential_eq_add_mul_sub (U₀ U_M : α → ℝ) (lam : ℝ) (x : α) :
    ladderPotential U₀ U_M lam x = U₀ x + lam * (U_M x - U₀ x) := by
  dsimp [ladderPotential]
  ring

/-- The potential difference between two ladder levels factors into the pacing increment times
the target-to-base potential difference. -/
theorem ladderPotential_sub_ladderPotential (U₀ U_M : α → ℝ) (lam₁ lam₂ : ℝ) (x : α) :
    ladderPotential U₀ U_M lam₂ x - ladderPotential U₀ U_M lam₁ x =
      (lam₂ - lam₁) * (U_M x - U₀ x) := by
  dsimp [ladderPotential]
  ring

/-- Affine combination identity for `ladderPotential` in the pacing parameter. -/
theorem ladderPotential_affine_comb (U₀ U_M : α → ℝ) (lam₁ lam₂ t : ℝ) (x : α) :
    ladderPotential U₀ U_M (t * lam₂ + (1 - t) * lam₁) x =
      t * ladderPotential U₀ U_M lam₂ x + (1 - t) * ladderPotential U₀ U_M lam₁ x := by
  dsimp [ladderPotential]
  ring

/-- At any state $x$ where $U_0(x) \le U_M(x)$, the ladder potential is monotone non-decreasing
with respect to the pacing parameter $\lambda$. -/
theorem ladderPotential_mono_of_le {U₀ U_M : α → ℝ} {lam₁ lam₂ : ℝ} {x : α}
    (hU : U₀ x ≤ U_M x) (hlam : lam₁ ≤ lam₂) :
    ladderPotential U₀ U_M lam₁ x ≤ ladderPotential U₀ U_M lam₂ x := by
  rw [← sub_nonneg, ladderPotential_sub_ladderPotential]
  exact mul_nonneg (sub_nonneg.mpr hlam) (sub_nonneg.mpr hU)

/-- The energy difference $\Delta H_k = U_{\mathrm{prev}}(x_{\mathrm{curr}}) +
U_{\mathrm{curr}}(x_{\mathrm{prev}}) - U_{\mathrm{prev}}(x_{\mathrm{prev}}) -
U_{\mathrm{curr}}(x_{\mathrm{curr}})$ associated with proposing a configuration swap between
adjacent Parallel Tempering replicas. -/
def ptSwapEnergyDiff (U_prev U_curr : α → ℝ) (x_prev x_curr : α) : ℝ :=
  U_prev x_curr + U_curr x_prev - U_prev x_prev - U_curr x_curr

theorem ptSwapEnergyDiff_def (U_prev U_curr : α → ℝ) (x_prev x_curr : α) :
    ptSwapEnergyDiff U_prev U_curr x_prev x_curr =
      U_prev x_curr + U_curr x_prev - U_prev x_prev - U_curr x_curr := by
  rfl

/-- Swapping two identical replica configurations produces zero energy difference. -/
@[simp, grind =]
theorem ptSwapEnergyDiff_self_right (U_prev U_curr : α → ℝ) (x : α) :
    ptSwapEnergyDiff U_prev U_curr x x = 0 := by
  dsimp [ptSwapEnergyDiff]
  ring

/-- Swapping configurations between two replicas with identical potentials produces zero energy
difference. -/
@[simp, grind =]
theorem ptSwapEnergyDiff_self_left (U : α → ℝ) (x_prev x_curr : α) :
    ptSwapEnergyDiff U U x_prev x_curr = 0 := by
  dsimp [ptSwapEnergyDiff]
  ring

/-- Reversing the roles of the two replica configurations negates the swap energy difference. -/
theorem ptSwapEnergyDiff_swap (U_prev U_curr : α → ℝ) (x_prev x_curr : α) :
    ptSwapEnergyDiff U_prev U_curr x_curr x_prev =
      -ptSwapEnergyDiff U_prev U_curr x_prev x_curr := by
  dsimp [ptSwapEnergyDiff]
  ring

/-- Exchanging the two replica potentials negates the swap energy difference. -/
theorem ptSwapEnergyDiff_symm_potentials (U_prev U_curr : α → ℝ) (x_prev x_curr : α) :
    ptSwapEnergyDiff U_curr U_prev x_prev x_curr =
      -ptSwapEnergyDiff U_prev U_curr x_prev x_curr := by
  dsimp [ptSwapEnergyDiff]
  ring

/-- Along a linear temperature ladder $U_\lambda = \lambda U_M + (1 - \lambda) U_0$, the Parallel
Tempering swap energy difference factors as
$(\lambda_{\mathrm{curr}} - \lambda_{\mathrm{prev}})
((U_M(x_{\mathrm{prev}}) - U_0(x_{\mathrm{prev}})) -
(U_M(x_{\mathrm{curr}}) - U_0(x_{\mathrm{curr}})))$. -/
theorem ptSwapEnergyDiff_ladderPotential (U₀ U_M : α → ℝ) (lam_prev lam_curr : ℝ)
    (x_prev x_curr : α) :
    ptSwapEnergyDiff (ladderPotential U₀ U_M lam_prev) (ladderPotential U₀ U_M lam_curr)
      x_prev x_curr =
      (lam_curr - lam_prev) *
        ((U_M x_prev - U₀ x_prev) - (U_M x_curr - U₀ x_curr)) := by
  dsimp [ptSwapEnergyDiff, ladderPotential]
  ring

/-- The Metropolis-Hastings acceptance probability $\min(1, e^{-\Delta H_k})$ for a proposed
Parallel Tempering configuration exchange between adjacent replicas. -/
noncomputable def ptSwapAcceptProb (U_prev U_curr : α → ℝ) (x_prev x_curr : α) : ℝ :=
  min 1 (Real.exp (-ptSwapEnergyDiff U_prev U_curr x_prev x_curr))

theorem ptSwapAcceptProb_def (U_prev U_curr : α → ℝ) (x_prev x_curr : α) :
    ptSwapAcceptProb U_prev U_curr x_prev x_curr =
      min 1 (Real.exp (-ptSwapEnergyDiff U_prev U_curr x_prev x_curr)) := by
  rfl

/-- The Parallel Tempering swap acceptance probability is strictly positive. -/
theorem ptSwapAcceptProb_pos (U_prev U_curr : α → ℝ) (x_prev x_curr : α) :
    0 < ptSwapAcceptProb U_prev U_curr x_prev x_curr :=
  lt_min zero_lt_one (Real.exp_pos _)

/-- The Parallel Tempering swap acceptance probability is non-negative. -/
theorem ptSwapAcceptProb_nonneg (U_prev U_curr : α → ℝ) (x_prev x_curr : α) :
    0 ≤ ptSwapAcceptProb U_prev U_curr x_prev x_curr :=
  le_of_lt (ptSwapAcceptProb_pos U_prev U_curr x_prev x_curr)

/-- The Parallel Tempering swap acceptance probability is at most $1$. -/
theorem ptSwapAcceptProb_le_one (U_prev U_curr : α → ℝ) (x_prev x_curr : α) :
    ptSwapAcceptProb U_prev U_curr x_prev x_curr ≤ 1 :=
  min_le_left 1 _

/-- Swapping identical replica configurations is accepted with probability $1$. -/
@[simp, grind =]
theorem ptSwapAcceptProb_self (U_prev U_curr : α → ℝ) (x : α) :
    ptSwapAcceptProb U_prev U_curr x x = 1 := by
  simp [ptSwapAcceptProb]

/-- The Parallel Tempering swap acceptance probability equals $1$ if and only if the swap energy
difference is non-positive ($\Delta H_k \le 0$). -/
theorem ptSwapAcceptProb_eq_one_iff (U_prev U_curr : α → ℝ) (x_prev x_curr : α) :
    ptSwapAcceptProb U_prev U_curr x_prev x_curr = 1 ↔
      ptSwapEnergyDiff U_prev U_curr x_prev x_curr ≤ 0 := by
  rw [ptSwapAcceptProb_def, min_eq_left_iff, Real.one_le_exp_iff, neg_nonneg]

/-- Detailed balance of the Parallel Tempering configuration exchange: the unnormalized joint
Boltzmann weight $\exp(-U_{k-1}(x_{k-1}) - U_k(x_k))$ times the forward swap acceptance
probability equals the swapped Boltzmann weight $\exp(-U_{k-1}(x_k) - U_k(x_{k-1}))$ times the
reverse swap acceptance probability. -/
theorem ptSwap_detailed_balance (U_prev U_curr : α → ℝ) (x_prev x_curr : α) :
    Real.exp (-U_prev x_prev - U_curr x_curr) *
        ptSwapAcceptProb U_prev U_curr x_prev x_curr =
      Real.exp (-U_prev x_curr - U_curr x_prev) *
        ptSwapAcceptProb U_prev U_curr x_curr x_prev := by
  dsimp [ptSwapAcceptProb]
  rw [mul_min_of_nonneg _ _ (Real.exp_nonneg _), mul_min_of_nonneg _ _ (Real.exp_nonneg _)]
  rw [mul_one, mul_one, ← Real.exp_add, ← Real.exp_add]
  have h1 :
      -U_prev x_prev - U_curr x_curr + -ptSwapEnergyDiff U_prev U_curr x_prev x_curr =
        -U_prev x_curr - U_curr x_prev := by
    dsimp [ptSwapEnergyDiff]
    ring
  have h2 :
      -U_prev x_curr - U_curr x_prev + -ptSwapEnergyDiff U_prev U_curr x_curr x_prev =
        -U_prev x_prev - U_curr x_curr := by
    dsimp [ptSwapEnergyDiff]
    ring
  rw [h1, h2, min_comm]

/-! ### Sequential Flow Distillation, Multi-Step Reweighting, and Adaptive Resampling -/

/-- The state trajectory $x_0, x_1 = F_0(x_0), \dots, x_k = F_{k-1}(x_{k-1})$ generated by
sequentially applying a family of transport maps $F_0, F_1, \dots$ to an initial state $x_0$. -/
def seqFlowTrajectory (F : ℕ → α → α) (x₀ : α) : ℕ → α
  | 0 => x₀
  | k + 1 => F k (seqFlowTrajectory F x₀ k)

@[simp]
theorem seqFlowTrajectory_zero (F : ℕ → α → α) (x₀ : α) :
    seqFlowTrajectory F x₀ 0 = x₀ := by
  rfl

@[simp]
theorem seqFlowTrajectory_succ (F : ℕ → α → α) (x₀ : α) (k : ℕ) :
    seqFlowTrajectory F x₀ (k + 1) = F k (seqFlowTrajectory F x₀ k) := by
  rfl

/-- The composite $M$-step flow map $F_{M-1} \circ \cdots \circ F_0$ mapping base samples at step
$0$ to target samples at step $M$. -/
def seqFlowMap (F : ℕ → α → α) (M : ℕ) : α → α :=
  fun x₀ => seqFlowTrajectory F x₀ M

@[simp]
theorem seqFlowMap_zero (F : ℕ → α → α) :
    seqFlowMap F 0 = id := by
  rfl

@[simp]
theorem seqFlowMap_succ (F : ℕ → α → α) (k : ℕ) (x₀ : α) :
    seqFlowMap F (k + 1) x₀ = F k (seqFlowMap F k x₀) := by
  rfl

/-- If each single-step transport map $F_k$ is measurable, then the $M$-step composite flow map
`seqFlowMap F M` is measurable. -/
theorem measurable_seqFlowMap [MeasurableSpace α] {F : ℕ → α → α} (M : ℕ)
    (hF : ∀ k < M, Measurable (F k)) :
    Measurable (seqFlowMap F M) := by
  induction M with
  | zero => exact measurable_id
  | succ k ih =>
    have hk : Measurable (F k) := hF k (Nat.lt_succ_self k)
    have hprev : Measurable (seqFlowMap F k) :=
      ih (fun j hj => hF j (Nat.lt_succ_of_lt hj))
    exact hk.comp hprev

/-- Sequential pushforward of an initial distribution $\nu_0$ through the flow steps
$F_0, \dots, F_{M-1}$. -/
noncomputable def seqPushforwardMeasure [MeasurableSpace α] (F : ℕ → α → α) :
    ℕ → Measure α → Measure α
  | 0, ν₀ => ν₀
  | k + 1, ν₀ => (seqPushforwardMeasure F k ν₀).map (F k)

@[simp]
theorem seqPushforwardMeasure_zero [MeasurableSpace α] (F : ℕ → α → α) (ν₀ : Measure α) :
    seqPushforwardMeasure F 0 ν₀ = ν₀ := by
  rfl

@[simp]
theorem seqPushforwardMeasure_succ [MeasurableSpace α] (F : ℕ → α → α) (k : ℕ)
    (ν₀ : Measure α) :
    seqPushforwardMeasure F (k + 1) ν₀ = (seqPushforwardMeasure F k ν₀).map (F k) := by
  rfl

/-- Iterated single-step measure pushforwards $\nu_k = (F_{k-1})_\# \nu_{k-1}$ coincide with the
pushforward of the base measure $\nu_0$ under the composite $M$-step flow map `seqFlowMap F M`. -/
theorem seqPushforwardMeasure_eq_map_seqFlowMap [MeasurableSpace α] {F : ℕ → α → α} (M : ℕ)
    (ν₀ : Measure α) (hF : ∀ k < M, Measurable (F k)) :
    seqPushforwardMeasure F M ν₀ = ν₀.map (seqFlowMap F M) := by
  induction M with
  | zero =>
    simp [seqPushforwardMeasure]
  | succ k ih =>
    have hk : Measurable (F k) := hF k (Nat.lt_succ_self k)
    have hprev : ∀ j < k, Measurable (F j) := fun j hj => hF j (Nat.lt_succ_of_lt hj)
    rw [seqPushforwardMeasure_succ, ih hprev,
      Measure.map_map hk (measurable_seqFlowMap k hprev)]
    rfl

/-- Sequential pushforward-and-reweighting recursion $\nu_k = (F_{k-1}, w_k)_\# \nu_{k-1}$,
reweighting each pushed-forward measure by the Radon-Nikodym derivative of the intermediate target
$\pi_k$ with respect to $(F_{k-1})_\# \nu_{k-1}$. -/
noncomputable def seqReweightedMeasure [MeasurableSpace α] (π : ℕ → Measure α)
    (F : ℕ → α → α) : ℕ → Measure α → Measure α
  | 0, ν₀ => ν₀
  | k + 1, ν₀ =>
    ((seqReweightedMeasure π F k ν₀).map (F k)).withDensity
      ((π (k + 1)).rnDeriv ((seqReweightedMeasure π F k ν₀).map (F k)))

@[simp]
theorem seqReweightedMeasure_zero [MeasurableSpace α] (π : ℕ → Measure α)
    (F : ℕ → α → α) (ν₀ : Measure α) :
    seqReweightedMeasure π F 0 ν₀ = ν₀ := by
  rfl

@[simp]
theorem seqReweightedMeasure_succ [MeasurableSpace α] (π : ℕ → Measure α)
    (F : ℕ → α → α) (k : ℕ) (ν₀ : Measure α) :
    seqReweightedMeasure π F (k + 1) ν₀ =
      ((seqReweightedMeasure π F k ν₀).map (F k)).withDensity
        ((π (k + 1)).rnDeriv ((seqReweightedMeasure π F k ν₀).map (F k))) := by
  rfl

/-- Unbiasedness of sequential pushforward and importance reweighting: starting from
$\nu_0 = \pi_0$, if each intermediate target $\pi_k$ ($k \le M$) is a finite measure and
$\pi_{k+1} \ll (F_k)_\# \pi_k$ for all $k < M$, then the $M$-step reweighted distribution
`seqReweightedMeasure π F M ν₀` equals the target measure $\pi_M$. -/
theorem seqReweightedMeasure_eq_target [MeasurableSpace α] {π : ℕ → Measure α}
    {F : ℕ → α → α} {M : ℕ} {ν₀ : Measure α} (h₀ : ν₀ = π 0)
    (hfin : ∀ k ≤ M, IsFiniteMeasure (π k))
    (hac : ∀ k < M, π (k + 1) ≪ (π k).map (F k)) :
    seqReweightedMeasure π F M ν₀ = π M := by
  induction M with
  | zero => exact h₀
  | succ k ih =>
    have hprev : seqReweightedMeasure π F k ν₀ = π k :=
      ih (fun j hj => hfin j (Nat.le_succ_of_le hj))
        (fun j hj => hac j (Nat.lt_succ_of_lt hj))
    rw [seqReweightedMeasure_succ, hprev]
    have : IsFiniteMeasure (π k) := hfin k (Nat.le_succ k)
    have : IsFiniteMeasure (π (k + 1)) := hfin (k + 1) le_rfl
    have : IsFiniteMeasure ((π k).map (F k)) := Measure.isFiniteMeasure_map (π k) (F k)
    exact Measure.withDensity_rnDeriv_eq (π (k + 1)) ((π k).map (F k)) (hac k (Nat.lt_succ_self k))

/-- The single-step log-importance weight $\log w_k(F_k(x)) = -U_{k+1}(F_k(x)) + U_k(x) +
\log |\det \nabla F_k(x)|$ for the transition from potential $U_k$ to $U_{k+1}$ under $F_k$. -/
def seqLogImportanceWeight (U : ℕ → α → ℝ) (F : ℕ → α → α) (logJac : ℕ → α → ℝ)
    (k : ℕ) (x : α) : ℝ :=
  -U (k + 1) (F k x) + U k x + logJac k x

@[simp, grind =]
theorem seqLogImportanceWeight_def (U : ℕ → α → ℝ) (F : ℕ → α → α) (logJac : ℕ → α → ℝ)
    (k : ℕ) (x : α) :
    seqLogImportanceWeight U F logJac k x = -U (k + 1) (F k x) + U k x + logJac k x := by
  rfl

/-- Along a sequential flow trajectory $x_0, x_1 = F_0(x_0), \dots, x_M = F_{M-1}(x_{M-1})$,
the sum of single-step log-importance weights telescopes to the end-to-end log-importance weight
$-U_M(x_M) + U_0(x_0) + \sum_{k=0}^{M-1} \log |\det \nabla F_k(x_k)|$ (intermediate potentials
$U_1, \dots, U_{M-1}$ cancel out). -/
theorem sum_seqLogImportanceWeight_telescope (U : ℕ → α → ℝ) (F : ℕ → α → α)
    (logJac : ℕ → α → ℝ) (M : ℕ) (x₀ : α) :
    ∑ k ∈ Finset.range M,
        seqLogImportanceWeight U F logJac k (seqFlowTrajectory F x₀ k) =
      -U M (seqFlowTrajectory F x₀ M) + U 0 x₀ +
        ∑ k ∈ Finset.range M, logJac k (seqFlowTrajectory F x₀ k) := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    dsimp [seqLogImportanceWeight, seqFlowTrajectory]
    ring

/-- The product of step-wise unnormalized importance weights along a sequential flow trajectory
equals the end-to-end unnormalized importance weight between the base potential $U_0$ and the
target potential $U_M$. -/
theorem prod_exp_seqLogImportanceWeight_telescope (U : ℕ → α → ℝ) (F : ℕ → α → α)
    (logJac : ℕ → α → ℝ) (M : ℕ) (x₀ : α) :
    ∏ k ∈ Finset.range M,
        Real.exp (seqLogImportanceWeight U F logJac k (seqFlowTrajectory F x₀ k)) =
      Real.exp (-U M (seqFlowTrajectory F x₀ M) + U 0 x₀ +
        ∑ k ∈ Finset.range M, logJac k (seqFlowTrajectory F x₀ k)) := by
  rw [← Real.exp_sum, sum_seqLogImportanceWeight_telescope]

/-- Composite Fréchet derivative $DF_{M-1}(x_{M-1}) \circ \cdots \circ DF_0(x_0)$ of the $M$-step
sequential flow map along the trajectory starting at $x_0$. -/
def seqFlowDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℕ → E → E) (F' : ℕ → E → E →L[ℝ] E) (x₀ : E) : ℕ → E →L[ℝ] E
  | 0 => ContinuousLinearMap.id ℝ E
  | k + 1 => (F' k (seqFlowTrajectory F x₀ k)).comp (seqFlowDeriv F F' x₀ k)

@[simp]
theorem seqFlowDeriv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℕ → E → E) (F' : ℕ → E → E →L[ℝ] E) (x₀ : E) :
    seqFlowDeriv F F' x₀ 0 = ContinuousLinearMap.id ℝ E := by
  rfl

@[simp]
theorem seqFlowDeriv_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℕ → E → E) (F' : ℕ → E → E →L[ℝ] E) (x₀ : E) (k : ℕ) :
    seqFlowDeriv F F' x₀ (k + 1) =
      (F' k (seqFlowTrajectory F x₀ k)).comp (seqFlowDeriv F F' x₀ k) := by
  rfl

/-- By the chain rule, if each step map $F_k$ has Fréchet derivative $F'_k(x_k)$ along the
trajectory $x_k = \mathrm{seqFlowTrajectory}(F, x_0, k)$, then the composite $M$-step flow map
`seqFlowMap F M` has Fréchet derivative `seqFlowDeriv F F' x₀ M` at $x_0$. -/
theorem hasFDerivAt_seqFlowMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℕ → E → E} {F' : ℕ → E → E →L[ℝ] E} {M : ℕ} {x₀ : E}
    (hF : ∀ k < M, HasFDerivAt (F k) (F' k (seqFlowTrajectory F x₀ k))
      (seqFlowTrajectory F x₀ k)) :
    HasFDerivAt (seqFlowMap F M) (seqFlowDeriv F F' x₀ M) x₀ := by
  induction M with
  | zero => exact hasFDerivAt_id x₀
  | succ k ih =>
    have hk := hF k (Nat.lt_succ_self k)
    have hprev := ih (fun j hj => hF j (Nat.lt_succ_of_lt hj))
    exact hk.comp x₀ hprev

/-- Multiplicativity of the Jacobian determinant along the composite flow derivative
`seqFlowDeriv`. -/
theorem det_seqFlowDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℕ → E → E) (F' : ℕ → E → E →L[ℝ] E) (M : ℕ) (x₀ : E) :
    (seqFlowDeriv F F' x₀ M).det =
      ∏ k ∈ Finset.range M, (F' k (seqFlowTrajectory F x₀ k)).det := by
  induction M with
  | zero =>
    simp [seqFlowDeriv, ContinuousLinearMap.det]
  | succ k ih =>
    rw [seqFlowDeriv_succ, Finset.prod_range_succ, ← ih]
    change LinearMap.det ((F' k (seqFlowTrajectory F x₀ k) : E →ₗ[ℝ] E).comp
      (seqFlowDeriv F F' x₀ k : E →ₗ[ℝ] E)) = _
    rw [LinearMap.det_comp, mul_comm]

/-- Chain-rule log-Jacobian additivity for the $M$-step sequential flow map: if each step map
$F_k$ is differentiable along the trajectory with nonzero Jacobian determinant
$\det DF_k(x_k) \neq 0$, then
$\log |\det D(F_{M-1} \circ \cdots \circ F_0)(x_0)| =
\sum_{k=0}^{M-1} \log |\det DF_k(x_k)|$. -/
theorem log_abs_det_fderiv_seqFlowMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℕ → E → E} {F' : ℕ → E → E →L[ℝ] E} {M : ℕ} {x₀ : E}
    (hF : ∀ k < M, HasFDerivAt (F k) (F' k (seqFlowTrajectory F x₀ k))
      (seqFlowTrajectory F x₀ k))
    (hdet : ∀ k < M, (F' k (seqFlowTrajectory F x₀ k)).det ≠ 0) :
    Real.log |(fderiv ℝ (seqFlowMap F M) x₀).det| =
      ∑ k ∈ Finset.range M, Real.log |(F' k (seqFlowTrajectory F x₀ k)).det| := by
  rw [(hasFDerivAt_seqFlowMap hF).fderiv, det_seqFlowDeriv, Finset.abs_prod]
  refine Real.log_prod fun k hk => ?_
  exact abs_ne_zero.mpr (hdet k (Finset.mem_range.mp hk))

/-- Diffeomorphism chain-rule specialization of `sum_seqLogImportanceWeight_telescope`: using the
true Fréchet log-Jacobian $\log |\det DF_k(x)|$, the sum of per-step log-importance weights
telescopes to the end-to-end log-importance weight of the composite $M$-step flow map
`seqFlowMap F M`. -/
theorem sum_seqLogImportanceWeight_fderiv_telescope {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (U : ℕ → E → ℝ) {F : ℕ → E → E} {F' : ℕ → E → E →L[ℝ] E}
    {M : ℕ} {x₀ : E}
    (hF : ∀ k < M, HasFDerivAt (F k) (F' k (seqFlowTrajectory F x₀ k))
      (seqFlowTrajectory F x₀ k))
    (hdet : ∀ k < M, (F' k (seqFlowTrajectory F x₀ k)).det ≠ 0) :
    ∑ k ∈ Finset.range M,
        seqLogImportanceWeight U F (fun k x => Real.log |(F' k x).det|) k
          (seqFlowTrajectory F x₀ k) =
      -U M (seqFlowTrajectory F x₀ M) + U 0 x₀ +
        Real.log |(fderiv ℝ (seqFlowMap F M) x₀).det| := by
  rw [sum_seqLogImportanceWeight_telescope, log_abs_det_fderiv_seqFlowMap hF hdet]

/-- Adaptive weight update rule in sequential flow distillation: whenever the effective sample
size drops below a prescribed threshold (such as $50\%$), the ensemble is resampled to restore
uniform weights $1 / N$; otherwise the current weights are retained. -/
noncomputable def seqAdaptiveWeightUpdate {N : ℕ} (essVal threshold : ℝ)
    (w : Fin N → ℝ) (i : Fin N) : ℝ :=
  if essVal < threshold then (N : ℝ)⁻¹ else w i

@[simp, grind =]
theorem seqAdaptiveWeightUpdate_def {N : ℕ} (essVal threshold : ℝ)
    (w : Fin N → ℝ) (i : Fin N) :
    seqAdaptiveWeightUpdate essVal threshold w i =
      if essVal < threshold then (N : ℝ)⁻¹ else w i := by
  rfl

/-- When the effective sample size is below the adaptive threshold, `seqAdaptiveWeightUpdate`
restores uniform weights $1 / N$. -/
theorem seqAdaptiveWeightUpdate_of_lt {N : ℕ} {essVal threshold : ℝ}
    (h : essVal < threshold) (w : Fin N → ℝ) (i : Fin N) :
    seqAdaptiveWeightUpdate essVal threshold w i = (N : ℝ)⁻¹ := by
  simp [seqAdaptiveWeightUpdate, h]

/-- When the effective sample size is at least the adaptive threshold, `seqAdaptiveWeightUpdate`
preserves the existing particle weights. -/
theorem seqAdaptiveWeightUpdate_of_ge {N : ℕ} {essVal threshold : ℝ}
    (h : threshold ≤ essVal) (w : Fin N → ℝ) (i : Fin N) :
    seqAdaptiveWeightUpdate essVal threshold w i = w i := by
  rw [seqAdaptiveWeightUpdate_def, ite_eq_right_iff]
  intro hlt
  exact False.elim (not_lt_of_ge h hlt)

/-- Adaptive resampling preserves unit total weight $\sum_{i=1}^N w_i = 1$ whenever $N > 0$ and
the pre-resampling weights sum to $1$. -/
theorem sum_seqAdaptiveWeightUpdate {N : ℕ} (hN : 0 < N) (essVal threshold : ℝ)
    {w : Fin N → ℝ} (hw : ∑ i : Fin N, w i = 1) :
    ∑ i : Fin N, seqAdaptiveWeightUpdate essVal threshold w i = 1 := by
  by_cases h : essVal < threshold
  · simp only [seqAdaptiveWeightUpdate_of_lt h, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))
  · have hge : threshold ≤ essVal := le_of_not_gt h
    simp only [seqAdaptiveWeightUpdate_of_ge hge]
    exact hw

/-! ### Replica Exchange SGLD: Finite-Sum and Mini-Batch Potentials -/

/-- A target potential energy with finite-sum structure
$U_M(x) = \frac{1}{L} \sum_{i=1}^L V^i(x)$ over $L$ component potentials $V^1, \dots, V^L$. -/
noncomputable def finiteSumPotential {L : ℕ} (V : Fin L → α → ℝ) (x : α) : ℝ :=
  (L : ℝ)⁻¹ * ∑ i : Fin L, V i x

@[simp, grind =]
theorem finiteSumPotential_def {L : ℕ} (V : Fin L → α → ℝ) (x : α) :
    finiteSumPotential V x = (L : ℝ)⁻¹ * ∑ i : Fin L, V i x := by
  rfl

/-- The shared mini-batch interpolated potential
$U_k^{\mathcal{B}}(x) = (1 - \lambda_k) U_0(x) + \frac{\lambda_k}{|\mathcal{B}|}
\sum_{i \in \mathcal{B}} V^i(x)$ used in Replica Exchange SGLD for a subset
$\mathcal{B} \subseteq \{1, \dots, L\}$. -/
noncomputable def miniBatchPotential {L : ℕ} (U₀ : α → ℝ) (V : Fin L → α → ℝ)
    (lam : ℝ) (B : Finset (Fin L)) (x : α) : ℝ :=
  (1 - lam) * U₀ x + (lam / (B.card : ℝ)) * ∑ i ∈ B, V i x

theorem miniBatchPotential_def {L : ℕ} (U₀ : α → ℝ) (V : Fin L → α → ℝ)
    (lam : ℝ) (B : Finset (Fin L)) (x : α) :
    miniBatchPotential U₀ V lam B x =
      (1 - lam) * U₀ x + (lam / (B.card : ℝ)) * ∑ i ∈ B, V i x := by
  rfl

/-- At pacing parameter $\lambda = 0$, the mini-batch potential equals the exact base potential
$U_0(x)$ for every mini-batch $\mathcal{B}$. -/
@[simp, grind =]
theorem miniBatchPotential_zero {L : ℕ} (U₀ : α → ℝ) (V : Fin L → α → ℝ)
    (B : Finset (Fin L)) (x : α) :
    miniBatchPotential U₀ V 0 B x = U₀ x := by
  simp [miniBatchPotential]

/-- For the full batch $\mathcal{B} = \{1, \dots, L\}$, the mini-batch potential coincides with
the exact interpolated ladder potential `ladderPotential U₀ (finiteSumPotential V) lam`. -/
theorem miniBatchPotential_univ {L : ℕ} (U₀ : α → ℝ) (V : Fin L → α → ℝ)
    (lam : ℝ) (x : α) :
    miniBatchPotential U₀ V lam Finset.univ x =
      ladderPotential U₀ (finiteSumPotential V) lam x := by
  dsimp [miniBatchPotential, ladderPotential, finiteSumPotential]
  rw [Fintype.card_fin]
  ring

/-- Uniform expectation $\binom{L}{b}^{-1} \sum_{|\mathcal{B}| = b} g(\mathcal{B})$ of a batch
functional $g$ over all mini-batches $\mathcal{B} \subseteq \{1, \dots, L\}$ of cardinality $b$. -/
noncomputable def miniBatchAvg (L b : ℕ) (g : Finset (Fin L) → ℝ) : ℝ :=
  ((Nat.choose L b : ℝ))⁻¹ *
    ∑ B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin L)), g B

theorem miniBatchAvg_def (L b : ℕ) (g : Finset (Fin L) → ℝ) :
    miniBatchAvg L b g =
      ((Nat.choose L b : ℝ))⁻¹ *
        ∑ B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin L)), g B := by
  rfl

/-- The number of subsets $\mathcal{B} \subseteq \{1, \dots, L\}$ of size $b$ containing a fixed
index $i$ equals $\binom{L - 1}{b - 1}$ when $0 < b$. -/
private theorem card_powersetCard_filter_mem {L b : ℕ} (hb : 0 < b) (i : Fin L) :
    ({B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin L)) | i ∈ B}).card =
      Nat.choose (L - 1) (b - 1) := by
  have hbij :
      ({B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin L)) | i ∈ B}).card =
        (Finset.powersetCard (b - 1) ((Finset.univ : Finset (Fin L)).erase i)).card := by
    refine Finset.card_bij (fun B _ => B.erase i) ?_ ?_ ?_
    · intro B hB
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hB
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase i hB.1.1, ?_⟩
      rw [Finset.card_erase_of_mem hB.2, hB.1.2]
    · intro B₁ hB₁ B₂ hB₂ hEq
      rw [Finset.mem_filter] at hB₁ hB₂
      rw [← Finset.insert_erase hB₁.2, ← Finset.insert_erase hB₂.2, hEq]
    · intro A hA
      rw [Finset.mem_powersetCard] at hA
      have hiA : i ∉ A := fun hi => (Finset.mem_erase.mp (hA.1 hi)).1 rfl
      refine ⟨insert i A, ?_, Finset.erase_insert hiA⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self i A⟩
      rw [Finset.card_insert_of_notMem hiA, hA.2, Nat.sub_add_cancel hb]
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

/-- Double-sum exchange over uniform mini-batches of size $b$: summing
$\sum_{i \in \mathcal{B}} f_i$ over all subsets $\mathcal{B}$ of size $b$ weights every index
$i \in \{1, \dots, L\}$ equally by $\binom{L - 1}{b - 1}$. -/
theorem sum_powersetCard_sum_eq {L b : ℕ} (hb : 0 < b) (f : Fin L → ℝ) :
    (∑ B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin L)), ∑ i ∈ B, f i) =
      (Nat.choose (L - 1) (b - 1) : ℝ) * ∑ i : Fin L, f i := by
  have hB_eq (B : Finset (Fin L)) :
      (∑ i ∈ B, f i) = ∑ i : Fin L, if i ∈ B then f i else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp
  have hswap :
      (∑ B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin L)), ∑ i ∈ B, f i) =
        ∑ i : Fin L,
          ∑ B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin L)) with i ∈ B, f i := by
    simp_rw [hB_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_const, card_powersetCard_filter_mem hb i, nsmul_eq_mul]

private theorem choose_mul_eq_choose_sub_mul {L b : ℕ} (hb : 0 < b) :
    (Nat.choose L b : ℝ) * (b : ℝ) = (Nat.choose (L - 1) (b - 1) : ℝ) * (L : ℝ) := by
  have h := sum_powersetCard_sum_eq (L := L) hb (fun _ => (1 : ℝ))
  have hlhs :
      (∑ B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin L)), ∑ _i ∈ B, (1 : ℝ)) =
        (Nat.choose L b : ℝ) * (b : ℝ) := by
    have hinner : ∀ B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin L)),
        (∑ _i ∈ B, (1 : ℝ)) = (b : ℝ) := fun B hB => by
      rw [Finset.sum_const, (Finset.mem_powersetCard.mp hB).2, nsmul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hlhs] at h; simpa using h

/-- The uniform mini-batch average of a constant equals that constant whenever $b \le L$. -/
@[simp]
theorem miniBatchAvg_const {L b : ℕ} (hbL : b ≤ L) (c : ℝ) :
    miniBatchAvg L b (fun _ => c) = c := by
  dsimp [miniBatchAvg]
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc]
  have hpos : (Nat.choose L b : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hbL))
  rw [inv_mul_cancel₀ hpos, one_mul]

/-- Linearity of `miniBatchAvg` over addition. -/
theorem miniBatchAvg_add (L b : ℕ) (g₁ g₂ : Finset (Fin L) → ℝ) :
    miniBatchAvg L b (fun B => g₁ B + g₂ B) = miniBatchAvg L b g₁ + miniBatchAvg L b g₂ := by
  dsimp [miniBatchAvg]
  rw [Finset.sum_add_distrib, mul_add]

/-- Linearity of `miniBatchAvg` over subtraction. -/
theorem miniBatchAvg_sub (L b : ℕ) (g₁ g₂ : Finset (Fin L) → ℝ) :
    miniBatchAvg L b (fun B => g₁ B - g₂ B) = miniBatchAvg L b g₁ - miniBatchAvg L b g₂ := by
  dsimp [miniBatchAvg]
  rw [Finset.sum_sub_distrib, mul_sub]

/-- Linearity of `miniBatchAvg` over scalar multiplication. -/
theorem miniBatchAvg_const_mul (L b : ℕ) (c : ℝ) (g : Finset (Fin L) → ℝ) :
    miniBatchAvg L b (fun B => c * g B) = c * miniBatchAvg L b g := by
  dsimp [miniBatchAvg]
  rw [← Finset.mul_sum]
  ring

/-- Monotonicity of `miniBatchAvg`: pointwise inequality over all mini-batches of size $b$ implies
inequality of the uniform mini-batch expectations. -/
theorem miniBatchAvg_mono {L b : ℕ} {g₁ g₂ : Finset (Fin L) → ℝ}
    (h : ∀ B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin L)), g₁ B ≤ g₂ B) :
    miniBatchAvg L b g₁ ≤ miniBatchAvg L b g₂ := by
  dsimp [miniBatchAvg]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (inv_nonneg.mpr (Nat.cast_nonneg _))

private theorem choose_inv_mul_inv_mul_choose_sub {L b : ℕ} (hb : 0 < b) (hbL : b ≤ L) :
    ((Nat.choose L b : ℝ))⁻¹ * ((b : ℝ)⁻¹ * (Nat.choose (L - 1) (b - 1) : ℝ)) = (L : ℝ)⁻¹ := by
  have hL : 0 < L := lt_of_lt_of_le hb hbL
  have hchoose : (Nat.choose L b : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hbL))
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  have hcomb := choose_mul_eq_choose_sub_mul (L := L) hb
  field_simp [hchoose, hb_ne, hL_ne]
  linarith

/-- Averaging the sample mean $|\mathcal{B}|^{-1} \sum_{i \in \mathcal{B}} f_i$ uniformly over all
mini-batches $\mathcal{B} \subseteq \{1, \dots, L\}$ of size $b$ ($0 < b \le L$) yields the exact
population mean $L^{-1} \sum_{i=1}^L f_i$. -/
theorem miniBatchAvg_sampleMean_eq {L b : ℕ} (hb : 0 < b) (hbL : b ≤ L) (f : Fin L → ℝ) :
    miniBatchAvg L b (fun B => (B.card : ℝ)⁻¹ * ∑ i ∈ B, f i) =
      (L : ℝ)⁻¹ * ∑ i : Fin L, f i := by
  dsimp [miniBatchAvg]
  have hcard :
      (∑ B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin L)),
          (B.card : ℝ)⁻¹ * ∑ i ∈ B, f i) =
        (b : ℝ)⁻¹ *
          ∑ B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin L)), ∑ i ∈ B, f i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B hB => ?_
    rw [(Finset.mem_powersetCard.mp hB).2]
  rw [hcard, sum_powersetCard_sum_eq hb]
  calc
    ((Nat.choose L b : ℝ))⁻¹ *
        ((b : ℝ)⁻¹ * ((Nat.choose (L - 1) (b - 1) : ℝ) * ∑ i : Fin L, f i))
      = (((Nat.choose L b : ℝ))⁻¹ * ((b : ℝ)⁻¹ * (Nat.choose (L - 1) (b - 1) : ℝ))) *
          ∑ i : Fin L, f i := by ring
    _ = (L : ℝ)⁻¹ * ∑ i : Fin L, f i := by rw [choose_inv_mul_inv_mul_choose_sub hb hbL]

/-- Exact unbiasedness of the mini-batch potential: for any mini-batch size $0 < b \le L$, the
uniform average of $U_k^{\mathcal{B}}(x)$ over all mini-batches $\mathcal{B}$ of size $b$ equals
the exact interpolated ladder potential $U_k(x) = \lambda U_M(x) + (1 - \lambda) U_0(x)$. -/
theorem avg_miniBatchPotential_eq_ladderPotential {L b : ℕ} (hb : 0 < b) (hbL : b ≤ L)
    (U₀ : α → ℝ) (V : Fin L → α → ℝ) (lam : ℝ) (x : α) :
    miniBatchAvg L b (fun B => miniBatchPotential U₀ V lam B x) =
      ladderPotential U₀ (finiteSumPotential V) lam x := by
  have hdecomp :
      (fun B : Finset (Fin L) => miniBatchPotential U₀ V lam B x) =
        fun B => (1 - lam) * U₀ x + lam * ((B.card : ℝ)⁻¹ * ∑ i ∈ B, V i x) := by
    ext B
    dsimp [miniBatchPotential]
    ring
  rw [hdecomp, miniBatchAvg_add, miniBatchAvg_const hbL, miniBatchAvg_const_mul,
    miniBatchAvg_sampleMean_eq hb hbL]
  dsimp [ladderPotential, finiteSumPotential]
  ring

/-- The stochastic energy difference
$\Delta H_k^{\mathcal{B}} = U_{k-1}^{\mathcal{B}}(x_k) + U_k^{\mathcal{B}}(x_{k-1}) -
U_{k-1}^{\mathcal{B}}(x_{k-1}) - U_k^{\mathcal{B}}(x_k)$ for swapping configurations $x_{k-1}$ and
$x_k$ under a shared mini-batch $\mathcal{B}$. -/
noncomputable def miniBatchSwapEnergyDiff {L : ℕ} (U₀ : α → ℝ) (V : Fin L → α → ℝ)
    (lam_prev lam_curr : ℝ) (B : Finset (Fin L)) (x_prev x_curr : α) : ℝ :=
  ptSwapEnergyDiff (miniBatchPotential U₀ V lam_prev B)
    (miniBatchPotential U₀ V lam_curr B) x_prev x_curr

@[simp, grind =]
theorem miniBatchSwapEnergyDiff_def {L : ℕ} (U₀ : α → ℝ) (V : Fin L → α → ℝ)
    (lam_prev lam_curr : ℝ) (B : Finset (Fin L)) (x_prev x_curr : α) :
    miniBatchSwapEnergyDiff U₀ V lam_prev lam_curr B x_prev x_curr =
      ptSwapEnergyDiff (miniBatchPotential U₀ V lam_prev B)
        (miniBatchPotential U₀ V lam_curr B) x_prev x_curr := by
  rfl

/-- Exact unbiasedness of the mini-batch replica-exchange energy difference: for any mini-batch
size $0 < b \le L$, the uniform average of $\Delta H_k^{\mathcal{B}}$ over all subsets
$\mathcal{B}$ of size $b$ equals the exact full-potential swap energy difference $\Delta H_k$. -/
theorem avg_miniBatchSwapEnergyDiff_eq {L b : ℕ} (hb : 0 < b) (hbL : b ≤ L)
    (U₀ : α → ℝ) (V : Fin L → α → ℝ) (lam_prev lam_curr : ℝ) (x_prev x_curr : α) :
    miniBatchAvg L b
        (fun B => miniBatchSwapEnergyDiff U₀ V lam_prev lam_curr B x_prev x_curr) =
      ptSwapEnergyDiff (ladderPotential U₀ (finiteSumPotential V) lam_prev)
        (ladderPotential U₀ (finiteSumPotential V) lam_curr) x_prev x_curr := by
  dsimp [miniBatchSwapEnergyDiff, ptSwapEnergyDiff]
  rw [miniBatchAvg_sub, miniBatchAvg_sub, miniBatchAvg_add,
    avg_miniBatchPotential_eq_ladderPotential hb hbL,
    avg_miniBatchPotential_eq_ladderPotential hb hbL,
    avg_miniBatchPotential_eq_ladderPotential hb hbL,
    avg_miniBatchPotential_eq_ladderPotential hb hbL]

/-! ### Biasedness of Mini-Batch Metropolis Acceptance vs. Exactness of Jeffreys Flow -/

/-- The mini-batch replica-exchange Metropolis acceptance probability
$\alpha_k^{\mathcal{B}} = \min(1, e^{-\Delta H_k^{\mathcal{B}}})$ in Replica Exchange SGLD. -/
noncomputable def miniBatchSwapAcceptProb {L : ℕ} (U₀ : α → ℝ) (V : Fin L → α → ℝ)
    (lam_prev lam_curr : ℝ) (B : Finset (Fin L)) (x_prev x_curr : α) : ℝ :=
  min 1 (Real.exp (-miniBatchSwapEnergyDiff U₀ V lam_prev lam_curr B x_prev x_curr))

@[simp, grind =]
theorem miniBatchSwapAcceptProb_def {L : ℕ} (U₀ : α → ℝ) (V : Fin L → α → ℝ)
    (lam_prev lam_curr : ℝ) (B : Finset (Fin L)) (x_prev x_curr : α) :
    miniBatchSwapAcceptProb U₀ V lam_prev lam_curr B x_prev x_curr =
      min 1 (Real.exp (-miniBatchSwapEnergyDiff U₀ V lam_prev lam_curr B x_prev x_curr)) := by
  rfl

/-- By convexity of the exponential function, the uniform mini-batch expectation of the
untruncated Boltzmann swap ratio $\exp(-\Delta H_k^{\mathcal{B}})$ systematically overestimates
the exact full-potential ratio $\exp(-\Delta H_k)$. -/
theorem exp_neg_ptSwapEnergyDiff_le_avg_exp_neg_miniBatch {L b : ℕ} (hb : 0 < b) (hbL : b ≤ L)
    (U₀ : α → ℝ) (V : Fin L → α → ℝ) (lam_prev lam_curr : ℝ) (x_prev x_curr : α) :
    Real.exp
        (-ptSwapEnergyDiff (ladderPotential U₀ (finiteSumPotential V) lam_prev)
          (ladderPotential U₀ (finiteSumPotential V) lam_curr) x_prev x_curr) ≤
      miniBatchAvg L b
        (fun B => Real.exp (-miniBatchSwapEnergyDiff U₀ V lam_prev lam_curr B x_prev x_curr)) := by
  let μ := -ptSwapEnergyDiff (ladderPotential U₀ (finiteSumPotential V) lam_prev)
    (ladderPotential U₀ (finiteSumPotential V) lam_curr) x_prev x_curr
  let X : Finset (Fin L) → ℝ :=
    fun B => -miniBatchSwapEnergyDiff U₀ V lam_prev lam_curr B x_prev x_curr
  have havgX : miniBatchAvg L b X = μ := by
    dsimp [X, μ]
    have hneg :
        (fun B => -miniBatchSwapEnergyDiff U₀ V lam_prev lam_curr B x_prev x_curr) =
          fun B => (-1 : ℝ) * miniBatchSwapEnergyDiff U₀ V lam_prev lam_curr B x_prev x_curr := by
      ext B; ring
    rw [hneg, miniBatchAvg_const_mul, avg_miniBatchSwapEnergyDiff_eq hb hbL]
    ring
  have htangent :
      ∀ B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin L)),
        Real.exp μ + Real.exp μ * (X B - μ) ≤ Real.exp (X B) := by
    intro B _
    have h1 : (X B - μ) + 1 ≤ Real.exp (X B - μ) := Real.add_one_le_exp (X B - μ)
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg μ)
    calc
      Real.exp μ + Real.exp μ * (X B - μ)
        = Real.exp μ * ((X B - μ) + 1) := by ring
      _ ≤ Real.exp μ * Real.exp (X B - μ) := h2
      _ = Real.exp (X B) := by
        rw [← Real.exp_add]
        ring_nf
  have hle := miniBatchAvg_mono htangent
  rw [miniBatchAvg_add, miniBatchAvg_const hbL, miniBatchAvg_const_mul,
    miniBatchAvg_sub, miniBatchAvg_const hbL, havgX, sub_self, mul_zero, add_zero] at hle
  exact hle

/-- Strict bias of the mini-batch Metropolis acceptance probability $\alpha_k^{\mathcal{B}}$:
there exist differentiable two-component potentials on $\mathbb{R}$ ($L = 2$) and singleton
mini-batches ($b = 1$) for which the mini-batch energy difference $\Delta H_k^{\mathcal{B}}$ is
strictly unbiased (with mean $0$), yet the average mini-batch acceptance probability is strictly
smaller than the exact full-potential acceptance probability. -/
theorem exists_miniBatchSwapAcceptProb_strict_bias :
    ∃ (U₀ : ℝ → ℝ) (V : Fin 2 → ℝ → ℝ),
      Differentiable ℝ U₀ ∧ (∀ i, Differentiable ℝ (V i)) ∧
      miniBatchAvg 2 1 (fun B => miniBatchSwapEnergyDiff U₀ V 0 1 B 1 0) =
        ptSwapEnergyDiff (ladderPotential U₀ (finiteSumPotential V) 0)
          (ladderPotential U₀ (finiteSumPotential V) 1) 1 0 ∧
      miniBatchAvg 2 1 (fun B => miniBatchSwapAcceptProb U₀ V 0 1 B 1 0) <
        ptSwapAcceptProb (ladderPotential U₀ (finiteSumPotential V) 0)
          (ladderPotential U₀ (finiteSumPotential V) 1) 1 0 := by
  let U₀ : ℝ → ℝ := fun _ => 0
  let V : Fin 2 → ℝ → ℝ := fun i x => if i = 0 then x else -x
  have hdiffV : ∀ i, Differentiable ℝ (V i) := by
    intro i
    by_cases hi : i = 0
    · simp only [V, hi, ↓reduceIte]
      exact differentiable_id
    · simp only [V, hi, ↓reduceIte]
      exact differentiable_neg
  refine ⟨U₀, V, differentiable_const 0, hdiffV,
    avg_miniBatchSwapEnergyDiff_eq (by decide) (by decide) U₀ V 0 1 1 0, ?_⟩
  have hfull :
      ptSwapEnergyDiff (ladderPotential U₀ (finiteSumPotential V) 0)
        (ladderPotential U₀ (finiteSumPotential V) 1) 1 0 = 0 := by
    dsimp [ptSwapEnergyDiff, ladderPotential, finiteSumPotential, U₀, V]
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num
  have hexact :
      ptSwapAcceptProb (ladderPotential U₀ (finiteSumPotential V) 0)
        (ladderPotential U₀ (finiteSumPotential V) 1) 1 0 = 1 := by
    rw [ptSwapAcceptProb_def, hfull, neg_zero, Real.exp_zero, min_self]
  have hpow :
      Finset.powersetCard 1 (Finset.univ : Finset (Fin 2)) =
        {({0} : Finset (Fin 2)), ({1} : Finset (Fin 2))} := by
    decide
  have hne : ({0} : Finset (Fin 2)) ≠ ({1} : Finset (Fin 2)) := by decide
  have hB0 : miniBatchSwapEnergyDiff U₀ V 0 1 {0} 1 0 = 1 := by
    dsimp [miniBatchSwapEnergyDiff, ptSwapEnergyDiff, miniBatchPotential, U₀, V]
    norm_num
  have hB1 : miniBatchSwapEnergyDiff U₀ V 0 1 {1} 1 0 = -1 := by
    dsimp [miniBatchSwapEnergyDiff, ptSwapEnergyDiff, miniBatchPotential, U₀, V]
    norm_num
  have hexp_lt : Real.exp (-1 : ℝ) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  have hexp_gt : (1 : ℝ) ≤ Real.exp (1 : ℝ) := by
    rw [Real.one_le_exp_iff]
    norm_num
  have hacc0 : miniBatchSwapAcceptProb U₀ V 0 1 {0} 1 0 = Real.exp (-1 : ℝ) := by
    rw [miniBatchSwapAcceptProb_def, hB0, min_eq_right (le_of_lt hexp_lt)]
  have hacc1 : miniBatchSwapAcceptProb U₀ V 0 1 {1} 1 0 = 1 := by
    rw [miniBatchSwapAcceptProb_def, hB1, neg_neg, min_eq_left hexp_gt]
  rw [hexact, miniBatchAvg_def, hpow, Finset.sum_pair hne, hacc0, hacc1]
  have hchoose2 : (Nat.choose 2 1 : ℝ) = 2 := by norm_num
  rw [hchoose2]
  linarith

/-- The single-step Jeffreys Flow training integrand evaluated at a base sample $x_0$ and target
reference sample $x_1$ for potentials $U_{\mathrm{prev}}$ and $U_{\mathrm{curr}}$ with weights
$w_0, w_1$. -/
def jeffreysStepSampleIntegrand (U_prev U_curr : α → ℝ) (w₀ w₁ : ℝ)
    (F FInv : α → α) (logJacF logJacFInv : α → ℝ) (x₀ x₁ : α) : ℝ :=
  w₀ * (U_curr (F x₀) - U_prev x₀ - logJacF x₀) +
    w₁ * (U_prev (FInv x₁) - U_curr x₁ - logJacFInv x₁)

@[simp, grind =]
theorem jeffreysStepSampleIntegrand_def (U_prev U_curr : α → ℝ) (w₀ w₁ : ℝ)
    (F FInv : α → α) (logJacF logJacFInv : α → ℝ) (x₀ x₁ : α) :
    jeffreysStepSampleIntegrand U_prev U_curr w₀ w₁ F FInv logJacF logJacFInv x₀ x₁ =
      w₀ * (U_curr (F x₀) - U_prev x₀ - logJacF x₀) +
        w₁ * (U_prev (FInv x₁) - U_curr x₁ - logJacFInv x₁) := by
  rfl

/-- Unbiasedness of the mini-batch Jeffreys Flow training objective: because the single-step
Jeffreys divergence integrand depends affinely on the potential functions $U_{k-1}$ and $U_k$,
averaging the mini-batch Jeffreys integrand over all subsets $\mathcal{B}$ of size $b$
($0 < b \le L$) recovers the exact full-potential Jeffreys integrand without nonlinear bias. -/
theorem avg_miniBatchJeffreysIntegrand_eq_exact {L b : ℕ} (hb : 0 < b) (hbL : b ≤ L)
    (U₀ : α → ℝ) (V : Fin L → α → ℝ) (lam_prev lam_curr w₀ w₁ : ℝ)
    (F FInv : α → α) (logJacF logJacFInv : α → ℝ) (x₀ x₁ : α) :
    miniBatchAvg L b
        (fun B =>
          jeffreysStepSampleIntegrand
            (miniBatchPotential U₀ V lam_prev B)
            (miniBatchPotential U₀ V lam_curr B)
            w₀ w₁ F FInv logJacF logJacFInv x₀ x₁) =
      jeffreysStepSampleIntegrand
        (ladderPotential U₀ (finiteSumPotential V) lam_prev)
        (ladderPotential U₀ (finiteSumPotential V) lam_curr)
        w₀ w₁ F FInv logJacF logJacFInv x₀ x₁ := by
  dsimp [jeffreysStepSampleIntegrand]
  rw [miniBatchAvg_add, miniBatchAvg_const_mul, miniBatchAvg_const_mul,
    miniBatchAvg_sub, miniBatchAvg_sub, miniBatchAvg_sub, miniBatchAvg_sub,
    miniBatchAvg_const hbL, miniBatchAvg_const hbL,
    avg_miniBatchPotential_eq_ladderPotential hb hbL,
    avg_miniBatchPotential_eq_ladderPotential hb hbL,
    avg_miniBatchPotential_eq_ladderPotential hb hbL,
    avg_miniBatchPotential_eq_ladderPotential hb hbL]

/-! ### Residual Matching $L^2$ Surrogate for Log-Importance Weights -/

/-- The pointwise squared residual $(U_k(F_k(x)) - U_{k-1}(x) + \phi(x) - \psi(F_k(x)))^2$ of the
$L^2$ residual matching objective for auxiliary networks $\phi, \psi$. -/
def residualMatchingIntegrand (U_prev U_curr φ ψ : α → ℝ) (F : α → α) (x : α) : ℝ :=
  (U_curr (F x) - U_prev x + φ x - ψ (F x)) ^ 2

@[simp, grind =]
theorem residualMatchingIntegrand_def (U_prev U_curr φ ψ : α → ℝ) (F : α → α) (x : α) :
    residualMatchingIntegrand U_prev U_curr φ ψ F x =
      (U_curr (F x) - U_prev x + φ x - ψ (F x)) ^ 2 := by
  rfl

/-- The residual matching integrand is non-negative everywhere. -/
theorem residualMatchingIntegrand_nonneg (U_prev U_curr φ ψ : α → ℝ) (F : α → α) (x : α) :
    0 ≤ residualMatchingIntegrand U_prev U_curr φ ψ F x :=
  sq_nonneg _

/-- The residual matching integrand at $x$ vanishes if and only if
$\psi(F_k(x)) - \phi(x) = U_k(F_k(x)) - U_{k-1}(x)$. -/
theorem residualMatchingIntegrand_eq_zero_iff (U_prev U_curr φ ψ : α → ℝ) (F : α → α) (x : α) :
    residualMatchingIntegrand U_prev U_curr φ ψ F x = 0 ↔
      ψ (F x) - φ x = U_curr (F x) - U_prev x := by
  rw [residualMatchingIntegrand_def, sq_eq_zero_iff]
  constructor <;> intro h <;> linarith

/-- The literal residual-matching surrogate $\psi(F_k(x)) - \phi(x) - \log |\det \nabla F_k(x)|$
stated in the source paper. At the zero-residual minimizer
$\psi(F_k(x)) - \phi(x) = U_k(F_k(x)) - U_{k-1}(x)$, this expression equals the negation
$-\log w_k(F_k(x))$ of the true single-step log-importance weight. -/
def paperResidualLogWeightSurrogate (φ ψ : α → ℝ) (F : α → α) (logJac : α → ℝ) (x : α) : ℝ :=
  ψ (F x) - φ x - logJac x

@[simp, grind =]
theorem paperResidualLogWeightSurrogate_def (φ ψ : α → ℝ) (F : α → α) (logJac : α → ℝ) (x : α) :
    paperResidualLogWeightSurrogate φ ψ F logJac x = ψ (F x) - φ x - logJac x := by
  rfl

/-- Sign-corrected residual-matching surrogate
$-(\psi(F_k(x)) - \phi(x) - \log |\det \nabla F_k(x)|) =
\phi(x) - \psi(F_k(x)) + \log |\det \nabla F_k(x)|$ for the single-step log-importance weight
$\log w_k(F_k(x)) = -U_k(F_k(x)) + U_{k-1}(x) + \log |\det \nabla F_k(x)|$, repairing the
overall sign of `paperResidualLogWeightSurrogate`. -/
def residualLogWeightSurrogate (φ ψ : α → ℝ) (F : α → α) (logJac : α → ℝ) (x : α) : ℝ :=
  -(ψ (F x) - φ x - logJac x)

@[simp, grind =]
theorem residualLogWeightSurrogate_def (φ ψ : α → ℝ) (F : α → α) (logJac : α → ℝ) (x : α) :
    residualLogWeightSurrogate φ ψ F logJac x = -(ψ (F x) - φ x - logJac x) := by
  rfl

/-- The uniform mini-batch variance of the potential difference
$U_k^{\mathcal{B}}(F_k(x)) - U_{k-1}^{\mathcal{B}}(x)$ around the exact full-potential increment
$U_k(F_k(x)) - U_{k-1}(x)$ over all mini-batches $\mathcal{B} \subseteq \{1, \dots, L\}$ of size
$b$. -/
noncomputable def miniBatchPotentialDiffVar {L : ℕ} (b : ℕ) (U₀ : α → ℝ) (V : Fin L → α → ℝ)
    (lam_prev lam_curr : ℝ) (F : α → α) (x : α) : ℝ :=
  miniBatchAvg L b fun B =>
    ((miniBatchPotential U₀ V lam_curr B (F x) - miniBatchPotential U₀ V lam_prev B x) -
      (ladderPotential U₀ (finiteSumPotential V) lam_curr (F x) -
        ladderPotential U₀ (finiteSumPotential V) lam_prev x)) ^ 2

@[simp, grind =]
theorem miniBatchPotentialDiffVar_def {L : ℕ} (b : ℕ) (U₀ : α → ℝ) (V : Fin L → α → ℝ)
    (lam_prev lam_curr : ℝ) (F : α → α) (x : α) :
    miniBatchPotentialDiffVar b U₀ V lam_prev lam_curr F x =
      miniBatchAvg L b fun B =>
        ((miniBatchPotential U₀ V lam_curr B (F x) - miniBatchPotential U₀ V lam_prev B x) -
          (ladderPotential U₀ (finiteSumPotential V) lam_curr (F x) -
            ladderPotential U₀ (finiteSumPotential V) lam_prev x)) ^ 2 := by
  rfl

/-- Bias-variance decomposition of the mini-batch $L^2$ residual matching objective: averaging
`residualMatchingIntegrand` over all mini-batches $\mathcal{B}$ of size $b$ ($0 < b \le L$)
decomposes into the exact full-potential squared residual plus the $(\phi, \psi)$-independent
mini-batch potential-increment variance `miniBatchPotentialDiffVar`. -/
theorem avg_miniBatch_residualMatchingIntegrand_decomp {L b : ℕ} (hb : 0 < b) (hbL : b ≤ L)
    (U₀ : α → ℝ) (V : Fin L → α → ℝ) (lam_prev lam_curr : ℝ)
    (φ ψ : α → ℝ) (F : α → α) (x : α) :
    miniBatchAvg L b
        (fun B =>
          residualMatchingIntegrand
            (miniBatchPotential U₀ V lam_prev B)
            (miniBatchPotential U₀ V lam_curr B)
            φ ψ F x) =
      residualMatchingIntegrand
        (ladderPotential U₀ (finiteSumPotential V) lam_prev)
        (ladderPotential U₀ (finiteSumPotential V) lam_curr)
        φ ψ F x +
        miniBatchPotentialDiffVar b U₀ V lam_prev lam_curr F x := by
  let U_prev := ladderPotential U₀ (finiteSumPotential V) lam_prev
  let U_curr := ladderPotential U₀ (finiteSumPotential V) lam_curr
  let ΔU_B := fun B =>
    miniBatchPotential U₀ V lam_curr B (F x) - miniBatchPotential U₀ V lam_prev B x
  let ΔU := U_curr (F x) - U_prev x
  have havgΔ : miniBatchAvg L b ΔU_B = ΔU := by
    dsimp [ΔU_B, ΔU, U_prev, U_curr]
    rw [miniBatchAvg_sub, avg_miniBatchPotential_eq_ladderPotential hb hbL,
      avg_miniBatchPotential_eq_ladderPotential hb hbL]
  let r := ΔU + φ x - ψ (F x)
  have hexpand :
      (fun B =>
        residualMatchingIntegrand
          (miniBatchPotential U₀ V lam_prev B)
          (miniBatchPotential U₀ V lam_curr B)
          φ ψ F x) =
        fun B => r ^ 2 + (ΔU_B B - ΔU) ^ 2 + (2 * r) * (ΔU_B B - ΔU) := by
    ext B
    dsimp [residualMatchingIntegrand, r, ΔU_B, ΔU, U_prev, U_curr]
    ring
  rw [hexpand, miniBatchAvg_add, miniBatchAvg_add, miniBatchAvg_const hbL,
    miniBatchAvg_const_mul, miniBatchAvg_sub, miniBatchAvg_const hbL, havgΔ,
    sub_self, mul_zero, add_zero]
  rfl

/-- The uniform mini-batch expectation of `residualMatchingIntegrand` is bounded below by the
$(\phi, \psi)$-independent mini-batch potential-increment variance `miniBatchPotentialDiffVar`. -/
theorem le_avg_miniBatch_residualMatchingIntegrand {L b : ℕ} (hb : 0 < b) (hbL : b ≤ L)
    (U₀ : α → ℝ) (V : Fin L → α → ℝ) (lam_prev lam_curr : ℝ)
    (φ ψ : α → ℝ) (F : α → α) (x : α) :
    miniBatchPotentialDiffVar b U₀ V lam_prev lam_curr F x ≤
      miniBatchAvg L b
        (fun B =>
          residualMatchingIntegrand
            (miniBatchPotential U₀ V lam_prev B)
            (miniBatchPotential U₀ V lam_curr B)
            φ ψ F x) := by
  rw [avg_miniBatch_residualMatchingIntegrand_decomp hb hbL]
  linarith [residualMatchingIntegrand_nonneg
    (ladderPotential U₀ (finiteSumPotential V) lam_prev)
    (ladderPotential U₀ (finiteSumPotential V) lam_curr) φ ψ F x]

/-- The uniform mini-batch expectation of `residualMatchingIntegrand` attains its global minimum
over $(\phi, \psi)$ at $x$ if and only if
$\psi(F_k(x)) - \phi(x) = U_k(F_k(x)) - U_{k-1}(x)$. -/
theorem avg_miniBatch_residualMatchingIntegrand_eq_min_iff {L b : ℕ} (hb : 0 < b) (hbL : b ≤ L)
    (U₀ : α → ℝ) (V : Fin L → α → ℝ) (lam_prev lam_curr : ℝ)
    (φ ψ : α → ℝ) (F : α → α) (x : α) :
    miniBatchAvg L b
        (fun B =>
          residualMatchingIntegrand
            (miniBatchPotential U₀ V lam_prev B)
            (miniBatchPotential U₀ V lam_curr B)
            φ ψ F x) =
      miniBatchPotentialDiffVar b U₀ V lam_prev lam_curr F x ↔
      ψ (F x) - φ x =
        ladderPotential U₀ (finiteSumPotential V) lam_curr (F x) -
          ladderPotential U₀ (finiteSumPotential V) lam_prev x := by
  rw [avg_miniBatch_residualMatchingIntegrand_decomp hb hbL, add_eq_right,
    residualMatchingIntegrand_eq_zero_iff]

/-- At any state $x$ where the exact full-potential $L^2$ residual matching objective vanishes,
the literal paper surrogate `paperResidualLogWeightSurrogate` equals the negation of the exact
single-step log-importance weight $-U_k(F_k(x)) + U_{k-1}(x) + \log |\det \nabla F_k(x)|$. -/
theorem paperResidualLogWeightSurrogate_eq_neg_exact_of_opt {U_prev U_curr φ ψ : α → ℝ}
    {F : α → α} {logJac : α → ℝ} {x : α}
    (hopt : residualMatchingIntegrand U_prev U_curr φ ψ F x = 0) :
    paperResidualLogWeightSurrogate φ ψ F logJac x =
      -(-U_curr (F x) + U_prev x + logJac x) := by
  have hdiff := (residualMatchingIntegrand_eq_zero_iff U_prev U_curr φ ψ F x).mp hopt
  dsimp [paperResidualLogWeightSurrogate]
  linarith

/-- Concrete counterexample on $\mathbb{R}$ showing that `paperResidualLogWeightSurrogate` fails
to recover the exact log-importance weight at the zero-residual minimizer (evaluating to $+1$
instead of $-1$), while the sign-corrected `residualLogWeightSurrogate` recovers it exactly. -/
theorem exists_paperResidualLogWeightSurrogate_ne_exact_of_opt :
    ∃ (U_prev U_curr φ ψ F logJac : ℝ → ℝ) (x : ℝ),
      Differentiable ℝ U_prev ∧ Differentiable ℝ U_curr ∧
      Differentiable ℝ φ ∧ Differentiable ℝ ψ ∧ Differentiable ℝ F ∧
      (∀ y, logJac y = Real.log |(fderiv ℝ F y).det|) ∧
      residualMatchingIntegrand U_prev U_curr φ ψ F x = 0 ∧
      paperResidualLogWeightSurrogate φ ψ F logJac x ≠
        -U_curr (F x) + U_prev x + logJac x ∧
      residualLogWeightSurrogate φ ψ F logJac x =
        -U_curr (F x) + U_prev x + logJac x := by
  refine ⟨fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 1, id, fun _ => 0, 0,
    differentiable_const 0, differentiable_const 1, differentiable_const 0,
    differentiable_const 1, differentiable_id, ?_, ?_, ?_, ?_⟩
  · intro y
    rw [fderiv_id]
    simp [ContinuousLinearMap.det]
  · simp [residualMatchingIntegrand]
  · simp [paperResidualLogWeightSurrogate]
    norm_num
  · simp [residualLogWeightSurrogate]

/-- At any state $x$ where the exact full-potential $L^2$ residual matching objective vanishes,
the sign-corrected `residualLogWeightSurrogate` recovers the exact full-potential single-step
log-importance weight $-U_k(F_k(x)) + U_{k-1}(x) + \log |\det \nabla F_k(x)|$. -/
theorem residualLogWeightSurrogate_eq_exact_of_opt {U_prev U_curr φ ψ : α → ℝ}
    {F : α → α} {logJac : α → ℝ} {x : α}
    (hopt : residualMatchingIntegrand U_prev U_curr φ ψ F x = 0) :
    residualLogWeightSurrogate φ ψ F logJac x =
      -U_curr (F x) + U_prev x + logJac x := by
  have hdiff := (residualMatchingIntegrand_eq_zero_iff U_prev U_curr φ ψ F x).mp hopt
  dsimp [residualLogWeightSurrogate]
  linarith

/-- The Stochastic Variance-Reduced Gradient (SVRG) control-variate estimator
$|\mathcal{B}|^{-1} \sum_{i \in \mathcal{B}} (g^i(x) - g^i(x_{\mathrm{ref}})) +
L^{-1} \sum_{i=1}^L g^i(x_{\mathrm{ref}})$ anchored at a reference state $x_{\mathrm{ref}}$ for
Monte Carlo rejuvenation in finite-sum potential models. -/
noncomputable def reSGLDSvrgEstimator {L : ℕ} (g : Fin L → α → ℝ)
    (B : Finset (Fin L)) (x_ref x : α) : ℝ :=
  (B.card : ℝ)⁻¹ * (∑ i ∈ B, (g i x - g i x_ref)) + finiteSumPotential g x_ref

theorem reSGLDSvrgEstimator_def {L : ℕ} (g : Fin L → α → ℝ)
    (B : Finset (Fin L)) (x_ref x : α) :
    reSGLDSvrgEstimator g B x_ref x =
      (B.card : ℝ)⁻¹ * (∑ i ∈ B, (g i x - g i x_ref)) + finiteSumPotential g x_ref := by rfl

/-- At the anchor point $x = x_{\mathrm{ref}}$, the SVRG estimator equals the exact full-sum value
`finiteSumPotential g x_ref` identically for every mini-batch $\mathcal{B}$ (zero variance). -/
@[simp, grind =]
theorem reSGLDSvrgEstimator_self {L : ℕ} (g : Fin L → α → ℝ)
    (B : Finset (Fin L)) (x_ref : α) :
    reSGLDSvrgEstimator g B x_ref x_ref = finiteSumPotential g x_ref := by
  simp [reSGLDSvrgEstimator]

/-- For any mini-batch size $0 < b \le L$ and any reference anchor $x_{\mathrm{ref}}$, the uniform
mini-batch average of `reSGLDSvrgEstimator` is an exact unbiased estimator of
`finiteSumPotential g x`. -/
theorem avg_reSGLDSvrgEstimator_eq_finiteSum {L b : ℕ} (hb : 0 < b) (hbL : b ≤ L)
    (g : Fin L → α → ℝ) (x_ref x : α) :
    miniBatchAvg L b (fun B => reSGLDSvrgEstimator g B x_ref x) =
      finiteSumPotential g x := by
  dsimp [reSGLDSvrgEstimator]
  rw [miniBatchAvg_add, miniBatchAvg_const hbL,
    miniBatchAvg_sampleMean_eq hb hbL (fun i => g i x - g i x_ref)]
  dsimp [finiteSumPotential]
  rw [Finset.sum_sub_distrib]
  ring

/-- Uniform expectation $\binom{L}{b}^{-1} \sum_{|\mathcal{B}| = b} g(\mathcal{B})$ of a
vector-valued batch functional $g$ in an arbitrary real vector space $E$. -/
noncomputable def miniBatchAvgVec {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L b : ℕ) (g : Finset (Fin L) → E) : E :=
  ((Nat.choose L b : ℝ))⁻¹ •
    ∑ B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin L)), g B

theorem miniBatchAvgVec_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L b : ℕ) (g : Finset (Fin L) → E) :
    miniBatchAvgVec L b g =
      ((Nat.choose L b : ℝ))⁻¹ •
        ∑ B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin L)), g B := by rfl

/-- The uniform vector-valued mini-batch average of a constant equals that constant when
$b \le L$. -/
@[simp]
theorem miniBatchAvgVec_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L b : ℕ} (hbL : b ≤ L) (c : E) :
    miniBatchAvgVec L b (fun _ => c) = c := by
  dsimp [miniBatchAvgVec]
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hpos : (Nat.choose L b : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hbL))
  rw [inv_mul_cancel₀ hpos, one_smul]

/-- Linearity of `miniBatchAvgVec` over addition. -/
theorem miniBatchAvgVec_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L b : ℕ) (g₁ g₂ : Finset (Fin L) → E) :
    miniBatchAvgVec L b (fun B => g₁ B + g₂ B) =
      miniBatchAvgVec L b g₁ + miniBatchAvgVec L b g₂ := by
  dsimp [miniBatchAvgVec]
  rw [Finset.sum_add_distrib, smul_add]

private theorem sum_powersetCard_sum_vec_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L b : ℕ} (hb : 0 < b) (f : Fin L → E) :
    (∑ B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin L)), ∑ i ∈ B, f i) =
      (Nat.choose (L - 1) (b - 1) : ℝ) • ∑ i : Fin L, f i := by
  have hB_eq (B : Finset (Fin L)) :
      (∑ i ∈ B, f i) = ∑ i : Fin L, if i ∈ B then f i else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext i; simp
  have hswap :
      (∑ B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin L)), ∑ i ∈ B, f i) =
        ∑ i : Fin L,
          ∑ B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin L)) with i ∈ B, f i := by
    simp_rw [hB_eq]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (Finset.sum_filter ..).symm
  rw [hswap, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_const, card_powersetCard_filter_mem hb i, Nat.cast_smul_eq_nsmul ℝ]

/-- Averaging the vector-valued sample mean $|\mathcal{B}|^{-1} \sum_{i \in \mathcal{B}} f_i$
over all mini-batches of size $b$ ($0 < b \le L$) yields the exact population mean. -/
theorem miniBatchAvgVec_sampleMean_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L b : ℕ} (hb : 0 < b) (hbL : b ≤ L) (f : Fin L → E) :
    miniBatchAvgVec L b (fun B => (B.card : ℝ)⁻¹ • ∑ i ∈ B, f i) =
      (L : ℝ)⁻¹ • ∑ i : Fin L, f i := by
  dsimp [miniBatchAvgVec]
  have hcard :
      (∑ B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin L)),
          (B.card : ℝ)⁻¹ • ∑ i ∈ B, f i) =
        (b : ℝ)⁻¹ •
          ∑ B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin L)), ∑ i ∈ B, f i := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun B hB => by rw [(Finset.mem_powersetCard.mp hB).2]
  rw [hcard, sum_powersetCard_sum_vec_eq hb, smul_smul, smul_smul, mul_assoc,
    choose_inv_mul_inv_mul_choose_sub hb hbL]

/-- Finite-sum average $L^{-1} \sum_{i=1}^L g^i(x)$ of a family of vector-valued component maps
(such as potential gradients $\nabla V^i(x)$ in $\mathbb{R}^d$). -/
noncomputable def finiteSumVec {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L : ℕ} (g : Fin L → α → E) (x : α) : E :=
  (L : ℝ)⁻¹ • ∑ i : Fin L, g i x

@[simp, grind =]
theorem finiteSumVec_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L : ℕ} (g : Fin L → α → E) (x : α) :
    finiteSumVec g x = (L : ℝ)⁻¹ • ∑ i : Fin L, g i x := by rfl

/-- Vector-valued SVRG control-variate estimator
$|\mathcal{B}|^{-1} \sum_{i \in \mathcal{B}} (g^i(x) - g^i(x_{\mathrm{ref}})) +
L^{-1} \sum_{i=1}^L g^i(x_{\mathrm{ref}})$ in an arbitrary real vector space $E$. -/
noncomputable def reSGLDSvrgGradEstimator {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L : ℕ} (g : Fin L → α → E) (B : Finset (Fin L)) (x_ref x : α) : E :=
  (B.card : ℝ)⁻¹ • (∑ i ∈ B, (g i x - g i x_ref)) + finiteSumVec g x_ref

theorem reSGLDSvrgGradEstimator_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L : ℕ} (g : Fin L → α → E) (B : Finset (Fin L)) (x_ref x : α) :
    reSGLDSvrgGradEstimator g B x_ref x =
      (B.card : ℝ)⁻¹ • (∑ i ∈ B, (g i x - g i x_ref)) + finiteSumVec g x_ref := by rfl

/-- At the anchor point $x = x_{\mathrm{ref}}$, `reSGLDSvrgGradEstimator` equals the exact
full-sum vector `finiteSumVec g x_ref` identically for every mini-batch $\mathcal{B}$. -/
@[simp, grind =]
theorem reSGLDSvrgGradEstimator_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L : ℕ} (g : Fin L → α → E) (B : Finset (Fin L)) (x_ref : α) :
    reSGLDSvrgGradEstimator g B x_ref x_ref = finiteSumVec g x_ref := by
  simp [reSGLDSvrgGradEstimator]

/-- For any mini-batch size $0 < b \le L$ and any reference anchor $x_{\mathrm{ref}}$, the uniform
mini-batch average of `reSGLDSvrgGradEstimator` in an arbitrary real vector space $E$ is an exact
unbiased estimator of `finiteSumVec g x`. -/
theorem avg_reSGLDSvrgGradEstimator_eq_finiteSum {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L b : ℕ} (hb : 0 < b) (hbL : b ≤ L) (g : Fin L → α → E) (x_ref x : α) :
    miniBatchAvgVec L b (fun B => reSGLDSvrgGradEstimator g B x_ref x) =
      finiteSumVec g x := by
  dsimp [reSGLDSvrgGradEstimator]
  rw [miniBatchAvgVec_add, miniBatchAvgVec_const hbL,
    miniBatchAvgVec_sampleMean_eq hb hbL (fun i => g i x - g i x_ref)]
  dsimp [finiteSumVec]
  rw [Finset.sum_sub_distrib, smul_sub, sub_add_cancel]

end Papers.arxiv_2604_05303
