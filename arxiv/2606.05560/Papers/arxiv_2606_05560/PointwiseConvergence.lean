module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuo Matsubara, Peiwen Jiang, Minh-Ngoc
   Tran, Wilson Ye Chen, "Wasserstein Exponential Smoothing for Distributional Time Series
   Forecasting", arXiv:2606.05560 (v2), https://arxiv.org/abs/2606.05560. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.StochasticEquicontinuity
public import Papers.arxiv_2606_05560.Moments

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Minimum Wasserstein Estimator and Pointwise Convergence of Predictive Loss

Formalization of the Minimum Wasserstein Estimator (`\label{def:minimum_Wasserstein_estimator}`,
Section 3.3), the quadratic loss decomposition (Appendix C.4), and pointwise convergence in
probability of the empirical Wasserstein prediction loss (`\label{thm:pointwise_convergence}`,
Section 4.2, proof in `\label{apx:proof_pointwise_convergence}`, Appendix C.4) of Takuo
Matsubara, Peiwen Jiang, Minh-Ngoc Tran, and Wilson Ye Chen (`arXiv:2606.05560v2`).

## Main declarations

* `Papers.arxiv_2606_05560.wesPredictiveLoss` and
  `Papers.arxiv_2606_05560.wesPredictiveLoss_eq_sum_norm_sq`: empirical one-step-ahead squared
  Wasserstein prediction loss $L_T(\theta) = \frac{1}{T} \sum_{t=0}^{T-1} W_2^2(\mu_t^\theta,
  \nu_{t+1})$ and its quantile $L^2((0, 1))$ norm representation (`\label{eq:W2_loss}`).
* `Papers.arxiv_2606_05560.IsMinimumWassersteinEstimatorOn` and
  `Papers.arxiv_2606_05560.IsMinimumWassersteinEstimator`: Minimum Wasserstein Estimator
  predicates over a subset $K \subseteq \mathbb{R}$ and over $(0, 1)$
  (`\label{def:minimum_Wasserstein_estimator}`).
* `Papers.arxiv_2606_05560.wesLossTermA`, `Papers.arxiv_2606_05560.wesLossTermB`,
  `Papers.arxiv_2606_05560.wesLossTermC`, and
  `Papers.arxiv_2606_05560.wesPredictiveLoss_eq_quadratic`: quadratic decomposition
  $L_T(\theta) = A_T(\theta)(\theta - \theta_*)^2 + 2 B_T(\theta)(\theta - \theta_*) + C_T(\theta)$.
* `Papers.arxiv_2606_05560.WesStandingAssumption.tendstoInMeasure_wesLossTermA`,
  `Papers.arxiv_2606_05560.WesStandingAssumption.tendstoInMeasure_wesLossTermB`, and
  `Papers.arxiv_2606_05560.WesStandingAssumption.tendstoInMeasure_wesLossTermC`: convergence in
  probability of $A_T(\theta) \to C_\infty / (\theta(2 - \theta))$, $B_T(\theta) \to 0$, and
  $C_T(\theta) \to C_\infty$ (`\label{apx:proof_A_T_convergence}`,
  `\label{apx:proof_B_T_convergence}`, `\label{apx:proof_C_T_convergence}`).
* `Papers.arxiv_2606_05560.wesLimitLoss` and
  `Papers.arxiv_2606_05560.WesStandingAssumption.tendstoInMeasure_wesPredictiveLoss`:
  pointwise convergence $L_T(\theta) \overset{p}{\longrightarrow} L_\infty(\theta) :=
  \frac{C_\infty}{\theta(2 - \theta)}(\theta - \theta_*)^2 + C_\infty$
  (`\label{thm:pointwise_convergence}`), taking the Cesàro limit `hcesaro` explicitly (in v2,
  Assumption 1 explicitly assumes $(1/T)\sum_{t=1}^T \sigma_t^2 \to \bar{\sigma}^2 > 0$, while
  Appendices C.4.1 and C.4.3 retain leftover v1 prose; see `README.md#formalization-notes`).

## Source correspondence

From `{main.tex,appendix.tex}` (`arXiv:2606.05560v2`):

* Section 3.3 (`\label{def:minimum_Wasserstein_estimator}`):
  `Papers.arxiv_2606_05560.wesPredictiveLoss`,
  `Papers.arxiv_2606_05560.IsMinimumWassersteinEstimatorOn`,
  `Papers.arxiv_2606_05560.IsMinimumWassersteinEstimator`.
* Section 3.3, Appendix A.2 (`\label{eq:W2_loss}`):
  `Papers.arxiv_2606_05560.wesPredictiveLoss_eq_sum_norm_sq`.
* Appendix C.4:
  `Papers.arxiv_2606_05560.wesLossTermA`, `Papers.arxiv_2606_05560.wesLossTermB`,
  `Papers.arxiv_2606_05560.wesLossTermC`,
  `Papers.arxiv_2606_05560.wesPredictiveLoss_eq_quadratic`.
* Appendix C.4.1 (`\label{apx:proof_A_T_convergence}`):
  `Papers.arxiv_2606_05560.WesStandingAssumption.tendstoInMeasure_wesLossTermA_sub_cesaro`,
  `Papers.arxiv_2606_05560.tendsto_cesaro_residualCumulativeSecondMoment`,
  `Papers.arxiv_2606_05560.WesStandingAssumption.tendstoInMeasure_wesLossTermA`.
* Appendix C.4.2 (`\label{apx:proof_B_T_convergence}`):
  `Papers.arxiv_2606_05560.WesStandingAssumption.tendstoInMeasure_wesLossTermB`.
* Appendix C.4.3 (`\label{apx:proof_C_T_convergence}`):
  `Papers.arxiv_2606_05560.WesStandingAssumption.tendstoInMeasure_wesLossTermC_sub_cesaro`,
  `Papers.arxiv_2606_05560.WesStandingAssumption.tendstoInMeasure_wesLossTermC`.
* Section 4.2, Appendix C.4 (`\label{thm:pointwise_convergence}`,
  `\label{apx:proof_pointwise_convergence}`):
  `Papers.arxiv_2606_05560.wesLimitLoss`,
  `Papers.arxiv_2606_05560.WesStandingAssumption.tendstoInMeasure_wesPredictiveLoss`.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2606_05560

/-! ### 1. Minimum Wasserstein Estimator and Quadratic Loss Decomposition -/

/-- Empirical one-step-ahead squared Wasserstein prediction loss
$L_T(\theta, \omega) := \frac{1}{T} \sum_{t=0}^{T-1} W_2^2(\mu_t^\theta(\omega),
\nu_{t+1}(\omega))$ (`0` when `T = 0`) (`\label{def:minimum_Wasserstein_estimator}`,
`main.tex:455`). -/
def wesPredictiveLoss {Ω : Type*} (μ₀_theta : TauCeti.WassersteinSpace 2 ℝ)
    (ν : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ) (θ : ℝ) (T : ℕ) (ω : Ω) : ℝ :=
  if T = 0 then 0
  else (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
    dist (wesFilter μ₀_theta θ (fun k ↦ ν k ω) t) (ν (t + 1) ω) ^ 2

theorem wesPredictiveLoss_def {Ω : Type*} (μ₀_theta : TauCeti.WassersteinSpace 2 ℝ)
    (ν : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ) (θ : ℝ) (T : ℕ) (ω : Ω) :
    wesPredictiveLoss μ₀_theta ν θ T ω =
      if T = 0 then 0
      else (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        dist (wesFilter μ₀_theta θ (fun k ↦ ν k ω) t) (ν (t + 1) ω) ^ 2 := by
  unfold wesPredictiveLoss
  rfl

/-- Unfolding of `wesPredictiveLoss` for `T = 0`. -/
@[simp]
theorem wesPredictiveLoss_zero {Ω : Type*} (μ₀_theta : TauCeti.WassersteinSpace 2 ℝ)
    (ν : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ) (θ : ℝ) (ω : Ω) :
    wesPredictiveLoss μ₀_theta ν θ 0 ω = 0 := by
  simp [wesPredictiveLoss]

/-- Unfolding of `wesPredictiveLoss` for `T ≥ 1`. -/
theorem wesPredictiveLoss_of_pos {Ω : Type*} (μ₀_theta : TauCeti.WassersteinSpace 2 ℝ)
    (ν : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ) (θ : ℝ) {T : ℕ} (hT : 0 < T) (ω : Ω) :
    wesPredictiveLoss μ₀_theta ν θ T ω =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        dist (wesFilter μ₀_theta θ (fun k ↦ ν k ω) t) (ν (t + 1) ω) ^ 2 := by
  simp [wesPredictiveLoss, hT.ne']

/-- Quantile $L^2((0, 1))$ representation of the empirical Wasserstein prediction loss
(`main.tex:463`, `appendix.tex:119`): for `T ≥ 1`,
$L_T(\theta, \omega) = \frac{1}{T} \sum_{t=0}^{T-1} \|U_t^\theta(\omega) - V_{t+1}(\omega)\|_2^2$.
-/
theorem wesPredictiveLoss_eq_sum_norm_sq {Ω : Type*} (μ₀_theta : TauCeti.WassersteinSpace 2 ℝ)
    (ν : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ) (θ : ℝ) {T : ℕ} (hT : 0 < T) (ω : Ω) :
    wesPredictiveLoss μ₀_theta ν θ T ω =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ‖TauCeti.WassersteinSpace.quantileLp (wesFilter μ₀_theta θ (fun k ↦ ν k ω) t) -
          TauCeti.WassersteinSpace.quantileLp (ν (t + 1) ω)‖ ^ 2 := by
  rw [wesPredictiveLoss_of_pos μ₀_theta ν θ hT ω]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← TauCeti.WassersteinSpace.dist_quantileLp, dist_eq_norm]

/-- Predicate stating that `θ_hat : Ω → ℝ` is a Minimum Wasserstein Estimator on `K : Set ℝ` at
horizon `T` (`\label{def:minimum_Wasserstein_estimator}`, `main.tex:455, 586`). -/
def IsMinimumWassersteinEstimatorOn {Ω : Type*} (μ₀_theta : TauCeti.WassersteinSpace 2 ℝ)
    (ν : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ) (K : Set ℝ) (T : ℕ) (θ_hat : Ω → ℝ) : Prop :=
  ∀ ω, θ_hat ω ∈ K ∧
    ∀ θ ∈ K, wesPredictiveLoss μ₀_theta ν (θ_hat ω) T ω ≤ wesPredictiveLoss μ₀_theta ν θ T ω

@[simp]
theorem isMinimumWassersteinEstimatorOn_iff {Ω : Type*}
    (μ₀_theta : TauCeti.WassersteinSpace 2 ℝ)
    (ν : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ) (K : Set ℝ) (T : ℕ) (θ_hat : Ω → ℝ) :
    IsMinimumWassersteinEstimatorOn μ₀_theta ν K T θ_hat ↔
      ∀ ω, θ_hat ω ∈ K ∧
        ∀ θ ∈ K, wesPredictiveLoss μ₀_theta ν (θ_hat ω) T ω ≤
          wesPredictiveLoss μ₀_theta ν θ T ω := by
  unfold IsMinimumWassersteinEstimatorOn
  rfl

/-- Predicate stating that `θ_hat : Ω → ℝ` is a Minimum Wasserstein Estimator over `(0, 1)` at
horizon `T` (`\label{def:minimum_Wasserstein_estimator}`, `main.tex:455`). -/
def IsMinimumWassersteinEstimator {Ω : Type*} (μ₀_theta : TauCeti.WassersteinSpace 2 ℝ)
    (ν : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ) (T : ℕ) (θ_hat : Ω → ℝ) : Prop :=
  IsMinimumWassersteinEstimatorOn μ₀_theta ν (Ioo (0 : ℝ) 1) T θ_hat

theorem isMinimumWassersteinEstimator_def {Ω : Type*}
    (μ₀_theta : TauCeti.WassersteinSpace 2 ℝ)
    (ν : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ) (T : ℕ) (θ_hat : Ω → ℝ) :
    IsMinimumWassersteinEstimator μ₀_theta ν T θ_hat ↔
      IsMinimumWassersteinEstimatorOn μ₀_theta ν (Ioo (0 : ℝ) 1) T θ_hat := by
  unfold IsMinimumWassersteinEstimator
  rfl

@[simp]
theorem isMinimumWassersteinEstimator_iff {Ω : Type*}
    (μ₀_theta : TauCeti.WassersteinSpace 2 ℝ)
    (ν : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ) (T : ℕ) (θ_hat : Ω → ℝ) :
    IsMinimumWassersteinEstimator μ₀_theta ν T θ_hat ↔
      ∀ ω, θ_hat ω ∈ Ioo (0 : ℝ) 1 ∧
        ∀ θ ∈ Ioo (0 : ℝ) 1, wesPredictiveLoss μ₀_theta ν (θ_hat ω) T ω ≤
          wesPredictiveLoss μ₀_theta ν θ T ω := by
  rw [isMinimumWassersteinEstimator_def, isMinimumWassersteinEstimatorOn_iff]

/-- Quadratic coefficient
$A_T(\theta, \omega) := \frac{1}{T} \sum_{t=0}^{T-1} \|G_t^\theta(\omega)\|_2^2$
(`appendix.tex:499`). -/
def wesLossTermA {Ω : Type*} (μ ν : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ)
    (θ : ℝ) (T : ℕ) (ω : Ω) : ℝ :=
  if T = 0 then 0
  else (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖quantileResidualCumulative μ ν θ t ω‖ ^ 2

theorem wesLossTermA_def {Ω : Type*} (μ ν : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ)
    (θ : ℝ) (T : ℕ) (ω : Ω) :
    wesLossTermA μ ν θ T ω =
      if T = 0 then 0
      else (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖quantileResidualCumulative μ ν θ t ω‖ ^ 2 := by
  unfold wesLossTermA
  rfl

@[simp]
theorem wesLossTermA_zero {Ω : Type*} (μ ν : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ)
    (θ : ℝ) (ω : Ω) :
    wesLossTermA μ ν θ 0 ω = 0 := by
  simp [wesLossTermA]

theorem wesLossTermA_of_pos {Ω : Type*} (μ ν : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ)
    (θ : ℝ) {T : ℕ} (hT : 0 < T) (ω : Ω) :
    wesLossTermA μ ν θ T ω =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖quantileResidualCumulative μ ν θ t ω‖ ^ 2 := by
  simp [wesLossTermA, hT.ne']

/-- Linear cross-term $B_T(\theta, \omega) := \frac{1}{T} \sum_{t=0}^{T-1}
\langle G_t^\theta(\omega), (1 - \theta)^t \Delta_0 - F_{t+1}(\omega) \rangle_2$
(`appendix.tex:499`). -/
def wesLossTermB {Ω : Type*} (μ₀ μ₀_theta : TauCeti.WassersteinSpace 2 ℝ)
    (μ ν : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ) (θ : ℝ) (T : ℕ) (ω : Ω) : ℝ :=
  if T = 0 then 0
  else (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
    @inner ℝ QuantileL2 _ (quantileResidualCumulative μ ν θ t ω)
      ((1 - θ) ^ t • (TauCeti.WassersteinSpace.quantileLp μ₀_theta -
        TauCeti.WassersteinSpace.quantileLp μ₀) - quantileResidualLp μ ν (t + 1) ω)

theorem wesLossTermB_def {Ω : Type*} (μ₀ μ₀_theta : TauCeti.WassersteinSpace 2 ℝ)
    (μ ν : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ) (θ : ℝ) (T : ℕ) (ω : Ω) :
    wesLossTermB μ₀ μ₀_theta μ ν θ T ω =
      if T = 0 then 0
      else (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        @inner ℝ QuantileL2 _ (quantileResidualCumulative μ ν θ t ω)
          ((1 - θ) ^ t • (TauCeti.WassersteinSpace.quantileLp μ₀_theta -
            TauCeti.WassersteinSpace.quantileLp μ₀) - quantileResidualLp μ ν (t + 1) ω) := by
  unfold wesLossTermB
  rfl

@[simp]
theorem wesLossTermB_zero {Ω : Type*} (μ₀ μ₀_theta : TauCeti.WassersteinSpace 2 ℝ)
    (μ ν : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ) (θ : ℝ) (ω : Ω) :
    wesLossTermB μ₀ μ₀_theta μ ν θ 0 ω = 0 := by
  simp [wesLossTermB]

theorem wesLossTermB_of_pos {Ω : Type*} (μ₀ μ₀_theta : TauCeti.WassersteinSpace 2 ℝ)
    (μ ν : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ) (θ : ℝ) {T : ℕ} (hT : 0 < T) (ω : Ω) :
    wesLossTermB μ₀ μ₀_theta μ ν θ T ω =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        @inner ℝ QuantileL2 _ (quantileResidualCumulative μ ν θ t ω)
          ((1 - θ) ^ t • (TauCeti.WassersteinSpace.quantileLp μ₀_theta -
            TauCeti.WassersteinSpace.quantileLp μ₀) - quantileResidualLp μ ν (t + 1) ω) := by
  simp [wesLossTermB, hT.ne']

/-- Constant residual term $C_T(\theta, \omega) := \frac{1}{T} \sum_{t=0}^{T-1}
\|(1 - \theta)^t \Delta_0 - F_{t+1}(\omega)\|_2^2$ (`appendix.tex:500`). -/
def wesLossTermC {Ω : Type*} (μ₀ μ₀_theta : TauCeti.WassersteinSpace 2 ℝ)
    (μ ν : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ) (θ : ℝ) (T : ℕ) (ω : Ω) : ℝ :=
  if T = 0 then 0
  else (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
    ‖(1 - θ) ^ t • (TauCeti.WassersteinSpace.quantileLp μ₀_theta -
        TauCeti.WassersteinSpace.quantileLp μ₀) - quantileResidualLp μ ν (t + 1) ω‖ ^ 2

theorem wesLossTermC_def {Ω : Type*} (μ₀ μ₀_theta : TauCeti.WassersteinSpace 2 ℝ)
    (μ ν : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ) (θ : ℝ) (T : ℕ) (ω : Ω) :
    wesLossTermC μ₀ μ₀_theta μ ν θ T ω =
      if T = 0 then 0
      else (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ‖(1 - θ) ^ t • (TauCeti.WassersteinSpace.quantileLp μ₀_theta -
            TauCeti.WassersteinSpace.quantileLp μ₀) - quantileResidualLp μ ν (t + 1) ω‖ ^ 2 := by
  unfold wesLossTermC
  rfl

@[simp]
theorem wesLossTermC_zero {Ω : Type*} (μ₀ μ₀_theta : TauCeti.WassersteinSpace 2 ℝ)
    (μ ν : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ) (θ : ℝ) (ω : Ω) :
    wesLossTermC μ₀ μ₀_theta μ ν θ 0 ω = 0 := by
  simp [wesLossTermC]

theorem wesLossTermC_of_pos {Ω : Type*} (μ₀ μ₀_theta : TauCeti.WassersteinSpace 2 ℝ)
    (μ ν : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ) (θ : ℝ) {T : ℕ} (hT : 0 < T) (ω : Ω) :
    wesLossTermC μ₀ μ₀_theta μ ν θ T ω =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ‖(1 - θ) ^ t • (TauCeti.WassersteinSpace.quantileLp μ₀_theta -
            TauCeti.WassersteinSpace.quantileLp μ₀) - quantileResidualLp μ ν (t + 1) ω‖ ^ 2 := by
  simp [wesLossTermC, hT.ne']

/-- **Quadratic decomposition of the predictive Wasserstein loss (`appendix.tex:498-501`)**:
$L_T(\theta) = A_T(\theta) (\theta - \theta_*)^2 + 2 B_T(\theta) (\theta - \theta_*) +
C_T(\theta)$. -/
theorem wesPredictiveLoss_eq_quadratic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : ℕ → RandomPushforwardMap P) {θ_star θ : ℝ}
    (hθ_star : θ_star ∈ Icc (0 : ℝ) 1) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (μ₀ μ₀_theta : TauCeti.WassersteinSpace 2 ℝ) (T : ℕ) (ω : Ω) :
    wesPredictiveLoss μ₀_theta (wesObservable E θ_star μ₀) θ T ω =
      wesLossTermA (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) θ T ω *
          (θ - θ_star) ^ 2 +
        2 * wesLossTermB μ₀ μ₀_theta (wesPredictor E θ_star μ₀)
          (wesObservable E θ_star μ₀) θ T ω * (θ - θ_star) +
        wesLossTermC μ₀ μ₀_theta (wesPredictor E θ_star μ₀)
          (wesObservable E θ_star μ₀) θ T ω := by
  by_cases hT : T = 0
  · subst hT
    simp [wesPredictiveLoss, wesLossTermA, wesLossTermB, wesLossTermC]
  · simp only [wesPredictiveLoss, wesLossTermA, wesLossTermB, wesLossTermC, hT, ↓reduceIte]
    let Δ₀ : QuantileL2 :=
      TauCeti.WassersteinSpace.quantileLp μ₀_theta - TauCeti.WassersteinSpace.quantileLp μ₀
    let F := quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀)
    let G := quantileResidualCumulative (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) θ
    have hterm : ∀ t : ℕ,
        dist (wesFilter μ₀_theta θ (fun k ↦ wesObservable E θ_star μ₀ k ω) t)
          (wesObservable E θ_star μ₀ (t + 1) ω) ^ 2 =
        ‖G t ω‖ ^ 2 * (θ - θ_star) ^ 2 +
          2 * @inner ℝ QuantileL2 _ (G t ω) ((1 - θ) ^ t • Δ₀ - F (t + 1) ω) * (θ - θ_star) +
          ‖(1 - θ) ^ t • Δ₀ - F (t + 1) ω‖ ^ 2 := by
      intro t
      rw [← TauCeti.WassersteinSpace.dist_quantileLp, dist_eq_norm,
        model_quantile_decomposition E hθ_star hθ μ₀ μ₀_theta t ω]
      have hrearr : (1 - θ) ^ t • Δ₀ + (θ - θ_star) • G t ω - F (t + 1) ω =
          (θ - θ_star) • G t ω + ((1 - θ) ^ t • Δ₀ - F (t + 1) ω) := by abel
      rw [hrearr, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_left]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    ring

/-! ### 2. Convergence of $A_T(\theta)$ (`\label{apx:proof_A_T_convergence}`) -/

private lemma sq_sum_range_eq {α : Type*} [CommRing α] (f : ℕ → α) (T : ℕ) :
    (∑ t ∈ Finset.range T, f t) ^ 2 =
      (∑ t ∈ Finset.range T, f t ^ 2) +
        2 * ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range t, f t * f s := by
  induction T with
  | zero => simp
  | succ T ih =>
       rw [Finset.sum_range_succ, add_sq, ih, Finset.sum_range_succ, Finset.sum_range_succ,
         ← Finset.mul_sum]
       ring

/-- Under `WesStandingAssumption`, $A_T(\theta) - \frac{1}{T} \sum_{t=0}^{T-1} m_t^\theta \to 0$
in probability (`\label{apx:proof_A_T_convergence}`, `appendix.tex:533-555`). -/
theorem WesStandingAssumption.tendstoInMeasure_wesLossTermA_sub_cesaro {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {E : ℕ → RandomPushforwardMap P}
    (hE : WesStandingAssumption P E) {θ_star : ℝ} (hθ_star : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ : TauCeti.WassersteinSpace 2 ℝ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    TendstoInMeasure P
      (fun T ω ↦ wesLossTermA (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) θ T ω -
        if T = 0 then 0 else
          (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, residualCumulativeSecondMoment hE.σ θ t)
      atTop (fun _ ↦ (0 : ℝ)) := by
  have := hE.isProbabilityMeasure
  let G := quantileResidualCumulative (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) θ
  let m := residualCumulativeSecondMoment hE.σ θ
  let c := residualCumulativeFourthBound hE.κBound hE.σBound θ
  let H : ℕ → Ω → ℝ := fun t ω ↦ ‖G t ω‖ ^ 2 - m t
  have hden2 : 0 < θ * (2 - θ) := by nlinarith
  have hw := geometric_weight_sums hθ0 hθ1
  have hmom := hE.quantileResidualCumulative_moments hθ_star μ₀ hθ0 hθ1
  have hc_nonneg : 0 ≤ c := by
    have : 0 ≤ ∫ ω, H 0 ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    exact this.trans (hmom.2.2.2.1 0)
  have hH_meas : ∀ t : ℕ, AEStronglyMeasurable (H t) P := fun t ↦
    ((hE.memLp_four_quantileResidualCumulative hθ_star μ₀ θ
      t).aestronglyMeasurable.norm.pow 2).sub aestronglyMeasurable_const
  have hH_sq_int : ∀ t : ℕ, Integrable (fun ω ↦ H t ω ^ 2) P := by
    intro t
    have hG4 := (hE.integrable_quantileResidualCumulative hθ_star μ₀ θ t).2.2
    have hm_nonneg : 0 ≤ m t := by
      change 0 ≤ residualCumulativeSecondMoment hE.σ θ t
      rw [← (hmom.2.2.1 t).1]
      exact integral_nonneg fun _ ↦ sq_nonneg _
    refine Integrable.mono' (hG4.add (integrable_const (m t ^ 2))) ((hH_meas t).pow 2)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    dsimp only [H, Pi.add_apply]
    nlinarith [sq_nonneg (‖G t ω‖ ^ 2), hm_nonneg]
  have hH_prod_int : ∀ t s : ℕ, Integrable (fun ω ↦ H t ω * H s ω) P := by
    intro t s
    refine Integrable.mono' (((hH_sq_int t).add (hH_sq_int s)).div_const 2)
      ((hH_meas t).mul (hH_meas s)) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    dsimp only [Pi.add_apply, Pi.div_apply]
    nlinarith [sq_nonneg (|H t ω| - |H s ω|), sq_abs (H t ω), sq_abs (H s ω)]
  refine ProbabilityTheory.tendstoInMeasure_const_of_integral_sq_tendsto_zero P ?_ ?_
  · refine eventually_atTop.2 ⟨1, fun T hT ↦ ?_⟩
    have hT0 : T ≠ 0 := by omega
    have h_eq : (fun ω ↦ ((wesLossTermA (wesPredictor E θ_star μ₀)
        (wesObservable E θ_star μ₀) θ T ω -
        if T = 0 then 0 else (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, m t) - 0) ^ 2) =
        fun ω ↦ (1 / (T : ℝ) ^ 2) *
          ((∑ t ∈ Finset.range T, H t ω ^ 2) +
            2 * ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range t, H t ω * H s ω) := by
      ext ω
      simp only [wesLossTermA, hT0, ↓reduceIte, sub_zero, ← mul_sub, ← Finset.sum_sub_distrib,
        mul_pow, one_div, inv_pow]
      rw [sq_sum_range_eq (fun t ↦ H t ω)]
    rw [h_eq]
    refine ((MeasureTheory.integrable_finsetSum _ fun t _ ↦ hH_sq_int t).add
      ((MeasureTheory.integrable_finsetSum _ fun t _ ↦
        MeasureTheory.integrable_finsetSum _ fun s _ ↦ hH_prod_int t s).const_mul 2)).const_mul _
  · let B : ℝ := c + 2 * c / (θ * (2 - θ))
    have hB_nonneg : 0 ≤ B := by positivity
    have hlim_B : Tendsto (fun T : ℕ ↦ B / (T : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Eventually.of_forall fun T ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (eventually_atTop.2 ⟨1, fun T hT ↦ ?_⟩) hlim_B
    have hT0 : T ≠ 0 := by omega
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
    have h_eq : (fun ω ↦ ((wesLossTermA (wesPredictor E θ_star μ₀)
        (wesObservable E θ_star μ₀) θ T ω -
        if T = 0 then 0 else (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, m t) - 0) ^ 2) =
        fun ω ↦ (1 / (T : ℝ) ^ 2) *
          ((∑ t ∈ Finset.range T, H t ω ^ 2) +
            2 * ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range t, H t ω * H s ω) := by
      ext ω
      simp only [wesLossTermA, hT0, ↓reduceIte, sub_zero, ← mul_sub, ← Finset.sum_sub_distrib,
        mul_pow, one_div, inv_pow]
      rw [sq_sum_range_eq (fun t ↦ H t ω)]
    have hint1 : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, H t ω ^ 2) P :=
      MeasureTheory.integrable_finsetSum _ fun t _ ↦ hH_sq_int t
    have hint2 : Integrable
        (fun ω ↦ ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range t, H t ω * H s ω) P :=
      MeasureTheory.integrable_finsetSum _ fun t _ ↦
        MeasureTheory.integrable_finsetSum _ fun s _ ↦ hH_prod_int t s
    rw [h_eq, integral_const_mul,
      integral_add (f := fun ω ↦ ∑ t ∈ Finset.range T, H t ω ^ 2)
        (g := fun ω ↦ 2 * ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range t, H t ω * H s ω)
        hint1 (hint2.const_mul 2),
      integral_const_mul, MeasureTheory.integral_finsetSum _ fun t _ ↦ hH_sq_int t,
      MeasureTheory.integral_finsetSum _ fun t _ ↦
        MeasureTheory.integrable_finsetSum _ fun s _ ↦ hH_prod_int t s]
    have hsum1 : (∑ t ∈ Finset.range T, ∫ ω, H t ω ^ 2 ∂P) ≤ (T : ℝ) * c := by
      calc (∑ t ∈ Finset.range T, ∫ ω, H t ω ^ 2 ∂P)
          ≤ ∑ _t ∈ Finset.range T, c := Finset.sum_le_sum fun t _ ↦ hmom.2.2.2.1 t
        _ = (T : ℝ) * c := by simp
    have hsum2 : (∑ t ∈ Finset.range T,
        ∫ ω, ∑ s ∈ Finset.range t, H t ω * H s ω ∂P) ≤
        (T : ℝ) * (c / (θ * (2 - θ))) := by
      have h_inner : ∀ t : ℕ, (∫ ω, ∑ s ∈ Finset.range t, H t ω * H s ω ∂P) ≤
          c / (θ * (2 - θ)) := by
        intro t
        rw [MeasureTheory.integral_finsetSum _ fun s _ ↦ hH_prod_int t s]
        by_cases ht0 : t = 0
        · subst ht0
          simp only [Finset.range_zero, Finset.sum_empty]
          positivity
        · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.2 ht0
          have hgeom_le : (∑ s ∈ Finset.range t, (1 - θ) ^ (2 * (t - s))) ≤
              1 / (θ * (2 - θ)) := by
            calc (∑ s ∈ Finset.range t, (1 - θ) ^ (2 * (t - s)))
                ≤ ∑ s ∈ Finset.range t, (1 - θ) ^ (2 * (t - 1 - s)) := by
                    refine Finset.sum_le_sum fun s hs ↦ ?_
                    rw [Finset.mem_range] at hs
                    exact pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
              _ = ∑ j ∈ Finset.range t, (1 - θ) ^ (2 * j) :=
                    Finset.sum_range_reflect (fun j ↦ (1 - θ) ^ (2 * j)) t
              _ = ∑ i ∈ Finset.Icc 1 t, (1 - θ) ^ (2 * (t - i)) :=
                    ((hw.2.2.2.1 t ht1).1).symm
              _ ≤ 1 / (θ * (2 - θ)) := (hw.2.2.2.1 t ht1).2.2
          calc (∑ s ∈ Finset.range t, ∫ ω, H t ω * H s ω ∂P)
              ≤ ∑ s ∈ Finset.range t, (1 - θ) ^ (2 * (t - s)) * c := by
                  refine Finset.sum_le_sum fun s hs ↦ ?_
                  rw [Finset.mem_range] at hs
                  exact hmom.2.2.2.2 hs
            _ = (∑ s ∈ Finset.range t, (1 - θ) ^ (2 * (t - s))) * c :=
                  (Finset.sum_mul _ _ _).symm
            _ ≤ (1 / (θ * (2 - θ))) * c := by gcongr
            _ = c / (θ * (2 - θ)) := by ring
      calc (∑ t ∈ Finset.range T, ∫ ω, ∑ s ∈ Finset.range t, H t ω * H s ω ∂P)
          ≤ ∑ _t ∈ Finset.range T, (c / (θ * (2 - θ))) :=
              Finset.sum_le_sum fun t _ ↦ h_inner t
        _ = (T : ℝ) * (c / (θ * (2 - θ))) := by simp
    calc (1 / (T : ℝ) ^ 2) *
          ((∑ t ∈ Finset.range T, ∫ ω, H t ω ^ 2 ∂P) +
            2 * ∑ t ∈ Finset.range T, ∫ ω, ∑ s ∈ Finset.range t, H t ω * H s ω ∂P)
        ≤ (1 / (T : ℝ) ^ 2) * ((T : ℝ) * c + 2 * ((T : ℝ) * (c / (θ * (2 - θ))))) := by
            gcongr
      _ = B / (T : ℝ) := by
            dsimp only [B]
            field_simp [hT_pos.ne']

private lemma sum_residualCumulativeSecondMoment_eq (σ : ℕ → ℝ) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (T : ℕ) :
    (∑ t ∈ Finset.range T, residualCumulativeSecondMoment σ θ t) =
      (1 / (θ * (2 - θ))) *
        ((∑ i ∈ Finset.Icc 1 (T - 1), σ i ^ 2) -
          ∑ i ∈ Finset.Icc 1 (T - 1), (1 - θ) ^ (2 * (T - i)) * σ i ^ 2) := by
  have hden2 : θ * (2 - θ) ≠ 0 := by nlinarith
  induction T with
  | zero => simp
  | succ T ih =>
      rw [Finset.sum_range_succ, ih]
      cases T with
      | zero => simp
      | succ k =>
          have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
          simp only [Nat.add_sub_cancel]
          rw [Finset.sum_Icc_succ_top hk1, Finset.sum_Icc_succ_top hk1,
            residualCumulativeSecondMoment_eq_sum, Finset.sum_Icc_succ_top hk1,
            Nat.sub_self, Nat.mul_zero, pow_zero, one_mul]
          have hsub_top : k + 1 + 1 - (k + 1) = 1 := by omega
          rw [hsub_top]
          have htail_shift :
              (∑ i ∈ Finset.Icc 1 k, (1 - θ) ^ (2 * (k + 1 + 1 - i)) * σ i ^ 2) =
              (1 - θ) ^ 2 *
                ∑ i ∈ Finset.Icc 1 k, (1 - θ) ^ (2 * (k + 1 - i)) * σ i ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Finset.mem_Icc] at hi
            have hexp : 2 * (k + 1 + 1 - i) = 2 * (k + 1 - i) + 2 := by omega
            rw [hexp, pow_add]
            ring
          rw [htail_shift]
          have h1pow : (1 - θ) ^ (2 * 1) = (1 - θ) ^ 2 := by ring
          have hθ_ne : θ ≠ 0 := hθ0.ne'
          have h2θ_ne : 2 - θ ≠ 0 := by linarith
          rw [h1pow]
          field_simp [hθ_ne, h2θ_ne]
          ring

/-- Deterministic Cesàro convergence of $m_t^\theta$ to $C_\infty / (\theta(2 - \theta))$
whenever $\frac{1}{T} \sum_{t=1}^T \sigma_t^2 \to C_\infty$ (`appendix.tex:559-564`). -/
theorem tendsto_cesaro_residualCumulativeSecondMoment {σ : ℕ → ℝ} {σBound C_inf θ : ℝ}
    (hσ_nonneg : ∀ t, 0 ≤ σ t) (hσ_le : ∀ t, σ t ≤ σBound)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hcesaro : Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ i ∈ Finset.Icc 1 T, σ i ^ 2)
      atTop (nhds C_inf)) :
    Tendsto (fun T : ℕ ↦
        if T = 0 then 0 else
          (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, residualCumulativeSecondMoment σ θ t)
      atTop (nhds (C_inf / (θ * (2 - θ)))) := by
  have hden2 : 0 < θ * (2 - θ) := by nlinarith
  have hw := geometric_weight_sums hθ0 hθ1
  have hσBound0 : 0 ≤ σBound := (hσ_nonneg 0).trans (hσ_le 0)
  let mainSeq : ℕ → ℝ := fun T ↦
    if T ≤ 1 then 0
    else (1 / (θ * (2 - θ))) * (((T - 1 : ℕ) : ℝ) / (T : ℝ)) *
      ((1 / ((T - 1 : ℕ) : ℝ)) * ∑ i ∈ Finset.Icc 1 (T - 1), σ i ^ 2)
  let errSeq : ℕ → ℝ := fun T ↦
    if T ≤ 1 then 0
    else (1 / (T : ℝ)) * (1 / (θ * (2 - θ))) *
      ∑ i ∈ Finset.Icc 1 (T - 1), (1 - θ) ^ (2 * (T - i)) * σ i ^ 2
  have h_decomp : ∀ᶠ (T : ℕ) in atTop,
      (if T = 0 then 0 else
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, residualCumulativeSecondMoment σ θ t) =
      mainSeq T - errSeq T := by
    refine eventually_atTop.2 ⟨2, fun T hT ↦ ?_⟩
    have hT0 : T ≠ 0 := by omega
    have hT_not_le : ¬ T ≤ 1 := by omega
    have hTm1_ne : ((T - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp only [hT0, hT_not_le, ↓reduceIte, mainSeq, errSeq]
    rw [sum_residualCumulativeSecondMoment_eq σ hθ0 hθ1 T]
    field_simp [hTm1_ne]
  have hmain_lim : Tendsto mainSeq atTop (nhds (C_inf / (θ * (2 - θ)))) := by
    have hshift : Tendsto (fun T : ℕ ↦
        (1 / ((T - 1 : ℕ) : ℝ)) * ∑ i ∈ Finset.Icc 1 (T - 1), σ i ^ 2) atTop (nhds C_inf) :=
      hcesaro.comp (tendsto_sub_atTop_nat 1)
    have hratio : Tendsto (fun T : ℕ ↦ ((T - 1 : ℕ) : ℝ) / (T : ℝ)) atTop (nhds 1) := by
      have h_eq : ∀ᶠ (T : ℕ) in atTop, ((T - 1 : ℕ) : ℝ) / (T : ℝ) = 1 - 1 / (T : ℝ) := by
        refine eventually_atTop.2 ⟨1, fun T hT ↦ ?_⟩
        rw [Nat.cast_sub hT, Nat.cast_one, sub_div, div_self (Nat.cast_ne_zero.2 (by omega))]
      refine Tendsto.congr' (h_eq.mono fun _ h ↦ h.symm) ?_
      have h0 : Tendsto (fun T : ℕ ↦ (1 : ℝ) - (1 : ℝ) / (T : ℝ)) atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rwa [sub_zero] at h0
    have hprod : Tendsto (fun T : ℕ ↦
        (1 / (θ * (2 - θ))) * (((T - 1 : ℕ) : ℝ) / (T : ℝ)) *
          ((1 / ((T - 1 : ℕ) : ℝ)) * ∑ i ∈ Finset.Icc 1 (T - 1), σ i ^ 2))
        atTop (nhds ((1 / (θ * (2 - θ))) * 1 * C_inf)) :=
      (tendsto_const_nhds.mul hratio).mul hshift
    have heq_target : (1 / (θ * (2 - θ))) * 1 * C_inf = C_inf / (θ * (2 - θ)) := by ring
    rw [heq_target] at hprod
    refine hprod.congr' (eventually_atTop.2 ⟨2, fun T hT ↦ ?_⟩)
    have hT_not_le : ¬ T ≤ 1 := by omega
    simp [mainSeq, hT_not_le]
  have herr_lim : Tendsto errSeq atTop (nhds 0) := by
    let K_err : ℝ := σBound ^ 2 / (θ * (2 - θ)) ^ 2
    have hK_lim : Tendsto (fun T : ℕ ↦ K_err / (T : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Eventually.of_forall fun T ↦ ?_)
      (eventually_atTop.2 ⟨2, fun T hT ↦ ?_⟩) hK_lim
    · dsimp only [errSeq]
      split_ifs
      · exact le_rfl
      · positivity
    · have hT_not_le : ¬ T ≤ 1 := by omega
      have hTm1 : 1 ≤ T - 1 := by omega
      have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      simp only [errSeq, hT_not_le, ↓reduceIte]
      have hsum_le : (∑ i ∈ Finset.Icc 1 (T - 1), (1 - θ) ^ (2 * (T - i)) * σ i ^ 2) ≤
          σBound ^ 2 / (θ * (2 - θ)) := by
        calc (∑ i ∈ Finset.Icc 1 (T - 1), (1 - θ) ^ (2 * (T - i)) * σ i ^ 2)
            ≤ ∑ i ∈ Finset.Icc 1 (T - 1), (1 - θ) ^ (2 * (T - 1 - i)) * σBound ^ 2 := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                rw [Finset.mem_Icc] at hi
                have hexp : 2 * (T - 1 - i) ≤ 2 * (T - i) := by omega
                have hpow : (1 - θ) ^ (2 * (T - i)) ≤ (1 - θ) ^ (2 * (T - 1 - i)) :=
                  pow_le_pow_of_le_one (by linarith) (by linarith) hexp
                have hσ2 : σ i ^ 2 ≤ σBound ^ 2 := by
                  gcongr
                  · exact hσ_nonneg i
                  · exact hσ_le i
                exact mul_le_mul hpow hσ2 (sq_nonneg _) (pow_nonneg (by linarith) _)
          _ = (∑ i ∈ Finset.Icc 1 (T - 1), (1 - θ) ^ (2 * (T - 1 - i))) * σBound ^ 2 :=
                (Finset.sum_mul _ _ _).symm
          _ ≤ (1 / (θ * (2 - θ))) * σBound ^ 2 := by
                gcongr
                exact (hw.2.2.2.1 (T - 1) hTm1).2.2
          _ = σBound ^ 2 / (θ * (2 - θ)) := by ring
      calc (1 / (T : ℝ)) * (1 / (θ * (2 - θ))) *
            ∑ i ∈ Finset.Icc 1 (T - 1), (1 - θ) ^ (2 * (T - i)) * σ i ^ 2
          ≤ (1 / (T : ℝ)) * (1 / (θ * (2 - θ))) * (σBound ^ 2 / (θ * (2 - θ))) := by gcongr
        _ = K_err / (T : ℝ) := by
            dsimp only [K_err]
            field_simp [hT_ne, hden2.ne']
  have hdiff_lim : Tendsto (fun T ↦ mainSeq T - errSeq T) atTop
      (nhds (C_inf / (θ * (2 - θ)) - 0)) := hmain_lim.sub herr_lim
  rw [sub_zero] at hdiff_lim
  exact hdiff_lim.congr' (h_decomp.mono fun _ h ↦ h.symm)

/-- Under `WesStandingAssumption` and existence of the Cesàro variance limit `C_inf`,
$A_T(\theta) \overset{p}{\longrightarrow} A_\infty(\theta) := C_\infty / (\theta(2 - \theta))$
for every $\theta \in (0, 1)$ (`\label{apx:proof_A_T_convergence}`). -/
theorem WesStandingAssumption.tendstoInMeasure_wesLossTermA {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E)
    {θ_star : ℝ} (hθ_star : θ_star ∈ Icc (0 : ℝ) 1) (μ₀ : TauCeti.WassersteinSpace 2 ℝ)
    {θ C_inf : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hcesaro : Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ i ∈ Finset.Icc 1 T, hE.σ i ^ 2)
      atTop (nhds C_inf)) :
    TendstoInMeasure P
      (wesLossTermA (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) θ)
      atTop (fun _ ↦ C_inf / (θ * (2 - θ))) := by
  have := hE.isProbabilityMeasure
  let a : ℕ → ℝ := fun T ↦ if T = 0 then 0 else
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, residualCumulativeSecondMoment hE.σ θ t
  have h1 := hE.tendstoInMeasure_wesLossTermA_sub_cesaro hθ_star μ₀ hθ0 hθ1
  have h2 := ProbabilityTheory.tendstoInMeasure_const_of_tendsto P
    (tendsto_cesaro_residualCumulativeSecondMoment hE.σ_nonneg hE.σ_le_σBound hθ0 hθ1 hcesaro)
  have h3 := ProbabilityTheory.tendstoInMeasure_add_const P h1 h2
  have heq : (fun T ω ↦
      (wesLossTermA (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) θ T ω - a T) + a T) =
      wesLossTermA (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) θ := by
    ext T ω
    ring
  rw [heq, zero_add] at h3
  exact h3

/-! ### 3. Convergence of $B_T(\theta)$ and $C_T(\theta)$ (`\label{apx:proof_B_T_convergence}`,
`\label{apx:proof_C_T_convergence}`) -/

private lemma sq_sum_range_le_card_mul_sum_sq (f : ℕ → ℝ) (T : ℕ) :
    (∑ t ∈ Finset.range T, f t) ^ 2 ≤ (T : ℝ) * ∑ t ∈ Finset.range T, f t ^ 2 := by
  induction T with
  | zero => simp
  | succ T ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ]
      have hnonneg : 0 ≤ ∑ t ∈ Finset.range T, (f t - f T) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hexp : (∑ t ∈ Finset.range T, (f t - f T) ^ 2) =
          (∑ t ∈ Finset.range T, f t ^ 2) - 2 * (∑ t ∈ Finset.range T, f t) * f T +
            (T : ℝ) * f T ^ 2 := by
        have hterm : ∀ t, (f t - f T) ^ 2 = f t ^ 2 - 2 * (f t * f T) + f T ^ 2 :=
          fun _ ↦ by ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      nlinarith

/-- Under `WesStandingAssumption`, $B_T(\theta) \overset{p}{\longrightarrow} 0$ for every
$\theta \in (0, 1)$ (`\label{apx:proof_B_T_convergence}`, `appendix.tex:569-638`). -/
theorem WesStandingAssumption.tendstoInMeasure_wesLossTermB {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E)
    {θ_star : ℝ} (hθ_star : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ μ₀_theta : TauCeti.WassersteinSpace 2 ℝ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    TendstoInMeasure P
      (wesLossTermB μ₀ μ₀_theta (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) θ)
      atTop (fun _ ↦ (0 : ℝ)) := by
  have := hE.isProbabilityMeasure
  let Δ₀ : QuantileL2 :=
    TauCeti.WassersteinSpace.quantileLp μ₀_theta - TauCeti.WassersteinSpace.quantileLp μ₀
  let F := quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀)
  let G := quantileResidualCumulative (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) θ
  have hden2 : 0 < θ * (2 - θ) := by nlinarith
  have hw := geometric_weight_sums hθ0 hθ1
  have hmom := hE.quantileResidualCumulative_moments hθ_star μ₀ hθ0 hθ1
  have hσBound0 : 0 ≤ hE.σBound := hE.σBound_nonneg
  let B₁ : ℕ → Ω → ℝ := fun T ω ↦
    if T = 0 then 0
    else (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (1 - θ) ^ t * @inner ℝ QuantileL2 _ (G t ω) Δ₀
  let B₂ : ℕ → Ω → ℝ := fun T ω ↦
    if T = 0 then 0
    else (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, @inner ℝ QuantileL2 _ (G t ω) (F (t + 1) ω)
  have hG_inner_Δ_aesm : ∀ t : ℕ,
      AEStronglyMeasurable (fun ω ↦ @inner ℝ QuantileL2 _ (G t ω) Δ₀) P :=
    fun t ↦ ((innerSL ℝ Δ₀).continuous.comp_aestronglyMeasurable
      (hE.memLp_four_quantileResidualCumulative hθ_star μ₀ θ t).aestronglyMeasurable).congr
      (Eventually.of_forall fun ω ↦
        (innerSL_apply_apply ℝ Δ₀ (G t ω)).trans (real_inner_comm (G t ω) Δ₀))
  have hG_inner_Δ_sq : ∀ t : ℕ,
      Integrable (fun ω ↦ (@inner ℝ QuantileL2 _ (G t ω) Δ₀) ^ 2) P := by
    intro t
    have hG2 := (hE.integrable_quantileResidualCumulative hθ_star μ₀ θ t).2.1
    refine Integrable.mono' (hG2.mul_const (‖Δ₀‖ ^ 2)) ((hG_inner_Δ_aesm t).pow 2)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hcs := abs_real_inner_le_norm (G t ω) Δ₀
    calc (@inner ℝ QuantileL2 _ (G t ω) Δ₀) ^ 2
        = |@inner ℝ QuantileL2 _ (G t ω) Δ₀| ^ 2 := (sq_abs _).symm
      _ ≤ (‖G t ω‖ * ‖Δ₀‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      _ = ‖G t ω‖ ^ 2 * ‖Δ₀‖ ^ 2 := by ring
  -- Part 1: `B₁ → 0` in probability
  have hB₁_int : ∀ {T : ℕ}, 1 ≤ T → Integrable (fun ω ↦ (B₁ T ω - 0) ^ 2) P := by
    intro T hT
    have hT0 : T ≠ 0 := by omega
    have hdom : Integrable (fun ω ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        (1 - θ) ^ (2 * t) * (@inner ℝ QuantileL2 _ (G t ω) Δ₀) ^ 2) P :=
      (MeasureTheory.integrable_finsetSum _ fun t _ ↦
        (hG_inner_Δ_sq t).const_mul _).const_mul _
    have haesm : AEStronglyMeasurable (fun ω ↦ (B₁ T ω - 0) ^ 2) P := by
      simp only [B₁, hT0, ↓reduceIte, sub_zero]
      exact ((Finset.aestronglyMeasurable_fun_sum _ fun t _ ↦
        (hG_inner_Δ_aesm t).const_mul _).const_mul _).pow 2
    refine Integrable.mono' hdom haesm (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [B₁, hT0, ↓reduceIte, sub_zero, mul_pow, one_div, inv_pow]
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
    have hcs := sq_sum_range_le_card_mul_sum_sq
      (fun t ↦ (1 - θ) ^ t * @inner ℝ QuantileL2 _ (G t ω) Δ₀) T
    calc ((T : ℝ) ^ 2)⁻¹ *
          (∑ t ∈ Finset.range T, (1 - θ) ^ t * @inner ℝ QuantileL2 _ (G t ω) Δ₀) ^ 2
        ≤ ((T : ℝ) ^ 2)⁻¹ * ((T : ℝ) * ∑ t ∈ Finset.range T,
            ((1 - θ) ^ t * @inner ℝ QuantileL2 _ (G t ω) Δ₀) ^ 2) := by gcongr
      _ = (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
            (1 - θ) ^ (2 * t) * (@inner ℝ QuantileL2 _ (G t ω) Δ₀) ^ 2 := by
          have h1 : ((T : ℝ) ^ 2)⁻¹ * (T : ℝ) = (T : ℝ)⁻¹ := by field_simp [hT_pos.ne']
          rw [← mul_assoc, h1]
          congr 1
          refine Finset.sum_congr rfl fun t _ ↦ by rw [mul_pow, ← pow_mul, mul_comm t 2]
  have hB₁_tend : TendstoInMeasure P B₁ atTop (fun _ ↦ (0 : ℝ)) := by
    refine ProbabilityTheory.tendstoInMeasure_const_of_integral_sq_tendsto_zero P
      (eventually_atTop.2 ⟨1, fun _ hT ↦ hB₁_int hT⟩) ?_
    let K₁ : ℝ := ‖Δ₀‖ ^ 2 * hE.σBound ^ 2 / (θ * (2 - θ)) ^ 2
    have hK₁_lim : Tendsto (fun T : ℕ ↦ K₁ / (T : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Eventually.of_forall fun T ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (eventually_atTop.2 ⟨1, fun T hT ↦ ?_⟩) hK₁_lim
    have hT0 : T ≠ 0 := by omega
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
    have hpt : ∀ ω, (B₁ T ω - 0) ^ 2 ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        (1 - θ) ^ (2 * t) * (‖G t ω‖ ^ 2 * ‖Δ₀‖ ^ 2) := by
      intro ω
      simp only [B₁, hT0, ↓reduceIte, sub_zero, mul_pow, one_div, inv_pow]
      have hcs := sq_sum_range_le_card_mul_sum_sq
        (fun t ↦ (1 - θ) ^ t * @inner ℝ QuantileL2 _ (G t ω) Δ₀) T
      calc ((T : ℝ) ^ 2)⁻¹ *
            (∑ t ∈ Finset.range T, (1 - θ) ^ t * @inner ℝ QuantileL2 _ (G t ω) Δ₀) ^ 2
          ≤ ((T : ℝ) ^ 2)⁻¹ * ((T : ℝ) * ∑ t ∈ Finset.range T,
              ((1 - θ) ^ t * @inner ℝ QuantileL2 _ (G t ω) Δ₀) ^ 2) := by gcongr
        _ = (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
              (1 - θ) ^ (2 * t) * (@inner ℝ QuantileL2 _ (G t ω) Δ₀) ^ 2 := by
            have h1 : ((T : ℝ) ^ 2)⁻¹ * (T : ℝ) = (T : ℝ)⁻¹ := by field_simp [hT_pos.ne']
            rw [← mul_assoc, h1]
            congr 1
            refine Finset.sum_congr rfl fun t _ ↦ by rw [mul_pow, ← pow_mul, mul_comm t 2]
        _ ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
              (1 - θ) ^ (2 * t) * (‖G t ω‖ ^ 2 * ‖Δ₀‖ ^ 2) := by
            gcongr with t _
            have hinner := abs_real_inner_le_norm (G t ω) Δ₀
            calc (@inner ℝ QuantileL2 _ (G t ω) Δ₀) ^ 2
                = |@inner ℝ QuantileL2 _ (G t ω) Δ₀| ^ 2 := (sq_abs _).symm
              _ ≤ (‖G t ω‖ * ‖Δ₀‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hinner 2
              _ = ‖G t ω‖ ^ 2 * ‖Δ₀‖ ^ 2 := by ring
    have hint_rhs : Integrable (fun ω ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        (1 - θ) ^ (2 * t) * (‖G t ω‖ ^ 2 * ‖Δ₀‖ ^ 2)) P :=
      (MeasureTheory.integrable_finsetSum _ fun t _ ↦
        ((hE.integrable_quantileResidualCumulative hθ_star μ₀ θ t).2.1.mul_const
          _).const_mul _).const_mul _
    calc ∫ ω, (B₁ T ω - 0) ^ 2 ∂P
        ≤ ∫ ω, (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
            (1 - θ) ^ (2 * t) * (‖G t ω‖ ^ 2 * ‖Δ₀‖ ^ 2) ∂P :=
            integral_mono (hB₁_int hT) hint_rhs hpt
        _ = (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
              (1 - θ) ^ (2 * t) * ((∫ ω, ‖G t ω‖ ^ 2 ∂P) * ‖Δ₀‖ ^ 2) := by
              rw [integral_const_mul, MeasureTheory.integral_finsetSum _ fun t _ ↦
                ((hE.integrable_quantileResidualCumulative hθ_star μ₀ θ t).2.1.mul_const
                  _).const_mul _]
              congr 1
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [integral_const_mul, integral_mul_const]
        _ ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
              (1 - θ) ^ (2 * t) * ((hE.σBound ^ 2 / (θ * (2 - θ))) * ‖Δ₀‖ ^ 2) := by
              gcongr with t _
              exact ((hmom.2.2.1 t).1.le).trans (hmom.2.2.1 t).2
        _ = (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, (1 - θ) ^ (2 * t)) *
              ((hE.σBound ^ 2 / (θ * (2 - θ))) * ‖Δ₀‖ ^ 2) := by
              rw [← Finset.sum_mul, mul_assoc]
        _ ≤ (1 / (T : ℝ)) * (1 / (θ * (2 - θ))) *
              ((hE.σBound ^ 2 / (θ * (2 - θ))) * ‖Δ₀‖ ^ 2) := by
              have hw_le : (∑ t ∈ Finset.range T, (1 - θ) ^ (2 * t)) ≤ 1 / (θ * (2 - θ)) := by
                rw [← (hw.2.2.2.1 T hT).1]
                exact (hw.2.2.2.1 T hT).2.2
              gcongr
        _ = K₁ / (T : ℝ) := by
              dsimp only [K₁]
              field_simp [hT_pos.ne', hden2.ne']
  -- Part 2: `B₂ → 0` in probability
  let Y : ℕ → Ω → ℝ := fun t ω ↦ @inner ℝ QuantileL2 _ (G t ω) (F (t + 1) ω)
  have hY_sm : ∀ t : ℕ,
      StronglyMeasurable[wesHistorySigma E (t + 1)] (Y t) := by
    intro t
    have hGt : StronglyMeasurable[wesHistorySigma E (t + 1)] (G t) :=
      (stronglyMeasurable_quantileResidualCumulative_wesProcess E hθ_star μ₀ θ t).mono
        (wesHistorySigma_mono E (Nat.le_succ t))
    have hFt1 : StronglyMeasurable[wesHistorySigma E (t + 1)] (F (t + 1)) :=
      stronglyMeasurable_quantileResidualLp_wesProcess E hθ_star μ₀ (Nat.le_add_left 1 t)
    have hpol : Y t =
        fun ω ↦ (‖G t ω + F (t + 1) ω‖ ^ 2 - ‖G t ω - F (t + 1) ω‖ ^ 2) * 4⁻¹ := by
      ext ω
      dsimp only [Y]
      rw [norm_add_sq_real, norm_sub_sq_real]
      ring
    rw [hpol]
    exact (((continuous_norm.pow 2).comp_stronglyMeasurable (hGt.add hFt1)).sub
      ((continuous_norm.pow 2).comp_stronglyMeasurable (hGt.sub hFt1))).mul_const 4⁻¹
  have hY_aesm : ∀ t : ℕ, AEStronglyMeasurable (Y t) P := fun t ↦
    ((hY_sm t).mono (wesHistorySigma_le E (t + 1))).aestronglyMeasurable
  have hY_sq_int : ∀ t : ℕ, Integrable (fun ω ↦ Y t ω ^ 2) P := by
    intro t
    have hG4 := (hE.integrable_quantileResidualCumulative hθ_star μ₀ θ t).2.2
    have hF4 := (hE.integrable_quantileResidualLp hθ_star μ₀ (Nat.le_add_left 1 t)).2.2
    refine Integrable.mono' ((hG4.add hF4).div_const 2) ((hY_aesm t).pow 2)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply, Pi.div_apply]
    have hcs := abs_real_inner_le_norm (G t ω) (F (t + 1) ω)
    have hsq : Y t ω ^ 2 ≤ ‖G t ω‖ ^ 2 * ‖F (t + 1) ω‖ ^ 2 := by
      calc Y t ω ^ 2 = |Y t ω| ^ 2 := (sq_abs _).symm
        _ ≤ (‖G t ω‖ * ‖F (t + 1) ω‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
        _ = ‖G t ω‖ ^ 2 * ‖F (t + 1) ω‖ ^ 2 := by ring
    nlinarith [sq_nonneg (‖G t ω‖ ^ 2 - ‖F (t + 1) ω‖ ^ 2)]
  have hY_prod_int : ∀ t s : ℕ, Integrable (fun ω ↦ Y t ω * Y s ω) P := by
    intro t s
    refine Integrable.mono' (((hY_sq_int t).add (hY_sq_int s)).div_const 2)
      ((hY_aesm t).mul (hY_aesm s)) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    dsimp only [Pi.add_apply, Pi.div_apply]
    nlinarith [sq_nonneg (|Y t ω| - |Y s ω|), sq_abs (Y t ω), sq_abs (Y s ω)]
  have hY_diag_bound : ∀ t : ℕ, ∫ ω, Y t ω ^ 2 ∂P ≤ hE.σBound ^ 4 / (θ * (2 - θ)) := by
    intro t
    have hG4 := (hE.integrable_quantileResidualCumulative hθ_star μ₀ θ t).2.2
    have hF4 := (hE.integrable_quantileResidualLp hθ_star μ₀ (Nat.le_add_left 1 t)).2.2
    have hGF_aesm : AEStronglyMeasurable (fun ω ↦ ‖G t ω‖ ^ 2 * ‖F (t + 1) ω‖ ^ 2) P :=
      ((hE.memLp_four_quantileResidualCumulative hθ_star μ₀ θ
        t).aestronglyMeasurable.norm.pow 2).mul
        ((hE.memLp_four_quantileResidualLp hθ_star μ₀
          (Nat.le_add_left 1 t)).aestronglyMeasurable.norm.pow 2)
    have hGF_int : Integrable (fun ω ↦ ‖G t ω‖ ^ 2 * ‖F (t + 1) ω‖ ^ 2) P := by
      refine Integrable.mono' ((hG4.add hF4).div_const 2) hGF_aesm
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      dsimp only [Pi.add_apply, Pi.div_apply]
      nlinarith [sq_nonneg (‖G t ω‖ ^ 2 - ‖F (t + 1) ω‖ ^ 2)]
    have hG_sq_sm : StronglyMeasurable[wesHistorySigma E t]
        (fun ω ↦ ‖G t ω‖ ^ 2) :=
      (continuous_norm.pow 2).comp_stronglyMeasurable
        (stronglyMeasurable_quantileResidualCumulative_wesProcess E hθ_star μ₀ θ t)
    have hcond_mul := MeasureTheory.condExp_mul_of_stronglyMeasurable_left hG_sq_sm hGF_int
      ((hE.integrable_quantileResidualLp hθ_star μ₀ (Nat.le_add_left 1 t)).2.1)
    have hcond_F := (hE.condExp_norm_sq_and_fourth_quantileResidualLp hθ_star μ₀
      (Nat.le_add_left 1 t)).1
    simp only [Nat.add_sub_cancel] at hcond_F
    have hGF_exp : ∫ ω, ‖G t ω‖ ^ 2 * ‖F (t + 1) ω‖ ^ 2 ∂P =
        (∫ ω, ‖G t ω‖ ^ 2 ∂P) * hE.σ (t + 1) ^ 2 := by
      rw [← integral_condExp (wesHistorySigma_le E t)]
      have hae : P[fun ω ↦ ‖G t ω‖ ^ 2 * ‖F (t + 1) ω‖ ^ 2 |
          wesHistorySigma E t] =ᵐ[P]
          fun ω ↦ ‖G t ω‖ ^ 2 * hE.σ (t + 1) ^ 2 := by
        filter_upwards [hcond_mul, hcond_F] with ω h1 h2
        change P[(fun ω' ↦ ‖G t ω'‖ ^ 2) * fun ω' ↦ ‖F (t + 1) ω'‖ ^ 2 |
          wesHistorySigma E t] ω = _
        rw [h1, Pi.mul_apply, h2]
      rw [integral_congr_ae hae, integral_mul_const]
    have hpt_le : ∀ ω, Y t ω ^ 2 ≤ ‖G t ω‖ ^ 2 * ‖F (t + 1) ω‖ ^ 2 := by
      intro ω
      have hcs := abs_real_inner_le_norm (G t ω) (F (t + 1) ω)
      calc Y t ω ^ 2 = |Y t ω| ^ 2 := (sq_abs _).symm
        _ ≤ (‖G t ω‖ * ‖F (t + 1) ω‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
        _ = ‖G t ω‖ ^ 2 * ‖F (t + 1) ω‖ ^ 2 := by ring
    calc ∫ ω, Y t ω ^ 2 ∂P
        ≤ ∫ ω, ‖G t ω‖ ^ 2 * ‖F (t + 1) ω‖ ^ 2 ∂P :=
            integral_mono (hY_sq_int t) hGF_int hpt_le
      _ = (∫ ω, ‖G t ω‖ ^ 2 ∂P) * hE.σ (t + 1) ^ 2 := hGF_exp
      _ ≤ (hE.σBound ^ 2 / (θ * (2 - θ))) * hE.σBound ^ 2 := by
            gcongr
            · exact ((hmom.2.2.1 t).1.le).trans (hmom.2.2.1 t).2
            · exact hE.σ_nonneg (t + 1)
            · exact hE.σ_le_σBound (t + 1)
      _ = hE.σBound ^ 4 / (θ * (2 - θ)) := by ring
  have hY_orth : ∀ {s t : ℕ}, s < t → ∫ ω, Y t ω * Y s ω ∂P = 0 := by
    intro s t hst
    classical
    let Ys_trunc : ℕ → Ω → ℝ := fun R ω ↦ if |Y s ω| ≤ (R : ℝ) then Y s ω else 0
    have hYs_meas : Measurable[wesHistorySigma E t] (Y s) :=
      ((hY_sm s).mono (wesHistorySigma_mono E (by omega : s + 1 ≤ t))).measurable
    have h_trunc_zero : ∀ R : ℕ, ∫ ω, Y t ω * Ys_trunc R ω ∂P = 0 := by
      intro R
      let ZR : Ω → QuantileL2 := fun ω ↦ Ys_trunc R ω • G t ω
      have hsetR : MeasurableSet[wesHistorySigma E t]
          {ω | |Y s ω| ≤ (R : ℝ)} :=
        measurableSet_le (continuous_abs.measurable.comp hYs_meas) measurable_const
      have hYR_meas : Measurable[wesHistorySigma E t] (Ys_trunc R) :=
        hYs_meas.ite hsetR measurable_const
      have hZR_sm : StronglyMeasurable[wesHistorySigma E t] ZR :=
        hYR_meas.stronglyMeasurable.smul
          (stronglyMeasurable_quantileResidualCumulative_wesProcess E hθ_star μ₀ θ t)
      have hZR_lp : MemLp ZR 2 P := by
        have hGt_lp2 : MemLp (G t) 2 P :=
          (hE.memLp_four_quantileResidualCumulative hθ_star μ₀ θ t).mono_exponent (by norm_num)
        refine (hGt_lp2.const_smul (R : ℝ)).mono
          (hZR_sm.mono (wesHistorySigma_le E t)).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ ?_)
        dsimp only [ZR, Pi.smul_apply]
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast]
        have hYR_le : |Ys_trunc R ω| ≤ (R : ℝ) := by
          dsimp only [Ys_trunc]
          split_ifs with hle
          · exact hle
          · simp
        exact mul_le_mul_of_nonneg_right hYR_le (norm_nonneg (G t ω))
      have heq : (fun ω ↦ Y t ω * Ys_trunc R ω) =
          fun ω ↦ @inner ℝ QuantileL2 _ (F (t + 1) ω) (ZR ω) := by
        ext ω
        dsimp only [Y, ZR]
        rw [real_inner_smul_right, real_inner_comm, mul_comm]
      rw [heq]
      have h := (hE.condExp_inner_quantileResidualLp_eq_zero hθ_star μ₀
        (Nat.le_add_left 1 t) hZR_sm hZR_lp).2
      simpa only [Nat.add_sub_cancel] using h
    have htend : Tendsto (fun R : ℕ ↦ ∫ ω, Y t ω * Ys_trunc R ω ∂P)
        atTop (nhds (∫ ω, Y t ω * Y s ω ∂P)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun ω ↦ (Y t ω ^ 2 + Y s ω ^ 2) / 2) ?_ (((hY_sq_int t).add (hY_sq_int s)).div_const 2)
        ?_ ?_
      · intro R
        have hYR_amb : AEStronglyMeasurable (Ys_trunc R) P :=
          ((hYs_meas.mono (wesHistorySigma_le E t) le_rfl).ite
            (measurableSet_le (continuous_abs.measurable.comp
              (hYs_meas.mono (wesHistorySigma_le E t) le_rfl)) measurable_const)
            measurable_const).aestronglyMeasurable
        exact (hY_aesm t).mul hYR_amb
      · intro R
        refine Eventually.of_forall fun ω ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        have hYR_le : |Ys_trunc R ω| ≤ |Y s ω| := by
          dsimp only [Ys_trunc]
          split_ifs
          · exact le_rfl
          · simp
        have hmul : |Y t ω| * |Ys_trunc R ω| ≤ |Y t ω| * |Y s ω| := by gcongr
        nlinarith [sq_nonneg (|Y t ω| - |Y s ω|), sq_abs (Y t ω), sq_abs (Y s ω)]
      · refine Eventually.of_forall fun ω ↦ ?_
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨R₀, hR₀⟩ := exists_nat_ge |Y s ω|
        filter_upwards [eventually_ge_atTop R₀] with R hR
        dsimp only [Ys_trunc]
        rw [ite_eq_left (hR₀.trans (Nat.cast_le.2 hR))]
    have hconst : (fun R : ℕ ↦ ∫ ω, Y t ω * Ys_trunc R ω ∂P) = fun _ ↦ 0 :=
      funext h_trunc_zero
    rw [hconst] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  have hB₂_tend : TendstoInMeasure P B₂ atTop (fun _ ↦ (0 : ℝ)) := by
    refine ProbabilityTheory.tendstoInMeasure_const_of_integral_sq_tendsto_zero P ?_ ?_
    · refine eventually_atTop.2 ⟨1, fun T hT ↦ ?_⟩
      have hT0 : T ≠ 0 := by omega
      have h_eq : (fun ω ↦ (B₂ T ω - 0) ^ 2) = fun ω ↦ (1 / (T : ℝ) ^ 2) *
          ((∑ t ∈ Finset.range T, Y t ω ^ 2) +
            2 * ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range t, Y t ω * Y s ω) := by
        ext ω
        simp only [B₂, hT0, ↓reduceIte, sub_zero, mul_pow, one_div, inv_pow]
        rw [sq_sum_range_eq (fun t ↦ Y t ω)]
      rw [h_eq]
      refine ((MeasureTheory.integrable_finsetSum _ fun t _ ↦ hY_sq_int t).add
        ((MeasureTheory.integrable_finsetSum _ fun t _ ↦
          MeasureTheory.integrable_finsetSum _ fun s _ ↦ hY_prod_int t s).const_mul 2)).const_mul _
    · let K₂ : ℝ := hE.σBound ^ 4 / (θ * (2 - θ))
      have hK₂_lim : Tendsto (fun T : ℕ ↦ K₂ / (T : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      refine squeeze_zero' (Eventually.of_forall fun T ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (eventually_atTop.2 ⟨1, fun T hT ↦ ?_⟩) hK₂_lim
      have hT0 : T ≠ 0 := by omega
      have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
      have h_eq : (fun ω ↦ (B₂ T ω - 0) ^ 2) = fun ω ↦ (1 / (T : ℝ) ^ 2) *
          ((∑ t ∈ Finset.range T, Y t ω ^ 2) +
            2 * ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range t, Y t ω * Y s ω) := by
        ext ω
        simp only [B₂, hT0, ↓reduceIte, sub_zero, mul_pow, one_div, inv_pow]
        rw [sq_sum_range_eq (fun t ↦ Y t ω)]
      have hint1 : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, Y t ω ^ 2) P :=
        MeasureTheory.integrable_finsetSum _ fun t _ ↦ hY_sq_int t
      have hint2 : Integrable
          (fun ω ↦ ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range t, Y t ω * Y s ω) P :=
        MeasureTheory.integrable_finsetSum _ fun t _ ↦
          MeasureTheory.integrable_finsetSum _ fun s _ ↦ hY_prod_int t s
      rw [h_eq, integral_const_mul,
        integral_add (f := fun ω ↦ ∑ t ∈ Finset.range T, Y t ω ^ 2)
          (g := fun ω ↦ 2 * ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range t, Y t ω * Y s ω)
          hint1 (hint2.const_mul 2),
        integral_const_mul, MeasureTheory.integral_finsetSum _ fun t _ ↦ hY_sq_int t,
        MeasureTheory.integral_finsetSum _ fun t _ ↦
          MeasureTheory.integrable_finsetSum _ fun s _ ↦ hY_prod_int t s]
      have hcross_zero : (∑ t ∈ Finset.range T,
          ∫ ω, ∑ s ∈ Finset.range t, Y t ω * Y s ω ∂P) = 0 := by
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        rw [MeasureTheory.integral_finsetSum _ fun s _ ↦ hY_prod_int t s]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        rw [Finset.mem_range] at hs
        exact hY_orth hs
      rw [hcross_zero, mul_zero, add_zero]
      have hdiag : (∑ t ∈ Finset.range T, ∫ ω, Y t ω ^ 2 ∂P) ≤ (T : ℝ) * K₂ := by
        calc (∑ t ∈ Finset.range T, ∫ ω, Y t ω ^ 2 ∂P)
            ≤ ∑ _t ∈ Finset.range T, K₂ := Finset.sum_le_sum fun t _ ↦ hY_diag_bound t
          _ = (T : ℝ) * K₂ := by simp
      calc (1 / (T : ℝ) ^ 2) * ∑ t ∈ Finset.range T, ∫ ω, Y t ω ^ 2 ∂P
          ≤ (1 / (T : ℝ) ^ 2) * ((T : ℝ) * K₂) := by gcongr
        _ = K₂ / (T : ℝ) := by field_simp [hT_pos.ne']
  have hB_eq : wesLossTermB μ₀ μ₀_theta (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) θ =
      fun T ω ↦ B₁ T ω - B₂ T ω := by
    ext T ω
    by_cases hT : T = 0
    · subst hT; simp [wesLossTermB, B₁, B₂]
    · simp only [wesLossTermB, B₁, B₂, hT, ↓reduceIte, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [inner_sub_right, real_inner_smul_right]
  rw [hB_eq]
  simpa using ProbabilityTheory.tendstoInMeasure_sub_const P hB₁_tend hB₂_tend

/-- Under `WesStandingAssumption`, $C_T(\theta) - \frac{1}{T} \sum_{t=1}^T \sigma_t^2 \to 0$
in probability (`\label{apx:proof_C_T_convergence}`, `appendix.tex:642-726`). -/
theorem WesStandingAssumption.tendstoInMeasure_wesLossTermC_sub_cesaro {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {E : ℕ → RandomPushforwardMap P}
    (hE : WesStandingAssumption P E) {θ_star : ℝ} (hθ_star : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ μ₀_theta : TauCeti.WassersteinSpace 2 ℝ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    TendstoInMeasure P
      (fun T ω ↦ wesLossTermC μ₀ μ₀_theta (wesPredictor E θ_star μ₀)
        (wesObservable E θ_star μ₀) θ T ω -
        if T = 0 then 0 else (1 / (T : ℝ)) * ∑ i ∈ Finset.Icc 1 T, hE.σ i ^ 2)
      atTop (fun _ ↦ (0 : ℝ)) := by
  have := hE.isProbabilityMeasure
  let Δ₀ : QuantileL2 :=
    TauCeti.WassersteinSpace.quantileLp μ₀_theta - TauCeti.WassersteinSpace.quantileLp μ₀
  let F := quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀)
  have hden2 : 0 < θ * (2 - θ) := by nlinarith
  have hw := geometric_weight_sums hθ0 hθ1
  have hσBound0 : 0 ≤ hE.σBound := hE.σBound_nonneg
  have hκBound0 : 0 ≤ hE.κBound := hE.κBound_nonneg
  let C₁ : ℕ → ℝ := fun T ↦
    if T = 0 then 0 else (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (1 - θ) ^ (2 * t) * ‖Δ₀‖ ^ 2
  let C₂ : ℕ → Ω → ℝ := fun T ω ↦
    if T = 0 then 0
    else (1 / (T : ℝ)) *
      ∑ t ∈ Finset.range T, (1 - θ) ^ t * @inner ℝ QuantileL2 _ Δ₀ (F (t + 1) ω)
  let C₃_diff : ℕ → Ω → ℝ := fun T ω ↦
    if T = 0 then 0
    else (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (‖F (t + 1) ω‖ ^ 2 - hE.σ (t + 1) ^ 2)
  -- Term 1: deterministic `C₁ → 0`
  have hC₁_lim : Tendsto C₁ atTop (nhds 0) := by
    let K₁ : ℝ := ‖Δ₀‖ ^ 2 / (θ * (2 - θ))
    refine squeeze_zero' (Eventually.of_forall fun T ↦ ?_)
      (eventually_atTop.2 ⟨1, fun T hT ↦ ?_⟩)
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun T : ℕ ↦ K₁ / (T : ℝ)) atTop (nhds 0))
    · dsimp only [C₁]
      split_ifs
      · exact le_rfl
      · positivity
    · have hT0 : T ≠ 0 := by omega
      simp only [C₁, hT0, ↓reduceIte]
      have hw_le : (∑ t ∈ Finset.range T, (1 - θ) ^ (2 * t)) ≤ 1 / (θ * (2 - θ)) := by
        rw [← (hw.2.2.2.1 T hT).1]
        exact (hw.2.2.2.1 T hT).2.2
      rw [← Finset.sum_mul]
      calc (1 / (T : ℝ)) * ((∑ t ∈ Finset.range T, (1 - θ) ^ (2 * t)) * ‖Δ₀‖ ^ 2)
          ≤ (1 / (T : ℝ)) * ((1 / (θ * (2 - θ))) * ‖Δ₀‖ ^ 2) := by gcongr
        _ = K₁ / (T : ℝ) := by
            dsimp only [K₁]
            ring
  -- Term 2: `C₂ → 0` in probability
  have hF_inner_Δ_aesm : ∀ t : ℕ,
      AEStronglyMeasurable (fun ω ↦ @inner ℝ QuantileL2 _ Δ₀ (F (t + 1) ω)) P := fun t ↦
    (innerSL ℝ Δ₀).continuous.comp_aestronglyMeasurable
      (hE.memLp_four_quantileResidualLp hθ_star μ₀ (Nat.le_add_left 1 t)).aestronglyMeasurable
  have hF_inner_Δ_sq : ∀ t : ℕ,
      Integrable (fun ω ↦ (@inner ℝ QuantileL2 _ Δ₀ (F (t + 1) ω)) ^ 2) P := by
    intro t
    have hF2 := (hE.integrable_quantileResidualLp hθ_star μ₀ (Nat.le_add_left 1 t)).2.1
    refine Integrable.mono' (hF2.mul_const (‖Δ₀‖ ^ 2)) ((hF_inner_Δ_aesm t).pow 2)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hcs := abs_real_inner_le_norm Δ₀ (F (t + 1) ω)
    calc (@inner ℝ QuantileL2 _ Δ₀ (F (t + 1) ω)) ^ 2
        = |@inner ℝ QuantileL2 _ Δ₀ (F (t + 1) ω)| ^ 2 := (sq_abs _).symm
      _ ≤ (‖Δ₀‖ * ‖F (t + 1) ω‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      _ = ‖F (t + 1) ω‖ ^ 2 * ‖Δ₀‖ ^ 2 := by ring
  have hC₂_int : ∀ {T : ℕ}, 1 ≤ T → Integrable (fun ω ↦ (C₂ T ω - 0) ^ 2) P := by
    intro T hT
    have hT0 : T ≠ 0 := by omega
    have hdom : Integrable (fun ω ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        (1 - θ) ^ (2 * t) * (@inner ℝ QuantileL2 _ Δ₀ (F (t + 1) ω)) ^ 2) P :=
      (MeasureTheory.integrable_finsetSum _ fun t _ ↦
        (hF_inner_Δ_sq t).const_mul _).const_mul _
    have haesm : AEStronglyMeasurable (fun ω ↦ (C₂ T ω - 0) ^ 2) P := by
      simp only [C₂, hT0, ↓reduceIte, sub_zero]
      exact ((Finset.aestronglyMeasurable_fun_sum _ fun t _ ↦
        (hF_inner_Δ_aesm t).const_mul _).const_mul _).pow 2
    refine Integrable.mono' hdom haesm (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [C₂, hT0, ↓reduceIte, sub_zero, mul_pow, one_div, inv_pow]
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
    have hcs := sq_sum_range_le_card_mul_sum_sq
      (fun t ↦ (1 - θ) ^ t * @inner ℝ QuantileL2 _ Δ₀ (F (t + 1) ω)) T
    calc ((T : ℝ) ^ 2)⁻¹ *
          (∑ t ∈ Finset.range T, (1 - θ) ^ t * @inner ℝ QuantileL2 _ Δ₀ (F (t + 1) ω)) ^ 2
        ≤ ((T : ℝ) ^ 2)⁻¹ * ((T : ℝ) * ∑ t ∈ Finset.range T,
            ((1 - θ) ^ t * @inner ℝ QuantileL2 _ Δ₀ (F (t + 1) ω)) ^ 2) := by gcongr
      _ = (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
            (1 - θ) ^ (2 * t) * (@inner ℝ QuantileL2 _ Δ₀ (F (t + 1) ω)) ^ 2 := by
          have h1 : ((T : ℝ) ^ 2)⁻¹ * (T : ℝ) = (T : ℝ)⁻¹ := by field_simp [hT_pos.ne']
          rw [← mul_assoc, h1]
          congr 1
          refine Finset.sum_congr rfl fun t _ ↦ by rw [mul_pow, ← pow_mul, mul_comm t 2]
  have hC₂_tend : TendstoInMeasure P C₂ atTop (fun _ ↦ (0 : ℝ)) := by
    refine ProbabilityTheory.tendstoInMeasure_const_of_integral_sq_tendsto_zero P
      (eventually_atTop.2 ⟨1, fun _ hT ↦ hC₂_int hT⟩) ?_
    let K₂ : ℝ := ‖Δ₀‖ ^ 2 * hE.σBound ^ 2 / (θ * (2 - θ))
    refine squeeze_zero' (Eventually.of_forall fun T ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (eventually_atTop.2 ⟨1, fun T hT ↦ ?_⟩)
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun T : ℕ ↦ K₂ / (T : ℝ)) atTop (nhds 0))
    have hT0 : T ≠ 0 := by omega
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
    have hpt : ∀ ω, (C₂ T ω - 0) ^ 2 ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        (1 - θ) ^ (2 * t) * (‖F (t + 1) ω‖ ^ 2 * ‖Δ₀‖ ^ 2) := by
      intro ω
      simp only [C₂, hT0, ↓reduceIte, sub_zero, mul_pow, one_div, inv_pow]
      have hcs := sq_sum_range_le_card_mul_sum_sq
        (fun t ↦ (1 - θ) ^ t * @inner ℝ QuantileL2 _ Δ₀ (F (t + 1) ω)) T
      calc ((T : ℝ) ^ 2)⁻¹ *
            (∑ t ∈ Finset.range T, (1 - θ) ^ t * @inner ℝ QuantileL2 _ Δ₀ (F (t + 1) ω)) ^ 2
          ≤ ((T : ℝ) ^ 2)⁻¹ * ((T : ℝ) * ∑ t ∈ Finset.range T,
              ((1 - θ) ^ t * @inner ℝ QuantileL2 _ Δ₀ (F (t + 1) ω)) ^ 2) := by gcongr
        _ = (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
              (1 - θ) ^ (2 * t) * (@inner ℝ QuantileL2 _ Δ₀ (F (t + 1) ω)) ^ 2 := by
            have h1 : ((T : ℝ) ^ 2)⁻¹ * (T : ℝ) = (T : ℝ)⁻¹ := by field_simp [hT_pos.ne']
            rw [← mul_assoc, h1]
            congr 1
            refine Finset.sum_congr rfl fun t _ ↦ by rw [mul_pow, ← pow_mul, mul_comm t 2]
        _ ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
              (1 - θ) ^ (2 * t) * (‖F (t + 1) ω‖ ^ 2 * ‖Δ₀‖ ^ 2) := by
            gcongr with t _
            have hinner := abs_real_inner_le_norm Δ₀ (F (t + 1) ω)
            calc (@inner ℝ QuantileL2 _ Δ₀ (F (t + 1) ω)) ^ 2
                = |@inner ℝ QuantileL2 _ Δ₀ (F (t + 1) ω)| ^ 2 := (sq_abs _).symm
              _ ≤ (‖Δ₀‖ * ‖F (t + 1) ω‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hinner 2
              _ = ‖F (t + 1) ω‖ ^ 2 * ‖Δ₀‖ ^ 2 := by ring
    have hint_rhs : Integrable (fun ω ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        (1 - θ) ^ (2 * t) * (‖F (t + 1) ω‖ ^ 2 * ‖Δ₀‖ ^ 2)) P :=
      (MeasureTheory.integrable_finsetSum _ fun t _ ↦
        ((hE.integrable_quantileResidualLp hθ_star μ₀
          (Nat.le_add_left 1 t)).2.1.mul_const _).const_mul _).const_mul _
    calc ∫ ω, (C₂ T ω - 0) ^ 2 ∂P
        ≤ ∫ ω, (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
            (1 - θ) ^ (2 * t) * (‖F (t + 1) ω‖ ^ 2 * ‖Δ₀‖ ^ 2) ∂P :=
            integral_mono (hC₂_int hT) hint_rhs hpt
      _ = (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
            (1 - θ) ^ (2 * t) * ((∫ ω, ‖F (t + 1) ω‖ ^ 2 ∂P) * ‖Δ₀‖ ^ 2) := by
            rw [integral_const_mul, MeasureTheory.integral_finsetSum _ fun t _ ↦
              ((hE.integrable_quantileResidualLp hθ_star μ₀
                (Nat.le_add_left 1 t)).2.1.mul_const _).const_mul _]
            congr 1
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [integral_const_mul, integral_mul_const]
      _ = (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
            (1 - θ) ^ (2 * t) * (hE.σ (t + 1) ^ 2 * ‖Δ₀‖ ^ 2) := by
            congr 1
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [(hE.condExp_norm_sq_and_fourth_quantileResidualLp hθ_star μ₀
              (Nat.le_add_left 1 t)).2.1]
      _ ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
            (1 - θ) ^ (2 * t) * (hE.σBound ^ 2 * ‖Δ₀‖ ^ 2) := by
            gcongr with t _
            · exact hE.σ_nonneg (t + 1)
            · exact hE.σ_le_σBound (t + 1)
      _ = (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, (1 - θ) ^ (2 * t)) *
            (hE.σBound ^ 2 * ‖Δ₀‖ ^ 2) := by
            rw [← Finset.sum_mul, mul_assoc]
      _ ≤ (1 / (T : ℝ)) * (1 / (θ * (2 - θ))) * (hE.σBound ^ 2 * ‖Δ₀‖ ^ 2) := by
            have hw_le : (∑ t ∈ Finset.range T, (1 - θ) ^ (2 * t)) ≤ 1 / (θ * (2 - θ)) := by
              rw [← (hw.2.2.2.1 T hT).1]
              exact (hw.2.2.2.1 T hT).2.2
            gcongr
      _ = K₂ / (T : ℝ) := by
            dsimp only [K₂]
            ring
  -- Term 3: `C₃_diff → 0` in probability
  let D : ℕ → Ω → ℝ := fun t ω ↦ ‖F (t + 1) ω‖ ^ 2 - hE.σ (t + 1) ^ 2
  have hD_aesm : ∀ t : ℕ, AEStronglyMeasurable (D t) P := fun t ↦
    ((hE.memLp_four_quantileResidualLp hθ_star μ₀
      (Nat.le_add_left 1 t)).aestronglyMeasurable.norm.pow 2).sub aestronglyMeasurable_const
  have hD_sq_int : ∀ t : ℕ, Integrable (fun ω ↦ D t ω ^ 2) P := by
    intro t
    have hF4 := (hE.integrable_quantileResidualLp hθ_star μ₀ (Nat.le_add_left 1 t)).2.2
    refine Integrable.mono' ((hF4.const_mul 2).add (integrable_const (2 * hE.σ (t + 1) ^ 4)))
      ((hD_aesm t).pow 2) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    dsimp only [D, Pi.add_apply]
    nlinarith [sq_nonneg (‖F (t + 1) ω‖ ^ 2 + hE.σ (t + 1) ^ 2)]
  have hD_prod_int : ∀ t s : ℕ, Integrable (fun ω ↦ D t ω * D s ω) P := by
    intro t s
    refine Integrable.mono' (((hD_sq_int t).add (hD_sq_int s)).div_const 2)
      ((hD_aesm t).mul (hD_aesm s)) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    dsimp only [Pi.add_apply, Pi.div_apply]
    nlinarith [sq_nonneg (|D t ω| - |D s ω|), sq_abs (D t ω), sq_abs (D s ω)]
  have hD_orth : ∀ {s t : ℕ}, s < t → ∫ ω, D t ω * D s ω ∂P = 0 := by
    intro s t hst
    have hDs_sm : StronglyMeasurable[wesHistorySigma E t] (D s) :=
      (((continuous_norm.pow 2).comp_stronglyMeasurable
        (stronglyMeasurable_quantileResidualLp_wesProcess E hθ_star μ₀
          (Nat.le_add_left 1 s))).sub stronglyMeasurable_const).mono
        (wesHistorySigma_mono E (by omega : s + 1 ≤ t))
    have h_comm : (fun ω ↦ D t ω * D s ω) = fun ω ↦ D s ω * D t ω :=
      funext fun ω ↦ mul_comm _ _
    have hDt_int : Integrable (D t) P :=
      (hE.integrable_quantileResidualLp hθ_star μ₀ (Nat.le_add_left 1 t)).2.1.sub
        (integrable_const _)
    have hcond_mul := MeasureTheory.condExp_mul_of_stronglyMeasurable_left hDs_sm
      (hD_prod_int s t) hDt_int
    have hcond_Dt : P[D t | wesHistorySigma E t] =ᵐ[P] 0 := by
      have hcond_F := (hE.condExp_norm_sq_and_fourth_quantileResidualLp hθ_star μ₀
        (Nat.le_add_left 1 t)).1
      simp only [Nat.add_sub_cancel] at hcond_F
      have hsub := MeasureTheory.condExp_sub
        (hE.integrable_quantileResidualLp hθ_star μ₀ (Nat.le_add_left 1 t)).2.1
        (integrable_const (hE.σ (t + 1) ^ 2)) (wesHistorySigma E t)
      have hconst :=
        MeasureTheory.condExp_const (μ := P) (wesHistorySigma_le E t) (hE.σ (t + 1) ^ 2)
      filter_upwards [hsub, hcond_F] with ω h1 h2
      change P[(fun ω' ↦ ‖F (t + 1) ω'‖ ^ 2) - fun _ ↦ hE.σ (t + 1) ^ 2 |
        wesHistorySigma E t] ω = 0
      rw [h1, Pi.sub_apply, h2, hconst, sub_self]
    rw [h_comm, ← integral_condExp (wesHistorySigma_le E t)]
    have hae : P[fun ω ↦ D s ω * D t ω |
        wesHistorySigma E t] =ᵐ[P] 0 := by
      filter_upwards [hcond_mul, hcond_Dt] with ω h1 h2
      change P[D s * D t | wesHistorySigma E t] ω = 0
      rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
    rw [integral_congr_ae hae]
    simp
  have hC₃_tend : TendstoInMeasure P C₃_diff atTop (fun _ ↦ (0 : ℝ)) := by
    refine ProbabilityTheory.tendstoInMeasure_const_of_integral_sq_tendsto_zero P ?_ ?_
    · refine eventually_atTop.2 ⟨1, fun T hT ↦ ?_⟩
      have hT0 : T ≠ 0 := by omega
      have h_eq : (fun ω ↦ (C₃_diff T ω - 0) ^ 2) = fun ω ↦ (1 / (T : ℝ) ^ 2) *
          ((∑ t ∈ Finset.range T, D t ω ^ 2) +
            2 * ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range t, D t ω * D s ω) := by
        ext ω
        simp only [C₃_diff, hT0, ↓reduceIte, sub_zero, mul_pow, one_div, inv_pow]
        rw [sq_sum_range_eq (fun t ↦ D t ω)]
      rw [h_eq]
      refine ((MeasureTheory.integrable_finsetSum _ fun t _ ↦ hD_sq_int t).add
        ((MeasureTheory.integrable_finsetSum _ fun t _ ↦
          MeasureTheory.integrable_finsetSum _ fun s _ ↦ hD_prod_int t s).const_mul 2)).const_mul _
    · let K₃ : ℝ := 2 * hE.κBound + 2 * hE.σBound ^ 4
      refine squeeze_zero' (Eventually.of_forall fun T ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (eventually_atTop.2 ⟨1, fun T hT ↦ ?_⟩)
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
          Tendsto (fun T : ℕ ↦ K₃ / (T : ℝ)) atTop (nhds 0))
      have hT0 : T ≠ 0 := by omega
      have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
      have h_eq : (fun ω ↦ (C₃_diff T ω - 0) ^ 2) = fun ω ↦ (1 / (T : ℝ) ^ 2) *
          ((∑ t ∈ Finset.range T, D t ω ^ 2) +
            2 * ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range t, D t ω * D s ω) := by
        ext ω
        simp only [C₃_diff, hT0, ↓reduceIte, sub_zero, mul_pow, one_div, inv_pow]
        rw [sq_sum_range_eq (fun t ↦ D t ω)]
      have hint1 : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, D t ω ^ 2) P :=
        MeasureTheory.integrable_finsetSum _ fun t _ ↦ hD_sq_int t
      have hint2 : Integrable
          (fun ω ↦ ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range t, D t ω * D s ω) P :=
        MeasureTheory.integrable_finsetSum _ fun t _ ↦
          MeasureTheory.integrable_finsetSum _ fun s _ ↦ hD_prod_int t s
      rw [h_eq, integral_const_mul,
        integral_add (f := fun ω ↦ ∑ t ∈ Finset.range T, D t ω ^ 2)
          (g := fun ω ↦ 2 * ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range t, D t ω * D s ω)
          hint1 (hint2.const_mul 2),
        integral_const_mul, MeasureTheory.integral_finsetSum _ fun t _ ↦ hD_sq_int t,
        MeasureTheory.integral_finsetSum _ fun t _ ↦
          MeasureTheory.integrable_finsetSum _ fun s _ ↦ hD_prod_int t s]
      have hcross_zero : (∑ t ∈ Finset.range T,
          ∫ ω, ∑ s ∈ Finset.range t, D t ω * D s ω ∂P) = 0 := by
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        rw [MeasureTheory.integral_finsetSum _ fun s _ ↦ hD_prod_int t s]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        rw [Finset.mem_range] at hs
        exact hD_orth hs
      rw [hcross_zero, mul_zero, add_zero]
      have hdiag : (∑ t ∈ Finset.range T, ∫ ω, D t ω ^ 2 ∂P) ≤ (T : ℝ) * K₃ := by
        have h_each : ∀ t : ℕ, ∫ ω, D t ω ^ 2 ∂P ≤ K₃ := by
          intro t
          have hF4 := (hE.integrable_quantileResidualLp hθ_star μ₀ (Nat.le_add_left 1 t)).2.2
          have hpt : ∀ ω, D t ω ^ 2 ≤ 2 * ‖F (t + 1) ω‖ ^ 4 + 2 * hE.σ (t + 1) ^ 4 := fun ω ↦ by
            dsimp only [D]
            nlinarith [sq_nonneg (‖F (t + 1) ω‖ ^ 2 + hE.σ (t + 1) ^ 2)]
          calc ∫ ω, D t ω ^ 2 ∂P
              ≤ ∫ ω, (2 * ‖F (t + 1) ω‖ ^ 4 + 2 * hE.σ (t + 1) ^ 4) ∂P :=
                  integral_mono (hD_sq_int t) ((hF4.const_mul 2).add (integrable_const _)) hpt
            _ = 2 * (∫ ω, ‖F (t + 1) ω‖ ^ 4 ∂P) + 2 * hE.σ (t + 1) ^ 4 := by
                  rw [integral_add (f := fun ω ↦ 2 * ‖F (t + 1) ω‖ ^ 4)
                    (g := fun _ ↦ 2 * hE.σ (t + 1) ^ 4) (hF4.const_mul 2) (integrable_const _),
                    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
            _ ≤ 2 * hE.κBound + 2 * hE.σBound ^ 4 := by
                  have h4_le := ((hE.condExp_norm_sq_and_fourth_quantileResidualLp hθ_star μ₀
                    (Nat.le_add_left 1 t)).2.2.2).trans (hE.κ_le_κBound (t + 1))
                  have hσ_le : hE.σ (t + 1) ^ 4 ≤ hE.σBound ^ 4 := by
                    gcongr
                    · exact hE.σ_nonneg (t + 1)
                    · exact hE.σ_le_σBound (t + 1)
                  linarith
            _ = K₃ := rfl
        calc (∑ t ∈ Finset.range T, ∫ ω, D t ω ^ 2 ∂P)
            ≤ ∑ _t ∈ Finset.range T, K₃ := Finset.sum_le_sum fun t _ ↦ h_each t
          _ = (T : ℝ) * K₃ := by simp
      calc (1 / (T : ℝ) ^ 2) * ∑ t ∈ Finset.range T, ∫ ω, D t ω ^ 2 ∂P
          ≤ (1 / (T : ℝ) ^ 2) * ((T : ℝ) * K₃) := by gcongr
        _ = K₃ / (T : ℝ) := by field_simp [hT_pos.ne']
  -- Combine `C₁`, `C₂`, `C₃_diff`
  have hshift_sum : ∀ k : ℕ,
      (∑ i ∈ Finset.Icc 1 k, hE.σ i ^ 2) = ∑ t ∈ Finset.range k, hE.σ (t + 1) ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), Finset.sum_range_succ, ih]
  have hC_split : (fun T ω ↦ wesLossTermC μ₀ μ₀_theta (wesPredictor E θ_star μ₀)
      (wesObservable E θ_star μ₀) θ T ω -
      if T = 0 then 0 else (1 / (T : ℝ)) * ∑ i ∈ Finset.Icc 1 T, hE.σ i ^ 2) =
      fun T ω ↦ (C₁ T - 2 * C₂ T ω) + C₃_diff T ω := by
    ext T ω
    by_cases hT : T = 0
    · subst hT; simp [wesLossTermC, C₁, C₂, C₃_diff]
    · simp only [wesLossTermC, C₁, C₂, C₃_diff, hT, ↓reduceIte]
      have hsum_eq :
          (∑ t ∈ Finset.range T, ‖(1 - θ) ^ t • Δ₀ - F (t + 1) ω‖ ^ 2) -
            (∑ t ∈ Finset.range T, hE.σ (t + 1) ^ 2) =
          (∑ t ∈ Finset.range T, (1 - θ) ^ (2 * t) * ‖Δ₀‖ ^ 2) -
            2 * (∑ t ∈ Finset.range T, (1 - θ) ^ t * @inner ℝ QuantileL2 _ Δ₀ (F (t + 1) ω)) +
            ∑ t ∈ Finset.range T, (‖F (t + 1) ω‖ ^ 2 - hE.σ (t + 1) ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (pow_nonneg (by linarith) _),
          real_inner_smul_left]
        ring
      change (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, ‖(1 - θ) ^ t • Δ₀ - F (t + 1) ω‖ ^ 2) -
          (1 / (T : ℝ)) * (∑ i ∈ Finset.Icc 1 T, hE.σ i ^ 2) = _
      rw [hshift_sum T, ← mul_sub, hsum_eq]
      ring
  rw [hC_split]
  have h1 := ProbabilityTheory.tendstoInMeasure_const_of_tendsto P hC₁_lim
  have h2 := ProbabilityTheory.tendstoInMeasure_const_mul_const P 2 0 hC₂_tend
  rw [mul_zero] at h2
  have h12 := ProbabilityTheory.tendstoInMeasure_sub_const P h1 h2
  rw [sub_zero] at h12
  have h123 := ProbabilityTheory.tendstoInMeasure_add_const P h12 hC₃_tend
  rwa [zero_add] at h123

/-- Under `WesStandingAssumption` and existence of the Cesàro variance limit `C_inf`,
$C_T(\theta) \overset{p}{\longrightarrow} C_\infty \ge 0$
(`\label{apx:proof_C_T_convergence}`). -/
theorem WesStandingAssumption.tendstoInMeasure_wesLossTermC {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E)
    {θ_star : ℝ} (hθ_star : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ μ₀_theta : TauCeti.WassersteinSpace 2 ℝ) {θ C_inf : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hcesaro : Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ i ∈ Finset.Icc 1 T, hE.σ i ^ 2)
      atTop (nhds C_inf)) :
    TendstoInMeasure P
      (wesLossTermC μ₀ μ₀_theta (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) θ)
      atTop (fun _ ↦ C_inf) ∧ 0 ≤ C_inf := by
  have := hE.isProbabilityMeasure
  have hC_nonneg : 0 ≤ C_inf :=
    ge_of_tendsto' hcesaro fun T ↦ by positivity
  let a : ℕ → ℝ := fun T ↦
    if T = 0 then 0 else (1 / (T : ℝ)) * ∑ i ∈ Finset.Icc 1 T, hE.σ i ^ 2
  have ha_lim : Tendsto a atTop (nhds C_inf) :=
    hcesaro.congr' (eventually_atTop.2 ⟨1, fun T hT ↦ by
      dsimp only [a]
      exact (ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega)).symm⟩)
  have h1 := hE.tendstoInMeasure_wesLossTermC_sub_cesaro hθ_star μ₀ μ₀_theta hθ0 hθ1
  have h2 := ProbabilityTheory.tendstoInMeasure_const_of_tendsto P ha_lim
  have h3 := ProbabilityTheory.tendstoInMeasure_add_const P h1 h2
  have heq : (fun T ω ↦
      (wesLossTermC μ₀ μ₀_theta (wesPredictor E θ_star μ₀)
        (wesObservable E θ_star μ₀) θ T ω - a T) + a T) =
      wesLossTermC μ₀ μ₀_theta (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) θ := by
    ext T ω
    ring
  rw [heq, zero_add] at h3
  exact ⟨h3, hC_nonneg⟩

/-! ### 4. Pointwise Convergence Theorem (`\label{thm:pointwise_convergence}`,
`main.tex:563-569`) -/

/-- Deterministic limiting predictive loss function
$L_\infty(\theta) := \frac{C_\infty}{\theta(2 - \theta)} (\theta - \theta_*)^2 + C_\infty$
(`main.tex:566`, `appendix.tex:515`). -/
def wesLimitLoss (C_inf θ_star θ : ℝ) : ℝ :=
  (C_inf / (θ * (2 - θ))) * (θ - θ_star) ^ 2 + C_inf

/-- Unfolding of `wesLimitLoss`. -/
theorem wesLimitLoss_def (C_inf θ_star θ : ℝ) :
    wesLimitLoss C_inf θ_star θ =
      (C_inf / (θ * (2 - θ))) * (θ - θ_star) ^ 2 + C_inf := by
  unfold wesLimitLoss
  rfl

/-- **Pointwise Convergence (`\label{thm:pointwise_convergence}`, `main.tex:563-569`)**:
under `WesStandingAssumption` and existence of the Cesàro variance limit
$C_\infty = \lim_{T \to \infty} \frac{1}{T} \sum_{t=1}^T \sigma_t^2$, for every
$\theta \in (0, 1)$,
$$L_T(\theta) \overset{p}{\longrightarrow} L_\infty(\theta) =
\frac{C_\infty}{\theta(2 - \theta)}(\theta - \theta_*)^2 + C_\infty,$$
where $C_\infty \ge 0$ and $A_\infty(\theta) = \frac{C_\infty}{\theta(2 - \theta)} > 0$
whenever $C_\infty > 0$. -/
theorem WesStandingAssumption.tendstoInMeasure_wesPredictiveLoss {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E)
    {θ_star : ℝ} (hθ_star : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ μ₀_theta : TauCeti.WassersteinSpace 2 ℝ) {θ C_inf : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hcesaro : Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ i ∈ Finset.Icc 1 T, hE.σ i ^ 2)
      atTop (nhds C_inf)) :
    TendstoInMeasure P (wesPredictiveLoss μ₀_theta (wesObservable E θ_star μ₀) θ)
      atTop (fun _ ↦ wesLimitLoss C_inf θ_star θ) ∧
      0 ≤ C_inf ∧ (0 < C_inf → 0 < C_inf / (θ * (2 - θ))) := by
  have := hE.isProbabilityMeasure
  have hθ_mem : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ0.le, hθ1.le⟩
  have hden2 : 0 < θ * (2 - θ) := by nlinarith
  have hA := hE.tendstoInMeasure_wesLossTermA hθ_star μ₀ hθ0 hθ1 hcesaro
  have hB := hE.tendstoInMeasure_wesLossTermB hθ_star μ₀ μ₀_theta hθ0 hθ1
  obtain ⟨hC, hC_nonneg⟩ := hE.tendstoInMeasure_wesLossTermC hθ_star μ₀ μ₀_theta hθ0 hθ1 hcesaro
  have hA_scaled : TendstoInMeasure P
      (fun T ω ↦ (θ - θ_star) ^ 2 *
        wesLossTermA (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) θ T ω)
      atTop (fun _ ↦ (θ - θ_star) ^ 2 * (C_inf / (θ * (2 - θ)))) :=
    ProbabilityTheory.tendstoInMeasure_const_mul_const P _ _ hA
  have hB_scaled : TendstoInMeasure P
      (fun T ω ↦ (2 * (θ - θ_star)) *
        wesLossTermB μ₀ μ₀_theta (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) θ T ω)
      atTop (fun _ ↦ (2 * (θ - θ_star)) * 0) :=
    ProbabilityTheory.tendstoInMeasure_const_mul_const P _ _ hB
  have hAB := ProbabilityTheory.tendstoInMeasure_add_const P hA_scaled hB_scaled
  have hABC := ProbabilityTheory.tendstoInMeasure_add_const P hAB hC
  have heq_fn : (fun T ω ↦
      ((θ - θ_star) ^ 2 *
        wesLossTermA (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) θ T ω +
      (2 * (θ - θ_star)) *
        wesLossTermB μ₀ μ₀_theta (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) θ T ω) +
      wesLossTermC μ₀ μ₀_theta (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) θ T ω) =
      wesPredictiveLoss μ₀_theta (wesObservable E θ_star μ₀) θ := by
    ext T ω
    rw [wesPredictiveLoss_eq_quadratic E hθ_star hθ_mem μ₀ μ₀_theta T ω]
    ring
  have heq_lim : (θ - θ_star) ^ 2 * (C_inf / (θ * (2 - θ))) + (2 * (θ - θ_star)) * 0 + C_inf =
      wesLimitLoss C_inf θ_star θ := by
    dsimp only [wesLimitLoss]
    ring
  rw [heq_fn, heq_lim] at hABC
  exact ⟨hABC, hC_nonneg, fun hC_pos ↦ div_pos hC_pos hden2⟩

end Papers.arxiv_2606_05560
