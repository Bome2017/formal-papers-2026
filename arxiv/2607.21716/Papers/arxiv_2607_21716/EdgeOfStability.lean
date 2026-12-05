module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandru Meterez, Pranav Ajit Nair, Depen
   Morwani, Cengiz Pehlevan, Sham Kakade, Alex Damian, "A Defense of the Quadratic Model",
   arXiv:2607.21716 (v1), https://arxiv.org/abs/2607.21716v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Edge of Stability, Mean-Square Stability, and Lyapunov Stability on Quadratics

This module formalizes the Edge of Stability section of *A Defense of the Quadratic Model*
(Meterez, Nair, Morwani, Pehlevan, Kakade, Damian, `arXiv:2607.21716v1`) in Lean with standard
axioms:
1. Deterministic critical learning rate $\eta_{\mathrm{crit}} = 2 / \lambda_1(H)$, eigenmode
   contraction equivalence $|1 - \eta \lambda| < 1 \iff 0 < \eta < 2 / \lambda$, Adam second-moment
   EMA decay $\nu_t = \beta_2^t \nu_0 \le \exp(-(1 - \beta_2) t) \nu_0$, and rare-token spike steps.
2. SGD linear dynamical system on a quadratic:
   $\theta_{t+1} - \theta^\star = (I - \eta H_{\mathcal{B}})(\theta_t - \theta^\star) -
   \eta \nabla \mathcal{L}_{\mathcal{B}}(\theta^\star)$.
3. Mean-square vs. Lyapunov stability, Jensen's inequality
   $\mathbb{E}[\log \|\theta\|] = \tfrac{1}{2}\mathbb{E}[\log \|\theta\|^2] \le
   \tfrac{1}{2}\log \mathbb{E}[\|\theta\|^2]$, the two-loss 1D heavy-tail separation example
   ($\mathbb{P}(\theta_t = 0) = 1 - 2^{-t} \to 1$, $\mathbb{E}[\theta_t^2] = 2^t \theta_0^2 \to
   \infty$), and Lyapunov non-monotonicity under learning-rate halving.
4. Second-moment recurrence $\Sigma_{t+1} = \Phi_{\eta, B}[\Sigma_t] + \eta^2 C$, temperature
   decomposition $\tau = \eta / B$, monotonicity and critical thresholds of
   $\mathcal{S}_{\mathrm{MSE}}$, wedge bounds in $(\eta, B)$ space, and a 2D two-sample witness.

## Main declarations

* `Papers.arxiv_2607_21716.deterministicEosThreshold`,
  `Papers.arxiv_2607_21716.abs_gdModeMultiplier_lt_one_iff`,
  `Papers.arxiv_2607_21716.zeroGradEmaBuffer_le_exp`
* `Papers.arxiv_2607_21716.sgdQuadStep_sub_star`,
  `Papers.arxiv_2607_21716.IsMeanSquareStableSeq`,
  `Papers.arxiv_2607_21716.IsLyapunovStableSeq`,
  `Papers.arxiv_2607_21716.expected_log_norm_le_half_log_expected_sq`
* `Papers.arxiv_2607_21716.twoLossSecondMoment_eq`,
  `Papers.arxiv_2607_21716.tendsto_twoLossSecondMoment_atTop`,
  `Papers.arxiv_2607_21716.twoLossLyapunovExponent_pos`
* `Papers.arxiv_2607_21716.expected_vecOuter_sgd_step`,
  `Papers.arxiv_2607_21716.msStableSet_monotonic`,
  `Papers.arxiv_2607_21716.msStableSet_lt_eta_crit`,
  `Papers.arxiv_2607_21716.msStableSet_lt_tau_crit`,
  `Papers.arxiv_2607_21716.msStableSet_wedge_bounds`,
  `Papers.arxiv_2607_21716.example_param_mem_msStableSet`

## Source correspondence

* Section 5 & Section 5.1 ->
  `deterministicEosThreshold`, `gdModeMultiplier`, `gdModeStep`,
  `abs_gdModeMultiplier_lt_one_iff`, `zeroGradEmaBuffer`, `rareEventHorizon`,
  `zeroGradEmaBuffer_le_exp`, `tendsto_zeroGradEmaBuffer_zero`, `preconditionedSpikeStep`
* Section 5.2, Eq. (2),
  Definition 1 & two-loss 1D examples -> `minibatchQuadGrad`, `sgdQuadStep`,
  `sgdContractionMatrix`, `sgdQuadStep_sub_star`, `IsMeanSquareStableSeq`, `IsLyapunovStableSeq`,
  `expected_log_norm_eq_half_expected_log_sq`, `expected_log_norm_le_half_log_expected_sq`,
  `twoLossSecondMoment_eq`, `tendsto_twoLossSecondMoment_atTop`, `twoLossLyapunovExponent_pos`
* Section 5.2, Proposition 1 & Figure 6 -> `vecOuter`,
  `trace_vecOuter`, `msOperator`, `expected_vecOuter_sgd_step`, `sgdTemperature`,
  `sampleHessianCovOp`, `msTempOperator`, `frobInner`, `msRayleigh`, `IsMeanSquareStableParam`,
  `msStableSet`, `msStableSet_monotonic`, `msStableSet_lt_eta_crit`, `tauCritAlong`,
  `msStableSet_lt_tau_crit`, `criticalBatchSize`, `msStableSet_wedge_bounds`,
  `example_param_mem_msStableSet`

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2607_21716

open Matrix BigOperators Filter Topology
open scoped MatrixOrder

/-! ### 1. Deterministic Edge of Stability and Rare-Event Second-Moment Collapse -/

/-- The deterministic Edge of Stability critical learning rate
$\eta_{\mathrm{crit}} = 2 / \lambda_1$ for gradient descent on a quadratic with top Hessian
eigenvalue $\lambda_1$. -/
def deterministicEosThreshold (lam1 : ℝ) : ℝ := 2 / lam1
theorem deterministicEosThreshold_def (lam1 : ℝ) : deterministicEosThreshold lam1 = 2 / lam1 := rfl
@[simp, grind =] theorem deterministicEosThreshold_apply (lam1 : ℝ) :
    deterministicEosThreshold lam1 = 2 / lam1 := rfl

/-- The single-step scalar contraction factor $1 - \eta \lambda$ of gradient descent along a
Hessian eigenmode with eigenvalue $\lambda$. -/
def gdModeMultiplier (η lam : ℝ) : ℝ := 1 - η * lam
theorem gdModeMultiplier_def (η lam : ℝ) : gdModeMultiplier η lam = 1 - η * lam := rfl
@[simp, grind =] theorem gdModeMultiplier_apply (η lam : ℝ) :
    gdModeMultiplier η lam = 1 - η * lam := rfl

/-- One step of deterministic gradient descent along a quadratic eigenmode with eigenvalue
$\lambda$ and step size $\eta$. -/
def gdModeStep (η lam x : ℝ) : ℝ := gdModeMultiplier η lam * x
theorem gdModeStep_def (η lam x : ℝ) : gdModeStep η lam x = (1 - η * lam) * x := rfl
@[simp, grind =] theorem gdModeStep_apply (η lam x : ℝ) :
    gdModeStep η lam x = (1 - η * lam) * x := rfl

/-- Along an eigenmode with positive eigenvalue $\lambda > 0$, gradient descent is strictly
contractive ($|1 - \eta \lambda| < 1$) if and only if $0 < \eta < 2 / \lambda$. -/
theorem abs_gdModeMultiplier_lt_one_iff {η lam : ℝ} (hlam : 0 < lam) :
    |gdModeMultiplier η lam| < 1 ↔ 0 < η ∧ η < deterministicEosThreshold lam := by
  rw [gdModeMultiplier_def, deterministicEosThreshold_def, abs_lt]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨pos_of_mul_pos_left (by linarith) (le_of_lt hlam), ?_⟩
    rw [lt_div_iff₀ hlam]; linarith
  · rintro ⟨hη_pos, hη_lt⟩
    rw [lt_div_iff₀ hlam] at hη_lt
    have hmul_pos : 0 < η * lam := mul_pos hη_pos hlam
    constructor <;> linarith

/-- Perturbing the critical step size $\eta_{\mathrm{crit}} = 2 / \lambda$ upward to
$(1 + \epsilon) \eta_{\mathrm{crit}}$ with $\epsilon > 0$ makes $|1 - \eta \lambda| > 1$. -/
theorem abs_gdModeMultiplier_gt_one_of_inflate {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) :
    1 < |gdModeMultiplier ((1 + ε) * deterministicEosThreshold lam) lam| := by
  rw [gdModeMultiplier_def, deterministicEosThreshold_def]
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hval : 1 - (1 + ε) * (2 / lam) * lam = -(1 + 2 * ε) := by field_simp [hlam_ne]; ring
  rw [hval, abs_neg, abs_of_pos (by linarith)]; linarith

/-- Perturbing the critical step size $\eta_{\mathrm{crit}} = 2 / \lambda$ downward to
$(1 - \epsilon) \eta_{\mathrm{crit}}$ with $0 < \epsilon < 1$ keeps $|1 - \eta \lambda| < 1$. -/
theorem abs_gdModeMultiplier_lt_one_of_deflate {lam ε : ℝ}
    (hlam : 0 < lam) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    |gdModeMultiplier ((1 - ε) * deterministicEosThreshold lam) lam| < 1 := by
  rw [abs_gdModeMultiplier_lt_one_iff hlam]
  have hcrit : 0 < deterministicEosThreshold lam := div_pos zero_lt_two hlam
  refine ⟨mul_pos (by linarith) hcrit, by nlinarith⟩

/-- Evolution of Adam's second-moment EMA buffer $\nu_t = \beta_2^t \nu_0$ across $t$ consecutive
minibatches in which a rare token or inactive neuron receives zero gradient. -/
def zeroGradEmaBuffer (β₂ ν₀ : ℝ) (t : ℕ) : ℝ := β₂ ^ t * ν₀
theorem zeroGradEmaBuffer_def (β₂ ν₀ : ℝ) (t : ℕ) : zeroGradEmaBuffer β₂ ν₀ t = β₂ ^ t * ν₀ := rfl
@[simp, grind =] theorem zeroGradEmaBuffer_zero (β₂ ν₀ : ℝ) : zeroGradEmaBuffer β₂ ν₀ 0 = ν₀ := by
  simp [zeroGradEmaBuffer]
@[simp, grind =] theorem zeroGradEmaBuffer_succ (β₂ ν₀ : ℝ) (t : ℕ) :
    zeroGradEmaBuffer β₂ ν₀ (t + 1) = β₂ * zeroGradEmaBuffer β₂ ν₀ t := by
  simp [zeroGradEmaBuffer, pow_succ', mul_assoc]

/-- The characteristic step horizon $\tau_{\mathrm{rare}} = 1 / (1 - \beta_2)$ over which an
unobserved token's second-moment buffer decays by a constant factor. -/
def rareEventHorizon (β₂ : ℝ) : ℝ := 1 / (1 - β₂)
theorem rareEventHorizon_def (β₂ : ℝ) : rareEventHorizon β₂ = 1 / (1 - β₂) := rfl
@[simp, grind =] theorem rareEventHorizon_apply (β₂ : ℝ) :
    rareEventHorizon β₂ = 1 / (1 - β₂) := rfl

/-- When a token or neuron receives zero gradient for $t$ steps, its second-moment EMA buffer is
bounded above by the exponential decay envelope $\exp(-(1 - \beta_2) t) \nu_0$. -/
theorem zeroGradEmaBuffer_le_exp {β₂ ν₀ : ℝ} (hβ₀ : 0 ≤ β₂) (hν : 0 ≤ ν₀) (t : ℕ) :
    zeroGradEmaBuffer β₂ ν₀ t ≤ Real.exp (-(1 - β₂) * (t : ℝ)) * ν₀ := by
  rw [zeroGradEmaBuffer_def]
  refine mul_le_mul_of_nonneg_right ?_ hν
  have hbase : β₂ ≤ Real.exp (-(1 - β₂)) := by
    have h := Real.add_one_le_exp (-(1 - β₂)); linarith
  have hpow : β₂ ^ t ≤ (Real.exp (-(1 - β₂))) ^ t := pow_le_pow_left₀ hβ₀ hbase t
  have hexp : (Real.exp (-(1 - β₂))) ^ t = Real.exp (-(1 - β₂) * (t : ℝ)) := by
    rw [← Real.exp_nat_mul, mul_comm]
  linarith

/-- For $0 \le \beta_2 < 1$, the second-moment EMA buffer of an unobserved token converges to $0$
as $t \to \infty$. -/
theorem tendsto_zeroGradEmaBuffer_zero {β₂ : ℝ} (hβ₀ : 0 ≤ β₂) (hβ₁ : β₂ < 1) (ν₀ : ℝ) :
    Tendsto (zeroGradEmaBuffer β₂ ν₀) atTop (nhds 0) := by
  unfold zeroGradEmaBuffer
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀ hβ₁).mul_const ν₀

/-- The magnitude of a preconditioned gradient update $|g| / (\sqrt{\nu} + \epsilon)$ when a rare
token reoccurs with gradient $g$ against a decayed second-moment entry $\nu$. -/
def preconditionedSpikeStep (g ν ε : ℝ) : ℝ := |g| / (Real.sqrt ν + ε)
theorem preconditionedSpikeStep_def (g ν ε : ℝ) :
    preconditionedSpikeStep g ν ε = |g| / (Real.sqrt ν + ε) := rfl
@[simp, grind =] theorem preconditionedSpikeStep_apply (g ν ε : ℝ) :
    preconditionedSpikeStep g ν ε = |g| / (Real.sqrt ν + ε) := rfl

/-- As the second-moment buffer $\nu$ decays toward $0$, the preconditioned update step grows
monotonically, exceeding $|g| / (2 \epsilon)$ whenever $\nu \le \epsilon^2$. -/
theorem preconditionedSpikeStep_ge_half_div_eps {g ν ε : ℝ} (hν_le : ν ≤ ε ^ 2) (hε : 0 < ε) :
    |g| / (2 * ε) ≤ preconditionedSpikeStep g ν ε := by
  rw [preconditionedSpikeStep_def]
  have hsqrt : Real.sqrt ν ≤ ε :=
    (Real.sqrt_le_sqrt hν_le).trans_eq (Real.sqrt_sq (le_of_lt hε))
  have hdenom_pos : 0 < Real.sqrt ν + ε := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg ν) hε
  exact div_le_div_of_nonneg_left (abs_nonneg g) hdenom_pos (by linarith)

/-! ### 2. Equation (2): SGD Linear Dynamical System on a Quadratic -/

/-- The affine gradient $\nabla \mathcal{L}_{\mathcal{B}}(\theta) =
\nabla \mathcal{L}_{\mathcal{B}}(\theta^\star) + H_{\mathcal{B}}(\theta - \theta^\star)$ of a
quadratic minibatch objective expanded around $\theta^\star$. -/
def minibatchQuadGrad {ι : Type*} [Fintype ι]
    (H_B : Matrix ι ι ℝ) (θ_star g_star θ : ι → ℝ) : ι → ℝ :=
  g_star + H_B *ᵥ (θ - θ_star)
theorem minibatchQuadGrad_def {ι : Type*} [Fintype ι]
    (H_B : Matrix ι ι ℝ) (θ_star g_star θ : ι → ℝ) :
    minibatchQuadGrad H_B θ_star g_star θ = g_star + H_B *ᵥ (θ - θ_star) := rfl
@[simp, grind =] theorem minibatchQuadGrad_at_star {ι : Type*} [Fintype ι]
    (H_B : Matrix ι ι ℝ) (θ_star g_star : ι → ℝ) :
    minibatchQuadGrad H_B θ_star g_star θ_star = g_star := by simp [minibatchQuadGrad]
theorem minibatchQuadGrad_sub_at_star {ι : Type*} [Fintype ι]
    (H_B : Matrix ι ι ℝ) (θ_star g_star θ : ι → ℝ) :
    minibatchQuadGrad H_B θ_star g_star θ - minibatchQuadGrad H_B θ_star g_star θ_star =
      H_B *ᵥ (θ - θ_star) := by simp [minibatchQuadGrad]

/-- One step of SGD with learning rate $\eta$ on a quadratic minibatch objective with Hessian
$H_{\mathcal{B}}$ and reference gradient $g^\star = \nabla \mathcal{L}_{\mathcal{B}}(\theta^\star)$.
-/
def sgdQuadStep {ι : Type*} [Fintype ι]
    (η : ℝ) (H_B : Matrix ι ι ℝ) (θ_star g_star θ : ι → ℝ) : ι → ℝ :=
  θ - η • minibatchQuadGrad H_B θ_star g_star θ
theorem sgdQuadStep_def {ι : Type*} [Fintype ι]
    (η : ℝ) (H_B : Matrix ι ι ℝ) (θ_star g_star θ : ι → ℝ) :
    sgdQuadStep η H_B θ_star g_star θ = θ - η • minibatchQuadGrad H_B θ_star g_star θ := rfl

/-- The stochastic contraction matrix $I - \eta H_{\mathcal{B}}$ governing the homogeneous part of
the SGD linear dynamical system on a quadratic. -/
def sgdContractionMatrix {ι : Type*} [DecidableEq ι] (η : ℝ) (H_B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  1 - η • H_B
theorem sgdContractionMatrix_def {ι : Type*} [DecidableEq ι] (η : ℝ) (H_B : Matrix ι ι ℝ) :
    sgdContractionMatrix η H_B = 1 - η • H_B := rfl
theorem sgdContractionMatrix_transpose {ι : Type*} [DecidableEq ι]
    (η : ℝ) {H_B : Matrix ι ι ℝ} (hH : H_B.IsHermitian) :
    (sgdContractionMatrix η H_B)ᵀ = sgdContractionMatrix η H_B := by
  have hHT : H_Bᵀ = H_B := hH
  simp [sgdContractionMatrix, Matrix.transpose_sub, hHT]

/-- The SGD update on a quadratic decomposes the parameter displacement $\theta - \theta^\star$ into
a stochastic contraction $(I - \eta H_{\mathcal{B}})(\theta - \theta^\star)$ minus additive gradient
noise $\eta \nabla \mathcal{L}_{\mathcal{B}}(\theta^\star)$. -/
theorem sgdQuadStep_sub_star {ι : Type*} [Fintype ι] [DecidableEq ι]
    (η : ℝ) (H_B : Matrix ι ι ℝ) (θ_star g_star θ : ι → ℝ) :
    sgdQuadStep η H_B θ_star g_star θ - θ_star =
      sgdContractionMatrix η H_B *ᵥ (θ - θ_star) - η • g_star := by
  ext i
  simp [sgdQuadStep, minibatchQuadGrad, sgdContractionMatrix, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec]
  ring

/-! ### 3. Definition 1: Mean-Square Stability, Lyapunov Stability, and Jensen's Inequality -/

/-- A sequence of expected squared norms $\mathbb{E}[\|\theta_t\|^2]$ is mean-square stable if it
converges to a finite real limit as $t \to \infty$. -/
def IsMeanSquareStableSeq (meanSquareSeq : ℕ → ℝ) : Prop :=
  ∃ L : ℝ, Tendsto meanSquareSeq atTop (nhds L)
theorem isMeanSquareStableSeq_iff (meanSquareSeq : ℕ → ℝ) :
    IsMeanSquareStableSeq meanSquareSeq ↔ ∃ L : ℝ, Tendsto meanSquareSeq atTop (nhds L) := Iff.rfl

/-- A sequence of expected squared norms $\mathbb{E}[\|\theta_t\|^2]$ is mean-square bounded if it
remains bounded above by a finite constant across all steps $t$. -/
def IsMeanSquareBoundedSeq (meanSquareSeq : ℕ → ℝ) : Prop := ∃ M : ℝ, ∀ t : ℕ, meanSquareSeq t ≤ M
theorem isMeanSquareBoundedSeq_iff (meanSquareSeq : ℕ → ℝ) :
    IsMeanSquareBoundedSeq meanSquareSeq ↔ ∃ M : ℝ, ∀ t : ℕ, meanSquareSeq t ≤ M := Iff.rfl

/-- A sequence of expected log-norms $\mathbb{E}[\log \|\theta_t\|]$ is Lyapunov stable if it
converges to a finite real limit as $t \to \infty$. -/
def IsLyapunovStableSeq (lyapunovSeq : ℕ → ℝ) : Prop := ∃ L : ℝ, Tendsto lyapunovSeq atTop (nhds L)
theorem isLyapunovStableSeq_iff (lyapunovSeq : ℕ → ℝ) :
    IsLyapunovStableSeq lyapunovSeq ↔ ∃ L : ℝ, Tendsto lyapunovSeq atTop (nhds L) := Iff.rfl

/-- A sequence of expected log-norms $\mathbb{E}[\log \|\theta_t\|]$ is Lyapunov bounded if it
remains bounded above by a finite constant across all steps $t$. -/
def IsLyapunovBoundedSeq (lyapunovSeq : ℕ → ℝ) : Prop := ∃ M : ℝ, ∀ t : ℕ, lyapunovSeq t ≤ M
theorem isLyapunovBoundedSeq_iff (lyapunovSeq : ℕ → ℝ) :
    IsLyapunovBoundedSeq lyapunovSeq ↔ ∃ M : ℝ, ∀ t : ℕ, lyapunovSeq t ≤ M := Iff.rfl

/-- Every mean-square stable sequence is mean-square bounded. -/
theorem isMeanSquareBoundedSeq_of_isMeanSquareStableSeq {meanSquareSeq : ℕ → ℝ}
    (h : IsMeanSquareStableSeq meanSquareSeq) : IsMeanSquareBoundedSeq meanSquareSeq := by
  rcases h with ⟨L, hL⟩
  rcases Metric.tendsto_atTop.mp hL 1 zero_lt_one with ⟨N, hN⟩
  classical
  let B := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ meanSquareSeq
  refine ⟨max (L + 1) B, fun t ↦ ?_⟩
  by_cases ht : N ≤ t
  · have hdist := hN t ht
    rw [Real.dist_eq, abs_lt] at hdist
    exact le_trans (by linarith) (le_max_left (L + 1) B)
  · have hmem : t ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    exact le_trans (Finset.le_sup' meanSquareSeq hmem) (le_max_right (L + 1) B)

/-- The expected log-norm $\mathbb{E}[\log \|\theta\|]$ equals one half of the expected log squared
norm $\tfrac{1}{2} \mathbb{E}[\log \|\theta\|^2]$. -/
theorem expected_log_norm_eq_half_expected_log_sq {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (norm_θ : Ω → ℝ) :
    (∑ ω : Ω, p ω * Real.log (norm_θ ω)) =
      (1 / 2 : ℝ) * ∑ ω : Ω, p ω * Real.log (norm_θ ω ^ 2) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Real.log_pow, Nat.cast_ofNat]; ring

/-- By Jensen's inequality for the concave logarithm, the expected log-norm satisfies
$\mathbb{E}[\log \|\theta\|] \le \tfrac{1}{2} \log \mathbb{E}[\|\theta\|^2]$. -/
theorem expected_log_norm_le_half_log_expected_sq {Ω : Type*} [Fintype Ω]
    {p : Ω → ℝ} (hp_nonneg : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω : Ω, p ω = 1)
    {norm_θ : Ω → ℝ} (hpos : ∀ ω, 0 < norm_θ ω) :
    (∑ ω : Ω, p ω * Real.log (norm_θ ω)) ≤
      (1 / 2 : ℝ) * Real.log (∑ ω : Ω, p ω * norm_θ ω ^ 2) := by
  rw [expected_log_norm_eq_half_expected_log_sq p norm_θ]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set E := ∑ ω : Ω, p ω * norm_θ ω ^ 2
  have hE_pos : 0 < E := by
    have h_exists : ∃ ω ∈ (Finset.univ : Finset Ω), 0 < p ω := by
      by_contra! hall
      have : (∑ ω : Ω, p ω) ≤ 0 := Finset.sum_nonpos fun ω hω ↦ hall ω hω
      linarith
    rcases h_exists with ⟨ω₀, hω₀, hp₀⟩
    exact Finset.sum_pos' (fun ω _ ↦ mul_nonneg (hp_nonneg ω) (sq_nonneg _))
      ⟨ω₀, hω₀, mul_pos hp₀ (sq_pos_of_pos (hpos ω₀))⟩
  have hterm : ∀ ω : Ω,
      p ω * Real.log (norm_θ ω ^ 2) ≤ p ω * Real.log E + p ω * (norm_θ ω ^ 2 / E - 1) := by
    intro ω
    have hq_pos : 0 < norm_θ ω ^ 2 / E := div_pos (sq_pos_of_pos (hpos ω)) hE_pos
    have hlog_div : Real.log (norm_θ ω ^ 2 / E) ≤ norm_θ ω ^ 2 / E - 1 :=
      Real.log_le_sub_one_of_pos hq_pos
    rw [Real.log_div (ne_of_gt (sq_pos_of_pos (hpos ω))) (ne_of_gt hE_pos)] at hlog_div
    have h_ineq : Real.log (norm_θ ω ^ 2) ≤ Real.log E + (norm_θ ω ^ 2 / E - 1) := by linarith
    calc
      p ω * Real.log (norm_θ ω ^ 2) ≤ p ω * (Real.log E + (norm_θ ω ^ 2 / E - 1)) :=
        mul_le_mul_of_nonneg_left h_ineq (hp_nonneg ω)
      _ = p ω * Real.log E + p ω * (norm_θ ω ^ 2 / E - 1) := by ring
  calc
    (∑ ω : Ω, p ω * Real.log (norm_θ ω ^ 2)) ≤
        ∑ ω : Ω, (p ω * Real.log E + p ω * (norm_θ ω ^ 2 / E - 1)) :=
      Finset.sum_le_sum fun ω _ ↦ hterm ω
    _ = (∑ ω : Ω, p ω) * Real.log E + ((∑ ω : Ω, p ω * norm_θ ω ^ 2) / E - ∑ ω : Ω, p ω) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_div]
      congr 1
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ω _ ↦ by ring
    _ = Real.log E := by rw [hp_sum, div_self (ne_of_gt hE_pos)]; ring

/-- By Jensen's inequality, any sequence of positive-norm random iterates whose expected squared
norm is bounded above by $M > 0$ has its expected log-norm bounded above by $\tfrac{1}{2} \log M$,
so mean-square boundedness implies Lyapunov boundedness. -/
theorem isLyapunovBoundedSeq_of_isMeanSquareBoundedSeq {Ω : Type*} [Fintype Ω]
    {p : Ω → ℝ} (hp_nonneg : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω : Ω, p ω = 1)
    {norm_θ : ℕ → Ω → ℝ} (hpos : ∀ t ω, 0 < norm_θ t ω)
    {M : ℝ} (hM : ∀ t, (∑ ω : Ω, p ω * norm_θ t ω ^ 2) ≤ M) :
    IsLyapunovBoundedSeq (fun t ↦ ∑ ω : Ω, p ω * Real.log (norm_θ t ω)) := by
  refine ⟨(1 / 2 : ℝ) * Real.log M, fun t ↦ ?_⟩
  have hE_pos : 0 < ∑ ω : Ω, p ω * norm_θ t ω ^ 2 := by
    have h_exists : ∃ ω ∈ (Finset.univ : Finset Ω), 0 < p ω := by
      by_contra! hall
      have : (∑ ω : Ω, p ω) ≤ 0 := Finset.sum_nonpos fun ω hω ↦ hall ω hω
      linarith
    rcases h_exists with ⟨ω₀, hω₀, hp₀⟩
    exact Finset.sum_pos' (fun ω _ ↦ mul_nonneg (hp_nonneg ω) (sq_nonneg _))
      ⟨ω₀, hω₀, mul_pos hp₀ (sq_pos_of_pos (hpos t ω₀))⟩
  calc
    (∑ ω : Ω, p ω * Real.log (norm_θ t ω)) ≤
        (1 / 2 : ℝ) * Real.log (∑ ω : Ω, p ω * norm_θ t ω ^ 2) :=
      expected_log_norm_le_half_log_expected_sq hp_nonneg hp_sum (hpos t)
    _ ≤ (1 / 2 : ℝ) * Real.log M :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hE_pos (hM t)) (by positivity)

/-! ### 4. Two-Loss 1D Stochastic Examples: Heavy-Tail Separation & Lyapunov Non-Monotonicity -/

/-- In the 1D two-loss SGD example with $\eta = B = 1$ on
$\mathcal{L}_1(\theta) = \tfrac{1}{2}\theta^2$ (multiplier $1 - \eta = 0$) and
$\mathcal{L}_2(\theta) = \tfrac{3}{2}\theta^2$ (multiplier $1 - 3\eta = -2$), each sampled with
probability $1/2$, the probability that $\theta_t = 0$ after $t$ steps is $1 - 2^{-t}$. -/
def twoLossZeroProb (t : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ t
theorem twoLossZeroProb_def (t : ℕ) : twoLossZeroProb t = 1 - (1 / 2 : ℝ) ^ t := rfl
@[simp, grind =] theorem twoLossZeroProb_zero : twoLossZeroProb 0 = 0 := by simp [twoLossZeroProb]

/-- The probability that the iterate $\theta_t$ in the 1D two-loss SGD example has not yet hit $0$
by step $t$, taking value $(-2)^t \theta_0$, is $2^{-t}$. -/
def twoLossNonzeroProb (t : ℕ) : ℝ := (1 / 2 : ℝ) ^ t
theorem twoLossNonzeroProb_def (t : ℕ) : twoLossNonzeroProb t = (1 / 2 : ℝ) ^ t := rfl
@[simp, grind =] theorem twoLossZeroProb_add_twoLossNonzeroProb (t : ℕ) :
    twoLossZeroProb t + twoLossNonzeroProb t = 1 := by simp [twoLossZeroProb, twoLossNonzeroProb]

/-- The expected second moment $\mathbb{E}[\theta_t^2]$ of the 1D two-loss SGD process starting from
$\theta_0$ at time $t$. -/
def twoLossSecondMoment (θ₀ : ℝ) (t : ℕ) : ℝ :=
  twoLossZeroProb t * 0 ^ 2 + twoLossNonzeroProb t * ((-2 : ℝ) ^ t * θ₀) ^ 2
theorem twoLossSecondMoment_def (θ₀ : ℝ) (t : ℕ) :
    twoLossSecondMoment θ₀ t =
      twoLossZeroProb t * 0 ^ 2 + twoLossNonzeroProb t * ((-2 : ℝ) ^ t * θ₀) ^ 2 := rfl

/-- The expected second moment of the 1D two-loss SGD process equals $\mathbb{E}[\theta_t^2] =
2^t \theta_0^2$. -/
@[simp, grind =] theorem twoLossSecondMoment_eq (θ₀ : ℝ) (t : ℕ) :
    twoLossSecondMoment θ₀ t = (2 : ℝ) ^ t * θ₀ ^ 2 := by
  rw [twoLossSecondMoment_def, twoLossNonzeroProb_def]
  have h1 : ((-2 : ℝ) ^ t * θ₀) ^ 2 = (2 : ℝ) ^ t * (2 : ℝ) ^ t * θ₀ ^ 2 := by
    calc
      ((-2 : ℝ) ^ t * θ₀) ^ 2 = ((-2 : ℝ) ^ 2) ^ t * θ₀ ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm t 2, pow_mul]
      _ = ((2 : ℝ) * 2) ^ t * θ₀ ^ 2 := by norm_num
      _ = (2 : ℝ) ^ t * (2 : ℝ) ^ t * θ₀ ^ 2 := by rw [mul_pow]
  have h2 : (1 / 2 : ℝ) ^ t * ((2 : ℝ) ^ t * (2 : ℝ) ^ t * θ₀ ^ 2) =
      ((1 / 2 : ℝ) * 2) ^ t * (2 : ℝ) ^ t * θ₀ ^ 2 := by rw [mul_pow]; ring
  rw [h1, h2]; norm_num

/-- In the 1D two-loss SGD example, the probability $\mathbb{P}(\theta_t = 0) = 1 - 2^{-t}$
converges to $1$ as $t \to \infty$. -/
theorem tendsto_twoLossZeroProb_one : Tendsto twoLossZeroProb atTop (nhds 1) := by
  unfold twoLossZeroProb
  have hpow : Tendsto (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  simpa using tendsto_const_nhds.sub hpow

/-- For any nonzero initialization $\theta_0 \ne 0$, the expected second moment
$\mathbb{E}[\theta_t^2] = 2^t \theta_0^2$ of the 1D two-loss SGD process diverges to $+\infty$. -/
theorem tendsto_twoLossSecondMoment_atTop {θ₀ : ℝ} (hθ : θ₀ ≠ 0) :
    Tendsto (twoLossSecondMoment θ₀) atTop atTop := by
  have hfun : twoLossSecondMoment θ₀ = fun t : ℕ ↦ (2 : ℝ) ^ t * θ₀ ^ 2 :=
    funext (twoLossSecondMoment_eq θ₀)
  rw [hfun]
  exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (sq_pos_of_ne_zero hθ)

/-- For any nonzero initialization $\theta_0 \ne 0$, the 1D two-loss SGD process is not
mean-square stable. -/
theorem not_isMeanSquareStableSeq_twoLossSecondMoment {θ₀ : ℝ} (hθ : θ₀ ≠ 0) :
    ¬IsMeanSquareStableSeq (twoLossSecondMoment θ₀) := by
  rintro ⟨L, hL⟩
  exact not_tendsto_nhds_of_tendsto_atTop (tendsto_twoLossSecondMoment_atTop hθ) L hL

/-- One-step expected log-multiplier
$\tfrac{1}{2}\log|1 - \eta H_1| + \tfrac{1}{2}\log|1 - \eta H_2|$
for the two-loss 1D quadratic SGD system with sample Hessians $H_1 = 1$ and $H_2 = 9$ at halved
learning rate $\eta' = 1 / 2$ (where at $\eta = 1$ the first multiplier $1 - \eta H_1 = 0$ resets
the iterate to $0$ with probability $1 - 2^{-t} \to 1$). -/
def twoLossLyapunovExponent : ℝ :=
  (1 / 2 : ℝ) * Real.log |(1 : ℝ) - (1 / 2 : ℝ) * 1| +
    (1 / 2 : ℝ) * Real.log |(1 : ℝ) - (1 / 2 : ℝ) * 9|

theorem twoLossLyapunovExponent_def :
    twoLossLyapunovExponent =
      (1 / 2 : ℝ) * Real.log |(1 : ℝ) - (1 / 2 : ℝ) * 1| +
        (1 / 2 : ℝ) * Real.log |(1 : ℝ) - (1 / 2 : ℝ) * 9| := rfl

/-- At the halved learning rate $\eta' = 1 / 2$, the one-step Lyapunov exponent equals
$\tfrac{1}{2} \log(7 / 4)$. -/
theorem twoLossLyapunovExponent_eq :
    twoLossLyapunovExponent = (1 / 2 : ℝ) * Real.log (7 / 4 : ℝ) := by
  rw [twoLossLyapunovExponent_def]
  have h1 : |(1 : ℝ) - (1 / 2 : ℝ) * 1| = (1 / 2 : ℝ) := by norm_num
  have h2 : |(1 : ℝ) - (1 / 2 : ℝ) * 9| = (7 / 2 : ℝ) := by norm_num
  rw [h1, h2, ← mul_add, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num

/-- The Lyapunov exponent at the halved learning rate $\eta' = 1 / 2$ is strictly positive,
demonstrating that halving the learning rate can destroy Lyapunov stability. -/
theorem twoLossLyapunovExponent_pos : 0 < twoLossLyapunovExponent := by
  rw [twoLossLyapunovExponent_eq]
  exact mul_pos (by positivity) (Real.log_pos (by norm_num))

/-- Because `twoLossLyapunovExponent > 0`, the cumulative expected log-norm growth
$t \cdot \gamma$ at the halved learning rate $\eta' = 1 / 2$ diverges to $+\infty$. -/
theorem tendsto_twoLossLyapunovLogNorm_atTop :
    Tendsto (fun t : ℕ ↦ (t : ℝ) * twoLossLyapunovExponent) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const twoLossLyapunovExponent_pos

/-! ### 5. Mean-Square Covariance Recurrence, Operator $\Phi_{\eta, B}$, and Temperature -/

/-- The outer product matrix $x x^\top \in \mathbb{R}^{\iota \times \iota}$ of a vector
$x : \iota \to \mathbb{R}$. -/
def vecOuter {ι : Type*} (x : ι → ℝ) : Matrix ι ι ℝ := Matrix.of fun i j ↦ x i * x j
theorem vecOuter_def {ι : Type*} (x : ι → ℝ) :
    vecOuter x = Matrix.of fun i j ↦ x i * x j := rfl
@[simp, grind =] theorem vecOuter_apply {ι : Type*} (x : ι → ℝ) (i j : ι) :
    vecOuter x i j = x i * x j := rfl
@[simp, grind =] theorem vecOuter_transpose {ι : Type*} (x : ι → ℝ) :
    (vecOuter x)ᵀ = vecOuter x := by ext i j; simp [vecOuter, mul_comm]
theorem vecOuter_isHermitian {ι : Type*} (x : ι → ℝ) : (vecOuter x).IsHermitian :=
  vecOuter_transpose x

/-- Every outer product matrix $x x^\top$ is positive semidefinite. -/
theorem vecOuter_posSemidef {ι : Type*} [Finite ι] (x : ι → ℝ) : (vecOuter x).PosSemidef := by
  cases nonempty_fintype ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨vecOuter_isHermitian x, fun v ↦ ?_⟩
  have hdot : star v ⬝ᵥ (vecOuter x *ᵥ v) = (x ⬝ᵥ v) ^ 2 := by
    simp only [star_trivial, dotProduct, mulVec, vecOuter_apply, sq]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdot]; exact sq_nonneg (x ⬝ᵥ v)

/-- The trace of an outer product $x x^\top$ equals the squared Euclidean norm
$\|x\|_2^2 = x \cdot x$. -/
@[simp, grind =] theorem trace_vecOuter {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (vecOuter x).trace = x ⬝ᵥ x := by simp [Matrix.trace, Matrix.diag, vecOuter, dotProduct]

/-- Congruence of a vector outer product under a linear transformation:
$(A x)(A x)^\top = A (x x^\top) A^\top$. -/
theorem vecOuter_mulVec {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    vecOuter (A *ᵥ x) = A * vecOuter x * Aᵀ := by
  ext i j
  simp only [vecOuter_apply, mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Bilinear expansion of the outer product of a difference $(u - v)(u - v)^\top$. -/
theorem vecOuter_sub {ι : Type*} (u v : ι → ℝ) :
    vecOuter (u - v) =
      vecOuter u - Matrix.of (fun i j ↦ u i * v j + v i * u j) + vecOuter v := by
  ext i j; simp [vecOuter]; ring

/-- The mean-square transition operator
$\Phi_{\eta, B}[\Sigma] := \mathbb{E}_{\mathcal{B}}[(I - \eta H_{\mathcal{B}}) \Sigma
(I - \eta H_{\mathcal{B}})^\top]$ over a finite minibatch distribution $(\Omega, p)$. -/
def msOperator {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (p : Ω → ℝ) (H_B : Ω → Matrix ι ι ℝ) (η : ℝ) (Sig : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ∑ ω : Ω, p ω • (sgdContractionMatrix η (H_B ω) * Sig * (sgdContractionMatrix η (H_B ω))ᵀ)
theorem msOperator_def {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (p : Ω → ℝ) (H_B : Ω → Matrix ι ι ℝ) (η : ℝ) (Sig : Matrix ι ι ℝ) :
    msOperator p H_B η Sig =
      ∑ ω : Ω, p ω • (sgdContractionMatrix η (H_B ω) * Sig * (sgdContractionMatrix η (H_B ω))ᵀ) :=
  rfl

/-- The gradient noise covariance matrix
$C = \mathrm{Cov}_{\mathcal{B}}[\nabla \mathcal{L}_{\mathcal{B}}(\theta^\star)] =
\mathbb{E}_{\mathcal{B}}[g_{\mathcal{B}} g_{\mathcal{B}}^\top]$ when
$\mathbb{E}_{\mathcal{B}}[g_{\mathcal{B}}] = 0$. -/
def gradNoiseCov {Ω ι : Type*} [Fintype Ω] (p : Ω → ℝ) (g_B : Ω → ι → ℝ) : Matrix ι ι ℝ :=
  ∑ ω : Ω, p ω • vecOuter (g_B ω)
theorem gradNoiseCov_def {Ω ι : Type*} [Fintype Ω] (p : Ω → ℝ) (g_B : Ω → ι → ℝ) :
    gradNoiseCov p g_B = ∑ ω : Ω, p ω • vecOuter (g_B ω) := rfl

/-- When the minibatch gradient at $\theta^\star$ is uncorrelated with the contracted displacement,
the expected outer product of the one-step SGD displacement satisfies the exact covariance
recurrence $\Sigma_{t+1} = \Phi_{\eta, B}[\Sigma_t] + \eta^2 C$. -/
theorem expected_vecOuter_sgd_step {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (p : Ω → ℝ) (H_B : Ω → Matrix ι ι ℝ) (g_B : Ω → ι → ℝ) (η : ℝ) (x : ι → ℝ)
    (hcross : ∀ i j : ι,
      (∑ ω : Ω, p ω * ((sgdContractionMatrix η (H_B ω) *ᵥ x) i * g_B ω j)) = 0) :
    (∑ ω : Ω, p ω • vecOuter (sgdContractionMatrix η (H_B ω) *ᵥ x - η • g_B ω)) =
      msOperator p H_B η (vecOuter x) + η ^ 2 • gradNoiseCov p g_B := by
  ext i j
  simp only [msOperator_def, gradNoiseCov_def, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sum_apply, vecOuter_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have h_expand : ∀ ω : Ω,
      p ω * (((sgdContractionMatrix η (H_B ω) *ᵥ x) i - η * g_B ω i) *
        ((sgdContractionMatrix η (H_B ω) *ᵥ x) j - η * g_B ω j)) =
      p ω * ((sgdContractionMatrix η (H_B ω) *ᵥ x) i * (sgdContractionMatrix η (H_B ω) *ᵥ x) j) -
        η * (p ω * ((sgdContractionMatrix η (H_B ω) *ᵥ x) i * g_B ω j)) -
        η * (p ω * ((sgdContractionMatrix η (H_B ω) *ᵥ x) j * g_B ω i)) +
        η ^ 2 * (p ω * (g_B ω i * g_B ω j)) := fun _ ↦ by ring
  simp_rw [h_expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hcross i j, hcross j i, mul_zero, sub_zero,
    ← vecOuter_apply (sgdContractionMatrix η (H_B _) *ᵥ x), vecOuter_mulVec]

/-- The SGD temperature $\tau := \eta / B$ (learning rate to batch size ratio). -/
def sgdTemperature (η B : ℝ) : ℝ := η / B
theorem sgdTemperature_def (η B : ℝ) : sgdTemperature η B = η / B := rfl
@[simp, grind =] theorem sgdTemperature_apply (η B : ℝ) : sgdTemperature η B = η / B := rfl
theorem mul_sgdTemperature_eq_sq_div {η B : ℝ} :
    η * sgdTemperature η B = η ^ 2 / B := by rw [sgdTemperature_def, sq, mul_div_assoc']

/-- The single-sample Hessian covariance operator
$V[\Sigma] := \mathbb{E}_z[(H_z - H) \Sigma (H_z - H)^\top]$. -/
def sampleHessianCovOp {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (p : Ω → ℝ) (H_z : Ω → Matrix ι ι ℝ) (H : Matrix ι ι ℝ) (Sig : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  ∑ ω : Ω, p ω • ((H_z ω - H) * Sig * (H_z ω - H)ᵀ)
theorem sampleHessianCovOp_def {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (p : Ω → ℝ) (H_z : Ω → Matrix ι ι ℝ) (H : Matrix ι ι ℝ) (Sig : Matrix ι ι ℝ) :
    sampleHessianCovOp p H_z H Sig = ∑ ω : Ω, p ω • ((H_z ω - H) * Sig * (H_z ω - H)ᵀ) := rfl

/-- The mean-square transition operator $\Phi(\eta, \tau)[\Sigma] =
(I - \eta H)\Sigma(I - \eta H)^\top + \eta \tau V[\Sigma]$ parameterized explicitly by the learning
rate $\eta$ and temperature $\tau = \eta / B$. -/
def msTempOperator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (V : Matrix ι ι ℝ → Matrix ι ι ℝ)
    (η τ : ℝ) (Sig : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  sgdContractionMatrix η H * Sig * (sgdContractionMatrix η H)ᵀ + (η * τ) • V Sig
theorem msTempOperator_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (V : Matrix ι ι ℝ → Matrix ι ι ℝ) (η τ : ℝ) (Sig : Matrix ι ι ℝ) :
    msTempOperator H V η τ Sig =
      sgdContractionMatrix η H * Sig * (sgdContractionMatrix η H)ᵀ + (η * τ) • V Sig := rfl

/-- Under i.i.d. minibatch averaging of size $B$, the temperature-parameterized operator
$\Phi(\eta, \eta / B)$ has noise coefficient $\eta^2 / B$. -/
theorem msTempOperator_at_sgdTemperature {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (V : Matrix ι ι ℝ → Matrix ι ι ℝ) (η B : ℝ) (Sig : Matrix ι ι ℝ) :
    msTempOperator H V η (sgdTemperature η B) Sig =
      sgdContractionMatrix η H * Sig * (sgdContractionMatrix η H)ᵀ + (η ^ 2 / B) • V Sig := by
  rw [msTempOperator_def, mul_sgdTemperature_eq_sq_div]

/-! ### 6. Proposition 1: Monotonicity and Critical Thresholds of $\mathcal{S}_{\mathrm{MSE}}$ -/

/-- The Frobenius inner product $\langle A, B \rangle_F = \mathrm{tr}(A^\top B)$ on real
matrices. -/
def frobInner {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) : ℝ := (Aᵀ * B).trace
theorem frobInner_def {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    frobInner A B = (Aᵀ * B).trace := rfl

/-- Explicit entrywise sum formula for the Frobenius inner product. -/
theorem frobInner_eq_sum {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    frobInner A B = ∑ i : ι, ∑ j : ι, A j i * B j i := by
  simp [frobInner, Matrix.trace, Matrix.diag, Matrix.mul_apply]

/-- The Frobenius inner product is symmetric. -/
theorem frobInner_comm {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    frobInner A B = frobInner B A := by simp_rw [frobInner_eq_sum, mul_comm]

/-- The Frobenius inner product of any matrix with itself is non-negative. -/
theorem frobInner_self_nonneg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    0 ≤ frobInner A A := by
  rw [frobInner_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (A j i)

/-- The Frobenius inner product of a matrix with itself vanishes if and only if the matrix is zero.
-/
@[simp, grind =] theorem frobInner_self_eq_zero_iff {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    frobInner A A = 0 ↔ A = 0 := by
  rw [frobInner_eq_sum]
  constructor
  · intro h
    have h1 : ∀ i ∈ (Finset.univ : Finset ι), ∑ j : ι, A j i * A j i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (A j i)).mp h
    ext j i
    have h2 : ∀ k ∈ (Finset.univ : Finset ι), A k i * A k i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg (A k i)).mp
        (h1 i (Finset.mem_univ i))
    exact mul_self_eq_zero.mp (h2 j (Finset.mem_univ j))
  · rintro rfl; simp

@[simp, grind =] theorem frobInner_add_right {ι : Type*} [Fintype ι] (A B C : Matrix ι ι ℝ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  simp [frobInner, mul_add, Matrix.trace_add]
@[simp, grind =] theorem frobInner_sub_right {ι : Type*} [Fintype ι] (A B C : Matrix ι ι ℝ) :
    frobInner A (B - C) = frobInner A B - frobInner A C := by
  simp [frobInner, mul_sub, Matrix.trace_sub]
@[simp, grind =] theorem frobInner_smul_right {ι : Type*} [Fintype ι] (c : ℝ) (A B : Matrix ι ι ℝ) :
    frobInner A (c • B) = c * frobInner A B := by
  simp [frobInner, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- The Frobenius inner product of any two positive semidefinite matrices is non-negative. -/
theorem frobInner_nonneg_of_posSemidef {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ frobInner A B := by
  classical
  have hAT : Aᵀ = A := hA.isHermitian
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [frobInner_def, hAT, hS, star_eq_conjTranspose, Matrix.mul_assoc,
    Matrix.trace_mul_comm Sᴴ (S * B)]
  exact (hB.mul_mul_conjTranspose_same S).trace_nonneg

/-- For any positive semidefinite matrix $\Sigma$ and any matrix $A$, the Frobenius pairing
$\langle \Sigma, A \Sigma A^\top \rangle_F$ is non-negative. -/
theorem frobInner_conj_nonneg_of_posSemidef {ι : Type*} [Fintype ι]
    {Sig : Matrix ι ι ℝ} (hSig : Sig.PosSemidef) (A : Matrix ι ι ℝ) :
    0 ≤ frobInner Sig (A * Sig * Aᵀ) :=
  frobInner_nonneg_of_posSemidef hSig (hSig.mul_mul_conjTranspose_same A)

/-- For any positive semidefinite matrices $H$ and $\Sigma$, the Frobenius pairing
$\langle \Sigma, H \Sigma \rangle_F$ is non-negative. -/
theorem frobInner_mul_nonneg_of_posSemidef {ι : Type*} [Fintype ι]
    {H Sig : Matrix ι ι ℝ} (hH : H.PosSemidef) (hSig : Sig.PosSemidef) :
    0 ≤ frobInner Sig (H * Sig) := by
  have hSigT : Sigᵀ = Sig := hSig.isHermitian
  rw [frobInner_def, ← Matrix.mul_assoc]
  have hpsd : (Sig * H * Sigᴴ).PosSemidef := hH.mul_mul_conjTranspose_same Sig
  have h_eq : Sigᵀ * H * Sig = Sig * H * Sigᴴ := by
    change Sigᵀ * H * Sig = Sig * H * Sigᵀ; rw [hSigT]
  rw [h_eq]; exact hpsd.trace_nonneg

/-- The sample Hessian covariance operator $V[\Sigma] = \mathbb{E}_z[(H_z - H)\Sigma(H_z - H)^\top]$
is positive on the PSD cone whenever all sample weights are non-negative. -/
theorem frobInner_sampleHessianCovOp_nonneg {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (H_z : Ω → Matrix ι ι ℝ) (H : Matrix ι ι ℝ)
    {Sig : Matrix ι ι ℝ} (hSig : Sig.PosSemidef) :
    0 ≤ frobInner Sig (sampleHessianCovOp p H_z H Sig) := by
  rw [frobInner_def, sampleHessianCovOp_def, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_nonneg fun ω _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← frobInner_def]
  exact mul_nonneg (hp ω) (frobInner_conj_nonneg_of_posSemidef hSig (H_z ω - H))

/-- The directional Frobenius pairing $\langle \Sigma, \Phi(\eta, \tau)[\Sigma] \rangle_F$ of the
temperature-parameterized mean-square operator $\Phi(\eta, \tau)$ on a test covariance matrix
$\Sigma$. -/
def msRayleigh {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (V : Matrix ι ι ℝ → Matrix ι ι ℝ) (η τ : ℝ) (Sig : Matrix ι ι ℝ) : ℝ :=
  frobInner Sig (msTempOperator H V η τ Sig)
theorem msRayleigh_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (V : Matrix ι ι ℝ → Matrix ι ι ℝ) (η τ : ℝ) (Sig : Matrix ι ι ℝ) :
    msRayleigh H V η τ Sig = frobInner Sig (msTempOperator H V η τ Sig) := rfl

/-- Quadratic expansion of $\langle \Sigma, \Phi(\eta, \tau)[\Sigma] \rangle_F$ in terms of the
learning rate $\eta$ and temperature $\tau$ for symmetric $H$ and $\Sigma$. -/
theorem msRayleigh_eq_quadratic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (V : Matrix ι ι ℝ → Matrix ι ι ℝ)
    (η τ : ℝ) {Sig : Matrix ι ι ℝ} (hSig : Sig.IsHermitian) :
    msRayleigh H V η τ Sig =
      frobInner Sig Sig - η * (2 * frobInner Sig (H * Sig) - τ * frobInner Sig (V Sig)) +
        η ^ 2 * frobInner Sig (H * Sig * Hᵀ) := by
  have hHT : Hᵀ = H := hH
  have hSigT : Sigᵀ = Sig := hSig
  rw [msRayleigh_def, msTempOperator_def, sgdContractionMatrix_transpose η hH,
    sgdContractionMatrix_def]
  have hexp : (1 - η • H) * Sig * (1 - η • H) =
      Sig - η • (H * Sig) - η • (Sig * H - η • (H * (Sig * Hᵀ))) := by
    rw [hHT]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  rw [hexp, frobInner_add_right, frobInner_sub_right, frobInner_sub_right, frobInner_smul_right,
    frobInner_smul_right, frobInner_sub_right, frobInner_smul_right,
    frobInner_smul_right, ← Matrix.mul_assoc H Sig Hᵀ]
  have h_comm : frobInner Sig (Sig * H) = frobInner Sig (H * Sig) := by
    rw [frobInner_def, frobInner_def, hSigT]
    calc
      (Sig * (Sig * H)).trace = ((Sig * Sig) * H).trace := by rw [Matrix.mul_assoc]
      _ = (H * (Sig * Sig)).trace := Matrix.trace_mul_comm _ _
      _ = ((H * Sig) * Sig).trace := by rw [Matrix.mul_assoc]
      _ = (Sig * (H * Sig)).trace := Matrix.trace_mul_comm _ _
  rw [h_comm]; ring

/-- A hyperparameter pair $(\eta, \tau)$ is mean-square stable for population Hessian $H$ and
Hessian variance operator $V$ if $\eta > 0$, $\tau \ge 0$, and $\Phi(\eta, \tau)$ is strictly
contractive on the positive semidefinite cone with rate $\mu < 1$. -/
def IsMeanSquareStableParam {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (V : Matrix ι ι ℝ → Matrix ι ι ℝ) (η τ : ℝ) : Prop :=
  0 < η ∧ 0 ≤ τ ∧ ∃ μ < 1, ∀ Sig : Matrix ι ι ℝ, Sig.PosSemidef →
    msRayleigh H V η τ Sig ≤ μ * frobInner Sig Sig
theorem isMeanSquareStableParam_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (V : Matrix ι ι ℝ → Matrix ι ι ℝ) (η τ : ℝ) :
    IsMeanSquareStableParam H V η τ ↔
      0 < η ∧ 0 ≤ τ ∧ ∃ μ < 1, ∀ Sig : Matrix ι ι ℝ, Sig.PosSemidef →
        msRayleigh H V η τ Sig ≤ μ * frobInner Sig Sig := Iff.rfl

/-- The mean-square stable hyperparameter set
$\mathcal{S}_{\mathrm{MSE}} = \{(\eta, \tau) \mid \lambda_1(\Phi_{\eta, B}) < 1\}$. -/
def msStableSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (V : Matrix ι ι ℝ → Matrix ι ι ℝ) : Set (ℝ × ℝ) :=
  {p | IsMeanSquareStableParam H V p.1 p.2}
theorem msStableSet_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (V : Matrix ι ι ℝ → Matrix ι ι ℝ) :
    msStableSet H V = {p | IsMeanSquareStableParam H V p.1 p.2} := rfl
@[simp, grind =] theorem mem_msStableSet_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (V : Matrix ι ι ℝ → Matrix ι ι ℝ) (p : ℝ × ℝ) :
    p ∈ msStableSet H V ↔ IsMeanSquareStableParam H V p.1 p.2 := Iff.rfl

/-- Convexity inequality for the mean-square Rayleigh pairing under learning-rate scaling
$\eta \mapsto c_1 \eta$ and temperature scaling $\tau \mapsto c_2 \tau$ with $0 \le c_1 \le 1$ and
$0 \le c_2 \le 1$. -/
theorem msRayleigh_scale_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) {V : Matrix ι ι ℝ → Matrix ι ι ℝ}
    (hV : ∀ Sig : Matrix ι ι ℝ, Sig.PosSemidef → 0 ≤ frobInner Sig (V Sig))
    {η τ c₁ c₂ : ℝ} (hη : 0 ≤ η) (hτ : 0 ≤ τ)
    (hc₁_nonneg : 0 ≤ c₁) (hc₁_le : c₁ ≤ 1) (hc₂_le : c₂ ≤ 1)
    {Sig : Matrix ι ι ℝ} (hSig : Sig.PosSemidef) :
    msRayleigh H V (c₁ * η) (c₂ * τ) Sig ≤
      (1 - c₁) * frobInner Sig Sig + c₁ * msRayleigh H V η τ Sig := by
  have hSig_herm : Sig.IsHermitian := hSig.isHermitian
  rw [msRayleigh_eq_quadratic hH V (c₁ * η) (c₂ * τ) hSig_herm,
    msRayleigh_eq_quadratic hH V η τ hSig_herm]
  have hquad_nonneg : 0 ≤ frobInner Sig (H * Sig * Hᵀ) :=
    frobInner_conj_nonneg_of_posSemidef hSig H
  have hV_nonneg : 0 ≤ frobInner Sig (V Sig) := hV Sig hSig
  have hdiff :
      ((1 - c₁) * frobInner Sig Sig +
        c₁ * (frobInner Sig Sig - η * (2 * frobInner Sig (H * Sig) - τ * frobInner Sig (V Sig)) +
          η ^ 2 * frobInner Sig (H * Sig * Hᵀ))) -
      (frobInner Sig Sig -
        c₁ * η * (2 * frobInner Sig (H * Sig) - c₂ * τ * frobInner Sig (V Sig)) +
        (c₁ * η) ^ 2 * frobInner Sig (H * Sig * Hᵀ)) =
      c₁ * (1 - c₁) * η ^ 2 * frobInner Sig (H * Sig * Hᵀ) +
        c₁ * (1 - c₂) * η * τ * frobInner Sig (V Sig) := by ring
  have h_rhs_nonneg :
      0 ≤ c₁ * (1 - c₁) * η ^ 2 * frobInner Sig (H * Sig * Hᵀ) +
        c₁ * (1 - c₂) * η * τ * frobInner Sig (V Sig) := by
    refine add_nonneg ?_ ?_
    · exact mul_nonneg (mul_nonneg (mul_nonneg hc₁_nonneg (by linarith)) (sq_nonneg η))
        hquad_nonneg
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc₁_nonneg (by linarith)) hη) hτ)
        hV_nonneg
  linarith

/-- The mean-square stable set $\mathcal{S}_{\mathrm{MSE}}$ is monotonic in both the learning rate
$\eta$ and the temperature $\tau$: if $(\eta, \tau) \in \mathcal{S}_{\mathrm{MSE}}$, then
$(c_1 \eta, c_2 \tau) \in \mathcal{S}_{\mathrm{MSE}}$ for all $0 < c_1 \le 1$ and $0 \le c_2 \le 1$.
-/
theorem msStableSet_monotonic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) {V : Matrix ι ι ℝ → Matrix ι ι ℝ}
    (hV : ∀ Sig : Matrix ι ι ℝ, Sig.PosSemidef → 0 ≤ frobInner Sig (V Sig))
    {η τ c₁ c₂ : ℝ} (hmem : (η, τ) ∈ msStableSet H V)
    (hc₁_pos : 0 < c₁) (hc₁_le : c₁ ≤ 1) (hc₂_nonneg : 0 ≤ c₂) (hc₂_le : c₂ ≤ 1) :
    (c₁ * η, c₂ * τ) ∈ msStableSet H V := by
  rcases hmem with ⟨hη, hτ, μ, hμ_lt, hμ_bound⟩
  refine ⟨mul_pos hc₁_pos hη, mul_nonneg hc₂_nonneg hτ, (1 - c₁) + c₁ * μ, ?_, ?_⟩
  · have : 0 < c₁ * (1 - μ) := mul_pos hc₁_pos (by linarith)
    linarith
  · intro Sig hSig
    have h1 := msRayleigh_scale_le hH hV (le_of_lt hη) hτ (le_of_lt hc₁_pos) hc₁_le hc₂_le hSig
    have h2 : c₁ * msRayleigh H V η τ Sig ≤ c₁ * (μ * frobInner Sig Sig) :=
      mul_le_mul_of_nonneg_left (hμ_bound Sig hSig) (le_of_lt hc₁_pos)
    linarith

/-- Along a unit eigenvector $u$ of $H$ with eigenvalue $\lambda_1$, the outer product
$\Sigma = u u^\top$ has unit Frobenius norm $\langle \Sigma, \Sigma \rangle_F = 1$. -/
theorem frobInner_vecOuter_self_of_dotProduct_eq_one {ι : Type*} [Fintype ι]
    {u : ι → ℝ} (hu : u ⬝ᵥ u = 1) : frobInner (vecOuter u) (vecOuter u) = 1 := by
  have h : frobInner (vecOuter u) (vecOuter u) = (u ⬝ᵥ u) ^ 2 := by
    simp only [frobInner_eq_sum, vecOuter_apply, dotProduct, sq]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h, hu, one_pow]

/-- Every mean-square stable hyperparameter pair $(\eta, \tau) \in \mathcal{S}_{\mathrm{MSE}}$
satisfies the deterministic learning rate upper bound
$\eta < \eta_{\mathrm{crit}} = 2 / \lambda_1(H)$
for any unit eigenvector $u$ of $H$ with positive eigenvalue $\lambda_1 > 0$. -/
theorem msStableSet_lt_eta_crit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} {V : Matrix ι ι ℝ → Matrix ι ι ℝ}
    (hV : ∀ Sig : Matrix ι ι ℝ, Sig.PosSemidef → 0 ≤ frobInner Sig (V Sig))
    {u : ι → ℝ} {lam1 : ℝ} (hu_norm : u ⬝ᵥ u = 1) (hu_eig : H *ᵥ u = lam1 • u)
    (hlam1 : 0 < lam1) {η τ : ℝ} (hmem : (η, τ) ∈ msStableSet H V) :
    η < deterministicEosThreshold lam1 := by
  rcases hmem with ⟨hη, hτ, μ, hμ_lt, hμ_bound⟩
  let Sig := vecOuter u
  have hSig_psd : Sig.PosSemidef := vecOuter_posSemidef u
  have hSig_norm : frobInner Sig Sig = 1 := frobInner_vecOuter_self_of_dotProduct_eq_one hu_norm
  have h_act : sgdContractionMatrix η H *ᵥ u = (1 - η * lam1) • u := by
    ext i
    have hi := congr_fun hu_eig i
    simp only [sgdContractionMatrix, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Pi.sub_apply, Pi.smul_apply, hi, smul_eq_mul]
    ring
  have h_conj : sgdContractionMatrix η H * Sig * (sgdContractionMatrix η H)ᵀ =
      (1 - η * lam1) ^ 2 • Sig := by
    rw [← vecOuter_mulVec, h_act]
    ext i j; simp [Sig, vecOuter, sq]; ring
  have h_rayleigh : (1 - η * lam1) ^ 2 ≤ msRayleigh H V η τ Sig := by
    rw [msRayleigh_def, msTempOperator_def, h_conj, frobInner_add_right, frobInner_smul_right,
      frobInner_smul_right, hSig_norm, mul_one]
    have hV_nonneg : 0 ≤ (η * τ) * frobInner Sig (V Sig) :=
      mul_nonneg (mul_nonneg (le_of_lt hη) hτ) (hV Sig hSig_psd)
    linarith
  have h_lt_one : (1 - η * lam1) ^ 2 < 1 := by
    have hle := hμ_bound Sig hSig_psd
    rw [hSig_norm, mul_one] at hle; linarith
  have habs : |gdModeMultiplier η lam1| < 1 := by
    rw [gdModeMultiplier_def, ← sq_lt_one_iff_abs_lt_one]; exact h_lt_one
  exact ((abs_gdModeMultiplier_lt_one_iff hlam1).mp habs).2

/-- The directional critical temperature threshold
$\tau_{\mathrm{crit}}(\Sigma) = 2 \langle \Sigma, H \Sigma \rangle_F /
\langle \Sigma, V[\Sigma] \rangle_F$
along a positive semidefinite covariance direction $\Sigma$ with
$\langle \Sigma, V[\Sigma] \rangle_F > 0$. -/
def tauCritAlong {ι : Type*} [Fintype ι]
    (H : Matrix ι ι ℝ) (V : Matrix ι ι ℝ → Matrix ι ι ℝ) (Sig : Matrix ι ι ℝ) : ℝ :=
  2 * frobInner Sig (H * Sig) / frobInner Sig (V Sig)
theorem tauCritAlong_def {ι : Type*} [Fintype ι]
    (H : Matrix ι ι ℝ) (V : Matrix ι ι ℝ → Matrix ι ι ℝ) (Sig : Matrix ι ι ℝ) :
    tauCritAlong H V Sig = 2 * frobInner Sig (H * Sig) / frobInner Sig (V Sig) := rfl

/-- Every mean-square stable hyperparameter pair $(\eta, \tau) \in \mathcal{S}_{\mathrm{MSE}}$
satisfies the temperature upper bound $\tau < \tau_{\mathrm{crit}}(\Sigma)$ along every positive
semidefinite direction $\Sigma$ on which the Hessian noise variance
$\langle \Sigma, V[\Sigma] \rangle_F$ is strictly positive. -/
theorem msStableSet_lt_tau_crit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) {V : Matrix ι ι ℝ → Matrix ι ι ℝ}
    {η τ : ℝ} (hmem : (η, τ) ∈ msStableSet H V)
    {Sig : Matrix ι ι ℝ} (hSig : Sig.PosSemidef) (hVSig : 0 < frobInner Sig (V Sig)) :
    τ < tauCritAlong H V Sig := by
  rcases hmem with ⟨hη, hτ, μ, hμ_lt, hμ_bound⟩
  have hSig_ne : Sig ≠ 0 := by rintro rfl; simp [frobInner] at hVSig
  have hSig_norm_pos : 0 < frobInner Sig Sig :=
    lt_of_le_of_ne (frobInner_self_nonneg Sig)
      (Ne.symm ((frobInner_self_eq_zero_iff Sig).not.mpr hSig_ne))
  have h_rayleigh_lt : msRayleigh H V η τ Sig < frobInner Sig Sig := by
    calc
      msRayleigh H V η τ Sig ≤ μ * frobInner Sig Sig := hμ_bound Sig hSig
      _ < 1 * frobInner Sig Sig := mul_lt_mul_of_pos_right hμ_lt hSig_norm_pos
      _ = frobInner Sig Sig := one_mul _
  rw [msRayleigh_eq_quadratic hH V η τ hSig.isHermitian] at h_rayleigh_lt
  have hquad_nonneg : 0 ≤ η ^ 2 * frobInner Sig (H * Sig * Hᵀ) :=
    mul_nonneg (sq_nonneg η) (frobInner_conj_nonneg_of_posSemidef hSig H)
  have hlin_pos : 0 < η * (2 * frobInner Sig (H * Sig) - τ * frobInner Sig (V Sig)) := by linarith
  have h_inner_pos : 0 < 2 * frobInner Sig (H * Sig) - τ * frobInner Sig (V Sig) :=
    pos_of_mul_pos_right hlin_pos (le_of_lt hη)
  rw [tauCritAlong_def, lt_div_iff₀ hVSig]; linarith

/-- The critical batch size $B_{\mathrm{crit}} = \eta_{\mathrm{crit}} / \tau_{\mathrm{crit}}$ at
which the deterministic learning-rate boundary $\eta = \eta_{\mathrm{crit}}$ intersects the
stochastic temperature boundary $\eta / B = \tau_{\mathrm{crit}}$. -/
def criticalBatchSize {ι : Type*} [Fintype ι]
    (lam1 : ℝ) (H : Matrix ι ι ℝ) (V : Matrix ι ι ℝ → Matrix ι ι ℝ) (Sig : Matrix ι ι ℝ) : ℝ :=
  deterministicEosThreshold lam1 / tauCritAlong H V Sig
theorem criticalBatchSize_def {ι : Type*} [Fintype ι]
    (lam1 : ℝ) (H : Matrix ι ι ℝ) (V : Matrix ι ι ℝ → Matrix ι ι ℝ) (Sig : Matrix ι ι ℝ) :
    criticalBatchSize lam1 H V Sig = deterministicEosThreshold lam1 / tauCritAlong H V Sig := rfl

/-- Wedge characterization of the mean-square stable region in $(\eta, B)$ space: for batch size
$B > 0$ and temperature $\tau = \eta / B$, membership
$(\eta, \eta / B) \in \mathcal{S}_{\mathrm{MSE}}$ implies both the flat deterministic ceiling
$\eta < \eta_{\mathrm{crit}} = 2 / \lambda_1(H)$ and the diagonal stochastic boundary
$\eta < B \cdot \tau_{\mathrm{crit}}(\Sigma)$. -/
theorem msStableSet_wedge_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) {V : Matrix ι ι ℝ → Matrix ι ι ℝ}
    (hV : ∀ Sig : Matrix ι ι ℝ, Sig.PosSemidef → 0 ≤ frobInner Sig (V Sig))
    {u : ι → ℝ} {lam1 : ℝ} (hu_norm : u ⬝ᵥ u = 1) (hu_eig : H *ᵥ u = lam1 • u)
    (hlam1 : 0 < lam1) {Sig : Matrix ι ι ℝ} (hSig : Sig.PosSemidef)
    (hVSig : 0 < frobInner Sig (V Sig))
    {η B : ℝ} (hB : 0 < B) (hmem : (η, sgdTemperature η B) ∈ msStableSet H V) :
    η < deterministicEosThreshold lam1 ∧ η < B * tauCritAlong H V Sig := by
  refine ⟨msStableSet_lt_eta_crit hV hu_norm hu_eig hlam1 hmem, ?_⟩
  have htau := msStableSet_lt_tau_crit hH hmem hSig hVSig
  rw [sgdTemperature_def, div_lt_iff₀ hB] at htau; linarith

/-! ### 7. Concrete Multi-Sample $2 \times 2$ Quadratic SGD Non-Vacuity Witness -/

/-- First sample Hessian $H_1 = 3 I_2$ in a concrete two-sample 2D quadratic SGD problem. -/
def exampleSample1 : Matrix (Fin 2) (Fin 2) ℝ := (3 : ℝ) • 1
/-- Second sample Hessian $H_2 = I_2$ in a concrete two-sample 2D quadratic SGD problem. -/
def exampleSample2 : Matrix (Fin 2) (Fin 2) ℝ := 1
/-- Uniform two-sample distribution weights $p_1 = p_2 = 1 / 2$ on $\mathrm{Fin}~2$. -/
def exampleWeights (_ : Fin 2) : ℝ := 1 / 2
/-- Sample Hessian family $H_z$ taking value $3 I_2$ on sample $0$ and $I_2$ on sample $1$. -/
def exampleSamples (ω : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  if ω = 0 then exampleSample1 else exampleSample2
/-- Population Hessian $H = \tfrac{1}{2} H_1 + \tfrac{1}{2} H_2 = 2 I_2$ for the concrete 2D
quadratic SGD problem. -/
def examplePopHessian : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1

theorem exampleSamples_ne : exampleSample1 ≠ exampleSample2 := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [exampleSample1, exampleSample2] at h00
theorem examplePopHessian_isHermitian : examplePopHessian.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [examplePopHessian]

/-- The sample Hessian covariance operator $V[\Sigma]$ for the concrete 2D two-sample quadratic
SGD problem equals $\Sigma$ because $H_z - H = \pm I_2$ on each sample. -/
theorem example_sampleHessianCovOp_eq (Sig : Matrix (Fin 2) (Fin 2) ℝ) :
    sampleHessianCovOp exampleWeights exampleSamples examplePopHessian Sig = Sig := by
  have h0 : exampleSamples 0 - examplePopHessian = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [exampleSamples, exampleSample1, examplePopHessian] <;> ring
  have h1 : exampleSamples 1 - examplePopHessian = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [exampleSamples, exampleSample2, examplePopHessian] <;> ring
  rw [sampleHessianCovOp_def, Fin.sum_univ_two, h0, h1]
  ext i j; simp [exampleWeights]; ring

/-- In the concrete 2D two-sample quadratic SGD problem, the directional Rayleigh quotient equals
$((1 - 2 \eta)^2 + \eta \tau) \|\Sigma\|_F^2$. -/
theorem example_msRayleigh_eq (η τ : ℝ) (Sig : Matrix (Fin 2) (Fin 2) ℝ) :
    msRayleigh examplePopHessian
      (sampleHessianCovOp exampleWeights exampleSamples examplePopHessian) η τ Sig =
      ((1 - 2 * η) ^ 2 + η * τ) * frobInner Sig Sig := by
  rw [msRayleigh_def, msTempOperator_def, example_sampleHessianCovOp_eq]
  have h_mat : sgdContractionMatrix η examplePopHessian =
      (1 - 2 * η) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sgdContractionMatrix, examplePopHessian] <;> ring
  rw [h_mat]
  have h_conj : ((1 - 2 * η) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Sig *
      ((1 - 2 * η) • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ = (1 - 2 * η) ^ 2 • Sig := by
    ext i j; simp [Matrix.transpose_smul, sq, mul_assoc]
  rw [h_conj, frobInner_add_right, frobInner_smul_right, frobInner_smul_right]; ring

/-- The concrete hyperparameter pair $(\eta, \tau) = (1 / 2, 1)$ belongs to the mean-square stable
set $\mathcal{S}_{\mathrm{MSE}}$ of the 2D two-sample quadratic SGD system with contraction factor
$\mu = 1 / 2 < 1$. -/
theorem example_param_mem_msStableSet :
    ((1 / 2 : ℝ), (1 : ℝ)) ∈
      msStableSet examplePopHessian
        (sampleHessianCovOp exampleWeights exampleSamples examplePopHessian) := by
  rw [mem_msStableSet_iff, isMeanSquareStableParam_iff]
  refine ⟨by norm_num, by norm_num, (1 / 2 : ℝ), by norm_num, fun Sig _ ↦ ?_⟩
  rw [example_msRayleigh_eq]
  have hnn : 0 ≤ frobInner Sig Sig := frobInner_self_nonneg Sig
  linarith

end Papers.arxiv_2607_21716
