module

public import PaperLib.Optimization.Control.BoxControl
public import Papers.arxiv_2609_32075.BarrierOCP
public import TauCeti.Order.Interval.Set.ProjIcc

import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Box-iLQR Backward/Forward Passes, Adaptive Continuation, and Feedback Stabilization

Formalization of Section 3 and Subsection 3.1 of Abhijeet, Tarun Hejmadi, and Suman Chakravorty,
*An Efficient iLQR Algorithm for Optimal Control with Bounded States and Inputs: Application to
Spacecraft Maneuvers* (`arXiv:2609.32075`):

1. **Backward Pass (`\eqref{eq:Q_xx}`, `\eqref{eq:Q_uu}`, `\eqref{eq:k_update}`,
   `\eqref{eq:K_update}`, `\eqref{eq:v_update}`, `\eqref{eq:S_update}`)**: Terminal value
   initialization $\mathbf{v}_T = \Phi_{\mathbf{x}} + \boldsymbol{\Omega}_{\mathbf{x}}$,
   $\mathbf{S}_T = \Phi_{\mathbf{xx}} + \boldsymbol{\Omega}_{\mathbf{xx}}$, action-value derivatives
   $(Q_{\mathbf{x}}, Q_{\mathbf{u}}, Q_{\mathbf{xx}}, Q_{\mathbf{uu}}, Q_{\mathbf{ux}})$ with
   barrier gradients and Hessians, regularized gains $\mathbf{k}_t$, $\mathbf{K}_t$, value
   updates $\mathbf{v}_t$, $\mathbf{S}_t$, symmetry and positive-semidefiniteness preservation,
   and exact local quadratic model identity.
2. **Expected Cost Reduction and Armijo Acceptance (`\eqref{eq:expected_Cost_reduction1}`,
   `\eqref{eq:ilqr_reduction_ratio}`)**: Exact closed-form representation of
   $\Delta J_{\mathrm{expected}}$ under regularization $\zeta \ge 0$, descent-direction negativity
   $\Delta J_{\mathrm{expected}} < 0$ for $\alpha \in (0, 2)$ whenever
   $Q_{\mathbf{uu},t} + \zeta \mathbf{I} \succ 0$ and some $Q_{\mathbf{u},t} \ne \mathbf{0}$, and
   strict objective decrease under the Armijo ratio test.
3. **Forward Pass Rollout (`\eqref{eq:u_update}`)**: Closed-loop rollout along the affine
   perturbation law $\mathbf{u}_t^{\mathrm{new}} = \tilde{\mathbf{u}}_t + \alpha \mathbf{k}_t +
   \mathbf{K}_t(\mathbf{x}_t^{\mathrm{new}} - \tilde{\mathbf{x}}_t)$ and nominal fixed-point
   property at $\alpha = 0$.
4. **Algorithm 1 Adaptive Barrier Relaxation**: Pure functional
   transition step, strict positivity invariant of $(\boldsymbol{\mu}, \boldsymbol{\sigma})$,
   $(0, 1]$ invariant of reduction factors $(\mathbf{r}_\mu, \mathbf{r}_\sigma)$, strict decrease
   on successful inner solves, and conservative relaxation on failed solves.
5. **Finite-Barrier Feedback Stabilization (`\label{subsec:feedback_stabilization}`,
   `\eqref{eq:feedback_stabilization}`)**: Projected closed-loop feedback law $\Pi_{\mathcal{U}}$,
   equivalence with `Set.projIcc` and `Dynamics.separableQuadMinimizer`, unconditional control
   admissibility, nominal fixed point, $1$-Lipschitz projection bound, boundary curvature blow-up
   $(\boldsymbol{\omega}_{\mathbf{uu}})_{jj} \to +\infty$, and channel gain attenuation
   $|K_j| \to 0$ near saturation boundaries.

## Main declarations

- `Papers.arxiv_2609_32075.terminalValueGrad`, `Papers.arxiv_2609_32075.terminalValueHess`,
  `Papers.arxiv_2609_32075.qGradX`, `Papers.arxiv_2609_32075.qGradU`,
  `Papers.arxiv_2609_32075.qHessXX`, `Papers.arxiv_2609_32075.qHessUU`,
  `Papers.arxiv_2609_32075.qHessUX`, `Papers.arxiv_2609_32075.regControlHess`,
  `Papers.arxiv_2609_32075.feedforwardGain`, `Papers.arxiv_2609_32075.feedbackGain`,
  `Papers.arxiv_2609_32075.valueGradUpdate`, `Papers.arxiv_2609_32075.valueHessUpdate`,
  `Papers.arxiv_2609_32075.isSymm_valueHessUpdate`,
  `Papers.arxiv_2609_32075.posSemidef_valueHessUpdate`: Box-iLQR backward-pass operators and
  symmetry/PSD invariants.
- `Papers.arxiv_2609_32075.quadActionValueChange`,
  `Papers.arxiv_2609_32075.quadActionValueChange_eq_at_one`,
  `Papers.arxiv_2609_32075.expectedCostReduction`,
  `Papers.arxiv_2609_32075.expectedCostReduction_neg`,
  `Papers.arxiv_2609_32075.armijoReductionRatio`,
  `Papers.arxiv_2609_32075.cost_lt_of_armijoReductionRatio_gt`: local quadratic model identity,
  expected reduction negativity, and Armijo descent guarantee.
- `Papers.arxiv_2609_32075.forwardRollout`,
  `Papers.arxiv_2609_32075.forwardRollout_zero_alpha`: forward rollout and $\alpha = 0$ fixed
  point.
- `Papers.arxiv_2609_32075.algorithm1Update`,
  `Papers.arxiv_2609_32075.algorithm1Update_pos_invariant`,
  `Papers.arxiv_2609_32075.algorithm1Update_success_strictMono`,
  `Papers.arxiv_2609_32075.algorithm1Update_failure_relaxation`: Algorithm 1 adaptive barrier
  schedule invariants.
- `Papers.arxiv_2609_32075.boxProject`,
  `Papers.arxiv_2609_32075.closedLoopFeedbackControl`,
  `Papers.arxiv_2609_32075.closedLoopFeedbackControl_mem_boxSet`,
  `Papers.arxiv_2609_32075.logBarrierHessEntry_tendsto_atTop_left`,
  `Papers.arxiv_2609_32075.logBarrierHessEntry_tendsto_atTop_right`,
  `Papers.arxiv_2609_32075.scalarChannelGain_abs_le`: projected closed-loop feedback law and
  boundary channel attenuation.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.32075`):
- Backward Pass initialization (line 305): `terminalValueGrad`, `terminalValueHess`.
- `\eqref{eq:Q_xx}`, `\eqref{eq:Q_uu}`, lines 310–316: `qGradX`, `qGradU`, `qHessXX`, `qHessUU`,
  `qHessUX`.
- `\eqref{eq:k_update}`, `\eqref{eq:K_update}`: `regControlHess`, `feedforwardGain`,
  `feedbackGain`, `regControlHess_mulVec_feedforwardGain`, `regControlHess_mul_feedbackGain`.
- `\eqref{eq:v_update}`, `\eqref{eq:S_update}`: `valueGradUpdate`, `valueHessUpdate`,
  `isSymm_valueHessUpdate`, `posSemidef_valueHessUpdate`, `quadActionValueChange_eq_at_one`.
- `\eqref{eq:u_update}`, lines 331–333: `forwardControlUpdate`, `forwardRollout`,
  `forwardRollout_zero_alpha`.
- `\eqref{eq:ilqr_reduction_ratio}`: `armijoReductionRatio`, `cost_lt_of_armijoReductionRatio_gt`.
- `\eqref{eq:expected_Cost_reduction1}`, lines 340–361: `stepExpectedReduction`,
  `expectedCostReduction`, `stepExpectedReduction_eq_neg_quad`, `expectedCostReduction_nonpos`,
  `expectedCostReduction_neg`, `expectedCostReduction_unregularized_eq`.
- Algorithm 1 (`\label{alg:barrier_update}`, lines 365–401): `barrierContinueCond`,
  `hadamardProd`, `algorithm1Update`, `algorithm1Update_pos_invariant`,
  `algorithm1Update_success_strictMono`, `algorithm1Update_failure_relaxation`.
- Subsection 3.1 (`\label{subsec:feedback_stabilization}`, `\eqref{eq:feedback_stabilization}`,
  lines 416–456): `boxProject`, `boxProject_apply_eq_projIcc`,
  `boxProject_eq_separableQuadMinimizer`, `closedLoopFeedbackControl`,
  `closedLoopFeedbackControl_mem_boxSet`, `closedLoopFeedbackControl_at_nominal`,
  `abs_boxProject_sub_le`, `logBarrierHessEntry_tendsto_atTop_left`,
  `logBarrierHessEntry_tendsto_atTop_right`, `scalarChannelGain`, `scalarChannelGain_abs_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Matrix Topology

namespace Papers.arxiv_2609_32075

/-! ### 1. Backward Pass Action-Value Derivatives, Gains, and Value Updates -/

section BackwardPass

/-- Terminal value-function gradient initialization
$\mathbf{v}_T = \Phi_{\mathbf{x}} + \boldsymbol{\Omega}_{\mathbf{x}}$ (line 305). -/
def terminalValueGrad {n : ℕ} [DecidableEq (Fin n)]
    (phiX : Fin n → ℝ) (idxX : Finset (Fin n))
    (xMin xMax μ xT : Fin n → ℝ) : Fin n → ℝ :=
  phiX + terminalBarrierGradX idxX xMin xMax μ xT

/-- Terminal value-function Hessian initialization
$\mathbf{S}_T = \Phi_{\mathbf{xx}} + \boldsymbol{\Omega}_{\mathbf{xx}}$ (line 305). -/
def terminalValueHess {n : ℕ} [DecidableEq (Fin n)]
    (phiXX : Matrix (Fin n) (Fin n) ℝ) (idxX : Finset (Fin n))
    (xMin xMax μ xT : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  phiXX + terminalBarrierHessXX idxX xMin xMax μ xT

/-- Action-value state gradient
$Q_{\mathbf{x}} = (C_{\mathbf{x}} + \boldsymbol{\omega}_{\mathbf{x}}) +
\mathbf{F}_{\mathbf{x}}^\top \mathbf{v}_{t+1}$ (line 310). -/
def qGradX {n : ℕ} (cX ωX : Fin n → ℝ) (fX : Matrix (Fin n) (Fin n) ℝ)
    (vNext : Fin n → ℝ) : Fin n → ℝ :=
  (cX + ωX) + fXᵀ *ᵥ vNext

/-- Action-value control gradient
$Q_{\mathbf{u}} = (C_{\mathbf{u}} + \boldsymbol{\omega}_{\mathbf{u}}) +
\mathbf{F}_{\mathbf{u}}^\top \mathbf{v}_{t+1}$ (line 311). -/
def qGradU {n m : ℕ} (cU ωU : Fin m → ℝ) (fU : Matrix (Fin n) (Fin m) ℝ)
    (vNext : Fin n → ℝ) : Fin m → ℝ :=
  (cU + ωU) + fUᵀ *ᵥ vNext

/-- Action-value state Hessian
$Q_{\mathbf{xx}} = (C_{\mathbf{xx}} + \boldsymbol{\omega}_{\mathbf{xx}}) +
\mathbf{F}_{\mathbf{x}}^\top \mathbf{S}_{t+1} \mathbf{F}_{\mathbf{x}}$ (`\eqref{eq:Q_xx}`). -/
def qHessXX {n : ℕ} (cXX ωXX : Matrix (Fin n) (Fin n) ℝ)
    (fX sNext : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (cXX + ωXX) + fXᵀ * sNext * fX

/-- Action-value control Hessian
$Q_{\mathbf{uu}} = (C_{\mathbf{uu}} + \boldsymbol{\omega}_{\mathbf{uu}}) +
\mathbf{F}_{\mathbf{u}}^\top \mathbf{S}_{t+1} \mathbf{F}_{\mathbf{u}}$ (`\eqref{eq:Q_uu}`). -/
def qHessUU {n m : ℕ} (cUU ωUU : Matrix (Fin m) (Fin m) ℝ)
    (fU : Matrix (Fin n) (Fin m) ℝ) (sNext : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (cUU + ωUU) + fUᵀ * sNext * fU

/-- Action-value cross Hessian
$Q_{\mathbf{ux}} = C_{\mathbf{ux}} +
\mathbf{F}_{\mathbf{u}}^\top \mathbf{S}_{t+1} \mathbf{F}_{\mathbf{x}}$ (line 315). -/
def qHessUX {n m : ℕ} (cUX : Matrix (Fin m) (Fin n) ℝ)
    (fU : Matrix (Fin n) (Fin m) ℝ) (sNext fX : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  cUX + fUᵀ * sNext * fX

/-- Symmetry of $Q_{\mathbf{xx}}$ when $C_{\mathbf{xx}}$, $\boldsymbol{\omega}_{\mathbf{xx}}$,
and $\mathbf{S}_{t+1}$ are symmetric. -/
theorem isSymm_qHessXX {n : ℕ} {cXX ωXX fX sNext : Matrix (Fin n) (Fin n) ℝ}
    (hc : cXX.IsSymm) (hω : ωXX.IsSymm) (hs : sNext.IsSymm) :
    (qHessXX cXX ωXX fX sNext).IsSymm := by
  unfold qHessXX
  refine (hc.add hω).add ?_
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hs.eq, Matrix.mul_assoc]

/-- Symmetry of $Q_{\mathbf{uu}}$ when $C_{\mathbf{uu}}$, $\boldsymbol{\omega}_{\mathbf{uu}}$,
and $\mathbf{S}_{t+1}$ are symmetric. -/
theorem isSymm_qHessUU {n m : ℕ} {cUU ωUU : Matrix (Fin m) (Fin m) ℝ}
    {fU : Matrix (Fin n) (Fin m) ℝ} {sNext : Matrix (Fin n) (Fin n) ℝ}
    (hc : cUU.IsSymm) (hω : ωUU.IsSymm) (hs : sNext.IsSymm) :
    (qHessUU cUU ωUU fU sNext).IsSymm := by
  unfold qHessUU
  refine (hc.add hω).add ?_
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hs.eq, Matrix.mul_assoc]

/-- Regularized control Hessian $Q_{\mathbf{uu}} + \zeta \mathbf{I}$ (line 319). -/
def regControlHess {m : ℕ} [DecidableEq (Fin m)]
    (qUU : Matrix (Fin m) (Fin m) ℝ) (ζ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  qUU + ζ • (1 : Matrix (Fin m) (Fin m) ℝ)

/-- Symmetry of `regControlHess qUU ζ` whenever `qUU` is symmetric. -/
theorem isSymm_regControlHess {m : ℕ} [DecidableEq (Fin m)]
    {qUU : Matrix (Fin m) (Fin m) ℝ} (hq : qUU.IsSymm) (ζ : ℝ) :
    (regControlHess qUU ζ).IsSymm := by
  unfold regControlHess
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hq.eq]

/-- Feedforward control correction $\mathbf{k}_t = -(Q_{\mathbf{uu}} + \zeta \mathbf{I})^{-1}
Q_{\mathbf{u}}$ (`\eqref{eq:k_update}`). -/
def feedforwardGain {m : ℕ} [DecidableEq (Fin m)]
    (qUU : Matrix (Fin m) (Fin m) ℝ) (ζ : ℝ) (qU : Fin m → ℝ) : Fin m → ℝ :=
  -(regControlHess qUU ζ)⁻¹ *ᵥ qU

/-- State-feedback gain matrix $\mathbf{K}_t = -(Q_{\mathbf{uu}} + \zeta \mathbf{I})^{-1}
Q_{\mathbf{ux}}$ (`\eqref{eq:K_update}`). -/
def feedbackGain {n m : ℕ} [DecidableEq (Fin m)]
    (qUU : Matrix (Fin m) (Fin m) ℝ) (ζ : ℝ) (qUX : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  -(regControlHess qUU ζ)⁻¹ * qUX

/-- Linear system identity $(Q_{\mathbf{uu}} + \zeta \mathbf{I}) \mathbf{k}_t = -Q_{\mathbf{u}}$
when $Q_{\mathbf{uu}} + \zeta \mathbf{I}$ is nonsingular. -/
theorem regControlHess_mulVec_feedforwardGain {m : ℕ} [DecidableEq (Fin m)]
    {qUU : Matrix (Fin m) (Fin m) ℝ} {ζ : ℝ} (qU : Fin m → ℝ)
    (hdet : IsUnit (regControlHess qUU ζ).det) :
    (regControlHess qUU ζ) *ᵥ feedforwardGain qUU ζ qU = -qU := by
  unfold feedforwardGain
  rw [Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Matrix system identity $(Q_{\mathbf{uu}} + \zeta \mathbf{I}) \mathbf{K}_t = -Q_{\mathbf{ux}}$
when $Q_{\mathbf{uu}} + \zeta \mathbf{I}$ is nonsingular. -/
theorem regControlHess_mul_feedbackGain {n m : ℕ} [DecidableEq (Fin m)]
    {qUU : Matrix (Fin m) (Fin m) ℝ} {ζ : ℝ} (qUX : Matrix (Fin m) (Fin n) ℝ)
    (hdet : IsUnit (regControlHess qUU ζ).det) :
    (regControlHess qUU ζ) * feedbackGain qUU ζ qUX = -qUX := by
  unfold feedbackGain
  rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- Value-function gradient backward update
$\mathbf{v}_t = Q_{\mathbf{x}} + \mathbf{K}_t^\top Q_{\mathbf{uu}} \mathbf{k}_t +
\mathbf{K}_t^\top Q_{\mathbf{u}} + Q_{\mathbf{ux}}^\top \mathbf{k}_t$
(`\eqref{eq:v_update}`). -/
def valueGradUpdate {n m : ℕ}
    (qX : Fin n → ℝ) (qU : Fin m → ℝ) (qUU : Matrix (Fin m) (Fin m) ℝ)
    (qUX : Matrix (Fin m) (Fin n) ℝ) (k : Fin m → ℝ) (K : Matrix (Fin m) (Fin n) ℝ) :
    Fin n → ℝ :=
  qX + Kᵀ *ᵥ (qUU *ᵥ k) + Kᵀ *ᵥ qU + qUXᵀ *ᵥ k

/-- Value-function Hessian backward update
$\mathbf{S}_t = Q_{\mathbf{xx}} + \mathbf{K}_t^\top Q_{\mathbf{uu}} \mathbf{K}_t +
\mathbf{K}_t^\top Q_{\mathbf{ux}} + Q_{\mathbf{ux}}^\top \mathbf{K}_t$
(`\eqref{eq:S_update}`). -/
def valueHessUpdate {n m : ℕ}
    (qXX : Matrix (Fin n) (Fin n) ℝ) (qUU : Matrix (Fin m) (Fin m) ℝ)
    (qUX : Matrix (Fin m) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  qXX + Kᵀ * qUU * K + Kᵀ * qUX + qUXᵀ * K

/-- Symmetry preservation of the backward Riccati Hessian update $\mathbf{S}_t$ for any gain
matrix $\mathbf{K}_t$ whenever $Q_{\mathbf{xx}}$ and $Q_{\mathbf{uu}}$ are symmetric. -/
theorem isSymm_valueHessUpdate {n m : ℕ}
    {qXX : Matrix (Fin n) (Fin n) ℝ} {qUU : Matrix (Fin m) (Fin m) ℝ}
    (qUX : Matrix (Fin m) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (hxx : qXX.IsSymm) (huu : qUU.IsSymm) :
    (valueHessUpdate qXX qUU qUX K).IsSymm := by
  unfold valueHessUpdate
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_add,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hxx.eq, huu.eq, Matrix.mul_assoc]
  abel

/-- Quadratic form identity for `valueHessUpdate`:
$$\delta\mathbf{x}^\top \mathbf{S}_t \delta\mathbf{x} =
\delta\mathbf{x}^\top Q_{\mathbf{xx}} \delta\mathbf{x} +
2 (\mathbf{K}_t \delta\mathbf{x})^\top Q_{\mathbf{ux}} \delta\mathbf{x} +
(\mathbf{K}_t \delta\mathbf{x})^\top Q_{\mathbf{uu}} (\mathbf{K}_t \delta\mathbf{x}).$$ -/
theorem dotProduct_valueHessUpdate_mulVec {n m : ℕ}
    {qXX : Matrix (Fin n) (Fin n) ℝ} {qUU : Matrix (Fin m) (Fin m) ℝ}
    (qUX : Matrix (Fin m) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (δx : Fin n → ℝ) :
    δx ⬝ᵥ (valueHessUpdate qXX qUU qUX K *ᵥ δx) =
      δx ⬝ᵥ (qXX *ᵥ δx) +
        (K *ᵥ δx) ⬝ᵥ (qUU *ᵥ (K *ᵥ δx)) +
        (K *ᵥ δx) ⬝ᵥ (qUX *ᵥ δx) +
        δx ⬝ᵥ (qUXᵀ *ᵥ (K *ᵥ δx)) := by
  unfold valueHessUpdate
  simp only [Matrix.add_mulVec, dotProduct_add]
  have h1 : δx ⬝ᵥ ((Kᵀ * qUU * K) *ᵥ δx) = (K *ᵥ δx) ⬝ᵥ (qUU *ᵥ (K *ᵥ δx)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec δx Kᵀ (qUU *ᵥ (K *ᵥ δx)), Matrix.vecMul_transpose]
  have h2 : δx ⬝ᵥ ((Kᵀ * qUX) *ᵥ δx) = (K *ᵥ δx) ⬝ᵥ (qUX *ᵥ δx) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec δx Kᵀ (qUX *ᵥ δx),
      Matrix.vecMul_transpose]
  have h3 : δx ⬝ᵥ ((qUXᵀ * K) *ᵥ δx) = δx ⬝ᵥ (qUXᵀ *ᵥ (K *ᵥ δx)) := by
    rw [← Matrix.mulVec_mulVec]
  rw [h1, h2, h3]

/-- Positive semidefiniteness preservation of $\mathbf{S}_t$ for any gain $\mathbf{K}_t$ whenever
the joint $(x, u)$ Hessian quadratic form is positive semidefinite. -/
theorem posSemidef_valueHessUpdate {n m : ℕ}
    {qXX : Matrix (Fin n) (Fin n) ℝ} {qUU : Matrix (Fin m) (Fin m) ℝ}
    {qUX : Matrix (Fin m) (Fin n) ℝ} (K : Matrix (Fin m) (Fin n) ℝ)
    (hxx : qXX.IsSymm) (huu : qUU.IsSymm)
    (hjoint : ∀ (δx : Fin n → ℝ) (δu : Fin m → ℝ),
      0 ≤ δx ⬝ᵥ (qXX *ᵥ δx) + δu ⬝ᵥ (qUU *ᵥ δu) +
        δu ⬝ᵥ (qUX *ᵥ δx) + δx ⬝ᵥ (qUXᵀ *ᵥ δu)) :
    (valueHessUpdate qXX qUU qUX K).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_valueHessUpdate qUX K hxx huu)) fun δx ↦ ?_
  simpa only [star_trivial, dotProduct_valueHessUpdate_mulVec] using hjoint δx (K *ᵥ δx)

end BackwardPass

/-! ### 2. Local Quadratic Model Identity, Expected Cost Reduction, and Armijo Ratio -/

section ExpectedCostReduction

/-- Second-order local approximation $\Delta Q_t(\delta\mathbf{x}, \delta\mathbf{u})$ of the
action-value function $Q_t$ around $(\tilde{\mathbf{x}}_t, \tilde{\mathbf{u}}_t)$. -/
def quadActionValueChange {n m : ℕ}
    (qX : Fin n → ℝ) (qU : Fin m → ℝ) (qXX : Matrix (Fin n) (Fin n) ℝ)
    (qUU : Matrix (Fin m) (Fin m) ℝ) (qUX : Matrix (Fin m) (Fin n) ℝ)
    (δx : Fin n → ℝ) (δu : Fin m → ℝ) : ℝ :=
  qX ⬝ᵥ δx + qU ⬝ᵥ δu + (1 / 2 : ℝ) * (δx ⬝ᵥ (qXX *ᵥ δx)) +
    δu ⬝ᵥ (qUX *ᵥ δx) + (1 / 2 : ℝ) * (δu ⬝ᵥ (qUU *ᵥ δu))

/-- Second-order local approximation $\Delta V_t(\delta\mathbf{x}) =
\mathbf{v}_t^\top \delta\mathbf{x} + \frac{1}{2} \delta\mathbf{x}^\top \mathbf{S}_t
\delta\mathbf{x}$ of the value function $V_t$. -/
def quadValueChange {n : ℕ} (v : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (δx : Fin n → ℝ) : ℝ :=
  v ⬝ᵥ δx + (1 / 2 : ℝ) * (δx ⬝ᵥ (S *ᵥ δx))

private lemma posDef_isUnit_det {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) :
    IsUnit M.det :=
  IsUnit.mk0 _ hM.det_pos.ne'

/-- Exact local quadratic model identity for $\delta\mathbf{u} = \mathbf{k}_t + \mathbf{K}_t
\delta\mathbf{x}$ ($\alpha = 1$), showing that `valueGradUpdate` and `valueHessUpdate`
reproduce $\Delta Q_t(\delta\mathbf{x}, \mathbf{k}_t + \mathbf{K}_t \delta\mathbf{x})$ up to
the state-independent constant $\mathbf{k}_t^\top Q_{\mathbf{u}} + \frac{1}{2}\mathbf{k}_t^\top
Q_{\mathbf{uu}} \mathbf{k}_t$. -/
theorem quadActionValueChange_eq_at_one {n m : ℕ}
    (qX : Fin n → ℝ) (qU : Fin m → ℝ) (qXX : Matrix (Fin n) (Fin n) ℝ)
    {qUU : Matrix (Fin m) (Fin m) ℝ} (huu : qUU.IsSymm)
    (qUX : Matrix (Fin m) (Fin n) ℝ) (k : Fin m → ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (δx : Fin n → ℝ) :
    quadActionValueChange qX qU qXX qUU qUX δx (k + K *ᵥ δx) =
      (k ⬝ᵥ qU + (1 / 2 : ℝ) * (k ⬝ᵥ (qUU *ᵥ k))) +
        quadValueChange (valueGradUpdate qX qU qUU qUX k K)
          (valueHessUpdate qXX qUU qUX K) δx := by
  unfold quadActionValueChange quadValueChange valueGradUpdate
  rw [dotProduct_valueHessUpdate_mulVec]
  simp only [dotProduct_add, add_dotProduct, Matrix.mulVec_add]
  have h1 : qU ⬝ᵥ k = k ⬝ᵥ qU := dotProduct_comm qU k
  have h2 : qU ⬝ᵥ (K *ᵥ δx) = (Kᵀ *ᵥ qU) ⬝ᵥ δx := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h3 : k ⬝ᵥ (qUX *ᵥ δx) = (qUXᵀ *ᵥ k) ⬝ᵥ δx := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h5 : (K *ᵥ δx) ⬝ᵥ (qUU *ᵥ k) = (Kᵀ *ᵥ (qUU *ᵥ k)) ⬝ᵥ δx := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h4 : k ⬝ᵥ (qUU *ᵥ (K *ᵥ δx)) = (Kᵀ *ᵥ (qUU *ᵥ k)) ⬝ᵥ δx := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, huu.eq, dotProduct_comm, h5]
  have h6 : δx ⬝ᵥ (qUXᵀ *ᵥ (K *ᵥ δx)) = (K *ᵥ δx) ⬝ᵥ (qUX *ᵥ δx) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      dotProduct_comm]
  rw [h1, h2, h3, h4, h5, h6]
  ring

/-- Single-step expected cost change
$\alpha \mathbf{k}_t^\top Q_{\mathbf{u},t} + \frac{\alpha^2}{2} \mathbf{k}_t^\top
Q_{\mathbf{uu},t} \mathbf{k}_t$ (`\eqref{eq:expected_Cost_reduction1}`). -/
def stepExpectedReduction {m : ℕ} (qU : Fin m → ℝ) (qUU : Matrix (Fin m) (Fin m) ℝ)
    (k : Fin m → ℝ) (α : ℝ) : ℝ :=
  α * (k ⬝ᵥ qU) + (α ^ 2 / 2) * (k ⬝ᵥ (qUU *ᵥ k))

/-- At zero state deviation $\delta\mathbf{x} = \mathbf{0}$ and scaled feedforward step
$\delta\mathbf{u} = \alpha \mathbf{k}_t$, the local quadratic action-value change equals
`stepExpectedReduction`. -/
theorem quadActionValueChange_zero_eq_stepExpectedReduction {n m : ℕ}
    (qX : Fin n → ℝ) (qU : Fin m → ℝ) (qXX : Matrix (Fin n) (Fin n) ℝ)
    (qUU : Matrix (Fin m) (Fin m) ℝ) (qUX : Matrix (Fin m) (Fin n) ℝ)
    (k : Fin m → ℝ) (α : ℝ) :
    quadActionValueChange qX qU qXX qUU qUX 0 (α • k) =
      stepExpectedReduction qU qUU k α := by
  unfold quadActionValueChange stepExpectedReduction
  simp only [dotProduct_zero, Matrix.mulVec_zero, mul_zero, add_zero, zero_add,
    dotProduct_smul, smul_dotProduct, Matrix.mulVec_smul, smul_eq_mul, dotProduct_comm qU k]
  ring

/-- Horizon-summed expected cost change
$$\Delta J_{\mathrm{expected}} = \sum_{t=0}^{T-1}
\left(\alpha \mathbf{k}_t^\top Q_{\mathbf{u},t} + \frac{\alpha^2}{2} \mathbf{k}_t^\top
Q_{\mathbf{uu},t} \mathbf{k}_t\right)$$ (`\eqref{eq:expected_Cost_reduction1}`). -/
def expectedCostReduction {m : ℕ}
    (qUSeq : ℕ → Fin m → ℝ) (qUUSeq : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (kSeq : ℕ → Fin m → ℝ) (α : ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, stepExpectedReduction (qUSeq t) (qUUSeq t) (kSeq t) α

/-- Exact algebraic identity for `stepExpectedReduction` along the regularized feedforward
direction $\mathbf{k}_t = -(Q_{\mathbf{uu}} + \zeta \mathbf{I})^{-1} Q_{\mathbf{u}}$:
$$\alpha \mathbf{k}_t^\top Q_{\mathbf{u}} + \frac{\alpha^2}{2} \mathbf{k}_t^\top Q_{\mathbf{uu}}
\mathbf{k}_t = -\alpha\left(1 - \frac{\alpha}{2}\right)\mathbf{k}_t^\top
(Q_{\mathbf{uu}} + \zeta \mathbf{I})\mathbf{k}_t - \frac{\alpha^2 \zeta}{2}
(\mathbf{k}_t \cdot \mathbf{k}_t).$$ -/
theorem stepExpectedReduction_eq_neg_quad {m : ℕ} [DecidableEq (Fin m)]
    {qUU : Matrix (Fin m) (Fin m) ℝ} {ζ : ℝ} (qU : Fin m → ℝ)
    (hdet : IsUnit (regControlHess qUU ζ).det) (α : ℝ) :
    stepExpectedReduction qU qUU (feedforwardGain qUU ζ qU) α =
      -(α * (1 - α / 2)) *
          ((feedforwardGain qUU ζ qU) ⬝ᵥ ((regControlHess qUU ζ) *ᵥ (feedforwardGain qUU ζ qU))) -
        (α ^ 2 * ζ / 2) * ((feedforwardGain qUU ζ qU) ⬝ᵥ (feedforwardGain qUU ζ qU)) := by
  set k := feedforwardGain qUU ζ qU
  have hkqU : k ⬝ᵥ qU = -(k ⬝ᵥ ((regControlHess qUU ζ) *ᵥ k)) := by
    rw [regControlHess_mulVec_feedforwardGain qU hdet, dotProduct_neg, neg_neg]
  have hreg : (regControlHess qUU ζ) *ᵥ k = qUU *ᵥ k + ζ • k := by
    unfold regControlHess
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hkquu : k ⬝ᵥ (qUU *ᵥ k) =
      k ⬝ᵥ ((regControlHess qUU ζ) *ᵥ k) - ζ * (k ⬝ᵥ k) := by
    rw [hreg, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  unfold stepExpectedReduction
  rw [hkqU, hkquu]
  ring

private lemma neg_quad_nonpos_of_posDef {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    {ζ α : ℝ} (hζ : 0 ≤ ζ) (hα0 : 0 ≤ α) (hα2 : α ≤ 2) (hH : H.PosDef) (k : Fin m → ℝ) :
    -(α * (1 - α / 2)) * (k ⬝ᵥ (H *ᵥ k)) - (α ^ 2 * ζ / 2) * (k ⬝ᵥ k) ≤ 0 := by
  have h1 : 0 ≤ α * (1 - α / 2) := mul_nonneg hα0 (sub_nonneg.mpr (by linarith))
  have h2 : 0 ≤ k ⬝ᵥ (H *ᵥ k) := by
    have := hH.posSemidef.dotProduct_mulVec_nonneg k
    rwa [star_trivial] at this
  have h3 : 0 ≤ α ^ 2 * ζ / 2 := div_nonneg (mul_nonneg (sq_nonneg α) hζ) (by norm_num)
  have h4 : 0 ≤ k ⬝ᵥ k := dotProduct_self_star_nonneg k
  rw [neg_mul]
  exact sub_nonpos.mpr (le_trans (neg_nonpos.mpr (mul_nonneg h1 h2)) (mul_nonneg h3 h4))

private lemma neg_quad_neg_of_posDef {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    {ζ α : ℝ} (hζ : 0 ≤ ζ) (hα0 : 0 < α) (hα2 : α < 2) (hH : H.PosDef) {k : Fin m → ℝ}
    (hk : k ≠ 0) :
    -(α * (1 - α / 2)) * (k ⬝ᵥ (H *ᵥ k)) - (α ^ 2 * ζ / 2) * (k ⬝ᵥ k) < 0 := by
  have h1 : 0 < α * (1 - α / 2) := mul_pos hα0 (sub_pos.mpr (by linarith))
  have h2 : 0 < k ⬝ᵥ (H *ᵥ k) := by
    have := hH.dotProduct_mulVec_pos hk
    rwa [star_trivial] at this
  have h3 : 0 ≤ α ^ 2 * ζ / 2 := div_nonneg (mul_nonneg (sq_nonneg α) hζ) (by norm_num)
  have h4 : 0 ≤ k ⬝ᵥ k := dotProduct_self_star_nonneg k
  rw [neg_mul]
  exact sub_neg.mpr (lt_of_lt_of_le (neg_lt_zero.mpr (mul_pos h1 h2)) (mul_nonneg h3 h4))

/-- Non-positivity of $\Delta J_{\mathrm{expected}}$ for every line-search step size
$\alpha \in [0, 2]$ (in particular $\alpha \in (0, 1]$) whenever
$Q_{\mathbf{uu},t} + \zeta \mathbf{I}$ is positive definite and $\zeta \ge 0$. -/
theorem expectedCostReduction_nonpos {m : ℕ}
    {qUSeq : ℕ → Fin m → ℝ} {qUUSeq : ℕ → Matrix (Fin m) (Fin m) ℝ}
    {ζ α : ℝ} (hζ : 0 ≤ ζ) (hα0 : 0 ≤ α) (hα2 : α ≤ 2) (T : ℕ)
    (hpd : ∀ t < T, (regControlHess (qUUSeq t) ζ).PosDef) :
    expectedCostReduction qUSeq qUUSeq
      (fun t ↦ feedforwardGain (qUUSeq t) ζ (qUSeq t)) α T ≤ 0 := by
  unfold expectedCostReduction
  refine Finset.sum_nonpos fun t ht ↦ ?_
  have htT : t < T := Finset.mem_range.mp ht
  dsimp only
  rw [stepExpectedReduction_eq_neg_quad (qUSeq t) (posDef_isUnit_det (hpd t htT)) α]
  exact neg_quad_nonpos_of_posDef hζ hα0 hα2 (hpd t htT) _

/-- **Descent-direction negativity (`\eqref{eq:expected_Cost_reduction1}`, lines 359–361).**
If $Q_{\mathbf{uu},t} + \zeta \mathbf{I} \succ 0$ for all $t < T$, $\zeta \ge 0$,
$\alpha \in (0, 2)$, and at least one control gradient $Q_{\mathbf{u},t}$ is nonzero, then
$\Delta J_{\mathrm{expected}} < 0$. -/
theorem expectedCostReduction_neg {m : ℕ}
    {qUSeq : ℕ → Fin m → ℝ} {qUUSeq : ℕ → Matrix (Fin m) (Fin m) ℝ}
    {ζ α : ℝ} (hζ : 0 ≤ ζ) (hα0 : 0 < α) (hα2 : α < 2) (T : ℕ)
    (hpd : ∀ t < T, (regControlHess (qUUSeq t) ζ).PosDef)
    (hne : ∃ t < T, qUSeq t ≠ 0) :
    expectedCostReduction qUSeq qUUSeq
      (fun t ↦ feedforwardGain (qUUSeq t) ζ (qUSeq t)) α T < 0 := by
  obtain ⟨t, htT, hqne⟩ := hne
  have hdet : IsUnit (regControlHess (qUUSeq t) ζ).det := posDef_isUnit_det (hpd t htT)
  have ht_neg : stepExpectedReduction (qUSeq t) (qUUSeq t)
      (feedforwardGain (qUUSeq t) ζ (qUSeq t)) α < 0 := by
    rw [stepExpectedReduction_eq_neg_quad (qUSeq t) hdet α]
    have hkne : feedforwardGain (qUUSeq t) ζ (qUSeq t) ≠ 0 := by
      intro hk0
      have := regControlHess_mulVec_feedforwardGain (qUSeq t) hdet
      rw [hk0, Matrix.mulVec_zero] at this
      exact hqne (neg_eq_zero.mp this.symm)
    exact neg_quad_neg_of_posDef hζ hα0 hα2 (hpd t htT) hkne
  unfold expectedCostReduction
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr htT)]
  refine add_lt_of_lt_of_nonpos ht_neg (Finset.sum_nonpos fun s hs ↦ ?_)
  have hsT : s < T := Finset.mem_range.mp (Finset.mem_of_mem_erase hs)
  dsimp only
  rw [stepExpectedReduction_eq_neg_quad (qUSeq s) (posDef_isUnit_det (hpd s hsT)) α]
  exact neg_quad_nonpos_of_posDef hζ hα0.le hα2.le (hpd s hsT) _

/-- Unregularized ($\zeta = 0$) expected cost reduction identity (line 341):
$$\Delta J_{\mathrm{expected}} = -\left(\alpha - \frac{\alpha^2}{2}\right)
\sum_{t=0}^{T-1} Q_{\mathbf{u},t}^\top Q_{\mathbf{uu},t}^{-1} Q_{\mathbf{u},t}.$$ -/
theorem expectedCostReduction_unregularized_eq {m : ℕ}
    {qUSeq : ℕ → Fin m → ℝ} {qUUSeq : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (α : ℝ) (T : ℕ) (hdet : ∀ t < T, IsUnit (qUUSeq t).det) :
    expectedCostReduction qUSeq qUUSeq
      (fun t ↦ feedforwardGain (qUUSeq t) 0 (qUSeq t)) α T =
      -(α - α ^ 2 / 2) *
        ∑ t ∈ Finset.range T, qUSeq t ⬝ᵥ ((qUUSeq t)⁻¹ *ᵥ qUSeq t) := by
  unfold expectedCostReduction
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htT : t < T := Finset.mem_range.mp ht
  have hreg0 : regControlHess (qUUSeq t) 0 = qUUSeq t := by
    unfold regControlHess; simp
  have hdet0 : IsUnit (regControlHess (qUUSeq t) 0).det := by rw [hreg0]; exact hdet t htT
  rw [stepExpectedReduction_eq_neg_quad (qUSeq t) hdet0 α, hreg0]
  have hk : feedforwardGain (qUUSeq t) 0 (qUSeq t) = -(qUUSeq t)⁻¹ *ᵥ qUSeq t := by
    unfold feedforwardGain; rw [hreg0]
  have hquad : (-(qUUSeq t)⁻¹ *ᵥ qUSeq t) ⬝ᵥ ((qUUSeq t) *ᵥ (-(qUUSeq t)⁻¹ *ᵥ qUSeq t)) =
      qUSeq t ⬝ᵥ ((qUUSeq t)⁻¹ *ᵥ qUSeq t) := by
    rw [Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (hdet t htT), Matrix.one_mulVec,
      neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_comm]
  rw [hk, hquad]
  ring

/-- Armijo actual-to-expected cost reduction ratio
$\frac{\mathcal{J}(\mathrm{new}) - \mathcal{J}(\mathrm{old})}{\Delta J_{\mathrm{expected}}}$
(`\eqref{eq:ilqr_reduction_ratio}`). -/
def armijoReductionRatio (jOld jNew deltaJ : ℝ) : ℝ :=
  (jNew - jOld) / deltaJ

/-- When $\Delta J_{\mathrm{expected}} < 0$ and $c_1 > 0$, passing the Armijo acceptance threshold
$\frac{\mathcal{J}(\mathrm{new}) - \mathcal{J}(\mathrm{old})}{\Delta J_{\mathrm{expected}}} > c_1$
guarantees a strict decrease $\mathcal{J}(\mathrm{new}) < \mathcal{J}(\mathrm{old})$. -/
theorem cost_lt_of_armijoReductionRatio_gt {jOld jNew deltaJ c₁ : ℝ}
    (hΔ : deltaJ < 0) (hc₁ : 0 < c₁) (hratio : c₁ < armijoReductionRatio jOld jNew deltaJ) :
    jNew < jOld := by
  unfold armijoReductionRatio at hratio
  have hneg : 0 < -deltaJ := neg_pos.mpr hΔ
  have h1 : c₁ * (-deltaJ) < (jNew - jOld) / deltaJ * (-deltaJ) :=
    mul_lt_mul_of_pos_right hratio hneg
  have h2 : (jNew - jOld) / deltaJ * (-deltaJ) = -(jNew - jOld) := by
    field_simp [hΔ.ne]
  rw [h2] at h1
  have h3 : 0 < c₁ * (-deltaJ) := mul_pos hc₁ hneg
  linarith

end ExpectedCostReduction

/-! ### 3. Forward Pass Rollout -/

section ForwardPass

/-- Affine feedback-feedforward control law in the forward pass:
$\mathbf{u}_t^{\mathrm{new}} = \tilde{\mathbf{u}}_t + \alpha \mathbf{k}_t +
\mathbf{K}_t(\mathbf{x}_t^{\mathrm{new}} - \tilde{\mathbf{x}}_t)$ (`\eqref{eq:u_update}`). -/
def forwardControlUpdate {n m : ℕ}
    (uNom : ℕ → Fin m → ℝ) (xNom : ℕ → Fin n → ℝ)
    (k : ℕ → Fin m → ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (α : ℝ) (t : ℕ) (xNew : Fin n → ℝ) : Fin m → ℝ :=
  uNom t + α • k t + K t *ᵥ (xNew - xNom t)

/-- Nonlinear forward rollout starting at $\mathbf{x}_0^{\mathrm{new}} = \mathbf{x}_0$ under
$\mathbf{x}_{t+1}^{\mathrm{new}} = \mathbf{F}(\mathbf{x}_t^{\mathrm{new}},
\mathbf{u}_t^{\mathrm{new}}; t)$ (lines 331–333). -/
def forwardRollout {n m : ℕ}
    (F : ℕ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (uNom : ℕ → Fin m → ℝ) (xNom : ℕ → Fin n → ℝ)
    (k : ℕ → Fin m → ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (α : ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | t + 1 =>
    let xt := forwardRollout F x₀ uNom xNom k K α t
    F t xt (forwardControlUpdate uNom xNom k K α t xt)

@[simp, grind =]
theorem forwardRollout_zero {n m : ℕ}
    (F : ℕ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (uNom : ℕ → Fin m → ℝ) (xNom : ℕ → Fin n → ℝ)
    (k : ℕ → Fin m → ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (α : ℝ) :
    forwardRollout F x₀ uNom xNom k K α 0 = x₀ := rfl

@[simp, grind =]
theorem forwardRollout_succ {n m : ℕ}
    (F : ℕ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (uNom : ℕ → Fin m → ℝ) (xNom : ℕ → Fin n → ℝ)
    (k : ℕ → Fin m → ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (α : ℝ) (t : ℕ) :
    forwardRollout F x₀ uNom xNom k K α (t + 1) =
      F t (forwardRollout F x₀ uNom xNom k K α t)
        (forwardControlUpdate uNom xNom k K α t (forwardRollout F x₀ uNom xNom k K α t)) := rfl

/-- At line-search step $\alpha = 0$, the forward rollout reproduces any dynamically consistent
nominal trajectory $(\tilde{\mathbf{x}}, \tilde{\mathbf{u}})$ identically. -/
theorem forwardRollout_zero_alpha {n m : ℕ}
    {F : ℕ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x₀ : Fin n → ℝ} {uNom : ℕ → Fin m → ℝ} {xNom : ℕ → Fin n → ℝ}
    (k : ℕ → Fin m → ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ) {T : ℕ}
    (hx₀ : xNom 0 = x₀) (hdyn : ∀ t < T, xNom (t + 1) = F t (xNom t) (uNom t)) :
    (∀ t ≤ T, forwardRollout F x₀ uNom xNom k K 0 t = xNom t) ∧
      (∀ t < T, forwardControlUpdate uNom xNom k K 0 t
        (forwardRollout F x₀ uNom xNom k K 0 t) = uNom t) := by
  have hx : ∀ t ≤ T, forwardRollout F x₀ uNom xNom k K 0 t = xNom t := by
    intro t ht
    induction t with
    | zero => exact hx₀.symm
    | succ s ih =>
      have hs : s < T := Nat.lt_of_succ_le ht
      rw [forwardRollout_succ, ih hs.le, forwardControlUpdate]
      simp only [zero_smul, add_zero, sub_self, Matrix.mulVec_zero]
      exact (hdyn s hs).symm
  refine ⟨hx, fun t ht ↦ ?_⟩
  rw [hx t ht.le, forwardControlUpdate]
  simp only [zero_smul, add_zero, sub_self, Matrix.mulVec_zero]

end ForwardPass

/-! ### 4. Algorithm 1: Adaptive Barrier Relaxation Schedule -/

section Algorithm1

/-- Outer loop continuation predicate $\|\boldsymbol{\mu}\| > \epsilon_{\mathrm{barrier}}$ or
$\|\boldsymbol{\sigma}\| > \epsilon_{\mathrm{barrier}}$ (`\label{alg:barrier_update}`, line 378).
-/
def barrierContinueCond {n₁ m₁ : ℕ} (μ : Fin n₁ → ℝ) (σ : Fin m₁ → ℝ)
    (epsBarrier : ℝ) : Prop :=
  epsBarrier < ‖μ‖ ∨ epsBarrier < ‖σ‖

/-- Componentwise (Hadamard) product $\mathbf{r} \odot \boldsymbol{\mu}$ (lines 394–395). -/
def hadamardProd {ι : Type*} (r v : ι → ℝ) : ι → ℝ :=
  fun i ↦ r i * v i

@[simp, grind =]
theorem hadamardProd_apply {ι : Type*} (r v : ι → ℝ) (i : ι) :
    hadamardProd r v i = r i * v i := rfl

/-- Single outer-loop update of Algorithm 1 (`\label{alg:barrier_update}`, lines 382–396),
mapping `(μ, σ, μPrev, σPrev, rMu, rSigma)` and an inner-solver outcome (`none` for success,
`some (Sum.inl i)` if state constraint `i` failed, `some (Sum.inr j)` if control constraint `j`
failed) to the updated parameters and reduction factors. -/
def algorithm1Update {n₁ m₁ : ℕ} [DecidableEq (Fin n₁)] [DecidableEq (Fin m₁)]
    (β : ℝ)
    (state : (Fin n₁ → ℝ) × (Fin m₁ → ℝ) × (Fin n₁ → ℝ) × (Fin m₁ → ℝ) ×
      (Fin n₁ → ℝ) × (Fin m₁ → ℝ))
    (outcome : Option (Sum (Fin n₁) (Fin m₁))) :
    (Fin n₁ → ℝ) × (Fin m₁ → ℝ) × (Fin n₁ → ℝ) × (Fin m₁ → ℝ) ×
      (Fin n₁ → ℝ) × (Fin m₁ → ℝ) :=
  let (μ, σ, μPrev, σPrev, rMu, rSigma) := state
  match outcome with
  | none =>
    (hadamardProd rMu μ, hadamardProd rSigma σ, μ, σ, rMu, rSigma)
  | some (Sum.inl i) =>
    (μPrev, σPrev, μPrev, σPrev, Function.update rMu i (min 1 (rMu i * β)), rSigma)
  | some (Sum.inr j) =>
    (μPrev, σPrev, μPrev, σPrev, rMu, Function.update rSigma j (min 1 (rSigma j * β)))

/-- Algorithm 1 preserves strict positivity of all barrier parameters and `(0, 1]` membership of
all reduction factors across both successful and failed inner solves whenever `1 < β`. -/
theorem algorithm1Update_pos_invariant {n₁ m₁ : ℕ}
    [DecidableEq (Fin n₁)] [DecidableEq (Fin m₁)]
    {β : ℝ} (hβ : 1 < β)
    {μ μPrev rMu : Fin n₁ → ℝ} {σ σPrev rSigma : Fin m₁ → ℝ}
    (hμ : ∀ i, 0 < μ i) (hσ : ∀ j, 0 < σ j)
    (hμP : ∀ i, 0 < μPrev i) (hσP : ∀ j, 0 < σPrev j)
    (hrμ : ∀ i, 0 < rMu i ∧ rMu i ≤ 1) (hrσ : ∀ j, 0 < rSigma j ∧ rSigma j ≤ 1)
    (outcome : Option (Sum (Fin n₁) (Fin m₁))) :
    let (μ', σ', μP', σP', rμ', rσ') :=
      algorithm1Update β (μ, σ, μPrev, σPrev, rMu, rSigma) outcome
    (∀ i, 0 < μ' i) ∧ (∀ j, 0 < σ' j) ∧
      (∀ i, 0 < μP' i) ∧ (∀ j, 0 < σP' j) ∧
      (∀ i, 0 < rμ' i ∧ rμ' i ≤ 1) ∧ (∀ j, 0 < rσ' j ∧ rσ' j ≤ 1) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  cases outcome with
  | none =>
    simp only [algorithm1Update, hadamardProd_apply]
    exact ⟨fun i ↦ mul_pos (hrμ i).1 (hμ i), fun j ↦ mul_pos (hrσ j).1 (hσ j),
      hμ, hσ, hrμ, hrσ⟩
  | some idx =>
    cases idx with
    | inl i₀ =>
      simp only [algorithm1Update]
      refine ⟨hμP, hσP, hμP, hσP, fun i ↦ ?_, hrσ⟩
      by_cases hi : i = i₀
      · subst hi
        simp only [Function.update_self]
        exact ⟨lt_min zero_lt_one (mul_pos (hrμ i).1 hβ0), min_le_left _ _⟩
      · simp only [Function.update_of_ne hi]
        exact hrμ i
    | inr j₀ =>
      simp only [algorithm1Update]
      refine ⟨hμP, hσP, hμP, hσP, hrμ, fun j ↦ ?_⟩
      by_cases hj : j = j₀
      · subst hj
        simp only [Function.update_self]
        exact ⟨lt_min zero_lt_one (mul_pos (hrσ j).1 hβ0), min_le_left _ _⟩
      · simp only [Function.update_of_ne hj]
        exact hrσ j

/-- On a successful inner solve (`outcome = none`), every barrier parameter with reduction factor
`r < 1` decreases strictly. -/
theorem algorithm1Update_success_strictMono {n₁ m₁ : ℕ}
    [DecidableEq (Fin n₁)] [DecidableEq (Fin m₁)]
    (β : ℝ) {μ μPrev rMu : Fin n₁ → ℝ} {σ σPrev rSigma : Fin m₁ → ℝ}
    (hμ : ∀ i, 0 < μ i) (hσ : ∀ j, 0 < σ j)
    (hrμ : ∀ i, rMu i < 1) (hrσ : ∀ j, rSigma j < 1) :
    let (μ', σ', _, _, _, _) :=
      algorithm1Update β (μ, σ, μPrev, σPrev, rMu, rSigma) none
    (∀ i, μ' i < μ i) ∧ (∀ j, σ' j < σ j) := by
  simp only [algorithm1Update, hadamardProd_apply]
  exact ⟨fun i ↦ mul_lt_of_lt_one_left (hμ i) (hrμ i),
    fun j ↦ mul_lt_of_lt_one_left (hσ j) (hrσ j)⟩

/-- On a failed inner solve (`outcome = some (Sum.inl i)` or `some (Sum.inr j)`), Algorithm 1
reverts `(μ, σ)` to `(μPrev, σPrev)` and increases the failed reduction factor toward `1`
(`r ≤ min 1 (r * β)`), making the subsequent barrier reduction more conservative. -/
theorem algorithm1Update_failure_relaxation {n₁ m₁ : ℕ}
    [DecidableEq (Fin n₁)] [DecidableEq (Fin m₁)]
    {β : ℝ} (hβ : 1 ≤ β)
    (μ μPrev rMu : Fin n₁ → ℝ) (σ σPrev rSigma : Fin m₁ → ℝ)
    (hrμ : ∀ i, 0 ≤ rMu i ∧ rMu i ≤ 1) (hrσ : ∀ j, 0 ≤ rSigma j ∧ rSigma j ≤ 1) :
    (∀ i,
      let (μ', σ', _, _, rμ', _) :=
        algorithm1Update β (μ, σ, μPrev, σPrev, rMu, rSigma) (some (Sum.inl i))
      μ' = μPrev ∧ σ' = σPrev ∧ rMu i ≤ rμ' i) ∧
    (∀ j,
      let (μ', σ', _, _, _, rσ') :=
        algorithm1Update β (μ, σ, μPrev, σPrev, rMu, rSigma) (some (Sum.inr j))
      μ' = μPrev ∧ σ' = σPrev ∧ rSigma j ≤ rσ' j) := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [algorithm1Update, Function.update_self]
    exact ⟨trivial, trivial, le_min (hrμ i).2 (le_mul_of_one_le_right (hrμ i).1 hβ)⟩
  · simp only [algorithm1Update, Function.update_self]
    exact ⟨trivial, trivial, le_min (hrσ j).2 (le_mul_of_one_le_right (hrσ j).1 hβ)⟩

end Algorithm1

/-! ### 5. Finite-Barrier Feedback Stabilization and Channel Attenuation -/

section FeedbackStabilization

/-- Componentwise Euclidean projection $\Pi_{\mathcal{U}}(\mathbf{u})$ onto the admissible
control box $[\underline{\mathbf{u}}, \overline{\mathbf{u}}]$ (`\eqref{eq:feedback_stabilization}`).
-/
def boxProject {m : ℕ} (uMin uMax u : Fin m → ℝ) : Fin m → ℝ :=
  fun j ↦ max (uMin j) (min (uMax j) (u j))

theorem boxProject_def {m : ℕ} (uMin uMax u : Fin m → ℝ) :
    boxProject uMin uMax u = fun j ↦ max (uMin j) (min (uMax j) (u j)) := rfl

@[simp, grind =]
theorem boxProject_apply {m : ℕ} (uMin uMax u : Fin m → ℝ) (j : Fin m) :
    boxProject uMin uMax u j = max (uMin j) (min (uMax j) (u j)) := rfl

/-- Componentwise identification of `boxProject` with `Set.projIcc`. -/
theorem boxProject_apply_eq_projIcc {m : ℕ} {uMin uMax : Fin m → ℝ}
    (hlu : ∀ j, uMin j ≤ uMax j) (u : Fin m → ℝ) (j : Fin m) :
    boxProject uMin uMax u j = (Set.projIcc (uMin j) (uMax j) (hlu j) (u j) : ℝ) := rfl

/-- Identification of `boxProject` with `Dynamics.separableQuadMinimizer` for unit quadratic
weights (`B j = 1 / 2`). -/
theorem boxProject_eq_separableQuadMinimizer {m : ℕ} {uMin uMax : Fin m → ℝ}
    (hlu : ∀ j, uMin j ≤ uMax j) (u : Fin m → ℝ) :
    boxProject uMin uMax u = Dynamics.separableQuadMinimizer hlu (fun _ ↦ 1 / 2) u := by
  ext j
  simp only [boxProject_apply, Dynamics.separableQuadMinimizer_apply,
    Dynamics.quadControlMinimizer_def]
  have h2 : u j / (2 * (1 / 2)) = u j := by ring
  rw [h2]
  rfl

/-- Closed-loop finite-barrier projected feedback controller
$$\mathbf{u}_k^{\mathrm{cl}} = \Pi_{\mathcal{U}}\left[\bar{\mathbf{u}}_k^{\mathrm{fb}} +
\mathbf{K}_k^{\mathrm{fb}}(\mathbf{x}_k - \bar{\mathbf{x}}_k^{\mathrm{fb}})\right]$$
(`\eqref{eq:feedback_stabilization}`). -/
def closedLoopFeedbackControl {n m : ℕ}
    (uMin uMax : Fin m → ℝ) (uFb : Fin m → ℝ) (xFb : Fin n → ℝ)
    (KFb : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) : Fin m → ℝ :=
  boxProject uMin uMax (uFb + KFb *ᵥ (x - xFb))

/-- Unconditional control admissibility: whenever $\underline{\mathbf{u}} \le
\overline{\mathbf{u}}$, `closedLoopFeedbackControl` always lies in
$\mathcal{U} = \mathrm{boxSet}\,\underline{\mathbf{u}}\,\overline{\mathbf{u}}$. -/
theorem closedLoopFeedbackControl_mem_boxSet {n m : ℕ}
    {uMin uMax : Fin m → ℝ} (hlu : ∀ j, uMin j ≤ uMax j)
    (uFb : Fin m → ℝ) (xFb : Fin n → ℝ) (KFb : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    closedLoopFeedbackControl uMin uMax uFb xFb KFb x ∈ boxSet uMin uMax := by
  intro j
  simp only [closedLoopFeedbackControl, boxProject_apply]
  exact ⟨le_max_left _ _, max_le (hlu j) (min_le_left _ _)⟩

/-- At the nominal state $\mathbf{x}_k = \bar{\mathbf{x}}_k^{\mathrm{fb}}$, if
$\bar{\mathbf{u}}_k^{\mathrm{fb}} \in \mathcal{U}$, the closed-loop controller reproduces
$\bar{\mathbf{u}}_k^{\mathrm{fb}}$ identically. -/
theorem closedLoopFeedbackControl_at_nominal {n m : ℕ}
    {uMin uMax uFb : Fin m → ℝ} (huFb : uFb ∈ boxSet uMin uMax)
    (xFb : Fin n → ℝ) (KFb : Matrix (Fin m) (Fin n) ℝ) :
    closedLoopFeedbackControl uMin uMax uFb xFb KFb xFb = uFb := by
  ext j
  simp only [closedLoopFeedbackControl, sub_self, Matrix.mulVec_zero, add_zero, boxProject_apply,
    min_eq_right (huFb j).2, max_eq_right (huFb j).1]

/-- Componentwise $1$-Lipschitz non-expansiveness of `boxProject`. -/
theorem abs_boxProject_sub_le {m : ℕ} {uMin uMax : Fin m → ℝ}
    (u₁ u₂ : Fin m → ℝ) (j : Fin m) :
    |boxProject uMin uMax u₁ j - boxProject uMin uMax u₂ j| ≤ |u₁ j - u₂ j| := by
  simp only [boxProject_apply, abs_sub_le_iff]
  constructor
  · refine sub_le_iff_le_add.mpr (max_le (sub_le_iff_le_add.mp ?_) (sub_le_iff_le_add.mp ?_))
    · exact le_trans (sub_nonpos.mpr (le_max_left _ _)) (abs_nonneg _)
    · have h1 : min (uMax j) (u₁ j) - max (uMin j) (min (uMax j) (u₂ j)) ≤
          min (uMax j) (u₁ j) - min (uMax j) (u₂ j) :=
        sub_le_sub_left (le_max_right _ _) _
      have h2 : min (uMax j) (u₁ j) - min (uMax j) (u₂ j) ≤ |u₁ j - u₂ j| := by
        rcases le_total (uMax j) (u₂ j) with hle | hge
        · rw [min_eq_left hle]
          exact le_trans (sub_nonpos.mpr (min_le_left _ _)) (abs_nonneg _)
        · rw [min_eq_right hge]
          exact le_trans (sub_le_sub_right (min_le_right _ _) _) (le_abs_self _)
      exact h1.trans h2
  · refine sub_le_iff_le_add.mpr (max_le (sub_le_iff_le_add.mp ?_) (sub_le_iff_le_add.mp ?_))
    · exact le_trans (sub_nonpos.mpr (le_max_left _ _)) (abs_nonneg _)
    · have h1 : min (uMax j) (u₂ j) - max (uMin j) (min (uMax j) (u₁ j)) ≤
          min (uMax j) (u₂ j) - min (uMax j) (u₁ j) :=
        sub_le_sub_left (le_max_right _ _) _
      have h2 : min (uMax j) (u₂ j) - min (uMax j) (u₁ j) ≤ |u₁ j - u₂ j| := by
        rcases le_total (uMax j) (u₁ j) with hle | hge
        · rw [min_eq_left hle]
          exact le_trans (sub_nonpos.mpr (min_le_left _ _)) (abs_nonneg _)
        · rw [min_eq_right hge]
          exact le_trans (sub_le_sub_right (min_le_right _ _) _)
            (neg_sub (u₁ j) (u₂ j) ▸ neg_le_abs (u₁ j - u₂ j))
      exact h1.trans h2

/-- **Boundary curvature blow-up (left boundary, line 453).** As $u_j \to \underline{u}_j^+$,
the logarithmic-barrier curvature $(\boldsymbol{\omega}_{\mathbf{uu}})_{jj}(u_j) \to +\infty$
for any fixed $\sigma_j > 0$. -/
theorem logBarrierHessEntry_tendsto_atTop_left {uMin uMax σ_j : ℝ}
    (hσ : 0 < σ_j) :
    Filter.Tendsto (logBarrierHessEntry uMin uMax σ_j)
      (nhdsWithin uMin (Set.Ioi uMin)) Filter.atTop := by
  have heq : logBarrierHessEntry uMin uMax σ_j =
      fun u ↦ σ_j * ((u - uMin)⁻¹ ^ 2 + (uMax - u)⁻¹ ^ 2) :=
    funext fun u ↦ logBarrierHessEntry_def _ _ _ u
  rw [heq]
  refine Filter.Tendsto.const_mul_atTop hσ ?_
  have h1 : Filter.Tendsto (fun u : ℝ ↦ (u - uMin)⁻¹ ^ 2)
      (nhdsWithin uMin (Set.Ioi uMin)) Filter.atTop := by
    have hsub : Filter.Tendsto (fun u : ℝ ↦ u - uMin)
        (nhdsWithin uMin (Set.Ioi uMin)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun u hu ↦ sub_pos.mpr hu⟩
      have hc : ContinuousWithinAt (fun u : ℝ ↦ u - uMin) (Set.Ioi uMin) uMin :=
        continuousWithinAt_id.sub continuousWithinAt_const
      exact sub_self uMin ▸ hc
    have hinv : Filter.Tendsto (fun u : ℝ ↦ (u - uMin)⁻¹)
        (nhdsWithin uMin (Set.Ioi uMin)) Filter.atTop :=
      tendsto_inv_nhdsGT_zero.comp hsub
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hinv
  exact Filter.tendsto_atTop_mono (fun u ↦ le_add_of_nonneg_right (sq_nonneg _)) h1

/-- **Boundary curvature blow-up (right boundary, line 453).** As $u_j \to \overline{u}_j^-$,
the logarithmic-barrier curvature $(\boldsymbol{\omega}_{\mathbf{uu}})_{jj}(u_j) \to +\infty$
for any fixed $\sigma_j > 0$. -/
theorem logBarrierHessEntry_tendsto_atTop_right {uMin uMax σ_j : ℝ}
    (hσ : 0 < σ_j) :
    Filter.Tendsto (logBarrierHessEntry uMin uMax σ_j)
      (nhdsWithin uMax (Set.Iio uMax)) Filter.atTop := by
  have heq : logBarrierHessEntry uMin uMax σ_j =
      fun u ↦ σ_j * ((u - uMin)⁻¹ ^ 2 + (uMax - u)⁻¹ ^ 2) :=
    funext fun u ↦ logBarrierHessEntry_def _ _ _ u
  rw [heq]
  refine Filter.Tendsto.const_mul_atTop hσ ?_
  have h1 : Filter.Tendsto (fun u : ℝ ↦ (uMax - u)⁻¹ ^ 2)
      (nhdsWithin uMax (Set.Iio uMax)) Filter.atTop := by
    have hsub : Filter.Tendsto (fun u : ℝ ↦ uMax - u)
        (nhdsWithin uMax (Set.Iio uMax)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun u hu ↦ sub_pos.mpr hu⟩
      have hc : ContinuousWithinAt (fun u : ℝ ↦ uMax - u) (Set.Iio uMax) uMax :=
        continuousWithinAt_const.sub continuousWithinAt_id
      exact sub_self uMax ▸ hc
    have hinv : Filter.Tendsto (fun u : ℝ ↦ (uMax - u)⁻¹)
        (nhdsWithin uMax (Set.Iio uMax)) Filter.atTop :=
      tendsto_inv_nhdsGT_zero.comp hsub
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hinv
  exact Filter.tendsto_atTop_mono (fun u ↦ le_add_of_nonneg_left (sq_nonneg _)) h1

/-- Scalar/diagonal channel feedback gain
$K_j(u_j) = -\frac{q_{ux,j}}{q_{uu,j} + (\boldsymbol{\omega}_{\mathbf{uu}})_{jj}(u_j) + \zeta}$
at finite barrier $\sigma_j > 0$ (line 453, line 1189). -/
def scalarChannelGain (uMin uMax σ_j qUU_j qUX_j ζ u_j : ℝ) : ℝ :=
  -(qUX_j / (qUU_j + logBarrierHessEntry uMin uMax σ_j u_j + ζ))

/-- **Channel attenuation bound (line 453, line 1189).** For any strictly interior control
$u_j \in (\underline{u}_j, \overline{u}_j)$ with $\sigma_j > 0$ and $q_{uu,j} + \zeta \ge 0$,
$$|K_j(u_j)| \le \frac{|q_{ux,j}|}{(\boldsymbol{\omega}_{\mathbf{uu}})_{jj}(u_j)} =
\frac{|q_{ux,j}|}{\sigma_j \left((u_j - \underline{u}_j)^{-2} +
(\overline{u}_j - u_j)^{-2}\right)},$$
so feedback corrections through channel $j$ are attenuated toward zero as $u_j$ approaches either
saturation boundary. -/
theorem scalarChannelGain_abs_le {uMin uMax σ_j qUU_j qUX_j ζ u_j : ℝ}
    (hσ : 0 < σ_j) (hl : uMin < u_j) (hu : u_j < uMax) (hreg : 0 ≤ qUU_j + ζ) :
    |scalarChannelGain uMin uMax σ_j qUU_j qUX_j ζ u_j| ≤
      |qUX_j| / logBarrierHessEntry uMin uMax σ_j u_j := by
  have hω : 0 < logBarrierHessEntry uMin uMax σ_j u_j :=
    logBarrierHessEntry_pos hσ hl hu
  have hden : logBarrierHessEntry uMin uMax σ_j u_j ≤
      qUU_j + logBarrierHessEntry uMin uMax σ_j u_j + ζ := by linarith
  have hden_pos : 0 < qUU_j + logBarrierHessEntry uMin uMax σ_j u_j + ζ := lt_of_lt_of_le hω hden
  unfold scalarChannelGain
  rw [abs_neg, abs_div, abs_of_pos hden_pos]
  exact div_le_div_of_nonneg_left (abs_nonneg qUX_j) hω hden

end FeedbackStabilization

end Papers.arxiv_2609_32075
