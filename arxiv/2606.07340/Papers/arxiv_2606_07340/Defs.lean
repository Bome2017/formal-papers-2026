module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ailun Jian, Xun Li, Weigang Sun, Gaohang
   Yu, "Explicit Convergence Regions of PID-Damped Accelerated Gradient Methods in Nonconvex
   Optimization", arXiv:2606.07340 (v1), https://arxiv.org/abs/2606.07340. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block

import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Problem Formulation, Regularity Condition, and Third-Order PID State-Space Model

Foundational definitions for the PID-damped accelerated gradient method under the Regularity
Condition (`arXiv:2606.07340v1`, Section 2 and Section 3.1):

1. **Regularity Condition** (`SatisfiesGlobalRC`, `SatisfiesLocalRC`): global and local
   $RC(\mu, \lambda, \epsilon)$ inequalities around a stationary point $\boldsymbol{x}_*$, together
   with the Cauchy–Schwarz parameter bound $\mu\lambda \le 1$ (`SatisfiesGlobalRC.mul_le_one`) and
   gradient norm bound (`SatisfiesLocalRC.norm_gradient_le`).
2. **Unified PID-damped accelerated gradient recurrence** (`PIDParams`, `pidQuery`, `pidTraj`),
   standard algorithm specializations (`gdParams`, `hbParams`, `nagParams`, `pidParams`), and the
   look-ahead Nesterov expansion (`nag_query_recurrence`).
3. **Kronecker-decoupled LTI state-space matrices and relaxed system** (`sysA`, `sysB`, `sysC`,
   `sysD`, `qcMult`, `relaxedA`, `relaxedB`, `relaxedC`, `relaxedD`, `relaxedQCMult`,
   `relaxedTraj`) and exact trajectory correspondence (`relaxedTraj_eq_pidTraj`).

## Main declarations

- `SatisfiesGlobalRC`, `SatisfiesLocalRC`, `SatisfiesGlobalRC.toLocalRC`,
  `SatisfiesGlobalRC.mul_le_one`, `SatisfiesLocalRC.norm_gradient_le`.
- `PIDParams`, `gdParams`, `hbParams`, `nagParams`, `pidParams`, `pidQuery`, `pidTraj`,
  `nag_query_recurrence`.
- `sysA`, `sysB`, `sysC`, `sysD`, `qcMult`, `relaxedA`, `relaxedB`, `relaxedC`, `relaxedD`,
  `relaxedR1`, `relaxedR2`, `relaxedQCMult`, `relaxedTraj`, `relaxedTraj_eq_pidTraj`.

## Source correspondence

Anchored to `autosam.tex` (`arXiv:2606.07340v1`):
- `\label{def:RC}`, `\eqref{eq:RC_ineq}`, `\label{rem:local_to_global}`:
  `SatisfiesGlobalRC`, `SatisfiesLocalRC`, `SatisfiesGlobalRC.toLocalRC`,
  `SatisfiesGlobalRC.mul_le_one`.
- `\eqref{eq:unified_sys}`–`\eqref{eq:matrix}`: `PIDParams`, `gdParams`, `hbParams`, `nagParams`,
  `pidParams`, `pidQuery`, `pidTraj`, `sysA`, `sysB`, `sysC`, `sysD`, `qcMult`.
- `\eqref{eq:nag_expansion}`, `\eqref{eq:relaxed_matrices}`: `nag_query_recurrence`,
  `relaxedA`, `relaxedB`, `relaxedC`, `relaxedD`, `relaxedR1`, `relaxedR2`, `relaxedQCMult`,
  `relaxedTraj`, `relaxedTraj_eq_pidTraj`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2606_07340

section RegularityCondition

/-- Global Regularity Condition $\mathrm{RC}(\mu, \lambda)$ for $f : \mathbb{R}^d \to \mathbb{R}$
around a stationary point $\boldsymbol{x}_*$ (`\label{def:RC}`, `\label{rem:local_to_global}`):
$\mu > 0$, $\lambda > 0$, $\nabla f(\boldsymbol{x}_*) = 0$, and
$\langle \nabla f(\boldsymbol{x}), \boldsymbol{x} - \boldsymbol{x}_* \rangle \ge
\frac{\mu}{2}\|\nabla f(\boldsymbol{x})\|^2 + \frac{\lambda}{2}\|\boldsymbol{x} -
\boldsymbol{x}_*\|^2$
for all $\boldsymbol{x} \in \mathbb{R}^d$. -/
def SatisfiesGlobalRC {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (μ lam : ℝ) : Prop :=
  0 < μ ∧ 0 < lam ∧ gradient f xStar = 0 ∧
    ∀ x : EuclideanSpace ℝ (Fin d),
      (μ / 2) * ‖gradient f x‖ ^ 2 + (lam / 2) * ‖x - xStar‖ ^ 2 ≤
        ⟪gradient f x, x - xStar⟫

/-- Definitional unfolding of `SatisfiesGlobalRC`. -/
theorem satisfiesGlobalRC_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (μ lam : ℝ) :
    SatisfiesGlobalRC f xStar μ lam =
      (0 < μ ∧ 0 < lam ∧ gradient f xStar = 0 ∧
        ∀ x : EuclideanSpace ℝ (Fin d),
          (μ / 2) * ‖gradient f x‖ ^ 2 + (lam / 2) * ‖x - xStar‖ ^ 2 ≤
            ⟪gradient f x, x - xStar⟫) := rfl

/-- Local Regularity Condition $\mathrm{RC}(\mu, \lambda, \epsilon)$ for
$f : \mathbb{R}^d \to \mathbb{R}$ around a local minimizer $\boldsymbol{x}_*$ (`\label{def:RC}`):
$\mu, \lambda, \epsilon > 0$, $\nabla f(\boldsymbol{x}_*) = 0$, and the RC inequality holds on
$\mathcal{N}_\epsilon(\boldsymbol{x}_*) =
\{\boldsymbol{x} : \|\boldsymbol{x} - \boldsymbol{x}_*\| \le \epsilon \|\boldsymbol{x}_*\|\}$. -/
def SatisfiesLocalRC {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (μ lam eps : ℝ) : Prop :=
  0 < μ ∧ 0 < lam ∧ 0 < eps ∧ gradient f xStar = 0 ∧
    ∀ x : EuclideanSpace ℝ (Fin d),
      ‖x - xStar‖ ≤ eps * ‖xStar‖ →
      (μ / 2) * ‖gradient f x‖ ^ 2 + (lam / 2) * ‖x - xStar‖ ^ 2 ≤
        ⟪gradient f x, x - xStar⟫

/-- Definitional unfolding of `SatisfiesLocalRC`. -/
theorem satisfiesLocalRC_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (μ lam eps : ℝ) :
    SatisfiesLocalRC f xStar μ lam eps =
      (0 < μ ∧ 0 < lam ∧ 0 < eps ∧ gradient f xStar = 0 ∧
        ∀ x : EuclideanSpace ℝ (Fin d),
          ‖x - xStar‖ ≤ eps * ‖xStar‖ →
          (μ / 2) * ‖gradient f x‖ ^ 2 + (lam / 2) * ‖x - xStar‖ ^ 2 ≤
            ⟪gradient f x, x - xStar⟫) := rfl

/-- Global $\mathrm{RC}(\mu, \lambda)$ implies local $\mathrm{RC}(\mu, \lambda, \epsilon)$
for any radius $\epsilon > 0$. -/
theorem SatisfiesGlobalRC.toLocalRC {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {μ lam eps : ℝ}
    (h : SatisfiesGlobalRC f xStar μ lam) (heps : 0 < eps) :
    SatisfiesLocalRC f xStar μ lam eps :=
  ⟨h.1, h.2.1, heps, h.2.2.1, fun x _ ↦ h.2.2.2 x⟩

/-- Cauchy–Schwarz gradient norm bound under the Regularity Condition:
$\|\nabla f(\boldsymbol{x})\| \le \frac{2}{\mu}\|\boldsymbol{x} - \boldsymbol{x}_*\|$. -/
theorem norm_gradient_le_of_rc_ineq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar x : EuclideanSpace ℝ (Fin d)} {μ lam : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam)
    (hrc : (μ / 2) * ‖gradient f x‖ ^ 2 + (lam / 2) * ‖x - xStar‖ ^ 2 ≤
      ⟪gradient f x, x - xStar⟫) :
    ‖gradient f x‖ ≤ (2 / μ) * ‖x - xStar‖ := by
  by_cases hg : gradient f x = 0
  · simp only [hg, norm_zero]
    positivity
  · have hg_pos : 0 < ‖gradient f x‖ := norm_pos_iff.mpr hg
    have hcs : ⟪gradient f x, x - xStar⟫ ≤ ‖gradient f x‖ * ‖x - xStar‖ :=
      real_inner_le_norm _ _
    have hsq : (μ / 2) * ‖gradient f x‖ ^ 2 ≤ ‖gradient f x‖ * ‖x - xStar‖ := by
      have : 0 ≤ (lam / 2) * ‖x - xStar‖ ^ 2 := by positivity
      linarith
    have hmul : ‖gradient f x‖ * ((μ / 2) * ‖gradient f x‖) ≤
        ‖gradient f x‖ * ‖x - xStar‖ := by linarith
    have hle : (μ / 2) * ‖gradient f x‖ ≤ ‖x - xStar‖ :=
      le_of_mul_le_mul_left hmul hg_pos
    calc ‖gradient f x‖
        = (2 / μ) * ((μ / 2) * ‖gradient f x‖) := by field_simp
      _ ≤ (2 / μ) * ‖x - xStar‖ := by gcongr

/-- Under local $\mathrm{RC}(\mu, \lambda, \epsilon)$, every point in
$\mathcal{N}_\epsilon(\boldsymbol{x}_*)$ satisfies
$\|\nabla f(\boldsymbol{x})\| \le \frac{2}{\mu}\|\boldsymbol{x} - \boldsymbol{x}_*\|$. -/
theorem SatisfiesLocalRC.norm_gradient_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar x : EuclideanSpace ℝ (Fin d)} {μ lam eps : ℝ}
    (h : SatisfiesLocalRC f xStar μ lam eps) (hx : ‖x - xStar‖ ≤ eps * ‖xStar‖) :
    ‖gradient f x‖ ≤ (2 / μ) * ‖x - xStar‖ :=
  norm_gradient_le_of_rc_ineq h.1 h.2.1 (h.2.2.2.2 x hx)

/-- Cauchy–Schwarz parameter restriction (`\label{def:RC}`): if the RC inequality holds at some
point $\boldsymbol{x} \neq \boldsymbol{x}_*$, then $\mu\lambda \le 1$. -/
theorem SatisfiesGlobalRC.mul_le_one {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar x : EuclideanSpace ℝ (Fin d)} {μ lam : ℝ}
    (h : SatisfiesGlobalRC f xStar μ lam) (hx : x ≠ xStar) :
    μ * lam ≤ 1 := by
  have hrc := h.2.2.2 x
  have hcs : ⟪gradient f x, x - xStar⟫ ≤ ‖gradient f x‖ * ‖x - xStar‖ :=
    real_inner_le_norm _ _
  have hgm : Real.sqrt (μ * lam) * (‖gradient f x‖ * ‖x - xStar‖) ≤
      (μ / 2) * ‖gradient f x‖ ^ 2 + (lam / 2) * ‖x - xStar‖ ^ 2 := by
    have hμ0 : 0 ≤ μ := h.1.le
    have hlam0 : 0 ≤ lam := h.2.1.le
    have hsq_nonneg : 0 ≤ (Real.sqrt μ * ‖gradient f x‖ - Real.sqrt lam * ‖x - xStar‖) ^ 2 :=
      sq_nonneg _
    have hmul_sqrt : Real.sqrt (μ * lam) = Real.sqrt μ * Real.sqrt lam :=
      Real.sqrt_mul hμ0 lam
    rw [hmul_sqrt]
    nlinarith [Real.sq_sqrt hμ0, Real.sq_sqrt hlam0,
      norm_nonneg (gradient f x), norm_nonneg (x - xStar)]
  have hx_pos : 0 < ‖x - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hg_ne : gradient f x ≠ 0 := by
    intro hg0
    simp only [hg0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_add, inner_zero_left] at hrc
    have : 0 < (lam / 2) * ‖x - xStar‖ ^ 2 := mul_pos (half_pos h.2.1) (sq_pos_of_pos hx_pos)
    linarith
  have hg_pos : 0 < ‖gradient f x‖ := norm_pos_iff.mpr hg_ne
  have hprod_pos : 0 < ‖gradient f x‖ * ‖x - xStar‖ := mul_pos hg_pos hx_pos
  have hsqrt_le : Real.sqrt (μ * lam) ≤ 1 := by
    nlinarith
  have hμlam_nonneg : 0 ≤ μ * lam := mul_nonneg h.1.le h.2.1.le
  calc μ * lam = Real.sqrt (μ * lam) ^ 2 := (Real.sq_sqrt hμlam_nonneg).symm
    _ ≤ 1 ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_one]; exact hsqrt_le)
    _ = 1 := one_pow 2

end RegularityCondition

section AlgorithmDynamics

/-- Hyperparameter tuple $\boldsymbol{\xi} = (\alpha, \beta, \hat{\beta}, \gamma)^\top$ for the
unified PID-damped accelerated gradient method (`\eqref{eq:unified_sys}`). -/
@[ext]
structure PIDParams where
  /-- Step size $\alpha$. -/
  α : ℝ
  /-- Standard momentum coefficient $\beta$. -/
  β : ℝ
  /-- Look-ahead momentum coefficient $\hat{\beta}$. -/
  βHat : ℝ
  /-- Derivative damping coefficient $\gamma$. -/
  γ : ℝ

/-- Gradient Descent (GD) parameter specialization $(\alpha, 0, 0, 0)$
(`\eqref{eq:order-accelerated method}`). -/
def gdParams (α : ℝ) : PIDParams := ⟨α, 0, 0, 0⟩

/-- Heavy Ball (HB) parameter specialization $(\alpha, \beta, 0, 0)$
(`\eqref{eq:order-accelerated method}`). -/
def hbParams (α β : ℝ) : PIDParams := ⟨α, β, 0, 0⟩

/-- Nesterov Accelerated Gradient (NAG) parameter specialization $(\alpha, \beta, \hat{\beta}, 0)$
(`\eqref{eq:order-accelerated method}`). -/
def nagParams (α β βHat : ℝ) : PIDParams := ⟨α, β, βHat, 0⟩

/-- PID-damped accelerated gradient parameter specialization $(\alpha, \beta, 0, \gamma)$
(`\eqref{eq:order-accelerated method}`). -/
def pidParams (α β γ : ℝ) : PIDParams := ⟨α, β, 0, γ⟩

/-- Look-ahead query point $\boldsymbol{y}_k = (1 + \hat{\beta})\boldsymbol{x}_k -
\hat{\beta}\boldsymbol{x}_{k-1}$ (`\eqref{eq:unified_sys}`). -/
def pidQuery {d : ℕ} (p : PIDParams) (xCurr xPrev : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (1 + p.βHat) • xCurr - p.βHat • xPrev

@[simp]
theorem pidQuery_pidParams {d : ℕ} (α β γ : ℝ) (xCurr xPrev : EuclideanSpace ℝ (Fin d)) :
    pidQuery (pidParams α β γ) xCurr xPrev = xCurr := by
  simp [pidQuery, pidParams]

/-- Discrete-time trajectory $(\boldsymbol{x}_k, \boldsymbol{x}_{k-1}, \boldsymbol{u}_{k-1})$ of
the unified PID-damped accelerated gradient system (`\eqref{eq:unified_sys}`), initialized at
$(\boldsymbol{x}_0, \boldsymbol{x}_{-1}, \nabla f(\boldsymbol{x}_{-1}))$. -/
noncomputable def pidTraj {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : PIDParams)
    (x0 xm1 : EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0 => (x0, xm1, gradient f xm1)
  | k + 1 =>
    let st := pidTraj f p x0 xm1 k
    let yk := pidQuery p st.1 st.2.1
    let uk := gradient f yk
    ((1 + p.β) • st.1 - p.β • st.2.1 - (p.α + p.γ) • uk + p.γ • st.2.2, st.1, uk)

/-- Look-ahead NAG reformulation as Heavy Ball plus gradient-difference damping
(`\eqref{eq:nag_expansion}`): when $\gamma = 0$ and $\hat{\beta} = \beta$,
$\boldsymbol{y}_{k+1} = \boldsymbol{y}_k - \alpha\nabla f(\boldsymbol{y}_k) +
\beta(\boldsymbol{y}_k - \boldsymbol{y}_{k-1}) -
\alpha\beta(\nabla f(\boldsymbol{y}_k) - \nabla f(\boldsymbol{y}_{k-1}))$. -/
theorem nag_query_recurrence {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (α β : ℝ)
    (x0 xm1 : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    let p := nagParams α β β
    let y := fun n ↦ pidQuery p (pidTraj f p x0 xm1 n).1 (pidTraj f p x0 xm1 n).2.1
    y (k + 2) = y (k + 1) - α • gradient f (y (k + 1)) + β • (y (k + 1) - y k) -
      (α * β) • (gradient f (y (k + 1)) - gradient f (y k)) := by
  dsimp only [pidQuery, pidTraj, nagParams]
  module

end AlgorithmDynamics

section StateSpaceMatrices

/-- Unrelaxed LTI state transition matrix $\mathbf{A} \in \mathbb{R}^{3 \times 3}$
(`\eqref{eq:matrix}`). -/
def sysA (p : PIDParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 + p.β
    | 0, 1 => -p.β
    | 0, 2 => p.γ
    | 1, 0 => 1
    | 2, _ => 0
    | 1, 1 | 1, 2 => 0

/-- Unrelaxed LTI input matrix $\mathbf{B} \in \mathbb{R}^{3 \times 1}$ (`\eqref{eq:matrix}`). -/
def sysB (p : PIDParams) : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦
    match i with
    | 0 => -(p.α + p.γ)
    | 1 => 0
    | 2 => 1

/-- Unrelaxed LTI output matrix $\mathbf{C} \in \mathbb{R}^{1 \times 3}$ (`\eqref{eq:matrix}`). -/
def sysC (p : PIDParams) : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of fun _ j ↦
    match j with
    | 0 => 1 + p.βHat
    | 1 => -p.βHat
    | 2 => 0

/-- Unrelaxed LTI feedthrough matrix $\mathbf{D} = \mathbf{0} \in \mathbb{R}^{1 \times 1}$
(`\eqref{eq:matrix}`). -/
def sysD : Matrix (Fin 1) (Fin 1) ℝ := 0

/-- Regularity Condition quadratic constraint multiplier $\mathbf{M} \in \mathbb{R}^{2 \times 2}$
(`\label{lem:quad_constraint}`). -/
def qcMult (μ lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -lam
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => -μ

theorem isSymm_qcMult (μ lam : ℝ) : (qcMult μ lam).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Relaxed LTI state transition matrix $\mathbf{\hat{A}} \in \mathbb{R}^{3 \times 3}$
(`\eqref{eq:relaxed_matrices}`). -/
noncomputable def relaxedA (α β γ δ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 + β + ((α + γ) * δ) / γ
    | 0, 1 => -(β + δ)
    | 0, 2 => -1
    | 1, 0 => 1
    | 2, _ => 0
    | 1, 1 | 1, 2 => 0

/-- Relaxed LTI input matrix $\mathbf{\hat{B}} \in \mathbb{R}^{3 \times 1}$
(`\eqref{eq:relaxed_matrices}`). -/
noncomputable def relaxedB (α γ : ℝ) : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦
    match i with
    | 0 => (α + γ) / γ
    | 1 => 0
    | 2 => 1

/-- Relaxed LTI output matrix $\mathbf{\hat{C}} = [1, 0, 0] \in \mathbb{R}^{1 \times 3}$
(`\eqref{eq:relaxed_matrices}`). -/
def relaxedC : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of fun _ j ↦
    match j with
    | 0 => 1
    | 1 | 2 => 0

/-- Relaxed LTI feedthrough matrix $\mathbf{\hat{D}} = \mathbf{0} \in \mathbb{R}^{1 \times 1}$
(`\eqref{eq:relaxed_matrices}`). -/
def relaxedD : Matrix (Fin 1) (Fin 1) ℝ := 0

/-- Upper-left scalar entry $r_1 = -(\gamma^2\lambda + 2\gamma\delta + \mu\delta^2)$ of
$\mathbf{\hat{M}}$ (`\label{lem:relaxed_qc}`). -/
def relaxedR1 (μ lam γ δ : ℝ) : ℝ :=
  -(γ ^ 2 * lam + 2 * γ * δ + μ * δ ^ 2)

/-- Off-diagonal scalar entry $r_2 = -(\gamma + \mu\delta)$ of $\mathbf{\hat{M}}$
(`\label{lem:relaxed_qc}`). -/
def relaxedR2 (μ γ δ : ℝ) : ℝ :=
  -(γ + μ * δ)

/-- Modified quadratic constraint multiplier $\mathbf{\hat{M}} \in \mathbb{R}^{2 \times 2}$
(`\label{lem:relaxed_qc}`). -/
def relaxedQCMult (μ lam γ δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => relaxedR1 μ lam γ δ
    | 0, 1 => relaxedR2 μ γ δ
    | 1, 0 => relaxedR2 μ γ δ
    | 1, 1 => -μ

theorem isSymm_relaxedQCMult (μ lam γ δ : ℝ) : (relaxedQCMult μ lam γ δ).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Relaxed feedback signal $\boldsymbol{v}(\boldsymbol{y}) =
-\gamma\nabla f(\boldsymbol{y}) - \delta\boldsymbol{y}$. -/
noncomputable def relaxedFeedback {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ δ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (-γ) • gradient f y - δ • y

/-- Trajectory of the relaxed third-order nonlinear feedback system
$G(\mathbf{\hat{A}}, \mathbf{\hat{B}}, \mathbf{\hat{C}}, \mathbf{\hat{D}})$ with feedback
$\boldsymbol{v}_k = -\gamma\nabla f(\boldsymbol{y}_k) - \delta\boldsymbol{y}_k$. -/
noncomputable def relaxedTraj {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (α β γ δ : ℝ)
    (x0 xm1 : EuclideanSpace ℝ (Fin d)) :
    ℕ → Fin 3 → EuclideanSpace ℝ (Fin d)
  | 0 => ![x0, xm1, relaxedFeedback f γ δ xm1]
  | k + 1 =>
    let phi := relaxedTraj f α β γ δ x0 xm1 k
    let vk := relaxedFeedback f γ δ (phi 0)
    fun i ↦
      ∑ j : Fin 3, relaxedA α β γ δ i j • phi j + relaxedB α γ i 0 • vk

/-- Exact trajectory equivalence between the unified PID recurrence (`\eqref{eq:unified_sys}` with
$\hat{\beta} = 0$) and the relaxed LTI feedback system (`\eqref{eq:relaxed_matrices}`) for any
$\gamma \neq 0$ and $\delta \in \mathbb{R}$. -/
theorem relaxedTraj_eq_pidTraj {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {α β γ δ : ℝ} (hγ : γ ≠ 0) (x0 xm1 : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    let st := pidTraj f (pidParams α β γ) x0 xm1 k
    relaxedTraj f α β γ δ x0 xm1 k = ![st.1, st.2.1, (-γ) • st.2.2 - δ • st.2.1] := by
  induction k with
  | zero =>
    funext i
    fin_cases i <;> rfl
  | succ k ih =>
    dsimp only
    funext i
    simp only [relaxedTraj, Fin.sum_univ_three, ih, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, relaxedA, relaxedB, Matrix.of_apply, relaxedFeedback, pidTraj]
    fin_cases i
    · dsimp only [Fin.zero_eta, Matrix.cons_val_zero, pidParams, pidQuery]
      have hquery : (1 + (0 : ℝ)) • (pidTraj f { α := α, β := β, βHat := 0, γ := γ } x0 xm1 k).1 -
          (0 : ℝ) • (pidTraj f { α := α, β := β, βHat := 0, γ := γ } x0 xm1 k).2.1 =
          (pidTraj f { α := α, β := β, βHat := 0, γ := γ } x0 xm1 k).1 := by module
      rw [hquery]
      set xk := (pidTraj f { α := α, β := β, βHat := 0, γ := γ } x0 xm1 k).1
      set xkm1 := (pidTraj f { α := α, β := β, βHat := 0, γ := γ } x0 xm1 k).2.1
      set ukm1 := (pidTraj f { α := α, β := β, βHat := 0, γ := γ } x0 xm1 k).2.2
      have h1 : (((α + γ) * δ) / γ) • xk +
          ((α + γ) / γ) • ((-γ) • gradient f xk - δ • xk) =
          (-(α + γ)) • gradient f xk := by
        rw [smul_sub, smul_smul, smul_smul]
        have hc1 : ((α + γ) / γ) * (-γ) = -(α + γ) := by field_simp
        have hc2 : ((α + γ) / γ) * δ = ((α + γ) * δ) / γ := by ring
        rw [hc1, hc2]
        module
      calc (1 + β + ((α + γ) * δ) / γ) • xk + -(β + δ) • xkm1 +
            (-1 : ℝ) • ((-γ) • ukm1 - δ • xkm1) +
            ((α + γ) / γ) • ((-γ) • gradient f xk - δ • xk)
          = (1 + β) • xk - β • xkm1 + γ • ukm1 +
              ((((α + γ) * δ) / γ) • xk +
                ((α + γ) / γ) • ((-γ) • gradient f xk - δ • xk)) := by module
        _ = (1 + β) • xk - β • xkm1 + γ • ukm1 + (-(α + γ)) • gradient f xk := by rw [h1]
        _ = (1 + β) • xk - β • xkm1 - (α + γ) • gradient f xk + γ • ukm1 := by module
    · dsimp only [Fin.mk_one, Matrix.cons_val_one, pidParams, pidQuery]
      simp only [Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_zero, one_smul, zero_smul,
        add_zero]
    · dsimp only [Fin.reduceFinMk, Matrix.cons_val_two, pidParams, pidQuery]
      simp only [Matrix.head_cons, Matrix.tail_cons, zero_add, add_zero, one_smul, zero_smul,
        sub_zero]

end StateSpaceMatrices

end Papers.arxiv_2606_07340
