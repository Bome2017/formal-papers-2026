module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Bhan, Michael W. Mahoney, Sen Na, "An
   Adaptive, Parallel, and Inexact Newton Method for Large-scale Nonlinear Optimal Control",
   arXiv:2609.33206, https://arxiv.org/abs/2609.33206. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.MeritFunction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2609_33206.Decomposition

import Mathlib.Topology.Compactness.Compact

/-!
# Regularity Assumptions and Algorithm 1 Semantics for AOTD

Formalizes Sections 3.3--3.5, 4.1, and 5 of Luke Bhan, Michael W. Mahoney, and Sen Na, *An
Adaptive, Parallel, and Inexact Newton Method for Large-scale Nonlinear Optimal Control*
(`arXiv:2609.33206`):

1. **Conditioning and regularization constants**: $\Psi^\tau$, $\Upsilon^\tau$,
   $\epsilon_{\max}^\tau$ (equations \eqref{eq:globalResidualBound}--\eqref{eq:globalEpsilonMin}),
   and $\bar{\mu}(\gamma_C, t_C, \Upsilon_{\mathrm{Upper}})$ (Lemma 1).
2. **Acceptance tests and adaptive update laws**: local residual condition
   \eqref{eq:local-residual-cond}, global accuracy condition \eqref{eq:globalResidualBound},
   local tolerance and overlap updates \eqref{eq:subproblem-error-update}--%
   \eqref{eq:subproblem-overlap-update}, global descent condition
   \eqref{eq:descent-direction-condition}, global penalty and tolerance updates
   \eqref{eq:adaptive-parameter-update}--\eqref{eq:adaptive-epsilon-update}, and Armijo
   backtracking \eqref{eq:line-search-cond}--\eqref{eq:iterate-update}.
3. **Algorithm 1 execution semantics**: finite traces of the inner accuracy loop, outer
   descent loop, and full primal--dual outer iteration sequence.
4. **Standing assumptions**: Assumptions 1--6 (uniform reduced-Hessian lower bound, uniform
   controllability via $\Xi_{k,t}$, uniform boundedness, compactness and $C^3$ regularity,
   vanishing Hessian modification error, and local Lipschitz continuity).

## Main declarations

- `psiConst`, `upsilonConst`, `epsMax`, `muBar`
- `localResidualCond`, `globalAccuracyCond`, `globalDescentCond`, `armijoCond`
- `updateLocalTol`, `updateLocalOverlap`, `capGlobalTol`, `armijoStepSize`
- `AOTDTuning`, `AccuracyLoopTrace`, `DescentLoopTrace`, `AOTDExecution`
- `stateTrans`, `controllabilityMatrix`, `ReducedHessianLowerBound`
- `UniformReducedHessian`, `UniformControllability`, `UniformBoundedness`,
  `CompactDomain`, `CompactnessRegularity`, `ModifiedHessianVanishes`,
  `LocalLipschitzRegularity`
-/

public section

open scoped InnerProductSpace Matrix.Norms.L2Operator BigOperators
open Filter Topology

namespace Papers.arxiv_2609_33206

/-! ### 1. Conditioning Constants and Regularization Threshold -/

section Constants

variable {N n_x n_u : ℕ}

/-- Global conditioning factor
$\Psi^\tau = \frac{20 \max(\|\hat{H}^\tau\|^2, 1)}{\min\{\gamma_{\mathrm{RH}}, 1\}
\min\{(\sigma_{\min}^\tau)^2, 1\}}$ from \eqref{eq:globalResidualBound}. -/
noncomputable def psiConst [NeZero n_x]
    (Hhat : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ) (γ_RH : ℝ) : ℝ :=
  20 * max (‖Hhat‖ ^ 2) 1 / (min γ_RH 1 * min (G.minRowSingularValue ^ 2) 1)

theorem psiConst_def [NeZero n_x]
    (Hhat : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ) (γ_RH : ℝ) :
    psiConst Hhat G γ_RH =
      20 * max (‖Hhat‖ ^ 2) 1 / (min γ_RH 1 * min (G.minRowSingularValue ^ 2) 1) := by
  rfl

/-- Matrix norm envelope $\Upsilon^\tau = \max\{\|G^\tau\|, \|\hat{H}^\tau\|, 1\}$ from
\eqref{eq:globalEpsilonMin}. -/
noncomputable def upsilonConst
    (Hhat : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ) : ℝ :=
  max ‖G‖ (max ‖Hhat‖ 1)

theorem upsilonConst_def
    (Hhat : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ) :
    upsilonConst Hhat G = max ‖G‖ (max ‖Hhat‖ 1) := by
  rfl

/-- Adaptive upper cap $\epsilon_{\max}^\tau$ on the global accuracy tolerance from
\eqref{eq:globalEpsilonMin}. -/
noncomputable def epsMax [NeZero n_x]
    (Hhat : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ)
    (γ_RH β η₁ η₂ : ℝ) : ℝ :=
  (1 / 2 - β) * η₂ / ((1 + η₁ + η₂) * (psiConst Hhat G γ_RH * upsilonConst Hhat G) ^ 2)

theorem epsMax_def [NeZero n_x]
    (Hhat : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ)
    (γ_RH β η₁ η₂ : ℝ) :
    epsMax Hhat G γ_RH β η₁ η₂ =
      (1 / 2 - β) * η₂ /
        ((1 + η₁ + η₂) * (psiConst Hhat G γ_RH * upsilonConst Hhat G) ^ 2) := by
  rfl

/-- Sufficient terminal regularization threshold
$\bar{\mu}(\gamma_C, t_C, \Upsilon_{\mathrm{Upper}}) =
32 \Upsilon_{\mathrm{Upper}}^{4 t_C + 1} / \gamma_C$ from Lemma 1. -/
noncomputable def muBar (γ_C : ℝ) (t_C : ℕ) (Υ_U : ℝ) : ℝ :=
  32 * Υ_U ^ (4 * t_C + 1) / γ_C

theorem muBar_def (γ_C : ℝ) (t_C : ℕ) (Υ_U : ℝ) :
    muBar γ_C t_C Υ_U = 32 * Υ_U ^ (4 * t_C + 1) / γ_C := by
  rfl

theorem muBar_pos {γ_C Υ_U : ℝ} (hγ : 0 < γ_C) (hΥ : 0 < Υ_U) (t_C : ℕ) :
    0 < muBar γ_C t_C Υ_U := by
  rw [muBar_def]
  positivity

theorem one_le_upsilonConst
    (Hhat : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ) :
    1 ≤ upsilonConst Hhat G :=
  le_trans (le_max_right _ _) (le_max_right _ _)

theorem norm_G_le_upsilonConst
    (Hhat : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ) :
    ‖G‖ ≤ upsilonConst Hhat G :=
  le_max_left _ _

theorem norm_Hhat_le_upsilonConst
    (Hhat : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ) :
    ‖Hhat‖ ≤ upsilonConst Hhat G :=
  le_trans (le_max_left _ _) (le_max_right _ _)

theorem twenty_le_psiConst [NeZero n_x]
    (Hhat : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ) {γ_RH : ℝ}
    (hγ : 0 < γ_RH) (hσ : 0 < G.minRowSingularValue) :
    20 ≤ psiConst Hhat G γ_RH := by
  rw [psiConst_def]
  have hden_pos : 0 < min γ_RH 1 * min (G.minRowSingularValue ^ 2) 1 := by
    have h1 : 0 < min γ_RH 1 := lt_min hγ one_pos
    have h2 : 0 < min (G.minRowSingularValue ^ 2) 1 := lt_min (sq_pos_of_pos hσ) one_pos
    exact mul_pos h1 h2
  have hden_le : min γ_RH 1 * min (G.minRowSingularValue ^ 2) 1 ≤ 1 := by
    have h1 : min γ_RH 1 ≤ 1 := min_le_right _ _
    have h2 : min (G.minRowSingularValue ^ 2) 1 ≤ 1 := min_le_right _ _
    have h1' : 0 ≤ min γ_RH 1 := le_of_lt (lt_min hγ one_pos)
    nlinarith
  have hnum_ge : 20 ≤ 20 * max (‖Hhat‖ ^ 2) 1 := by
    nlinarith [le_max_right (‖Hhat‖ ^ 2) (1 : ℝ)]
  rw [le_div_iff₀ hden_pos]
  nlinarith

theorem epsMax_pos [NeZero n_x]
    (Hhat : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ)
    {γ_RH β η₁ η₂ : ℝ} (hγ : 0 < γ_RH) (hσ : 0 < G.minRowSingularValue)
    (hβ : β < 1 / 2) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    0 < epsMax Hhat G γ_RH β η₁ η₂ := by
  rw [epsMax_def]
  have hpsi : 0 < psiConst Hhat G γ_RH :=
    lt_of_lt_of_le (by norm_num) (twenty_le_psiConst Hhat G hγ hσ)
  have hups : 0 < upsilonConst Hhat G := lt_of_lt_of_le zero_lt_one (one_le_upsilonConst Hhat G)
  have hnum : 0 < (1 / 2 - β) * η₂ := mul_pos (by linarith) hη₂
  have hden : 0 < (1 + η₁ + η₂) * (psiConst Hhat G γ_RH * upsilonConst Hhat G) ^ 2 := by
    positivity
  exact div_pos hnum hden

theorem epsMax_lt_one [NeZero n_x]
    (Hhat : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ)
    {γ_RH β η₁ η₂ : ℝ} (hγ : 0 < γ_RH) (hσ : 0 < G.minRowSingularValue)
    (hβ0 : 0 < β) (hβ1 : β < 1 / 2) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    epsMax Hhat G γ_RH β η₁ η₂ < 1 := by
  rw [epsMax_def]
  have hpsi : 20 ≤ psiConst Hhat G γ_RH := twenty_le_psiConst Hhat G hγ hσ
  have hups : 1 ≤ upsilonConst Hhat G := one_le_upsilonConst Hhat G
  have hprod : 20 ≤ psiConst Hhat G γ_RH * upsilonConst Hhat G := by nlinarith
  have hsq : 400 ≤ (psiConst Hhat G γ_RH * upsilonConst Hhat G) ^ 2 := by nlinarith
  have hden_pos : 0 < (1 + η₁ + η₂) * (psiConst Hhat G γ_RH * upsilonConst Hhat G) ^ 2 := by
    positivity
  rw [div_lt_one hden_pos]
  nlinarith

end Constants

/-! ### 2. Acceptance Conditions and Adaptive Update Rules -/

section AcceptanceAndUpdates

variable {N M n_x n_u : ℕ}

/-- Local KKT residual accuracy condition \eqref{eq:local-residual-cond}:
$\|\tilde{\bm{r}}_i(\Delta\tilde{\bm{\omega}}_i, \Delta\tilde{\bm{\zeta}}_i)\| \le
\epsilon_i^\tau \|\nabla\mathcal{L}_{\mathrm{QP}}^{(i),\tau}\|$. -/
def localResidualCond (ocp : NonlinearOCP N n_x n_u) (P : HorizonPartition N M)
    (i : Fin M) (b : ℕ) (μ : ℝ) (B : StageHessianBlocks N n_x n_u)
    (w : EuclideanSpace ℝ (KKTIdx N n_x n_u))
    (d : EuclideanSpace ℝ (KKTIdx (P.windowLen i b) n_x n_u)) (ε_i : ℝ) : Prop :=
  ‖localResidual ocp P i b μ B w d‖ ≤ ε_i * ‖localQPRhs P i b (ocp.gradL w)‖

theorem localResidualCond_iff (ocp : NonlinearOCP N n_x n_u) (P : HorizonPartition N M)
    (i : Fin M) (b : ℕ) (μ : ℝ) (B : StageHessianBlocks N n_x n_u)
    (w : EuclideanSpace ℝ (KKTIdx N n_x n_u))
    (d : EuclideanSpace ℝ (KKTIdx (P.windowLen i b) n_x n_u)) (ε_i : ℝ) :
    localResidualCond ocp P i b μ B w d ε_i ↔
      ‖localResidual ocp P i b μ B w d‖ ≤ ε_i * ‖localQPRhs P i b (ocp.gradL w)‖ :=
  Iff.rfl

/-- Global concatenation accuracy condition \eqref{eq:globalResidualBound}:
$\|\bm{r}(\Delta\tilde{\bm{z}}, \Delta\tilde{\bm{\lambda}})\| \le
\frac{\epsilon^\tau \|\nabla\mathcal{L}^\tau\|}{\|\Gamma^\tau\|\Psi^\tau}$. -/
def globalAccuracyCond [NeZero n_x]
    (Hhat : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ)
    (γ_RH ε : ℝ) (gL d : EuclideanSpace ℝ (KKTIdx N n_x n_u)) : Prop :=
  ‖globalResidual Hhat G gL d‖ ≤ ε * ‖gL‖ / (‖globalKKT Hhat G‖ * psiConst Hhat G γ_RH)

theorem globalAccuracyCond_iff [NeZero n_x]
    (Hhat : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ)
    (γ_RH ε : ℝ) (gL d : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    globalAccuracyCond Hhat G γ_RH ε gL d ↔
      ‖globalResidual Hhat G gL d‖ ≤ ε * ‖gL‖ / (‖globalKKT Hhat G‖ * psiConst Hhat G γ_RH) :=
  Iff.rfl

/-- Global descent direction condition \eqref{eq:descent-direction-condition}:
$\langle \nabla\mathcal{L}_{\bm{\eta}^\tau}^\tau, (\Delta\tilde{\bm{z}}; \Delta\tilde{\bm{\lambda}})
\rangle \le -\frac{\eta_2^\tau}{2} \|\nabla\mathcal{L}^\tau\|^2$. -/
def globalDescentCond (ocp : NonlinearOCP N n_x n_u) (η₁ η₂ : ℝ)
    (w d : EuclideanSpace ℝ (KKTIdx N n_x n_u)) : Prop :=
  ⟪ocp.gradAugL η₁ η₂ w, d⟫_ℝ ≤ -(η₂ / 2) * ‖ocp.gradL w‖ ^ 2

theorem globalDescentCond_iff (ocp : NonlinearOCP N n_x n_u) (η₁ η₂ : ℝ)
    (w d : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    globalDescentCond ocp η₁ η₂ w d ↔
      ⟪ocp.gradAugL η₁ η₂ w, d⟫_ℝ ≤ -(η₂ / 2) * ‖ocp.gradL w‖ ^ 2 :=
  Iff.rfl

/-- Armijo backtracking line-search condition \eqref{eq:line-search-cond}:
$\mathcal{L}_{\bm{\eta}}(w + \alpha d) \le \mathcal{L}_{\bm{\eta}}(w) +
\alpha \beta \langle \nabla\mathcal{L}_{\bm{\eta}}(w), d \rangle$. -/
def armijoCond (ocp : NonlinearOCP N n_x n_u) (η₁ η₂ β : ℝ)
    (w d : EuclideanSpace ℝ (KKTIdx N n_x n_u)) (α : ℝ) : Prop :=
  ocp.augLagrangian η₁ η₂ (w + α • d) ≤
    ocp.augLagrangian η₁ η₂ w + α * β * ⟪ocp.gradAugL η₁ η₂ w, d⟫_ℝ

theorem armijoCond_iff (ocp : NonlinearOCP N n_x n_u) (η₁ η₂ β : ℝ)
    (w d : EuclideanSpace ℝ (KKTIdx N n_x n_u)) (α : ℝ) :
    armijoCond ocp η₁ η₂ β w d α ↔
      ocp.augLagrangian η₁ η₂ (w + α • d) ≤
        ocp.augLagrangian η₁ η₂ w + α * β * ⟪ocp.gradAugL η₁ η₂ w, d⟫_ℝ :=
  Iff.rfl

/-- Residual-driven local tolerance update \eqref{eq:subproblem-error-update}:
$\epsilon_i \gets \epsilon_i \exp(-\varrho_\epsilon (\|\bm{r}_i\| / \|\bm{r}\| + 1/\sqrt{M}))$. -/
noncomputable def updateLocalTol (P : HorizonPartition N M) (ϱ_ε : ℝ) (i : Fin M)
    (r : EuclideanSpace ℝ (KKTIdx N n_x n_u)) (ε_i : ℝ) : ℝ :=
  ε_i * Real.exp (-ϱ_ε * (‖restrictCoreResidual P i r‖ / ‖r‖ + 1 / Real.sqrt M))

theorem updateLocalTol_def (P : HorizonPartition N M) (ϱ_ε : ℝ) (i : Fin M)
    (r : EuclideanSpace ℝ (KKTIdx N n_x n_u)) (ε_i : ℝ) :
    updateLocalTol P ϱ_ε i r ε_i =
      ε_i * Real.exp (-ϱ_ε * (‖restrictCoreResidual P i r‖ / ‖r‖ + 1 / Real.sqrt M)) := by
  rfl

/-- Residual-driven local overlap update \eqref{eq:subproblem-overlap-update}:
$b_i \gets b_i + \max\{1, \lceil \varrho_b \|\bm{r}_i\| / \|\bm{r}\| \rceil\}$. -/
noncomputable def updateLocalOverlap (P : HorizonPartition N M) (ϱ_b : ℝ) (i : Fin M)
    (r : EuclideanSpace ℝ (KKTIdx N n_x n_u)) (b_i : ℕ) : ℕ :=
  b_i + max 1 (Nat.ceil (ϱ_b * (‖restrictCoreResidual P i r‖ / ‖r‖)))

theorem updateLocalOverlap_def (P : HorizonPartition N M) (ϱ_b : ℝ) (i : Fin M)
    (r : EuclideanSpace ℝ (KKTIdx N n_x n_u)) (b_i : ℕ) :
    updateLocalOverlap P ϱ_b i r b_i =
      b_i + max 1 (Nat.ceil (ϱ_b * (‖restrictCoreResidual P i r‖ / ‖r‖))) := by
  rfl

/-- Global accuracy cap enforcement from lines 8--9 of Algorithm 1:
if $\epsilon > \epsilon_{\max}$, reduce to $\epsilon_{\max} / \nu$. -/
noncomputable def capGlobalTol (ε ε_max ν : ℝ) : ℝ :=
  if ε_max < ε then ε_max / ν else ε

theorem capGlobalTol_def (ε ε_max ν : ℝ) :
    capGlobalTol ε ε_max ν = if ε_max < ε then ε_max / ν else ε := by
  rfl

/-- Backtracking Armijo step size $\alpha = \delta^\ell \in (0, 1]$ from Section 3.4.4,
computed using `Optimization.backtrackArmijoExp`. -/
noncomputable def armijoStepSize (ocp : NonlinearOCP N n_x n_u) (η₁ η₂ β δ : ℝ)
    (w d : EuclideanSpace ℝ (KKTIdx N n_x n_u)) : ℝ :=
  δ ^ Optimization.backtrackArmijoExp
    (fun α ↦ ocp.augLagrangian η₁ η₂ (w + α • d)) δ β ⟪ocp.gradAugL η₁ η₂ w, d⟫_ℝ

theorem armijoStepSize_def (ocp : NonlinearOCP N n_x n_u) (η₁ η₂ β δ : ℝ)
    (w d : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    armijoStepSize ocp η₁ η₂ β δ w d =
      δ ^ Optimization.backtrackArmijoExp
        (fun α ↦ ocp.augLagrangian η₁ η₂ (w + α • d)) δ β ⟪ocp.gradAugL η₁ η₂ w, d⟫_ℝ := by
  rfl

theorem updateLocalTol_le (P : HorizonPartition N M) {ϱ_ε ε_i : ℝ}
    (hϱ : 0 < ϱ_ε) (hε : 0 ≤ ε_i) (i : Fin M) (r : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    updateLocalTol P ϱ_ε i r ε_i ≤ Real.exp (-ϱ_ε / Real.sqrt M) * ε_i := by
  rw [updateLocalTol, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hε
  apply Real.exp_le_exp.mpr
  have hratio : 0 ≤ ‖restrictCoreResidual P i r‖ / ‖r‖ :=
    div_nonneg (norm_nonneg _) (norm_nonneg _)
  have h1 : -ϱ_ε * (‖restrictCoreResidual P i r‖ / ‖r‖ + 1 / Real.sqrt M) =
      -ϱ_ε * (‖restrictCoreResidual P i r‖ / ‖r‖) + -ϱ_ε / Real.sqrt M := by ring
  rw [h1]
  nlinarith

theorem updateLocalTol_pos (P : HorizonPartition N M) (ϱ_ε : ℝ) {ε_i : ℝ}
    (hε : 0 < ε_i) (i : Fin M) (r : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    0 < updateLocalTol P ϱ_ε i r ε_i :=
  mul_pos hε (Real.exp_pos _)

theorem updateLocalTol_le_self (P : HorizonPartition N M) {ϱ_ε ε_i : ℝ}
    (hϱ : 0 < ϱ_ε) (hε : 0 ≤ ε_i) (i : Fin M) (r : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    updateLocalTol P ϱ_ε i r ε_i ≤ ε_i := by
  have h1 := updateLocalTol_le P hϱ hε i r
  have hexp : Real.exp (-ϱ_ε / Real.sqrt M) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
  nlinarith

theorem updateLocalOverlap_ge_succ (P : HorizonPartition N M) (ϱ_b : ℝ) (i : Fin M)
    (r : EuclideanSpace ℝ (KKTIdx N n_x n_u)) (b_i : ℕ) :
    b_i + 1 ≤ updateLocalOverlap P ϱ_b i r b_i := by
  rw [updateLocalOverlap]
  exact Nat.add_le_add_left (le_max_left 1 _) b_i

theorem capGlobalTol_le (ε ε_max ν : ℝ) (hε_max : 0 ≤ ε_max) (hν : 1 < ν) :
    capGlobalTol ε ε_max ν ≤ ε_max := by
  rw [capGlobalTol]
  split_ifs with h
  · exact div_le_self hε_max (le_of_lt hν)
  · exact not_lt.mp h

theorem capGlobalTol_le_self (ε ε_max ν : ℝ) (hε_max : 0 ≤ ε_max) (hν : 1 < ν) :
    capGlobalTol ε ε_max ν ≤ ε := by
  rw [capGlobalTol]
  split_ifs with h
  · exact le_trans (div_le_self hε_max (le_of_lt hν)) (le_of_lt h)
  · exact le_rfl

theorem capGlobalTol_pos {ε ε_max ν : ℝ} (hε : 0 < ε) (hε_max : 0 < ε_max) (hν : 1 < ν) :
    0 < capGlobalTol ε ε_max ν := by
  rw [capGlobalTol]
  split_ifs
  · exact div_pos hε_max (lt_trans zero_lt_one hν)
  · exact hε

end AcceptanceAndUpdates

/-! ### 3. Algorithm 1 Tuning Constants and Execution Traces -/

section AlgorithmTraces

/-- Fixed user-chosen algorithmic constants of Algorithm 1:
Armijo slope $\beta \in (0, 1/2)$, backtracking factor $\delta \in (0, 1)$, adaptation gains
$\varrho_b, \varrho_\epsilon > 0$, penalty growth factor $\nu > 1$, and terminal regularization
weight $\mu > 0$. -/
@[ext]
structure AOTDTuning where
  /-- Armijo slope parameter $\beta \in (0, 1/2)$. -/
  β : ℝ
  /-- Backtracking contraction factor $\delta \in (0, 1)$. -/
  δ : ℝ
  /-- Overlap adaptation gain $\varrho_b > 0$. -/
  ϱ_b : ℝ
  /-- Local tolerance adaptation gain $\varrho_\epsilon > 0$. -/
  ϱ_ε : ℝ
  /-- Penalty update factor $\nu > 1$. -/
  ν : ℝ
  /-- Terminal regularization weight $\mu > 0$. -/
  μ : ℝ
  /-- Positivity of $\beta$. -/
  β_pos : 0 < β
  /-- Upper bound $\beta < 1/2$. -/
  β_lt_half : β < 1 / 2
  /-- Positivity of $\delta$. -/
  δ_pos : 0 < δ
  /-- Contraction $\delta < 1$. -/
  δ_lt_one : δ < 1
  /-- Positivity of $\varrho_b$. -/
  ϱ_b_pos : 0 < ϱ_b
  /-- Positivity of $\varrho_\epsilon$. -/
  ϱ_ε_pos : 0 < ϱ_ε
  /-- Factor $\nu > 1$. -/
  one_lt_ν : 1 < ν
  /-- Positivity of $\mu$. -/
  μ_pos : 0 < μ

/-- Finite trace of the inner accuracy `while` loop (Algorithm 1, lines 12--21) for a fixed outer
iterate $w$, modified Hessian $B$, and frozen global tolerance $\epsilon$. Runs `numFails + 1`
local-solve passes (`k = 0, ..., numFails`), updating $(\epsilon_i, b_i)$ via
\eqref{eq:subproblem-error-update}--\eqref{eq:subproblem-overlap-update} on every failing pass
`k < numFails` and satisfying \eqref{eq:globalResidualBound} at `k = numFails`. -/
structure AccuracyLoopTrace {N M n_x n_u : ℕ} [NeZero n_x]
    (ocp : NonlinearOCP N n_x n_u) (P : HorizonPartition N M) (hM : 0 < M)
    (T : AOTDTuning) (γ_RH : ℝ) (B : StageHessianBlocks N n_x n_u)
    (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) (ε : ℝ)
    (εLocIn : Fin M → ℝ) (bLocIn : Fin M → ℕ) where
  /-- Number of failing accuracy passes before exit. -/
  numFails : ℕ
  /-- Local tolerances on pass `k`. -/
  εLoc : Fin (numFails + 1) → Fin M → ℝ
  /-- Local nominal overlaps on pass `k`. -/
  bLoc : Fin (numFails + 1) → Fin M → ℕ
  /-- Approximate local primal--dual directions solved on pass `k`. -/
  dLoc : ∀ (k : Fin (numFails + 1)) (i : Fin M),
    EuclideanSpace ℝ (KKTIdx (P.windowLen i (bLoc k i)) n_x n_u)
  /-- Entry tolerances. -/
  εLoc_zero : εLoc 0 = εLocIn
  /-- Entry overlaps. -/
  bLoc_zero : bLoc 0 = bLocIn
  /-- Every local solve satisfies \eqref{eq:local-residual-cond}. -/
  local_res : ∀ (k : Fin (numFails + 1)) (i : Fin M),
    localResidualCond ocp P i (bLoc k i) T.μ B w (dLoc k i) (εLoc k i)
  /-- Global accuracy fails on every pass before termination. -/
  fail_before : ∀ (k : Fin numFails),
    ¬ globalAccuracyCond (blockDiagHessian B) (ocp.constraintJac (kktPrimal w)) γ_RH ε
        (ocp.gradL w) (composeDirections P hM (bLoc k.castSucc) (dLoc k.castSucc))
  /-- Tolerance update \eqref{eq:subproblem-error-update} on failing passes. -/
  εLoc_step : ∀ (k : Fin numFails) (i : Fin M),
    εLoc k.succ i = updateLocalTol P T.ϱ_ε i
      (globalResidual (blockDiagHessian B) (ocp.constraintJac (kktPrimal w)) (ocp.gradL w)
        (composeDirections P hM (bLoc k.castSucc) (dLoc k.castSucc)))
      (εLoc k.castSucc i)
  /-- Overlap update \eqref{eq:subproblem-overlap-update} on failing passes. -/
  bLoc_step : ∀ (k : Fin numFails) (i : Fin M),
    bLoc k.succ i = updateLocalOverlap P T.ϱ_b i
      (globalResidual (blockDiagHessian B) (ocp.constraintJac (kktPrimal w)) (ocp.gradL w)
        (composeDirections P hM (bLoc k.castSucc) (dLoc k.castSucc)))
      (bLoc k.castSucc i)
  /-- Global accuracy \eqref{eq:globalResidualBound} holds at termination. -/
  pass_last :
    globalAccuracyCond (blockDiagHessian B) (ocp.constraintJac (kktPrimal w)) γ_RH ε
      (ocp.gradL w)
      (composeDirections P hM (bLoc (Fin.last numFails)) (dLoc (Fin.last numFails)))

/-- Accepted composed direction at the exit of an `AccuracyLoopTrace`. -/
noncomputable def AccuracyLoopTrace.outDir {N M n_x n_u : ℕ} [NeZero n_x]
    {ocp : NonlinearOCP N n_x n_u} {P : HorizonPartition N M} {hM : 0 < M}
    {T : AOTDTuning} {γ_RH : ℝ} {B : StageHessianBlocks N n_x n_u}
    {w : EuclideanSpace ℝ (KKTIdx N n_x n_u)} {ε : ℝ}
    {εLocIn : Fin M → ℝ} {bLocIn : Fin M → ℕ}
    (tr : AccuracyLoopTrace ocp P hM T γ_RH B w ε εLocIn bLocIn) :
    EuclideanSpace ℝ (KKTIdx N n_x n_u) :=
  composeDirections P hM (tr.bLoc (Fin.last tr.numFails)) (tr.dLoc (Fin.last tr.numFails))

theorem AccuracyLoopTrace.outDir_def {N M n_x n_u : ℕ} [NeZero n_x]
    {ocp : NonlinearOCP N n_x n_u} {P : HorizonPartition N M} {hM : 0 < M}
    {T : AOTDTuning} {γ_RH : ℝ} {B : StageHessianBlocks N n_x n_u}
    {w : EuclideanSpace ℝ (KKTIdx N n_x n_u)} {ε : ℝ}
    {εLocIn : Fin M → ℝ} {bLocIn : Fin M → ℕ}
    (tr : AccuracyLoopTrace ocp P hM T γ_RH B w ε εLocIn bLocIn) :
    tr.outDir =
      composeDirections P hM (tr.bLoc (Fin.last tr.numFails)) (tr.dLoc (Fin.last tr.numFails)) := by
  rfl

/-- Finite trace of the outer descent `while` loop (Algorithm 1, lines 11--25) for a fixed outer
iterate $w$ and modified Hessian $B$. Runs `numDescentFails + 1` accuracy-loop segments, updating
$(\eta_1, \eta_2, \epsilon)$ via \eqref{eq:adaptive-parameter-update}--%
\eqref{eq:adaptive-epsilon-update} whenever \eqref{eq:descent-direction-condition} fails. -/
structure DescentLoopTrace {N M n_x n_u : ℕ} [NeZero n_x]
    (ocp : NonlinearOCP N n_x n_u) (P : HorizonPartition N M) (hM : 0 < M)
    (T : AOTDTuning) (γ_RH : ℝ) (B : StageHessianBlocks N n_x n_u)
    (w : EuclideanSpace ℝ (KKTIdx N n_x n_u))
    (η₁In η₂In εIn : ℝ) (εLocIn : Fin M → ℝ) (bLocIn : Fin M → ℕ) where
  /-- Number of descent-failure updates before accepting the direction. -/
  numDescentFails : ℕ
  /-- Penalty $\eta_1$ on outer pass `j`. -/
  η₁ : Fin (numDescentFails + 1) → ℝ
  /-- Penalty $\eta_2$ on outer pass `j`. -/
  η₂ : Fin (numDescentFails + 1) → ℝ
  /-- Global tolerance $\epsilon$ on outer pass `j`. -/
  ε : Fin (numDescentFails + 1) → ℝ
  /-- Local tolerances entering outer pass `j`. -/
  εLocStart : Fin (numDescentFails + 1) → Fin M → ℝ
  /-- Local overlaps entering outer pass `j`. -/
  bLocStart : Fin (numDescentFails + 1) → Fin M → ℕ
  /-- Inner accuracy loop trace on outer pass `j`. -/
  inner : ∀ j : Fin (numDescentFails + 1),
    AccuracyLoopTrace ocp P hM T γ_RH B w (ε j) (εLocStart j) (bLocStart j)
  /-- Entry values. -/
  η₁_zero : η₁ 0 = η₁In
  η₂_zero : η₂ 0 = η₂In
  ε_zero : ε 0 = εIn
  εLocStart_zero : εLocStart 0 = εLocIn
  bLocStart_zero : bLocStart 0 = bLocIn
  /-- Carry local parameters from the exit of pass `j` to the entry of pass `j + 1`. -/
  εLocStart_step : ∀ j : Fin numDescentFails,
    εLocStart j.succ = (inner j.castSucc).εLoc (Fin.last (inner j.castSucc).numFails)
  bLocStart_step : ∀ j : Fin numDescentFails,
    bLocStart j.succ = (inner j.castSucc).bLoc (Fin.last (inner j.castSucc).numFails)
  /-- Descent condition fails before termination. -/
  descent_fail : ∀ j : Fin numDescentFails,
    ¬ globalDescentCond ocp (η₁ j.castSucc) (η₂ j.castSucc) w (inner j.castSucc).outDir
  /-- Global penalty and tolerance updates \eqref{eq:adaptive-parameter-update}--%
  \eqref{eq:adaptive-epsilon-update}. -/
  η₁_step : ∀ j : Fin numDescentFails, η₁ j.succ = η₁ j.castSucc * T.ν ^ 2
  η₂_step : ∀ j : Fin numDescentFails, η₂ j.succ = η₂ j.castSucc / T.ν
  ε_step : ∀ j : Fin numDescentFails,
    ε j.succ = min
      (epsMax (blockDiagHessian B) (ocp.constraintJac (kktPrimal w)) γ_RH T.β
        (η₁ j.succ) (η₂ j.succ))
      (ε j.castSucc / T.ν ^ 4)
  /-- Descent condition holds at termination. -/
  descent_pass :
    globalDescentCond ocp (η₁ (Fin.last numDescentFails)) (η₂ (Fin.last numDescentFails)) w
      (inner (Fin.last numDescentFails)).outDir

/-- Full execution sequence of Algorithm 1: primal--dual iterates
$w^\tau = (z^\tau, \lambda^\tau)$, block-diagonal modified Hessians $B^\tau$, adaptive parameters
$(\eta_1^\tau, \eta_2^\tau, \epsilon^\tau, \{\epsilon_i^\tau, b_i^\tau\}_i)$, accepted directions
$\tilde{s}^\tau = (\Delta\tilde{z}^\tau, \Delta\tilde{\lambda}^\tau)$, and Armijo backtracking step
sizes $\alpha^\tau$. Note that `armijoCond` is NOT assumed here; it is proved in Theorem 1. -/
structure AOTDExecution {N M n_x n_u : ℕ} [NeZero n_x]
    (ocp : NonlinearOCP N n_x n_u) (P : HorizonPartition N M) (hM : 0 < M)
    (T : AOTDTuning) (γ_RH : ℝ) where
  /-- Primal--dual iterates $w^\tau = (z^\tau, \lambda^\tau)$. -/
  w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)
  /-- Block-diagonal modified Hessian blocks $\hat{H}^\tau$. -/
  B : ℕ → StageHessianBlocks N n_x n_u
  /-- Penalty $\eta_1^\tau$ entering iteration $\tau$ (initial value at $\tau = 0$). -/
  η₁In : ℕ → ℝ
  /-- Penalty $\eta_2^\tau$ entering iteration $\tau$. -/
  η₂In : ℕ → ℝ
  /-- Global tolerance $\epsilon^\tau$ entering iteration $\tau$. -/
  εIn : ℕ → ℝ
  /-- Local tolerances $\epsilon_i^\tau$ entering iteration $\tau$. -/
  εLocIn : ℕ → Fin M → ℝ
  /-- Local overlaps $b_i^\tau$ entering iteration $\tau$. -/
  bLocIn : ℕ → Fin M → ℕ
  /-- Positivity of initial global and local parameters and initial overlaps $b_i^0 \ge 1$. -/
  η₁_zero_pos : 0 < η₁In 0
  η₂_zero_pos : 0 < η₂In 0
  ε_zero_pos : 0 < εIn 0
  εLoc_zero_pos : ∀ i, 0 < εLocIn 0 i
  bLoc_zero_pos : ∀ i, 1 ≤ bLocIn 0 i
  /-- Nested accuracy/descent while-loop trace at iteration $\tau$ (entered with capped
  global tolerance `capGlobalTol (εIn τ) (epsMax ...) T.ν`). -/
  loop : ∀ τ : ℕ,
    DescentLoopTrace ocp P hM T γ_RH (B τ) (w τ) (η₁In τ) (η₂In τ)
      (capGlobalTol (εIn τ)
        (epsMax (blockDiagHessian (B τ)) (ocp.constraintJac (kktPrimal (w τ)))
          γ_RH T.β (η₁In τ) (η₂In τ))
        T.ν)
      (εLocIn τ) (bLocIn τ)
  /-- Carry adapted parameters to iteration $\tau + 1$. -/
  η₁_carry : ∀ τ, η₁In (τ + 1) = (loop τ).η₁ (Fin.last (loop τ).numDescentFails)
  η₂_carry : ∀ τ, η₂In (τ + 1) = (loop τ).η₂ (Fin.last (loop τ).numDescentFails)
  ε_carry : ∀ τ, εIn (τ + 1) = (loop τ).ε (Fin.last (loop τ).numDescentFails)
  εLoc_carry : ∀ τ,
    εLocIn (τ + 1) =
      ((loop τ).inner (Fin.last (loop τ).numDescentFails)).εLoc
        (Fin.last ((loop τ).inner (Fin.last (loop τ).numDescentFails)).numFails)
  bLoc_carry : ∀ τ,
    bLocIn (τ + 1) =
      ((loop τ).inner (Fin.last (loop τ).numDescentFails)).bLoc
        (Fin.last ((loop τ).inner (Fin.last (loop τ).numDescentFails)).numFails)
  /-- Iterate update $w^{\tau+1} = w^\tau + \alpha^\tau \tilde{s}^\tau$ with backtracking Armijo
  step size \eqref{eq:line-search-cond}--\eqref{eq:iterate-update}. -/
  w_step : ∀ τ,
    w (τ + 1) = w τ +
      armijoStepSize ocp
        ((loop τ).η₁ (Fin.last (loop τ).numDescentFails))
        ((loop τ).η₂ (Fin.last (loop τ).numDescentFails))
        T.β T.δ (w τ) ((loop τ).inner (Fin.last (loop τ).numDescentFails)).outDir •
        ((loop τ).inner (Fin.last (loop τ).numDescentFails)).outDir

namespace AOTDExecution

variable {N M n_x n_u : ℕ} [NeZero n_x]
variable {ocp : NonlinearOCP N n_x n_u} {P : HorizonPartition N M} {hM : 0 < M}
variable {T : AOTDTuning} {γ_RH : ℝ} (E : AOTDExecution ocp P hM T γ_RH)

/-- Accepted penalty $\eta_1^\tau$ used for line search at iteration $\tau$. -/
def η₁ (τ : ℕ) : ℝ :=
  (E.loop τ).η₁ (Fin.last (E.loop τ).numDescentFails)

/-- Accepted penalty $\eta_2^\tau$ used for line search at iteration $\tau$. -/
def η₂ (τ : ℕ) : ℝ :=
  (E.loop τ).η₂ (Fin.last (E.loop τ).numDescentFails)

/-- Accepted global accuracy tolerance $\epsilon^\tau$ at iteration $\tau$. -/
def ε (τ : ℕ) : ℝ :=
  (E.loop τ).ε (Fin.last (E.loop τ).numDescentFails)

/-- Accepted local tolerances $\epsilon_i^\tau$ at iteration $\tau$. -/
def εLoc (τ : ℕ) : Fin M → ℝ :=
  ((E.loop τ).inner (Fin.last (E.loop τ).numDescentFails)).εLoc
    (Fin.last ((E.loop τ).inner (Fin.last (E.loop τ).numDescentFails)).numFails)

/-- Accepted local nominal overlaps $b_i^\tau$ at iteration $\tau$. -/
def bLoc (τ : ℕ) : Fin M → ℕ :=
  ((E.loop τ).inner (Fin.last (E.loop τ).numDescentFails)).bLoc
    (Fin.last ((E.loop τ).inner (Fin.last (E.loop τ).numDescentFails)).numFails)

/-- Accepted composed primal--dual direction
$(\Delta\tilde{\bm{z}}^\tau, \Delta\tilde{\bm{\lambda}}^\tau)$ at iteration $\tau$. -/
noncomputable def dir (τ : ℕ) : EuclideanSpace ℝ (KKTIdx N n_x n_u) :=
  ((E.loop τ).inner (Fin.last (E.loop τ).numDescentFails)).outDir

/-- Armijo backtracking step size $\alpha^\tau$ at iteration $\tau$. -/
noncomputable def stepSize (τ : ℕ) : ℝ :=
  armijoStepSize ocp (E.η₁ τ) (E.η₂ τ) T.β T.δ (E.w τ) (E.dir τ)

theorem η₁_def (τ : ℕ) : E.η₁ τ = (E.loop τ).η₁ (Fin.last (E.loop τ).numDescentFails) := by
  rfl

theorem η₂_def (τ : ℕ) : E.η₂ τ = (E.loop τ).η₂ (Fin.last (E.loop τ).numDescentFails) := by
  rfl

theorem ε_def (τ : ℕ) : E.ε τ = (E.loop τ).ε (Fin.last (E.loop τ).numDescentFails) := by
  rfl

theorem εLoc_def (τ : ℕ) :
    E.εLoc τ =
      ((E.loop τ).inner (Fin.last (E.loop τ).numDescentFails)).εLoc
        (Fin.last ((E.loop τ).inner (Fin.last (E.loop τ).numDescentFails)).numFails) := by
  rfl

theorem bLoc_def (τ : ℕ) :
    E.bLoc τ =
      ((E.loop τ).inner (Fin.last (E.loop τ).numDescentFails)).bLoc
        (Fin.last ((E.loop τ).inner (Fin.last (E.loop τ).numDescentFails)).numFails) := by
  rfl

theorem dir_def (τ : ℕ) :
    E.dir τ = ((E.loop τ).inner (Fin.last (E.loop τ).numDescentFails)).outDir := by
  rfl

theorem stepSize_def (τ : ℕ) :
    E.stepSize τ = armijoStepSize ocp (E.η₁ τ) (E.η₂ τ) T.β T.δ (E.w τ) (E.dir τ) := by
  rfl

theorem w_succ (τ : ℕ) : E.w (τ + 1) = E.w τ + E.stepSize τ • E.dir τ :=
  E.w_step τ

theorem accuracy_holds (τ : ℕ) :
    globalAccuracyCond (blockDiagHessian (E.B τ)) (ocp.constraintJac (kktPrimal (E.w τ)))
      γ_RH (E.ε τ) (ocp.gradL (E.w τ)) (E.dir τ) :=
  ((E.loop τ).inner (Fin.last (E.loop τ).numDescentFails)).pass_last

theorem descent_holds (τ : ℕ) :
    globalDescentCond ocp (E.η₁ τ) (E.η₂ τ) (E.w τ) (E.dir τ) :=
  (E.loop τ).descent_pass

end AOTDExecution

end AlgorithmTraces

/-! ### 4. Controllability Matrix and Standing Assumptions 1--6 -/

section Assumptions

variable {N n_x n_u : ℕ}

/-- Linearized state transition product
$\Phi(a, a+d) = A_{a+d-1} \cdots A_a \in \mathbb{R}^{n_x \times n_x}$ (with $\Phi(a, a) = I$). -/
def stateTrans {L : ℕ} (A : Fin L → Matrix (Fin n_x) (Fin n_x) ℝ) (a : ℕ) :
    ℕ → Matrix (Fin n_x) (Fin n_x) ℝ
  | 0 => 1
  | d + 1 => (if h : a + d < L then A ⟨a + d, h⟩ else 1) * stateTrans A a d

@[simp]
theorem stateTrans_zero {L : ℕ} (A : Fin L → Matrix (Fin n_x) (Fin n_x) ℝ) (a : ℕ) :
    stateTrans A a 0 = 1 := by
  rfl

theorem stateTrans_succ_of_lt {L : ℕ} (A : Fin L → Matrix (Fin n_x) (Fin n_x) ℝ)
    {a d : ℕ} (h : a + d < L) :
    stateTrans A a (d + 1) = A ⟨a + d, h⟩ * stateTrans A a d := by
  simp [stateTrans, h]

/-- Controllability matrix
$\Xi_{k,t} = [B_{k+t-1},\; A_{k+t-1} B_{k+t-2},\; \dots,\; A_{k+t-1}\cdots A_{k+1} B_k]
\in \mathbb{R}^{n_x \times t n_u}$ from Assumption 2. -/
def controllabilityMatrix {L : ℕ}
    (A : Fin L → Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Fin L → Matrix (Fin n_x) (Fin n_u) ℝ)
    (k t : ℕ) (hkt : k + t ≤ L) :
    Matrix (Fin n_x) (Fin t × Fin n_u) ℝ :=
  Matrix.of fun r (j, c) ↦
    (stateTrans A (k + t - j.val) j.val * B ⟨k + t - 1 - j.val, by omega⟩) r c

@[simp]
theorem controllabilityMatrix_apply {L : ℕ}
    (A : Fin L → Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Fin L → Matrix (Fin n_x) (Fin n_u) ℝ)
    (k t : ℕ) (hkt : k + t ≤ L) (r : Fin n_x) (j : Fin t) (c : Fin n_u) :
    controllabilityMatrix A B k t hkt r (j, c) =
      (stateTrans A (k + t - j.val) j.val * B ⟨k + t - 1 - j.val, by omega⟩) r c := by
  rfl

/-- Reduced-Hessian coercivity $(Z)^T \hat{H} Z \succeq \gamma_{\mathrm{RH}} I$, expressed
basis-independently on $\ker G$. -/
def ReducedHessianLowerBound {L : ℕ}
    (Hhat : Matrix (PrimalIdx L n_x n_u) (PrimalIdx L n_x n_u) ℝ)
    (G : Matrix (DualIdx L n_x) (PrimalIdx L n_x n_u) ℝ) (γ_RH : ℝ) : Prop :=
  ∀ v : EuclideanSpace ℝ (PrimalIdx L n_x n_u),
    G.toEuclideanLin v = 0 → γ_RH * ‖v‖ ^ 2 ≤ ⟪v, Hhat.toEuclideanLin v⟫_ℝ

theorem reducedHessianLowerBound_iff {L : ℕ}
    (Hhat : Matrix (PrimalIdx L n_x n_u) (PrimalIdx L n_x n_u) ℝ)
    (G : Matrix (DualIdx L n_x) (PrimalIdx L n_x n_u) ℝ) (γ_RH : ℝ) :
    ReducedHessianLowerBound Hhat G γ_RH ↔
      ∀ v : EuclideanSpace ℝ (PrimalIdx L n_x n_u),
        G.toEuclideanLin v = 0 → γ_RH * ‖v‖ ^ 2 ≤ ⟪v, Hhat.toEuclideanLin v⟫_ℝ :=
  Iff.rfl

/-- Equivalence between `ReducedHessianLowerBound` and the orthonormal nullspace-basis matrix
inequality $Z^T \hat{H} Z \succeq \gamma_{\mathrm{RH}} I$ in Assumption 1. -/
theorem reducedHessianLowerBound_iff_basis {L : ℕ}
    (Hhat : Matrix (PrimalIdx L n_x n_u) (PrimalIdx L n_x n_u) ℝ)
    (G : Matrix (DualIdx L n_x) (PrimalIdx L n_x n_u) ℝ) (γ_RH : ℝ) :
    ReducedHessianLowerBound Hhat G γ_RH ↔
      ∀ (k : ℕ) (Z : Matrix (PrimalIdx L n_x n_u) (Fin k) ℝ),
        (∀ y : EuclideanSpace ℝ (Fin k), G.toEuclideanLin (Z.toEuclideanLin y) = 0) →
        Z.transpose * Z = 1 →
        ∀ y : EuclideanSpace ℝ (Fin k),
          γ_RH * ‖y‖ ^ 2 ≤ ⟪y, (Z.transpose * Hhat * Z).toEuclideanLin y⟫_ℝ := by
  constructor
  · intro hRH k Z hZker hZorth y
    have hnorm : ‖Z.toEuclideanLin y‖ ^ 2 = ‖y‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      have h1 : ∑ i, ‖(Z.toEuclideanLin y).ofLp i‖ ^ 2 =
          (Z.mulVec y.ofLp) ⬝ᵥ (Z.mulVec y.ofLp) := by
        simp [dotProduct, Real.norm_eq_abs, sq]
      have h2 : ∑ i, ‖y.ofLp i‖ ^ 2 = y.ofLp ⬝ᵥ y.ofLp := by
        simp [dotProduct, Real.norm_eq_abs, sq]
      rw [h1, h2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, hZorth, Matrix.one_mulVec]
    have hinner : ⟪y, (Z.transpose * Hhat * Z).toEuclideanLin y⟫_ℝ =
        ⟪Z.toEuclideanLin y, Hhat.toEuclideanLin (Z.toEuclideanLin y)⟫_ℝ := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change ((Z.transpose * Hhat * Z).mulVec y.ofLp) ⬝ᵥ y.ofLp =
        (Hhat.mulVec (Z.mulVec y.ofLp)) ⬝ᵥ (Z.mulVec y.ofLp)
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    rw [hinner, ← hnorm]
    exact hRH (Z.toEuclideanLin y) (hZker y)
  · intro hbasis v hv
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let u : EuclideanSpace ℝ (PrimalIdx L n_x n_u) := (‖v‖⁻¹) • v
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvn),
          inv_mul_cancel₀ (ne_of_gt hvn)]
      let Z : Matrix (PrimalIdx L n_x n_u) (Fin 1) ℝ := Matrix.of fun i _ ↦ u.ofLp i
      have hZ_apply : ∀ y : EuclideanSpace ℝ (Fin 1), Z.toEuclideanLin y = y.ofLp 0 • u := by
        intro y; ext i
        change (Z.mulVec y.ofLp) i = (y.ofLp 0 • u).ofLp i
        simp [Z, Matrix.mulVec, dotProduct, mul_comm]
      have hZker : ∀ y : EuclideanSpace ℝ (Fin 1), G.toEuclideanLin (Z.toEuclideanLin y) = 0 := by
        intro y
        rw [hZ_apply, map_smul]
        have : G.toEuclideanLin u = 0 := by simp [u, map_smul, hv]
        simp [this]
      have hZorth : Z.transpose * Z = 1 := by
        ext r c
        fin_cases r; fin_cases c
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Z,
          Matrix.of_apply]
        have : ‖u‖ ^ 2 = 1 := by rw [hu_norm, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at this
        simpa [Real.norm_eq_abs, sq] using this
      let y0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ ‖v‖
      have hy0_norm : ‖y0‖ ^ 2 = ‖v‖ ^ 2 := by
        simp [y0, EuclideanSpace.norm_sq_eq]
      have hZy0 : Z.toEuclideanLin y0 = v := by
        rw [hZ_apply]
        change ‖v‖ • ((‖v‖⁻¹) • v) = v
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hvn), one_smul]
      have hinner : ⟪y0, (Z.transpose * Hhat * Z).toEuclideanLin y0⟫_ℝ =
          ⟪v, Hhat.toEuclideanLin v⟫_ℝ := by
        rw [← hZy0]
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        change ((Z.transpose * Hhat * Z).mulVec y0.ofLp) ⬝ᵥ y0.ofLp =
          (Hhat.mulVec (Z.mulVec y0.ofLp)) ⬝ᵥ (Z.mulVec y0.ofLp)
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
      have hres := hbasis 1 Z hZker hZorth y0
      rwa [hy0_norm, hinner] at hres

/-- Assumption 1 (Uniform lower bound on the reduced Hessian): there exists
$\gamma_{\mathrm{RH}} > 0$
independent of $\tau$ such that $(Z^\tau)^T \hat{H}^\tau Z^\tau \succeq \gamma_{\mathrm{RH}} I$
for every $\tau \ge 0$. -/
def UniformReducedHessian (ocp : NonlinearOCP N n_x n_u)
    (w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u))
    (B : ℕ → StageHessianBlocks N n_x n_u) (γ_RH : ℝ) : Prop :=
  0 < γ_RH ∧
    ∀ τ : ℕ, ReducedHessianLowerBound (blockDiagHessian (B τ))
      (ocp.constraintJac (kktPrimal (w τ))) γ_RH

theorem uniformReducedHessian_iff (ocp : NonlinearOCP N n_x n_u)
    (w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u))
    (B : ℕ → StageHessianBlocks N n_x n_u) (γ_RH : ℝ) :
    UniformReducedHessian ocp w B γ_RH ↔
      0 < γ_RH ∧
        ∀ τ : ℕ, ReducedHessianLowerBound (blockDiagHessian (B τ))
          (ocp.constraintJac (kktPrimal (w τ))) γ_RH :=
  Iff.rfl

/-- Assumption 2 (Uniform controllability):
there exist $\gamma_C \in (0, 1]$ and $t_C \in \{1, \dots, N\}$ independent of $\tau$ such that
for every $\tau \ge 0$ and every $k \in [0, N - t_C]$, there exists $t \in [1, t_C]$ with
$\Xi_{k,t}^\tau (\Xi_{k,t}^\tau)^T \succeq \gamma_C I$. -/
def UniformControllability (ocp : NonlinearOCP N n_x n_u)
    (w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)) (γ_C : ℝ) (t_C : ℕ) : Prop :=
  0 < γ_C ∧ γ_C ≤ 1 ∧ 1 ≤ t_C ∧ t_C ≤ N ∧
    ∀ (τ k : ℕ) (hk : k + t_C ≤ N),
      ∃ (t : ℕ) (_ht1 : 1 ≤ t) (ht2 : t ≤ t_C),
        ∀ y : EuclideanSpace ℝ (Fin n_x),
          let A := fun j : Fin N ↦
            ocp.stageA j (primalState (kktPrimal (w τ)) j.castSucc)
              (primalCtrl (kktPrimal (w τ)) j)
          let Bm := fun j : Fin N ↦
            ocp.stageB j (primalState (kktPrimal (w τ)) j.castSucc)
              (primalCtrl (kktPrimal (w τ)) j)
          let Ξ := controllabilityMatrix A Bm k t (by omega)
          γ_C * ‖y‖ ^ 2 ≤ ⟪y, (Ξ * Ξ.transpose).toEuclideanLin y⟫_ℝ

theorem uniformControllability_iff (ocp : NonlinearOCP N n_x n_u)
    (w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)) (γ_C : ℝ) (t_C : ℕ) :
    UniformControllability ocp w γ_C t_C ↔
      0 < γ_C ∧ γ_C ≤ 1 ∧ 1 ≤ t_C ∧ t_C ≤ N ∧
        ∀ (τ k : ℕ) (hk : k + t_C ≤ N),
          ∃ (t : ℕ) (_ht1 : 1 ≤ t) (ht2 : t ≤ t_C),
            ∀ y : EuclideanSpace ℝ (Fin n_x),
              let A := fun j : Fin N ↦
                ocp.stageA j (primalState (kktPrimal (w τ)) j.castSucc)
                  (primalCtrl (kktPrimal (w τ)) j)
              let Bm := fun j : Fin N ↦
                ocp.stageB j (primalState (kktPrimal (w τ)) j.castSucc)
                  (primalCtrl (kktPrimal (w τ)) j)
              let Ξ := controllabilityMatrix A Bm k t (by omega)
              γ_C * ‖y‖ ^ 2 ≤ ⟪y, (Ξ * Ξ.transpose).toEuclideanLin y⟫_ℝ :=
  Iff.rfl

/-- Assumption 3 (Uniform boundedness):
there exists $\Upsilon_{\mathrm{Upper}} \ge 2$ independent of $\tau$ uniformly bounding
$\|\hat{H}_k^\tau\|, \|A_k^\tau\|, \|B_k^\tau\|$ ($k < N$) and $\|\hat{H}_N^\tau\|$. -/
def UniformBoundedness (ocp : NonlinearOCP N n_x n_u)
    (w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u))
    (B : ℕ → StageHessianBlocks N n_x n_u) (Υ_U : ℝ) : Prop :=
  2 ≤ Υ_U ∧
    ∀ τ : ℕ,
      (∀ k : Fin N,
        ‖(B τ).stage k‖ ≤ Υ_U ∧
        ‖ocp.stageA k (primalState (kktPrimal (w τ)) k.castSucc)
          (primalCtrl (kktPrimal (w τ)) k)‖ ≤ Υ_U ∧
        ‖ocp.stageB k (primalState (kktPrimal (w τ)) k.castSucc)
          (primalCtrl (kktPrimal (w τ)) k)‖ ≤ Υ_U) ∧
      ‖(B τ).term‖ ≤ Υ_U

theorem uniformBoundedness_iff (ocp : NonlinearOCP N n_x n_u)
    (w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u))
    (B : ℕ → StageHessianBlocks N n_x n_u) (Υ_U : ℝ) :
    UniformBoundedness ocp w B Υ_U ↔
      2 ≤ Υ_U ∧
        ∀ τ : ℕ,
          (∀ k : Fin N,
            ‖(B τ).stage k‖ ≤ Υ_U ∧
            ‖ocp.stageA k (primalState (kktPrimal (w τ)) k.castSucc)
              (primalCtrl (kktPrimal (w τ)) k)‖ ≤ Υ_U ∧
            ‖ocp.stageB k (primalState (kktPrimal (w τ)) k.castSucc)
              (primalCtrl (kktPrimal (w τ)) k)‖ ≤ Υ_U) ∧
          ‖(B τ).term‖ ≤ Υ_U :=
  Iff.rfl

/-- Product compact domain $\mathcal{Z} \times \Lambda$ with
$\mathcal{Z} = \mathcal{Z}_0 \times \dots \times \mathcal{Z}_N$ and
$\Lambda = \Lambda_0 \times \dots \times \Lambda_N$ from Assumption 4. -/
structure CompactDomain (N n_x n_u : ℕ) where
  /-- Compact stage primal sets $\mathcal{Z}_k \subseteq \mathbb{R}^{n_x + n_u}$ ($k < N$). -/
  ZStage : Fin N → Set (EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u))
  /-- Compact terminal state set $\mathcal{Z}_N \subseteq \mathbb{R}^{n_x}$. -/
  ZTerm : Set (EuclideanSpace ℝ (Fin n_x))
  /-- Compact stage dual sets $\Lambda_k \subseteq \mathbb{R}^{n_x}$ ($k \le N$). -/
  LamStage : Fin (N + 1) → Set (EuclideanSpace ℝ (Fin n_x))
  /-- Compactness of each $\mathcal{Z}_k$. -/
  compact_ZStage : ∀ k, IsCompact (ZStage k)
  /-- Compactness of $\mathcal{Z}_N$. -/
  compact_ZTerm : IsCompact ZTerm
  /-- Compactness of each $\Lambda_k$. -/
  compact_LamStage : ∀ k, IsCompact (LamStage k)

/-- The product set $\mathcal{Z} \times \Lambda \subseteq \mathbb{R}^{n_z + (N+1)n_x}$. -/
def CompactDomain.toSet (D : CompactDomain N n_x n_u) :
    Set (EuclideanSpace ℝ (KKTIdx N n_x n_u)) :=
  { w | (∀ k : Fin N, stagePrimal (kktPrimal w) k ∈ D.ZStage k) ∧
        primalState (kktPrimal w) (Fin.last N) ∈ D.ZTerm ∧
        (∀ k : Fin (N + 1), dualStage (kktDual w) k ∈ D.LamStage k) }

theorem CompactDomain.mem_toSet_iff (D : CompactDomain N n_x n_u)
    (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    w ∈ D.toSet ↔
      (∀ k : Fin N, stagePrimal (kktPrimal w) k ∈ D.ZStage k) ∧
        primalState (kktPrimal w) (Fin.last N) ∈ D.ZTerm ∧
        (∀ k : Fin (N + 1), dualStage (kktDual w) k ∈ D.LamStage k) :=
  Iff.rfl

/-- The product set $\mathcal{Z} \times \Lambda$ is compact in
`EuclideanSpace ℝ (KKTIdx N n_x n_u)`. -/
theorem CompactDomain.isCompact_toSet (D : CompactDomain N n_x n_u) :
    IsCompact D.toSet := by
  let PType := (∀ _ : Fin N, EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u)) ×
    EuclideanSpace ℝ (Fin n_x) × (∀ _ : Fin (N + 1), EuclideanSpace ℝ (Fin n_x))
  let S : Set PType :=
    (Set.univ.pi D.ZStage) ×ˢ (D.ZTerm ×ˢ Set.univ.pi D.LamStage)
  have hS : IsCompact S :=
    (isCompact_univ_pi D.compact_ZStage).prod
      (D.compact_ZTerm.prod (isCompact_univ_pi D.compact_LamStage))
  let g : PType → EuclideanSpace ℝ (KKTIdx N n_x n_u) := fun p ↦
    kktPair
      (primalOf
        (fun k ↦ if h : k.val < N then
          WithLp.toLp 2 (fun j ↦ (p.1 ⟨k.val, h⟩).ofLp (Sum.inl j))
        else p.2.1)
        (fun k ↦ WithLp.toLp 2 (fun j ↦ (p.1 k).ofLp (Sum.inr j))))
      (dualOf p.2.2)
  have hcont : Continuous g := by
    have hcomp : Continuous (fun p : PType ↦ (g p).ofLp) := by
      rw [continuous_pi_iff]
      intro idx
      rcases idx with (⟨k, j⟩ | ⟨k, j⟩) | ⟨k, j⟩
      · by_cases h : k.val < N
        · have hfun : (fun p : PType ↦ (g p).ofLp (Sum.inl (Sum.inl (k, j)))) =
              fun p : PType ↦ (p.1 ⟨k.val, h⟩).ofLp (Sum.inl j) := by
            funext p
            simp [g, h]
          rw [hfun]
          exact (PiLp.continuous_apply 2 _ (Sum.inl j)).comp
            ((continuous_apply (⟨k.val, h⟩ : Fin N)).comp continuous_fst)
        · have hfun : (fun p : PType ↦ (g p).ofLp (Sum.inl (Sum.inl (k, j)))) =
              fun p : PType ↦ p.2.1.ofLp j := by
            funext p
            simp [g, h]
          rw [hfun]
          exact (PiLp.continuous_apply 2 _ j).comp (continuous_fst.comp continuous_snd)
      · have hfun : (fun p : PType ↦ (g p).ofLp (Sum.inl (Sum.inr (k, j)))) =
            fun p : PType ↦ (p.1 k).ofLp (Sum.inr j) := by
          funext p
          simp [g]
        rw [hfun]
        exact (PiLp.continuous_apply 2 _ (Sum.inr j)).comp
          ((continuous_apply k).comp continuous_fst)
      · have hfun : (fun p : PType ↦ (g p).ofLp (Sum.inr (k, j))) =
            fun p : PType ↦ (p.2.2 k).ofLp j := by
          funext p
          simp [g]
        rw [hfun]
        exact (PiLp.continuous_apply 2 _ j).comp
          ((continuous_apply k).comp (continuous_snd.comp continuous_snd))
    exact (PiLp.continuous_toLp 2 _).comp hcomp
  have hEq : D.toSet = g '' S := by
    ext w
    constructor
    · intro hw
      refine ⟨⟨fun k ↦ stagePrimal (kktPrimal w) k,
        primalState (kktPrimal w) (Fin.last N),
        fun k ↦ dualStage (kktDual w) k⟩, ?_, ?_⟩
      · exact ⟨fun k _ ↦ hw.1 k, hw.2.1, fun k _ ↦ hw.2.2 k⟩
      · ext idx
        rcases idx with (⟨k, j⟩ | ⟨k, j⟩) | ⟨k, j⟩
        · by_cases h : k.val < N
          · simp only [g, kktPair_ofLp_inl, primalOf_ofLp_inl, h, ↓reduceDIte,
              stagePrimal_ofLp_inl, primalState_ofLp, kktPrimal_ofLp]
            have hk : (⟨k.val, h⟩ : Fin N).castSucc = k := Fin.ext rfl
            rw [hk]
          · simp only [g, kktPair_ofLp_inl, primalOf_ofLp_inl, h, ↓reduceDIte,
              primalState_ofLp, kktPrimal_ofLp]
            have hk : Fin.last N = k := Fin.ext (by simp; omega)
            rw [hk]
        · simp [g]
        · simp [g]
    · rintro ⟨p, ⟨hzs, hzN, hlams⟩, rfl⟩
      refine ⟨fun k ↦ ?_, ?_, fun k ↦ ?_⟩
      · convert hzs k (Set.mem_univ k) using 1
        ext c
        rcases c with j | j
        · simp [g, k.isLt]
        · simp [g]
      · convert hzN using 1
        ext j
        simp [g]
      · convert hlams k (Set.mem_univ k) using 1
        ext j
        simp [g]
  rw [hEq]
  exact hS.image hcont

/-- Assumption 4 (Compactness and $C^3$ regularity):
every trial segment $w^\tau + \alpha \tilde{s}^\tau$ ($\alpha \in [0, 1]$) remains in the compact
product domain $\mathcal{Z} \times \Lambda$, the problem functions $\{g_k, g_N, f_k\}$ are $C^3$,
and the stage Hessians and dynamics Jacobians are uniformly bounded by $\Upsilon_{\mathrm{Upper}}$
on $\mathcal{Z} \times \Lambda$. -/
def CompactnessRegularity (ocp : NonlinearOCP N n_x n_u)
    (w d : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u))
    (D : CompactDomain N n_x n_u) (Υ_U : ℝ) : Prop :=
  (∀ (τ : ℕ) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 → w τ + α • d τ ∈ D.toSet) ∧
  (∀ k : Fin N,
    ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.stageCost k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j)))) ∧
  ContDiff ℝ 3 ocp.termCost ∧
  (∀ k : Fin N,
    ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j)))) ∧
  (∀ k : Fin N, ∀ zu ∈ D.ZStage k, ∀ lamNext ∈ D.LamStage k.succ,
    ‖ocp.stageHessian k zu lamNext‖ ≤ Υ_U) ∧
  (∀ k : Fin N, ∀ zu ∈ D.ZStage k,
    let x : EuclideanSpace ℝ (Fin n_x) := WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j)
    let u : EuclideanSpace ℝ (Fin n_u) := WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j)
    ‖ocp.stageA k x u‖ ≤ Υ_U ∧ ‖ocp.stageB k x u‖ ≤ Υ_U) ∧
  (∀ xN ∈ D.ZTerm, ‖ocp.termHessian xN‖ ≤ Υ_U)

theorem compactnessRegularity_iff (ocp : NonlinearOCP N n_x n_u)
    (w d : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u))
    (D : CompactDomain N n_x n_u) (Υ_U : ℝ) :
    CompactnessRegularity ocp w d D Υ_U ↔
      (∀ (τ : ℕ) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 → w τ + α • d τ ∈ D.toSet) ∧
      (∀ k : Fin N,
        ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
          ocp.stageCost k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
            (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j)))) ∧
      ContDiff ℝ 3 ocp.termCost ∧
      (∀ k : Fin N,
        ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
          ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
            (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j)))) ∧
      (∀ k : Fin N, ∀ zu ∈ D.ZStage k, ∀ lamNext ∈ D.LamStage k.succ,
        ‖ocp.stageHessian k zu lamNext‖ ≤ Υ_U) ∧
      (∀ k : Fin N, ∀ zu ∈ D.ZStage k,
        let x : EuclideanSpace ℝ (Fin n_x) := WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j)
        let u : EuclideanSpace ℝ (Fin n_u) := WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j)
        ‖ocp.stageA k x u‖ ≤ Υ_U ∧ ‖ocp.stageB k x u‖ ≤ Υ_U) ∧
      (∀ xN ∈ D.ZTerm, ‖ocp.termHessian xN‖ ≤ Υ_U) :=
  Iff.rfl

/-- Assumption 5:
the Hessian modification error vanishes asymptotically, $\|H^\tau - \hat{H}^\tau\| \to 0$. -/
def ModifiedHessianVanishes (ocp : NonlinearOCP N n_x n_u)
    (w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u))
    (B : ℕ → StageHessianBlocks N n_x n_u) : Prop :=
  Tendsto (fun τ ↦ ‖ocp.hessianL (w τ) - blockDiagHessian (B τ)‖) atTop (nhds 0)

theorem modifiedHessianVanishes_iff (ocp : NonlinearOCP N n_x n_u)
    (w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u))
    (B : ℕ → StageHessianBlocks N n_x n_u) :
    ModifiedHessianVanishes ocp w B ↔
      Tendsto (fun τ ↦ ‖ocp.hessianL (w τ) - blockDiagHessian (B τ)‖) atTop (nhds 0) :=
  Iff.rfl

/-- Assumption 6 (Local Lipschitz continuity):
there exist an open neighborhood $\mathcal{U}$ of $(z^\ast, \lambda^\ast)$ and a stage-independent
constant $\Upsilon_L > 0$ such that $A_k, B_k, H_k, H_N$ are $\Upsilon_L$-Lipschitz on
$\mathcal{U}$. -/
def LocalLipschitzRegularity (ocp : NonlinearOCP N n_x n_u)
    (wStar : EuclideanSpace ℝ (KKTIdx N n_x n_u))
    (U : Set (EuclideanSpace ℝ (KKTIdx N n_x n_u))) (Υ_L : ℝ) : Prop :=
  IsOpen U ∧ wStar ∈ U ∧ 0 < Υ_L ∧
    ∀ w ∈ U, ∀ w' ∈ U,
      (∀ k : Fin N,
        let x := primalState (kktPrimal w) k.castSucc
        let u := primalCtrl (kktPrimal w) k
        let x' := primalState (kktPrimal w') k.castSucc
        let u' := primalCtrl (kktPrimal w') k
        let zk := stagePrimal (kktPrimal w) k
        let zk' := stagePrimal (kktPrimal w') k
        let lnext := dualStage (kktDual w) k.succ
        let lnext' := dualStage (kktDual w') k.succ
        ‖ocp.stageA k x u - ocp.stageA k x' u'‖ ≤ Υ_L * ‖zk - zk'‖ ∧
        ‖ocp.stageB k x u - ocp.stageB k x' u'‖ ≤ Υ_L * ‖zk - zk'‖ ∧
        ‖ocp.stageHessian k zk lnext - ocp.stageHessian k zk' lnext'‖ ≤
          Υ_L * Real.sqrt (‖zk - zk'‖ ^ 2 + ‖lnext - lnext'‖ ^ 2)) ∧
      ‖ocp.termHessian (primalState (kktPrimal w) (Fin.last N)) -
        ocp.termHessian (primalState (kktPrimal w') (Fin.last N))‖ ≤
        Υ_L * ‖primalState (kktPrimal w) (Fin.last N) -
          primalState (kktPrimal w') (Fin.last N)‖

theorem localLipschitzRegularity_iff (ocp : NonlinearOCP N n_x n_u)
    (wStar : EuclideanSpace ℝ (KKTIdx N n_x n_u))
    (U : Set (EuclideanSpace ℝ (KKTIdx N n_x n_u))) (Υ_L : ℝ) :
    LocalLipschitzRegularity ocp wStar U Υ_L ↔
      IsOpen U ∧ wStar ∈ U ∧ 0 < Υ_L ∧
        ∀ w ∈ U, ∀ w' ∈ U,
          (∀ k : Fin N,
            let x := primalState (kktPrimal w) k.castSucc
            let u := primalCtrl (kktPrimal w) k
            let x' := primalState (kktPrimal w') k.castSucc
            let u' := primalCtrl (kktPrimal w') k
            let zk := stagePrimal (kktPrimal w) k
            let zk' := stagePrimal (kktPrimal w') k
            let lnext := dualStage (kktDual w) k.succ
            let lnext' := dualStage (kktDual w') k.succ
            ‖ocp.stageA k x u - ocp.stageA k x' u'‖ ≤ Υ_L * ‖zk - zk'‖ ∧
            ‖ocp.stageB k x u - ocp.stageB k x' u'‖ ≤ Υ_L * ‖zk - zk'‖ ∧
            ‖ocp.stageHessian k zk lnext - ocp.stageHessian k zk' lnext'‖ ≤
              Υ_L * Real.sqrt (‖zk - zk'‖ ^ 2 + ‖lnext - lnext'‖ ^ 2)) ∧
          ‖ocp.termHessian (primalState (kktPrimal w) (Fin.last N)) -
            ocp.termHessian (primalState (kktPrimal w') (Fin.last N))‖ ≤
            Υ_L * ‖primalState (kktPrimal w) (Fin.last N) -
              primalState (kktPrimal w') (Fin.last N)‖ :=
  Iff.rfl

end Assumptions

end Papers.arxiv_2609_33206
