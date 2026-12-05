module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zebin Chen, Fei Xing, Yang Chen, Hua Liu,
   Andy HF Chow, Yuhua Qian, Yu Zhang, "SIMS: Scale-Invariant Merit-Function-Based Scalarization
   for Multi-Task Learning", arXiv:2609.12599 (v1), https://arxiv.org/abs/2609.12599, DOI:
   https://doi.org/10.1145/3770855.3818042. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12599.LseSmoothness
public import Papers.arxiv_2609_12599.MeritAndScaleInvariance

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smoothed and Regularized Surrogate Objectives, Approximation Bounds, and Pareto Guarantees

This module formalizes the smoothed and regularized surrogate objectives $u_\lambda$,
$h_{\lambda,\tau}$, and $v_{\lambda,\tau}$, their logarithmic scale-invariance, uniform
log-sum-exp approximation bounds, smoothness properties (including the two-task counterexample to
outer differentiability at $\lambda = 0$), and weak Pareto optimality guarantees from
*SIMS: Scale-Invariant Merit-Function-Based Scalarization for Multi-Task Learning*
(arXiv:2609.12599v1), proved under standard Lean axioms:

1. **Connections between $u_\lambda$, $\bar{u}$, and logarithmic scale-invariance**:
   - Specialization at $\lambda = 0$: `uLambdaTerm_zero_eq_uBarTerm` and `uLambda_zero_eq_uBar`.
   - Automatic upper-boundedness of `uLambdaTerm` for $\lambda \ge 0$ from `BddAbove` of the
     unregularized improvement or lower-bounded task losses
     (`bddAbove_range_uLambdaTerm_of_bddAbove`, `bddAbove_range_uLambdaTerm_of_bddBelow`).
   - Exact invariance ($K = 0$) of `uLambdaTerm`, `uLambda`, `hLambdaTau`, and `vLambdaTau` under
     positive task-wise rescaling $\bar{\mathcal{L}}_i = c_i \mathcal{L}_i$ with
     $\psi(x) = a \ln x + b$ (`uLambda_rescaledLoss_log`, `hLambdaTau_rescaledLoss_log`,
     `vLambdaTau_rescaledLoss_log`, `isScaleInvariantMethod_uLambda_log`,
     `isScaleInvariantMethod_vLambdaTau_log`).
2. **Regularized merit function $u_\lambda$ (Lemma A.1)**:
   - Universal nonnegativity `uLambda_nonneg`, zero-level characterization at $\lambda = 0$
     (`uLambda_zero_eq_zero_iff`), vanishing of $u_\lambda(\theta) = 0$ at weakly Pareto-optimal
     points for all $\lambda \ge 0$ (`uLambda_eq_zero_of_isWeaklyParetoOptimal`), and converse
     weak Pareto sufficiency for $\lambda > 0$ under either convex transformed losses
     (`isWeaklyParetoOptimal_of_uLambda_eq_zero_of_convex`) or convex original task losses under
     $\psi(x) = a \ln x + b$ (`isWeaklyParetoOptimal_of_uLambda_eq_zero_of_convex_loss`).
3. **Uniform log-sum-exp sandwich and bounded approximation (Proposition 5.5 & Equation (10))**:
   - Pointwise sandwich `-uLambdaTerm ≤ hLambdaTau ≤ -uLambdaTerm + τ * log |ι|`
     (`neg_uLambdaTerm_le_hLambdaTau`, `hLambdaTau_le_neg_uLambdaTerm_add`) and equivalence of
     lower/upper boundedness (`bddBelow_range_hLambdaTau_iff_bddAbove_uLambdaTerm`).
   - Uniform surrogate bounds `uLambda_sub_tau_log_le_vLambdaTau`, `vLambdaTau_le_uLambda`,
     `prop_bounded_approx`, uniform rate `abs_vLambdaTau_sub_uLambda_le`, right-hand limit
     consistency as $\tau \to 0^+$ (`tendsto_vLambdaTau_uLambda`, `tendsto_vLambdaTau_zero_uBar`),
     and weak Pareto characterization `isWeaklyParetoOptimal_iff_tendsto_vLambdaTau_zero`.
4. **Smooth approximation at $\lambda = 0$ and two-task non-differentiability counterexample
   (Proposition 5.4)**:
   - Consistency (`prop_smooth_approx_consistency`), $(C + \alpha / \tau)$-smoothness of the inner
     log-sum-exp surrogate $h_{0,\tau}(\cdot, \theta')$ and $-h_{0,\tau}(\cdot, \theta')$ with
     $C = \max_i \zeta_i$ and $\alpha = (\max_i \ell_i)^2$ (`prop_smooth_approx_hLambdaTau_zero`),
     and single-task smoothness of $v_{0,\tau}$ (`isZetaSmooth_vLambdaTau_zero_of_unique`).
   - Two-task trigonometric counterexample (`smoothApproxCounterLoss`, `smoothApproxCounterLtilde`)
     satisfying all standing weak-convexity, Lipschitz, and smoothness assumptions, with exact
     piecewise closed-form evaluation of $v_{0,1}(\theta)$ and proof of non-differentiability at
     $\theta = \pi / 4$ (`not_differentiableAt_vLambdaTau_zero_counterexample`).
5. **Pareto optimality guarantees for $v_{\lambda,\tau}$ (Proposition 5.7)**:
   - Universal lower bound `theov_lower_bound` ($v_{\lambda,\tau}(\theta) \ge -\tau \ln m$),
     weak Pareto necessity `theov_necessity` ($v_{\lambda,\tau}(\theta) \le 0$), approximate
     $(\tau \ln m)$-weak Pareto sufficiency at $\lambda = 0$ (`theov_approx_sufficiency` and
     multiplicative ratio form `theov_approx_sufficiency_log_ratio`), and exact weak Pareto
     sufficiency for $\lambda > 0$ when $v_{\lambda,\tau}(\theta) \le -\tau \ln m$ under convex
     transformed losses (`theov_sufficiency_convex_transformed`) or convex original task losses
     (`theov_sufficiency_convex_loss`).

## Main declarations

- `Papers.arxiv_2609_12599.uLambdaTerm_zero_eq_uBarTerm`,
  `Papers.arxiv_2609_12599.uLambda_zero_eq_uBar`,
  `Papers.arxiv_2609_12599.uLambda_rescaledLoss_log`,
  `Papers.arxiv_2609_12599.hLambdaTau_rescaledLoss_log`,
  `Papers.arxiv_2609_12599.vLambdaTau_rescaledLoss_log`.
- `Papers.arxiv_2609_12599.uLambda_nonneg`,
  `Papers.arxiv_2609_12599.uLambda_zero_eq_zero_iff`,
  `Papers.arxiv_2609_12599.uLambda_eq_zero_of_isWeaklyParetoOptimal`,
  `Papers.arxiv_2609_12599.isWeaklyParetoOptimal_of_uLambda_eq_zero_of_convex`,
  `Papers.arxiv_2609_12599.isWeaklyParetoOptimal_of_uLambda_eq_zero_of_convex_loss`.
- `Papers.arxiv_2609_12599.neg_uLambdaTerm_le_hLambdaTau`,
  `Papers.arxiv_2609_12599.hLambdaTau_le_neg_uLambdaTerm_add`,
  `Papers.arxiv_2609_12599.uLambda_sub_tau_log_le_vLambdaTau`,
  `Papers.arxiv_2609_12599.vLambdaTau_le_uLambda`,
  `Papers.arxiv_2609_12599.prop_bounded_approx`,
  `Papers.arxiv_2609_12599.tendsto_vLambdaTau_uLambda`,
  `Papers.arxiv_2609_12599.tendsto_vLambdaTau_zero_uBar`,
  `Papers.arxiv_2609_12599.isWeaklyParetoOptimal_iff_tendsto_vLambdaTau_zero`.
- `Papers.arxiv_2609_12599.prop_smooth_approx_consistency`,
  `Papers.arxiv_2609_12599.prop_smooth_approx_hLambdaTau_zero`,
  `Papers.arxiv_2609_12599.isZetaSmooth_vLambdaTau_zero_of_unique`,
  `Papers.arxiv_2609_12599.smoothApproxCounterLoss`,
  `Papers.arxiv_2609_12599.smoothApproxCounterLtilde`,
  `Papers.arxiv_2609_12599.not_differentiableAt_vLambdaTau_zero_counterexample`.
- `Papers.arxiv_2609_12599.theov_lower_bound`,
  `Papers.arxiv_2609_12599.theov_necessity`,
  `Papers.arxiv_2609_12599.theov_approx_sufficiency`,
  `Papers.arxiv_2609_12599.theov_approx_sufficiency_log_ratio`,
  `Papers.arxiv_2609_12599.not_isEpsWeaklyParetoOptimal_orig_loss_counterexample`,
  `Papers.arxiv_2609_12599.theov_sufficiency_convex_transformed`,
  `Papers.arxiv_2609_12599.theov_sufficiency_convex_loss`.

## Source correspondence

Anchored to `SIMS.tex`:
- Section 5.3, Equations (4)–(5) (lines 1209–1223) and
  Appendix A.3, Equation (8) (lines 1931–1944):
  `uLambdaTerm_zero_eq_uBarTerm`, `uLambda_zero_eq_uBar`, `uLambda_rescaledLoss_log`,
  `hLambdaTau_rescaledLoss_log`, `vLambdaTau_rescaledLoss_log`.
- Appendix A.3, Lemma A.1 (lines 1972–1975):
  `uLambda_nonneg`, `uLambda_zero_eq_zero_iff`, `uLambda_eq_zero_of_isWeaklyParetoOptimal`,
  `isWeaklyParetoOptimal_of_uLambda_eq_zero_of_convex`,
  `isWeaklyParetoOptimal_of_uLambda_eq_zero_of_convex_loss`, `lem_u_lambda_merit`.
- Section 5.3, Proposition 5.4 (lines 1241–1253, 2211–2222):
  `prop_smooth_approx_consistency`, `prop_smooth_approx_hLambdaTau_zero`,
  `isZetaSmooth_vLambdaTau_zero_of_unique`, `smoothApproxCounterLoss`,
  `smoothApproxCounterLtilde`, `not_differentiableAt_vLambdaTau_zero_counterexample`.
- Section 5.3, Proposition 5.5 (lines 1257–1261, 2224–2238) and
  Equation (10) (lines 2228–2233):
  `neg_uLambdaTerm_le_hLambdaTau`, `hLambdaTau_le_neg_uLambdaTerm_add`,
  `uLambda_sub_tau_log_le_vLambdaTau`, `vLambdaTau_le_uLambda`, `prop_bounded_approx`,
  `abs_vLambdaTau_sub_uLambda_le`, `tendsto_vLambdaTau_uLambda`, `tendsto_vLambdaTau_zero_uBar`,
  `isWeaklyParetoOptimal_iff_tendsto_vLambdaTau_zero`.
- Section 5.3, Proposition 5.7 (lines 1283–1292, 2252–2325):
  `theov_lower_bound`, `theov_necessity`, `theov_approx_sufficiency`,
  `theov_approx_sufficiency_log_ratio`, `not_isEpsWeaklyParetoOptimal_orig_loss_counterexample`,
  `theov_sufficiency_convex_transformed`, `theov_sufficiency_convex_loss`.

## Formalization notes

1. **Section 5.3, Proposition 5.4(2) (`SIMS.tex:1243-1252, 2221`)**:
   At $\lambda = 0$, the proof on lines 2212–2221 establishes that for each fixed $\theta'$,
   $h_{0,\tau}(\cdot, \theta')$ is $(C + \alpha / \tau)$-smooth with $C = \max_i \zeta_i$ and
   $\alpha = (\max_i \ell_i)^2$ (`prop_smooth_approx_hLambdaTau_zero`), and then infers that the
   pointwise supremum $v_{0,\tau}(\theta) = -\min_{\theta'} h_{0,\tau}(\theta, \theta')$ is also
   continuously differentiable and $(C + \alpha / \tau)$-smooth. Without quadratic regularization
   ($\lambda = 0$), the inner minimization over $\theta'$ can switch between distinct active
   minimizers, creating nonsmooth corners in $v_{0,\tau}$ when $m \ge 2$
   (`not_differentiableAt_vLambdaTau_zero_counterexample`). For $\lambda > \bar{\mu}$, smoothness
   of $v_{\lambda,\tau}$ holds by Danskin's theorem (`isZetaSmooth_vLambdaTau` in
   `Papers.arxiv_2609_12599.Convergence`).
2. **Section 5.3, Proposition 5.7(3) (`SIMS.tex:1289, 2274-2282`)**:
   The proof shows that $v_{0,\tau}(\theta) \le 0$ implies no $\hat{\theta}$ satisfies
   $\tilde{\mathcal{L}}_i(\hat{\theta}) < \tilde{\mathcal{L}}_i(\theta) - \tau \ln m$ for all $i$
   (i.e. $\epsilon$-weak Pareto optimality in the transformed losses $\tilde{\mathcal{L}}$ with
   $\epsilon = \tau \ln m$, `theov_approx_sufficiency`). For a nonlinear transformation such as
   $\psi = \ln$, an additive shift $\ln \mathcal{L}_i(\theta) - \tau \ln m$ corresponds to the
   multiplicative threshold $m^{-\tau} \mathcal{L}_i(\theta)$ on the original losses
   (`theov_approx_sufficiency_log_ratio`), and additive $(\tau \ln m)$-weak Pareto optimality on
   the original losses fails in general (`not_isEpsWeaklyParetoOptimal_orig_loss_counterexample`).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2609_12599

/-! ### Section 5.3: Connections between $u_\lambda$, $\bar{u}$, and scale invariance -/

section ConnectionsAndScaleInvariance

variable {E : Type*} [NormedAddCommGroup E] {ι : Type*} [Fintype ι] [Nonempty ι]

/-- At $\lambda = 0$, the regularized improvement term `uLambdaTerm` for transformed losses
$\tilde{\mathcal{L}}_i = \psi \circ \mathcal{L}_i$ coincides with `uBarTerm`. -/
theorem uLambdaTerm_zero_eq_uBarTerm (ψ : ℝ → ℝ) (L : ι → E → ℝ) (θ θ' : E) :
    uLambdaTerm 0 (transformedLoss ψ L) θ θ' = uBarTerm ψ L θ θ' := by
  simp [uLambdaTerm_def, uBarTerm_def, transformedLoss_apply]

/-- At $\lambda = 0$, the regularized merit function $u_0$ for transformed losses
$\tilde{\mathcal{L}}_i = \psi \circ \mathcal{L}_i$ coincides with $\bar{u}$. -/
theorem uLambda_zero_eq_uBar (ψ : ℝ → ℝ) (L : ι → E → ℝ) (θ : E) :
    uLambda 0 (transformedLoss ψ L) θ = uBar ψ L θ := by
  simp only [uLambda_def, uBar_def, uLambdaTerm_zero_eq_uBarTerm]

/-- Antitonicity of `uLambdaTerm` in the regularization parameter $\lambda_1 \le \lambda_2$. -/
theorem uLambdaTerm_anti_lam {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂)
    (Ltilde : ι → E → ℝ) (θ θ' : E) :
    uLambdaTerm lam₂ Ltilde θ θ' ≤ uLambdaTerm lam₁ Ltilde θ θ' := by
  rw [uLambdaTerm_def, uLambdaTerm_def]
  have hsq : 0 ≤ ‖θ - θ'‖ ^ 2 := sq_nonneg _
  nlinarith

/-- For $\lambda \ge 0$, `uLambdaTerm lam Ltilde θ θ'` is bounded above by the unregularized
minimum improvement $\min_i (\tilde{\mathcal{L}}_i(\theta) - \tilde{\mathcal{L}}_i(\theta'))$. -/
theorem uLambdaTerm_le_inf {lam : ℝ} (hlam : 0 ≤ lam) (Ltilde : ι → E → ℝ) (θ θ' : E) :
    uLambdaTerm lam Ltilde θ θ' ≤
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ Ltilde i θ - Ltilde i θ') := by
  simpa [uLambdaTerm_def] using uLambdaTerm_anti_lam hlam Ltilde θ θ'

/-- For $\lambda \ge 0$ and any task $i$, `uLambdaTerm lam Ltilde θ θ'` is bounded above by
$\tilde{\mathcal{L}}_i(\theta) - \tilde{\mathcal{L}}_i(\theta')$. -/
theorem uLambdaTerm_le_sub {lam : ℝ} (hlam : 0 ≤ lam) (Ltilde : ι → E → ℝ) (θ θ' : E) (i : ι) :
    uLambdaTerm lam Ltilde θ θ' ≤ Ltilde i θ - Ltilde i θ' :=
  (uLambdaTerm_le_inf hlam Ltilde θ θ').trans
    (Finset.inf'_le (fun j ↦ Ltilde j θ - Ltilde j θ') (Finset.mem_univ i))

/-- If $\lambda \ge 0$ and the unregularized minimum improvement is bounded above in $\theta'$,
then `uLambdaTerm lam Ltilde θ` is bounded above in $\theta'$. -/
theorem bddAbove_range_uLambdaTerm_of_bddAbove {lam : ℝ} (hlam : 0 ≤ lam)
    {Ltilde : ι → E → ℝ} {θ : E}
    (hbdd : BddAbove (Set.range (fun θ' : E ↦
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ Ltilde i θ - Ltilde i θ')))) :
    BddAbove (Set.range (uLambdaTerm lam Ltilde θ)) := by
  rcases hbdd with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  rintro _ ⟨θ', rfl⟩
  exact (uLambdaTerm_le_inf hlam Ltilde θ θ').trans (hM ⟨θ', rfl⟩)

/-- If $\lambda \ge 0$ and `uBarTerm ψ L θ` is bounded above, then
`uLambdaTerm lam (transformedLoss ψ L) θ` is bounded above. -/
theorem bddAbove_range_uLambdaTerm_of_bddAbove_uBarTerm {lam : ℝ} (hlam : 0 ≤ lam)
    {ψ : ℝ → ℝ} {L : ι → E → ℝ} {θ : E}
    (hbdd : BddAbove (Set.range (uBarTerm ψ L θ))) :
    BddAbove (Set.range (uLambdaTerm lam (transformedLoss ψ L) θ)) :=
  bddAbove_range_uLambdaTerm_of_bddAbove hlam hbdd

/-- If $\lambda \ge 0$ and at least one task loss $\tilde{\mathcal{L}}_i$ is bounded below, then
`uLambdaTerm lam Ltilde θ` is bounded above. -/
theorem bddAbove_range_uLambdaTerm_of_bddBelow {lam : ℝ} (hlam : 0 ≤ lam)
    {Ltilde : ι → E → ℝ} (θ : E) (hbdd : ∃ i, BddBelow (Set.range (Ltilde i))) :
    BddAbove (Set.range (uLambdaTerm lam Ltilde θ)) := by
  rcases hbdd with ⟨i, b, hb⟩
  refine ⟨Ltilde i θ - b, ?_⟩
  rintro _ ⟨θ', rfl⟩
  have hbi : b ≤ Ltilde i θ' := hb ⟨θ', rfl⟩
  exact (uLambdaTerm_le_sub hlam Ltilde θ θ' i).trans (by linarith)

omit [NormedAddCommGroup E] [Fintype ι] [Nonempty ι] in
/-- Under any affine-logarithmic transformation $\psi(x) = a \ln x + b$, pairwise differences of
transformed losses are invariant under positive task-wise loss rescaling. -/
theorem transformedLoss_rescaledLoss_log_sub (a b : ℝ) {c : ι → ℝ} {L : ι → E → ℝ}
    (hL : ∀ i θ, 0 < L i θ) (hc : ∀ i, 0 < c i) (i : ι) (θ₁ θ₂ : E) :
    transformedLoss (fun x ↦ a * Real.log x + b) (rescaledLoss c L) i θ₁ -
      transformedLoss (fun x ↦ a * Real.log x + b) (rescaledLoss c L) i θ₂ =
    transformedLoss (fun x ↦ a * Real.log x + b) L i θ₁ -
      transformedLoss (fun x ↦ a * Real.log x + b) L i θ₂ := by
  simp only [transformedLoss_apply, rescaledLoss_apply]
  rw [Real.log_mul (hc i).ne' (hL i θ₁).ne', Real.log_mul (hc i).ne' (hL i θ₂).ne']
  ring

/-- Under $\psi(x) = a \ln x + b$, `uLambdaTerm` is invariant under positive task-wise loss
rescaling. -/
theorem uLambdaTerm_rescaledLoss_log (lam a b : ℝ) {c : ι → ℝ} {L : ι → E → ℝ}
    (hL : ∀ i θ, 0 < L i θ) (hc : ∀ i, 0 < c i) (θ θ' : E) :
    uLambdaTerm lam (transformedLoss (fun x ↦ a * Real.log x + b) (rescaledLoss c L)) θ θ' =
      uLambdaTerm lam (transformedLoss (fun x ↦ a * Real.log x + b) L) θ θ' := by
  simp only [uLambdaTerm_def, transformedLoss_rescaledLoss_log_sub a b hL hc]

/-- Under $\psi(x) = a \ln x + b$, the regularized merit function $u_\lambda$ is strictly
invariant ($K = 0$) under positive task-wise loss rescaling. -/
theorem uLambda_rescaledLoss_log (lam a b : ℝ) {c : ι → ℝ} {L : ι → E → ℝ}
    (hL : ∀ i θ, 0 < L i θ) (hc : ∀ i, 0 < c i) (θ : E) :
    uLambda lam (transformedLoss (fun x ↦ a * Real.log x + b) (rescaledLoss c L)) θ =
      uLambda lam (transformedLoss (fun x ↦ a * Real.log x + b) L) θ := by
  simp only [uLambda_def, uLambdaTerm_rescaledLoss_log lam a b hL hc]

omit [Nonempty ι] in
/-- Under $\psi(x) = a \ln x + b$, the saddle function $h_{\lambda,\tau}$ is strictly invariant
under positive task-wise loss rescaling. -/
theorem hLambdaTau_rescaledLoss_log (lam τ a b : ℝ) {c : ι → ℝ} {L : ι → E → ℝ}
    (hL : ∀ i θ, 0 < L i θ) (hc : ∀ i, 0 < c i) (θ θ' : E) :
    hLambdaTau lam τ (transformedLoss (fun x ↦ a * Real.log x + b) (rescaledLoss c L)) θ θ' =
      hLambdaTau lam τ (transformedLoss (fun x ↦ a * Real.log x + b) L) θ θ' := by
  simp only [hLambdaTau_def, transformedLoss_rescaledLoss_log_sub a b hL hc]

omit [Nonempty ι] in
/-- Under $\psi(x) = a \ln x + b$, the smoothed and regularized surrogate $v_{\lambda,\tau}$ is
strictly invariant ($K = 0$) under positive task-wise loss rescaling. -/
theorem vLambdaTau_rescaledLoss_log (lam τ a b : ℝ) {c : ι → ℝ} {L : ι → E → ℝ}
    (hL : ∀ i θ, 0 < L i θ) (hc : ∀ i, 0 < c i) (θ : E) :
    vLambdaTau lam τ (transformedLoss (fun x ↦ a * Real.log x + b) (rescaledLoss c L)) θ =
      vLambdaTau lam τ (transformedLoss (fun x ↦ a * Real.log x + b) L) θ := by
  simp only [vLambdaTau_def, hLambdaTau_rescaledLoss_log lam τ a b hL hc]

/-- The regularized merit function $u_\lambda$ under $\psi(x) = a \ln x + b$ defines a
scale-invariant scalarization method. -/
theorem isScaleInvariantMethod_uLambda_log (lam a b : ℝ) :
    IsScaleInvariantMethod
      (fun L : ι → E → ℝ ↦ uLambda lam (transformedLoss (fun x ↦ a * Real.log x + b) L)) := by
  intro L hL _ c hc
  exact ⟨0, fun θ ↦ by simpa only [add_zero] using uLambda_rescaledLoss_log lam a b hL hc θ⟩

omit [Nonempty ι] in
/-- The smoothed surrogate objective $v_{\lambda,\tau}$ under $\psi(x) = a \ln x + b$ defines a
scale-invariant scalarization method. -/
theorem isScaleInvariantMethod_vLambdaTau_log (lam τ a b : ℝ) :
    IsScaleInvariantMethod
      (fun L : ι → E → ℝ ↦ vLambdaTau lam τ (transformedLoss (fun x ↦ a * Real.log x + b) L)) := by
  intro L hL _ c hc
  exact ⟨0, fun θ ↦ by simpa only [add_zero] using vLambdaTau_rescaledLoss_log lam τ a b hL hc θ⟩

end ConnectionsAndScaleInvariance

/-! ### Appendix A.3, Lemma A.1: Regularized merit function $u_\lambda$ -/

section RegularizedMeritLemma

variable {E : Type*} [NormedAddCommGroup E] {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The regularized merit function $u_\lambda(\theta)$ is nonnegative for every $\theta \in E$ and
$\lambda \in \mathbb{R}$. -/
theorem uLambda_nonneg (lam : ℝ) (Ltilde : ι → E → ℝ) (θ : E) :
    0 ≤ uLambda lam Ltilde θ := by
  by_cases hbdd : BddAbove (Set.range (uLambdaTerm lam Ltilde θ))
  · have : Nonempty E := ⟨θ⟩
    exact (uLambdaTerm_self lam Ltilde θ).symm.trans_le (le_ciSup hbdd θ)
  · rw [uLambda_def, iSup, csSup_of_not_bddAbove hbdd, Real.sSup_empty]

/-- Pointwise upper bound `uLambdaTerm lam Ltilde θ θ' ≤ uLambda lam Ltilde θ` when the range of
`uLambdaTerm lam Ltilde θ` is bounded above. -/
theorem le_uLambda {lam : ℝ} {Ltilde : ι → E → ℝ} {θ : E}
    (hbdd : BddAbove (Set.range (uLambdaTerm lam Ltilde θ))) (θ' : E) :
    uLambdaTerm lam Ltilde θ θ' ≤ uLambda lam Ltilde θ := by
  have : Nonempty E := ⟨θ⟩
  exact le_ciSup hbdd θ'

/-- When `uLambdaTerm lam Ltilde θ` is bounded above, $u_\lambda(\theta) = 0$ if and only if
`uLambdaTerm lam Ltilde θ θ' ≤ 0` for all $\theta' \in E$. -/
theorem uLambda_eq_zero_iff_forall_uLambdaTerm_nonpos {lam : ℝ} {Ltilde : ι → E → ℝ} {θ : E}
    (hbdd : BddAbove (Set.range (uLambdaTerm lam Ltilde θ))) :
    uLambda lam Ltilde θ = 0 ↔ ∀ θ', uLambdaTerm lam Ltilde θ θ' ≤ 0 := by
  have : Nonempty E := ⟨θ⟩
  exact ⟨fun h θ' ↦ h ▸ le_ciSup hbdd θ',
    fun h ↦ le_antisymm (ciSup_le h) (uLambda_nonneg lam Ltilde θ)⟩

/-- At $\lambda = 0$, $u_0(\theta) = 0$ if and only if $\theta$ is weakly Pareto optimal for
$\tilde{\mathcal{L}}$. -/
theorem uLambda_zero_eq_zero_iff_isWeaklyParetoOptimal {Ltilde : ι → E → ℝ} {θ : E}
    (hbdd : BddAbove (Set.range (uLambdaTerm 0 Ltilde θ))) :
    uLambda 0 Ltilde θ = 0 ↔ IsWeaklyParetoOptimal Ltilde θ := by
  rw [uLambda_eq_zero_iff_forall_uLambdaTerm_nonpos hbdd,
    isWeaklyParetoOptimal_iff_forall_exists_le]
  refine forall_congr' fun θ' ↦ ?_
  simp [uLambdaTerm_def]

/-- At $\lambda = 0$, for any strictly increasing transformation $\psi : \mathbb{R} \to \mathbb{R}$,
$u_0(\theta) = 0$ if and only if $\theta$ is weakly Pareto optimal for $L$. -/
theorem uLambda_zero_eq_zero_iff {ψ : ℝ → ℝ} {L : ι → E → ℝ} {θ : E}
    (hψ : StrictMono ψ) (hbdd : BddAbove (Set.range (uBarTerm ψ L θ))) :
    uLambda 0 (transformedLoss ψ L) θ = 0 ↔ IsWeaklyParetoOptimal L θ := by
  rw [uLambda_zero_eq_uBar]
  exact (isWeaklyParetoOptimal_iff_uBar_eq_zero hψ hbdd).symm

/-- At $\lambda = 0$, for any transformation $\psi$ strictly increasing on a domain $D$ containing
all task-loss values, $u_0(\theta) = 0$ if and only if $\theta$ is weakly Pareto optimal for $L$. -/
theorem uLambda_zero_eq_zero_iff_of_strictMonoOn {ψ : ℝ → ℝ} {D : Set ℝ}
    {L : ι → E → ℝ} {θ : E} (hψ : StrictMonoOn ψ D) (hL : ∀ i θ', L i θ' ∈ D)
    (hbdd : BddAbove (Set.range (uBarTerm ψ L θ))) :
    uLambda 0 (transformedLoss ψ L) θ = 0 ↔ IsWeaklyParetoOptimal L θ := by
  rw [uLambda_zero_eq_uBar]
  exact (isWeaklyParetoOptimal_iff_uBar_eq_zero_of_strictMonoOn hψ hL hbdd).symm

/-- If $\lambda \ge 0$ and $\theta$ is weakly Pareto optimal for $\tilde{\mathcal{L}}$, then
`uLambdaTerm lam Ltilde θ θ' ≤ 0` for all $\theta' \in E$. -/
theorem uLambdaTerm_nonpos_of_isWeaklyParetoOptimal {lam : ℝ} (hlam : 0 ≤ lam)
    {Ltilde : ι → E → ℝ} {θ : E} (hθ : IsWeaklyParetoOptimal Ltilde θ) (θ' : E) :
    uLambdaTerm lam Ltilde θ θ' ≤ 0 := by
  obtain ⟨i, hi⟩ := isWeaklyParetoOptimal_iff_forall_exists_le.mp hθ θ'
  exact (uLambdaTerm_le_sub hlam Ltilde θ θ' i).trans (sub_nonpos.mpr hi)

/-- If $\lambda \ge 0$ and $\theta$ is weakly Pareto optimal for $\tilde{\mathcal{L}}$, then
`uLambdaTerm lam Ltilde θ` is bounded above (by $0$). -/
theorem bddAbove_range_uLambdaTerm_of_isWeaklyParetoOptimal {lam : ℝ} (hlam : 0 ≤ lam)
    {Ltilde : ι → E → ℝ} {θ : E} (hθ : IsWeaklyParetoOptimal Ltilde θ) :
    BddAbove (Set.range (uLambdaTerm lam Ltilde θ)) :=
  ⟨0, by rintro _ ⟨θ', rfl⟩; exact uLambdaTerm_nonpos_of_isWeaklyParetoOptimal hlam hθ θ'⟩

/-- For $\lambda \ge 0$, if $\theta$ is weakly Pareto optimal for $\tilde{\mathcal{L}}$, then
$u_\lambda(\theta) = 0$. -/
theorem uLambda_eq_zero_of_isWeaklyParetoOptimal {lam : ℝ} (hlam : 0 ≤ lam)
    {Ltilde : ι → E → ℝ} {θ : E} (hθ : IsWeaklyParetoOptimal Ltilde θ) :
    uLambda lam Ltilde θ = 0 :=
  (uLambda_eq_zero_iff_forall_uLambdaTerm_nonpos
    (bddAbove_range_uLambdaTerm_of_isWeaklyParetoOptimal hlam hθ)).mpr
    (uLambdaTerm_nonpos_of_isWeaklyParetoOptimal hlam hθ)

/-- For $\lambda \ge 0$ and strictly increasing $\psi$, if $\theta$ is weakly Pareto optimal for
$L$, then $u_\lambda(\theta) = 0$ for the transformed losses $\psi \circ L$. -/
theorem uLambda_transformedLoss_eq_zero_of_isWeaklyParetoOptimal {lam : ℝ} (hlam : 0 ≤ lam)
    {ψ : ℝ → ℝ} {L : ι → E → ℝ} {θ : E} (hψ : StrictMono ψ) (hθ : IsWeaklyParetoOptimal L θ) :
    uLambda lam (transformedLoss ψ L) θ = 0 :=
  uLambda_eq_zero_of_isWeaklyParetoOptimal hlam
    ((isWeaklyParetoOptimal_transformedLoss_iff hψ).mpr hθ)

/-- Helper lemma: if $\delta \le K t$ for all $t \in (0, 1)$ where $K \ge 0$, then
$\delta \le 0$. -/
private lemma nonpos_of_le_mul_of_mem_Ioo {δ K : ℝ} (hK : 0 ≤ K)
    (h : ∀ t : ℝ, 0 < t → t < 1 → δ ≤ K * t) : δ ≤ 0 := by
  by_contra hδ_neg
  push Not at hδ_neg
  set t : ℝ := min (1 / 2) (δ / (2 * K + 1))
  have hdenom : 0 < 2 * K + 1 := by linarith
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ_neg hdenom)
  have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ht_le_div : t ≤ δ / (2 * K + 1) := min_le_right _ _
  have hmul : t * (2 * K + 1) ≤ δ := (le_div_iff₀ hdenom).mp ht_le_div
  have hKt : δ ≤ K * t := h t ht_pos ht_lt_one
  nlinarith

variable [NormedSpace ℝ E]

/-- For $\lambda > 0$, if $u_\lambda(\theta) = 0$ and each $\tilde{\mathcal{L}}_i$ is convex at
$\theta$, then $\theta$ is weakly Pareto optimal for $\tilde{\mathcal{L}}$. -/
theorem isWeaklyParetoOptimal_of_uLambda_eq_zero_of_convex {lam : ℝ} (hlam : 0 < lam)
    {Ltilde : ι → E → ℝ} {θ : E}
    (hbdd : BddAbove (Set.range (uLambdaTerm lam Ltilde θ)))
    (hconv : ∀ (i : ι) (θHat : E) (t : ℝ), 0 < t → t < 1 →
      Ltilde i ((1 - t) • θ + t • θHat) ≤ (1 - t) * Ltilde i θ + t * Ltilde i θHat)
    (hu : uLambda lam Ltilde θ = 0) :
    IsWeaklyParetoOptimal Ltilde θ := by
  have hterm := (uLambda_eq_zero_iff_forall_uLambdaTerm_nonpos hbdd).mp hu
  rw [isWeaklyParetoOptimal_iff_forall_exists_le]
  intro θHat
  set δ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ Ltilde i θ - Ltilde i θHat)
  have hδ_le : δ ≤ 0 := by
    refine nonpos_of_le_mul_of_mem_Ioo (K := (lam / 2) * ‖θ - θHat‖ ^ 2) (by positivity)
      fun t ht0 ht1 ↦ ?_
    set θt : E := (1 - t) • θ + t • θHat
    have hdiff : θ - θt = t • (θ - θHat) := by
      dsimp [θt]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hnorm : ‖θ - θt‖ ^ 2 = t ^ 2 * ‖θ - θHat‖ ^ 2 := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg ht0.le, mul_pow]
    have hinf : t * δ ≤
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ Ltilde i θ - Ltilde i θt) := by
      rw [Finset.le_inf'_iff]
      intro i _
      have hci := hconv i θHat t ht0 ht1
      have hδi : δ ≤ Ltilde i θ - Ltilde i θHat :=
        Finset.inf'_le (fun j ↦ Ltilde j θ - Ltilde j θHat) (Finset.mem_univ i)
      nlinarith
    have hut := hterm θt
    rw [uLambdaTerm_def, hnorm] at hut
    have hmul_le : t * δ ≤ t * ((lam / 2) * ‖θ - θHat‖ ^ 2 * t) := by linarith
    exact le_of_mul_le_mul_left hmul_le ht0
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j ↦ Ltilde j θ - Ltilde j θHat)
  exact ⟨i, by linarith⟩

/-- For $\lambda > 0$, if $u_\lambda(\theta) = 0$ and each $\tilde{\mathcal{L}}_i$ is globally
convex on `Set.univ`, then $\theta$ is weakly Pareto optimal for $\tilde{\mathcal{L}}$. -/
theorem isWeaklyParetoOptimal_of_uLambda_eq_zero_of_convexOn {lam : ℝ} (hlam : 0 < lam)
    {Ltilde : ι → E → ℝ} {θ : E}
    (hbdd : BddAbove (Set.range (uLambdaTerm lam Ltilde θ)))
    (hconv : ∀ i : ι, ConvexOn ℝ Set.univ (Ltilde i))
    (hu : uLambda lam Ltilde θ = 0) :
    IsWeaklyParetoOptimal Ltilde θ :=
  isWeaklyParetoOptimal_of_uLambda_eq_zero_of_convex hlam hbdd
    (fun i θHat t ht0 ht1 ↦ by
      simpa only [smul_eq_mul] using
        (hconv i).2 (mem_univ θ) (mem_univ θHat) (sub_nonneg.mpr ht1.le) ht0.le
          (sub_add_cancel 1 t))
    hu

/-- Full zero-level equivalence for $u_\lambda$ when $\lambda > 0$ and each
$\tilde{\mathcal{L}}_i$ is convex on `Set.univ`: $u_\lambda(\theta) = 0$ if and only if $\theta$
is weakly Pareto optimal for $\tilde{\mathcal{L}}$. -/
theorem lem_u_lambda_merit {lam : ℝ} (hlam : 0 < lam) {Ltilde : ι → E → ℝ} {θ : E}
    (hbdd : BddAbove (Set.range (uLambdaTerm lam Ltilde θ)))
    (hconv : ∀ i : ι, ConvexOn ℝ Set.univ (Ltilde i)) :
    uLambda lam Ltilde θ = 0 ↔ IsWeaklyParetoOptimal Ltilde θ :=
  ⟨isWeaklyParetoOptimal_of_uLambda_eq_zero_of_convexOn hlam hbdd hconv,
    uLambda_eq_zero_of_isWeaklyParetoOptimal hlam.le⟩

/-- Elementary logarithmic lower bound $1 - y / z \le \ln z - \ln y$ for $y, z > 0$. -/
private lemma one_sub_div_le_log_sub_log {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    1 - y / z ≤ Real.log z - Real.log y := by
  have h1 := Real.add_one_le_exp (Real.log (y / z))
  rw [Real.exp_log (div_pos hy hz), Real.log_div hy.ne' hz.ne'] at h1
  linarith

/-- For $\lambda > 0$, $a > 0$, and $\psi(x) = a \ln x + b$ on strictly positive task losses
$\mathcal{L}_i > 0$, if $u_\lambda(\theta) = 0$ and each original task loss $\mathcal{L}_i$ is
convex at $\theta$, then $\theta$ is weakly Pareto optimal for $L$. -/
theorem isWeaklyParetoOptimal_of_uLambda_eq_zero_of_convex_loss {lam a : ℝ} (hlam : 0 < lam)
    (ha : 0 < a) (b : ℝ) {L : ι → E → ℝ} {θ : E} (hL : ∀ i θ', 0 < L i θ')
    (hbdd : BddAbove (Set.range
      (uLambdaTerm lam (transformedLoss (fun x ↦ a * Real.log x + b) L) θ)))
    (hconv : ∀ (i : ι) (θHat : E) (t : ℝ), 0 < t → t < 1 →
      L i ((1 - t) • θ + t • θHat) ≤ (1 - t) * L i θ + t * L i θHat)
    (hu : uLambda lam (transformedLoss (fun x ↦ a * Real.log x + b) L) θ = 0) :
    IsWeaklyParetoOptimal L θ := by
  have hterm := (uLambda_eq_zero_iff_forall_uLambdaTerm_nonpos hbdd).mp hu
  rw [isWeaklyParetoOptimal_iff]
  rintro ⟨θHat, hlt⟩
  let c : ι → ℝ := fun i ↦ a * (L i θ - L i θHat) / L i θ
  set δ : ℝ := Finset.univ.inf' Finset.univ_nonempty c
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro i _
    have hsub : 0 < L i θ - L i θHat := sub_pos.mpr (hlt i)
    exact div_pos (mul_pos ha hsub) (hL i θ)
  have hδ_le : δ ≤ 0 := by
    refine nonpos_of_le_mul_of_mem_Ioo (K := (lam / 2) * ‖θ - θHat‖ ^ 2) (by positivity)
      fun t ht0 ht1 ↦ ?_
    set θt : E := (1 - t) • θ + t • θHat
    have hdiff : θ - θt = t • (θ - θHat) := by
      dsimp [θt]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hnorm : ‖θ - θt‖ ^ 2 = t ^ 2 * ‖θ - θHat‖ ^ 2 := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg ht0.le, mul_pow]
    have hinf : t * δ ≤ Finset.univ.inf' Finset.univ_nonempty (fun i ↦
        transformedLoss (fun x ↦ a * Real.log x + b) L i θ -
          transformedLoss (fun x ↦ a * Real.log x + b) L i θt) := by
      rw [Finset.le_inf'_iff]
      intro i _
      have hci := hconv i θHat t ht0 ht1
      have hlog := one_sub_div_le_log_sub_log (hL i θt) (hL i θ)
      have hdiv : 1 - L i θt / L i θ ≥ t * (L i θ - L i θHat) / L i θ := by
        rw [ge_iff_le, le_sub_iff_add_le, ← add_div, div_le_iff₀ (hL i θ)]
        linarith
      have hδi : δ ≤ c i := Finset.inf'_le c (Finset.mem_univ i)
      have hmul_a : a * (t * (L i θ - L i θHat) / L i θ) ≤
          a * (Real.log (L i θ) - Real.log (L i θt)) :=
        mul_le_mul_of_nonneg_left (hdiv.trans hlog) ha.le
      have htc : t * δ ≤ a * (t * (L i θ - L i θHat) / L i θ) := by
        calc
          t * δ ≤ t * c i := mul_le_mul_of_nonneg_left hδi ht0.le
          _ = a * (t * (L i θ - L i θHat) / L i θ) := by dsimp [c]; ring
      simpa only [transformedLoss_apply, add_sub_add_right_eq_sub, ← mul_sub] using
        htc.trans hmul_a
    have hut := hterm θt
    rw [uLambdaTerm_def, hnorm] at hut
    have hmul_le : t * δ ≤ t * ((lam / 2) * ‖θ - θHat‖ ^ 2 * t) := by linarith
    exact le_of_mul_le_mul_left hmul_le ht0
  linarith

end RegularizedMeritLemma

/-! ### Section 5.3, Proposition 5.5 & Equation (10): Bounded log-sum-exp approximation -/

section BoundedApproximation

variable {E : Type*} [NormedAddCommGroup E] {ι : Type*} [Fintype ι] [Nonempty ι]

private theorem log_card_nonneg : 0 ≤ Real.log (Fintype.card ι : ℝ) :=
  Real.log_nonneg (by exact_mod_cast Fintype.card_pos)

/-- Pointwise lower sandwich bound: for $\tau > 0$,
$-u_{\lambda,\text{term}}(\theta, \theta') \le h_{\lambda,\tau}(\theta, \theta')$. -/
theorem neg_uLambdaTerm_le_hLambdaTau (lam : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (Ltilde : ι → E → ℝ) (θ θ' : E) :
    -uLambdaTerm lam Ltilde θ θ' ≤ hLambdaTau lam τ Ltilde θ θ' := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i ↦ Ltilde i θ - Ltilde i θ')
  have hsingle : Real.exp ((Ltilde i₀ θ' - Ltilde i₀ θ) / τ) ≤
      ∑ i : ι, Real.exp ((Ltilde i θ' - Ltilde i θ) / τ) :=
    Finset.single_le_sum (f := fun i : ι ↦ Real.exp ((Ltilde i θ' - Ltilde i θ) / τ))
      (fun i _ ↦ Real.exp_nonneg _) (Finset.mem_univ i₀)
  have hlog := Real.log_le_log (Real.exp_pos _) hsingle
  rw [Real.log_exp] at hlog
  have hmul := (div_le_iff₀ hτ).mp hlog
  rw [uLambdaTerm_def, hLambdaTau_def, hi₀]
  linarith

/-- Pointwise upper sandwich bound: for $\tau > 0$,
$h_{\lambda,\tau}(\theta, \theta') \le
-u_{\lambda,\text{term}}(\theta, \theta') + \tau \ln |\iota|$. -/
theorem hLambdaTau_le_neg_uLambdaTerm_add (lam : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (Ltilde : ι → E → ℝ) (θ θ' : E) :
    hLambdaTau lam τ Ltilde θ θ' ≤
      -uLambdaTerm lam Ltilde θ θ' + τ * Real.log (Fintype.card ι : ℝ) := by
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ Ltilde i θ - Ltilde i θ')
  have hsum : (∑ i : ι, Real.exp ((Ltilde i θ' - Ltilde i θ) / τ)) ≤
      (Fintype.card ι : ℝ) * Real.exp (-m / τ) := by
    calc
      (∑ i : ι, Real.exp ((Ltilde i θ' - Ltilde i θ) / τ)) ≤
          ∑ _i : ι, Real.exp (-m / τ) := by
        refine Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr ?_
        refine div_le_div_of_nonneg_right ?_ hτ.le
        have hmi : m ≤ Ltilde i θ - Ltilde i θ' :=
          Finset.inf'_le (fun j ↦ Ltilde j θ - Ltilde j θ') (Finset.mem_univ i)
        linarith
      _ = (Fintype.card ι : ℝ) * Real.exp (-m / τ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have hsum_pos : 0 < ∑ i : ι, Real.exp ((Ltilde i θ' - Ltilde i θ) / τ) :=
    Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hlog := Real.log_le_log hsum_pos hsum
  rw [Real.log_mul hcard_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hτ.le
  have hτm : τ * (Real.log (Fintype.card ι : ℝ) + -m / τ) =
      -m + τ * Real.log (Fintype.card ι : ℝ) := by
    rw [mul_add, mul_div_cancel₀ (-m) hτ.ne']
    ring
  rw [hτm] at hmul
  rw [hLambdaTau_def, uLambdaTerm_def]
  change τ * Real.log (∑ i : ι, Real.exp ((Ltilde i θ' - Ltilde i θ) / τ)) +
      (lam / 2) * ‖θ - θ'‖ ^ 2 ≤
    -(m - (lam / 2) * ‖θ - θ'‖ ^ 2) + τ * Real.log (Fintype.card ι : ℝ)
  linarith

/-- For $\tau > 0$, `hLambdaTau lam τ Ltilde θ` is bounded below if and only if
`uLambdaTerm lam Ltilde θ` is bounded above. -/
theorem bddBelow_range_hLambdaTau_iff_bddAbove_uLambdaTerm {lam τ : ℝ} (hτ : 0 < τ)
    (Ltilde : ι → E → ℝ) (θ : E) :
    BddBelow (Set.range (hLambdaTau lam τ Ltilde θ)) ↔
      BddAbove (Set.range (uLambdaTerm lam Ltilde θ)) := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨τ * Real.log (Fintype.card ι : ℝ) - B, ?_⟩
    rintro _ ⟨θ', rfl⟩
    have h1 : B ≤ hLambdaTau lam τ Ltilde θ θ' := hB ⟨θ', rfl⟩
    have h2 := hLambdaTau_le_neg_uLambdaTerm_add lam hτ Ltilde θ θ'
    linarith
  · rintro ⟨A, hA⟩
    refine ⟨-A, ?_⟩
    rintro _ ⟨θ', rfl⟩
    have h1 : uLambdaTerm lam Ltilde θ θ' ≤ A := hA ⟨θ', rfl⟩
    have h2 := neg_uLambdaTerm_le_hLambdaTau lam hτ Ltilde θ θ'
    linarith

/-- Lower bound of the log-sum-exp surrogate sandwich: for $\tau > 0$,
$u_\lambda(\theta) - \tau \ln |\iota| \le v_{\lambda,\tau}(\theta)$. -/
theorem uLambda_sub_tau_log_le_vLambdaTau {lam τ : ℝ} (hτ : 0 < τ)
    (Ltilde : ι → E → ℝ) (θ : E) :
    uLambda lam Ltilde θ - τ * Real.log (Fintype.card ι : ℝ) ≤
      vLambdaTau lam τ Ltilde θ := by
  have : Nonempty E := ⟨θ⟩
  by_cases hbdd : BddAbove (Set.range (uLambdaTerm lam Ltilde θ))
  · have hbdd_h : BddBelow (Set.range (hLambdaTau lam τ Ltilde θ)) :=
      (bddBelow_range_hLambdaTau_iff_bddAbove_uLambdaTerm hτ Ltilde θ).mpr hbdd
    have hle : uLambda lam Ltilde θ ≤
        vLambdaTau lam τ Ltilde θ + τ * Real.log (Fintype.card ι : ℝ) := by
      rw [uLambda_def]
      refine ciSup_le fun θ' ↦ ?_
      have h1 : (⨅ θ'', hLambdaTau lam τ Ltilde θ θ'') ≤ hLambdaTau lam τ Ltilde θ θ' :=
        ciInf_le hbdd_h θ'
      have h2 := hLambdaTau_le_neg_uLambdaTerm_add lam hτ Ltilde θ θ'
      rw [vLambdaTau_def]
      linarith
    linarith
  · have hnot_h : ¬ BddBelow (Set.range (hLambdaTau lam τ Ltilde θ)) :=
      fun hh ↦ hbdd ((bddBelow_range_hLambdaTau_iff_bddAbove_uLambdaTerm hτ Ltilde θ).mp hh)
    rw [uLambda_def, iSup, csSup_of_not_bddAbove hbdd, Real.sSup_empty,
      vLambdaTau_def, iInf, csInf_of_not_bddBelow hnot_h, Real.sInf_empty, neg_zero, zero_sub,
      neg_nonpos]
    exact mul_nonneg hτ.le log_card_nonneg

/-- Upper bound of the log-sum-exp surrogate sandwich: for $\tau > 0$,
$v_{\lambda,\tau}(\theta) \le u_\lambda(\theta)$. -/
theorem vLambdaTau_le_uLambda {lam τ : ℝ} (hτ : 0 < τ)
    (Ltilde : ι → E → ℝ) (θ : E) :
    vLambdaTau lam τ Ltilde θ ≤ uLambda lam Ltilde θ := by
  have : Nonempty E := ⟨θ⟩
  by_cases hbdd : BddAbove (Set.range (uLambdaTerm lam Ltilde θ))
  · rw [vLambdaTau_def, neg_le]
    refine le_ciInf fun θ' ↦ ?_
    have h1 : uLambdaTerm lam Ltilde θ θ' ≤ uLambda lam Ltilde θ := le_ciSup hbdd θ'
    have h2 := neg_uLambdaTerm_le_hLambdaTau lam hτ Ltilde θ θ'
    linarith
  · have hnot_h : ¬ BddBelow (Set.range (hLambdaTau lam τ Ltilde θ)) :=
      fun hh ↦ hbdd ((bddBelow_range_hLambdaTau_iff_bddAbove_uLambdaTerm hτ Ltilde θ).mp hh)
    rw [uLambda_def, iSup, csSup_of_not_bddAbove hbdd, Real.sSup_empty,
      vLambdaTau_def, iInf, csInf_of_not_bddBelow hnot_h, Real.sInf_empty, neg_zero]

/-- Two-sided bounded approximation at $\lambda = 0$: for any $\tau > 0$ and $\theta \in E$,
$v_{0,\tau}(\theta) \le \bar{u}(\theta) \le v_{0,\tau}(\theta) + \tau \ln |\iota|$. -/
theorem prop_bounded_approx {τ : ℝ} (hτ : 0 < τ) (ψ : ℝ → ℝ) (L : ι → E → ℝ) (θ : E) :
    vLambdaTau 0 τ (transformedLoss ψ L) θ ≤ uBar ψ L θ ∧
      uBar ψ L θ ≤
        vLambdaTau 0 τ (transformedLoss ψ L) θ + τ * Real.log (Fintype.card ι : ℝ) := by
  rw [← uLambda_zero_eq_uBar]
  refine ⟨vLambdaTau_le_uLambda hτ (transformedLoss ψ L) θ, ?_⟩
  linarith [uLambda_sub_tau_log_le_vLambdaTau (lam := 0) hτ (transformedLoss ψ L) θ]

/-- Uniform approximation error bound: for $\tau > 0$,
$|v_{\lambda,\tau}(\theta) - u_\lambda(\theta)| \le \tau \ln |\iota|$. -/
theorem abs_vLambdaTau_sub_uLambda_le {lam τ : ℝ} (hτ : 0 < τ)
    (Ltilde : ι → E → ℝ) (θ : E) :
    |vLambdaTau lam τ Ltilde θ - uLambda lam Ltilde θ| ≤
      τ * Real.log (Fintype.card ι : ℝ) := by
  rw [abs_le]
  have h1 := uLambda_sub_tau_log_le_vLambdaTau (lam := lam) hτ Ltilde θ
  have h2 := vLambdaTau_le_uLambda (lam := lam) hτ Ltilde θ
  have h3 : 0 ≤ τ * Real.log (Fintype.card ι : ℝ) := mul_nonneg hτ.le log_card_nonneg
  constructor <;> linarith

/-- Uniform approximation error bound at $\lambda = 0$: for $\tau > 0$,
$|v_{0,\tau}(\theta) - \bar{u}(\theta)| \le \tau \ln |\iota|$. -/
theorem abs_vLambdaTau_zero_sub_uBar_le {τ : ℝ} (hτ : 0 < τ)
    (ψ : ℝ → ℝ) (L : ι → E → ℝ) (θ : E) :
    |vLambdaTau 0 τ (transformedLoss ψ L) θ - uBar ψ L θ| ≤
      τ * Real.log (Fintype.card ι : ℝ) := by
  rw [← uLambda_zero_eq_uBar]
  exact abs_vLambdaTau_sub_uLambda_le hτ (transformedLoss ψ L) θ

/-- As $\tau \to 0^+$, $v_{\lambda,\tau}(\theta)$ converges to $u_\lambda(\theta)$. -/
theorem tendsto_vLambdaTau_uLambda (lam : ℝ) (Ltilde : ι → E → ℝ) (θ : E) :
    Tendsto (fun τ : ℝ ↦ vLambdaTau lam τ Ltilde θ) (𝓝[>] 0) (𝓝 (uLambda lam Ltilde θ)) := by
  have hlow : Tendsto
      (fun τ : ℝ ↦ uLambda lam Ltilde θ - τ * Real.log (Fintype.card ι : ℝ))
      (𝓝[>] 0) (𝓝 (uLambda lam Ltilde θ)) := by
    have hid : Tendsto (fun τ : ℝ ↦ τ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.sub (hid.mul_const (Real.log (Fintype.card ι : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    exact uLambda_sub_tau_log_le_vLambdaTau hτ Ltilde θ
  · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    exact vLambdaTau_le_uLambda hτ Ltilde θ

/-- As $\tau \to 0^+$, $v_{0,\tau}(\theta)$ converges to $\bar{u}(\theta)$. -/
theorem tendsto_vLambdaTau_zero_uBar (ψ : ℝ → ℝ) (L : ι → E → ℝ) (θ : E) :
    Tendsto (fun τ : ℝ ↦ vLambdaTau 0 τ (transformedLoss ψ L) θ)
      (𝓝[>] 0) (𝓝 (uBar ψ L θ)) := by
  rw [← uLambda_zero_eq_uBar]
  exact tendsto_vLambdaTau_uLambda 0 (transformedLoss ψ L) θ

/-- For a strictly increasing transformation $\psi$, $\theta$ is weakly Pareto optimal for $L$ if
and only if $\lim_{\tau \to 0^+} v_{0,\tau}(\theta) = 0$. -/
theorem isWeaklyParetoOptimal_iff_tendsto_vLambdaTau_zero {ψ : ℝ → ℝ} {L : ι → E → ℝ} {θ : E}
    (hψ : StrictMono ψ) (hbdd : BddAbove (Set.range (uBarTerm ψ L θ))) :
    IsWeaklyParetoOptimal L θ ↔
      Tendsto (fun τ : ℝ ↦ vLambdaTau 0 τ (transformedLoss ψ L) θ) (𝓝[>] 0) (𝓝 0) := by
  rw [isWeaklyParetoOptimal_iff_uBar_eq_zero hψ hbdd]
  have ht := tendsto_vLambdaTau_zero_uBar ψ L θ
  exact ⟨fun h ↦ h ▸ ht, fun h0 ↦ tendsto_nhds_unique ht h0⟩

end BoundedApproximation

/-! ### Section 5.3, Proposition 5.4: Smooth approximation and $\lambda = 0$ counterexample -/

section SmoothApproximation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [Nonempty ι]

omit [InnerProductSpace ℝ E] in
/-- Consistency of the unregularized log-sum-exp smoothing approximation $v_{0,\tau}$ as
$\tau \to 0^+$. -/
theorem prop_smooth_approx_consistency (ψ : ℝ → ℝ) (L : ι → E → ℝ) (θ : E) :
    Tendsto (fun τ : ℝ ↦ vLambdaTau 0 τ (transformedLoss ψ L) θ)
      (𝓝[>] 0) (𝓝 (uBar ψ L θ)) :=
  tendsto_vLambdaTau_zero_uBar ψ L θ

/-- For every fixed inner parameter $\theta' \in E$ and $\tau > 0$, both
$\theta \mapsto h_{0,\tau}(\theta, \theta')$ and $\theta \mapsto -h_{0,\tau}(\theta, \theta')$ are
$(C + \alpha / \tau)$-smooth with $\tau$-independent constants $C = \max_i \zeta_i$ and
$\alpha = (\max_i \ell_i)^2$. -/
theorem prop_smooth_approx_hLambdaTau_zero {τ : ℝ} {ℓ ζ : ι → ℝ}
    {Ltilde : ι → E → ℝ} {gL : ι → E → E} (hτ : 0 < τ)
    (hℓ : ∀ i : ι, IsEllLipschitz (ℓ i) (Ltilde i))
    (hζ : ∀ i : ι, IsZetaSmooth (ζ i) (Ltilde i) (gL i)) (θ' : E) :
    IsZetaSmooth (maxParam ζ + maxParam ℓ ^ 2 / τ)
        (fun θ : E ↦ hLambdaTau 0 τ Ltilde θ θ')
        (fun θ : E ↦ gradThetaH 0 τ Ltilde gL θ θ') ∧
      IsZetaSmooth (maxParam ζ + maxParam ℓ ^ 2 / τ)
        (fun θ : E ↦ -hLambdaTau 0 τ Ltilde θ θ')
        (fun θ : E ↦ -gradThetaH 0 τ Ltilde gL θ θ') := by
  have hsmooth := isZetaSmooth_hLambdaTau_theta (lam := 0) hτ le_rfl hℓ hζ θ'
  have hparam : smoothnessParamH 0 τ ℓ ζ = maxParam ζ + maxParam ℓ ^ 2 / τ := by
    rw [smoothnessParamH_def]
    ring
  rw [hparam] at hsmooth
  exact ⟨hsmooth, hsmooth.neg⟩

end SmoothApproximation

section SmoothApproximationUnique

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Unique ι]

omit [InnerProductSpace ℝ E] in
/-- In the single-task case (`[Unique ι]`), $v_{0,\tau}(\theta)$ equals
$\tilde{\mathcal{L}}_{i_0}(\theta) - \inf_{\theta'} \tilde{\mathcal{L}}_{i_0}(\theta')$ whenever
the task loss is bounded below. -/
theorem vLambdaTau_zero_eq_sub_iInf_of_unique {τ : ℝ} (hτ : 0 < τ)
    {Ltilde : ι → E → ℝ} (hbdd : BddBelow (Set.range (Ltilde default))) (θ : E) :
    vLambdaTau 0 τ Ltilde θ = Ltilde default θ - ⨅ θ' : E, Ltilde default θ' := by
  have : Nonempty E := ⟨θ⟩
  have hfun : (fun θ' : E ↦ hLambdaTau 0 τ Ltilde θ θ') =
      fun θ' : E ↦ Ltilde default θ' - Ltilde default θ := by
    ext θ'
    simp [hLambdaTau_def, Unique.eq_default, Real.log_exp, mul_div_cancel₀ _ hτ.ne']
  have hbdd_sub : BddBelow (Set.range (fun θ' : E ↦ Ltilde default θ' - Ltilde default θ)) := by
    rcases hbdd with ⟨b, hb⟩
    refine ⟨b - Ltilde default θ, ?_⟩
    rintro _ ⟨θ', rfl⟩
    exact sub_le_sub_right (hb ⟨θ', rfl⟩) _
  have hiInf : (⨅ θ' : E, (Ltilde default θ' - Ltilde default θ)) =
      (⨅ θ' : E, Ltilde default θ') - Ltilde default θ := by
    refine le_antisymm ?_ (le_ciInf fun θ' ↦ sub_le_sub_right (ciInf_le hbdd θ') _)
    rw [le_sub_iff_add_le]
    refine le_ciInf fun θ' ↦ ?_
    have hle := ciInf_le hbdd_sub θ'
    linarith
  rw [vLambdaTau_def, hfun, hiInf]
  ring

/-- In the single-task case (`[Unique ι]`), if $\tilde{\mathcal{L}}$ is bounded below and
$\zeta$-smooth, then $v_{0,\tau}$ is globally $(C + \alpha / \tau)$-smooth with
$C = \max_i \zeta_i$ and $\alpha = (\max_i \ell_i)^2$. -/
theorem isZetaSmooth_vLambdaTau_zero_of_unique {τ : ℝ}
    {ζ : ι → ℝ} (ℓ : ι → ℝ) {Ltilde : ι → E → ℝ} {gL : ι → E → E} (hτ : 0 < τ)
    (hbdd : BddBelow (Set.range (Ltilde default)))
    (hζ : ∀ i : ι, IsZetaSmooth (ζ i) (Ltilde i) (gL i)) :
    IsZetaSmooth (maxParam ζ + maxParam ℓ ^ 2 / τ)
      (vLambdaTau 0 τ Ltilde) (gL default) := by
  have hcongr : vLambdaTau 0 τ Ltilde =
      fun θ : E ↦ Ltilde default θ - ⨅ θ' : E, Ltilde default θ' :=
    funext (vLambdaTau_zero_eq_sub_iInf_of_unique hτ hbdd)
  rw [hcongr]
  have h0 : IsZetaSmooth (ζ default)
      (fun θ : E ↦ Ltilde default θ - ⨅ θ' : E, Ltilde default θ') (gL default) :=
    (hζ default).sub_const _
  refine h0.mono ?_
  have h1 : ζ default ≤ maxParam ζ := le_maxParam ζ default
  have h2 : 0 ≤ maxParam ℓ ^ 2 / τ := div_nonneg (sq_nonneg _) hτ.le
  linarith

end SmoothApproximationUnique

section SmoothApproxCounterexample

/-! #### Two-task counterexample to differentiability of $v_{0,\tau}$ at $\lambda = 0$ -/

/-- Two-task positive trigonometric losses
$\mathcal{L}_0(\theta) = 1 + \sin^2 \theta$ and $\mathcal{L}_1(\theta) = 2 - \sin^2 \theta$
on $\mathbb{R}$. -/
def smoothApproxCounterLoss : Fin 2 → ℝ → ℝ :=
  ![fun θ ↦ 1 + Real.sin θ ^ 2, fun θ ↦ 2 - Real.sin θ ^ 2]

/-- Evaluation of `smoothApproxCounterLoss` on task $0$. -/
@[simp, grind =]
theorem smoothApproxCounterLoss_zero (θ : ℝ) :
    smoothApproxCounterLoss 0 θ = 1 + Real.sin θ ^ 2 := rfl

/-- Evaluation of `smoothApproxCounterLoss` on task $1$. -/
@[simp, grind =]
theorem smoothApproxCounterLoss_one (θ : ℝ) :
    smoothApproxCounterLoss 1 θ = 2 - Real.sin θ ^ 2 := rfl

/-- Log-transformed two-task counterexample losses
$\tilde{\mathcal{L}}_i(\theta) = \ln \mathcal{L}_i(\theta)$. -/
noncomputable def smoothApproxCounterLtilde : Fin 2 → ℝ → ℝ :=
  transformedLoss Real.log smoothApproxCounterLoss

/-- Derivative fields of `smoothApproxCounterLtilde`:
$\nabla \tilde{\mathcal{L}}_0(\theta) = \sin(2\theta) / (1 + \sin^2\theta)$ and
$\nabla \tilde{\mathcal{L}}_1(\theta) = -\sin(2\theta) / (2 - \sin^2\theta)$. -/
noncomputable def smoothApproxCounterGrad : Fin 2 → ℝ → ℝ :=
  ![fun θ ↦ Real.sin (2 * θ) / (1 + Real.sin θ ^ 2),
    fun θ ↦ -Real.sin (2 * θ) / (2 - Real.sin θ ^ 2)]

/-- Each task loss in `smoothApproxCounterLoss` is bounded below by $1$. -/
theorem one_le_smoothApproxCounterLoss (i : Fin 2) (θ : ℝ) :
    1 ≤ smoothApproxCounterLoss i θ := by
  revert i
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [smoothApproxCounterLoss_zero]; linarith [sq_nonneg (Real.sin θ)]
  · rw [smoothApproxCounterLoss_one]; linarith [Real.sin_sq_le_one θ]

/-- Each task loss in `smoothApproxCounterLoss` is bounded above by $2$. -/
theorem smoothApproxCounterLoss_le_two (i : Fin 2) (θ : ℝ) :
    smoothApproxCounterLoss i θ ≤ 2 := by
  revert i
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [smoothApproxCounterLoss_zero]; linarith [Real.sin_sq_le_one θ]
  · rw [smoothApproxCounterLoss_one]; linarith [sq_nonneg (Real.sin θ)]

/-- Strict positivity of `smoothApproxCounterLoss`. -/
theorem smoothApproxCounterLoss_pos (i : Fin 2) (θ : ℝ) :
    0 < smoothApproxCounterLoss i θ :=
  zero_lt_one.trans_le (one_le_smoothApproxCounterLoss i θ)

/-- Lower boundedness of `smoothApproxCounterLoss`. -/
theorem bddBelow_range_smoothApproxCounterLoss (i : Fin 2) :
    BddBelow (Set.range (smoothApproxCounterLoss i)) :=
  ⟨1, by rintro _ ⟨θ, rfl⟩; exact one_le_smoothApproxCounterLoss i θ⟩

private lemma hasDerivAt_sin_sq (θ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.sin x ^ 2) (Real.sin (2 * θ)) θ := by
  have h := (Real.hasDerivAt_sin θ).pow 2
  refine h.congr_deriv ?_
  rw [Real.sin_two_mul]
  ring

private lemma hasDerivAt_smoothApproxCounterLtilde (i : Fin 2) (θ : ℝ) :
    HasDerivAt (smoothApproxCounterLtilde i) (smoothApproxCounterGrad i θ) θ := by
  fin_cases i
  · change HasDerivAt (fun x : ℝ ↦ Real.log (1 + Real.sin x ^ 2))
      (Real.sin (2 * θ) / (1 + Real.sin θ ^ 2)) θ
    have hpos : 1 + Real.sin θ ^ 2 ≠ 0 := by linarith [sq_nonneg (Real.sin θ)]
    exact ((hasDerivAt_sin_sq θ).const_add 1).log hpos
  · change HasDerivAt (fun x : ℝ ↦ Real.log (2 - Real.sin x ^ 2))
      (-Real.sin (2 * θ) / (2 - Real.sin θ ^ 2)) θ
    have hpos : 2 - Real.sin θ ^ 2 ≠ 0 := by linarith [Real.sin_sq_le_one θ]
    exact ((hasDerivAt_sin_sq θ).const_sub 2).log hpos

private lemma hasFDerivAt_of_hasDerivAt_real {f : ℝ → ℝ} {d θ : ℝ}
    (hd : HasDerivAt f d θ) : HasFDerivAt f (innerSL ℝ d) θ :=
  hd.hasFDerivAt.congr_fderiv (by ext; simp)

private lemma norm_smoothApproxCounterGrad_le_one (i : Fin 2) (θ : ℝ) :
    ‖smoothApproxCounterGrad i θ‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  fin_cases i
  · change |Real.sin (2 * θ) / (1 + Real.sin θ ^ 2)| ≤ 1
    have hden : 1 ≤ 1 + Real.sin θ ^ 2 := by linarith [sq_nonneg (Real.sin θ)]
    have hden_pos : 0 < 1 + Real.sin θ ^ 2 := by linarith
    rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
    exact (Real.abs_sin_le_one (2 * θ)).trans hden
  · change |-Real.sin (2 * θ) / (2 - Real.sin θ ^ 2)| ≤ 1
    have hden : 1 ≤ 2 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_le_one θ]
    have hden_pos : 0 < 2 - Real.sin θ ^ 2 := by linarith
    rw [abs_div, abs_neg, abs_of_pos hden_pos, div_le_one hden_pos]
    exact (Real.abs_sin_le_one (2 * θ)).trans hden

/-- Each task in `smoothApproxCounterLtilde` is globally $1$-Lipschitz continuous. -/
theorem isEllLipschitz_smoothApproxCounterLtilde (i : Fin 2) :
    IsEllLipschitz 1 (smoothApproxCounterLtilde i) := by
  refine ⟨zero_le_one, fun θ₁ θ₂ ↦ ?_⟩
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
    (fun θ _ ↦ (hasDerivAt_smoothApproxCounterLtilde i θ).differentiableAt)
    (fun θ _ ↦ by
      rw [(hasDerivAt_smoothApproxCounterLtilde i θ).deriv]
      exact norm_smoothApproxCounterGrad_le_one i θ)
    convex_univ (mem_univ θ₂) (mem_univ θ₁)
  simpa only [Real.norm_eq_abs] using hmvt

private lemma hasDerivAt_sin_two_mul (θ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.sin (2 * x)) (2 * Real.cos (2 * θ)) θ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 θ := by
    simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
  have h2 := (Real.hasDerivAt_sin (2 * θ)).comp θ h1
  refine h2.congr_deriv (by ring)

private lemma exists_hasDerivAt_smoothApproxCounterGrad_bound (i : Fin 2) (θ : ℝ) :
    ∃ d : ℝ, HasDerivAt (smoothApproxCounterGrad i) d θ ∧ ‖d‖ ≤ 5 := by
  fin_cases i
  · have hden : 1 ≤ 1 + Real.sin θ ^ 2 := by linarith [sq_nonneg (Real.sin θ)]
    have hden2 : 1 + Real.sin θ ^ 2 ≤ 2 := by linarith [Real.sin_sq_le_one θ]
    have hden_pos : 0 < 1 + Real.sin θ ^ 2 := by linarith
    have hd := (hasDerivAt_sin_two_mul θ).div
      ((hasDerivAt_sin_sq θ).const_add 1) hden_pos.ne'
    refine ⟨_, hd, ?_⟩
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hden_pos),
      div_le_iff₀ (sq_pos_of_pos hden_pos)]
    have hsq1 : (1 : ℝ) ≤ (1 + Real.sin θ ^ 2) ^ 2 := by nlinarith
    have htri : |2 * Real.cos (2 * θ) * (1 + Real.sin θ ^ 2) -
        Real.sin (2 * θ) * Real.sin (2 * θ)| ≤ 5 := by
      have hc := Real.abs_cos_le_one (2 * θ)
      have hs : Real.sin (2 * θ) * Real.sin (2 * θ) ≤ 1 := by
        simpa only [sq] using Real.sin_sq_le_one (2 * θ)
      have hs0 : 0 ≤ Real.sin (2 * θ) * Real.sin (2 * θ) := mul_self_nonneg _
      rw [abs_le] at hc ⊢
      constructor <;> nlinarith
    nlinarith
  · have hden : 1 ≤ 2 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_le_one θ]
    have hden2 : 2 - Real.sin θ ^ 2 ≤ 2 := by linarith [sq_nonneg (Real.sin θ)]
    have hden_pos : 0 < 2 - Real.sin θ ^ 2 := by linarith
    have hd := (hasDerivAt_sin_two_mul θ).neg.div
      ((hasDerivAt_sin_sq θ).const_sub 2) hden_pos.ne'
    refine ⟨_, hd, ?_⟩
    dsimp only [Pi.neg_apply]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hden_pos),
      div_le_iff₀ (sq_pos_of_pos hden_pos)]
    have hsq1 : (1 : ℝ) ≤ (2 - Real.sin θ ^ 2) ^ 2 := by nlinarith
    have htri : |-(2 * Real.cos (2 * θ)) * (2 - Real.sin θ ^ 2) -
        -Real.sin (2 * θ) * -Real.sin (2 * θ)| ≤ 5 := by
      have hc := Real.abs_cos_le_one (2 * θ)
      have hs : Real.sin (2 * θ) * Real.sin (2 * θ) ≤ 1 := by
        simpa only [sq] using Real.sin_sq_le_one (2 * θ)
      have hs0 : 0 ≤ Real.sin (2 * θ) * Real.sin (2 * θ) := mul_self_nonneg _
      rw [abs_le] at hc ⊢
      constructor <;> nlinarith
    nlinarith

/-- Each task in `smoothApproxCounterLtilde` is globally $5$-smooth with gradient
`smoothApproxCounterGrad i`. -/
theorem isZetaSmooth_smoothApproxCounterLtilde (i : Fin 2) :
    IsZetaSmooth 5 (smoothApproxCounterLtilde i) (smoothApproxCounterGrad i) := by
  refine ⟨by norm_num,
    fun θ ↦ hasFDerivAt_of_hasDerivAt_real (hasDerivAt_smoothApproxCounterLtilde i θ),
    fun θ₁ θ₂ ↦ ?_⟩
  exact Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
    (fun θ _ ↦ by
      obtain ⟨d, hd, _⟩ := exists_hasDerivAt_smoothApproxCounterGrad_bound i θ
      exact hd.differentiableAt)
    (fun θ _ ↦ by
      obtain ⟨d, hd, hbd⟩ := exists_hasDerivAt_smoothApproxCounterGrad_bound i θ
      rwa [hd.deriv])
    convex_univ (mem_univ θ₂) (mem_univ θ₁)

/-- Each task in `smoothApproxCounterLtilde` is globally $5$-weakly convex. -/
theorem isMuWeaklyConvex_smoothApproxCounterLtilde (i : Fin 2) :
    IsMuWeaklyConvex 5 (smoothApproxCounterLtilde i) :=
  (isZetaSmooth_smoothApproxCounterLtilde i).isMuWeaklyConvex

/-- Explicit formula for $h_{0,1}(\theta, \theta')$ on the two-task counterexample:
$h_{0,1}(\theta, \theta') = \ln\bigl(\frac{1 + \sin^2\theta'}{1 + \sin^2\theta} +
\frac{2 - \sin^2\theta'}{2 - \sin^2\theta}\bigr)$. -/
theorem hLambdaTau_zero_one_smoothApproxCounterLtilde (θ θ' : ℝ) :
    hLambdaTau 0 1 smoothApproxCounterLtilde θ θ' =
      Real.log ((1 + Real.sin θ' ^ 2) / (1 + Real.sin θ ^ 2) +
        (2 - Real.sin θ' ^ 2) / (2 - Real.sin θ ^ 2)) := by
  have h0 : 0 < 1 + Real.sin θ ^ 2 := by linarith [sq_nonneg (Real.sin θ)]
  have h0' : 0 < 1 + Real.sin θ' ^ 2 := by linarith [sq_nonneg (Real.sin θ')]
  have h1 : 0 < 2 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_le_one θ]
  have h1' : 0 < 2 - Real.sin θ' ^ 2 := by linarith [Real.sin_sq_le_one θ']
  simp only [hLambdaTau_def, Fin.sum_univ_two, smoothApproxCounterLtilde, transformedLoss_apply,
    smoothApproxCounterLoss_zero, smoothApproxCounterLoss_one, div_one, zero_div, zero_mul,
    add_zero, one_mul]
  rw [← Real.log_div h0'.ne' h0.ne', ← Real.log_div h1'.ne' h1.ne',
    Real.exp_log (div_pos h0' h0), Real.exp_log (div_pos h1' h1)]

/-- When $\sin^2\theta \le 1/2$, the inner minimum of $h_{0,1}(\theta, \theta')$ is attained at
$\theta' = 0$, giving $v_{0,1}(\theta) = -\ln\bigl(\frac{1}{1 + \sin^2\theta} +
\frac{2}{2 - \sin^2\theta}\bigr)$. -/
theorem vLambdaTau_zero_one_smoothApproxCounterLtilde_of_sin_sq_le_half {θ : ℝ}
    (hs : Real.sin θ ^ 2 ≤ 1 / 2) :
    vLambdaTau 0 1 smoothApproxCounterLtilde θ =
      -Real.log (1 / (1 + Real.sin θ ^ 2) + 2 / (2 - Real.sin θ ^ 2)) := by
  set s : ℝ := Real.sin θ ^ 2
  have hs0 : 0 < 1 + s := by linarith [sq_nonneg (Real.sin θ)]
  have hs1 : 0 < 2 - s := by linarith [Real.sin_sq_le_one θ]
  have hmin : ∀ θ' : ℝ,
      hLambdaTau 0 1 smoothApproxCounterLtilde θ 0 ≤
        hLambdaTau 0 1 smoothApproxCounterLtilde θ θ' := fun θ' ↦ by
    rw [hLambdaTau_zero_one_smoothApproxCounterLtilde θ 0,
      hLambdaTau_zero_one_smoothApproxCounterLtilde θ θ']
    simp only [Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, sub_zero]
    refine Real.log_le_log (by positivity) ?_
    set y : ℝ := Real.sin θ' ^ 2
    have hy0 : 0 ≤ y := sq_nonneg _
    have hdiff : (1 + y) / (1 + s) + (2 - y) / (2 - s) - (1 / (1 + s) + 2 / (2 - s)) =
        y * (1 - 2 * s) / ((1 + s) * (2 - s)) := by
      field_simp [hs0.ne', hs1.ne']
      ring
    have hnonneg : 0 ≤ y * (1 - 2 * s) / ((1 + s) * (2 - s)) :=
      div_nonneg (mul_nonneg hy0 (by linarith)) (mul_pos hs0 hs1).le
    linarith
  have hbdd : BddBelow (Set.range (hLambdaTau 0 1 smoothApproxCounterLtilde θ)) :=
    ⟨hLambdaTau 0 1 smoothApproxCounterLtilde θ 0, by rintro _ ⟨θ', rfl⟩; exact hmin θ'⟩
  have hiInf : (⨅ θ' : ℝ, hLambdaTau 0 1 smoothApproxCounterLtilde θ θ') =
      hLambdaTau 0 1 smoothApproxCounterLtilde θ 0 :=
    le_antisymm (ciInf_le hbdd 0) (le_ciInf hmin)
  rw [vLambdaTau_def, hiInf, hLambdaTau_zero_one_smoothApproxCounterLtilde θ 0]
  simp [s]

/-- When $1/2 \le \sin^2\theta$, the inner minimum of $h_{0,1}(\theta, \theta')$ is attained at
$\theta' = \pi / 2$, giving $v_{0,1}(\theta) = -\ln\bigl(\frac{2}{1 + \sin^2\theta} +
\frac{1}{2 - \sin^2\theta}\bigr)$. -/
theorem vLambdaTau_zero_one_smoothApproxCounterLtilde_of_half_le_sin_sq {θ : ℝ}
    (hs : 1 / 2 ≤ Real.sin θ ^ 2) :
    vLambdaTau 0 1 smoothApproxCounterLtilde θ =
      -Real.log (2 / (1 + Real.sin θ ^ 2) + 1 / (2 - Real.sin θ ^ 2)) := by
  set s : ℝ := Real.sin θ ^ 2
  have hs0 : 0 < 1 + s := by linarith [sq_nonneg (Real.sin θ)]
  have hs1 : 0 < 2 - s := by linarith [Real.sin_sq_le_one θ]
  have hmin : ∀ θ' : ℝ,
      hLambdaTau 0 1 smoothApproxCounterLtilde θ (Real.pi / 2) ≤
        hLambdaTau 0 1 smoothApproxCounterLtilde θ θ' := fun θ' ↦ by
    rw [hLambdaTau_zero_one_smoothApproxCounterLtilde θ (Real.pi / 2),
      hLambdaTau_zero_one_smoothApproxCounterLtilde θ θ']
    simp only [Real.sin_pi_div_two, one_pow]
    refine Real.log_le_log (by positivity) ?_
    set y : ℝ := Real.sin θ' ^ 2
    have hy1 : y ≤ 1 := Real.sin_sq_le_one θ'
    have hdiff : (1 + y) / (1 + s) + (2 - y) / (2 - s) -
        ((1 + 1) / (1 + s) + (2 - 1) / (2 - s)) =
        (1 - y) * (2 * s - 1) / ((1 + s) * (2 - s)) := by
      field_simp [hs0.ne', hs1.ne']
      ring
    have hnonneg : 0 ≤ (1 - y) * (2 * s - 1) / ((1 + s) * (2 - s)) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_pos hs0 hs1).le
    linarith
  have hbdd : BddBelow (Set.range (hLambdaTau 0 1 smoothApproxCounterLtilde θ)) :=
    ⟨hLambdaTau 0 1 smoothApproxCounterLtilde θ (Real.pi / 2),
      by rintro _ ⟨θ', rfl⟩; exact hmin θ'⟩
  have hiInf : (⨅ θ' : ℝ, hLambdaTau 0 1 smoothApproxCounterLtilde θ θ') =
      hLambdaTau 0 1 smoothApproxCounterLtilde θ (Real.pi / 2) :=
    le_antisymm (ciInf_le hbdd (Real.pi / 2)) (le_ciInf hmin)
  rw [vLambdaTau_def, hiInf, hLambdaTau_zero_one_smoothApproxCounterLtilde θ (Real.pi / 2)]
  simp [s]
  norm_num

private lemma sin_sq_eq_half_sub_cos_two_mul (θ : ℝ) :
    Real.sin θ ^ 2 = (1 - Real.cos (2 * θ)) / 2 := by
  have h1 := Real.cos_two_mul θ
  have h2 := Real.sin_sq_add_cos_sq θ
  linarith

private lemma sin_sq_pi_div_four : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
  rw [sin_sq_eq_half_sub_cos_two_mul,
    show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  norm_num

private lemma sin_sq_le_half_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (Real.pi / 4)) :
    Real.sin θ ^ 2 ≤ 1 / 2 := by
  rcases hθ with ⟨h0, h1⟩
  have hcos : 0 ≤ Real.cos (2 * θ) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  linarith [sin_sq_eq_half_sub_cos_two_mul θ]

private lemma half_le_sin_sq_of_mem_Icc {θ : ℝ}
    (hθ : θ ∈ Set.Icc (Real.pi / 4) (Real.pi / 2)) :
    1 / 2 ≤ Real.sin θ ^ 2 := by
  rcases hθ with ⟨h0, h1⟩
  have hcos : 0 ≤ Real.cos (Real.pi - 2 * θ) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  rw [Real.cos_pi_sub] at hcos
  linarith [sin_sq_eq_half_sub_cos_two_mul θ]

private lemma hasDerivAt_const_div {g : ℝ → ℝ} {g' θ : ℝ} (c : ℝ)
    (hg : HasDerivAt g g' θ) (hne : g θ ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ c / g x) (-c * g' / g θ ^ 2) θ :=
  ((hasDerivAt_const θ c).div hg hne).congr_deriv (by ring)

private lemma hasDerivAt_leftBranch_pi_div_four :
    HasDerivAt
      (fun θ : ℝ ↦ -Real.log (1 / (1 + Real.sin θ ^ 2) + 2 / (2 - Real.sin θ ^ 2)))
      (-2 / 9) (Real.pi / 4) := by
  have hsin : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ 2) 1 (Real.pi / 4) := by
    have h := hasDerivAt_sin_sq (Real.pi / 4)
    rwa [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two] at h
  have h1 : HasDerivAt (fun θ : ℝ ↦ 1 + Real.sin θ ^ 2) 1 (Real.pi / 4) :=
    hsin.const_add 1
  have h2 : HasDerivAt (fun θ : ℝ ↦ 2 - Real.sin θ ^ 2) (-1) (Real.pi / 4) := by
    simpa using hsin.const_sub 2
  have hv1 : 1 + Real.sin (Real.pi / 4) ^ 2 = 3 / 2 := by
    rw [sin_sq_pi_div_four]; norm_num
  have hv2 : 2 - Real.sin (Real.pi / 4) ^ 2 = 3 / 2 := by
    rw [sin_sq_pi_div_four]; norm_num
  have hq1 := hasDerivAt_const_div 1 h1 (by linarith)
  have hq2 := hasDerivAt_const_div 2 h2 (by linarith)
  have hsum : HasDerivAt
      (fun θ : ℝ ↦ 1 / (1 + Real.sin θ ^ 2) + 2 / (2 - Real.sin θ ^ 2))
      (-1 * 1 / (1 + Real.sin (Real.pi / 4) ^ 2) ^ 2 +
        -2 * -1 / (2 - Real.sin (Real.pi / 4) ^ 2) ^ 2) (Real.pi / 4) :=
    hq1.add hq2
  have hval : 1 / (1 + Real.sin (Real.pi / 4) ^ 2) +
      2 / (2 - Real.sin (Real.pi / 4) ^ 2) = 2 := by
    rw [hv1, hv2]; norm_num
  have hlog := (hsum.log (by linarith)).neg
  refine hlog.congr_deriv ?_
  rw [hv1, hv2]
  norm_num

private lemma hasDerivAt_rightBranch_pi_div_four :
    HasDerivAt
      (fun θ : ℝ ↦ -Real.log (2 / (1 + Real.sin θ ^ 2) + 1 / (2 - Real.sin θ ^ 2)))
      (2 / 9) (Real.pi / 4) := by
  have hsin : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ 2) 1 (Real.pi / 4) := by
    have h := hasDerivAt_sin_sq (Real.pi / 4)
    rwa [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two] at h
  have h1 : HasDerivAt (fun θ : ℝ ↦ 1 + Real.sin θ ^ 2) 1 (Real.pi / 4) :=
    hsin.const_add 1
  have h2 : HasDerivAt (fun θ : ℝ ↦ 2 - Real.sin θ ^ 2) (-1) (Real.pi / 4) := by
    simpa using hsin.const_sub 2
  have hv1 : 1 + Real.sin (Real.pi / 4) ^ 2 = 3 / 2 := by
    rw [sin_sq_pi_div_four]; norm_num
  have hv2 : 2 - Real.sin (Real.pi / 4) ^ 2 = 3 / 2 := by
    rw [sin_sq_pi_div_four]; norm_num
  have hq1 := hasDerivAt_const_div 2 h1 (by linarith)
  have hq2 := hasDerivAt_const_div 1 h2 (by linarith)
  have hsum : HasDerivAt
      (fun θ : ℝ ↦ 2 / (1 + Real.sin θ ^ 2) + 1 / (2 - Real.sin θ ^ 2))
      (-2 * 1 / (1 + Real.sin (Real.pi / 4) ^ 2) ^ 2 +
        -1 * -1 / (2 - Real.sin (Real.pi / 4) ^ 2) ^ 2) (Real.pi / 4) :=
    hq1.add hq2
  have hval : 2 / (1 + Real.sin (Real.pi / 4) ^ 2) +
      1 / (2 - Real.sin (Real.pi / 4) ^ 2) = 2 := by
    rw [hv1, hv2]; norm_num
  have hlog := (hsum.log (by linarith)).neg
  refine hlog.congr_deriv ?_
  rw [hv1, hv2]
  norm_num

/-- Counterexample showing that at $\lambda = 0$, the unregularized log-sum-exp surrogate
$v_{0,\tau}$ is not differentiable on $\mathbb{R}$ for $m = 2$, even though the task losses
`smoothApproxCounterLtilde` are infinitely differentiable, strictly positive, lower-bounded,
$1$-Lipschitz, $5$-smooth, and $5$-weakly convex: at $\theta = \pi / 4$, the left derivative is
$-2/9$ whereas the right derivative is $2/9$. -/
theorem not_differentiableAt_vLambdaTau_zero_counterexample :
    ¬ DifferentiableAt ℝ (vLambdaTau 0 1 smoothApproxCounterLtilde) (Real.pi / 4) := by
  intro hdiff
  set d : ℝ := deriv (vLambdaTau 0 1 smoothApproxCounterLtilde) (Real.pi / 4)
  have hd : HasDerivAt (vLambdaTau 0 1 smoothApproxCounterLtilde) d (Real.pi / 4) :=
    hdiff.hasDerivAt
  set s₁ : Set ℝ := Set.Icc 0 (Real.pi / 4)
  set s₂ : Set ℝ := Set.Icc (Real.pi / 4) (Real.pi / 2)
  have hmem₁ : Real.pi / 4 ∈ s₁ := ⟨by positivity, le_rfl⟩
  have hmem₂ : Real.pi / 4 ∈ s₂ := ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have huniq₁ : UniqueDiffWithinAt ℝ s₁ (Real.pi / 4) :=
    uniqueDiffOn_Icc (by positivity : (0 : ℝ) < Real.pi / 4) (Real.pi / 4) hmem₁
  have huniq₂ : UniqueDiffWithinAt ℝ s₂ (Real.pi / 4) :=
    uniqueDiffOn_Icc (by linarith [Real.pi_pos] : Real.pi / 4 < Real.pi / 2) (Real.pi / 4) hmem₂
  have hleft_v : HasDerivWithinAt
      (fun θ : ℝ ↦ -Real.log (1 / (1 + Real.sin θ ^ 2) + 2 / (2 - Real.sin θ ^ 2)))
      d s₁ (Real.pi / 4) :=
    hd.hasDerivWithinAt.congr
      (fun θ hθ ↦ (vLambdaTau_zero_one_smoothApproxCounterLtilde_of_sin_sq_le_half
        (sin_sq_le_half_of_mem_Icc hθ)).symm)
      (vLambdaTau_zero_one_smoothApproxCounterLtilde_of_sin_sq_le_half
        (sin_sq_le_half_of_mem_Icc hmem₁)).symm
  have hright_v : HasDerivWithinAt
      (fun θ : ℝ ↦ -Real.log (2 / (1 + Real.sin θ ^ 2) + 1 / (2 - Real.sin θ ^ 2)))
      d s₂ (Real.pi / 4) :=
    hd.hasDerivWithinAt.congr
      (fun θ hθ ↦ (vLambdaTau_zero_one_smoothApproxCounterLtilde_of_half_le_sin_sq
        (half_le_sin_sq_of_mem_Icc hθ)).symm)
      (vLambdaTau_zero_one_smoothApproxCounterLtilde_of_half_le_sin_sq
        (half_le_sin_sq_of_mem_Icc hmem₂)).symm
  have hd₁ : d = -2 / 9 :=
    (hleft_v.derivWithin huniq₁).symm.trans
      (hasDerivAt_leftBranch_pi_div_four.hasDerivWithinAt.derivWithin huniq₁)
  have hd₂ : d = 2 / 9 :=
    (hright_v.derivWithin huniq₂).symm.trans
      (hasDerivAt_rightBranch_pi_div_four.hasDerivWithinAt.derivWithin huniq₂)
  linarith

end SmoothApproxCounterexample

/-! ### Section 5.3, Proposition 5.7: Pareto optimality properties of $v_{\lambda,\tau}$ -/

section SurrogateParetoProperties

variable {E : Type*} [NormedAddCommGroup E] {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Lower bound for $v_{\lambda,\tau}$: for any $\tau > 0$ and $\theta \in E$,
$v_{\lambda,\tau}(\theta) \ge -\tau \ln |\iota|$. -/
theorem theov_lower_bound {lam τ : ℝ} (hτ : 0 < τ) (Ltilde : ι → E → ℝ) (θ : E) :
    -(τ * Real.log (Fintype.card ι : ℝ)) ≤ vLambdaTau lam τ Ltilde θ := by
  have h1 := uLambda_sub_tau_log_le_vLambdaTau (lam := lam) hτ Ltilde θ
  have h2 := uLambda_nonneg lam Ltilde θ
  linarith

/-- Necessity of $v_{\lambda,\tau}(\theta) \le 0$ for weak Pareto optimality: if $\lambda \ge 0$,
$\tau > 0$, and $\theta$ is weakly Pareto optimal for $\tilde{\mathcal{L}}$, then
$v_{\lambda,\tau}(\theta) \le 0$. -/
theorem theov_necessity_Ltilde {lam τ : ℝ} (hlam : 0 ≤ lam) (hτ : 0 < τ)
    {Ltilde : ι → E → ℝ} {θ : E} (hθ : IsWeaklyParetoOptimal Ltilde θ) :
    vLambdaTau lam τ Ltilde θ ≤ 0 :=
  (vLambdaTau_le_uLambda hτ Ltilde θ).trans_eq
    (uLambda_eq_zero_of_isWeaklyParetoOptimal hlam hθ)

/-- Necessity of $v_{\lambda,\tau}(\theta) \le 0$ for weak Pareto optimality under a strictly
increasing transformation $\psi$: if $\lambda \ge 0$, $\tau > 0$, and $\theta$ is weakly Pareto
optimal for $L$, then $v_{\lambda,\tau}(\theta) \le 0$ for $\psi \circ L$. -/
theorem theov_necessity {lam τ : ℝ} (hlam : 0 ≤ lam) (hτ : 0 < τ)
    {ψ : ℝ → ℝ} {L : ι → E → ℝ} {θ : E} (hψ : StrictMono ψ) (hθ : IsWeaklyParetoOptimal L θ) :
    vLambdaTau lam τ (transformedLoss ψ L) θ ≤ 0 :=
  theov_necessity_Ltilde hlam hτ ((isWeaklyParetoOptimal_transformedLoss_iff hψ).mpr hθ)

/-- Necessity of $v_{\lambda,\tau}(\theta) \le 0$ for weak Pareto optimality under a
transformation $\psi$ strictly increasing on a domain $D$ containing all task-loss values. -/
theorem theov_necessity_of_strictMonoOn {lam τ : ℝ} (hlam : 0 ≤ lam) (hτ : 0 < τ)
    {ψ : ℝ → ℝ} {D : Set ℝ} {L : ι → E → ℝ} {θ : E}
    (hψ : StrictMonoOn ψ D) (hL : ∀ i θ', L i θ' ∈ D) (hθ : IsWeaklyParetoOptimal L θ) :
    vLambdaTau lam τ (transformedLoss ψ L) θ ≤ 0 :=
  theov_necessity_Ltilde hlam hτ
    ((isWeaklyParetoOptimal_transformedLoss_iff_of_strictMonoOn hψ hL).mpr hθ)

/-- Approximate sufficiency at $\lambda = 0$: if $\tau > 0$ and $v_{0,\tau}(\theta) \le 0$, then
$\theta$ is $(\tau \ln |\iota|)$-weakly Pareto optimal for $\tilde{\mathcal{L}}$. -/
theorem theov_approx_sufficiency {τ : ℝ} (hτ : 0 < τ)
    {Ltilde : ι → E → ℝ} {θ : E}
    (hbdd : BddAbove (Set.range (uLambdaTerm 0 Ltilde θ)))
    (hv : vLambdaTau 0 τ Ltilde θ ≤ 0) :
    IsEpsWeaklyParetoOptimal (τ * Real.log (Fintype.card ι : ℝ)) Ltilde θ := by
  have hu : uLambda 0 Ltilde θ ≤ τ * Real.log (Fintype.card ι : ℝ) := by
    have h1 := uLambda_sub_tau_log_le_vLambdaTau (lam := 0) hτ Ltilde θ
    linarith
  rw [isEpsWeaklyParetoOptimal_iff_forall_exists_le]
  intro θHat
  have hterm : uLambdaTerm 0 Ltilde θ θHat ≤ τ * Real.log (Fintype.card ι : ℝ) :=
    (le_uLambda hbdd θHat).trans hu
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j ↦ Ltilde j θ - Ltilde j θHat)
  rw [uLambdaTerm_def, hi] at hterm
  exact ⟨i, by linarith⟩

/-- Multiplicative ratio form of approximate sufficiency at $\lambda = 0$ under $\psi = \ln$ on
strictly positive task losses $\mathcal{L}_i > 0$: if $\tau > 0$ and $v_{0,\tau}(\theta) \le 0$,
then no $\hat{\theta}$ achieves
$\mathcal{L}_i(\hat{\theta}) < |\iota|^{-\tau} \mathcal{L}_i(\theta)$ simultaneously across all
tasks $i$. -/
theorem theov_approx_sufficiency_log_ratio {τ : ℝ} (hτ : 0 < τ)
    {L : ι → E → ℝ} {θ : E} (hL : ∀ i θ', 0 < L i θ')
    (hbdd : BddAbove (Set.range (uBarTerm Real.log L θ)))
    (hv : vLambdaTau 0 τ (transformedLoss Real.log L) θ ≤ 0) :
    ¬ ∃ θHat : E, ∀ i : ι, L i θHat < (Fintype.card ι : ℝ) ^ (-τ) * L i θ := by
  have heps := theov_approx_sufficiency hτ
    (bddAbove_range_uLambdaTerm_of_bddAbove_uBarTerm le_rfl hbdd) hv
  rw [isEpsWeaklyParetoOptimal_iff] at heps
  rintro ⟨θHat, hlt⟩
  apply heps
  refine ⟨θHat, fun i ↦ ?_⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hrpow_pos : 0 < (Fintype.card ι : ℝ) ^ (-τ) := Real.rpow_pos_of_pos hcard_pos (-τ)
  have hlog := Real.log_lt_log (hL i θHat) (hlt i)
  rw [Real.log_mul hrpow_pos.ne' (hL i θ).ne', Real.log_rpow hcard_pos] at hlog
  rw [transformedLoss_apply, transformedLoss_apply]
  linarith

variable [NormedSpace ℝ E]

/-- Sufficiency under convexity for $\lambda > 0$: if $\tau > 0$,
$v_{\lambda,\tau}(\theta) \le -\tau \ln |\iota|$, and each $\tilde{\mathcal{L}}_i$ is convex at
$\theta$, then $\theta$ is weakly Pareto optimal for $\tilde{\mathcal{L}}$. -/
theorem theov_sufficiency_convex_Ltilde {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ)
    {Ltilde : ι → E → ℝ} {θ : E}
    (hbdd : BddAbove (Set.range (uLambdaTerm lam Ltilde θ)))
    (hconv : ∀ (i : ι) (θHat : E) (t : ℝ), 0 < t → t < 1 →
      Ltilde i ((1 - t) • θ + t • θHat) ≤ (1 - t) * Ltilde i θ + t * Ltilde i θHat)
    (hv : vLambdaTau lam τ Ltilde θ ≤ -(τ * Real.log (Fintype.card ι : ℝ))) :
    IsWeaklyParetoOptimal Ltilde θ := by
  have hu0 : uLambda lam Ltilde θ = 0 := by
    have h1 := uLambda_sub_tau_log_le_vLambdaTau (lam := lam) hτ Ltilde θ
    have h2 := uLambda_nonneg lam Ltilde θ
    linarith
  exact isWeaklyParetoOptimal_of_uLambda_eq_zero_of_convex hlam hbdd hconv hu0

/-- Sufficiency under convex transformed losses for $\lambda > 0$: if $\tau > 0$, $\psi$ is
strictly increasing, $v_{\lambda,\tau}(\theta) \le -\tau \ln |\iota|$, and each
$\tilde{\mathcal{L}}_i = \psi \circ \mathcal{L}_i$ is convex at $\theta$, then $\theta$ is weakly
Pareto optimal for $L$. -/
theorem theov_sufficiency_convex_transformed {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ)
    {ψ : ℝ → ℝ} {L : ι → E → ℝ} {θ : E} (hψ : StrictMono ψ)
    (hbdd : BddAbove (Set.range (uLambdaTerm lam (transformedLoss ψ L) θ)))
    (hconv : ∀ (i : ι) (θHat : E) (t : ℝ), 0 < t → t < 1 →
      transformedLoss ψ L i ((1 - t) • θ + t • θHat) ≤
        (1 - t) * transformedLoss ψ L i θ + t * transformedLoss ψ L i θHat)
    (hv : vLambdaTau lam τ (transformedLoss ψ L) θ ≤
      -(τ * Real.log (Fintype.card ι : ℝ))) :
    IsWeaklyParetoOptimal L θ :=
  (isWeaklyParetoOptimal_transformedLoss_iff hψ).mp
    (theov_sufficiency_convex_Ltilde hlam hτ hbdd hconv hv)

/-- Sufficiency under convex original task losses $\mathcal{L}_i$ with
$\psi(x) = a \ln x + b$ ($a > 0$) and $\lambda > 0$: if $\tau > 0$,
$v_{\lambda,\tau}(\theta) \le -\tau \ln |\iota|$, and each $\mathcal{L}_i$ is convex at $\theta$,
then $\theta$ is weakly Pareto optimal for $L$. -/
theorem theov_sufficiency_convex_loss {lam τ a : ℝ} (hlam : 0 < lam) (hτ : 0 < τ)
    (ha : 0 < a) (b : ℝ) {L : ι → E → ℝ} {θ : E} (hL : ∀ i θ', 0 < L i θ')
    (hbdd : BddAbove (Set.range
      (uLambdaTerm lam (transformedLoss (fun x ↦ a * Real.log x + b) L) θ)))
    (hconv : ∀ (i : ι) (θHat : E) (t : ℝ), 0 < t → t < 1 →
      L i ((1 - t) • θ + t • θHat) ≤ (1 - t) * L i θ + t * L i θHat)
    (hv : vLambdaTau lam τ (transformedLoss (fun x ↦ a * Real.log x + b) L) θ ≤
      -(τ * Real.log (Fintype.card ι : ℝ))) :
    IsWeaklyParetoOptimal L θ := by
  have hu0 : uLambda lam (transformedLoss (fun x ↦ a * Real.log x + b) L) θ = 0 := by
    have h1 := uLambda_sub_tau_log_le_vLambdaTau (lam := lam) hτ
      (transformedLoss (fun x ↦ a * Real.log x + b) L) θ
    have h2 := uLambda_nonneg lam (transformedLoss (fun x ↦ a * Real.log x + b) L) θ
    linarith
  exact isWeaklyParetoOptimal_of_uLambda_eq_zero_of_convex_loss hlam ha b hL hbdd hconv hu0

end SurrogateParetoProperties

section ApproxSuffCounterexample

/-! #### Counterexample to the literal original-loss tolerance claim in Proposition 5.7(3) -/

/-- Smooth bounded strictly positive two-task losses $\mathcal{L}_0(\theta) = \mathcal{L}_1(\theta)
= 8 + 2 \sin \theta \in [6, 10]$ on $\mathbb{R}$. -/
noncomputable def approxSuffCounterLoss : Fin 2 → ℝ → ℝ :=
  fun _ θ ↦ 8 + 2 * Real.sin θ

/-- Counterexample to the literal original-loss implication in the proof of Proposition 5.7(3)
(`SIMS.tex:1289, 2278-2280`): under $\psi = \ln$, $\tau = 1$, and $m = 2$, the smooth bounded
strictly positive losses $\mathcal{L}_i(\theta) = 8 + 2 \sin \theta \in [6, 10]$ satisfy
$v_{0,1}(\pi/2) \le 0$, yet $\theta = \pi / 2$ is not $(\tau \ln 2)$-weakly Pareto optimal in
the original loss space (witnessed by $\hat{\theta} = -\pi/2$, where
$\mathcal{L}_i(-\pi/2) = 6 < 10 - \ln 2 = \mathcal{L}_i(\pi/2) - \tau \ln 2$). The sharp
scale-invariant conclusion is `theov_approx_sufficiency` in transformed loss space and
`theov_approx_sufficiency_log_ratio` in multiplicative ratio form. -/
theorem not_isEpsWeaklyParetoOptimal_orig_loss_counterexample :
    (∀ i θ, 6 ≤ approxSuffCounterLoss i θ) ∧
    (∀ i θ, 0 < approxSuffCounterLoss i θ) ∧
    vLambdaTau 0 1 (transformedLoss Real.log approxSuffCounterLoss) (Real.pi / 2) ≤ 0 ∧
    ¬ IsEpsWeaklyParetoOptimal (1 * Real.log (Fintype.card (Fin 2) : ℝ))
        approxSuffCounterLoss (Real.pi / 2) := by
  have hge6 : ∀ (i : Fin 2) (θ : ℝ), 6 ≤ approxSuffCounterLoss i θ := fun _ θ ↦ by
    dsimp [approxSuffCounterLoss]; linarith [Real.neg_one_le_sin θ]
  have hpos : ∀ (i : Fin 2) (θ : ℝ), 0 < approxSuffCounterLoss i θ := fun i θ ↦ by
    linarith [hge6 i θ]
  refine ⟨hge6, hpos, ?_, ?_⟩
  · have hlower : ∀ θ' : ℝ,
        0 ≤ hLambdaTau 0 1 (transformedLoss Real.log approxSuffCounterLoss) (Real.pi / 2) θ' := by
      intro θ'
      rw [hLambdaTau_def, Fin.sum_univ_two]
      simp only [transformedLoss_apply, approxSuffCounterLoss, Real.sin_pi_div_two, mul_one,
        div_one, zero_div, zero_mul, add_zero, one_mul]
      have h6 : (0 : ℝ) < 8 + 2 * Real.sin θ' := by linarith [Real.neg_one_le_sin θ']
      have h10 : (0 : ℝ) < (8 + 2 : ℝ) := by norm_num
      rw [← Real.log_div h6.ne' h10.ne', Real.exp_log (div_pos h6 h10)]
      refine Real.log_nonneg ?_
      have hs : (6 : ℝ) ≤ 8 + 2 * Real.sin θ' := by linarith [Real.neg_one_le_sin θ']
      have hd : (6 : ℝ) / (8 + 2) ≤ (8 + 2 * Real.sin θ') / (8 + 2) :=
        div_le_div_of_nonneg_right hs (by norm_num)
      linarith
    rw [vLambdaTau_def, neg_nonpos]
    exact le_ciInf hlower
  · rw [isEpsWeaklyParetoOptimal_iff, not_not]
    refine ⟨-(Real.pi / 2), fun _ ↦ ?_⟩
    simp only [approxSuffCounterLoss, Real.sin_neg, Real.sin_pi_div_two, Fintype.card_fin,
      Nat.cast_ofNat, one_mul]
    have hlog2 : Real.log 2 < 2 := by
      have h1 : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    linarith

end ApproxSuffCounterexample

end Papers.arxiv_2609_12599
