module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Milz, Alexander Shapiro, Enlu
   Zhou, "Stochastic Optimal Control with Side Information and Bayesian Learning",
   arXiv:2602.22047 (v2), https://arxiv.org/abs/2602.22047. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22047.GaussianRegressionExample

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# First-Order Sensitivity of Discounted Return and Policy Bellman Measurability

Formalization of Section 4.2 preliminaries of Johannes Milz, Alexander Shapiro, and Enlu Zhou,
*Stochastic Optimal Control with Side Information and Bayesian Learning* (`arXiv:2602.22047v2`).

## Main declarations

* `Papers.arxiv_2602_22047.closedLoopState`, `Papers.arxiv_2602_22047.discountedReturnTrunc`,
  `Papers.arxiv_2602_22047.discountedReturn`, `Papers.arxiv_2602_22047.cumScore`,
  `Papers.arxiv_2602_22047.sensitivityTerm`: closed-loop state trajectory, truncated and
  infinite-horizon discounted returns $W_T^{\pi^*}(x_1, \eta_1)$ and $W^{\pi^*}(x_1, \eta_1)$,
  cumulative score $S_{\theta, T}$, and sensitivity integrand $H_\theta(x_1, \eta_1)$.
* `Papers.arxiv_2602_22047.optValue_eq_policyValue_at_thetaStar`: $V^* = V_{\theta^*}^{\pi^*}$
  under correct specification and optimality of $\pi^*$.
* `Papers.arxiv_2602_22047.measurable_bellmanActionVal_policy`: measurability of the
  fixed-policy Bellman evaluation $x \mapsto [\mathcal{T}_q^\pi V](x, h)$.
* `Papers.arxiv_2602_22047.sqrt_density_abs_sub_le`,
  `Papers.arxiv_2602_22047.density_le_of_score_sq_dom`,
  `Papers.arxiv_2602_22047.norm_gradient_density_le_of_score_sq_dom`,
  `Papers.arxiv_2602_22047.exists_density_dom_closedBall_half`,
  `Papers.arxiv_2602_22047.exists_grad_density_dom_closedBall_half`: $L^2$-Hellinger
  differentiation bounds and integrable dominating envelopes on
  $\overline{B}_{\epsilon/2}(\theta^*)$ from Assumption 4.2(i)--(ii).
* `Papers.arxiv_2602_22047.integral_scoreVec_mul_density_eq_zero`: zero conditional score
  $\mathbb{E}_{\xi \sim f(\cdot \mid h, \theta)}[s(\xi \mid h, \theta)] = 0$ on
  $B_{\epsilon/2}(\theta^*)$.
* `Papers.arxiv_2602_22047.finiteClosedLoopState`,
  `Papers.arxiv_2602_22047.finiteDiscountedReturn`,
  `Papers.arxiv_2602_22047.contextCylinderWeight`,
  `Papers.arxiv_2602_22047.integral_finiteHorizon_paramProcessLaw`: finite-horizon product
  expansion under $\mathbb{P}_\theta$.

## Source correspondence

Corresponds to `ContextBayes-arXiv-v2.tex` (`arXiv:2602.22047v2`):
* `\label{assume:infinite-horizon-2}` (lines 1238--1262): $L^2$-Hellinger differentiation bounds
  and `integral_scoreVec_mul_density_eq_zero`.
* `\label{funcW}` (line 1326), line 1359: `closedLoopState`, `discountedReturn`, `cumScore`,
  `optValue_eq_policyValue_at_thetaStar`, `integral_finiteHorizon_paramProcessLaw`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_22047

/-! ### 1. Closed-Loop Trajectory, Discounted Return, Cumulative Score, and Sensitivity -/

section TrajectoryAndSensitivity

variable {dX dU dXi dTheta : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
  {X : Set (EuclideanSpace ℝ (Fin dX))}
  {U : Set (EuclideanSpace ℝ (Fin dU))}
  {Xi : Set (EuclideanSpace ℝ (Fin dXi))}

/-- Closed-loop state trajectory $x_0 = x_1$, $x_{t+1} = F(x_t, \pi(x_t, \eta_t), \xi_t)$
under stationary policy $\pi : \mathcal{X} \times \mathcal{H} \to \mathcal{U}$ along path
$\omega = \{(\xi_t, \eta_t)\}_{t \ge 0}$. -/
def closedLoopState
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (pi : X → H → U) (x₁ : X)
    (ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H) : ℕ → X
  | 0 => x₁
  | t + 1 =>
    let xt := closedLoopState F hF pi x₁ ω t
    nextState (Xi := Xi) F hF xt (pi xt (ω t).2) (ω t).1

omit [Fintype H] [DecidableEq H] in
@[simp]
lemma closedLoopState_zero
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (pi : X → H → U) (x₁ : X)
    (ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H) :
    closedLoopState (Xi := Xi) F hF pi x₁ ω 0 = x₁ := rfl

omit [Fintype H] [DecidableEq H] in
@[simp]
lemma closedLoopState_succ
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (pi : X → H → U) (x₁ : X)
    (ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H) (t : ℕ) :
    closedLoopState (Xi := Xi) F hF pi x₁ ω (t + 1) =
      nextState (Xi := Xi) F hF (closedLoopState (Xi := Xi) F hF pi x₁ ω t)
        (pi (closedLoopState (Xi := Xi) F hF pi x₁ ω t) (ω t).2) (ω t).1 := rfl

/-- Finite-horizon $T$-stage discounted return
$W_T^\pi(x_1, \eta_1) = \sum_{t=0}^{T-1} \gamma^t c(x_t, \pi(x_t, \eta_t), \xi_t)$. -/
def discountedReturnTrunc
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (pi : X → H → U) (γ : ℝ) (x₁ : X) (T : ℕ)
    (ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H) : ℝ :=
  ∑ t ∈ Finset.range T,
    γ ^ t *
      let xt := closedLoopState (Xi := Xi) F hF pi x₁ ω t
      c xt.1 (pi xt (ω t).2).1 (ω t).1

omit [Fintype H] [DecidableEq H] in
/-- Definitional unfolding of `discountedReturnTrunc`. -/
lemma discountedReturnTrunc_def
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (pi : X → H → U) (γ : ℝ) (x₁ : X) (T : ℕ)
    (ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H) :
    discountedReturnTrunc (Xi := Xi) c F hF pi γ x₁ T ω =
      ∑ t ∈ Finset.range T,
        γ ^ t *
          let xt := closedLoopState (Xi := Xi) F hF pi x₁ ω t
          c xt.1 (pi xt (ω t).2).1 (ω t).1 := rfl

/-- Infinite-horizon discounted return
$W^\pi(x_1, \eta_1) = \sum_{t=0}^\infty \gamma^t c(x_t, \pi(x_t, \eta_t), \xi_t)$. -/
def discountedReturn
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (pi : X → H → U) (γ : ℝ) (x₁ : X)
    (ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H) : ℝ :=
  ∑' t : ℕ,
    γ ^ t *
      let xt := closedLoopState (Xi := Xi) F hF pi x₁ ω t
      c xt.1 (pi xt (ω t).2).1 (ω t).1

omit [Fintype H] [DecidableEq H] in
/-- Definitional unfolding of `discountedReturn`. -/
lemma discountedReturn_def
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (pi : X → H → U) (γ : ℝ) (x₁ : X)
    (ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H) :
    discountedReturn (Xi := Xi) c F hF pi γ x₁ ω =
      ∑' t : ℕ,
        γ ^ t *
          let xt := closedLoopState (Xi := Xi) F hF pi x₁ ω t
          c xt.1 (pi xt (ω t).2).1 (ω t).1 := rfl

/-- Cumulative score up to stage $T$:
$S_{\theta, T} = \sum_{t=0}^{T-1} s(\xi_t \mid \eta_t, \theta)$. -/
def cumScore
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (θ : EuclideanSpace ℝ (Fin dTheta)) (T : ℕ)
    (ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H) :
    EuclideanSpace ℝ (Fin dTheta) :=
  ∑ t ∈ Finset.range T, scoreVec f (ω t).2 θ (ω t).1

omit [Fintype H] [DecidableEq H] in
/-- Definitional unfolding of `cumScore`. -/
lemma cumScore_def
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (θ : EuclideanSpace ℝ (Fin dTheta)) (T : ℕ)
    (ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H) :
    cumScore f θ T ω = ∑ t ∈ Finset.range T, scoreVec f (ω t).2 θ (ω t).1 := rfl

/-- Sensitivity integrand $H_\theta(x_1, \eta_1) = \sum_{t=0}^\infty \gamma^t
c(x_t, \pi^*(x_t, \eta_t), \xi_t) S_{\theta, t+1}$ (eq. 1276). -/
def sensitivityTerm
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (piStar : X → H → U) (γ : ℝ) (x₁ : X) (θ : EuclideanSpace ℝ (Fin dTheta))
    (ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H) :
    EuclideanSpace ℝ (Fin dTheta) :=
  ∑' t : ℕ,
    (γ ^ t *
      let xt := closedLoopState (Xi := Xi) F hF piStar x₁ ω t
      c xt.1 (piStar xt (ω t).2).1 (ω t).1) •
      cumScore f θ (t + 1) ω

omit [Fintype H] [DecidableEq H] in
/-- Definitional unfolding of `sensitivityTerm`. -/
lemma sensitivityTerm_def
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (piStar : X → H → U) (γ : ℝ) (x₁ : X) (θ : EuclideanSpace ℝ (Fin dTheta))
    (ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H) :
    sensitivityTerm (Xi := Xi) c F hF f piStar γ x₁ θ ω =
      ∑' t : ℕ,
        (γ ^ t *
          let xt := closedLoopState (Xi := Xi) F hF piStar x₁ ω t
          c xt.1 (piStar xt (ω t).2).1 (ω t).1) •
          cumScore f θ (t + 1) ω := rfl

omit [DecidableEq H] in
/-- Under correct specification $f(\cdot \mid h, \theta^*) = q(\cdot \mid h)$, if $\pi^*$ attains
the Bellman infimum in `\eqref{bell-inf}`, then $V^* = V_{\theta^*}^{\pi^*}$ on
$\mathcal{X} \times \mathcal{H}$ (line 1072). -/
theorem optValue_eq_policyValue_at_thetaStar
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hXi : MeasurableSet Xi)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (hU : U.Nonempty)
    (hT_meas : ∀ V : BoundedContextFun X H, ∀ h : H,
      Measurable fun x : X ↦ ⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ V x h u)
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)} (hthetaStar : thetaStar ∈ Theta)
    (hcs : ∀ h, ∀ ξ ∈ Xi, f h thetaStar ξ = q h ξ)
    (piStar : X → H → U)
    (hpiStar : ∀ x h,
      bellmanActionVal (Xi := Xi) c F hF varpi q γ
        (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas)
        x h (piStar x h) =
      ⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ
        (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas) x h u)
    (hpol_meas : ∀ V : BoundedContextFun X H, ∀ h : H,
      Measurable fun x : X ↦
        bellmanActionVal (Xi := Xi) c F hF varpi (fun h' ξ ↦ f h' thetaStar ξ) γ V x h
          (piStar x h)) :
    optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas =
      policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas
        piStar hthetaStar hpol_meas := by
  set VStar := optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas
  have hcontr := contractingWith_policyBellmanOp
    c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas piStar hthetaStar hpol_meas
  have hfp_star : Function.IsFixedPt
      (policyBellmanOp (Xi := Xi) c F hF varpi hw f hf γ C hγ₀ hC piStar hthetaStar hpol_meas)
      VStar := by
    ext d
    rw [policyBellmanOp_apply]
    have h_eq_action :
        bellmanActionVal (Xi := Xi) c F hF varpi (fun h' ξ ↦ f h' thetaStar ξ)
          γ VStar d.as.1 d.as.2 (piStar d.as.1 d.as.2) =
        bellmanActionVal (Xi := Xi) c F hF varpi q γ VStar d.as.1 d.as.2
          (piStar d.as.1 d.as.2) := by
      simp only [bellmanActionVal_def]
      refine setIntegral_congr_fun hXi fun ξ hξ ↦ ?_
      rw [hcs d.as.2 ξ hξ]
    rw [h_eq_action, hpiStar d.as.1 d.as.2]
    have hfix : (bellmanOp (Xi := Xi) c F hF varpi hw q hq γ C hγ₀ hC hU hT_meas VStar).1 d =
        VStar.1 d := by
      rw [bellmanOp_optValue]
    simpa only [bellmanOp_apply] using hfix
  have hdist_le : dist VStar
      (policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas
        piStar hthetaStar hpol_meas) ≤
      γ * dist VStar
        (policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas
          piStar hthetaStar hpol_meas) := by
    conv_lhs =>
      rw [← hfp_star, ← policyBellmanOp_policyValue
        c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas piStar hthetaStar hpol_meas]
    exact hcontr.dist_le_mul VStar _
  have hnn : 0 ≤ dist VStar
      (policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas
        piStar hthetaStar hpol_meas) := dist_nonneg
  exact dist_eq_zero.mp (by nlinarith)

end TrajectoryAndSensitivity

/-! ### 2. Measurability of Policy-Evaluated Bellman Action Value -/

section PolicyBellmanMeasurability

variable {dX dU dXi : ℕ} {H : Type*} [Fintype H]
  {X : Set (EuclideanSpace ℝ (Fin dX))}
  {U : Set (EuclideanSpace ℝ (Fin dU))}
  {Xi : Set (EuclideanSpace ℝ (Fin dXi))}

/-- Measurability of $x \mapsto [\mathcal{T}_q^\pi V](x, h)$ for a measurable policy $\pi$ under
jointly measurable cost $c$ and transition dynamics $F$ and measurable conditional density $q$. -/
lemma measurable_bellmanActionVal_policy
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hc_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ c p.1 p.2.1 p.2.2))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi)
    (varpi : Matrix H H ℝ)
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hq_meas : ∀ h : H, Measurable (q h))
    (γ : ℝ) (pi : X → H → U)
    (hpi_meas : ∀ h : H, Measurable (fun x : X ↦ (pi x h).1))
    (V : BoundedContextFun X H) (h : H) :
    Measurable fun x : X ↦ bellmanActionVal (Xi := Xi) c F hF varpi q γ V x h (pi x h) := by
  classical
  have hpi_x : Measurable fun p : X × EuclideanSpace ℝ (Fin dXi) ↦ (pi p.1 h).1 :=
    (hpi_meas h).comp measurable_fst
  have htriple : Measurable fun p : X × EuclideanSpace ℝ (Fin dXi) ↦
      (p.1.1, (pi p.1 h).1, p.2) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk (hpi_x.prodMk measurable_snd)
  have hc_prod : Measurable fun p : X × EuclideanSpace ℝ (Fin dXi) ↦
      c p.1.1 (pi p.1 h).1 p.2 :=
    hc_joint.comp htriple
  have hF_prod : Measurable fun p : X × EuclideanSpace ℝ (Fin dXi) ↦
      F p.1.1 (pi p.1 h).1 p.2 :=
    hF_joint.comp htriple
  have hnext_meas : Measurable fun p : X × EuclideanSpace ℝ (Fin dXi) ↦
      nextState (Xi := Xi) F hF p.1 (pi p.1 h) p.2 := by
    have heq : (fun p : X × EuclideanSpace ℝ (Fin dXi) ↦
        nextState (Xi := Xi) F hF p.1 (pi p.1 h) p.2) =
        fun p ↦ if hξ : p.2 ∈ Xi then
          ⟨F p.1.1 (pi p.1 h).1 p.2, hF _ p.1.2 _ (pi p.1 h).2 _ hξ⟩ else p.1 := by
      ext p; simp only [nextState_def]
    rw [heq]
    have hset : MeasurableSet {p : X × EuclideanSpace ℝ (Fin dXi) | p.2 ∈ Xi} :=
      measurable_snd hXi
    have hsub : Measurable (fun p : X × EuclideanSpace ℝ (Fin dXi) ↦
        (⟨if p.2 ∈ Xi then F p.1.1 (pi p.1 h).1 p.2 else p.1.1, by
          split_ifs with hξ
          · exact hF _ p.1.2 _ (pi p.1 h).2 _ hξ
          · exact p.1.2⟩ : X)) :=
      (Measurable.ite hset hF_prod (measurable_subtype_coe.comp measurable_fst)).subtype_mk
    have hfun : (fun p : X × EuclideanSpace ℝ (Fin dXi) ↦
        (⟨if p.2 ∈ Xi then F p.1.1 (pi p.1 h).1 p.2 else p.1.1, by
          split_ifs with hξ
          · exact hF _ p.1.2 _ (pi p.1 h).2 _ hξ
          · exact p.1.2⟩ : X)) =
        fun p ↦ if hξ : p.2 ∈ Xi then
          ⟨F p.1.1 (pi p.1 h).1 p.2, hF _ p.1.2 _ (pi p.1 h).2 _ hξ⟩ else p.1 := by
      ext p; split_ifs <;> rfl
    rwa [← hfun]
  have hsum_meas : Measurable fun p : X × EuclideanSpace ℝ (Fin dXi) ↦
      ∑ h' : H, varpi h h' * V.1 (DiscreteSpace.mk (nextState (Xi :=
        Xi) F hF p.1 (pi p.1 h) p.2, h')) :=
    Finset.measurable_sum Finset.univ fun h' _ ↦ measurable_const.mul ((V.2 h').comp hnext_meas)
  have hG_meas : Measurable fun p : X × EuclideanSpace ℝ (Fin dXi) ↦
      stageContinuation (Xi := Xi) c F hF varpi γ V p.1 h (pi p.1 h) p.2 * q h p.2 :=
    (hc_prod.add (measurable_const.mul hsum_meas)).mul ((hq_meas h).comp measurable_snd)
  exact (StronglyMeasurable.integral_prod_right' (ν := volume.restrict Xi)
    hG_meas.stronglyMeasurable).measurable

end PolicyBellmanMeasurability

/-! ### 3. $L^2$-Hellinger Score Differentiation Bounds and Zero Conditional Score -/

section ScoreRegularity

variable {dXi dTheta : ℕ} {H : Type*}
  {Xi : Set (EuclideanSpace ℝ (Fin dXi))}

lemma gradient_log_density_eq
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)} {eps : ℝ}
    (hcont : ∀ h, ∀ ξ ∈ Xi, ContDiffOn ℝ 1 (fun θ ↦ f h θ ξ) (Metric.ball thetaStar eps))
    (hpos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.ball thetaStar eps, 0 < f h θ ξ)
    (h : H) {ξ : EuclideanSpace ℝ (Fin dXi)} (hξ : ξ ∈ Xi)
    {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Metric.ball thetaStar eps) :
    gradient (fun θ' ↦ f h θ' ξ) θ = f h θ ξ • scoreVec f h θ ξ := by
  have hf_diff : DifferentiableAt ℝ (fun θ' ↦ f h θ' ξ) θ :=
    ((hcont h ξ hξ).differentiableOn one_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds hθ)
  have hf_ne : f h θ ξ ≠ 0 := (hpos h ξ hξ θ hθ).ne'
  have hlog_fderiv := ((hf_diff.hasFDerivAt).log hf_ne).fderiv
  rw [scoreVec_def, gradient, gradient, hlog_fderiv, map_smul, smul_inv_smul₀ hf_ne]

/-- $L^2$-Hellinger increment bound on $\overline{B}_{\epsilon/2}(\theta^*)$: if
$\|s(\cdot \mid h, \theta)\|_2^2 f(\cdot \mid h, \theta) \le g(h, \cdot)$ on
$\overline{B}_{\epsilon/2}(\theta^*)$, then $|\sqrt{f(\xi \mid h, \theta)} -
\sqrt{f(\xi \mid h, \theta^*)}| \le \frac{\epsilon}{4}\sqrt{g(h, \xi)}$. -/
lemma sqrt_density_abs_sub_le
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)} {eps : ℝ} (heps : 0 < eps)
    (hcont : ∀ h, ∀ ξ ∈ Xi, ContDiffOn ℝ 1 (fun θ ↦ f h θ ξ) (Metric.ball thetaStar eps))
    (hpos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.ball thetaStar eps, 0 < f h θ ξ)
    {g : H → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hg : ∀ h, ∀ ξ ∈ Xi, ∀ θ' ∈ Metric.closedBall thetaStar (eps / 2),
      ‖scoreVec f h θ' ξ‖ ^ 2 * f h θ' ξ ≤ g h ξ)
    (h : H) {ξ : EuclideanSpace ℝ (Fin dXi)} (hξ : ξ ∈ Xi)
    {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Metric.closedBall thetaStar (eps / 2)) :
    |Real.sqrt (f h θ ξ) - Real.sqrt (f h thetaStar ξ)| ≤ (eps / 4) * Real.sqrt (g h ξ) := by
  have h_sub : Metric.closedBall thetaStar (eps / 2) ⊆ Metric.ball thetaStar eps :=
    Metric.closedBall_subset_ball (half_lt_self heps)
  have hthetaStar_cb : thetaStar ∈ Metric.closedBall thetaStar (eps / 2) :=
    Metric.mem_closedBall_self (half_pos heps).le
  have h_deriv : ∀ θ' ∈ Metric.closedBall thetaStar (eps / 2),
      HasFDerivWithinAt (fun θ'' ↦ Real.sqrt (f h θ'' ξ))
        ((1 / (2 * Real.sqrt (f h θ' ξ))) • innerSL ℝ (gradient (fun θ'' ↦ f h θ'' ξ) θ'))
        (Metric.closedBall thetaStar (eps / 2)) θ' := by
    intro θ' hθ'
    have hθ'_ball : θ' ∈ Metric.ball thetaStar eps := h_sub hθ'
    have hf_diff : DifferentiableAt ℝ (fun θ'' ↦ f h θ'' ξ) θ' :=
      ((hcont h ξ hξ).differentiableOn one_ne_zero).differentiableAt
        (Metric.isOpen_ball.mem_nhds hθ'_ball)
    have hf_ne : f h θ' ξ ≠ 0 := (hpos h ξ hξ θ' hθ'_ball).ne'
    exact (hf_diff.hasGradientAt.hasFDerivAt.sqrt hf_ne).hasFDerivWithinAt
  have h_bound : ∀ θ' ∈ Metric.closedBall thetaStar (eps / 2),
      ‖(1 / (2 * Real.sqrt (f h θ' ξ))) • innerSL ℝ (gradient (fun θ'' ↦ f h θ'' ξ) θ')‖ ≤
        (1 / 2) * Real.sqrt (g h ξ) := by
    intro θ' hθ'
    have hθ'_ball : θ' ∈ Metric.ball thetaStar eps := h_sub hθ'
    have hf_pos' : 0 < f h θ' ξ := hpos h ξ hξ θ' hθ'_ball
    have hsqrt_pos' : 0 < Real.sqrt (f h θ' ξ) := Real.sqrt_pos.mpr hf_pos'
    have hgrad_norm : ‖innerSL ℝ (gradient (fun θ'' ↦ f h θ'' ξ) θ')‖ =
        f h θ' ξ * ‖scoreVec f h θ' ξ‖ := by
      rw [innerSL_apply_norm, gradient_log_density_eq hcont hpos h hξ hθ'_ball, norm_smul,
        Real.norm_of_nonneg hf_pos'.le]
    have h_norm_eq : ‖(1 / (2 * Real.sqrt (f h θ' ξ))) •
        innerSL ℝ (gradient (fun θ'' ↦ f h θ'' ξ) θ')‖ =
        (1 / 2) * (Real.sqrt (f h θ' ξ) * ‖scoreVec f h θ' ξ‖) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hgrad_norm]
      calc
        1 / (2 * Real.sqrt (f h θ' ξ)) * (f h θ' ξ * ‖scoreVec f h θ' ξ‖)
          = 1 / (2 * Real.sqrt (f h θ' ξ)) *
              (Real.sqrt (f h θ' ξ) * Real.sqrt (f h θ' ξ) * ‖scoreVec f h θ' ξ‖) := by
            rw [Real.mul_self_sqrt hf_pos'.le]
        _ = (1 / 2) * (Real.sqrt (f h θ' ξ) * ‖scoreVec f h θ' ξ‖) := by
            field_simp [hsqrt_pos'.ne']
    rw [h_norm_eq]
    refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (by positivity)
    calc
      (Real.sqrt (f h θ' ξ) * ‖scoreVec f h θ' ξ‖) ^ 2
        = ‖scoreVec f h θ' ξ‖ ^ 2 * (Real.sqrt (f h θ' ξ)) ^ 2 := by ring
      _ = ‖scoreVec f h θ' ξ‖ ^ 2 * f h θ' ξ := by rw [Real.sq_sqrt hf_pos'.le]
      _ ≤ g h ξ := hg h ξ hξ θ' hθ'
  have h_mv := (convex_closedBall thetaStar (eps / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    h_deriv h_bound hthetaStar_cb hθ
  rw [Real.norm_eq_abs] at h_mv
  have hdist : ‖θ - thetaStar‖ ≤ eps / 2 := by simpa [dist_eq_norm] using hθ
  calc
    |Real.sqrt (f h θ ξ) - Real.sqrt (f h thetaStar ξ)|
      ≤ (1 / 2 * Real.sqrt (g h ξ)) * ‖θ - thetaStar‖ := h_mv
    _ ≤ (1 / 2 * Real.sqrt (g h ξ)) * (eps / 2) :=
      mul_le_mul_of_nonneg_left hdist (by positivity)
    _ = (eps / 4) * Real.sqrt (g h ξ) := by ring

/-- Pointwise density domination on $\overline{B}_{\epsilon/2}(\theta^*)$ from the
$L^2$-Hellinger score-squared bound: $f(\xi \mid h, \theta) \le 2 f(\xi \mid h, \theta^*) +
\frac{\epsilon^2}{8} g(h, \xi)$. -/
lemma density_le_of_score_sq_dom
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)} {eps : ℝ} (heps : 0 < eps)
    (hcont : ∀ h, ∀ ξ ∈ Xi, ContDiffOn ℝ 1 (fun θ ↦ f h θ ξ) (Metric.ball thetaStar eps))
    (hpos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.ball thetaStar eps, 0 < f h θ ξ)
    {g : H → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hg : ∀ h, ∀ ξ ∈ Xi, ∀ θ' ∈ Metric.closedBall thetaStar (eps / 2),
      ‖scoreVec f h θ' ξ‖ ^ 2 * f h θ' ξ ≤ g h ξ)
    (h : H) {ξ : EuclideanSpace ℝ (Fin dXi)} (hξ : ξ ∈ Xi)
    {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Metric.closedBall thetaStar (eps / 2)) :
    f h θ ξ ≤ 2 * f h thetaStar ξ + (eps ^ 2 / 8) * g h ξ := by
  have h_sub : Metric.closedBall thetaStar (eps / 2) ⊆ Metric.ball thetaStar eps :=
    Metric.closedBall_subset_ball (half_lt_self heps)
  have hf_pos : 0 < f h θ ξ := hpos h ξ hξ θ (h_sub hθ)
  have hf_star_pos : 0 < f h thetaStar ξ := hpos h ξ hξ thetaStar (Metric.mem_ball_self heps)
  have hg_nn : 0 ≤ g h ξ := le_trans (mul_nonneg (sq_nonneg _) hf_star_pos.le)
    (hg h ξ hξ thetaStar (Metric.mem_closedBall_self (half_pos heps).le))
  have hsqrt_le : Real.sqrt (f h θ ξ) ≤
      Real.sqrt (f h thetaStar ξ) + (eps / 4) * Real.sqrt (g h ξ) := by
    have h1 := (abs_le.mp (sqrt_density_abs_sub_le heps hcont hpos hg h hξ hθ)).2
    linarith
  have h_sq_le : f h θ ξ ≤ (Real.sqrt (f h thetaStar ξ) + (eps / 4) * Real.sqrt (g h ξ)) ^ 2 := by
    calc
      f h θ ξ = (Real.sqrt (f h θ ξ)) ^ 2 := (Real.sq_sqrt hf_pos.le).symm
      _ ≤ (Real.sqrt (f h thetaStar ξ) + (eps / 4) * Real.sqrt (g h ξ)) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  have h_quad : (Real.sqrt (f h thetaStar ξ) + (eps / 4) * Real.sqrt (g h ξ)) ^ 2 ≤
      2 * (Real.sqrt (f h thetaStar ξ)) ^ 2 + 2 * ((eps / 4) * Real.sqrt (g h ξ)) ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt (f h thetaStar ξ) - (eps / 4) * Real.sqrt (g h ξ))]
  calc
    f h θ ξ ≤ 2 * (Real.sqrt (f h thetaStar ξ)) ^ 2 + 2 * ((eps / 4) * Real.sqrt (g h ξ)) ^ 2 :=
      h_sq_le.trans h_quad
    _ = 2 * (Real.sqrt (f h thetaStar ξ)) ^ 2 + (eps ^ 2 / 8) * (Real.sqrt (g h ξ)) ^ 2 := by
      ring
    _ = 2 * f h thetaStar ξ + (eps ^ 2 / 8) * g h ξ := by
      rw [Real.sq_sqrt hf_star_pos.le, Real.sq_sqrt hg_nn]

/-- Pointwise density-gradient domination on $\overline{B}_{\epsilon/2}(\theta^*)$ from the
$L^2$-Hellinger score-squared bound: $\|\nabla_\theta f(\xi \mid h, \theta)\|_2 \le
f(\xi \mid h, \theta^*) + (\frac{\epsilon^2}{16} + \frac{1}{2}) g(h, \xi)$. -/
lemma norm_gradient_density_le_of_score_sq_dom
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)} {eps : ℝ} (heps : 0 < eps)
    (hcont : ∀ h, ∀ ξ ∈ Xi, ContDiffOn ℝ 1 (fun θ ↦ f h θ ξ) (Metric.ball thetaStar eps))
    (hpos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.ball thetaStar eps, 0 < f h θ ξ)
    {g : H → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hg : ∀ h, ∀ ξ ∈ Xi, ∀ θ' ∈ Metric.closedBall thetaStar (eps / 2),
      ‖scoreVec f h θ' ξ‖ ^ 2 * f h θ' ξ ≤ g h ξ)
    (h : H) {ξ : EuclideanSpace ℝ (Fin dXi)} (hξ : ξ ∈ Xi)
    {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Metric.closedBall thetaStar (eps / 2)) :
    ‖gradient (fun θ' ↦ f h θ' ξ) θ‖ ≤
      f h thetaStar ξ + (eps ^ 2 / 16 + 1 / 2) * g h ξ := by
  have hθ_ball : θ ∈ Metric.ball thetaStar eps :=
    Metric.closedBall_subset_ball (half_lt_self heps) hθ
  have hf_pos : 0 < f h θ ξ := hpos h ξ hξ θ hθ_ball
  have hgrad_norm : ‖gradient (fun θ' ↦ f h θ' ξ) θ‖ = f h θ ξ * ‖scoreVec f h θ ξ‖ := by
    rw [gradient_log_density_eq hcont hpos h hξ hθ_ball, norm_smul, Real.norm_of_nonneg hf_pos.le]
  have h_amgm : f h θ ξ * ‖scoreVec f h θ ξ‖ ≤
      (1 / 2) * f h θ ξ + (1 / 2) * (‖scoreVec f h θ ξ‖ ^ 2 * f h θ ξ) := by
    have hsq : 0 ≤ (Real.sqrt (f h θ ξ) - Real.sqrt (f h θ ξ) * ‖scoreVec f h θ ξ‖) ^ 2 :=
      sq_nonneg _
    have hmul : Real.sqrt (f h θ ξ) * Real.sqrt (f h θ ξ) = f h θ ξ :=
      Real.mul_self_sqrt hf_pos.le
    nlinarith
  have h_dens := density_le_of_score_sq_dom heps hcont hpos hg h hξ hθ
  have h_score := hg h ξ hξ θ hθ
  rw [hgrad_norm]
  linarith

/-- Uniform integrable density envelope $f(\xi \mid h, \theta) \le D_0(\xi)$ on
$\overline{B}_{\epsilon/2}(\theta^*)$ derived from Assumption 4.2(i)--(ii). -/
lemma exists_density_dom_closedBall_half [Finite H]
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)} {eps : ℝ} (heps : 0 < eps)
    (hball : Metric.ball thetaStar eps ⊆ Theta)
    (hcont : ∀ h, ∀ ξ ∈ Xi, ContDiffOn ℝ 1 (fun θ ↦ f h θ ξ) (Metric.ball thetaStar eps))
    (hpos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.ball thetaStar eps, 0 < f h θ ξ)
    (hdom : ∃ g : H → EuclideanSpace ℝ (Fin dXi) → ℝ,
      (∀ h, IntegrableOn (g h) Xi volume) ∧
      ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.closedBall thetaStar (eps / 2),
        ‖scoreVec f h θ ξ‖ ^ 2 * f h θ ξ ≤ g h ξ) :
    ∃ D₀ : EuclideanSpace ℝ (Fin dXi) → ℝ,
      IntegrableOn D₀ Xi volume ∧
      ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.closedBall thetaStar (eps / 2), f h θ ξ ≤ D₀ ξ := by
  classical
  let _ := Fintype.ofFinite H
  obtain ⟨g, hg_int, hg_le⟩ := hdom
  have hthetaStar_mem : thetaStar ∈ Theta := hball (Metric.mem_ball_self heps)
  refine ⟨fun ξ ↦ ∑ h : H, (2 * f h thetaStar ξ + (eps ^ 2 / 8) * g h ξ), ?_, ?_⟩
  · have h_term_int : ∀ h : H,
        IntegrableOn (fun ξ ↦ 2 * f h thetaStar ξ + (eps ^ 2 / 8) * g h ξ) Xi volume := fun h ↦
      ((integrable_of_integral_eq_one (hf.2.2 h thetaStar hthetaStar_mem)).const_mul 2).add
        ((hg_int h).const_mul (eps ^ 2 / 8))
    change Integrable (fun ξ ↦ ∑ h : H, (2 * f h thetaStar ξ + (eps ^ 2 / 8) * g h ξ))
      (volume.restrict Xi)
    induction (Finset.univ : Finset H) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have heq : (fun ξ ↦ ∑ h ∈ insert a s, (2 * f h thetaStar ξ + (eps ^ 2 / 8) * g h ξ)) =
          fun ξ ↦ (2 * f a thetaStar ξ + (eps ^ 2 / 8) * g a ξ) +
            ∑ h ∈ s, (2 * f h thetaStar ξ + (eps ^ 2 / 8) * g h ξ) := by
        ext ξ; rw [Finset.sum_insert ha]
      rw [heq]
      exact (h_term_int a).add ih
  · intro h ξ hξ θ hθ
    have h_pt := density_le_of_score_sq_dom heps hcont hpos hg_le h hξ hθ
    have h_nn : ∀ h' ∈ (Finset.univ : Finset H),
        0 ≤ 2 * f h' thetaStar ξ + (eps ^ 2 / 8) * g h' ξ := by
      intro h' _
      have hg_nn : 0 ≤ g h' ξ := le_trans (mul_nonneg (sq_nonneg _) (hf.2.1 h' thetaStar ξ))
        (hg_le h' ξ hξ thetaStar (Metric.mem_closedBall_self (half_pos heps).le))
      have hfn : 0 ≤ f h' thetaStar ξ := hf.2.1 h' thetaStar ξ
      positivity
    exact h_pt.trans (Finset.single_le_sum h_nn (Finset.mem_univ h))

/-- Uniform integrable density-gradient envelope $\|\nabla_\theta f(\xi \mid h, \theta)\|_2 \le
D_1(\xi)$ on $\overline{B}_{\epsilon/2}(\theta^*)$ derived from Assumption 4.2(i)--(ii). -/
lemma exists_grad_density_dom_closedBall_half [Finite H]
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)} {eps : ℝ} (heps : 0 < eps)
    (hball : Metric.ball thetaStar eps ⊆ Theta)
    (hcont : ∀ h, ∀ ξ ∈ Xi, ContDiffOn ℝ 1 (fun θ ↦ f h θ ξ) (Metric.ball thetaStar eps))
    (hpos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.ball thetaStar eps, 0 < f h θ ξ)
    (hdom : ∃ g : H → EuclideanSpace ℝ (Fin dXi) → ℝ,
      (∀ h, IntegrableOn (g h) Xi volume) ∧
      ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.closedBall thetaStar (eps / 2),
        ‖scoreVec f h θ ξ‖ ^ 2 * f h θ ξ ≤ g h ξ) :
    ∃ D₁ : EuclideanSpace ℝ (Fin dXi) → ℝ,
      IntegrableOn D₁ Xi volume ∧
      ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.closedBall thetaStar (eps / 2),
        ‖gradient (fun θ' ↦ f h θ' ξ) θ‖ ≤ D₁ ξ := by
  classical
  let _ := Fintype.ofFinite H
  obtain ⟨g, hg_int, hg_le⟩ := hdom
  have hthetaStar_mem : thetaStar ∈ Theta := hball (Metric.mem_ball_self heps)
  refine ⟨fun ξ ↦ ∑ h : H, (f h thetaStar ξ + (eps ^ 2 / 16 + 1 / 2) * g h ξ), ?_, ?_⟩
  · have h_term_int : ∀ h : H,
        IntegrableOn (fun ξ ↦ f h thetaStar ξ + (eps ^ 2 / 16 + 1 / 2) * g h ξ) Xi volume :=
      fun h ↦ (integrable_of_integral_eq_one (hf.2.2 h thetaStar hthetaStar_mem)).add
        ((hg_int h).const_mul (eps ^ 2 / 16 + 1 / 2))
    change Integrable (fun ξ ↦ ∑ h : H, (f h thetaStar ξ + (eps ^ 2 / 16 + 1 / 2) * g h ξ))
      (volume.restrict Xi)
    induction (Finset.univ : Finset H) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have heq : (fun ξ ↦ ∑ h ∈ insert a s, (f h thetaStar ξ + (eps ^ 2 / 16 + 1 / 2) * g h ξ)) =
          fun ξ ↦ (f a thetaStar ξ + (eps ^ 2 / 16 + 1 / 2) * g a ξ) +
            ∑ h ∈ s, (f h thetaStar ξ + (eps ^ 2 / 16 + 1 / 2) * g h ξ) := by
        ext ξ; rw [Finset.sum_insert ha]
      rw [heq]
      exact (h_term_int a).add ih
  · intro h ξ hξ θ hθ
    have h_pt := norm_gradient_density_le_of_score_sq_dom heps hcont hpos hg_le h hξ hθ
    have h_nn : ∀ h' ∈ (Finset.univ : Finset H),
        0 ≤ f h' thetaStar ξ + (eps ^ 2 / 16 + 1 / 2) * g h' ξ := by
      intro h' _
      have hg_nn : 0 ≤ g h' ξ := le_trans (mul_nonneg (sq_nonneg _) (hf.2.1 h' thetaStar ξ))
        (hg_le h' ξ hξ thetaStar (Metric.mem_closedBall_self (half_pos heps).le))
      have hfn : 0 ≤ f h' thetaStar ξ := hf.2.1 h' thetaStar ξ
      positivity
    exact h_pt.trans (Finset.single_le_sum h_nn (Finset.mem_univ h))

/-- Under Assumption 4.2(i)--(ii), the conditional score has zero expectation
$\int_\Xi s(\xi \mid h, \theta) f(\xi \mid h, \theta)\,\mathrm{d}\xi = 0$ for
every $h \in \mathcal{H}$ and $\theta \in B_{\epsilon/2}(\theta^*)$. -/
theorem integral_scoreVec_mul_density_eq_zero
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)} {eps : ℝ} (heps : 0 < eps)
    (hball : Metric.ball thetaStar eps ⊆ Theta)
    (hcont : ∀ h, ∀ ξ ∈ Xi, ContDiffOn ℝ 1 (fun θ ↦ f h θ ξ) (Metric.ball thetaStar eps))
    (hpos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.ball thetaStar eps, 0 < f h θ ξ)
    (hdom : ∃ g : H → EuclideanSpace ℝ (Fin dXi) → ℝ,
      (∀ h, IntegrableOn (g h) Xi volume) ∧
      ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.closedBall thetaStar (eps / 2),
        ‖scoreVec f h θ ξ‖ ^ 2 * f h θ ξ ≤ g h ξ)
    (h : H) {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Metric.ball thetaStar (eps / 2)) :
    ∫ ξ in Xi, f h θ ξ • scoreVec f h θ ξ = 0 := by
  obtain ⟨g, hg_int, hg_le⟩ := hdom
  have hthetaStar_mem : thetaStar ∈ Theta := hball (Metric.mem_ball_self heps)
  let D₁ : EuclideanSpace ℝ (Fin dXi) → ℝ :=
    fun ξ ↦ f h thetaStar ξ + (eps ^ 2 / 16 + 1 / 2) * g h ξ
  have hD₁_int : IntegrableOn D₁ Xi volume :=
    (integrable_of_integral_eq_one (hf.2.2 h thetaStar hthetaStar_mem)).add
      ((hg_int h).const_mul (eps ^ 2 / 16 + 1 / 2))
  have hD₁_le : ∀ ξ ∈ Xi, ∀ θ' ∈ Metric.ball thetaStar (eps / 2),
      ‖gradient (fun θ'' ↦ f h θ'' ξ) θ'‖ ≤ D₁ ξ := fun ξ hξ θ' hθ' ↦
    norm_gradient_density_le_of_score_sq_dom heps hcont hpos hg_le h hξ
      (Metric.ball_subset_closedBall hθ')
  have h_sub_ball : Metric.ball thetaStar (eps / 2) ⊆ Metric.ball thetaStar eps :=
    Metric.ball_subset_ball (half_le_self heps.le)
  have hθ_ball : θ ∈ Metric.ball thetaStar eps := h_sub_ball hθ
  have h_open : IsOpen (Metric.ball thetaStar (eps / 2)) := Metric.isOpen_ball
  have h_nhds : Metric.ball thetaStar (eps / 2) ∈ 𝓝 θ := h_open.mem_nhds hθ
  have h_diff_pt : ∀ ξ ∈ Xi, ∀ θ' ∈ Metric.ball thetaStar (eps / 2),
      HasFDerivAt (fun θ'' ↦ f h θ'' ξ)
        (innerSL ℝ (gradient (fun θ'' ↦ f h θ'' ξ) θ')) θ' := by
    intro ξ hξ θ' hθ'
    have hcd : DifferentiableAt ℝ (fun θ'' ↦ f h θ'' ξ) θ' :=
      ((hcont h ξ hξ).differentiableOn one_ne_zero).differentiableAt
        (Metric.isOpen_ball.mem_nhds (h_sub_ball hθ'))
    exact hcd.hasGradientAt.hasFDerivAt
  let F' : EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) →
      (EuclideanSpace ℝ (Fin dTheta) →L[ℝ] ℝ) :=
    fun θ' ξ ↦ innerSL ℝ (gradient (fun θ'' ↦ f h θ'' ξ) θ')
  have hae_grad_meas : AEStronglyMeasurable (F' θ) (volume.restrict Xi) := by
    let Fk : ℕ → EuclideanSpace ℝ (Fin dXi) → (EuclideanSpace ℝ (Fin dTheta) →L[ℝ] ℝ) :=
      fun k ξ ↦ innerSL ℝ (WithLp.toLp 2 fun i : Fin dTheta ↦
        ((k : ℝ) + 1) *
          (f h (θ + ((1 : ℝ) / ((k : ℝ) + 1)) • EuclideanSpace.single i 1) ξ - f h θ ξ))
    have hFk_meas : ∀ k : ℕ, Measurable (Fk k) := by
      intro k
      refine (innerSL ℝ).continuous.measurable.comp ?_
      refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i ↦ ?_)
      exact measurable_const.mul ((hf.1 h _).sub (hf.1 h θ))
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hFk_meas k).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hXi] with ξ hξ
    have h_idx : ∀ i : Fin dTheta, Tendsto (fun k : ℕ ↦
        ((k : ℝ) + 1) *
          (f h (θ + ((1 : ℝ) / ((k : ℝ) + 1)) • EuclideanSpace.single i 1) ξ - f h θ ξ))
        atTop (𝓝 ((gradient (fun θ'' ↦ f h θ'' ξ) θ).ofLp i)) := by
      intro i
      have h_line : HasDerivAt (fun t : ℝ ↦ θ + t • EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i 1)).const_add θ
      have h_line0 : θ + (0 : ℝ) • EuclideanSpace.single i 1 = θ := by simp
      have h_dir : HasDerivAt (fun t : ℝ ↦ f h (θ + t • EuclideanSpace.single i 1) ξ)
          ⟪gradient (fun θ'' ↦ f h θ'' ξ) θ, EuclideanSpace.single i 1⟫ (0 : ℝ) := by
        have h1 := (h_line0 ▸ (h_diff_pt ξ hξ θ hθ)).comp_hasDerivAt (0 : ℝ) h_line
        simpa only [Function.comp_def, zero_smul, add_zero, innerSL_apply_apply] using h1
      rw [hasDerivAt_iff_tendsto_slope_zero] at h_dir
      have h_step : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
          Eventually.of_forall fun k ↦ one_div_ne_zero (by positivity)⟩
      have h_comp_i := h_dir.comp h_step
      rw [EuclideanSpace.inner_single_right] at h_comp_i
      simp only [Function.comp_def, one_div, inv_inv, zero_smul, add_zero, smul_eq_mul, one_mul,
        starRingEnd_apply, star_trivial] at h_comp_i
      simpa only [one_div, zero_add] using h_comp_i
    have h_comp : Tendsto (fun k : ℕ ↦ WithLp.toLp 2 fun i : Fin dTheta ↦
        ((k : ℝ) + 1) *
          (f h (θ + ((1 : ℝ) / ((k : ℝ) + 1)) • EuclideanSpace.single i 1) ξ - f h θ ξ))
        atTop (𝓝 (gradient (fun θ'' ↦ f h θ'' ξ) θ)) :=
      ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr h_idx)
    exact ((innerSL ℝ).continuous.tendsto _).comp h_comp
  have h_fderiv :
      HasFDerivAt (fun θ' ↦ ∫ ξ in Xi, f h θ' ξ) (∫ ξ in Xi, F' θ ξ) θ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le h_nhds ?_ ?_ hae_grad_meas ?_ hD₁_int ?_
    · filter_upwards [h_nhds] with θ' _
      exact (hf.1 h θ').aestronglyMeasurable
    · refine ⟨(hf.1 h θ).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_def]
      have h_norm_eq : (∫⁻ ξ, ‖f h θ ξ‖ₑ ∂(volume.restrict Xi)) =
          ∫⁻ ξ, ENNReal.ofReal (f h θ ξ) ∂(volume.restrict Xi) :=
        lintegral_congr fun ξ ↦ Real.eNorm_eq_ofReal (hf.2.1 h θ ξ)
      rw [h_norm_eq, ← ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun ξ ↦ hf.2.1 h θ ξ)]
      · rw [hf.2.2 h θ (hball hθ_ball)]; exact ENNReal.ofReal_lt_top
      · by_contra hnot
        have h0 := integral_undef hnot
        rw [hf.2.2 h θ (hball hθ_ball)] at h0
        norm_num at h0
    · filter_upwards [ae_restrict_mem hXi] with ξ hξ θ' hθ'
      dsimp only [F']
      exact (LinearIsometryEquiv.norm_map
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin dTheta))) _).trans_le
        (hD₁_le ξ hξ θ' hθ')
    · filter_upwards [ae_restrict_mem hXi] with ξ hξ θ' hθ'
      exact h_diff_pt ξ hξ θ' hθ'
  have h_const : HasFDerivAt (fun θ' ↦ ∫ ξ in Xi, f h θ' ξ) 0 θ :=
    (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) θ).congr_of_eventuallyEq
      (by filter_upwards [h_nhds] with θ' hθ'; exact hf.2.2 h θ' (hball (h_sub_ball hθ')))
  have h_int_zero : (∫ ξ in Xi, innerSL ℝ (gradient (fun θ'' ↦ f h θ'' ξ) θ)) = 0 :=
    h_fderiv.unique h_const
  have h_int_grad : (∫ ξ in Xi, gradient (fun θ'' ↦ f h θ'' ξ) θ) = 0 := by
    have h_comm : (∫ ξ in Xi, (innerSL ℝ) (gradient (fun θ'' ↦ f h θ'' ξ) θ)) =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin dTheta)))
          (∫ ξ in Xi, gradient (fun θ'' ↦ f h θ'' ξ) θ) :=
      (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin dTheta))).toContinuousLinearEquiv.integral_comp_comm
        (μ := volume.restrict Xi) (fun ξ ↦ gradient (fun θ'' ↦ f h θ'' ξ) θ)
    rw [h_int_zero] at h_comm
    exact LinearEquiv.injective _ (h_comm.symm.trans (map_zero _).symm)
  calc
    ∫ ξ in Xi, f h θ ξ • scoreVec f h θ ξ
      = ∫ ξ in Xi, gradient (fun θ'' ↦ f h θ'' ξ) θ :=
        setIntegral_congr_fun hXi fun ξ hξ ↦
          (gradient_log_density_eq hcont hpos h hξ hθ_ball).symm
    _ = 0 := h_int_grad

end ScoreRegularity

/-! ### 4. Finite-Horizon Product Expansion -/

section Lemma41AndRemark3

variable {dX dU dXi dTheta : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
  {X : Set (EuclideanSpace ℝ (Fin dX))}
  {U : Set (EuclideanSpace ℝ (Fin dU))}
  {Xi : Set (EuclideanSpace ℝ (Fin dXi))}

/-- Finite-horizon closed-loop state sequence $x_0 = x_1$, $x_{t+1} = F(x_t, \pi^*(x_t, \eta_t),
\xi_t)$ indexed by $t \le T$ for finite tuples $(\xi, \eta) \in \Xi^T \times H^T$. -/
def finiteClosedLoopState
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (pi : X → H → U) (x₁ : X) {T : ℕ}
    (xi : Fin T → EuclideanSpace ℝ (Fin dXi)) (eta : Fin T → H) :
    (t : ℕ) → t ≤ T → X
  | 0, _ => x₁
  | t + 1, ht =>
    let ht' : t < T := Nat.lt_of_succ_le ht
    let xt := finiteClosedLoopState F hF pi x₁ xi eta t ht'.le
    nextState (Xi := Xi) F hF xt (pi xt (eta ⟨t, ht'⟩)) (xi ⟨t, ht'⟩)

omit [Fintype H] [DecidableEq H] in
@[simp]
lemma finiteClosedLoopState_zero
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (pi : X → H → U) (x₁ : X) {T : ℕ}
    (xi : Fin T → EuclideanSpace ℝ (Fin dXi)) (eta : Fin T → H) :
    finiteClosedLoopState (Xi := Xi) F hF pi x₁ xi eta 0 (Nat.zero_le T) = x₁ := rfl

omit [Fintype H] [DecidableEq H] in
@[simp]
lemma finiteClosedLoopState_succ
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (pi : X → H → U) (x₁ : X) {T : ℕ}
    (xi : Fin T → EuclideanSpace ℝ (Fin dXi)) (eta : Fin T → H)
    (t : ℕ) (ht : t + 1 ≤ T) :
    finiteClosedLoopState (Xi := Xi) F hF pi x₁ xi eta (t + 1) ht =
      let xt := finiteClosedLoopState (Xi := Xi) F hF pi x₁ xi eta t
        (Nat.le_of_succ_le ht)
      nextState (Xi := Xi) F hF xt (pi xt (eta ⟨t, Nat.lt_of_succ_le ht⟩))
        (xi ⟨t, Nat.lt_of_succ_le ht⟩) := rfl

omit [Fintype H] [DecidableEq H] in
lemma closedLoopState_eq_finite
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (pi : X → H → U) (x₁ : X) (T : ℕ)
    (ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H) :
    ∀ (t : ℕ) (ht : t ≤ T),
      closedLoopState (Xi := Xi) F hF pi x₁ ω t =
        finiteClosedLoopState (Xi := Xi) F hF pi x₁
          (fun i : Fin T ↦ (ω i.1).1) (fun i : Fin T ↦ (ω i.1).2) t ht
  | 0, _ => rfl
  | t + 1, ht => by
    simp only [closedLoopState_succ, finiteClosedLoopState]
    rw [closedLoopState_eq_finite F hF pi x₁ T ω t (Nat.le_of_succ_le ht)]

/-- Finite-horizon $T$-stage discounted return on finite tuples $(\xi, \eta) \in \Xi^T \times H^T$.
-/
def finiteDiscountedReturn
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (pi : X → H → U) (γ : ℝ) (x₁ : X) (T : ℕ)
    (xi : Fin T → EuclideanSpace ℝ (Fin dXi)) (eta : Fin T → H) : ℝ :=
  ∑ t : Fin T,
    γ ^ t.1 *
      let xt := finiteClosedLoopState (Xi := Xi) F hF pi x₁ xi eta t.1 t.2.le
      c xt.1 (pi xt (eta t)).1 (xi t)

omit [Fintype H] [DecidableEq H] in
/-- Definitional unfolding of `finiteDiscountedReturn`. -/
lemma finiteDiscountedReturn_def
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (pi : X → H → U) (γ : ℝ) (x₁ : X) (T : ℕ)
    (xi : Fin T → EuclideanSpace ℝ (Fin dXi)) (eta : Fin T → H) :
    finiteDiscountedReturn (Xi := Xi) c F hF pi γ x₁ T xi eta =
      ∑ t : Fin T,
        γ ^ t.1 *
          let xt := finiteClosedLoopState (Xi := Xi) F hF pi x₁ xi eta t.1 t.2.le
          c xt.1 (pi xt (eta t)).1 (xi t) := rfl

omit [Fintype H] [DecidableEq H] in
lemma discountedReturnTrunc_eq_finite
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (pi : X → H → U) (γ : ℝ) (x₁ : X) (T : ℕ)
    (ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H) :
    discountedReturnTrunc (Xi := Xi) c F hF pi γ x₁ T ω =
      finiteDiscountedReturn (Xi := Xi) c F hF pi γ x₁ T
        (fun i : Fin T ↦ (ω i.1).1) (fun i : Fin T ↦ (ω i.1).2) := by
  unfold discountedReturnTrunc finiteDiscountedReturn
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  dsimp only
  rw [closedLoopState_eq_finite (Xi := Xi) F hF pi x₁ T ω t.1 t.2.le]

/-- Context cylinder weight $\varpi_{\eta_0, \eta_1} \cdots \varpi_{\eta_{T-1}, \eta_T}$ when
$\eta_0 = \eta_{\mathrm{init}}$ and $0$ otherwise. -/
def contextCylinderWeight (varpi : Matrix H H ℝ) (eta_init : H) (T : ℕ)
    (eta : Fin (T + 1) → H) : ℝ :=
  if eta 0 = eta_init then ∏ t : Fin T, varpi (eta t.castSucc) (eta t.succ) else 0

omit [Fintype H] in
/-- Definitional unfolding of `contextCylinderWeight`. -/
lemma contextCylinderWeight_def (varpi : Matrix H H ℝ) (eta_init : H) (T : ℕ)
    (eta : Fin (T + 1) → H) :
    contextCylinderWeight varpi eta_init T eta =
      if eta 0 = eta_init then ∏ t : Fin T, varpi (eta t.castSucc) (eta t.succ) else 0 := rfl

omit [Fintype H] [DecidableEq H] in
private lemma visitCount_congr (η₁ η₂ : ℕ → H) (h : H) :
    ∀ k : ℕ, (∀ i < k, η₁ i = η₂ i) → visitCount η₁ h k = visitCount η₂ h k
  | 0, _ => by simp [visitCount_zero]
  | k + 1, h_eq => by
    classical
    rw [visitCount_succ, visitCount_succ,
      visitCount_congr η₁ η₂ h k fun i hi ↦ h_eq i (Nat.lt_succ_of_lt hi),
      h_eq k (Nat.lt_succ_self k)]

omit [Fintype H] [DecidableEq H] in
private lemma visitCount_mono (η : ℕ → H) (h : H) :
    ∀ {a b : ℕ}, a ≤ b → visitCount η h a ≤ visitCount η h b
  | a, b, hab => by
    classical
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih =>
      rw [visitCount_succ]
      split_ifs <;> omega

omit [Fintype H] [DecidableEq H] in
private lemma visitCount_lt_of_lt (η : ℕ → H) {t₁ t₂ : ℕ} (hlt : t₁ < t₂) (heq : η t₁ = η t₂) :
    visitCount η (η t₁) t₁ < visitCount η (η t₂) t₂ := by
  classical
  conv_rhs => rw [← heq]
  have h1 : visitCount η (η t₁) t₁ + 1 ≤ visitCount η (η t₁) (t₁ + 1) := by
    rw [visitCount_succ]
    simp
  exact lt_of_lt_of_le (Nat.lt_succ_of_le le_rfl) (h1.trans (visitCount_mono η (η t₁) hlt))

private lemma markovChainLaw_prefix_real_eq
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi) (eta_init : H) (T : ℕ)
    (eta : Fin (T + 1) → H) :
    let _ : MeasurableSpace H := ⊤
    have _ : IsMarkovKernel (contextKernel hw) := by rw [contextKernel_def]; infer_instance
    ((markovChainLaw (Measure.dirac eta_init) (contextKernel hw)).map
      (fun h_seq : ℕ → H ↦ fun i : Fin (T + 1) ↦ h_seq i.1)).real {eta} =
      contextCylinderWeight varpi eta_init T eta := by
  dsimp only
  let _ : MeasurableSpace H := ⊤
  have instMSC : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
  have _ : IsMarkovKernel (contextKernel hw) := by rw [contextKernel_def]; infer_instance
  rw [Measure.real_def, TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton]
  simp only [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
    Set.mem_singleton_iff, Pi.one_apply, contextCylinderWeight]
  by_cases h0 : eta 0 = eta_init
  · simp only [h0, ↓reduceIte, one_mul]
    rw [ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [contextKernel_def, Matrix.rowStochastic.toKernel_apply_singleton]
    exact ENNReal.toReal_ofReal (hw.1 _ _)
  · have h0' : ¬ eta_init = eta 0 := Ne.symm h0
    simp only [h0, h0', ↓reduceIte, zero_mul, ENNReal.toReal_zero]

omit [Fintype H] [DecidableEq H] in
/-- Product-measure Fubini reduction from `Measure.pi (fun t : Fin m ↦ condRandMeasure ...)` to
`Measure.pi (fun _ : Fin m ↦ volume.restrict Xi)` weighted by the joint density product. -/
private lemma integral_pi_condRandMeasure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Theta) :
    ∀ {m : ℕ} (eta : Fin m → H) (Ψ : (Fin m → EuclideanSpace ℝ (Fin dXi)) → E),
      Measurable Ψ → (∃ B : ℝ, ∀ xi, ‖Ψ xi‖ ≤ B) →
      (∫ xi, Ψ xi ∂(Measure.pi fun t : Fin m ↦ condRandMeasure Xi (fun h ξ ↦ f h θ ξ) (eta t))) =
        ∫ xi, (∏ t : Fin m, f (eta t) θ (xi t)) • Ψ xi
          ∂(Measure.pi fun _ : Fin m ↦ volume.restrict Xi)
  | 0, eta, Ψ, _, _ => by
    rw [Measure.pi_of_empty, Measure.pi_of_empty]
    simp
  | m + 1, eta, Ψ, hΨ_meas, ⟨B, hB⟩ => by
    have hqθ : IsCondDensity Xi (fun h ξ ↦ f h θ ξ) :=
      ⟨fun h ↦ hf.1 h θ, fun h ξ ↦ hf.2.1 h θ ξ, fun h ↦ hf.2.2 h θ hθ⟩
    have instPM : ∀ t : Fin (m + 1),
        IsProbabilityMeasure (condRandMeasure Xi (fun h ξ ↦ f h θ ξ) (eta t)) :=
      fun t ↦ isProbabilityMeasure_condRandMeasure hqθ (eta t)
    have instSF : SigmaFinite (volume.restrict Xi) := inferInstance
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin dXi)) 0
    have hmp1 := measurePreserving_piFinSuccAbove
      (fun t : Fin (m + 1) ↦ condRandMeasure Xi (fun h ξ ↦ f h θ ξ) (eta t)) 0
    have hmp2 := measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ volume.restrict Xi) 0
    rw [← hmp1.symm.integral_comp' (g := Ψ),
      ← hmp2.symm.integral_comp' (g := fun xi ↦ (∏ t : Fin (m + 1), f (eta t) θ (xi t)) • Ψ xi)]
    have h_int1 : Integrable (fun p : EuclideanSpace ℝ (Fin dXi) ×
        (Fin m → EuclideanSpace ℝ (Fin dXi)) ↦ Ψ (e.symm p))
        ((condRandMeasure Xi (fun h ξ ↦ f h θ ξ) (eta 0)).prod
          (Measure.pi fun j : Fin m ↦ condRandMeasure Xi (fun h ξ ↦ f h θ ξ) (eta j.succ))) :=
      Integrable.of_bound (hΨ_meas.comp e.symm.measurable).aestronglyMeasurable (max B 0)
        (ae_of_all _ fun p ↦ (hB _).trans (le_max_left _ _))
    have h_dens_int : ∀ (h : H), Integrable (fun ξ ↦ f h θ ξ) (volume.restrict Xi) := by
      intro h
      by_contra hnot
      have h0 := integral_undef hnot
      rw [hf.2.2 h θ hθ] at h0
      norm_num at h0
    have h_prod_int : ∀ (k : ℕ) (η' : Fin k → H),
        Integrable (fun ξ : Fin k → EuclideanSpace ℝ (Fin dXi) ↦ ∏ t : Fin k, f (η' t) θ (ξ t))
          (Measure.pi fun _ : Fin k ↦ volume.restrict Xi) := by
      intro k η'
      induction k with
      | zero => simp
      | succ k ih =>
        have hmpk := measurePreserving_piFinSuccAbove
          (fun _ : Fin (k + 1) ↦ volume.restrict Xi) 0
        rw [← hmpk.symm.integrable_comp_emb
          (MeasurableEquiv.piFinSuccAbove
            (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin dXi)) 0).symm.measurableEmbedding]
        have h_split : (fun p : EuclideanSpace ℝ (Fin dXi) × (Fin k → EuclideanSpace ℝ (Fin dXi)) ↦
            ∏ t : Fin (k + 1), f (η' t) θ
              ((MeasurableEquiv.piFinSuccAbove
                (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin dXi)) 0).symm p t)) =
            fun p ↦ f (η' 0) θ p.1 * ∏ j : Fin k, f (η' j.succ) θ (p.2 j) := by
          ext p
          rw [Fin.prod_univ_succ]
          simp
        dsimp only [Function.comp_def]
        rw [h_split]
        exact (h_dens_int (η' 0)).mul_prod (ih fun j ↦ η' j.succ)
    have h_int2 : Integrable (fun p : EuclideanSpace ℝ (Fin dXi) ×
        (Fin m → EuclideanSpace ℝ (Fin dXi)) ↦
          (∏ t : Fin (m + 1), f (eta t) θ (e.symm p t)) • Ψ (e.symm p))
        ((volume.restrict Xi).prod (Measure.pi fun _ : Fin m ↦ volume.restrict Xi)) := by
      have h_split : (fun p : EuclideanSpace ℝ (Fin dXi) ×
          (Fin m → EuclideanSpace ℝ (Fin dXi)) ↦
            (∏ t : Fin (m + 1), f (eta t) θ (e.symm p t)) • Ψ (e.symm p)) =
          fun p ↦ (f (eta 0) θ p.1 * ∏ j : Fin m, f (eta j.succ) θ (p.2 j)) • Ψ (e.symm p) := by
        ext p; rw [Fin.prod_univ_succ]; simp [e]
      rw [h_split]
      have h_prod_m := (h_dens_int (eta 0)).mul_prod (h_prod_int m fun j ↦ eta j.succ)
      refine (h_prod_m.mul_const (max B 0)).mono'
        (h_prod_m.aestronglyMeasurable.smul
          (hΨ_meas.comp e.symm.measurable).aestronglyMeasurable)
        (ae_of_all _ fun p ↦ ?_)
      have hnn : 0 ≤ f (eta 0) θ p.1 * ∏ j : Fin m, f (eta j.succ) θ (p.2 j) :=
        mul_nonneg (hf.2.1 _ _ _) (Finset.prod_nonneg fun j _ ↦ hf.2.1 _ _ _)
      rw [norm_smul, Real.norm_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_left ((hB _).trans (le_max_left _ _)) hnn
    change (∫ p, Ψ (e.symm p)
        ∂((condRandMeasure Xi (fun h ξ ↦ f h θ ξ) (eta 0)).prod
          (Measure.pi fun j : Fin m ↦ condRandMeasure Xi (fun h ξ ↦ f h θ ξ) (eta j.succ)))) =
      ∫ p, (∏ t : Fin (m + 1), f (eta t) θ (e.symm p t)) • Ψ (e.symm p)
        ∂((volume.restrict Xi).prod (Measure.pi fun _ : Fin m ↦ volume.restrict Xi))
    rw [integral_prod _ h_int1, integral_prod _ h_int2]
    have h_outer : (fun ξ₀ : EuclideanSpace ℝ (Fin dXi) ↦
        ∫ xi_rest : Fin m → EuclideanSpace ℝ (Fin dXi), Ψ (e.symm (ξ₀, xi_rest))
          ∂(Measure.pi fun j : Fin m ↦ condRandMeasure Xi (fun h ξ ↦ f h θ ξ) (eta j.succ))) =
        fun ξ₀ ↦ ∫ xi_rest : Fin m → EuclideanSpace ℝ (Fin dXi),
          (∏ j : Fin m, f (eta j.succ) θ (xi_rest j)) • Ψ (e.symm (ξ₀, xi_rest))
            ∂(Measure.pi fun _ : Fin m ↦ volume.restrict Xi) := by
      ext ξ₀
      exact integral_pi_condRandMeasure hXi hf hθ (fun j ↦ eta j.succ)
        (fun xi_rest ↦ Ψ (e.symm (ξ₀, xi_rest)))
        (hΨ_meas.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id)))
        ⟨B, fun xi_rest ↦ hB _⟩
    rw [h_outer, condRandMeasure_def,
      integral_withDensity_eq_integral_toReal_smul (hf.1 (eta 0) θ).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun hXi fun ξ₀ _ ↦ ?_
    rw [ENNReal.toReal_ofReal (hf.2.1 (eta 0) θ ξ₀), ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun xi_rest ↦ ?_)
    dsimp only
    rw [Fin.prod_univ_succ, mul_smul]
    simp [e]

/-- Almost-sure support of shock trajectories $\xi_t \in \Xi$ under $\mathbb{P}_\theta$. -/
lemma ae_mem_Xi_paramProcessLaw
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    (hXi : MeasurableSet Xi)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Theta)
    (eta₁ : H) :
    let _ : MeasurableSpace H := ⊤
    ∀ᵐ ω ∂(paramProcessLaw Xi f hw eta₁ θ), ∀ t : ℕ, (ω t).1 ∈ Xi := by
  let _ : MeasurableSpace H := ⊤
  have instMSC : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
  have instMK : IsMarkovKernel (contextKernel hw) := by
    rw [contextKernel_def]; infer_instance
  have hqθ : IsCondDensity Xi (fun h ξ ↦ f h θ ξ) :=
    ⟨fun h ↦ hf.1 h θ, fun h ξ ↦ hf.2.1 h θ ξ, fun h ↦ hf.2.2 h θ hθ⟩
  have instPM : ∀ idx : H × ℕ,
      IsProbabilityMeasure (condRandMeasure Xi (fun h ξ ↦ f h θ ξ) idx.1) :=
    fun idx ↦ isProbabilityMeasure_condRandMeasure hqθ idx.1
  generalize hP_H : markovChainLaw (Measure.dirac eta₁) (contextKernel hw) = P_H
  generalize hP_grid : Measure.infinitePi
    (fun idx : H × ℕ ↦ condRandMeasure Xi (fun h ξ ↦ f h θ ξ) idx.1) = P_grid
  have instPH : IsProbabilityMeasure P_H := by rw [← hP_H]; infer_instance
  have instPG : IsProbabilityMeasure P_grid := by rw [← hP_grid]; infer_instance
  have hlaw_eq : paramProcessLaw Xi f hw eta₁ θ = (P_H.prod P_grid).map realizePath := by
    rw [← hP_H, ← hP_grid]; rfl
  rw [hlaw_eq]
  dsimp only
  have hpre_eq : {ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H | ∀ t : ℕ, (ω t).1 ∈ Xi} =
      Set.univ.pi (fun _ : ℕ ↦ (fun p : EuclideanSpace ℝ (Fin dXi) × H ↦ p.1) ⁻¹' Xi) := by
    ext ω; simp
  change ∀ᵐ ω ∂(Measure.map realizePath (P_H.prod P_grid)),
    ω ∈ {ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H | ∀ t : ℕ, (ω t).1 ∈ Xi}
  rw [hpre_eq]
  refine (ae_map_iff measurable_realizePath.aemeasurable
    (MeasurableSet.univ_pi fun _ : ℕ ↦
      (measurable_fst (α := EuclideanSpace ℝ (Fin dXi)) (β := H)) hXi)).mpr ?_
  have hae_grid : ∀ᵐ ξ_grid ∂P_grid, ∀ idx : H × ℕ, ξ_grid idx ∈ Xi := by
    rw [ae_all_iff]
    intro idx
    have h_coord : ∀ᵐ ξ ∂(condRandMeasure Xi (fun h ξ ↦ f h θ ξ) idx.1), ξ ∈ Xi := by
      rw [condRandMeasure_def, ae_withDensity_iff (hf.1 idx.1 θ).ennreal_ofReal,
        ae_restrict_iff' hXi]
      exact ae_of_all _ fun _ h _ ↦ h
    have hmap_eval : P_grid.map (fun ξ_grid : H × ℕ → EuclideanSpace ℝ (Fin dXi) ↦
        ξ_grid idx) = condRandMeasure Xi (fun h ξ ↦ f h θ ξ) idx.1 := by
      rw [← hP_grid]
      exact Measure.infinitePi_map_eval _ idx
    have hae_eval : ∀ᵐ ξ ∂(P_grid.map fun ξ_grid : H × ℕ → EuclideanSpace ℝ (Fin dXi) ↦
        ξ_grid idx), ξ ∈ Xi := by
      rw [hmap_eval]; exact h_coord
    exact (ae_map_iff (measurable_pi_apply idx).aemeasurable hXi).mp hae_eval
  have hae_prod : ∀ᵐ p ∂(P_H.prod P_grid), ∀ idx : H × ℕ, p.2 idx ∈ Xi :=
    (Measure.quasiMeasurePreserving_snd (μ := P_H) (ν := P_grid)).ae hae_grid
  filter_upwards [hae_prod] with p hp t _
  exact hp (p.1 t, visitCount p.1 (p.1 t) t)

/-- Exact finite-horizon expansion of $\mathbb{E}_{\mathbb{P}_\theta}[\Phi(\xi_{0..T},
\eta_{0..T})]$ as a finite sum over context trajectories $\eta : \mathrm{Fin}\;(T + 1) \to H$
of cylinder weights times $\Xi^{T+1}$-integrals. -/
lemma integral_finiteHorizon_paramProcessLaw
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    (eta_init : H) {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Theta)
    (T : ℕ) (Φ : (Fin (T + 1) → EuclideanSpace ℝ (Fin dXi)) → (Fin (T + 1) → H) → E)
    (hΦ_meas : ∀ eta, Measurable fun xi ↦ Φ xi eta)
    (hΦ_bdd : ∃ B : ℝ, ∀ xi eta, (∀ s : Fin (T + 1), xi s ∈ Xi) → ‖Φ xi eta‖ ≤ B) :
    let _ : MeasurableSpace H := ⊤
    (∫ ω, Φ (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)
      ∂(paramProcessLaw Xi f hw eta_init θ)) =
      ∑ eta : Fin (T + 1) → H,
        contextCylinderWeight varpi eta_init T eta •
          ∫ xi, (∏ t : Fin (T + 1), f (eta t) θ (xi t)) • Φ xi eta
            ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi) := by
  classical
  let _ : MeasurableSpace H := ⊤
  have instMSC : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
  have instMK : IsMarkovKernel (contextKernel hw) := by
    rw [contextKernel_def]; infer_instance
  have hqθ : IsCondDensity Xi (fun h ξ ↦ f h θ ξ) :=
    ⟨fun h ↦ hf.1 h θ, fun h ξ ↦ hf.2.1 h θ ξ, fun h ↦ hf.2.2 h θ hθ⟩
  have instPM : ∀ idx : H × ℕ,
      IsProbabilityMeasure (condRandMeasure Xi (fun h ξ ↦ f h θ ξ) idx.1) :=
    fun idx ↦ isProbabilityMeasure_condRandMeasure hqθ idx.1
  obtain ⟨B, hB0⟩ := hΦ_bdd
  let Φ' : (Fin (T + 1) → EuclideanSpace ℝ (Fin dXi)) → (Fin (T + 1) → H) → E :=
    fun xi eta ↦ if ∀ s : Fin (T + 1), xi s ∈ Xi then Φ xi eta else 0
  have hΦ'_meas : ∀ eta, Measurable fun xi ↦ Φ' xi eta := fun eta ↦ by
    have hset : MeasurableSet {xi : Fin (T + 1) → EuclideanSpace ℝ (Fin dXi) |
        ∀ s : Fin (T + 1), xi s ∈ Xi} := by
      have heq : {xi : Fin (T + 1) → EuclideanSpace ℝ (Fin dXi) |
          ∀ s : Fin (T + 1), xi s ∈ Xi} = Set.univ.pi (fun _ : Fin (T + 1) ↦ Xi) := by
        ext xi; simp
      rw [heq]
      exact MeasurableSet.univ_pi fun _ ↦ hXi
    exact Measurable.ite hset (hΦ_meas eta) measurable_const
  have hΦ'_bdd : ∃ B' : ℝ, ∀ xi eta, ‖Φ' xi eta‖ ≤ B' :=
    ⟨max B 0, fun xi eta ↦ by
      dsimp only [Φ']
      by_cases h : ∀ s : Fin (T + 1), xi s ∈ Xi
      · simp [h, (hB0 xi eta h).trans (le_max_left B 0)]
      · simp [h]⟩
  have hae_law := ae_mem_Xi_paramProcessLaw hXi varpi hw hf hθ eta_init
  have h_lhs_eq : (∫ ω, Φ (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)
      ∂(paramProcessLaw Xi f hw eta_init θ)) =
      ∫ ω, Φ' (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)
        ∂(paramProcessLaw Xi f hw eta_init θ) := by
    refine integral_congr_ae ?_
    filter_upwards [hae_law] with ω hω
    have h_all : ∀ s : Fin (T + 1), (ω s.1).1 ∈ Xi := fun s ↦ hω s.1
    simp [Φ', h_all]
  have h_rhs_eq : ∀ eta : Fin (T + 1) → H,
      (∫ xi, (∏ t : Fin (T + 1), f (eta t) θ (xi t)) • Φ xi eta
        ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi)) =
      ∫ xi, (∏ t : Fin (T + 1), f (eta t) θ (xi t)) • Φ' xi eta
        ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi) := by
    intro eta
    refine integral_congr_ae ?_
    have hae_pi : ∀ᵐ xi ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi),
        ∀ s : Fin (T + 1), xi s ∈ Xi := by
      rw [ae_all_iff]
      intro s
      rw [ae_iff]
      let S : Fin (T + 1) → Set (EuclideanSpace ℝ (Fin dXi)) :=
        fun r ↦ if r = s then Xiᶜ else Set.univ
      have h_eq_pi : {xi : Fin (T + 1) → EuclideanSpace ℝ (Fin dXi) | ¬ xi s ∈ Xi} =
          Set.univ.pi S := by
        ext xi
        simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, S]
        constructor
        · intro hs r
          by_cases hrs : r = s
          · subst hrs; simp [hs]
          · simp [hrs]
        · intro hall
          simpa using hall s
      rw [h_eq_pi, Measure.pi_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ s)
        (by simp [S, Measure.restrict_apply hXi.compl])
    filter_upwards [hae_pi] with xi hxi
    simp [Φ', hxi]
  rw [h_lhs_eq]
  simp_rw [h_rhs_eq]
  obtain ⟨B', hB⟩ := hΦ'_bdd
  have h_meas_ω : Measurable (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
      Φ' (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)) := by
    have h_eq : (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
        Φ' (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)) =
        fun ω ↦ ∑ eta : Fin (T + 1) → H,
          if (fun i : Fin (T + 1) ↦ (ω i.1).2) = eta then
            Φ' (fun i : Fin (T + 1) ↦ (ω i.1).1) eta
          else 0 := by
      ext ω
      simp
    rw [h_eq]
    refine Finset.measurable_sum _ fun eta _ ↦ ?_
    have h_set : MeasurableSet {ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H |
        (fun i : Fin (T + 1) ↦ (ω i.1).2) = eta} :=
      (Measurable.of_eval fun i : Fin (T + 1) ↦
        measurable_snd.comp (measurable_pi_apply i.1)) (measurableSet_singleton eta)
    exact Measurable.ite h_set
      ((hΦ'_meas eta).comp
        (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i.1)))
      measurable_const
  have h_meas_pair : Measurable (fun p : (ℕ → H) × (H × ℕ → EuclideanSpace ℝ (Fin dXi)) ↦
      Φ' (fun i : Fin (T + 1) ↦ (realizePath p i.1).1)
        (fun i : Fin (T + 1) ↦ (realizePath p i.1).2)) :=
    h_meas_ω.comp measurable_realizePath
  generalize hP_H : markovChainLaw (Measure.dirac eta_init) (contextKernel hw) = P_H
  generalize hP_grid : Measure.infinitePi
    (fun idx : H × ℕ ↦ condRandMeasure Xi (fun h ξ ↦ f h θ ξ) idx.1) = P_grid
  have instPH : IsProbabilityMeasure P_H := by rw [← hP_H]; infer_instance
  have instPG : IsProbabilityMeasure P_grid := by rw [← hP_grid]; infer_instance
  have hlaw_eq : paramProcessLaw Xi f hw eta_init θ = (P_H.prod P_grid).map realizePath := by
    rw [← hP_H, ← hP_grid]; rfl
  rw [hlaw_eq, integral_map measurable_realizePath.aemeasurable h_meas_ω.aestronglyMeasurable]
  have h_int_pair : Integrable (fun p : (ℕ → H) × (H × ℕ → EuclideanSpace ℝ (Fin dXi)) ↦
      Φ' (fun i : Fin (T + 1) ↦ (realizePath p i.1).1)
        (fun i : Fin (T + 1) ↦ (realizePath p i.1).2)) (P_H.prod P_grid) :=
    Integrable.of_bound h_meas_pair.aestronglyMeasurable B'
      (ae_of_all _ fun p ↦ hB _ _)
  rw [integral_prod _ h_int_pair]
  let pref : (ℕ → H) → (Fin (T + 1) → H) := fun h_seq i ↦ h_seq i.1
  have hpref_meas : Measurable pref :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have h_fib : ∀ h_seq : ℕ → H,
      (∫ ξ_grid, Φ' (fun i : Fin (T + 1) ↦ (realizePath (h_seq, ξ_grid) i.1).1)
        (fun i : Fin (T + 1) ↦ (realizePath (h_seq, ξ_grid) i.1).2) ∂P_grid) =
      ∫ xi, (∏ t : Fin (T + 1), f (pref h_seq t) θ (xi t)) • Φ' xi (pref h_seq)
        ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi) := by
    intro h_seq
    let idx : Fin (T + 1) → H × ℕ := fun i ↦ (h_seq i.1, visitCount h_seq (h_seq i.1) i.1)
    have hidx_inj : Function.Injective idx := by
      intro i₁ i₂ h_eq
      have h_fst : h_seq i₁.1 = h_seq i₂.1 := (Prod.mk.inj h_eq).1
      have h_snd : visitCount h_seq (h_seq i₁.1) i₁.1 = visitCount h_seq (h_seq i₂.1) i₂.1 :=
        (Prod.mk.inj h_eq).2
      rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq | hgt
      · exact absurd h_snd (visitCount_lt_of_lt h_seq hlt h_fst).ne
      · exact Fin.ext heq
      · exact absurd h_snd.symm (visitCount_lt_of_lt h_seq hgt h_fst.symm).ne
    let proj : (H × ℕ → EuclideanSpace ℝ (Fin dXi)) → (Fin (T + 1) → EuclideanSpace ℝ (Fin dXi)) :=
      fun ξ_grid i ↦ ξ_grid (idx i)
    have hproj_meas : Measurable proj :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (idx i)
    have hmap_pi : P_grid.map proj =
        Measure.pi fun i : Fin (T + 1) ↦ condRandMeasure Xi (fun h ξ ↦ f h θ ξ) (pref h_seq i) := by
      rw [← hP_grid]
      have _ : ∀ i : Fin (T + 1),
          IsProbabilityMeasure (condRandMeasure Xi (fun h ξ ↦ f h θ ξ) (pref h_seq i)) :=
        fun i ↦ isProbabilityMeasure_condRandMeasure
          ⟨fun h ↦ hf.1 h θ, fun h ξ ↦ hf.2.1 h θ ξ, fun h ↦ hf.2.2 h θ hθ⟩ (pref h_seq i)
      rw [hP_grid]
      symm
      refine Measure.pi_eq
        (μ := fun i : Fin (T + 1) ↦ condRandMeasure Xi (fun h ξ ↦ f h θ ξ) (pref h_seq i))
        (μ' := P_grid.map proj) fun s hs ↦ ?_
      rw [Measure.map_apply hproj_meas (MeasurableSet.univ_pi hs)]
      let S_fin : Finset (H × ℕ) := Finset.univ.image idx
      have hpre_pi : proj ⁻¹' (Set.univ.pi s) =
          (S_fin : Set (H × ℕ)).pi (fun j ↦
            if hj : ∃ i : Fin (T + 1), idx i = j then s hj.choose else Set.univ) := by
        ext ξ_grid
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
          Finset.mem_coe, S_fin, Finset.mem_image, forall_exists_index, and_imp]
        constructor
        · intro h_in j i _ hij
          subst hij
          have hex : ∃ i' : Fin (T + 1), idx i' = idx i := ⟨i, rfl⟩
          have hch : hex.choose = i := hidx_inj hex.choose_spec
          simp only [hex, ↓reduceDIte, hch]
          exact h_in i
        · intro h_in i
          have hex : ∃ i' : Fin (T + 1), idx i' = idx i := ⟨i, rfl⟩
          have hch : hex.choose = i := hidx_inj hex.choose_spec
          have h1 := h_in (idx i) i (Finset.mem_univ i) rfl
          simpa only [hex, ↓reduceDIte, hch] using h1
      rw [hpre_pi, ← hP_grid, Measure.infinitePi_pi
        (fun idx : H × ℕ ↦ condRandMeasure Xi (fun h ξ ↦ f h θ ξ) idx.1)]
      · rw [Finset.prod_image hidx_inj.injOn]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hex : ∃ i' : Fin (T + 1), idx i' = idx i := ⟨i, rfl⟩
        have hch : hex.choose = i := hidx_inj hex.choose_spec
        simp only [hex, ↓reduceDIte, hch]
        rfl
      · intro j hj
        simp only [S_fin, Finset.mem_image, Finset.mem_univ, true_and] at hj
        obtain ⟨i, rfl⟩ := hj
        have hex : ∃ i' : Fin (T + 1), idx i' = idx i := ⟨i, rfl⟩
        have hch : hex.choose = i := hidx_inj hex.choose_spec
        simp only [hex, ↓reduceDIte, hch]
        exact hs i
    have h_rew : (fun ξ_grid ↦ Φ' (fun i : Fin (T + 1) ↦ (realizePath (h_seq, ξ_grid) i.1).1)
        (fun i : Fin (T + 1) ↦ (realizePath (h_seq, ξ_grid) i.1).2)) =
        fun ξ_grid ↦ Φ' (proj ξ_grid) (pref h_seq) := by
      ext ξ_grid; rfl
    rw [h_rew, ← integral_map hproj_meas.aemeasurable (hΦ'_meas (pref h_seq)).aestronglyMeasurable,
      hmap_pi]
    exact integral_pi_condRandMeasure hXi hf hθ (pref h_seq)
      (fun xi ↦ Φ' xi (pref h_seq)) (hΦ'_meas (pref h_seq)) ⟨B', fun xi ↦ hB xi (pref h_seq)⟩
  simp_rw [h_fib]
  let G : (Fin (T + 1) → H) → E := fun eta ↦
    ∫ xi, (∏ t : Fin (T + 1), f (eta t) θ (xi t)) • Φ' xi eta
      ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi)
  have _ : IsFiniteMeasure (P_H.map pref) := inferInstance
  have _ : MeasurableSingletonClass (Fin (T + 1) → H) :=
    ⟨fun g ↦ by
      have hset : ({g} : Set (Fin (T + 1) → H)) =
          Set.univ.pi (fun i : Fin (T + 1) ↦ {g i}) := by
        ext g'; simp [funext_iff]
      rw [hset]
      exact MeasurableSet.univ_pi fun _ ↦ trivial⟩
  rw [← integral_map hpref_meas.aemeasurable (Measurable.of_discrete (f := G)).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun eta _ ↦ ?_
  rw [← hP_H, markovChainLaw_prefix_real_eq hw eta_init T eta]


end Lemma41AndRemark3

end Papers.arxiv_2602_22047
