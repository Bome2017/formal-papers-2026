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

public import Papers.arxiv_2602_22047.FiniteHorizonPolicyGradient

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Gradient Formula and Linearized Bellman Equation for Policy Value

Formalization of Lemma 4.3 and Remark of Johannes Milz,
Alexander Shapiro, and Enlu Zhou, *Stochastic Optimal Control with Side Information and Bayesian
Learning* (`arXiv:2602.22047v2`).

## Main declarations

* `Papers.arxiv_2602_22047.norm_policyValue_le`: uniform sup-norm bound
  $\|V_\theta^\pi\|_\infty \le \max(C, 0)/(1 - \gamma)$ across $\theta \in \Theta$.
* `Papers.arxiv_2602_22047.hasFDerivAt_policyValue`,
  `Papers.arxiv_2602_22047.grad_policyValue_eq`: boundedness, differentiability, and gradient
  formula $\nabla_\theta V_\theta^{\pi^*}(x_1, \eta_1) =
  \mathbb{E}_{\mathbb{P}_\theta}[H_\theta(x_1,
  \eta_1)]$ on $B_{\epsilon/2}(\theta^*)$.
* `Papers.arxiv_2602_22047.grad_policyValue_fixed_point_eq`: linearized Bellman fixed-point
  equation satisfied by $\nabla_\theta V_\theta^{\pi^*}(x, \eta)$.

## Source correspondence

Corresponds to `ContextBayes-arXiv-v2.tex` (`arXiv:2602.22047v2`):
* `\label{lem:differentiability-cost}` (lines 1367--1477): `norm_policyValue_le`,
  `hasFDerivAt_policyValue`, `grad_policyValue_eq`.
* `\label{rem:sensitivity-fixed-point}` (line 1480), `\label{eq:grad-fixed-point}`
  (lines 1506--1537): `grad_policyValue_fixed_point_eq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_22047


/-! ### 1. Infinite-Horizon Policy Gradient and
Fixed-Point Characterization -/

section Lemma41AndRemark3

variable {dX dU dXi dTheta : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
  {X : Set (EuclideanSpace ℝ (Fin dX))}
  {U : Set (EuclideanSpace ℝ (Fin dU))}
  {Xi : Set (EuclideanSpace ℝ (Fin dXi))}
omit [DecidableEq H] in
/-- Uniform sup-norm bound `‖(policyValue ...).1‖ ≤ max C 0 / (1 - γ)` across $\theta \in \Theta$
(giving the boundedness part of `\label{lem:differentiability-cost}`). -/
theorem norm_policyValue_le
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hXi : MeasurableSet Xi)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (pi : X → H → U) {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Theta)
    (hpol_meas : ∀ V : BoundedContextFun X H, ∀ h : H,
      Measurable fun x : X ↦
        bellmanActionVal (Xi := Xi) c F hF varpi (fun h' ξ ↦ f h' θ ξ) γ V x h (pi x h)) :
    ‖(policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas
      pi hθ hpol_meas).1‖ ≤ max C 0 / (1 - γ) := by
  set V := policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas pi hθ hpol_meas
  set T_op := policyBellmanOp (Xi := Xi) c F hF varpi hw f hf γ C hγ₀ hC pi hθ hpol_meas
  have hcontr := contractingWith_policyBellmanOp
    c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas pi hθ hpol_meas
  have hq_θ : IsCondDensity Xi (fun h ξ ↦ f h θ ξ) :=
    ⟨fun h ↦ hf.1 h θ, fun h ξ ↦ hf.2.1 h θ ξ, fun h ↦ hf.2.2 h θ hθ⟩
  let z₀ : BoundedContextFun X H := ⟨0, fun _ ↦ measurable_const⟩
  have hT0_le : ‖(T_op z₀).1‖ ≤ max C 0 := by
    refine (BoundedContinuousFunction.norm_le (le_max_right C 0)).mpr fun d ↦ ?_
    rw [Real.norm_eq_abs, policyBellmanOp_apply]
    have h1 := abs_bellmanActionVal_le hF hw hq_θ hγ₀ hC z₀
      d.as.1 d.as.2 (pi d.as.1 d.as.2)
    have hz₀_norm : ‖z₀.1‖ = 0 := norm_zero
    rw [hz₀_norm, mul_zero, add_zero] at h1
    exact h1.trans (le_max_left C 0)
  have hdist : dist V.1 z₀.1 ≤ γ * dist V.1 z₀.1 + max C 0 := by
    calc
      dist V.1 z₀.1 = dist (T_op V).1 z₀.1 := by
          dsimp only [V, T_op]
          rw [policyBellmanOp_policyValue]
      _ ≤ dist (T_op V).1 (T_op z₀).1 + dist (T_op z₀).1 z₀.1 := dist_triangle _ _ _
      _ ≤ γ * dist V.1 z₀.1 + ‖(T_op z₀).1‖ :=
          add_le_add (hcontr.dist_le_mul V z₀) (by rw [dist_zero_right])
      _ ≤ γ * dist V.1 z₀.1 + max C 0 := add_le_add_right hT0_le _
  have hz₀_eq : z₀.1 = 0 := rfl
  rw [hz₀_eq, dist_zero_right] at hdist
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  rw [le_div_iff₀ h1γ]
  nlinarith

/-- **Differentiability of expected discounted return**:
under Assumptions 3.1, 3.2, and 4.2 (`hbvm`), for any $(x_1, \eta_1) \in \mathcal{X}
\times \mathcal{H}$, the policy value $\theta \mapsto V_\theta^{\pi^*}(x_1, \eta_1)$ is Fréchet
differentiable on $B_{\epsilon/2}(\theta^*)$ with derivative
$\langle \mathbb{E}_{\mathbb{P}_\theta}[H_\theta(x_1, \eta_1)], \cdot \rangle$. -/
theorem hasFDerivAt_policyValue
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hc_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ c p.1 p.2.1 p.2.2))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    {VStar : BoundedContextFun X H}
    (piStar : X → H → U) (hpi_meas : ∀ h : H, Measurable (fun x : X ↦ (piStar x h).1))
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)}
    (x₁ : X) (eta₁ : H)
    (hbvm : BvMAssumptions (dX := dX) (dU := dU) (dXi := dXi) (dTheta := dTheta)
      (X := X) (U := U) Xi Theta c F hF q f hw γ VStar piStar thetaStar)
    (hpos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.ball thetaStar hbvm.eps, 0 < f h θ ξ)
    (VTheta : EuclideanSpace ℝ (Fin dTheta) → BoundedContextFun X H)
    (hVTheta_eq : ∀ θ ∈ Metric.ball thetaStar (hbvm.eps / 2),
      ∀ (hθ_Theta : θ ∈ Theta)
        (hpol_meas : ∀ V : BoundedContextFun X H, ∀ h : H,
          Measurable fun x : X ↦
            bellmanActionVal (Xi := Xi) c F hF varpi (fun h' ξ ↦ f h' θ ξ) γ V x h (piStar x h)),
      VTheta θ = policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas
        piStar hθ_Theta hpol_meas)
    {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Metric.ball thetaStar (hbvm.eps / 2)) :
    let _ : MeasurableSpace H := ⊤
    HasFDerivAt (fun θ' ↦ (VTheta θ').1 (DiscreteSpace.mk (x₁, eta₁)))
      (innerSL ℝ (∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
        sensitivityTerm (Xi := Xi) c F hF f piStar γ x₁ θ ω
        ∂(paramProcessLaw Xi f hw eta₁ θ))) θ := by
  let _ : MeasurableSpace H := ⊤
  have hθ_Theta : ∀ θ' ∈ Metric.ball thetaStar (hbvm.eps / 2), θ' ∈ Theta := fun θ' hθ' ↦
    hbvm.ball_subset (Metric.ball_subset_ball (half_le_self hbvm.eps_pos.le) hθ')
  have hpol_meas : ∀ θ' ∈ Metric.ball thetaStar (hbvm.eps / 2),
      ∀ V : BoundedContextFun X H, ∀ h : H,
        Measurable fun x : X ↦
          bellmanActionVal (Xi := Xi) c F hF varpi (fun h' ξ ↦ f h' θ' ξ) γ V x h (piStar x h) :=
    fun θ' _ V h ↦ measurable_bellmanActionVal_policy c hc_joint F hF hF_joint hXi varpi
      (fun h' ↦ hf.1 h' θ') γ piStar hpi_meas V h
  obtain ⟨g_dom, hg_int, hg_le⟩ := hbvm.score_sq_density_dom
  let B : ℝ := ∑ h : H, ∫ ξ in Xi, g_dom h ξ
  have hB₀ : 0 ≤ B := (score_sq_integrable_and_le_of_dom hXi varpi hw hf hbvm.eps_pos
    hbvm.ball_subset hbvm.contDiff_density hpos hg_int hg_le eta₁
    (Metric.ball_subset_closedBall hθ) 0).1
  let g_trunc : ℕ → EuclideanSpace ℝ (Fin dTheta) → ℝ := fun n θ' ↦
    ∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
      discountedReturnTrunc (Xi := Xi) c F hF piStar γ x₁ (n + 1) ω
      ∂(paramProcessLaw Xi f hw eta₁ θ')
  let dg_trunc : ℕ → EuclideanSpace ℝ (Fin dTheta) →
      (EuclideanSpace ℝ (Fin dTheta) →L[ℝ] ℝ) := fun n θ' ↦
    innerSL ℝ
      (∑ t ∈ Finset.range (n + 1),
        ∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
          (γ ^ t *
            let xt := closedLoopState (Xi := Xi) F hF piStar x₁ ω t
            c xt.1 (piStar xt (ω t).2).1 (ω t).1) •
            cumScore f θ' (t + 1) ω
          ∂(paramProcessLaw Xi f hw eta₁ θ'))
  let dg : EuclideanSpace ℝ (Fin dTheta) → (EuclideanSpace ℝ (Fin dTheta) →L[ℝ] ℝ) := fun θ' ↦
    innerSL ℝ
      (∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
        sensitivityTerm (Xi := Xi) c F hF f piStar γ x₁ θ' ω
        ∂(paramProcessLaw Xi f hw eta₁ θ'))
  let a : ℕ → ℝ := fun t ↦ (max C 0 * Real.sqrt B) * ((t + 1 : ℝ) * γ ^ t)
  have ha_summ : Summable a := by
    have h_geom1 : Summable fun t : ℕ ↦ (t : ℝ) * γ ^ t := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
        (by rw [Real.norm_of_nonneg hγ₀]; exact hγ₁)
    have h_geom0 : Summable fun t : ℕ ↦ (1 : ℝ) * γ ^ t := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 0
        (by rw [Real.norm_of_nonneg hγ₀]; exact hγ₁)
    exact ((h_geom1.add h_geom0).congr fun t ↦ by ring).mul_left _
  have h_pt_bound : ∀ θ' ∈ Metric.ball thetaStar (hbvm.eps / 2), ∀ t : ℕ,
      (∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
        ‖(γ ^ t *
          let xt := closedLoopState (Xi := Xi) F hF piStar x₁ ω t
          c xt.1 (piStar xt (ω t).2).1 (ω t).1) •
          cumScore f θ' (t + 1) ω‖
        ∂(paramProcessLaw Xi f hw eta₁ θ')) ≤ a t := by
    intro θ' hθ' t
    have hθ'_cb : θ' ∈ Metric.closedBall thetaStar (hbvm.eps / 2) :=
      Metric.ball_subset_closedBall hθ'
    have hθ'_ball : θ' ∈ Metric.ball thetaStar hbvm.eps :=
      Metric.ball_subset_ball (by linarith [hbvm.eps_pos]) hθ'
    have hprob : IsProbabilityMeasure (paramProcessLaw Xi f hw eta₁ θ') :=
      isProbabilityMeasure_paramProcessLaw hf hw eta₁ (hθ_Theta θ' hθ')
    have h_s_bound : ∀ s ∈ Finset.range (t + 1),
        (∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
          ‖scoreVec f (ω s).2 θ' (ω s).1‖
          ∂(paramProcessLaw Xi f hw eta₁ θ')) ≤ Real.sqrt B := by
      intro s _
      have h_l2 := score_sq_integrable_and_le_of_dom hXi varpi hw hf hbvm.eps_pos
        hbvm.ball_subset hbvm.contDiff_density hpos hg_int hg_le eta₁ hθ'_cb s
      exact (integrable_and_integral_norm_le_sqrt_of_sq_le
        (aestronglyMeasurable_scoreVec_path hXi varpi hw hf hbvm.contDiff_density
          hpos eta₁ (hθ_Theta θ' hθ') hθ'_ball s)
        h_l2.2.1 hB₀ h_l2.2.2).2
    have h_s_int : ∀ s ∈ Finset.range (t + 1),
        Integrable (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
          ‖scoreVec f (ω s).2 θ' (ω s).1‖)
          (paramProcessLaw Xi f hw eta₁ θ') := by
      intro s _
      have h_l2 := score_sq_integrable_and_le_of_dom hXi varpi hw hf hbvm.eps_pos
        hbvm.ball_subset hbvm.contDiff_density hpos hg_int hg_le eta₁ hθ'_cb s
      exact (integrable_and_integral_norm_le_sqrt_of_sq_le
        (aestronglyMeasurable_scoreVec_path hXi varpi hw hf hbvm.contDiff_density
          hpos eta₁ (hθ_Theta θ' hθ') hθ'_ball s)
        h_l2.2.1 hB₀ h_l2.2.2).1.norm
    calc
      (∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
          ‖(γ ^ t *
            let xt := closedLoopState (Xi := Xi) F hF piStar x₁ ω t
            c xt.1 (piStar xt (ω t).2).1 (ω t).1) •
            cumScore f θ' (t + 1) ω‖
          ∂(paramProcessLaw Xi f hw eta₁ θ'))
        ≤ ∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
            (γ ^ t * max C 0) * ∑ s ∈ Finset.range (t + 1),
              ‖scoreVec f (ω s).2 θ' (ω s).1‖
            ∂(paramProcessLaw Xi f hw eta₁ θ') := by
          refine integral_mono_of_nonneg
            (ae_of_all _ fun _ ↦ norm_nonneg _)
            ((integrable_finset_sum _ h_s_int).const_mul _) ?_
          filter_upwards [ae_mem_Xi_paramProcessLaw hXi varpi hw hf (hθ_Theta θ' hθ') eta₁]
            with ω hω
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
          refine mul_le_mul ?_ (norm_sum_le _ _) (norm_nonneg _)
            (mul_nonneg (pow_nonneg hγ₀ t) (le_max_right C 0))
          exact mul_le_mul_of_nonneg_left
            ((hC _ (Subtype.property _) _ (Subtype.property _) _ (hω t)).trans
              (le_max_left C 0)) (pow_nonneg hγ₀ t)
      _ = (γ ^ t * max C 0) * ∑ s ∈ Finset.range (t + 1),
            ∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
              ‖scoreVec f (ω s).2 θ' (ω s).1‖
            ∂(paramProcessLaw Xi f hw eta₁ θ') := by
          rw [integral_const_mul, integral_finset_sum _ h_s_int]
      _ ≤ (γ ^ t * max C 0) * ∑ _s ∈ Finset.range (t + 1), Real.sqrt B :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum h_s_bound)
            (mul_nonneg (pow_nonneg hγ₀ t) (le_max_right C 0))
      _ = a t := by
          dsimp only [a]
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
  have h_term_int : ∀ θ' ∈ Metric.ball thetaStar (hbvm.eps / 2), ∀ t : ℕ,
      Integrable (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
        (γ ^ t *
          let xt := closedLoopState (Xi := Xi) F hF piStar x₁ ω t
          c xt.1 (piStar xt (ω t).2).1 (ω t).1) •
          cumScore f θ' (t + 1) ω)
        (paramProcessLaw Xi f hw eta₁ θ') := by
    intro θ' hθ' t
    have hθ'_cb : θ' ∈ Metric.closedBall thetaStar (hbvm.eps / 2) :=
      Metric.ball_subset_closedBall hθ'
    have h_eq : (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
        (γ ^ t *
          let xt := closedLoopState (Xi := Xi) F hF piStar x₁ ω t
          c xt.1 (piStar xt (ω t).2).1 (ω t).1) •
          cumScore f θ' (t + 1) ω) =
        fun ω ↦ ∑ s ∈ Finset.range (t + 1),
          (γ ^ t *
            let xt := closedLoopState (Xi := Xi) F hF piStar x₁ ω t
            c xt.1 (piStar xt (ω t).2).1 (ω t).1) •
            scoreVec f (ω s).2 θ' (ω s).1 := by
      ext ω; simp only [cumScore_def, Finset.smul_sum]
    rw [h_eq]
    exact integrable_finset_sum _ fun s _ ↦
      integrable_cost_mul_scoreVec_path c hc_joint F hF hF_joint hXi varpi hw hf
        γ C hγ₀ hC piStar hpi_meas hbvm.eps_pos hbvm.ball_subset hbvm.contDiff_density
        hpos hbvm.score_sq_density_dom x₁ eta₁ hθ'_cb t s
  have h_term_bound : ∀ θ' ∈ Metric.ball thetaStar (hbvm.eps / 2), ∀ t : ℕ,
      ‖∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
        (γ ^ t *
          let xt := closedLoopState (Xi := Xi) F hF piStar x₁ ω t
          c xt.1 (piStar xt (ω t).2).1 (ω t).1) •
          cumScore f θ' (t + 1) ω
        ∂(paramProcessLaw Xi f hw eta₁ θ')‖ ≤ a t := fun θ' hθ' t ↦
    (norm_integral_le_integral_norm _).trans (h_pt_bound θ' hθ' t)
  have h_sens_tsum : ∀ θ' ∈ Metric.ball thetaStar (hbvm.eps / 2),
      (∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
        sensitivityTerm (Xi := Xi) c F hF f piStar γ x₁ θ' ω
        ∂(paramProcessLaw Xi f hw eta₁ θ')) =
      ∑' t : ℕ, ∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
        (γ ^ t *
          let xt := closedLoopState (Xi := Xi) F hF piStar x₁ ω t
          c xt.1 (piStar xt (ω t).2).1 (ω t).1) •
          cumScore f θ' (t + 1) ω
        ∂(paramProcessLaw Xi f hw eta₁ θ') := by
    intro θ' hθ'
    simp only [sensitivityTerm_def]
    refine integral_tsum (fun t ↦ (h_term_int θ' hθ' t).aestronglyMeasurable) ?_
    have ha_nn : ∀ t : ℕ, 0 ≤ a t := fun t ↦
      mul_nonneg (mul_nonneg (le_max_right C 0) (Real.sqrt_nonneg B))
        (mul_nonneg (by positivity) (pow_nonneg hγ₀ t))
    refine ne_of_lt ((tsum_le_tsum (g := fun t ↦ ENNReal.ofReal (a t)) fun t ↦ ?_).trans_lt ?_)
    · simp only [← ofReal_norm]
      rw [← ofReal_integral_eq_lintegral_ofReal (h_term_int θ' hθ' t).norm
        (ae_of_all _ fun _ ↦ norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (h_pt_bound θ' hθ' t)
    · rw [← ENNReal.ofReal_tsum_of_nonneg ha_nn ha_summ]
      exact ENNReal.ofReal_lt_top
  have h_unif_dg : TendstoUniformlyOn dg_trunc dg atTop (Metric.ball thetaStar (hbvm.eps / 2)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h_tail_lim : Tendsto (fun n : ℕ ↦ ∑' k : ℕ, a (k + (n + 1))) atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ ∑' k : ℕ, a (k + (n + 1))) =
          fun n ↦ (∑' t : ℕ, a t) - ∑ t ∈ Finset.range (n + 1), a t := by
        ext n
        exact eq_sub_of_add_eq' (ha_summ.sum_add_tsum_nat_add (n + 1))
      rw [heq]
      have h_sub := (tendsto_const_nhds (x := ∑' t : ℕ, a t)).sub
        (ha_summ.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
      simpa using h_sub
    filter_upwards [h_tail_lim.eventually (gt_mem_nhds hε)] with n hn θ' hθ'
    rw [dist_eq_norm]
    dsimp only [dg, dg_trunc]
    rw [← map_sub, innerSL_apply_norm, h_sens_tsum θ' hθ']
    have h_summ_vec : Summable fun t : ℕ ↦
        ∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
          (γ ^ t *
            let xt := closedLoopState (Xi := Xi) F hF piStar x₁ ω t
            c xt.1 (piStar xt (ω t).2).1 (ω t).1) •
            cumScore f θ' (t + 1) ω
          ∂(paramProcessLaw Xi f hw eta₁ θ') :=
      Summable.of_norm_bounded ha_summ (h_term_bound θ' hθ')
    rw [← h_summ_vec.sum_add_tsum_nat_add (n + 1), add_sub_cancel_left]
    have h_tail_summ : Summable fun k : ℕ ↦
        ∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
          (γ ^ (k + (n + 1)) *
            let xt := closedLoopState (Xi := Xi) F hF piStar x₁ ω (k + (n + 1))
            c xt.1 (piStar xt (ω (k + (n + 1))).2).1 (ω (k + (n + 1))).1) •
            cumScore f θ' (k + (n + 1) + 1) ω
          ∂(paramProcessLaw Xi f hw eta₁ θ') :=
      h_summ_vec.comp_injective (add_left_injective (n + 1))
    have ha_tail_summ : Summable fun k : ℕ ↦ a (k + (n + 1)) :=
      ha_summ.comp_injective (add_left_injective (n + 1))
    exact (norm_tsum_le_tsum_norm h_tail_summ.norm).trans_lt
      ((h_tail_summ.norm.tsum_mono ha_tail_summ fun k ↦
        h_term_bound θ' hθ' (k + (n + 1))).trans_lt hn)
  have h_pt_lim : ∀ θ' ∈ Metric.ball thetaStar (hbvm.eps / 2),
      Tendsto (fun n : ℕ ↦ g_trunc n θ') atTop
        (𝓝 ((VTheta θ').1 (DiscreteSpace.mk (x₁, eta₁)))) := by
    intro θ' hθ'
    have hprob : IsProbabilityMeasure (paramProcessLaw Xi f hw eta₁ θ') :=
      isProbabilityMeasure_paramProcessLaw hf hw eta₁ (hθ_Theta θ' hθ')
    rw [hVTheta_eq θ' hθ' (hθ_Theta θ' hθ') (hpol_meas θ' hθ'),
      policyValue_eq_integral_discountedReturn c hc_joint F hF hF_joint hXi varpi hw hf
        γ C hγ₀ hγ₁ hC hc_meas hF_meas piStar hpi_meas (hθ_Theta θ' hθ') (hpol_meas θ' hθ')
        x₁ eta₁]
    dsimp only [g_trunc]
    have h_geom_summ : Summable fun t : ℕ ↦ γ ^ t * max C 0 :=
      (summable_geometric_of_lt_one hγ₀ hγ₁).mul_right (max C 0)
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ∑' t : ℕ, γ ^ t * max C 0)
      (fun n ↦ by
        refine (Finset.measurable_sum _ fun t _ ↦ ?_).aestronglyMeasurable
        have h_xt_m := measurable_closedLoopState_path F hF hF_joint hXi piStar hpi_meas x₁ t
        have h_act_m : Measurable fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
            (piStar (closedLoopState (Xi := Xi) F hF piStar x₁ ω t) (ω t).2).1 := by
          have heq : (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
              (piStar (closedLoopState (Xi := Xi) F hF piStar x₁ ω t) (ω t).2).1) =
              fun ω ↦ ∑ h : H, if (ω t).2 = h then
                (piStar (closedLoopState (Xi := Xi) F hF piStar x₁ ω t) h).1 else 0 := by
            ext ω; simp
          rw [heq]
          refine Finset.measurable_sum Finset.univ fun h _ ↦ Measurable.ite
            ((measurable_snd.comp (measurable_pi_apply t)) (measurableSet_singleton h))
            ((hpi_meas h).comp h_xt_m.subtype_mk)
            measurable_const
        exact measurable_const.mul (hc_joint.comp
          (h_xt_m.prodMk (h_act_m.prodMk (measurable_fst.comp (measurable_pi_apply t))))))
      (integrable_const _)
      (fun n ↦ by
        filter_upwards [ae_mem_Xi_paramProcessLaw hXi varpi hw hf (hθ_Theta θ' hθ') eta₁]
          with ω hω
        simp only [discountedReturnTrunc_def, Real.norm_eq_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          ∑ t ∈ Finset.range (n + 1),
              |γ ^ t *
                let xt := closedLoopState (Xi := Xi) F hF piStar x₁ ω t
                c xt.1 (piStar xt (ω t).2).1 (ω t).1|
            ≤ ∑ t ∈ Finset.range (n + 1), γ ^ t * max C 0 := by
              refine Finset.sum_le_sum fun t _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
              exact mul_le_mul_of_nonneg_left
                ((hC _ (Subtype.property _) _ (Subtype.property _) _ (hω t)).trans
                  (le_max_left C 0)) (pow_nonneg hγ₀ t)
          _ ≤ ∑' t : ℕ, γ ^ t * max C 0 :=
              h_geom_summ.sum_le_tsum _ fun t _ ↦
                mul_nonneg (pow_nonneg hγ₀ t) (le_max_right C 0))
      (by
        filter_upwards [ae_mem_Xi_paramProcessLaw hXi varpi hw hf (hθ_Theta θ' hθ') eta₁]
          with ω hω
        simp only [discountedReturnTrunc_def, discountedReturn_def]
        have h_summ_ω : Summable fun t : ℕ ↦
            γ ^ t *
              let xt := closedLoopState (Xi := Xi) F hF piStar x₁ ω t
              c xt.1 (piStar xt (ω t).2).1 (ω t).1 :=
          Summable.of_norm_bounded h_geom_summ fun t ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
            exact mul_le_mul_of_nonneg_left
              ((hC _ (Subtype.property _) _ (Subtype.property _) _ (hω t)).trans
                (le_max_left C 0)) (pow_nonneg hγ₀ t)
        exact h_summ_ω.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  exact hasFDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball h_unif_dg
    (fun n _ hθ' ↦ hasFDerivAt_expected_discountedReturnTrunc c hc_joint F hF hF_joint hXi
      varpi hw hf γ C hγ₀ hC piStar hpi_meas hbvm.eps_pos hbvm.ball_subset
      hbvm.contDiff_density hpos hbvm.score_sq_density_dom x₁ eta₁ n hθ')
    h_pt_lim hθ

/-- **Gradient formula for expected discounted return**:
for $g(\theta) = V_\theta^{\pi^*}(x_1, \eta_1)$, $g$ is differentiable on
$B_{\epsilon/2}(\theta^*)$ with gradient
$$\nabla g(\theta) = \mathbb{E}_{\mathbb{P}_\theta}\!\left[\sum_{t=1}^\infty \gamma^{t-1}
c(x_t, \pi^*(x_t, \eta_t), \xi_t) S_{\theta, t}\right].$$ -/
theorem grad_policyValue_eq
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hc_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ c p.1 p.2.1 p.2.2))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    {VStar : BoundedContextFun X H}
    (piStar : X → H → U) (hpi_meas : ∀ h : H, Measurable (fun x : X ↦ (piStar x h).1))
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)}
    (x₁ : X) (eta₁ : H)
    (hbvm : BvMAssumptions (dX := dX) (dU := dU) (dXi := dXi) (dTheta := dTheta)
      (X := X) (U := U) Xi Theta c F hF q f hw γ VStar piStar thetaStar)
    (hpos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.ball thetaStar hbvm.eps, 0 < f h θ ξ)
    (VTheta : EuclideanSpace ℝ (Fin dTheta) → BoundedContextFun X H)
    (hVTheta_eq : ∀ θ ∈ Metric.ball thetaStar (hbvm.eps / 2),
      ∀ (hθ_Theta : θ ∈ Theta)
        (hpol_meas : ∀ V : BoundedContextFun X H, ∀ h : H,
          Measurable fun x : X ↦
            bellmanActionVal (Xi := Xi) c F hF varpi (fun h' ξ ↦ f h' θ ξ) γ V x h (piStar x h)),
      VTheta θ = policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas
        piStar hθ_Theta hpol_meas)
    {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Metric.ball thetaStar (hbvm.eps / 2)) :
    let _ : MeasurableSpace H := ⊤
    DifferentiableAt ℝ (fun θ' ↦ (VTheta θ').1 (DiscreteSpace.mk (x₁, eta₁))) θ ∧
      gradient (fun θ' ↦ (VTheta θ').1 (DiscreteSpace.mk (x₁, eta₁))) θ =
        ∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
          sensitivityTerm (Xi := Xi) c F hF f piStar γ x₁ θ ω
          ∂(paramProcessLaw Xi f hw eta₁ θ) := by
  have hfderiv := hasFDerivAt_policyValue c hc_joint F hF hF_joint hXi varpi hw hf
    γ C hγ₀ hγ₁ hC hc_meas hF_meas piStar hpi_meas x₁ eta₁ hbvm hpos VTheta hVTheta_eq hθ
  refine ⟨hfderiv.differentiableAt, ?_⟩
  rw [hfderiv.hasGradientAt.gradient]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin dTheta))).symm_apply_apply _

/-- **Linearized Bellman fixed-point characterization**: differentiating the Bellman fixed-point
equation
$V_\theta^{\pi^*} = \mathcal{T}_\theta^{\pi^*} V_\theta^{\pi^*}$ yields the linearized fixed-point
equation for $\nabla_\theta V_\theta^{\pi^*}(x, \eta)$ on
$\mathcal{X} \times \mathcal{H} \times B_{\epsilon/2}(\theta^*)$. -/
theorem grad_policyValue_fixed_point_eq
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hc_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ c p.1 p.2.1 p.2.2))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    {VStar : BoundedContextFun X H}
    (piStar : X → H → U) (hpi_meas : ∀ h : H, Measurable (fun x : X ↦ (piStar x h).1))
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)}
    (hbvm : BvMAssumptions (dX := dX) (dU := dU) (dXi := dXi) (dTheta := dTheta)
      (X := X) (U := U) Xi Theta c F hF q f hw γ VStar piStar thetaStar)
    (hpos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.ball thetaStar hbvm.eps, 0 < f h θ ξ)
    (VTheta : EuclideanSpace ℝ (Fin dTheta) → BoundedContextFun X H)
    (hVTheta_eq : ∀ θ ∈ Metric.ball thetaStar (hbvm.eps / 2),
      ∀ (hθ_Theta : θ ∈ Theta)
        (hpol_meas : ∀ V : BoundedContextFun X H, ∀ h : H,
          Measurable fun x : X ↦
            bellmanActionVal (Xi := Xi) c F hF varpi (fun h' ξ ↦ f h' θ ξ) γ V x h (piStar x h)),
      VTheta θ = policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas
        piStar hθ_Theta hpol_meas)
    {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Metric.ball thetaStar (hbvm.eps / 2))
    (x : X) (h : H) :
    let gradV : EuclideanSpace ℝ (Fin dTheta) → X → H → EuclideanSpace ℝ (Fin dTheta) :=
      fun θ' x' h' ↦ gradient (fun θ'' ↦ (VTheta θ'').1 (DiscreteSpace.mk (x', h'))) θ'
    gradV θ x h =
      (∫ ξ in Xi,
        (stageContinuation (Xi := Xi) c F hF varpi γ (VTheta θ) x h (piStar x h) ξ * f h θ ξ) •
          scoreVec f h θ ξ) +
      γ • ∫ ξ in Xi,
        f h θ ξ • (∑ h' : H, varpi h h' •
          gradV θ (nextState (Xi := Xi) F hF x (piStar x h) ξ) h') := by
  intro gradV
  let _ : MeasurableSpace H := ⊤
  have hθ_Theta : ∀ θ' ∈ Metric.ball thetaStar (hbvm.eps / 2), θ' ∈ Theta := fun θ' hθ' ↦
    hbvm.ball_subset (Metric.ball_subset_ball (half_le_self hbvm.eps_pos.le) hθ')
  have hpol_meas : ∀ θ' ∈ Metric.ball thetaStar (hbvm.eps / 2),
      ∀ V : BoundedContextFun X H, ∀ h : H,
        Measurable fun x : X ↦
          bellmanActionVal (Xi := Xi) c F hF varpi (fun h' ξ ↦ f h' θ' ξ) γ V x h (piStar x h) :=
    fun θ' _ V h' ↦ measurable_bellmanActionVal_policy c hc_joint F hF hF_joint hXi varpi
      (fun h'' ↦ hf.1 h'' θ') γ piStar hpi_meas V h'
  obtain ⟨D₀, hD₀_int, hD₀_le⟩ := exists_density_dom_closedBall_half hf hbvm.eps_pos
    hbvm.ball_subset hbvm.contDiff_density hpos hbvm.score_sq_density_dom
  obtain ⟨D₁, hD₁_int, hD₁_le⟩ := exists_grad_density_dom_closedBall_half hf hbvm.eps_pos
    hbvm.ball_subset hbvm.contDiff_density hpos hbvm.score_sq_density_dom
  have h_sub_ball : Metric.ball thetaStar (hbvm.eps / 2) ⊆ Metric.ball thetaStar hbvm.eps :=
    Metric.ball_subset_ball (half_le_self hbvm.eps_pos.le)
  have h_open : IsOpen (Metric.ball thetaStar (hbvm.eps / 2)) := Metric.isOpen_ball
  have h_nhds : Metric.ball thetaStar (hbvm.eps / 2) ∈ 𝓝 θ := h_open.mem_nhds hθ
  have h_fderiv_pt : ∀ (x' : X) (h' : H) {θ' : EuclideanSpace ℝ (Fin dTheta)}
      (hθ' : θ' ∈ Metric.ball thetaStar (hbvm.eps / 2)),
      HasFDerivAt (fun θ'' ↦ (VTheta θ'').1 (DiscreteSpace.mk (x', h')))
        (innerSL ℝ (gradV θ' x' h')) θ' := by
    intro x' h' θ' hθ'
    have hfd := hasFDerivAt_policyValue c hc_joint F hF hF_joint hXi varpi hw hf
      γ C hγ₀ hγ₁ hC hc_meas hF_meas piStar hpi_meas x' h' hbvm hpos VTheta hVTheta_eq hθ'
    have hg_eq : gradV θ' x' h' =
        ∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
          sensitivityTerm (Xi := Xi) c F hF f piStar γ x' θ' ω
          ∂(paramProcessLaw Xi f hw h' θ') := by
      dsimp only [gradV]
      rw [hfd.hasGradientAt.gradient]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin dTheta))).symm_apply_apply _
    rw [hg_eq]
    exact hfd
  -- Uniform bound on `‖gradV θ' x' h'‖` across `(θ', x', h')`
  obtain ⟨g_dom, hg_int, hg_le⟩ := hbvm.score_sq_density_dom
  let B_max : ℝ := ∑ h' : H, ∫ ξ in Xi, g_dom h' ξ
  have hB_max_nn : 0 ≤ B_max := (score_sq_integrable_and_le_of_dom hXi varpi hw hf hbvm.eps_pos
    hbvm.ball_subset hbvm.contDiff_density hpos hg_int hg_le h
    (Metric.ball_subset_closedBall hθ) 0).1
  have h_geom1 : Summable fun t : ℕ ↦ (t : ℝ) * γ ^ t := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (by rw [Real.norm_of_nonneg hγ₀]; exact hγ₁)
  have h_geom0 : Summable fun t : ℕ ↦ (1 : ℝ) * γ ^ t := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 0
      (by rw [Real.norm_of_nonneg hγ₀]; exact hγ₁)
  have ha_summ : Summable fun t : ℕ ↦ (max C 0 * Real.sqrt B_max) * ((t + 1 : ℝ) * γ ^ t) :=
    ((h_geom1.add h_geom0).congr fun t ↦ by ring).mul_left _
  let M_grad : ℝ := ∑' t : ℕ, (max C 0 * Real.sqrt B_max) * ((t + 1 : ℝ) * γ ^ t)
  have h_grad_unif : ∀ (x' : X) (h' : H) {θ' : EuclideanSpace ℝ (Fin dTheta)}
      (_ : θ' ∈ Metric.ball thetaStar (hbvm.eps / 2)),
      ‖gradV θ' x' h'‖ ≤ M_grad := by
    intro x' h' θ' hθ'
    have hg_eq := (grad_policyValue_eq c hc_joint F hF hF_joint hXi varpi hw hf
      γ C hγ₀ hγ₁ hC hc_meas hF_meas piStar hpi_meas x' h' hbvm hpos VTheta hVTheta_eq hθ').2
    change gradV θ' x' h' = _ at hg_eq
    rw [hg_eq]
    have hθ'_cb : θ' ∈ Metric.closedBall thetaStar (hbvm.eps / 2) :=
      Metric.ball_subset_closedBall hθ'
    have hθ'_ball : θ' ∈ Metric.ball thetaStar hbvm.eps := h_sub_ball hθ'
    have hprob : IsProbabilityMeasure (paramProcessLaw Xi f hw h' θ') :=
      isProbabilityMeasure_paramProcessLaw hf hw h' (hθ_Theta θ' hθ')
    have h_s_bound : ∀ s : ℕ,
        (∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
          ‖scoreVec f (ω s).2 θ' (ω s).1‖
          ∂(paramProcessLaw Xi f hw h' θ')) ≤ Real.sqrt B_max := by
      intro s
      have h_l2 := score_sq_integrable_and_le_of_dom hXi varpi hw hf hbvm.eps_pos
        hbvm.ball_subset hbvm.contDiff_density hpos hg_int hg_le h' hθ'_cb s
      exact (integrable_and_integral_norm_le_sqrt_of_sq_le
        (aestronglyMeasurable_scoreVec_path hXi varpi hw hf hbvm.contDiff_density
          hpos h' (hθ_Theta θ' hθ') hθ'_ball s)
        h_l2.2.1 hB_max_nn h_l2.2.2).2
    have h_s_int : ∀ s : ℕ,
        Integrable (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
          ‖scoreVec f (ω s).2 θ' (ω s).1‖)
          (paramProcessLaw Xi f hw h' θ') := by
      intro s
      have h_l2 := score_sq_integrable_and_le_of_dom hXi varpi hw hf hbvm.eps_pos
        hbvm.ball_subset hbvm.contDiff_density hpos hg_int hg_le h' hθ'_cb s
      exact (integrable_and_integral_norm_le_sqrt_of_sq_le
        (aestronglyMeasurable_scoreVec_path hXi varpi hw hf hbvm.contDiff_density
          hpos h' (hθ_Theta θ' hθ') hθ'_ball s)
        h_l2.2.1 hB_max_nn h_l2.2.2).1.norm
    have h_term_le : ∀ t : ℕ,
        (∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
          ‖(γ ^ t *
            let xt := closedLoopState (Xi := Xi) F hF piStar x' ω t
            c xt.1 (piStar xt (ω t).2).1 (ω t).1) •
            cumScore f θ' (t + 1) ω‖
          ∂(paramProcessLaw Xi f hw h' θ')) ≤
        (max C 0 * Real.sqrt B_max) * ((t + 1 : ℝ) * γ ^ t) := by
      intro t
      calc
        (∫ ω, ‖(γ ^ t *
              let xt := closedLoopState (Xi := Xi) F hF piStar x' ω t
              c xt.1 (piStar xt (ω t).2).1 (ω t).1) •
              cumScore f θ' (t + 1) ω‖
            ∂(paramProcessLaw Xi f hw h' θ'))
          ≤ ∫ ω, (γ ^ t * max C 0) * ∑ s ∈ Finset.range (t + 1),
              ‖scoreVec f (ω s).2 θ' (ω s).1‖
            ∂(paramProcessLaw Xi f hw h' θ') := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
                ((integrable_finset_sum _ fun s _ ↦ h_s_int s).const_mul _) ?_
              filter_upwards [ae_mem_Xi_paramProcessLaw hXi varpi hw hf (hθ_Theta θ' hθ') h']
                with ω hω
              rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
              refine mul_le_mul ?_ (norm_sum_le _ _) (norm_nonneg _)
                (mul_nonneg (pow_nonneg hγ₀ t) (le_max_right C 0))
              exact mul_le_mul_of_nonneg_left
                ((hC _ (Subtype.property _) _ (Subtype.property _) _ (hω t)).trans
                  (le_max_left C 0)) (pow_nonneg hγ₀ t)
        _ = (γ ^ t * max C 0) * ∑ s ∈ Finset.range (t + 1),
              ∫ ω, ‖scoreVec f (ω s).2 θ' (ω s).1‖
              ∂(paramProcessLaw Xi f hw h' θ') := by
            rw [integral_const_mul, integral_finset_sum _ fun s _ ↦ h_s_int s]
        _ ≤ (γ ^ t * max C 0) * ∑ _s ∈ Finset.range (t + 1), Real.sqrt B_max :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ h_s_bound s)
              (mul_nonneg (pow_nonneg hγ₀ t) (le_max_right C 0))
        _ = (max C 0 * Real.sqrt B_max) * ((t + 1 : ℝ) * γ ^ t) := by
            simp [Finset.sum_const, nsmul_eq_mul]
            ring
    have h_summ_sens : Summable fun t : ℕ ↦
        (∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
          ‖(γ ^ t *
            let xt := closedLoopState (Xi := Xi) F hF piStar x' ω t
            c xt.1 (piStar xt (ω t).2).1 (ω t).1) •
            cumScore f θ' (t + 1) ω‖
          ∂(paramProcessLaw Xi f hw h' θ')) :=
      Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        h_term_le ha_summ
    simp only [sensitivityTerm_def]
    refine (norm_integral_le_integral_norm _).trans ?_
    have h_tsum_le :
        (∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
          ‖∑' t : ℕ,
            (γ ^ t *
              let xt := closedLoopState (Xi := Xi) F hF piStar x' ω t
              c xt.1 (piStar xt (ω t).2).1 (ω t).1) •
              cumScore f θ' (t + 1) ω‖
          ∂(paramProcessLaw Xi f hw h' θ')) ≤
        ∑' t : ℕ, ∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
          ‖(γ ^ t *
            let xt := closedLoopState (Xi := Xi) F hF piStar x' ω t
            c xt.1 (piStar xt (ω t).2).1 (ω t).1) •
            cumScore f θ' (t + 1) ω‖
          ∂(paramProcessLaw Xi f hw h' θ') := by
      have ha_nn : ∀ t : ℕ, 0 ≤ (max C 0 * Real.sqrt B_max) * ((t + 1 : ℝ) * γ ^ t) := fun t ↦
        mul_nonneg (mul_nonneg (le_max_right C 0) (Real.sqrt_nonneg B_max))
          (mul_nonneg (by positivity) (pow_nonneg hγ₀ t))
      have h_int_vec_t : ∀ t : ℕ, Integrable
          (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
            (γ ^ t *
              let xt := closedLoopState (Xi := Xi) F hF piStar x' ω t
              c xt.1 (piStar xt (ω t).2).1 (ω t).1) •
              cumScore f θ' (t + 1) ω)
          (paramProcessLaw Xi f hw h' θ') := by
        intro t
        have h_eq : (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
            (γ ^ t *
              let xt := closedLoopState (Xi := Xi) F hF piStar x' ω t
              c xt.1 (piStar xt (ω t).2).1 (ω t).1) •
              cumScore f θ' (t + 1) ω) =
            fun ω ↦ ∑ s ∈ Finset.range (t + 1),
              (γ ^ t *
                let xt := closedLoopState (Xi := Xi) F hF piStar x' ω t
                c xt.1 (piStar xt (ω t).2).1 (ω t).1) •
                scoreVec f (ω s).2 θ' (ω s).1 := by
          ext ω; simp only [cumScore_def, Finset.smul_sum]
        rw [h_eq]
        exact integrable_finset_sum _ fun s _ ↦
          integrable_cost_mul_scoreVec_path c hc_joint F hF hF_joint hXi varpi hw hf
            γ C hγ₀ hC piStar hpi_meas hbvm.eps_pos hbvm.ball_subset
            hbvm.contDiff_density hpos hbvm.score_sq_density_dom x' h' hθ'_cb t s
      have h_int_t : ∀ t : ℕ, Integrable
          (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
            ‖(γ ^ t *
              let xt := closedLoopState (Xi := Xi) F hF piStar x' ω t
              c xt.1 (piStar xt (ω t).2).1 (ω t).1) •
              cumScore f θ' (t + 1) ω‖)
          (paramProcessLaw Xi f hw h' θ') := fun t ↦ (h_int_vec_t t).norm
      have h_lint_le :
          (∫⁻ ω, ‖∑' t : ℕ,
              (γ ^ t *
                let xt := closedLoopState (Xi := Xi) F hF piStar x' ω t
                c xt.1 (piStar xt (ω t).2).1 (ω t).1) •
                cumScore f θ' (t + 1) ω‖ₑ
            ∂(paramProcessLaw Xi f hw h' θ')) ≤
          ∑' t : ℕ, ENNReal.ofReal
            (∫ ω, ‖(γ ^ t *
              let xt := closedLoopState (Xi := Xi) F hF piStar x' ω t
              c xt.1 (piStar xt (ω t).2).1 (ω t).1) •
              cumScore f θ' (t + 1) ω‖
            ∂(paramProcessLaw Xi f hw h' θ')) := by
        calc
          (∫⁻ ω, ‖∑' t : ℕ,
              (γ ^ t *
                let xt := closedLoopState (Xi := Xi) F hF piStar x' ω t
                c xt.1 (piStar xt (ω t).2).1 (ω t).1) •
                cumScore f θ' (t + 1) ω‖ₑ
            ∂(paramProcessLaw Xi f hw h' θ'))
            ≤ ∫⁻ ω, ∑' t : ℕ, ‖(γ ^ t *
                let xt := closedLoopState (Xi := Xi) F hF piStar x' ω t
                c xt.1 (piStar xt (ω t).2).1 (ω t).1) •
                cumScore f θ' (t + 1) ω‖ₑ
              ∂(paramProcessLaw Xi f hw h' θ') :=
              lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm
          _ = ∑' t : ℕ, ∫⁻ ω, ‖(γ ^ t *
                let xt := closedLoopState (Xi := Xi) F hF piStar x' ω t
                c xt.1 (piStar xt (ω t).2).1 (ω t).1) •
                cumScore f θ' (t + 1) ω‖ₑ
              ∂(paramProcessLaw Xi f hw h' θ') :=
              lintegral_tsum fun t ↦ (h_int_vec_t t).aemeasurable.eNorm
          _ = ∑' t : ℕ, ENNReal.ofReal
                (∫ ω, ‖(γ ^ t *
                  let xt := closedLoopState (Xi := Xi) F hF piStar x' ω t
                  c xt.1 (piStar xt (ω t).2).1 (ω t).1) •
                  cumScore f θ' (t + 1) ω‖
                ∂(paramProcessLaw Xi f hw h' θ')) := by
              refine tsum_congr fun t ↦ ?_
              simp only [← ofReal_norm]
              rw [← ofReal_integral_eq_lintegral_ofReal (h_int_t t)
                (ae_of_all _ fun _ ↦ norm_nonneg _)]
      have h_summ_ofReal : Summable fun t : ℕ ↦
          ENNReal.ofReal (∫ ω, ‖(γ ^ t *
              let xt := closedLoopState (Xi := Xi) F hF piStar x' ω t
              c xt.1 (piStar xt (ω t).2).1 (ω t).1) •
              cumScore f θ' (t + 1) ω‖
            ∂(paramProcessLaw Xi f hw h' θ')) := CompleteLattice.summable
      have h_top_lt : (∑' t : ℕ,
          ENNReal.ofReal (∫ ω, ‖(γ ^ t *
              let xt := closedLoopState (Xi := Xi) F hF piStar x' ω t
              c xt.1 (piStar xt (ω t).2).1 (ω t).1) •
              cumScore f θ' (t + 1) ω‖
            ∂(paramProcessLaw Xi f hw h' θ'))) < ⊤ := by
        refine (tsum_le_tsum fun t ↦ ENNReal.ofReal_le_ofReal (h_term_le t)).trans_lt ?_
        rw [← ENNReal.ofReal_tsum_of_nonneg ha_nn ha_summ]
        exact ENNReal.ofReal_lt_top
      have h_int_norm_sum : Integrable
          (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
            ‖∑' t : ℕ,
              (γ ^ t *
                let xt := closedLoopState (Xi := Xi) F hF piStar x' ω t
                c xt.1 (piStar xt (ω t).2).1 (ω t).1) •
                cumScore f θ' (t + 1) ω‖)
          (paramProcessLaw Xi f hw h' θ') := by
        refine ⟨(AEStronglyMeasurable.tsum fun t ↦
          (h_int_vec_t t).aestronglyMeasurable).norm, ?_⟩
        rw [hasFiniteIntegral_def]
        simp_rw [eNorm_norm]
        exact h_lint_le.trans_lt h_top_lt
      rw [← ENNReal.ofReal_le_ofReal_iff
          (tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _),
        ofReal_integral_eq_lintegral_ofReal h_int_norm_sum (ae_of_all _ fun _ ↦ norm_nonneg _),
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) h_summ_sens]
      simp only [ofReal_norm]
      exact h_lint_le
    exact h_tsum_le.trans (h_summ_sens.tsum_mono ha_summ h_term_le)
  -- Differentiate the Bellman equation `VTheta θ' (x, h) = ∫ ξ in Xi, stageContinuation * f`
  let F_bell : EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ := fun θ' ξ ↦
    stageContinuation (Xi := Xi) c F hF varpi γ (VTheta θ') x h (piStar x h) ξ * f h θ' ξ
  let vec_bell : EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dTheta) := fun θ' ξ ↦
    (stageContinuation (Xi := Xi) c F hF varpi γ (VTheta θ') x h (piStar x h) ξ * f h θ' ξ) •
      scoreVec f h θ' ξ +
    γ • (f h θ' ξ • ∑ h' : H, varpi h h' •
      gradV θ' (nextState (Xi := Xi) F hF x (piStar x h) ξ) h')
  let F'_bell : EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) →
      (EuclideanSpace ℝ (Fin dTheta) →L[ℝ] ℝ) := fun θ' ξ ↦
    innerSL ℝ (vec_bell θ' ξ)
  have h_bell_eq : ∀ θ' ∈ Metric.ball thetaStar (hbvm.eps / 2),
      (VTheta θ').1 (DiscreteSpace.mk (x, h)) = ∫ ξ in Xi, F_bell θ' ξ := by
    intro θ' hθ'
    rw [hVTheta_eq θ' hθ' (hθ_Theta θ' hθ') (hpol_meas θ' hθ'),
      ← policyBellmanOp_policyValue c F hF hXi varpi hw f hf
      γ C hγ₀ hγ₁ hC hc_meas hF_meas piStar (hθ_Theta θ' hθ') (hpol_meas θ' hθ'),
      policyBellmanOp_apply, bellmanActionVal_def]
    dsimp only [F_bell]
    rw [hVTheta_eq θ' hθ' (hθ_Theta θ' hθ') (hpol_meas θ' hθ')]
  have h_V_norm : ∀ θ' ∈ Metric.ball thetaStar (hbvm.eps / 2),
      ‖(VTheta θ').1‖ ≤ max C 0 / (1 - γ) := by
    intro θ' hθ'
    rw [hVTheta_eq θ' hθ' (hθ_Theta θ' hθ') (hpol_meas θ' hθ')]
    exact norm_policyValue_le c F hF hXi varpi hw hf γ C hγ₀ hγ₁ hC hc_meas hF_meas
      piStar (hθ_Theta θ' hθ') (hpol_meas θ' hθ')
  have h_diff_bell : ∀ ξ ∈ Xi, ∀ θ' ∈ Metric.ball thetaStar (hbvm.eps / 2),
      HasFDerivAt (fun θ'' ↦ F_bell θ'' ξ) (F'_bell θ' ξ) θ' := by
    intro ξ hξ θ' hθ'
    have hθ'_ball : θ' ∈ Metric.ball thetaStar hbvm.eps := h_sub_ball hθ'
    have h_f_diff : DifferentiableAt ℝ (fun θ'' ↦ f h θ'' ξ) θ' :=
      ((hbvm.contDiff_density h ξ hξ).differentiableOn one_ne_zero).differentiableAt
        (Metric.isOpen_ball.mem_nhds hθ'_ball)
    have h_f_fd : HasFDerivAt (fun θ'' ↦ f h θ'' ξ)
        (innerSL ℝ (f h θ' ξ • scoreVec f h θ' ξ)) θ' := by
      rw [← gradient_log_density_eq hbvm.contDiff_density hpos h hξ hθ'_ball]
      exact h_f_diff.hasGradientAt.hasFDerivAt
    have h_sc_fd : HasFDerivAt
        (fun θ'' ↦ stageContinuation (Xi := Xi) c F hF varpi γ (VTheta θ'') x h (piStar x h) ξ)
        (innerSL ℝ (γ • ∑ h' : H, varpi h h' •
          gradV θ' (nextState (Xi := Xi) F hF x (piStar x h) ξ) h')) θ' := by
      have h_sum_fd : HasFDerivAt
          (fun θ'' ↦ ∑ h' : H, varpi h h' *
            (VTheta θ'').1 (DiscreteSpace.mk (nextState (Xi := Xi) F hF x (piStar x h) ξ, h')))
          (∑ h' : H, varpi h h' •
            innerSL ℝ (gradV θ' (nextState (Xi := Xi) F hF x (piStar x h) ξ) h')) θ' := by
        simp_rw [← smul_eq_mul]
        exact HasFDerivAt.fun_sum (u := Finset.univ) fun h' _ ↦
          (h_fderiv_pt (nextState (Xi := Xi) F hF x (piStar x h) ξ) h' hθ').const_smul
            (varpi h h')
      have h_tot_fd := (h_sum_fd.const_smul γ).const_add (c x.1 (piStar x h).1 ξ)
      refine h_tot_fd.congr_fderiv ?_
      ext v
      simp [map_sum, map_smul]
    have h_mul_fd := h_sc_fd.mul h_f_fd
    refine h_mul_fd.congr_fderiv ?_
    ext v
    dsimp only [F'_bell, vec_bell]
    rw [map_add, map_smul, map_smul, map_smul, smul_smul]
    simp [mul_comm, mul_assoc, mul_left_comm]
  let D_bell : EuclideanSpace ℝ (Fin dXi) → ℝ := fun ξ ↦
    (C + γ * (max C 0 / (1 - γ))) * D₁ ξ + γ * M_grad * D₀ ξ
  have hD_bell_int : IntegrableOn D_bell Xi volume :=
    (hD₁_int.const_mul _).add (hD₀_int.const_mul _)
  have h_bound_bell : ∀ᵐ ξ ∂(volume.restrict Xi), ∀ θ' ∈ Metric.ball thetaStar (hbvm.eps / 2),
      ‖F'_bell θ' ξ‖ ≤ D_bell ξ := by
    filter_upwards [ae_restrict_mem hXi] with ξ hξ θ' hθ'
    have hθ'_ball : θ' ∈ Metric.ball thetaStar hbvm.eps := h_sub_ball hθ'
    have hθ'_cb : θ' ∈ Metric.closedBall thetaStar (hbvm.eps / 2) :=
      Metric.ball_subset_closedBall hθ'
    have h_sc_le :
        |stageContinuation (Xi := Xi) c F hF varpi γ (VTheta θ') x h (piStar x h) ξ| ≤
        C + γ * (max C 0 / (1 - γ)) :=
      (abs_stageContinuation_le hF hw hγ₀ hC (VTheta θ') x h (piStar x h) hξ).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (h_V_norm θ' hθ') hγ₀) C)
    have h_sc_nn : 0 ≤ C + γ * (max C 0 / (1 - γ)) :=
      (abs_nonneg _).trans h_sc_le
    have h_t1 : ‖(stageContinuation (Xi := Xi) c F hF varpi γ (VTheta θ') x h (piStar x h) ξ *
        f h θ' ξ) • scoreVec f h θ' ξ‖ ≤ (C + γ * (max C 0 / (1 - γ))) * D₁ ξ := by
      rw [← smul_smul, norm_smul, Real.norm_eq_abs,
        ← gradient_log_density_eq hbvm.contDiff_density hpos h hξ hθ'_ball]
      exact mul_le_mul h_sc_le (hD₁_le h ξ hξ θ' hθ'_cb) (norm_nonneg _) h_sc_nn
    have h_sum_grad_le : ‖∑ h' : H, varpi h h' •
        gradV θ' (nextState (Xi := Xi) F hF x (piStar x h) ξ) h'‖ ≤ M_grad := by
      calc
        ‖∑ h' : H, varpi h h' • gradV θ' _ h'‖
          ≤ ∑ h' : H, ‖varpi h h' • gradV θ' _ h'‖ := norm_sum_le _ _
        _ ≤ ∑ h' : H, varpi h h' * M_grad := by
            refine Finset.sum_le_sum fun h' _ ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (hw.1 h h')]
            exact mul_le_mul_of_nonneg_left (h_grad_unif _ h' hθ') (hw.1 h h')
        _ = (∑ h' : H, varpi h h') * M_grad := (Finset.sum_mul _ _ _).symm
        _ = M_grad := by rw [hw.2 h, one_mul]
    have h_t2 : ‖γ • (f h θ' ξ • ∑ h' : H, varpi h h' •
        gradV θ' (nextState (Xi := Xi) F hF x (piStar x h) ξ) h')‖ ≤ γ * M_grad * D₀ ξ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hγ₀,
        Real.norm_of_nonneg (hf.2.1 h θ' ξ)]
      have h_mul1 : f h θ' ξ * ‖∑ h' : H, varpi h h' • gradV θ' _ h'‖ ≤ D₀ ξ * M_grad :=
        mul_le_mul (hD₀_le h ξ hξ θ' hθ'_cb) h_sum_grad_le (norm_nonneg _)
          ((hf.2.1 h θ' ξ).trans (hD₀_le h ξ hξ θ' hθ'_cb))
      calc
        γ * (f h θ' ξ * ‖∑ h' : H, varpi h h' • gradV θ' _ h'‖)
          ≤ γ * (D₀ ξ * M_grad) := mul_le_mul_of_nonneg_left h_mul1 hγ₀
        _ = γ * M_grad * D₀ ξ := by ring
    dsimp only [F'_bell, vec_bell, D_bell]
    rw [innerSL_apply_norm]
    exact (norm_add_le _ _).trans (add_le_add h_t1 h_t2)
  have hae_vec_meas : AEStronglyMeasurable (vec_bell θ) (volume.restrict Xi) := by
    let Fk : ℕ → EuclideanSpace ℝ (Fin dXi) → EuclideanSpace ℝ (Fin dTheta) := fun k ξ ↦
      WithLp.toLp 2 fun i : Fin dTheta ↦
        ((k : ℝ) + 1) *
          (F_bell (θ + ((1 : ℝ) / ((k : ℝ) + 1)) • EuclideanSpace.single i 1) ξ - F_bell θ ξ)
    have hFk_meas : ∀ k : ℕ, Measurable (Fk k) := by
      intro k
      refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i ↦ ?_)
      exact measurable_const.mul
        (((measurable_stageContinuation hF hXi hc_meas hF_meas varpi γ _ x h (piStar x h)).mul
            (hf.1 h _)).sub
          ((measurable_stageContinuation hF hXi hc_meas hF_meas varpi γ _ x h (piStar x h)).mul
            (hf.1 h θ)))
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hFk_meas k).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hXi] with ξ hξ
    have h_idx : ∀ i : Fin dTheta, Tendsto (fun k : ℕ ↦
        ((k : ℝ) + 1) *
          (F_bell (θ + ((1 : ℝ) / ((k : ℝ) + 1)) • EuclideanSpace.single i 1) ξ - F_bell θ ξ))
        atTop (𝓝 ((vec_bell θ ξ).ofLp i)) := by
      intro i
      have h_line : HasDerivAt (fun t : ℝ ↦ θ + t • EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i 1)).const_add θ
      have h_line0 : θ + (0 : ℝ) • EuclideanSpace.single i 1 = θ := by simp
      have h_dir : HasDerivAt (fun t : ℝ ↦ F_bell (θ + t • EuclideanSpace.single i 1) ξ)
          ⟪vec_bell θ ξ, EuclideanSpace.single i 1⟫ (0 : ℝ) := by
        have h1 := (h_line0 ▸ (h_diff_bell ξ hξ θ hθ)).comp_hasDerivAt (0 : ℝ) h_line
        simpa only [Function.comp_def, zero_smul, add_zero, F'_bell, innerSL_apply_apply] using h1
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
    exact ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr h_idx)
  have h_rhs_fd : HasFDerivAt (fun θ' ↦ ∫ ξ in Xi, F_bell θ' ξ) (∫ ξ in Xi, F'_bell θ ξ) θ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le h_nhds ?_ ?_
      ((InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin dTheta))).continuous.comp_aestronglyMeasurable hae_vec_meas)
      h_bound_bell hD_bell_int
      (by filter_upwards [ae_restrict_mem hXi] with ξ hξ θ' hθ'; exact h_diff_bell ξ hξ θ' hθ')
    · filter_upwards [h_nhds] with θ' hθ'
      exact ((measurable_stageContinuation hF hXi hc_meas hF_meas varpi γ (VTheta θ') x h
        (piStar x h)).mul (hf.1 h θ')).aestronglyMeasurable
    · exact integrableOn_stageContinuation_mul_density hF hXi hc_meas hF_meas hw hγ₀ hC
        (hf.1 h θ) (hf.2.1 h θ) (hf.2.2 h θ (hθ_Theta θ hθ)) (VTheta θ) x h (piStar x h)
  have h_lhs_fd : HasFDerivAt (fun θ' ↦ ∫ ξ in Xi, F_bell θ' ξ) (innerSL ℝ (gradV θ x h)) θ :=
    (h_fderiv_pt x h hθ).congr_of_eventuallyEq
      (by filter_upwards [h_nhds] with θ' hθ'; exact (h_bell_eq θ' hθ').symm)
  have h_eq_fd : innerSL ℝ (gradV θ x h) = ∫ ξ in Xi, F'_bell θ ξ :=
    h_lhs_fd.unique h_rhs_fd
  have h_comm : (∫ ξ in Xi, F'_bell θ ξ) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin dTheta)))
        (∫ ξ in Xi, vec_bell θ ξ) := by
    change (∫ ξ in Xi,
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin dTheta))) (vec_bell θ ξ)) = _
    exact (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin dTheta))).toContinuousLinearEquiv.integral_comp_comm _
  rw [h_comm] at h_eq_fd
  have h_vec_eq : gradV θ x h = ∫ ξ in Xi, vec_bell θ ξ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin dTheta))).injective h_eq_fd
  have h_int_vec : IntegrableOn (vec_bell θ) Xi volume := by
    refine hD_bell_int.mono' hae_vec_meas ?_
    filter_upwards [h_bound_bell] with ξ hξ
    have h1 := hξ θ hθ
    dsimp only [F'_bell] at h1
    rwa [innerSL_apply_norm] at h1
  have h_t1_int : IntegrableOn
      (fun ξ ↦ (stageContinuation (Xi := Xi) c F hF varpi γ (VTheta θ) x h (piStar x h) ξ *
        f h θ ξ) • scoreVec f h θ ξ) Xi volume := by
    refine (hD₁_int.const_mul (C + γ * (max C 0 / (1 - γ)))).mono' ?_ ?_
    · have h_sc_m := measurable_stageContinuation hF hXi hc_meas hF_meas varpi γ (VTheta θ) x h
        (piStar x h)
      exact (h_sc_m.mul (hf.1 h θ)).aestronglyMeasurable.smul
        (aestronglyMeasurable_scoreVec_restrict hXi hf hbvm.contDiff_density hpos h
          (h_sub_ball hθ))
    · filter_upwards [ae_restrict_mem hXi] with ξ hξ
      have hθ_ball : θ ∈ Metric.ball thetaStar hbvm.eps := h_sub_ball hθ
      have hθ_cb : θ ∈ Metric.closedBall thetaStar (hbvm.eps / 2) :=
        Metric.ball_subset_closedBall hθ
      have h_sc_le :
          |stageContinuation (Xi := Xi) c F hF varpi γ (VTheta θ) x h (piStar x h) ξ| ≤
          C + γ * (max C 0 / (1 - γ)) :=
        (abs_stageContinuation_le hF hw hγ₀ hC (VTheta θ) x h (piStar x h) hξ).trans
          (add_le_add_right (mul_le_mul_of_nonneg_left (h_V_norm θ hθ) hγ₀) C)
      rw [← smul_smul, norm_smul, Real.norm_eq_abs,
        ← gradient_log_density_eq hbvm.contDiff_density hpos h hξ hθ_ball]
      exact mul_le_mul h_sc_le (hD₁_le h ξ hξ θ hθ_cb) (norm_nonneg _)
        ((abs_nonneg _).trans h_sc_le)
  have h_t2_int : IntegrableOn
      (fun ξ ↦ γ • (f h θ ξ • ∑ h' : H, varpi h h' •
        gradV θ (nextState (Xi := Xi) F hF x (piStar x h) ξ) h')) Xi volume := by
    have h_eq : (fun ξ ↦ γ • (f h θ ξ • ∑ h' : H, varpi h h' •
        gradV θ (nextState (Xi := Xi) F hF x (piStar x h) ξ) h')) =
        fun ξ ↦ vec_bell θ ξ -
          (stageContinuation (Xi := Xi) c F hF varpi γ (VTheta θ) x h (piStar x h) ξ *
            f h θ ξ) • scoreVec f h θ ξ := by
      ext ξ; dsimp only [vec_bell]; abel_nf
    rw [h_eq]
    exact h_int_vec.sub h_t1_int
  rw [h_vec_eq]
  dsimp only [vec_bell]
  rw [integral_add h_t1_int h_t2_int, integral_smul]

end Lemma41AndRemark3

end Papers.arxiv_2602_22047
