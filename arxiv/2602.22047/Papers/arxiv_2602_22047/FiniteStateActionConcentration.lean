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

public import Papers.arxiv_2602_22047.FiniteStateActionPrimitive

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite State-Action Primitive Coefficient Concentration

Formalization of Appendix C Lemma of Johannes
Milz, Alexander Shapiro, and Enlu Zhou, *Stochastic Optimal Control with Side Information and
Bayesian Learning* (`arXiv:2602.22047v2`) under standard Lean axioms.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_22047

/-! ### 3. Concentration of Primitive Bellman Coefficients (`lem:finite-primitive-concentration`) -/

section FinitePrimitiveConcentration

variable {dX dU dXi dTheta : ℕ} {H : Type*}
  {X : Set (EuclideanSpace ℝ (Fin dX))} {U : Set (EuclideanSpace ℝ (Fin dU))}
  {Xi : Set (EuclideanSpace ℝ (Fin dXi))}

lemma measurable_postDensityN_prod [Finite H]
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf_joint : ∀ h : H, Measurable (Function.uncurry (f h)))
    (varpi : Matrix H H ℝ) {p : EuclideanSpace ℝ (Fin dTheta) → ℝ} (hp_meas : Measurable p)
    (N : ℕ) :
    let _ : MeasurableSpace H := ⊤
    Measurable (fun q : (ℕ → EuclideanSpace ℝ (Fin dXi) × H) × EuclideanSpace ℝ (Fin dTheta) ↦
      postDensityN Theta f varpi p (fun i ↦ (q.1 i).1) (fun i ↦ (q.1 i).2) N q.2) := by
  classical
  let _ := Fintype.ofFinite H
  let _ : MeasurableSpace H := ⊤
  have _ : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
  have h_lik : Measurable (fun q : (ℕ → EuclideanSpace ℝ (Fin dXi) × H) ×
      EuclideanSpace ℝ (Fin dTheta) ↦
      likN f varpi (fun i ↦ (q.1 i).1) (fun i ↦ (q.1 i).2) N q.2) := by
    simp_rw [likN_def]
    have hm₁ : ∀ i : ℕ, Measurable (fun q : (ℕ → EuclideanSpace ℝ (Fin dXi) × H) ×
        EuclideanSpace ℝ (Fin dTheta) ↦ f (q.1 i).2 q.2 (q.1 i).1) := fun i ↦ by
      have heq : (fun q : (ℕ → EuclideanSpace ℝ (Fin dXi) × H) × EuclideanSpace ℝ (Fin dTheta) ↦
          f (q.1 i).2 q.2 (q.1 i).1) = fun q ↦ ∑ h : H, if (q.1 i).2 = h then
            Function.uncurry (f h) (q.2, (q.1 i).1) else 0 := by
        ext q; simp [Function.uncurry]
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun h _ ↦ Measurable.ite
        ((measurableSet_singleton h).preimage
          (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)))
        ((hf_joint h).comp
          (measurable_snd.prodMk
            (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst))))
        measurable_const
    have hm₂ : ∀ i : ℕ, Measurable (fun q : (ℕ → EuclideanSpace ℝ (Fin dXi) × H) ×
        EuclideanSpace ℝ (Fin dTheta) ↦ varpi (q.1 i).2 (q.1 (i + 1)).2) := fun i ↦ by
      have heq : (fun q : (ℕ → EuclideanSpace ℝ (Fin dXi) × H) × EuclideanSpace ℝ (Fin dTheta) ↦
          varpi (q.1 i).2 (q.1 (i + 1)).2) = fun q ↦ ∑ a : H, ∑ b : H,
            if (q.1 i).2 = a then if (q.1 (i + 1)).2 = b then varpi a b else 0 else 0 := by
        ext q; simp
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun a _ ↦
        Finset.measurable_sum Finset.univ fun b _ ↦ Measurable.ite
          ((measurableSet_singleton a).preimage
            (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)))
          (Measurable.ite ((measurableSet_singleton b).preimage
            (measurable_snd.comp ((measurable_pi_apply (i + 1)).comp measurable_fst)))
            measurable_const measurable_const) measurable_const
    exact (Finset.measurable_prod _ fun i _ ↦ hm₁ i).mul (Finset.measurable_prod _ fun i _ ↦ hm₂ i)
  have h_norm : Measurable (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
      postNormN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N) := by
    simp_rw [postNormN_def]
    exact ((h_lik.comp (measurable_snd.prodMk measurable_fst)).mul
      (hp_meas.comp measurable_fst)).stronglyMeasurable.integral_prod_left'.measurable
  simp_rw [postDensityN_def]
  exact (h_lik.mul (hp_meas.comp measurable_snd)).div (h_norm.comp measurable_fst)

lemma measurable_integral_mul_postDensityN [Finite H]
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf_joint : ∀ h : H, Measurable (Function.uncurry (f h)))
    (varpi : Matrix H H ℝ) {p : EuclideanSpace ℝ (Fin dTheta) → ℝ} (hp_meas : Measurable p)
    {φ : EuclideanSpace ℝ (Fin dTheta) → ℝ} (hφ : Measurable φ) (N : ℕ) :
    let _ : MeasurableSpace H := ⊤
    Measurable (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
      ∫ θ in Theta, φ θ *
        postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ) := by
  let _ : MeasurableSpace H := ⊤
  exact ((hφ.comp measurable_fst).mul
    ((measurable_postDensityN_prod Theta hf_joint varpi hp_meas N).comp
      (measurable_snd.prodMk measurable_fst))).stronglyMeasurable.integral_prod_left'.measurable

lemma tendsto_measureReal_compl_of_ae_eventually'
    {Ω : Type*} [MeasurableSpace Ω] {PStar : Measure Ω} [IsProbabilityMeasure PStar]
    {P_ev : ℕ → Ω → Prop} (hmeas : ∀ N, MeasurableSet {ω | P_ev N ω})
    (hae : ∀ᵐ ω ∂PStar, ∀ᶠ N in atTop, P_ev N ω) :
    Tendsto (fun N ↦ PStar.real {ω | ¬ P_ev N ω}) atTop (𝓝 0) := by
  classical
  let g : ℕ → Ω → ℝ := fun N ω ↦ if P_ev N ω then 0 else 1
  have ht : Tendsto (fun N ↦ ∫ ω, g N ω ∂PStar) atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂PStar)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ (1 : ℝ))
      (fun N ↦ (measurable_const.ite (hmeas N) measurable_const).aestronglyMeasurable)
      (integrable_const _) (fun N ↦ .of_forall fun ω ↦ by dsimp only [g]; split_ifs <;> norm_num)
      (hae.mono fun ω hω ↦ tendsto_const_nhds.congr' (hω.mono fun N hN ↦ by simp [g, hN]))
  rw [integral_zero] at ht
  have heq : (fun N ↦ ∫ ω, g N ω ∂PStar) = fun N ↦ PStar.real {ω | P_ev N ω}ᶜ := by
    ext N
    have hind : g N = {ω | P_ev N ω}ᶜ.indicator (1 : Ω → ℝ) := by
      ext ω; dsimp [g, Set.indicator]; split_ifs with h1 <;> simp_all
    rw [hind, integral_indicator_one (hmeas N).compl]
  simpa [heq, Set.compl_ofPred] using ht

lemma ae_eventually_goodPostDensityN [Fintype H] [DecidableEq H]
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))} {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ}
    {hq : IsCondDensity Xi q}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    {varpi : Matrix H H ℝ} {hw : IsMarkovTransition varpi} {nu : H → ℝ}
    {p : EuclideanSpace ℝ (Fin dTheta) → ℝ} {eta₁ : H}
    {thetaHat : ℕ → (ℕ → EuclideanSpace ℝ (Fin dXi) × H) → EuclideanSpace ℝ (Fin dTheta)}
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)}
    (hcbvm : ContextualWeightedBvMAssumptions Xi Theta hq f hw nu p eta₁ thetaHat thetaStar)
    (hXi : MeasurableSet Xi) (hnu : IsStationaryDist varpi nu)
    (hf : IsParamDensityFamily Xi Theta f)
    (hf_joint : ∀ h : H, Measurable (Function.uncurry (f h)))
    (hp : IsPriorDensity Theta p)
    {c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    {F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX)} {hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X}
    {γ : ℝ} {VStar : BoundedContextFun X H} {piStar : X → H → U}
    (hbvm : BvMAssumptions (dX := dX) (dU := dU) (dXi := dXi) (dTheta := dTheta)
      (X := X) (U := U) Xi Theta c F hF q f hw γ VStar piStar thetaStar)
    (hpos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.ball thetaStar hbvm.eps, 0 < f h θ ξ) :
    let _ : MeasurableSpace H := ⊤
    ∀ᵐ ω ∂(trueProcessLaw Xi q hw eta₁), ∀ᶠ N in atTop,
      1 ≤ N ∧ ∫ θ in Theta,
        postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ = 1 := by
  let _ : MeasurableSpace H := ⊤
  have _ : IsProbabilityMeasure (trueProcessLaw Xi q hw eta₁) :=
    isProbabilityMeasure_trueProcessLaw_aux Xi hq hw eta₁
  have hwbm := hcbvm.toWeightedBvMAssumptions hXi hnu hf hf_joint hp hbvm hpos
  filter_upwards [ae_eventually_integral_markovPostDensity_eq_one hwbm] with ω hω
  filter_upwards [eventually_ge_atTop 1, hω] with N hN ⟨_, hint1⟩
  refine ⟨hN, ?_⟩
  rw [← hint1]
  exact congrArg (fun d : EuclideanSpace ℝ (Fin dTheta) → ℝ ↦ ∫ θ in Theta, d θ)
    (funext fun θ ↦ (markovPostDensity_contextual_eq Theta varpi p ω hN θ).symm)

lemma sq_integral_mul_le_integral_sq
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))} (hTheta : MeasurableSet Theta)
    {p φ : EuclideanSpace ℝ (Fin dTheta) → ℝ} (hp_int : IntegrableOn p Theta volume)
    (hp_nn : ∀ θ ∈ Theta, 0 ≤ p θ) (hp_one : ∫ θ in Theta, p θ = 1)
    (hφ1 : IntegrableOn (fun θ ↦ φ θ * p θ) Theta volume)
    (hφ2 : IntegrableOn (fun θ ↦ φ θ ^ 2 * p θ) Theta volume) :
    (∫ θ in Theta, φ θ * p θ) ^ 2 ≤ ∫ θ in Theta, φ θ ^ 2 * p θ := by
  set m : ℝ := ∫ θ in Theta, φ θ * p θ
  have h_nn : 0 ≤ ∫ θ in Theta, (φ θ - m) ^ 2 * p θ :=
    setIntegral_nonneg hTheta fun θ hθ ↦ mul_nonneg (sq_nonneg _) (hp_nn θ hθ)
  have h_eq : (fun θ ↦ (φ θ - m) ^ 2 * p θ) =
      fun θ ↦ (φ θ ^ 2 * p θ - (2 * m) * (φ θ * p θ)) + m ^ 2 * p θ := by ext θ; ring
  have h12 : IntegrableOn (fun θ ↦ φ θ ^ 2 * p θ - (2 * m) * (φ θ * p θ)) Theta volume :=
    hφ2.sub (hφ1.const_mul (2 * m))
  have h_expand : ∫ θ in Theta, (φ θ - m) ^ 2 * p θ =
      (∫ θ in Theta, φ θ ^ 2 * p θ) - 2 * m * m + m ^ 2 * 1 := by
    rw [h_eq, integral_add h12 (hp_int.const_mul (m ^ 2)),
      integral_sub hφ2 (hφ1.const_mul (2 * m)), integral_const_mul, integral_const_mul, hp_one]
  linarith

private lemma abs_integral_mul_density_sub_le_of_ball (hXi : MeasurableSet Xi)
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)} {eps : ℝ} (heps : 0 < eps)
    (hball : Metric.ball thetaStar eps ⊆ Theta)
    (hcont : ∀ h, ∀ ξ ∈ Xi, ContDiffOn ℝ 1 (fun θ ↦ f h θ ξ) (Metric.ball thetaStar eps))
    (hpos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.ball thetaStar eps, 0 < f h θ ξ)
    {D₁ : EuclideanSpace ℝ (Fin dXi) → ℝ} (hD₁_int : IntegrableOn D₁ Xi volume)
    (hD₁_le : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.closedBall thetaStar (eps / 2),
      ‖gradient (fun θ' ↦ f h θ' ξ) θ‖ ≤ D₁ ξ)
    (υ : EuclideanSpace ℝ (Fin dXi) → ℝ) (hυ_meas : Measurable υ)
    {M : ℝ} (hM : 0 ≤ M) (hυ_le : ∀ ξ ∈ Xi, |υ ξ| ≤ M)
    (h : H) {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Metric.ball thetaStar (eps / 2)) :
    |(∫ ξ in Xi, υ ξ * f h θ ξ) - ∫ ξ in Xi, υ ξ * f h thetaStar ξ| ≤
      (M * ∫ ξ in Xi, D₁ ξ) * ‖θ - thetaStar‖ := by
  let m : EuclideanSpace ℝ (Fin dTheta) → ℝ := fun θ' ↦ ∫ ξ in Xi, υ ξ * f h θ' ξ
  let F' : EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) →
      (EuclideanSpace ℝ (Fin dTheta) →L[ℝ] ℝ) := fun θ'' ξ ↦
    υ ξ • innerSL ℝ (gradient (fun θ''' ↦ f h θ''' ξ) θ'')
  let D_int : EuclideanSpace ℝ (Fin dTheta) → (EuclideanSpace ℝ (Fin dTheta) →L[ℝ] ℝ) :=
    fun θ' ↦ ∫ ξ in Xi, F' θ' ξ
  have hsub_ball : Metric.ball thetaStar (eps / 2) ⊆ Metric.ball thetaStar eps :=
    Metric.ball_subset_ball (half_le_self heps.le)
  have hθ_star_mem : thetaStar ∈ Metric.ball thetaStar (eps / 2) :=
    Metric.mem_ball_self (half_pos heps)
  have h_deriv : ∀ θ' ∈ Metric.ball thetaStar (eps / 2),
      HasFDerivAt m (D_int θ') θ' ∧ ‖D_int θ'‖ ≤ M * ∫ ξ in Xi, D₁ ξ := by
    intro θ' hθ'
    have h_aem : AEStronglyMeasurable (F' θ') (volume.restrict Xi) := by
      refine (hυ_meas.aestronglyMeasurable.smul ((innerSL ℝ).continuous.comp_aestronglyMeasurable
        ((hf.1 h θ').aestronglyMeasurable.smul
          (aestronglyMeasurable_scoreVec_restrict hXi hf hcont hpos h (hsub_ball hθ'))))).congr ?_
      filter_upwards [ae_restrict_mem hXi] with ξ hξ
      dsimp only [F']
      change υ ξ • innerSL ℝ (f h θ' ξ • scoreVec f h θ' ξ) =
        υ ξ • innerSL ℝ (gradient (fun θ''' ↦ f h θ''' ξ) θ')
      rw [gradient_log_density_eq hcont hpos h hξ (hsub_ball hθ')]
    have h_int_θ' : Integrable (fun ξ ↦ υ ξ * f h θ' ξ) (volume.restrict Xi) := by
      refine ((integrableOn_paramDensity' hf (hball (hsub_ball hθ')) h).const_mul M).mono'
        (hυ_meas.mul (hf.1 h θ')).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hXi] with ξ hξ
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.2.1 h θ' ξ)]
      exact mul_le_mul_of_nonneg_right (hυ_le ξ hξ) (hf.2.1 h θ' ξ)
    have h_bound : ∀ᵐ ξ ∂(volume.restrict Xi), ∀ θ'' ∈ Metric.ball thetaStar (eps / 2),
        ‖F' θ'' ξ‖ ≤ M * D₁ ξ := by
      filter_upwards [ae_restrict_mem hXi] with ξ hξ θ'' hθ''
      dsimp only [F']; rw [norm_smul, Real.norm_eq_abs, innerSL_apply_norm]
      exact mul_le_mul (hυ_le ξ hξ) (hD₁_le h ξ hξ θ'' (Metric.ball_subset_closedBall hθ''))
        (norm_nonneg _) hM
    have h_diff_pt : ∀ᵐ ξ ∂(volume.restrict Xi), ∀ θ'' ∈ Metric.ball thetaStar (eps / 2),
        HasFDerivAt (fun θ''' ↦ υ ξ * f h θ''' ξ) (F' θ'' ξ) θ'' := by
      filter_upwards [ae_restrict_mem hXi] with ξ hξ θ'' hθ''
      have hf_diff : DifferentiableAt ℝ (fun θ''' ↦ f h θ''' ξ) θ'' :=
        ((hcont h ξ hξ).differentiableOn one_ne_zero).differentiableAt
          (Metric.isOpen_ball.mem_nhds (hsub_ball hθ''))
      have hfd := (hf_diff.hasGradientAt.hasFDerivAt.const_smul (υ ξ))
      convert hfd using 2; rfl
    have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (Metric.isOpen_ball.mem_nhds hθ')
      (Eventually.of_forall fun θ'' ↦ (hυ_meas.mul (hf.1 h θ'')).aestronglyMeasurable)
      h_int_θ' h_aem h_bound (hD₁_int.const_mul M) h_diff_pt
    refine ⟨hfd, ?_⟩
    calc
      ‖D_int θ'‖ ≤ ∫ ξ in Xi, ‖F' θ' ξ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ ξ in Xi, M * D₁ ξ := by
          refine setIntegral_mono_of_nonneg (fun _ _ ↦ norm_nonneg _) ?_ (hD₁_int.const_mul M)
          intro ξ hξ; dsimp only [F']; rw [norm_smul, Real.norm_eq_abs, innerSL_apply_norm]
          exact mul_le_mul (hυ_le ξ hξ) (hD₁_le h ξ hξ θ' (Metric.ball_subset_closedBall hθ'))
            (norm_nonneg _) hM
      _ = M * ∫ ξ in Xi, D₁ ξ := integral_const_mul _ _
  have h_mv := (convex_ball thetaStar (eps / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun θ' hθ' ↦ (h_deriv θ' hθ').1.hasFDerivWithinAt)
    (fun θ' hθ' ↦ (h_deriv θ' hθ').2) hθ_star_mem hθ
  simpa only [Real.norm_eq_abs, m] using h_mv

private lemma abs_integral_mul_density_sub_le (hXi : MeasurableSet Xi)
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)} {eps : ℝ} (heps : 0 < eps)
    (hball : Metric.ball thetaStar eps ⊆ Theta)
    (hcont : ∀ h, ∀ ξ ∈ Xi, ContDiffOn ℝ 1 (fun θ ↦ f h θ ξ) (Metric.ball thetaStar eps))
    (hpos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.ball thetaStar eps, 0 < f h θ ξ)
    {D₁ : EuclideanSpace ℝ (Fin dXi) → ℝ} (hD₁_int : IntegrableOn D₁ Xi volume)
    (hD₁_le : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.closedBall thetaStar (eps / 2),
      ‖gradient (fun θ' ↦ f h θ' ξ) θ‖ ≤ D₁ ξ)
    (υ : EuclideanSpace ℝ (Fin dXi) → ℝ) (hυ_meas : Measurable υ)
    {M : ℝ} (hM : 0 ≤ M) (hυ_le : ∀ ξ ∈ Xi, |υ ξ| ≤ M)
    (h : H) {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Theta) :
    |(∫ ξ in Xi, υ ξ * f h θ ξ) - ∫ ξ in Xi, υ ξ * f h thetaStar ξ| ≤
      M * max (∫ ξ in Xi, D₁ ξ) (4 / eps) * ‖θ - thetaStar‖ := by
  by_cases h_in : θ ∈ Metric.ball thetaStar (eps / 2)
  · refine (abs_integral_mul_density_sub_le_of_ball hXi hf heps hball hcont hpos hD₁_int hD₁_le
      υ hυ_meas hM hυ_le h h_in).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hM)
      (norm_nonneg _)
  · have h_abs_bd : ∀ θ' ∈ Theta, |∫ ξ in Xi, υ ξ * f h θ' ξ| ≤ M := fun θ' hθ' ↦ by
      have hint_rhs : IntegrableOn (fun ξ ↦ M * f h θ' ξ) Xi volume :=
        (integrableOn_paramDensity' hf hθ' h).const_mul M
      calc
        |∫ ξ in Xi, υ ξ * f h θ' ξ|
          ≤ ∫ ξ in Xi, |υ ξ * f h θ' ξ| := abs_integral_le_integral_abs
        _ ≤ ∫ ξ in Xi, M * f h θ' ξ := by
            refine setIntegral_mono_of_nonneg (fun _ _ ↦ abs_nonneg _) (fun ξ hξ ↦ ?_) hint_rhs
            rw [abs_mul, abs_of_nonneg (hf.2.1 h θ' ξ)]
            exact mul_le_mul_of_nonneg_right (hυ_le ξ hξ) (hf.2.1 h θ' ξ)
        _ = M * ∫ ξ in Xi, f h θ' ξ := integral_const_mul _ _
        _ = M := by rw [hf.2.2 h θ' hθ', mul_one]
    have hdiff_le : |(∫ ξ in Xi, υ ξ * f h θ ξ) - ∫ ξ in Xi, υ ξ * f h thetaStar ξ| ≤ 2 * M :=
      (abs_sub _ _).trans (by
        linarith [h_abs_bd θ hθ, h_abs_bd thetaStar (hball (Metric.mem_ball_self heps))])
    have hnorm_ge : eps / 2 ≤ ‖θ - thetaStar‖ := by
      rw [Metric.mem_ball, dist_eq_norm, not_lt] at h_in; exact h_in
    have h_out : 2 * M ≤ M * (4 / eps) * ‖θ - thetaStar‖ := by
      calc 2 * M = M * (4 / eps) * (eps / 2) := by field_simp [heps.ne']; ring
        _ ≤ M * (4 / eps) * ‖θ - thetaStar‖ :=
          mul_le_mul_of_nonneg_left hnorm_ge (mul_nonneg hM (by positivity))
    exact hdiff_le.trans (h_out.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hM) (norm_nonneg _)))

private lemma exists_primitiveSupDiffSq_le_sq_dist [Fintype X] [Fintype H] [Fintype U]
    (hXi : MeasurableSet Xi) {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f) {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    {C : ℝ} (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)} {eps : ℝ} (heps : 0 < eps)
    (hball : Metric.ball thetaStar eps ⊆ Theta)
    (hcont : ∀ h, ∀ ξ ∈ Xi, ContDiffOn ℝ 1 (fun θ ↦ f h θ ξ) (Metric.ball thetaStar eps))
    (hpos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.ball thetaStar eps, 0 < f h θ ξ)
    (hdom : ∃ g : H → EuclideanSpace ℝ (Fin dXi) → ℝ,
      (∀ h, IntegrableOn (g h) Xi volume) ∧
      ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.closedBall thetaStar (eps / 2),
        ‖scoreVec f h θ ξ‖ ^ 2 * f h θ ξ ≤ g h ξ) :
    ∃ K : ℝ, 0 < K ∧ ∀ θ ∈ Theta,
      primitiveSupDiffSq (X := X) (U := U) Xi c F f varpi thetaStar θ ≤
        K * ‖θ - thetaStar‖ ^ 2 := by
  classical
  obtain ⟨D₁, hD₁_int, hD₁_le⟩ :=
    exists_grad_density_dom_closedBall_half hf heps hball hcont hpos hdom
  let L₀ : ℝ := max (∫ ξ in Xi, D₁ ξ) (4 / eps)
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let K : ℝ := max 1 ((max C 0 * L₀) ^ 2 + ((Fintype.card X : ℝ) * L₀) ^ 2)
  refine ⟨K, by positivity, fun θ hθ ↦ ?_⟩
  have h_cost_le : finiteActionValNorm (fun z u ↦
      finiteStageExpectedCost (X := X) (U := U) Xi c f θ z u -
      finiteStageExpectedCost (X := X) (U := U) Xi c f thetaStar z u) ≤
      max C 0 * L₀ * ‖θ - thetaStar‖ := by
    refine finiteActionValNorm_le _ (mul_nonneg (mul_nonneg (le_max_right C 0) hL₀_pos.le)
      (norm_nonneg _)) fun z u ↦ ?_
    simp only [finiteStageExpectedCost_apply]
    exact abs_integral_mul_density_sub_le hXi hf heps hball hcont hpos hD₁_int hD₁_le
      (c z.1.1 u.1) (hc_meas z.1.1 u.1) (le_max_right C 0)
      (fun ξ hξ ↦ (hC z.1.1 z.1.2 u.1 u.2 ξ hξ).trans (le_max_left C 0)) z.2 hθ
  have h_ker_le : finiteTransKernelNorm (fun z' z u ↦
      finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u -
      finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u) ≤
      (Fintype.card X : ℝ) * L₀ * ‖θ - thetaStar‖ := by
    refine finiteTransKernelNorm_le _ (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hL₀_pos.le)
      (norm_nonneg _)) fun z u ↦ ?_
    have h_term : ∀ z' : X × H,
        |finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u -
          finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u| ≤
        varpi z.2 z'.2 * (L₀ * ‖θ - thetaStar‖) := fun z' ↦ by
      simp only [finiteTransKernel_apply, ← mul_sub, abs_mul, abs_of_nonneg (hw.1 z.2 z'.2)]
      refine mul_le_mul_of_nonneg_left ?_ (hw.1 z.2 z'.2)
      let υ : EuclideanSpace ℝ (Fin dXi) → ℝ :=
        {ξ' : EuclideanSpace ℝ (Fin dXi) | F z.1.1 u.1 ξ' = z'.1.1}.indicator 1
      have hυ_meas : Measurable υ :=
        measurable_const.indicator ((measurableSet_singleton z'.1.1).preimage (hF_meas z.1.1 u.1))
      have hυ_le : ∀ ξ ∈ Xi, |υ ξ| ≤ (1 : ℝ) := fun ξ _ ↦ by
        dsimp only [υ, Set.indicator]; split_ifs <;> norm_num
      have heq_int : ∀ θ', (∫ ξ in Xi, {ξ' : EuclideanSpace ℝ (Fin dXi) |
          F z.1.1 u.1 ξ' = z'.1.1}.indicator (fun ξ' ↦ f z.2 θ' ξ') ξ) =
          ∫ ξ in Xi, υ ξ * f z.2 θ' ξ := fun θ' ↦
        setIntegral_congr_fun hXi fun ξ _ ↦ by dsimp only [υ, Set.indicator]; split_ifs <;> simp
      rw [heq_int θ, heq_int thetaStar]
      simpa only [one_mul] using abs_integral_mul_density_sub_le hXi hf heps hball hcont hpos
        hD₁_int hD₁_le υ hυ_meas zero_le_one hυ_le z.2 hθ
    calc
      ∑ z' : X × H, |finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u -
          finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u|
        ≤ ∑ z' : X × H, varpi z.2 z'.2 * (L₀ * ‖θ - thetaStar‖) :=
          Finset.sum_le_sum fun z' _ ↦ h_term z'
      _ = (∑ x' : X, ∑ h' : H, varpi z.2 h') * (L₀ * ‖θ - thetaStar‖) := by
          rw [← Finset.sum_mul, Fintype.sum_prod_type]
      _ = (Fintype.card X : ℝ) * L₀ * ‖θ - thetaStar‖ := by
          simp_rw [hw.2 z.2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, mul_assoc]
  rw [primitiveSupDiffSq_def]
  have h1 := pow_le_pow_left₀ (finiteActionValNorm_nonneg _) h_cost_le 2
  have h2 := pow_le_pow_left₀ (finiteTransKernelNorm_nonneg _) h_ker_le 2
  calc
    finiteActionValNorm _ ^ 2 + finiteTransKernelNorm _ ^ 2
      ≤ (max C 0 * L₀ * ‖θ - thetaStar‖) ^ 2 +
          ((Fintype.card X : ℝ) * L₀ * ‖θ - thetaStar‖) ^ 2 := add_le_add h1 h2
    _ = ((max C 0 * L₀) ^ 2 + ((Fintype.card X : ℝ) * L₀) ^ 2) * ‖θ - thetaStar‖ ^ 2 := by ring
    _ ≤ K * ‖θ - thetaStar‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

/-- **Primitive coefficient concentration**:
in the finite state-action setting,
$\mathbb{E}_{\theta \sim \mathsf{p}_N}[\|\ell_\theta - \ell_{\theta^*}\|_\infty^2 +
\|\mathsf{G}_\theta - \mathsf{G}_{\theta^*}\|_\infty^2] = O_{\mathbb{P}^*}(N^{-1})$
and $\|\ell_N - \ell_{\theta^*}\|_\infty + \|\mathsf{G}_N - \mathsf{G}_{\theta^*}\|_\infty
= O_{\mathbb{P}^*}(N^{-1/2})$. -/
theorem finite_primitive_concentration [Fintype X] [Fintype H] [DecidableEq H] [Fintype U]
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))} (hTheta_compact : IsCompact Theta)
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX)) (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hXi : MeasurableSet Xi) {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    (hf_joint : ∀ h : H, Measurable (Function.uncurry (f h)))
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    (nu : H → ℝ) (hnu : IsStationaryDist varpi nu)
    {p : EuclideanSpace ℝ (Fin dTheta) → ℝ} (hp : IsPriorDensity Theta p)
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)} (γ C : ℝ)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    {VStar : BoundedContextFun X H} {piStar : X → H → U} (eta₁ : H)
    (hbvm : BvMAssumptions (dX := dX) (dU := dU) (dXi := dXi) (dTheta := dTheta)
      (X := X) (U := U) Xi Theta c F hF q f hw γ VStar piStar thetaStar)
    (hpos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.ball thetaStar hbvm.eps, 0 < f h θ ξ)
    {thetaHat : ℕ → (ℕ → EuclideanSpace ℝ (Fin dXi) × H) → EuclideanSpace ℝ (Fin dTheta)}
    (hcbvm : ContextualWeightedBvMAssumptions Xi Theta hq f hw nu p eta₁ thetaHat thetaStar) :
    let _ : MeasurableSpace H := ⊤
    IsStochasticBigO atTop (trueProcessLaw Xi q hw eta₁)
      (fun (N : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H) ↦
        ∫ θ in Theta, primitiveSupDiffSq (X := X) (U := U) Xi c F f varpi thetaStar θ *
          postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ)
      (fun N ↦ (N : ℝ)⁻¹) ∧
    IsStochasticBigO atTop (trueProcessLaw Xi q hw eta₁)
      (fun (N : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H) ↦
        finiteActionValNorm (fun z u ↦
          finitePostExpectedCost (X := X) (U := U) Xi Theta c f varpi p
            (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N z u -
          finiteStageExpectedCost (X := X) (U := U) Xi c f thetaStar z u) +
        finiteTransKernelNorm (fun z' z u ↦
          finitePostTransKernel (X := X) (U := U) Xi Theta F f varpi p
            (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N z' z u -
          finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u))
      (fun N ↦ (Real.sqrt N)⁻¹) := by
  classical
  let _ : MeasurableSpace H := ⊤
  have _ : IsProbabilityMeasure (trueProcessLaw Xi q hw eta₁) :=
    isProbabilityMeasure_trueProcessLaw_aux Xi hq hw eta₁
  let hwbm := hcbvm.toWeightedBvMAssumptions hXi hnu hf hf_joint hp hbvm hpos
  have h_sq_rate := (isStochasticBigO_iff_measureReal atTop _ _ _).mp
    (isStochasticBigO_postMean_sq_dist_of_weightedBvM hTheta_compact hwbm)
  have hθ_star_mem : thetaStar ∈ Theta := hbvm.ball_subset (Metric.mem_ball_self hbvm.eps_pos)
  obtain ⟨K, hK_pos, hK_le⟩ := exists_primitiveSupDiffSq_le_sq_dist hXi c F hf hw hC hc_meas
    hF_meas hbvm.eps_pos hbvm.ball_subset hbvm.contDiff_density hpos hbvm.score_sq_density_dom
  have hφ1_m : Measurable (fun θ ↦ finiteActionValNorm (fun z u ↦
      finiteStageExpectedCost (X := X) (U := U) Xi c f θ z u -
      finiteStageExpectedCost (X := X) (U := U) Xi c f thetaStar z u)) := by
    simp_rw [finiteActionValNorm_def]
    refine continuous_norm.measurable.comp (measurable_pi_iff.mpr fun p ↦ ?_)
    exact (measurable_finiteStageExpectedCost Xi c hc_meas hf_joint p.1 p.2).sub measurable_const
  have hφ2_m : Measurable (fun θ ↦ finiteTransKernelNorm (fun z' z u ↦
      finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u -
      finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u)) := by
    simp_rw [finiteTransKernelNorm_def]
    refine continuous_norm.measurable.comp (measurable_pi_iff.mpr fun p ↦ ?_)
    exact Finset.measurable_sum Finset.univ fun z' _ ↦
      continuous_abs.measurable.comp
        ((measurable_finiteTransKernel Xi F hF_meas hf_joint varpi z' p.1 p.2).sub
          measurable_const)
  have h_prim_meas : Measurable (primitiveSupDiffSq (X := X) (U := U) Xi c F f varpi thetaStar) :=
    by rw [primitiveSupDiffSq_def]; exact (hφ1_m.pow_const 2).add (hφ2_m.pow_const 2)
  have h_SN_meas : ∀ N, Measurable (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
      ∫ θ in Theta, primitiveSupDiffSq (X := X) (U := U) Xi c F f varpi thetaStar θ *
        postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ) :=
    fun N ↦ measurable_integral_mul_postDensityN Theta hf_joint varpi hp.1 h_prim_meas N
  have h_SN_le : ∀ N : ℕ, 1 ≤ N → ∀ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
      0 ≤ (∫ θ in Theta, primitiveSupDiffSq (X := X) (U := U) Xi c F f varpi thetaStar θ *
        postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ) ∧
      (∫ θ in Theta, primitiveSupDiffSq (X := X) (U := U) Xi c F f varpi thetaStar θ *
        postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ) ≤
      K * ∫ θ in Theta, ‖θ - thetaStar‖ ^ 2 *
        markovPostDensity Theta (fun (z : EuclideanSpace ℝ (Fin dXi) × H) θ' ↦ f z.2 θ' z.1)
          (fun (z z' : EuclideanSpace ℝ (Fin dXi) × H) θ' ↦ varpi z.2 z'.2 * f z'.2 θ' z'.1)
          p ω N θ := by
    intro N hN ω
    have hp_ion := integrableOn_postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N
    obtain ⟨R, hR⟩ := hTheta_compact.isBounded.exists_norm_le
    have h_sq_ion : IntegrableOn (fun θ ↦ ‖θ - thetaStar‖ ^ 2 *
        postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ) Theta volume := by
      refine (hp_ion.const_mul ((R + ‖thetaStar‖) ^ 2)).mono'
        (((continuous_id.sub continuous_const).norm.pow 2).measurable.mul
          (measurable_postDensityN Theta (fun h' ξ' ↦ (hf_joint h').comp
            (measurable_id.prodMk measurable_const)) varpi hp.1 _ _ N)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hTheta_compact.measurableSet] with θ hθ
      have hp_nn := postDensityN_nonneg Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ
        hf.2.1 hw.1 hp.2.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hp_nn]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le θ thetaStar).trans (add_le_add (hR θ hθ) le_rfl)) 2) hp_nn
    have h_prim_ion : IntegrableOn (fun θ ↦
        primitiveSupDiffSq (X := X) (U := U) Xi c F f varpi thetaStar θ *
          postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ)
        Theta volume := by
      refine (h_sq_ion.const_mul K).mono'
        ((h_prim_meas.mul (measurable_postDensityN Theta (fun h' ξ' ↦ (hf_joint h').comp
          (measurable_id.prodMk measurable_const)) varpi hp.1 _ _ N)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hTheta_compact.measurableSet] with θ hθ
      have hp_nn := postDensityN_nonneg Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ
        hf.2.1 hw.1 hp.2.1
      have hpr_nn : 0 ≤ primitiveSupDiffSq (X := X) (U := U) Xi c F f varpi thetaStar θ := by
        rw [primitiveSupDiffSq_def]; positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpr_nn, abs_of_nonneg hp_nn]
      calc primitiveSupDiffSq (X := X) (U := U) Xi c F f varpi thetaStar θ *
            postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ
          ≤ (K * ‖θ - thetaStar‖ ^ 2) *
              postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ :=
            mul_le_mul_of_nonneg_right (hK_le θ hθ) hp_nn
        _ = K * (‖θ - thetaStar‖ ^ 2 *
              postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ) := by ring
    refine ⟨setIntegral_nonneg hTheta_compact.measurableSet fun θ _ ↦ ?_, ?_⟩
    · rw [primitiveSupDiffSq_def]
      exact mul_nonneg (by positivity)
        (postDensityN_nonneg Theta f varpi p _ _ N θ hf.2.1 hw.1 hp.2.1)
    · have h_eq_mk : (∫ θ in Theta, ‖θ - thetaStar‖ ^ 2 *
          markovPostDensity Theta (fun (z : EuclideanSpace ℝ (Fin dXi) × H) θ' ↦ f z.2 θ' z.1)
            (fun (z z' : EuclideanSpace ℝ (Fin dXi) × H) θ' ↦ varpi z.2 z'.2 * f z'.2 θ' z'.1)
            p ω N θ) = ∫ θ in Theta, ‖θ - thetaStar‖ ^ 2 *
            postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ :=
        congrArg (fun d : EuclideanSpace ℝ (Fin dTheta) →
          ℝ ↦ ∫ θ in Theta, ‖θ - thetaStar‖ ^ 2 * d θ)
          (funext fun θ ↦ markovPostDensity_contextual_eq Theta varpi p ω hN θ)
      rw [h_eq_mk, ← integral_const_mul]
      refine setIntegral_mono_on h_prim_ion (h_sq_ion.const_mul K) hTheta_compact.measurableSet
        fun θ hθ ↦ ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hK_le θ hθ)
        (postDensityN_nonneg Theta f varpi p _ _ N θ hf.2.1 hw.1 hp.2.1)
  have h_part1 : IsStochasticBigO atTop (trueProcessLaw Xi q hw eta₁)
      (fun (N : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H) ↦
        ∫ θ in Theta, primitiveSupDiffSq (X := X) (U := U) Xi c F f varpi thetaStar θ *
          postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ)
      (fun N ↦ (N : ℝ)⁻¹) := by
    refine (isStochasticBigO_iff_measureReal atTop _ _ _).mpr ⟨h_SN_meas, fun ε hε ↦ ?_⟩
    obtain ⟨M, hM_pos, hM_ev⟩ := h_sq_rate.2 ε hε
    refine ⟨K * M, mul_pos hK_pos hM_pos, ?_⟩
    filter_upwards [eventually_ge_atTop 1, hM_ev] with N hN hM_N
    have h_sub : {ω | K * M * |(N : ℝ)⁻¹| <
        ‖∫ θ in Theta, primitiveSupDiffSq (X := X) (U := U) Xi c F f varpi thetaStar θ *
          postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ‖} ⊆
        {ω | M * |(N : ℝ)⁻¹| < ‖∫ θ in Theta, ‖θ - thetaStar‖ ^ 2 *
          markovPostDensity Theta (fun (z : EuclideanSpace ℝ (Fin dXi) × H) θ' ↦ f z.2 θ' z.1)
            (fun (z z' : EuclideanSpace ℝ (Fin dXi) × H) θ' ↦ varpi z.2 z'.2 * f z'.2 θ' z'.1)
            p ω N θ‖} := by
      intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
      obtain ⟨h_nn, _⟩ := h_SN_le N hN ω
      rw [Real.norm_of_nonneg h_nn] at hω
      have h_rhs_nn : 0 ≤ ∫ θ in Theta, ‖θ - thetaStar‖ ^ 2 *
          markovPostDensity Theta (fun (z : EuclideanSpace ℝ (Fin dXi) × H) θ' ↦ f z.2 θ' z.1)
            (fun (z z' : EuclideanSpace ℝ (Fin dXi) × H) θ' ↦ varpi z.2 z'.2 * f z'.2 θ' z'.1)
            p ω N θ :=
        setIntegral_nonneg hTheta_compact.measurableSet fun θ _ ↦ mul_nonneg (sq_nonneg _)
          (markovPostDensity_nonneg Theta hwbm.h₁_nonneg hwbm.h_nonneg hwbm.r_nonneg ω N θ)
      rw [Real.norm_of_nonneg h_rhs_nn]; nlinarith
    exact (measureReal_mono h_sub (measure_ne_top _ _)).trans hM_N
  refine ⟨h_part1, ?_⟩
  let dN : ℕ → (ℕ → EuclideanSpace ℝ (Fin dXi) × H) → ℝ := fun N ω ↦
    finiteActionValNorm (fun z u ↦
      finitePostExpectedCost (X := X) (U := U) Xi Theta c f varpi p
        (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N z u -
      finiteStageExpectedCost (X := X) (U := U) Xi c f thetaStar z u) +
    finiteTransKernelNorm (fun z' z u ↦
      finitePostTransKernel (X := X) (U := U) Xi Theta F f varpi p
        (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N z' z u -
      finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u)
  have hdN_meas : ∀ N, Measurable (dN N) := fun N ↦ by
    have h1 : Measurable (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦ finiteActionValNorm
        (fun z u ↦ finitePostExpectedCost (X := X) (U := U) Xi Theta c f varpi p
          (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N z u -
          finiteStageExpectedCost (X := X) (U := U) Xi c f thetaStar z u)) := by
      simp_rw [finiteActionValNorm_def, finitePostExpectedCost_apply]
      refine continuous_norm.measurable.comp (measurable_pi_iff.mpr fun p ↦ ?_)
      exact (measurable_integral_mul_postDensityN Theta hf_joint varpi hp.1
        (measurable_finiteStageExpectedCost Xi c hc_meas hf_joint p.1 p.2) N).sub
        measurable_const
    have h2 : Measurable (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦ finiteTransKernelNorm
        (fun z' z u ↦ finitePostTransKernel (X := X) (U := U) Xi Theta F f varpi p
          (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N z' z u -
          finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u)) := by
      simp_rw [finiteTransKernelNorm_def, finitePostTransKernel_apply]
      refine continuous_norm.measurable.comp (measurable_pi_iff.mpr fun q_zu ↦ ?_)
      exact Finset.measurable_sum Finset.univ fun z' _ ↦
        continuous_abs.measurable.comp
          ((measurable_integral_mul_postDensityN Theta hf_joint varpi hp.1
            (measurable_finiteTransKernel Xi F hF_meas hf_joint varpi z' q_zu.1 q_zu.2) N).sub
            measurable_const)
    exact h1.add h2
  refine (isStochasticBigO_iff_measureReal atTop _ _ _).mpr ⟨hdN_meas, fun ε hε ↦ ?_⟩
  obtain ⟨M₁, hM₁_pos, hM₁_ev⟩ :=
    ((isStochasticBigO_iff_measureReal atTop _ _ _).mp h_part1).2 (ε / 2) (half_pos hε)
  let Good : ℕ → (ℕ → EuclideanSpace ℝ (Fin dXi) × H) → Prop := fun N ω ↦
    1 ≤ N ∧ ∫ θ in Theta,
      postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ = 1
  have hGood_meas : ∀ N, MeasurableSet {ω | Good N ω} := fun N ↦ by
    have h1 : MeasurableSet {ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H | 1 ≤ N} := by
      by_cases hN : 1 ≤ N <;> simp [hN]
    have h2 : MeasurableSet {ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H |
        ∫ θ in Theta, postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ =
          1} := by
      simpa only [one_mul] using measurableSet_eq_fun
        (measurable_integral_mul_postDensityN Theta hf_joint varpi hp.1
          (φ := fun _ ↦ (1 : ℝ)) measurable_const N)
        (measurable_const : Measurable fun _ : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦ (1 : ℝ))
    exact h1.inter h2
  have hGood_compl := (tendsto_measureReal_compl_of_ae_eventually' hGood_meas
    (ae_eventually_goodPostDensityN hcbvm hXi hnu hf hf_joint hp hbvm hpos)).eventually
    (gt_mem_nhds (half_pos hε))
  let M : ℝ := Real.sqrt (2 * M₁)
  refine ⟨M, Real.sqrt_pos.mpr (by positivity), ?_⟩
  filter_upwards [hM₁_ev, hGood_compl] with N hM₁_N hG_N
  have h_sub : {ω | M * |(Real.sqrt N)⁻¹| < ‖dN N ω‖} ⊆
      {ω | ¬ Good N ω} ∪
      {ω | M₁ * |(N : ℝ)⁻¹| < ‖∫ θ in Theta,
        primitiveSupDiffSq (X := X) (U := U) Xi c F f varpi thetaStar θ *
          postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ‖} := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hnot
    rcases hnot with ⟨⟨hN1, h_int1⟩, hSN_le⟩
    have h_N_pos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
    have hp_ion := integrableOn_postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N
    let φ : EuclideanSpace ℝ (Fin dTheta) → ℝ := fun θ ↦
      finiteActionValNorm (fun z u ↦ finiteStageExpectedCost (X := X) (U := U) Xi c f θ z u -
        finiteStageExpectedCost (X := X) (U := U) Xi c f thetaStar z u) +
      finiteTransKernelNorm (fun z' z u ↦ finiteTransKernel (X := X) (U :=
        U) Xi F f varpi θ z' z u -
        finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u)
    have hφ_bdd : ∀ θ ∈ Theta, φ θ ≤ 2 * max C 0 + 2 := fun θ hθ ↦ by
      have hc1 : finiteActionValNorm (fun z u ↦
          finiteStageExpectedCost (X := X) (U := U) Xi c f θ z u -
          finiteStageExpectedCost (X := X) (U := U) Xi c f thetaStar z u) ≤ 2 * max C 0 := by
        refine finiteActionValNorm_le _ (by positivity) fun z u ↦ ?_
        exact (abs_sub _ _).trans (by
          linarith [abs_finiteStageExpectedCost_le hf hC hθ z u,
            abs_finiteStageExpectedCost_le hf hC hθ_star_mem z u])
      have hg1 : finiteTransKernelNorm (fun z' z u ↦
          finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u -
          finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u) ≤ 2 := by
        refine finiteTransKernelNorm_le _ (by positivity) fun z u ↦ ?_
        calc
          ∑ z' : X × H, |finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u -
              finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u|
            ≤ ∑ z' : X × H, (finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u +
                finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u) :=
              Finset.sum_le_sum fun z' _ ↦ (abs_sub _ _).trans (by
                rw [abs_of_nonneg (finiteTransKernel_nonneg F hf hw θ z' z u),
                  abs_of_nonneg (finiteTransKernel_nonneg F hf hw thetaStar z' z u)])
          _ = 2 := by
              rw [Finset.sum_add_distrib,
                sum_finiteTransKernel_eq_one hXi hF hF_meas hf hw hθ z u,
                sum_finiteTransKernel_eq_one hXi hF hF_meas hf hw hθ_star_mem z u]; norm_num
      linarith
    have hp_meas : Measurable (postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N)
      :=
      measurable_postDensityN Theta
        (fun h' ξ' ↦ (hf_joint h').comp (measurable_id.prodMk measurable_const)) varpi hp.1 _ _ N
    have hp_nn : ∀ θ, 0 ≤ postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ :=
      fun θ ↦ postDensityN_nonneg Theta f varpi p _ _ N θ hf.2.1 hw.1 hp.2.1
    have hφ1_ion : IntegrableOn (fun θ ↦ φ θ *
        postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ) Theta volume := by
      refine (hp_ion.const_mul (2 * max C 0 + 2)).mono'
        (((hφ1_m.add hφ2_m).mul hp_meas).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hTheta_compact.measurableSet] with θ hθ
      have hφ_nn : 0 ≤ φ θ :=
        add_nonneg (finiteActionValNorm_nonneg _) (finiteTransKernelNorm_nonneg _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hφ_nn, abs_of_nonneg (hp_nn θ)]
      exact mul_le_mul_of_nonneg_right (hφ_bdd θ hθ) (hp_nn θ)
    have hφ2_ion : IntegrableOn (fun θ ↦ φ θ ^ 2 *
        postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ) Theta volume := by
      refine (hp_ion.const_mul ((2 * max C 0 + 2) ^ 2)).mono'
        ((((hφ1_m.add hφ2_m).pow_const 2).mul hp_meas).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hTheta_compact.measurableSet] with θ hθ
      have hφ_nn : 0 ≤ φ θ :=
        add_nonneg (finiteActionValNorm_nonneg _) (finiteTransKernelNorm_nonneg _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (hp_nn θ)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hφ_nn (hφ_bdd θ hθ) 2) (hp_nn θ)
    have h_prim_ion : IntegrableOn (fun θ ↦
        primitiveSupDiffSq (X := X) (U := U) Xi c F f varpi thetaStar θ *
          postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ)
        Theta volume := by
      refine hφ2_ion.mono' ((h_prim_meas.mul hp_meas).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hTheta_compact.measurableSet] with θ _
      have hpr_nn : 0 ≤ primitiveSupDiffSq (X := X) (U := U) Xi c F f varpi thetaStar θ := by
        rw [primitiveSupDiffSq_def]; positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpr_nn, abs_of_nonneg (hp_nn θ)]
      refine mul_le_mul_of_nonneg_right ?_ (hp_nn θ)
      rw [primitiveSupDiffSq_def]
      nlinarith [mul_nonneg (finiteActionValNorm_nonneg (fun z u ↦
        finiteStageExpectedCost (X := X) (U := U) Xi c f θ z u -
        finiteStageExpectedCost (X := X) (U := U) Xi c f thetaStar z u))
        (finiteTransKernelNorm_nonneg (fun z' z u ↦
          finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u -
          finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u))]
    have h_cost_int_le : IntegrableOn (fun θ ↦ finiteActionValNorm (fun z u ↦
        finiteStageExpectedCost (X := X) (U := U) Xi c f θ z u -
        finiteStageExpectedCost (X := X) (U := U) Xi c f thetaStar z u) *
        postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ) Theta volume := by
      refine hφ1_ion.mono' ((hφ1_m.mul hp_meas).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hTheta_compact.measurableSet] with θ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (finiteActionValNorm_nonneg _),
        abs_of_nonneg (hp_nn θ)]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (finiteTransKernelNorm_nonneg _))
        (hp_nn θ)
    have h_ker_int_le : IntegrableOn (fun θ ↦ finiteTransKernelNorm (fun z' z u ↦
        finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u -
        finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u) *
        postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ) Theta volume := by
      refine hφ1_ion.mono' ((hφ2_m.mul hp_meas).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hTheta_compact.measurableSet] with θ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (finiteTransKernelNorm_nonneg _),
        abs_of_nonneg (hp_nn θ)]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (finiteActionValNorm_nonneg _))
        (hp_nn θ)
    have h_dN_1 : finiteActionValNorm (fun z u ↦
        finitePostExpectedCost (X := X) (U := U) Xi Theta c f varpi p
          (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N z u -
        finiteStageExpectedCost (X := X) (U := U) Xi c f thetaStar z u) ≤
        ∫ θ in Theta, finiteActionValNorm (fun z u ↦
          finiteStageExpectedCost (X := X) (U := U) Xi c f θ z u -
          finiteStageExpectedCost (X := X) (U := U) Xi c f thetaStar z u) *
          postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ := by
      refine finiteActionValNorm_le _ (setIntegral_nonneg hTheta_compact.measurableSet fun θ _ ↦
        mul_nonneg (finiteActionValNorm_nonneg _) (hp_nn θ)) fun z u ↦ ?_
      have hℓ_θ_ion := integrableOn_stageCost_mul_postDensityN Xi hTheta_compact.measurableSet c hf
        hf_joint hw hp (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N hC hc_meas z u
      have h_eq_sub : finitePostExpectedCost (X := X) (U := U) Xi Theta c f varpi p
            (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N z u -
            finiteStageExpectedCost (X := X) (U := U) Xi c f thetaStar z u =
          ∫ θ in Theta, (finiteStageExpectedCost (X := X) (U := U) Xi c f θ z u -
              finiteStageExpectedCost (X := X) (U := U) Xi c f thetaStar z u) *
              postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ := by
        rw [finitePostExpectedCost_apply]
        have h_c := integral_const_mul
          (finiteStageExpectedCost (X := X) (U := U) Xi c f thetaStar z u)
          (postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N)
          (μ := volume.restrict Theta)
        rw [h_int1, mul_one] at h_c
        have h_sub_fun : (fun θ ↦ (finiteStageExpectedCost (X := X) (U := U) Xi c f θ z u -
              finiteStageExpectedCost (X := X) (U := U) Xi c f thetaStar z u) *
              postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ) =
            fun θ ↦ finiteStageExpectedCost (X := X) (U := U) Xi c f θ z u *
              postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ -
              finiteStageExpectedCost (X := X) (U := U) Xi c f thetaStar z u *
              postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ := by
          ext θ; ring
        rw [h_sub_fun, integral_sub hℓ_θ_ion (hp_ion.const_mul _), h_c]
      rw [h_eq_sub]
      refine abs_integral_le_integral_abs.trans (setIntegral_mono_on ?_ h_cost_int_le
        hTheta_compact.measurableSet fun θ _ ↦ ?_)
      · exact ((hℓ_θ_ion.sub (hp_ion.const_mul _)).congr_fun
          (fun θ _ ↦ by simp only [Pi.sub_apply]; ring) hTheta_compact.measurableSet).abs
      · rw [abs_mul, abs_of_nonneg (hp_nn θ)]
        exact mul_le_mul_of_nonneg_right
          (abs_le_finiteActionValNorm (fun z u ↦
            finiteStageExpectedCost (X := X) (U := U) Xi c f θ z u -
            finiteStageExpectedCost (X := X) (U := U) Xi c f thetaStar z u) z u)
          (hp_nn θ)
    have h_dN_2 : finiteTransKernelNorm (fun z' z u ↦
        finitePostTransKernel (X := X) (U := U) Xi Theta F f varpi p
          (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N z' z u -
        finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u) ≤
        ∫ θ in Theta, finiteTransKernelNorm (fun z' z u ↦
          finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u -
          finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u) *
          postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ := by
      refine finiteTransKernelNorm_le _ (setIntegral_nonneg hTheta_compact.measurableSet fun θ _ ↦
        mul_nonneg (finiteTransKernelNorm_nonneg _) (hp_nn θ)) fun z u ↦ ?_
      have hG_θ_ion : ∀ z' : X × H, IntegrableOn (fun θ ↦
          finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u *
            postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ)
          Theta volume := fun z' ↦ integrableOn_transKernel_mul_postDensityN hXi
        hTheta_compact.measurableSet F hF hf hf_joint hw hp
        (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N hF_meas z' z u
      have h_abs_ion : ∀ z' : X × H, IntegrableOn (fun θ ↦
          |finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u -
            finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u| *
            postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ)
          Theta volume := fun z' ↦ by
        have h1 : IntegrableOn (fun θ ↦
            (finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u -
              finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u) *
              postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ)
            Theta volume :=
          IntegrableOn.congr_fun
            ((hG_θ_ion z').sub
              (hp_ion.const_mul (finiteTransKernel (X := X) (U :=
                U) Xi F f varpi thetaStar z' z u)))
            (fun θ _ ↦ by simp only [Pi.sub_apply]; ring) hTheta_compact.measurableSet
        exact IntegrableOn.congr_fun h1.abs
          (fun θ _ ↦ by simp only [abs_mul, abs_of_nonneg (hp_nn θ)])
          hTheta_compact.measurableSet
      have h_term_le : ∀ z' : X × H,
          |finitePostTransKernel (X := X) (U := U) Xi Theta F f varpi p
            (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N z' z u -
            finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u| ≤
          ∫ θ in Theta, |finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u -
              finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u| *
              postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ := by
        intro z'
        have h_c := integral_const_mul
          (finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u)
          (postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N)
          (μ := volume.restrict Theta)
        rw [h_int1, mul_one] at h_c
        have h_sub_fun : (fun θ ↦ (finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u -
              finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u) *
              postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ) =
            fun θ ↦ finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u *
              postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ -
              finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u *
              postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ := by
          ext θ; ring
        have h_eq_sub : finitePostTransKernel (X := X) (U := U) Xi Theta F f varpi p
              (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N z' z u -
              finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u =
            ∫ θ in Theta, (finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u -
                finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u) *
                postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ := by
          rw [finitePostTransKernel_apply, h_sub_fun,
            integral_sub (hG_θ_ion z') (hp_ion.const_mul _), h_c]
        rw [h_eq_sub]
        refine abs_integral_le_integral_abs.trans (le_of_eq ?_)
        refine setIntegral_congr_fun hTheta_compact.measurableSet fun θ _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hp_nn θ)]
      calc
        ∑ z' : X × H, |finitePostTransKernel (X := X) (U := U) Xi Theta F f varpi p
            (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N z' z u -
            finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u|
          ≤ ∑ z' : X × H, ∫ θ in Theta,
              |finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u -
                finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u| *
                postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ :=
            Finset.sum_le_sum fun z' _ ↦ h_term_le z'
        _ = ∫ θ in Theta, (∑ z' : X × H,
              |finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u -
                finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u|) *
              postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ := by
            rw [← integral_finset_sum Finset.univ fun z' _ ↦ h_abs_ion z']
            exact setIntegral_congr_fun hTheta_compact.measurableSet fun θ _ ↦ by
              rw [Finset.sum_mul]
        _ ≤ ∫ θ in Theta, finiteTransKernelNorm (fun z' z u ↦
              finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u -
              finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u) *
              postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ :=
            setIntegral_mono_on
              (IntegrableOn.congr_fun (integrable_finset_sum Finset.univ fun z' _ ↦ h_abs_ion z')
                (fun θ _ ↦ by rw [Finset.sum_mul]) hTheta_compact.measurableSet)
              h_ker_int_le hTheta_compact.measurableSet fun θ _ ↦
                mul_le_mul_of_nonneg_right
                  (sum_abs_le_finiteTransKernelNorm (fun z' z u ↦
                    finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u -
                    finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u) z u)
                  (hp_nn θ)
    have hdN_nn : 0 ≤ dN N ω :=
      add_nonneg (finiteActionValNorm_nonneg _) (finiteTransKernelNorm_nonneg _)
    have hdN_le_int : dN N ω ≤ ∫ θ in Theta, φ θ *
        postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ := by
      calc dN N ω ≤ (∫ θ in Theta, finiteActionValNorm (fun z u ↦
              finiteStageExpectedCost (X := X) (U := U) Xi c f θ z u -
              finiteStageExpectedCost (X := X) (U := U) Xi c f thetaStar z u) *
              postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ) +
            (∫ θ in Theta, finiteTransKernelNorm (fun z' z u ↦
              finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u -
              finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u) *
              postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ) :=
          add_le_add h_dN_1 h_dN_2
        _ = ∫ θ in Theta, φ θ *
            postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ := by
          rw [← integral_add h_cost_int_le h_ker_int_le]
          exact setIntegral_congr_fun hTheta_compact.measurableSet fun θ _ ↦ by dsimp only [φ]; ring
    have h_jensen := sq_integral_mul_le_integral_sq hTheta_compact.measurableSet hp_ion
      (fun θ _ ↦ hp_nn θ) h_int1 hφ1_ion hφ2_ion
    have h_sq_le_2 : ∫ θ in Theta, φ θ ^ 2 *
        postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ ≤
        2 * ∫ θ in Theta, primitiveSupDiffSq (X := X) (U := U) Xi c F f varpi thetaStar θ *
          postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hφ2_ion (h_prim_ion.const_mul 2) hTheta_compact.measurableSet
        fun θ _ ↦ ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (hp_nn θ)
      rw [primitiveSupDiffSq_def]
      nlinarith [sq_nonneg (finiteActionValNorm (fun z u ↦
          finiteStageExpectedCost (X := X) (U := U) Xi c f θ z u -
          finiteStageExpectedCost (X := X) (U := U) Xi c f thetaStar z u) -
        finiteTransKernelNorm (fun z' z u ↦
          finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u -
          finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u))]
    have hSN_nn : 0 ≤ ∫ θ in Theta,
        primitiveSupDiffSq (X := X) (U := U) Xi c F f varpi thetaStar θ *
          postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ :=
      setIntegral_nonneg hTheta_compact.measurableSet fun θ _ ↦ by
        rw [primitiveSupDiffSq_def]; exact mul_nonneg (by positivity) (hp_nn θ)
    rw [Real.norm_of_nonneg hSN_nn, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))] at hSN_le
    simp only [Set.mem_ofPred_eq, Real.norm_of_nonneg hdN_nn,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg N))] at hω
    have hdN_sq : dN N ω ^ 2 ≤ 2 * (M₁ * (N : ℝ)⁻¹) :=
      (pow_le_pow_left₀ hdN_nn hdN_le_int 2).trans (h_jensen.trans (h_sq_le_2.trans (by linarith)))
    have h_M_sq : (M * (Real.sqrt N)⁻¹) ^ 2 = 2 * (M₁ * (N : ℝ)⁻¹) := by
      dsimp only [M]; rw [mul_pow, Real.sq_sqrt (by positivity), inv_pow, Real.sq_sqrt h_N_pos.le]
      ring
    have h_lt_sq : (M * (Real.sqrt N)⁻¹) ^ 2 < dN N ω ^ 2 := by
      nlinarith [mul_nonneg (Real.sqrt_nonneg (2 * M₁)) (inv_nonneg.mpr (Real.sqrt_nonneg N))]
    linarith
  exact (measureReal_mono h_sub (measure_ne_top _ _)).trans (by
    have h_add := measureReal_union_le (μ := trueProcessLaw Xi q hw eta₁) {ω | ¬ Good N ω}
      {ω | M₁ * |(N : ℝ)⁻¹| < ‖∫ θ in Theta,
        primitiveSupDiffSq (X := X) (U := U) Xi c F f varpi thetaStar θ *
          postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ‖}
    linarith [hG_N.le])

end FinitePrimitiveConcentration

end Papers.arxiv_2602_22047
