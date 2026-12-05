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

public import Papers.arxiv_2602_22047.FiniteStateActionConcentration

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Finite State-Action Expansion and Bernstein--von Mises Asymptotics

Formalization of Section 4.3 and Appendix C of Johannes Milz, Alexander Shapiro, and Enlu
Zhou, *Stochastic Optimal Control with Side Information and Bayesian Learning*
(`arXiv:2602.22047v2`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_22047.finite_fixed_policy_posterior_average`: $O_{\mathbb{P}^*}(N^{-1})$
  proximity between $\overline{V}_N^{\pi^*}$ and $\mathbb{E}_{\theta \sim \mathsf{p}_N}[
  V_\theta^{\pi^*}]$.
* `Papers.arxiv_2602_22047.bayesOptValue_sub_postMean_policyValue_isStochasticBigO`,
  `Papers.arxiv_2602_22047.prop_finite_state_action_asymptotic_expansion`: $O_{\mathbb{P}^*}(
  N^{-1})$ expansion and verification of `\eqref{eq:asymptotic-expansion}` in the finite
  state-action setting.
* `Papers.arxiv_2602_22047.bvm_contextual_optimal_value_of_finite`: unconditional finite
  state-action Bernstein--von Mises asymptotic normality (`\label{thm:BvM-contextual-optimal-value}`
  and `\label{prop:finite-state-action-asymptotic-expansion}`).

## Source correspondence

Corresponds to `ContextBayes-arXiv-v2.tex` (`arXiv:2602.22047v2`):
* Lines 1914--1932: `prop_finite_state_action_asymptotic_expansion`,
  `bvm_contextual_optimal_value_of_finite`.
* Lines 2356--2584 (`\label{lem:finite-fixed-policy-posterior-average}` and proof of
  `\label{prop:finite-state-action-asymptotic-expansion}`):
  `finite_fixed_policy_posterior_average`,
  `bayesOptValue_sub_postMean_policyValue_isStochasticBigO`,
  `prop_finite_state_action_asymptotic_expansion`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_22047

variable {dX dU dXi dTheta : ℕ} {H : Type*}
  {X : Set (EuclideanSpace ℝ (Fin dX))} {U : Set (EuclideanSpace ℝ (Fin dU))}
  {Xi : Set (EuclideanSpace ℝ (Fin dXi))} {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
  {c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ}
  {F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
    EuclideanSpace ℝ (Fin dX)}
  {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
  {varpi : Matrix H H ℝ} {p : EuclideanSpace ℝ (Fin dTheta) → ℝ}

/-! ### 1. Auxiliary Inequalities, Integrability, Measurability, and Kernel Helpers -/

private def finitePolicyVal [Finite X] [Fintype H]
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X) (hXi : MeasurableSet Xi)
    (hw : IsMarkovTransition varpi) (hf : IsParamDensityFamily Xi Theta f) (γ C : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ)) (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (pi : X → H → U) (θ : EuclideanSpace ℝ (Fin dTheta)) (z : X × H) : ℝ :=
  @dite _ (θ ∈ Theta) (Classical.propDecidable _) (fun hθ ↦ (policyValue c F hF hXi varpi hw f hf
    γ C hγ₀ hγ₁ hC hc_meas hF_meas pi hθ (fun _ _ ↦ measurable_of_finite_domain
      (Set.toFinite X) _)).1 (DiscreteSpace.mk z)) (fun _ ↦ 0)

private def bayesOptValFin [Finite X] [Fintype H]
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X) (hXi : MeasurableSet Xi)
    (hTheta : MeasurableSet Theta) (hf : IsParamDensityFamily Xi Theta f)
    (hf_joint : ∀ h, Measurable (Function.uncurry (f h))) (hw : IsMarkovTransition varpi)
    (hp : IsPriorDensity Theta p) (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC₀ : 0 ≤ C)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ)) (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (hU : U.Nonempty) : BoundedContextFun X H :=
  bayesOptValue (X := X) (U := U) (Xi := Xi) (Theta := Theta) c F hF hXi hTheta f hf varpi hw p hp
    xi eta N γ C hγ₀ hγ₁ hC₀ hC hc_meas hF_meas hf_joint hU
    (isBayesBellmanMeasurable_of_finite (Set.toFinite X) Xi Theta c F hF f varpi p xi eta N γ)

private def optValFin [Finite X] [Fintype H]
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X) (hXi : MeasurableSet Xi)
    (hw : IsMarkovTransition varpi) {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hq : IsCondDensity Xi q) (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ)) (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (hU : U.Nonempty) : BoundedContextFun X H :=
  optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU
    (measurable_bellmanInf_of_finite (Set.toFinite X) Xi c F hF varpi q γ)

private lemma integral_mul_le_sqrt_mul_sqrt (hTheta : MeasurableSet Theta)
    {p u v : EuclideanSpace ℝ (Fin dTheta) → ℝ} (hp_nn : ∀ θ ∈ Theta, 0 ≤ p θ)
    (hu_nn : ∀ θ ∈ Theta, 0 ≤ u θ) (hv_nn : ∀ θ ∈ Theta, 0 ≤ v θ)
    (huv : IntegrableOn (fun θ ↦ u θ * v θ * p θ) Theta volume)
    (hu2 : IntegrableOn (fun θ ↦ u θ ^ 2 * p θ) Theta volume)
    (hv2 : IntegrableOn (fun θ ↦ v θ ^ 2 * p θ) Theta volume) :
    ∫ θ in Theta, u θ * v θ * p θ ≤
      Real.sqrt (∫ θ in Theta, u θ ^ 2 * p θ) * Real.sqrt (∫ θ in Theta, v θ ^ 2 * p θ) := by
  set A := ∫ θ in Theta, u θ ^ 2 * p θ; set B := ∫ θ in Theta, u θ * v θ * p θ
  set C := ∫ θ in Theta, v θ ^ 2 * p θ
  have hA_nn : 0 ≤ A := setIntegral_nonneg hTheta fun θ hθ ↦ mul_nonneg (sq_nonneg _) (hp_nn θ hθ)
  have hB_nn : 0 ≤ B := setIntegral_nonneg hTheta fun θ hθ ↦
    mul_nonneg (mul_nonneg (hu_nn θ hθ) (hv_nn θ hθ)) (hp_nn θ hθ)
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * B * t + C := fun t ↦ by
    have h_nn : 0 ≤ ∫ θ in Theta, (t * u θ - v θ) ^ 2 * p θ :=
      setIntegral_nonneg hTheta fun θ hθ ↦ mul_nonneg (sq_nonneg _) (hp_nn θ hθ)
    have h12 : IntegrableOn (fun θ ↦ t ^ 2 * (u θ ^ 2 * p θ) - 2 * t * (u θ * v θ * p θ))
        Theta volume := (hu2.const_mul _).sub (huv.const_mul _)
    rw [show (fun θ ↦ (t * u θ - v θ) ^ 2 * p θ) = fun θ ↦ (t ^ 2 * (u θ ^ 2 * p θ) -
        2 * t * (u θ * v θ * p θ)) + v θ ^ 2 * p θ by ext θ; ring, integral_add h12 hv2,
      integral_sub (hu2.const_mul _) (huv.const_mul _), integral_const_mul, integral_const_mul]
      at h_nn; linarith
  have hB_sq : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := by
        by_contra hB_ne; have hq := hquad ((C + 1) / (2 * B))
        rw [hA0, zero_mul, zero_sub, show 2 * B * ((C + 1) / (2 * B)) = C + 1 by
          field_simp [show 2 * B ≠ 0 by positivity]] at hq; linarith
      rw [hA0, hB0]; norm_num
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0); have hq := hquad (B / A)
      rw [show A * (B / A) ^ 2 - 2 * B * (B / A) + C = C - B ^ 2 / A by
        field_simp [hA_pos.ne']; ring, sub_nonneg, div_le_iff₀ hA_pos] at hq; linarith
  rw [← Real.sqrt_sq hB_nn, ← Real.sqrt_mul hA_nn]; exact Real.sqrt_le_sqrt hB_sq

private lemma integrableOn_mul_postDensityN [Fintype H] (hTheta : MeasurableSet Theta)
    (hf : IsParamDensityFamily Xi Theta f) (hf_joint : ∀ h, Measurable (Function.uncurry (f h)))
    (hw : IsMarkovTransition varpi) (hp : IsPriorDensity Theta p)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ)
    {g : EuclideanSpace ℝ (Fin dTheta) → ℝ} (hg_meas : Measurable g)
    {B : ℝ} (hg_bdd : ∀ θ ∈ Theta, |g θ| ≤ B) :
    IntegrableOn (fun θ ↦ g θ * postDensityN Theta f varpi p xi eta N θ) Theta volume := by
  refine ((integrableOn_postDensityN Theta f varpi p xi eta N).const_mul B).mono' ((hg_meas.mul
    (measurable_postDensityN Theta (fun h' ξ' ↦ (hf_joint h').comp
      (measurable_id.prodMk measurable_const)) varpi hp.1 xi eta N)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hTheta] with θ hθ
  have hp_nn := postDensityN_nonneg Theta f varpi p xi eta N θ hf.2.1 hw.1 hp.2.1
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp_nn]
  exact mul_le_mul_of_nonneg_right (hg_bdd θ hθ) hp_nn

private lemma integral_sub_postMean_mul_sub_postMean
    {g v p : EuclideanSpace ℝ (Fin dTheta) → ℝ} (hp : IntegrableOn p Theta volume)
    (hp_int : ∫ θ in Theta, p θ = 1) (hg : IntegrableOn (fun θ ↦ g θ * p θ) Theta volume)
    (hv : IntegrableOn (fun θ ↦ v θ * p θ) Theta volume)
    (hgv : IntegrableOn (fun θ ↦ g θ * v θ * p θ) Theta volume) :
    let gN := ∫ θ in Theta, g θ * p θ; let vN := ∫ θ in Theta, v θ * p θ
    ∫ θ in Theta, (g θ - gN) * (v θ - vN) * p θ = (∫ θ in Theta, g θ * v θ * p θ) - gN * vN := by
  intro gN vN
  have h12 : IntegrableOn (fun θ ↦ g θ * v θ * p θ - gN * (v θ * p θ)) Theta volume :=
    hgv.sub (hv.const_mul gN)
  have h3 : IntegrableOn (fun θ ↦ vN * (g θ * p θ - gN * p θ)) Theta volume :=
    (hg.sub (hp.const_mul gN)).const_mul vN
  have h_zero : ∫ θ in Theta, vN * (g θ * p θ - gN * p θ) = 0 := by
    rw [integral_const_mul, integral_sub hg (hp.const_mul gN), integral_const_mul, hp_int,
      mul_one]; change vN * (gN - gN) = 0; simp
  rw [show (fun θ ↦ (g θ - gN) * (v θ - vN) * p θ) = fun θ ↦
      (g θ * v θ * p θ - gN * (v θ * p θ)) - vN * (g θ * p θ - gN * p θ) by ext θ; ring,
    integral_sub h12 h3, integral_sub hgv (hv.const_mul gN), integral_const_mul, h_zero, sub_zero]

private lemma integral_sq_le_four_mul_of_add (hTheta : MeasurableSet Theta)
    {pN a b : EuclideanSpace ℝ (Fin dTheta) → ℝ} (hp_ion : IntegrableOn pN Theta volume)
    (hp_nn : ∀ θ, 0 ≤ pN θ) (hp_int : ∫ θ in Theta, pN θ = 1) {c : ℝ} (hc_nn : 0 ≤ c)
    (hb_nn : ∀ θ, 0 ≤ b θ) (h_le : ∀ θ ∈ Theta, b θ ≤ a θ + c)
    (hc_le : c ≤ ∫ θ in Theta, a θ * pN θ) (ha1 : IntegrableOn (fun θ ↦ a θ * pN θ) Theta volume)
    (ha2 : IntegrableOn (fun θ ↦ a θ ^ 2 * pN θ) Theta volume)
    (hb2 : IntegrableOn (fun θ ↦ b θ ^ 2 * pN θ) Theta volume) :
    ∫ θ in Theta, b θ ^ 2 * pN θ ≤ 4 * ∫ θ in Theta, a θ ^ 2 * pN θ := by
  have hc_sq : c ^ 2 ≤ ∫ θ in Theta, a θ ^ 2 * pN θ := (pow_le_pow_left₀ hc_nn hc_le 2).trans
    (sq_integral_mul_le_integral_sq hTheta hp_ion (fun θ _ ↦ hp_nn θ) hp_int ha1 ha2)
  have h_mono : ∫ θ in Theta, b θ ^ 2 * pN θ ≤ ∫ θ in Theta, (2 * a θ ^ 2 + 2 * c ^ 2) * pN θ :=
    setIntegral_mono_on hb2 (IntegrableOn.congr_fun ((ha2.const_mul 2).add (hp_ion.const_mul
      (2 * c ^ 2))) (fun θ _ ↦ by simp only [Pi.add_apply]; ring) hTheta) hTheta fun θ hθ ↦
      mul_le_mul_of_nonneg_right
        (by nlinarith [pow_le_pow_left₀ (hb_nn θ) (h_le θ hθ) 2, sq_nonneg (a θ - c)]) (hp_nn θ)
  have h_eq : ∫ θ in Theta, (2 * a θ ^ 2 + 2 * c ^ 2) * pN θ =
      2 * (∫ θ in Theta, a θ ^ 2 * pN θ) + 2 * c ^ 2 := by
    rw [show (fun θ ↦ (2 * a θ ^ 2 + 2 * c ^ 2) * pN θ) = fun θ ↦ 2 * (a θ ^ 2 * pN θ) +
        (2 * c ^ 2) * pN θ by ext θ; ring, integral_add (ha2.const_mul 2) (hp_ion.const_mul _),
      integral_const_mul, integral_const_mul, hp_int, mul_one]
  linarith

private lemma abs_mul_sum_kernel_le {ι : Type*} [Fintype ι] {K v : ι → ℝ} {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hK_nn : ∀ i, 0 ≤ K i) (hK_sum : ∑ i, K i ≤ 1) :
    |γ * ∑ i, K i * v i| ≤ γ * ‖v‖ := by
  rw [abs_mul, abs_of_nonneg hγ₀]; refine mul_le_mul_of_nonneg_left ?_ hγ₀
  calc |∑ i, K i * v i| ≤ ∑ i, |K i * v i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, K i * ‖v‖ := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul, abs_of_nonneg (hK_nn i)]; exact mul_le_mul_of_nonneg_left
          (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i) (hK_nn i)
    _ = (∑ i, K i) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ ‖v‖ := (mul_le_mul_of_nonneg_right hK_sum (norm_nonneg _)).trans_eq (one_mul _)

private lemma bellman_action_diff_le [Fintype X] [Fintype H] [Fintype U]
    (ℓ₁ ℓ₂ : X × H → U → ℝ) (G₁ G₂ : X × H → X × H → U → ℝ) (V W : X × H → ℝ) {γ M_bd : ℝ}
    (hγ₀ : 0 ≤ γ) (hG₁_nn : ∀ z' z u, 0 ≤ G₁ z' z u)
    (hG₁_sum : ∀ z u, ∑ z' : X × H, G₁ z' z u ≤ 1) (hW_bdd : ∀ z', |W z'| ≤ M_bd)
    (z : X × H) (u : U) :
    |(ℓ₁ z u + γ * ∑ z' : X × H, G₁ z' z u * V z') -
      (ℓ₂ z u + γ * ∑ z' : X × H, G₂ z' z u * W z')| ≤
      finiteActionValNorm (fun z' u' ↦ ℓ₁ z' u' - ℓ₂ z' u') +
      γ * M_bd * finiteTransKernelNorm (fun z'' z' u' ↦ G₁ z'' z' u' - G₂ z'' z' u') +
      γ * ‖V - W‖ := by
  have hsum : (∑ z' : X × H, (G₁ z' z u - G₂ z' z u) * W z') +
      ∑ z' : X × H, G₁ z' z u * (V z' - W z') =
      (∑ z' : X × H, G₁ z' z u * V z') - ∑ z' : X × H, G₂ z' z u * W z' := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : |γ * ∑ z' : X × H, (G₁ z' z u - G₂ z' z u) * W z'| ≤
      γ * M_bd * finiteTransKernelNorm (fun z'' z' u' ↦ G₁ z'' z' u' - G₂ z'' z' u') := by
    rw [abs_mul, abs_of_nonneg hγ₀, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) hγ₀
    calc ∑ z' : X × H, |(G₁ z' z u - G₂ z' z u) * W z'|
        ≤ ∑ z' : X × H, |G₁ z' z u - G₂ z' z u| * M_bd := Finset.sum_le_sum fun z' _ ↦
          by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hW_bdd z') (abs_nonneg _)
      _ = M_bd * ∑ z' : X × H, |G₁ z' z u - G₂ z' z u| := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ M_bd * finiteTransKernelNorm (fun z'' z' u' ↦ G₁ z'' z' u' - G₂ z'' z' u') :=
          mul_le_mul_of_nonneg_left (sum_abs_le_finiteTransKernelNorm
            (fun z'' z' u' ↦ G₁ z'' z' u' - G₂ z'' z' u') z u) ((abs_nonneg (W z)).trans (hW_bdd z))
  rw [show (ℓ₁ z u + γ * ∑ z' : X × H, G₁ z' z u * V z') -
      (ℓ₂ z u + γ * ∑ z' : X × H, G₂ z' z u * W z') = (ℓ₁ z u - ℓ₂ z u) +
      γ * ∑ z' : X × H, (G₁ z' z u - G₂ z' z u) * W z' +
      γ * ∑ z' : X × H, G₁ z' z u * (V z' - W z') by rw [add_assoc, ← mul_add, hsum]; ring]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    (abs_le_finiteActionValNorm (fun z' u' ↦ ℓ₁ z' u' - ℓ₂ z' u') z u) h2))
    (abs_mul_sum_kernel_le hγ₀ (v := fun z' ↦ V z' - W z') (fun z' ↦ hG₁_nn z' z u) (hG₁_sum z u)))

private lemma measurable_finitePostExpectedCost [Finite H] (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (hf_joint : ∀ h : H, Measurable (Function.uncurry (f h))) (varpi : Matrix H H ℝ)
    (hp_meas : Measurable p) (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (N : ℕ) (z : X × H) (u : U) : let _ : MeasurableSpace H := ⊤
    Measurable (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦ finitePostExpectedCost (X := X)
      (U := U) Xi Theta c f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N z u) := by
  let _ := Fintype.ofFinite H; simp_rw [finitePostExpectedCost_apply]
  exact measurable_integral_mul_postDensityN Theta hf_joint varpi hp_meas
    (measurable_finiteStageExpectedCost Xi c hc_meas hf_joint z u) N

private lemma measurable_finitePostTransKernel [Finite H] (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (hf_joint : ∀ h : H, Measurable (Function.uncurry (f h))) (varpi : Matrix H H ℝ)
    (hp_meas : Measurable p) (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (N : ℕ) (z' z : X × H) (u : U) : let _ : MeasurableSpace H := ⊤
    Measurable (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦ finitePostTransKernel (X := X)
      (U := U) Xi Theta F f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N z' z u) := by
  let _ := Fintype.ofFinite H; simp_rw [finitePostTransKernel_apply]
  exact measurable_integral_mul_postDensityN Theta hf_joint varpi hp_meas
    (measurable_finiteTransKernel Xi F hF_meas hf_joint varpi z' z u) N

private lemma measurable_finitePolicyVal [Finite X] [Fintype H] (hTheta : MeasurableSet Theta)
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X) (hXi : MeasurableSet Xi)
    (hw : IsMarkovTransition varpi) (hf : IsParamDensityFamily Xi Theta f)
    (hf_joint : ∀ h, Measurable (Function.uncurry (f h))) (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ)) (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (pi : X → H → U) (z : X × H) : Measurable (fun θ : EuclideanSpace ℝ (Fin dTheta) ↦
      finitePolicyVal hF hXi hw hf γ C hγ₀ hγ₁ hC hc_meas hF_meas pi θ z) := by
  classical
  let _ := Fintype.ofFinite X
  let W : ℕ → (X × H) → EuclideanSpace ℝ (Fin dTheta) → ℝ := Nat.rec (fun _ _ ↦ 0)
    fun _ Wk z' θ ↦ finiteStageExpectedCost (X := X) (U := U) Xi c f θ z' (pi z'.1 z'.2) +
      γ * ∑ z'' : X × H,
        finiteTransKernel (X := X) (U := U) Xi F f varpi θ z'' z' (pi z'.1 z'.2) * Wk z'' θ
  have hW_meas : ∀ k z', Measurable (W k z') := Nat.rec (fun _ ↦ measurable_const)
    fun _ ih z' ↦ (measurable_finiteStageExpectedCost Xi c hc_meas hf_joint z' (pi z'.1 z'.2)).add
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun z'' _ ↦
        (measurable_finiteTransKernel Xi F hF_meas hf_joint varpi z'' z' (pi z'.1 z'.2)).mul
          (ih z'')))
  let z₀ : BoundedContextFun X H := ⟨0, fun _ ↦ measurable_const⟩
  let hpm : ∀ θ, ∀ V : BoundedContextFun X H, ∀ h : H, Measurable fun x : X ↦
      bellmanActionVal (Xi := Xi) c F hF varpi (fun h' ξ ↦ f h' θ ξ) γ V x h (pi x h) :=
    fun _ _ _ ↦ measurable_of_finite_domain (Set.toFinite X) _
  have h_iter_eq : ∀ (θ : EuclideanSpace ℝ (Fin dTheta)) (hθ : θ ∈ Theta) (k : ℕ) (z' : X × H),
      (((policyBellmanOp (Xi := Xi) c F hF varpi hw f hf γ C hγ₀ hC pi hθ
        (hpm θ))^[k] z₀).1 (DiscreteSpace.mk z')) = W k z' θ := fun θ hθ ↦ Nat.rec (fun _ ↦ rfl)
    fun k ih z' ↦ by
      rw [Function.iterate_succ_apply', policyBellmanOp_apply,
        bellmanActionVal_eq_finite hXi c F hF varpi hf γ C hC hc_meas hF_meas hθ]
      dsimp only [W]; congr 2; exact Finset.sum_congr rfl fun z'' _ ↦ by rw [ih z'']
  refine measurable_of_tendsto_metrizable (f := fun k ↦ Theta.indicator (W k z))
    (fun k ↦ (hW_meas k z).indicator hTheta) (tendsto_pi_nhds.mpr fun θ ↦ ?_)
  dsimp only [finitePolicyVal]; by_cases hθ : θ ∈ Theta
  · simp only [Set.indicator_of_mem hθ, dite_eq_left hθ]
    have hcontr := contractingWith_policyBellmanOp c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC
      hc_meas hF_meas pi hθ (hpm θ)
    exact (tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ BoundedContinuousFunction.dist_coe_le_dist (DiscreteSpace.mk z))
      (tendsto_iff_dist_tendsto_zero.mp ((continuous_subtype_val.tendsto _).comp
        (hcontr.tendsto_iterate_fixedPoint z₀))))).congr fun k ↦ h_iter_eq θ hθ k z
  · simp only [Set.indicator_of_notMem hθ, dite_eq_right_iff.mpr fun h ↦ absurd h hθ]
    exact tendsto_const_nhds

private lemma measurable_finiteFixedPolicyAvgValue [Fintype X] [Fintype H]
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X) (hXi : MeasurableSet Xi)
    (hTheta : MeasurableSet Theta) (hf : IsParamDensityFamily Xi Theta f)
    (hf_joint : ∀ h, Measurable (Function.uncurry (f h))) (hw : IsMarkovTransition varpi)
    (hp : IsPriorDensity Theta p) (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ)) (N : ℕ) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (pi : X → H → U) (z : X × H) : let _ : MeasurableSpace H := ⊤
    Measurable (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦ finiteFixedPolicyAvgValue Xi Theta c F
      hF hXi hTheta f hf hf_joint varpi hw p hp hF_meas (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N
      γ hγ₀ hγ₁ pi z) := by
  let _ : MeasurableSpace H := ⊤; have _ : Finite H := inferInstance
  let W : ℕ → (X × H) → (ℕ → EuclideanSpace ℝ (Fin dXi) × H) → ℝ := Nat.rec (fun _ _ ↦ 0)
    fun _ Wk z' ω ↦ finitePostExpectedCost (X := X) (U := U) Xi Theta c f varpi p
      (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N z' (pi z'.1 z'.2) + γ * ∑ z'' : X × H,
      finitePostTransKernel (X := X) (U := U) Xi Theta F f varpi p
        (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N z'' z' (pi z'.1 z'.2) * Wk z'' ω
  have hW_meas : ∀ k z', Measurable (W k z') := Nat.rec (fun _ ↦ measurable_const)
    fun _ ih z' ↦ (measurable_finitePostExpectedCost Xi hf_joint varpi hp.1 hc_meas N z'
      (pi z'.1 z'.2)).add (measurable_const.mul (Finset.measurable_sum Finset.univ fun z'' _ ↦
      (measurable_finitePostTransKernel Xi hf_joint varpi hp.1 hF_meas N z'' z'
        (pi z'.1 z'.2)).mul (ih z'')))
  have h_iter_eq : ∀ (ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H) (k : ℕ) (z' : X × H),
      ((finiteFixedPolicyAvgOp Xi Theta c F f varpi p
        (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N γ pi)^[k] 0) z' = W k z' ω := fun ω ↦
    Nat.rec (fun _ ↦ rfl) fun k ih z' ↦ by
      rw [Function.iterate_succ_apply', finiteFixedPolicyAvgOp_apply]
      dsimp only [W]; congr 2; exact Finset.sum_congr rfl fun z'' _ ↦ by rw [ih z'']
  refine measurable_of_tendsto_metrizable (f := fun k ↦ W k z) (hW_meas · z)
    (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  have hcontr := contractingWith_finiteFixedPolicyAvgOp Xi Theta c F hF hXi hTheta f hf hf_joint
    varpi hw p hp hF_meas (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N γ hγ₀ hγ₁ pi
  have hfp_eq := hcontr.fixedPoint_unique (finiteFixedPolicyAvgOp_fixedPoint Xi Theta c F hF hXi
    hTheta f hf hf_joint varpi hw p hp hF_meas (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N γ hγ₀ hγ₁ pi)
  have ht := (continuous_apply z).tendsto _ |>.comp (hcontr.tendsto_iterate_fixedPoint 0)
  rw [← hfp_eq] at ht; exact ht.congr fun k ↦ h_iter_eq ω k z

private lemma measurable_bayesOptValue_finite [Finite X] [Fintype H] [Finite U]
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X) (hXi : MeasurableSet Xi)
    (hTheta : MeasurableSet Theta) (hf : IsParamDensityFamily Xi Theta f)
    (hf_joint : ∀ h, Measurable (Function.uncurry (f h))) (hw : IsMarkovTransition varpi)
    (hp : IsPriorDensity Theta p) (N : ℕ) (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC₀ : 0 ≤ C)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ)) (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (hU : U.Nonempty) (z : X × H) : let _ : MeasurableSpace H := ⊤
    Measurable (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦ (bayesOptValFin hF hXi hTheta hf
      hf_joint hw hp (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N γ C hγ₀ hγ₁ hC₀ hC hc_meas
      hF_meas hU).1 (DiscreteSpace.mk z)) := by
  classical
  let _ := Fintype.ofFinite X; let _ := Fintype.ofFinite U
  let _ : MeasurableSpace H := ⊤; have _ : Finite H := inferInstance; have _ := hU.to_subtype
  have h_fin_inf : ∀ g : U → ℝ, (⨅ u : U, g u) = Finset.univ.inf' Finset.univ_nonempty g :=
    fun g ↦ le_antisymm (let ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty g
      hu₀ ▸ ciInf_le (Finite.bddBelow_range g) u₀) (le_ciInf fun u ↦ Finset.inf'_le g (mem_univ u))
  have h_meas_inf : ∀ {s : Finset U} (hs : s.Nonempty)
      (g : U → (ℕ → EuclideanSpace ℝ (Fin dXi) × H) → ℝ),
      (∀ u ∈ s, Measurable (g u)) → Measurable (fun ω ↦ s.inf' hs fun u ↦ g u ω) := by
    intro s hs g hg; induction hs using Finset.Nonempty.cons_induction with
    | singleton u => simpa using hg u (Finset.mem_singleton_self u)
    | cons u s hu hs ih =>
      rw [show (fun ω ↦ (Finset.cons u s hu).inf' ⟨u, mem_cons_self u s⟩ fun v ↦ g v ω) =
          fun ω ↦ min (g u ω) (s.inf' hs fun v ↦ g v ω) by ext ω; exact Finset.inf'_cons hs _]
      exact (hg u (mem_cons_self u s)).min (ih fun v hv ↦ hg v (mem_cons.mpr (Or.inr hv)))
  let B : ℕ → (X × H) → (ℕ → EuclideanSpace ℝ (Fin dXi) × H) → ℝ := Nat.rec (fun _ _ ↦ 0)
    fun _ Bk z' ω ↦ Finset.univ.inf' Finset.univ_nonempty fun u : U ↦
      finitePostExpectedCost (X := X) (U := U) Xi Theta c f varpi p
        (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N z' u + γ * ∑ z'' : X × H,
        finitePostTransKernel (X := X) (U := U) Xi Theta F f varpi p
          (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N z'' z' u * Bk z'' ω
  have hB_meas : ∀ k z', Measurable (B k z') := Nat.rec (fun _ ↦ measurable_const)
    fun _ ih z' ↦ h_meas_inf Finset.univ_nonempty _ fun u _ ↦
      (measurable_finitePostExpectedCost Xi hf_joint varpi hp.1 hc_meas N z' u).add
        (measurable_const.mul (Finset.measurable_sum Finset.univ fun z'' _ ↦
          (measurable_finitePostTransKernel Xi hf_joint varpi hp.1 hF_meas N z'' z' u).mul
            (ih z'')))
  let z₀ : BoundedContextFun X H := ⟨0, fun _ ↦ measurable_const⟩
  let hbm (ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H) := isBayesBellmanMeasurable_of_finite
    (Set.toFinite X) Xi Theta c F hF f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N γ
  let Top (ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H) := bayesBellmanOp (X := X) (U := U) (Xi := Xi)
    c F hF f hf varpi hw p hp (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N γ C hγ₀ hC₀ hC hU (hbm ω)
  have h_iter_eq : ∀ ω k z', ((Top ω)^[k] z₀).1 (DiscreteSpace.mk z') = B k z' ω := fun ω ↦
    Nat.rec (fun _ ↦ rfl) fun k ih z' ↦ by
      rw [Function.iterate_succ_apply', bayesBellmanOp_apply, h_fin_inf]; dsimp only [B]
      refine congrArg (Finset.univ.inf' Finset.univ_nonempty) (funext fun u ↦ ?_)
      rw [bayesBellmanActionVal_eq_finite hXi hTheta c F hF hf hf_joint hw hp _ _ N γ C hC
        hc_meas hF_meas]; congr 2; exact Finset.sum_congr rfl fun z'' _ ↦ by rw [ih z'']
  refine measurable_of_tendsto_metrizable (f := fun k ↦ B k z) (hB_meas · z)
    (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  have hcontr := contractingWith_bayesBellmanOp c F hF hXi hTheta f hf varpi hw p hp
    (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N γ C hγ₀ hγ₁ hC₀ hC hc_meas hF_meas hf_joint hU (hbm ω)
  exact (tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
    (fun k ↦ BoundedContinuousFunction.dist_coe_le_dist (DiscreteSpace.mk z))
    (tendsto_iff_dist_tendsto_zero.mp ((continuous_subtype_val.tendsto _).comp
      (hcontr.tendsto_iterate_fixedPoint z₀))))).congr fun k ↦ h_iter_eq ω k z

private lemma measurable_finiteTransKernelNorm_sub [Fintype X] [Fintype H] [Fintype U]
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (hf_joint : ∀ h, Measurable (Function.uncurry (f h))) (θ₀ : EuclideanSpace ℝ (Fin dTheta)) :
    Measurable (fun θ : EuclideanSpace ℝ (Fin dTheta) ↦ finiteTransKernelNorm (fun z' z u ↦
      finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u -
      finiteTransKernel (X := X) (U := U) Xi F f varpi θ₀ z' z u)) := by
  simp_rw [finiteTransKernelNorm_def]
  exact continuous_norm.measurable.comp (measurable_pi_iff.mpr fun q : (X × H) × U ↦
    Finset.measurable_sum Finset.univ fun z' _ ↦ continuous_abs.measurable.comp
      ((measurable_finiteTransKernel Xi F hF_meas hf_joint varpi z' q.1 q.2).sub measurable_const))

private lemma finiteTransKernelNorm_sub_le_two [Fintype X] [Fintype H] [Fintype U]
    (hXi : MeasurableSet Xi) (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ)) (hf : IsParamDensityFamily Xi Theta f)
    (hw : IsMarkovTransition varpi) {θ θ₀ : EuclideanSpace ℝ (Fin dTheta)}
    (hθ : θ ∈ Theta) (hθ₀ : θ₀ ∈ Theta) : finiteTransKernelNorm (fun z' z u ↦
      finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u -
      finiteTransKernel (X := X) (U := U) Xi F f varpi θ₀ z' z u) ≤ 2 := by
  refine finiteTransKernelNorm_le _ (by positivity) fun z u ↦ ?_
  calc ∑ z' : X × H, |finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u -
        finiteTransKernel (X := X) (U := U) Xi F f varpi θ₀ z' z u|
      ≤ ∑ z' : X × H, (finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u +
          finiteTransKernel (X := X) (U := U) Xi F f varpi θ₀ z' z u) := Finset.sum_le_sum
          fun z' _ ↦ (abs_sub _ _).trans (by rw [abs_of_nonneg (finiteTransKernel_nonneg F hf hw
            θ z' z u), abs_of_nonneg (finiteTransKernel_nonneg F hf hw θ₀ z' z u)])
    _ = 2 := by rw [Finset.sum_add_distrib, sum_finiteTransKernel_eq_one hXi hF hF_meas hf hw
        hθ z u, sum_finiteTransKernel_eq_one hXi hF hF_meas hf hw hθ₀ z u]; norm_num

private lemma integrableOn_primitiveSupDiffSq_mul_postDensityN [Fintype X] [Fintype H] [Fintype U]
    (hXi : MeasurableSet Xi) (hTheta : MeasurableSet Theta)
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X) (hf : IsParamDensityFamily Xi Theta f)
    (hf_joint : ∀ h, Measurable (Function.uncurry (f h))) (hw : IsMarkovTransition varpi)
    (hp : IsPriorDensity Theta p) (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ)
    {C : ℝ} (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ)) (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)} (hthetaStar : thetaStar ∈ Theta) :
    IntegrableOn (fun θ ↦ primitiveSupDiffSq (X := X) (U := U) Xi c F f varpi thetaStar θ *
      postDensityN Theta f varpi p xi eta N θ) Theta volume := by
  have h1_meas : Measurable (fun θ : EuclideanSpace ℝ (Fin dTheta) ↦ finiteActionValNorm
      (fun z u ↦ finiteStageExpectedCost (X := X) (U := U) Xi c f θ z u -
        finiteStageExpectedCost (X := X) (U := U) Xi c f thetaStar z u)) := by
    simp_rw [finiteActionValNorm_def]; exact continuous_norm.measurable.comp
      (measurable_pi_iff.mpr fun q : (X × H) × U ↦
        (measurable_finiteStageExpectedCost Xi c hc_meas hf_joint q.1 q.2).sub measurable_const)
  have h_prim_meas :
      Measurable (primitiveSupDiffSq (X := X) (U := U) Xi c F f varpi thetaStar) := by
    simp_rw [primitiveSupDiffSq_def]
    exact (h1_meas.pow_const 2).add ((measurable_finiteTransKernelNorm_sub (X := X) (U := U)
      (Xi := Xi) (varpi := varpi) hF_meas hf_joint thetaStar).pow_const 2)
  refine integrableOn_mul_postDensityN (Xi := Xi) hTheta hf hf_joint hw hp xi eta N h_prim_meas
    (B := (2 * max C 0) ^ 2 + 4) fun θ hθ ↦ ?_
  have hc1 : finiteActionValNorm (fun z u ↦ finiteStageExpectedCost (X := X) (U := U) Xi c f θ
      z u - finiteStageExpectedCost (X := X) (U := U) Xi c f thetaStar z u) ≤ 2 * max C 0 := by
    refine finiteActionValNorm_le _ (by positivity) fun z u ↦ (abs_sub _ _).trans ?_
    linarith [abs_finiteStageExpectedCost_le hf hC hθ z u,
      abs_finiteStageExpectedCost_le hf hC hthetaStar z u]
  have hg1 := finiteTransKernelNorm_sub_le_two hXi hF hF_meas hf hw hθ hthetaStar
  rw [abs_of_nonneg (by rw [primitiveSupDiffSq_def]; positivity), primitiveSupDiffSq_def]
  nlinarith [finiteActionValNorm_nonneg (fun z u ↦
    finiteStageExpectedCost (X := X) (U := U) Xi c f θ z u -
    finiteStageExpectedCost (X := X) (U := U) Xi c f thetaStar z u),
    finiteTransKernelNorm_nonneg (fun z' z u ↦
      finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u -
      finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u)]

private lemma tendsto_measureReal_not_goodPostDensityN [Fintype H] [DecidableEq H]
    (hXi : MeasurableSet Xi) {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    (hf : IsParamDensityFamily Xi Theta f) (hf_joint : ∀ h, Measurable (Function.uncurry (f h)))
    (hw : IsMarkovTransition varpi) {nu : H → ℝ} (hnu : IsStationaryDist varpi nu)
    (hp : IsPriorDensity Theta p) {hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X} {γ : ℝ}
    {VStar : BoundedContextFun X H} {piStar : X → H → U}
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)} {eta₁ : H}
    (hbvm : BvMAssumptions (dX := dX) (dU := dU) (dXi := dXi) (dTheta := dTheta)
      (X := X) (U := U) Xi Theta c F hF q f hw γ VStar piStar thetaStar)
    (hpos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.ball thetaStar hbvm.eps, 0 < f h θ ξ)
    {thetaHat : ℕ → (ℕ → EuclideanSpace ℝ (Fin dXi) × H) → EuclideanSpace ℝ (Fin dTheta)}
    (hcbvm : ContextualWeightedBvMAssumptions Xi Theta hq f hw nu p eta₁ thetaHat thetaStar) :
    let _ : MeasurableSpace H := ⊤
    Tendsto (fun N : ℕ ↦ (trueProcessLaw Xi q hw eta₁).real {ω | ¬ (1 ≤ N ∧ ∫ θ in Theta,
      postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ = 1)})
      atTop (𝓝 0) := by
  let _ : MeasurableSpace H := ⊤; have _ := isProbabilityMeasure_trueProcessLaw_aux Xi hq hw eta₁
  refine tendsto_measureReal_compl_of_ae_eventually' (fun N ↦ ?_)
    (ae_eventually_goodPostDensityN hcbvm hXi hnu hf hf_joint hp hbvm hpos)
  have h1 : MeasurableSet {ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H | 1 ≤ N} := by
    by_cases hN : 1 ≤ N <;> simp [hN]
  have h2 : MeasurableSet {ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H | ∫ θ in Theta,
      postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ = 1} := by
    simpa only [one_mul] using measurableSet_eq_fun (measurable_integral_mul_postDensityN Theta
      hf_joint varpi hp.1 (φ := fun _ ↦ (1 : ℝ)) measurable_const N)
      (measurable_const : Measurable fun _ : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦ (1 : ℝ))
  exact h1.inter h2

/-! ### 2. Fixed-Policy Posterior Average -/

private lemma norm_policyValue_sub_le [Fintype X] [Fintype H] [Fintype U]
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X) (hXi : MeasurableSet Xi)
    (hw : IsMarkovTransition varpi) (hf : IsParamDensityFamily Xi Theta f) (γ C : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ)) (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (pi : X → H → U) {θ θ' : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Theta) (hθ' : θ' ∈ Theta) :
    ‖fun z : X × H ↦ finitePolicyVal hF hXi hw hf γ C hγ₀ hγ₁ hC hc_meas hF_meas pi θ z -
      finitePolicyVal hF hXi hw hf γ C hγ₀ hγ₁ hC hc_meas hF_meas pi θ' z‖ ≤
      (1 - γ)⁻¹ * (finiteActionValNorm (fun z u ↦
          finiteStageExpectedCost (X := X) (U := U) Xi c f θ z u -
          finiteStageExpectedCost (X := X) (U := U) Xi c f θ' z u) + γ * (max C 0 / (1 - γ)) *
        finiteTransKernelNorm (fun z' z u ↦
          finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u -
          finiteTransKernel (X := X) (U := U) Xi F f varpi θ' z' z u)) := by
  let ℓ := finiteStageExpectedCost (X := X) (U := U) Xi c f
  let G := finiteTransKernel (X := X) (U := U) Xi F f varpi
  let V_th := finitePolicyVal hF hXi hw hf γ C hγ₀ hγ₁ hC hc_meas hF_meas pi
  let hpm : ∀ θ₀ : EuclideanSpace ℝ (Fin dTheta), ∀ V : BoundedContextFun X H, ∀ h : H,
      Measurable fun x : X ↦ bellmanActionVal (Xi := Xi) c F hF varpi (fun h' ξ ↦ f h' θ₀ ξ)
        γ V x h (pi x h) := fun _ _ _ ↦ measurable_of_finite_domain (Set.toFinite X) _
  set V := policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas pi hθ (hpm θ)
  set V' := policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas pi hθ' (hpm θ')
  let diff : X × H → ℝ := fun z ↦ V_th θ z - V_th θ' z
  have hV_eq : ∀ z, V_th θ z = V.1 (DiscreteSpace.mk z) :=
    fun z ↦ by dsimp only [V_th, finitePolicyVal]; rw [dite_eq_left hθ]
  have hV'_eq : ∀ z, V_th θ' z = V'.1 (DiscreteSpace.mk z) :=
    fun z ↦ by dsimp only [V_th, finitePolicyVal]; rw [dite_eq_left hθ']
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hV'_le : ∀ z : X × H, |V'.1 (DiscreteSpace.mk z)| ≤ max C 0 / (1 - γ) := fun z ↦
    (BoundedContinuousFunction.norm_coe_le_norm V'.1 _).trans
      (norm_policyValue_le c F hF hXi varpi hw hf γ C hγ₀ hγ₁ hC hc_meas hF_meas pi hθ' (hpm θ'))
  have h_pt : ∀ z : X × H, |diff z| ≤ finiteActionValNorm (fun z u ↦ ℓ θ z u - ℓ θ' z u) +
      γ * (max C 0 / (1 - γ)) * finiteTransKernelNorm (fun z' z u ↦ G θ z' z u - G θ' z' z u) +
      γ * ‖diff‖ := fun z ↦ by
    have hfp := congrArg (fun W : BoundedContextFun X H ↦ W.1 (DiscreteSpace.mk z))
      (policyBellmanOp_policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas pi
        hθ (hpm θ))
    have hfp' := congrArg (fun W : BoundedContextFun X H ↦ W.1 (DiscreteSpace.mk z))
      (policyBellmanOp_policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas pi
        hθ' (hpm θ'))
    rw [policyBellmanOp_apply, bellmanActionVal_eq_finite hXi c F hF varpi hf γ C hC hc_meas
      hF_meas hθ] at hfp
    rw [policyBellmanOp_apply, bellmanActionVal_eq_finite hXi c F hF varpi hf γ C hC hc_meas
      hF_meas hθ'] at hfp'
    have hbd := bellman_action_diff_le (ℓ θ) (ℓ θ') (G θ) (G θ')
      (fun w ↦ V.1 (DiscreteSpace.mk w)) (fun w ↦ V'.1 (DiscreteSpace.mk w)) hγ₀
      (fun z' z u ↦ finiteTransKernel_nonneg (X := X) (U := U) F hf hw θ z' z u)
      (fun z u ↦ (sum_finiteTransKernel_eq_one hXi hF hF_meas hf hw hθ z u).le) hV'_le z
      (pi z.1 z.2)
    rw [show (fun w ↦ V.1 (DiscreteSpace.mk w)) - (fun w ↦ V'.1 (DiscreteSpace.mk w)) = diff from
      funext fun w ↦ by simp only [Pi.sub_apply, diff, hV_eq w, hV'_eq w]] at hbd
    dsimp only [diff]; rw [hV_eq z, hV'_eq z, ← hfp, ← hfp']; exact hbd
  have hnorm_le : ‖diff‖ ≤ finiteActionValNorm (fun z u ↦ ℓ θ z u - ℓ θ' z u) +
      γ * (max C 0 / (1 - γ)) * finiteTransKernelNorm (fun z' z u ↦ G θ z' z u - G θ' z' z u) +
      γ * ‖diff‖ := (pi_norm_le_iff_of_nonneg (add_nonneg (add_nonneg (finiteActionValNorm_nonneg _)
    (mul_nonneg (mul_nonneg hγ₀ (div_nonneg (le_max_right C 0) h1γ.le))
      (finiteTransKernelNorm_nonneg _))) (mul_nonneg hγ₀ (norm_nonneg _)))).mpr fun z ↦ by
    rw [Real.norm_eq_abs]; exact h_pt z
  rw [inv_mul_eq_div, le_div_iff₀' h1γ]; change (1 - γ) * ‖diff‖ ≤ _; linarith

private lemma finiteTransKernelNorm_post_sub_le [Fintype X] [Fintype H] [Fintype U]
    (hXi : MeasurableSet Xi) (hTheta : MeasurableSet Theta)
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X) (hf : IsParamDensityFamily Xi Theta f)
    (hf_joint : ∀ h, Measurable (Function.uncurry (f h))) (hw : IsMarkovTransition varpi)
    (hp : IsPriorDensity Theta p) (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ)
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ)) {thetaStar : EuclideanSpace ℝ (Fin dTheta)}
    (hthetaStar : thetaStar ∈ Theta)
    (h_int1 : ∫ θ in Theta, postDensityN Theta f varpi p xi eta N θ = 1) :
    finiteTransKernelNorm (fun z' z u ↦
      finitePostTransKernel (X := X) (U := U) Xi Theta F f varpi p xi eta N z' z u -
      finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u) ≤
    ∫ θ in Theta, finiteTransKernelNorm (fun z' z u ↦
      finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u -
      finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u) *
      postDensityN Theta f varpi p xi eta N θ := by
  let G := finiteTransKernel (X := X) (U := U) Xi F f varpi
  let GN := finitePostTransKernel (X := X) (U := U) Xi Theta F f varpi p xi eta N
  let pN := postDensityN Theta f varpi p xi eta N
  have hp_ion := integrableOn_postDensityN Theta f varpi p xi eta N
  have hp_nn : ∀ θ, 0 ≤ pN θ :=
    fun θ ↦ postDensityN_nonneg Theta f varpi p xi eta N θ hf.2.1 hw.1 hp.2.1
  have h_ker_int_le : IntegrableOn (fun θ ↦
      finiteTransKernelNorm (fun z' z u ↦ G θ z' z u - G thetaStar z' z u) * pN θ) Theta volume :=
    integrableOn_mul_postDensityN hTheta hf hf_joint hw hp xi eta N
      (measurable_finiteTransKernelNorm_sub (X := X) (U := U) (Xi := Xi) (varpi := varpi)
        hF_meas hf_joint thetaStar) (B := 2) fun θ hθ ↦ by
        rw [abs_of_nonneg (finiteTransKernelNorm_nonneg _)]
        exact finiteTransKernelNorm_sub_le_two hXi hF hF_meas hf hw hθ hthetaStar
  refine finiteTransKernelNorm_le _ (setIntegral_nonneg hTheta fun θ _ ↦
    mul_nonneg (finiteTransKernelNorm_nonneg _) (hp_nn θ)) fun z u ↦ ?_
  have hG_θ_ion : ∀ z' : X × H, IntegrableOn (fun θ ↦ G θ z' z u * pN θ) Theta volume := fun z' ↦
    integrableOn_transKernel_mul_postDensityN hXi hTheta F hF hf hf_joint hw hp xi eta N hF_meas
      z' z u
  have h_abs_ion : ∀ z' : X × H,
      IntegrableOn (fun θ ↦ |G θ z' z u - G thetaStar z' z u| * pN θ) Theta volume := fun z' ↦ by
    have hsub : IntegrableOn (fun θ ↦ (G θ z' z u - G thetaStar z' z u) * pN θ) Theta volume :=
      IntegrableOn.congr_fun ((hG_θ_ion z').sub (hp_ion.const_mul (G thetaStar z' z u)))
        (fun θ _ ↦ by simp only [Pi.sub_apply]; ring) hTheta
    exact IntegrableOn.congr_fun hsub.abs
      (fun θ _ ↦ by simp only [abs_mul, abs_of_nonneg (hp_nn θ)]) hTheta
  have h_term_le : ∀ z' : X × H, |GN z' z u - G thetaStar z' z u| ≤
      ∫ θ in Theta, |G θ z' z u - G thetaStar z' z u| * pN θ := fun z' ↦ by
    have h_c := integral_const_mul (G thetaStar z' z u) pN (μ := volume.restrict Theta)
    rw [h_int1, mul_one] at h_c
    rw [show GN z' z u - G thetaStar z' z u = ∫ θ in Theta, (G θ z' z u - G thetaStar z' z u) *
        pN θ by
      rw [show (fun θ ↦ (G θ z' z u - G thetaStar z' z u) * pN θ) = fun θ ↦
          G θ z' z u * pN θ - G thetaStar z' z u * pN θ by ext θ; ring,
        integral_sub (hG_θ_ion z') (hp_ion.const_mul (G thetaStar z' z u)), h_c]
      dsimp only [GN, G, pN]; rw [finitePostTransKernel_apply]]
    exact abs_integral_le_integral_abs.trans (le_of_eq
      (setIntegral_congr_fun hTheta fun θ _ ↦ by rw [abs_mul, abs_of_nonneg (hp_nn θ)]))
  calc ∑ z' : X × H, |GN z' z u - G thetaStar z' z u|
      ≤ ∑ z' : X × H, ∫ θ in Theta, |G θ z' z u - G thetaStar z' z u| * pN θ :=
        Finset.sum_le_sum fun z' _ ↦ h_term_le z'
    _ = ∫ θ in Theta, (∑ z' : X × H, |G θ z' z u - G thetaStar z' z u|) * pN θ := by
        rw [← integral_finset_sum Finset.univ fun z' _ ↦ h_abs_ion z']
        exact setIntegral_congr_fun hTheta fun θ _ ↦ by rw [Finset.sum_mul]
    _ ≤ ∫ θ in Theta, finiteTransKernelNorm (fun z' z u ↦ G θ z' z u - G thetaStar z' z u) *
          pN θ := setIntegral_mono_on (IntegrableOn.congr_fun (integrable_finset_sum Finset.univ
        fun z' _ ↦ h_abs_ion z') (fun θ _ ↦ by rw [Finset.sum_mul]) hTheta) h_ker_int_le hTheta
        fun θ _ ↦ mul_le_mul_of_nonneg_right
          (sum_abs_le_finiteTransKernelNorm (fun z' z u ↦ G θ z' z u - G thetaStar z' z u) z u)
          (hp_nn θ)

private lemma norm_finiteFixedPolicyAvgValue_sub_postMean_le [Fintype X] [Fintype H] [Fintype U]
    (hXi : MeasurableSet Xi) (hTheta : MeasurableSet Theta)
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X) (hf : IsParamDensityFamily Xi Theta f)
    (hf_joint : ∀ h, Measurable (Function.uncurry (f h))) (hw : IsMarkovTransition varpi)
    (hp : IsPriorDensity Theta p) (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ)) (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (pi : X → H → U) {thetaStar : EuclideanSpace ℝ (Fin dTheta)} (hthetaStar : thetaStar ∈ Theta)
    (h_int1 : ∫ θ in Theta, postDensityN Theta f varpi p xi eta N θ = 1) :
    let K_V : ℝ := (1 - γ)⁻¹ * max 1 (γ * (max C 0 / (1 - γ)))
    let C_avg : ℝ := (γ / (1 - γ)) * (4 * Real.sqrt 2 * K_V)
    ‖fun z : X × H ↦ finiteFixedPolicyAvgValue Xi Theta c F hF hXi hTheta f hf hf_joint varpi hw
        p hp hF_meas xi eta N γ hγ₀ hγ₁ pi z -
      ∫ θ in Theta, finitePolicyVal hF hXi hw hf γ C hγ₀ hγ₁ hC hc_meas hF_meas pi θ z *
        postDensityN Theta f varpi p xi eta N θ‖ ≤
      C_avg * ∫ θ in Theta, primitiveSupDiffSq (X := X) (U := U) Xi c F f varpi thetaStar θ *
        postDensityN Theta f varpi p xi eta N θ := by
  classical
  intro K_V C_avg
  let ℓ := finiteStageExpectedCost (X := X) (U := U) Xi c f
  let ℓN := finitePostExpectedCost (X := X) (U := U) Xi Theta c f varpi p xi eta N
  let G := finiteTransKernel (X := X) (U := U) Xi F f varpi
  let GN := finitePostTransKernel (X := X) (U := U) Xi Theta F f varpi p xi eta N
  let pN := postDensityN Theta f varpi p xi eta N
  let V_th := finitePolicyVal hF hXi hw hf γ C hγ₀ hγ₁ hC hc_meas hF_meas pi
  let ion {g : EuclideanSpace ℝ (Fin dTheta) → ℝ} (hg : Measurable g) {B : ℝ}
      (hb : ∀ θ ∈ Theta, |g θ| ≤ B) :=
    integrableOn_mul_postDensityN hTheta hf hf_joint hw hp xi eta N hg hb
  have hp_ion := integrableOn_postDensityN Theta f varpi p xi eta N
  have hp_nn : ∀ θ, 0 ≤ pN θ :=
    fun θ ↦ postDensityN_nonneg Theta f varpi p xi eta N θ hf.2.1 hw.1 hp.2.1
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁; let M_bd : ℝ := max C 0 / (1 - γ)
  have hM_nn : 0 ≤ M_bd := div_nonneg (le_max_right C 0) h1γ.le
  have hV_bdd : ∀ θ ∈ Theta, ∀ z : X × H, |V_th θ z| ≤ M_bd := fun θ hθ z ↦ by
    dsimp only [V_th, finitePolicyVal]; rw [dite_eq_left hθ]
    exact (BoundedContinuousFunction.norm_coe_le_norm _ _).trans
      (norm_policyValue_le c F hF hXi varpi hw hf γ C hγ₀ hγ₁ hC hc_meas hF_meas pi hθ _)
  have hV_meas : ∀ z : X × H, Measurable (fun θ ↦ V_th θ z) := fun z ↦
    measurable_finitePolicyVal hTheta hF hXi hw hf hf_joint γ C hγ₀ hγ₁ hC hc_meas hF_meas pi z
  have hV_ion : ∀ z : X × H, IntegrableOn (fun θ ↦ V_th θ z * pN θ) Theta volume :=
    fun z ↦ ion (hV_meas z) (hV_bdd · · z)
  let V_bar := finiteFixedPolicyAvgValue Xi Theta c F hF hXi hTheta f hf hf_joint varpi hw p hp
    hF_meas xi eta N γ hγ₀ hγ₁ pi
  let V_avg : X × H → ℝ := fun z ↦ ∫ θ in Theta, V_th θ z * pN θ
  let D_N : X × H → ℝ := fun z ↦ V_bar z - V_avg z
  let dG : EuclideanSpace ℝ (Fin dTheta) → ℝ :=
    fun θ ↦ finiteTransKernelNorm (fun z' z u ↦ G θ z' z u - G thetaStar z' z u)
  let cGN : ℝ := finiteTransKernelNorm (fun z' z u ↦ GN z' z u - G thetaStar z' z u)
  let u_fn : EuclideanSpace ℝ (Fin dTheta) → ℝ := fun θ ↦ dG θ + cGN
  let v_fn : EuclideanSpace ℝ (Fin dTheta) → ℝ := fun θ ↦ ‖fun z : X × H ↦ V_th θ z - V_avg z‖
  have hu_nn : ∀ θ, 0 ≤ u_fn θ :=
    fun _ ↦ add_nonneg (finiteTransKernelNorm_nonneg _) (finiteTransKernelNorm_nonneg _)
  have hv_nn : ∀ θ, 0 ≤ v_fn θ := fun _ ↦ norm_nonneg _
  have hcGN_le : cGN ≤ 2 := finiteTransKernelNorm_le _ (by positivity) fun z u ↦
    (Finset.sum_le_sum fun z' _ ↦ (abs_sub _ _).trans (by rw [abs_of_nonneg
      (finitePostTransKernel_nonneg hTheta hf hw hp xi eta N z' z u), abs_of_nonneg
      (finiteTransKernel_nonneg F hf hw thetaStar z' z u)])).trans_eq (by
      rw [Finset.sum_add_distrib, sum_finitePostTransKernel_eq_integral hXi hTheta hF hF_meas hf
        hf_joint hw hp xi eta N z u, sum_finiteTransKernel_eq_one hXi hF hF_meas hf hw hthetaStar
        z u, h_int1]; norm_num)
  have hu_bdd : ∀ θ ∈ Theta, u_fn θ ≤ 4 := fun θ hθ ↦
    (add_le_add (finiteTransKernelNorm_sub_le_two hXi hF hF_meas hf hw hθ hthetaStar)
      hcGN_le).trans (by norm_num)
  have hVavg_bdd : ∀ z : X × H, |V_avg z| ≤ M_bd := fun z ↦ abs_integral_le_integral_abs.trans
    ((setIntegral_mono_on (hV_ion z).abs (hp_ion.const_mul M_bd) hTheta fun θ hθ ↦ by
      rw [abs_mul, abs_of_nonneg (hp_nn θ)]
      exact mul_le_mul_of_nonneg_right (hV_bdd θ hθ z) (hp_nn θ)).trans_eq
      (by rw [integral_const_mul, h_int1, mul_one]))
  have hv_bdd : ∀ θ ∈ Theta, v_fn θ ≤ 2 * M_bd := fun θ hθ ↦
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun z ↦ by
      rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (by linarith [hV_bdd θ hθ z, hVavg_bdd z])
  have hdG_meas : Measurable dG := measurable_finiteTransKernelNorm_sub (X := X) (U := U) (Xi := Xi)
    (varpi := varpi) hF_meas hf_joint thetaStar
  have hu_meas : Measurable u_fn := hdG_meas.add measurable_const
  have hv_meas : Measurable v_fn :=
    continuous_norm.measurable.comp (measurable_pi_iff.mpr fun z ↦ (hV_meas z).sub measurable_const)
  have huv_ion : IntegrableOn (fun θ ↦ u_fn θ * v_fn θ * pN θ) Theta volume :=
    ion (hu_meas.mul hv_meas) (B := 4 * (2 * M_bd)) fun θ hθ ↦ by
      rw [abs_of_nonneg (mul_nonneg (hu_nn θ) (hv_nn θ))]
      exact mul_le_mul (hu_bdd θ hθ) (hv_bdd θ hθ) (hv_nn θ) (by norm_num)
  have hu2_ion : IntegrableOn (fun θ ↦ u_fn θ ^ 2 * pN θ) Theta volume := ion (hu_meas.pow_const 2)
    (B := 4 ^ 2) fun θ hθ ↦
      by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hu_nn θ) (hu_bdd θ hθ) 2
  have hv2_ion : IntegrableOn (fun θ ↦ v_fn θ ^ 2 * pN θ) Theta volume := ion (hv_meas.pow_const 2)
    (B := (2 * M_bd) ^ 2) fun θ hθ ↦
      by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hv_nn θ) (hv_bdd θ hθ) 2
  have hD_pt : ∀ z : X × H,
      |D_N z| ≤ γ * ‖D_N‖ + γ * ∫ θ in Theta, u_fn θ * v_fn θ * pN θ := fun z ↦ by
    let u := pi z.1 z.2
    have hVbar_eq : V_bar z = ℓN z u + γ * ∑ z' : X × H, GN z' z u * V_bar z' := by
      have hfp := congrArg (fun W ↦ W z) (finiteFixedPolicyAvgOp_fixedPoint Xi Theta c F hF hXi
        hTheta f hf hf_joint varpi hw p hp hF_meas xi eta N γ hγ₀ hγ₁ pi)
      rw [finiteFixedPolicyAvgOp_apply] at hfp; exact hfp.symm
    have hGV_ion : ∀ z' : X × H,
        IntegrableOn (fun θ ↦ G θ z' z u * V_th θ z' * pN θ) Theta volume := fun z' ↦
      ion ((measurable_finiteTransKernel Xi F hF_meas hf_joint varpi z' z u).mul (hV_meas z'))
        (B := M_bd) fun θ hθ ↦ by
          rw [abs_mul, abs_of_nonneg (finiteTransKernel_nonneg (X := X) (U := U) F hf hw θ z' z u)]
          simpa only [one_mul] using mul_le_mul (finiteTransKernel_le_one hXi hF hF_meas hf hw hθ
            z' z u) (hV_bdd θ hθ z') (abs_nonneg _) zero_le_one
    have hVavg_eq : V_avg z = ℓN z u + γ * ∑ z' : X × H, ∫ θ in Theta,
        G θ z' z u * V_th θ z' * pN θ := by
      have hcongr : V_avg z = ∫ θ in Theta, (ℓ θ z u * pN θ +
          ∑ z' : X × H, γ * (G θ z' z u * V_th θ z' * pN θ)) := setIntegral_congr_fun hTheta
        fun θ hθ ↦ by
          have hfp := congrArg (fun W : BoundedContextFun X H ↦ W.1 (DiscreteSpace.mk z))
            (policyBellmanOp_policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas
              hF_meas pi hθ (fun _ _ ↦ measurable_of_finite_domain (Set.toFinite X) _))
          rw [policyBellmanOp_apply, bellmanActionVal_eq_finite hXi c F hF varpi hf γ C hC hc_meas
            hF_meas hθ] at hfp
          rw [show V_th θ z = ℓ θ z u + γ * ∑ z' : X × H, G θ z' z u * V_th θ z' from by
            simp only [V_th, finitePolicyVal, dite_eq_left hθ]; exact hfp.symm, add_mul,
            Finset.mul_sum, Finset.sum_mul]
          exact congrArg (_ + ·) (Finset.sum_congr rfl fun z' _ ↦ by ring)
      rw [hcongr, integral_add (integrableOn_stageCost_mul_postDensityN Xi hTheta c hf hf_joint hw
          hp xi eta N hC hc_meas z u) (integrable_finset_sum Finset.univ fun z' _ ↦
          (hGV_ion z').const_mul γ), integral_finset_sum Finset.univ fun z' _ ↦
          (hGV_ion z').const_mul γ]; dsimp only [ℓN]; rw [finitePostExpectedCost_apply]
      congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z' _ ↦ integral_const_mul γ _
    have h_diff_ion : ∀ z' : X × H, IntegrableOn (fun θ ↦
        (G θ z' z u - GN z' z u) * (V_th θ z' - V_avg z') * pN θ) Theta volume := fun z' ↦
      ion (((measurable_finiteTransKernel Xi F hF_meas hf_joint varpi z' z u).sub
          measurable_const).mul ((hV_meas z').sub measurable_const)) (B := 2 * (2 * M_bd))
        fun θ hθ ↦ by
          have h2_nn := finitePostTransKernel_nonneg (X := X) (U := U) (F := F) hTheta hf hw hp
            xi eta N z' z u
          have hs := Finset.single_le_sum (fun z'' _ ↦ finitePostTransKernel_nonneg (X := X)
            (U := U) (F := F) hTheta hf hw hp xi eta N z'' z u) (Finset.mem_univ z')
          dsimp only [GN] at hs ⊢
          rw [sum_finitePostTransKernel_eq_integral hXi hTheta hF hF_meas hf hf_joint
            hw hp xi eta N, h_int1] at hs
          have hG1 : |G θ z' z u - GN z' z u| ≤ 2 := (abs_sub _ _).trans (by
            rw [abs_of_nonneg (finiteTransKernel_nonneg (X := X) (U := U) F hf hw θ z' z u),
              abs_of_nonneg h2_nn]
            linarith [finiteTransKernel_le_one hXi hF hF_meas hf hw hθ z' z u])
          rw [abs_mul]; exact mul_le_mul hG1 ((abs_sub _ _).trans
            (by linarith [hV_bdd θ hθ z', hVavg_bdd z'])) (abs_nonneg _) (by norm_num)
    have hD_eq : D_N z = γ * ∑ z' : X × H, GN z' z u * D_N z' - γ * ∫ θ in Theta,
        (∑ z' : X × H, (G θ z' z u - GN z' z u) * (V_th θ z' - V_avg z')) * pN θ := by
      have h_inner_eq : ∀ z' : X × H,
          (∫ θ in Theta, (G θ z' z u - GN z' z u) * (V_th θ z' - V_avg z') * pN θ) =
          (∫ θ in Theta, G θ z' z u * V_th θ z' * pN θ) - GN z' z u * V_avg z' := fun z' ↦ by
        have h_res := integral_sub_postMean_mul_sub_postMean (Theta := Theta)
          (g := fun θ ↦ G θ z' z u) (v := fun θ ↦ V_th θ z') (p := pN) hp_ion h_int1
          (integrableOn_transKernel_mul_postDensityN hXi hTheta F hF hf hf_joint hw hp xi eta N
            hF_meas z' z u) (hV_ion z') (hGV_ion z')
        dsimp only at h_res
        rwa [show (∫ θ in Theta, G θ z' z u * pN θ) = GN z' z u from by
          dsimp only [GN, G, pN]; rw [finitePostTransKernel_apply]] at h_res
      rw [show (∫ θ in Theta, (∑ z' : X × H, (G θ z' z u - GN z' z u) * (V_th θ z' - V_avg z')) *
            pN θ) = ∑ z' : X × H, ∫ θ in Theta, (G θ z' z u - GN z' z u) * (V_th θ z' - V_avg z') *
            pN θ by
          rw [← integral_finset_sum Finset.univ fun z' _ ↦ h_diff_ion z']
          exact setIntegral_congr_fun hTheta fun θ _ ↦ by rw [Finset.sum_mul]]
      simp_rw [h_inner_eq, Finset.sum_sub_distrib]; dsimp only [D_N]; rw [hVbar_eq, hVavg_eq]
      rw [show ∑ z' : X × H, GN z' z u * (V_bar z' - V_avg z') = (∑ z' : X × H, GN z' z u *
            V_bar z') - ∑ z' : X × H, GN z' z u * V_avg z' by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun z' _ ↦ by ring]; ring
    have h_part1 := abs_mul_sum_kernel_le hγ₀ (v := D_N) (fun z' ↦ finitePostTransKernel_nonneg
      (X := X) (U := U) (F := F) hTheta hf hw hp xi eta N z' z u) (by
        rw [sum_finitePostTransKernel_eq_integral hXi hTheta hF hF_meas hf hf_joint hw hp
          xi eta N, h_int1])
    have h_part2 : |γ * ∫ θ in Theta, (∑ z' : X × H, (G θ z' z u - GN z' z u) *
          (V_th θ z' - V_avg z')) * pN θ| ≤ γ * ∫ θ in Theta, u_fn θ * v_fn θ * pN θ := by
      rw [abs_mul, abs_of_nonneg hγ₀]
      refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans (setIntegral_mono_on
        (IntegrableOn.congr_fun (integrable_finset_sum Finset.univ fun z' _ ↦ h_diff_ion z')
          (fun θ _ ↦ by rw [← Finset.sum_mul]) hTheta).abs huv_ion hTheta fun θ _ ↦ ?_)) hγ₀
      rw [abs_mul, abs_of_nonneg (hp_nn θ)]; refine mul_le_mul_of_nonneg_right ?_ (hp_nn θ)
      have h_tri : ∀ z' : X × H, |G θ z' z u - GN z' z u| ≤
          |G θ z' z u - G thetaStar z' z u| + |GN z' z u - G thetaStar z' z u| := fun z' ↦ by
        rw [abs_sub_comm (GN z' z u)]; exact abs_sub_le _ _ _
      calc |∑ z' : X × H, (G θ z' z u - GN z' z u) * (V_th θ z' - V_avg z')|
          ≤ ∑ z' : X × H, |G θ z' z u - GN z' z u| * v_fn θ := (abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun z' _ ↦ by
                have h_v := norm_le_pi_norm (fun w : X × H ↦ V_th θ w - V_avg w) z'
                rw [Real.norm_eq_abs] at h_v; rw [abs_mul]
                exact mul_le_mul_of_nonneg_left h_v (abs_nonneg _))
        _ = (∑ z' : X × H, |G θ z' z u - GN z' z u|) * v_fn θ := (Finset.sum_mul _ _ _).symm
        _ ≤ u_fn θ * v_fn θ := mul_le_mul_of_nonneg_right ((Finset.sum_le_sum fun z' _ ↦
              h_tri z').trans (le_of_eq_of_le Finset.sum_add_distrib (add_le_add
            (sum_abs_le_finiteTransKernelNorm (fun z' z u ↦ G θ z' z u - G thetaStar z' z u) z u)
            (sum_abs_le_finiteTransKernelNorm (fun z' z u ↦ GN z' z u - G thetaStar z' z u)
              z u)))) (hv_nn θ)
    rw [hD_eq]; exact (abs_sub _ _).trans (add_le_add h_part1 h_part2)
  let S_N : ℝ :=
    ∫ θ in Theta, primitiveSupDiffSq (X := X) (U := U) Xi c F f varpi thetaStar θ * pN θ
  have hS_nn : 0 ≤ S_N := setIntegral_nonneg hTheta fun θ _ ↦
    by rw [primitiveSupDiffSq_def]; exact mul_nonneg (by positivity) (hp_nn θ)
  have hG1_ion : IntegrableOn (fun θ ↦ dG θ * pN θ) Theta volume := ion hdG_meas (B := 2)
    fun θ hθ ↦ by rw [abs_of_nonneg (finiteTransKernelNorm_nonneg _)]
                  exact finiteTransKernelNorm_sub_le_two hXi hF hF_meas hf hw hθ hthetaStar
  have hG_sq_ion : IntegrableOn (fun θ ↦ dG θ ^ 2 * pN θ) Theta volume :=
    ion (hdG_meas.pow_const 2) (B := 4) fun θ hθ ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      have h1 := finiteTransKernelNorm_sub_le_two hXi hF hF_meas hf hw hθ hthetaStar
      nlinarith [finiteTransKernelNorm_nonneg (fun z' z u ↦ G θ z' z u - G thetaStar z' z u)]
  have hprim_ion := integrableOn_primitiveSupDiffSq_mul_postDensityN (c := c) hXi hTheta hF hf
    hf_joint hw hp xi eta N hC hc_meas hF_meas hthetaStar
  have hS_G_le : ∫ θ in Theta, dG θ ^ 2 * pN θ ≤ S_N := setIntegral_mono_on hG_sq_ion hprim_ion
    hTheta fun θ _ ↦ by
      rw [primitiveSupDiffSq_def, add_mul]; exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _)
        (hp_nn θ))
  have hA_le : ∫ θ in Theta, u_fn θ ^ 2 * pN θ ≤ 4 * S_N :=
    (integral_sq_le_four_mul_of_add hTheta hp_ion hp_nn h_int1 (finiteTransKernelNorm_nonneg _)
      hu_nn (fun θ _ ↦ le_rfl) (finiteTransKernelNorm_post_sub_le hXi hTheta hF hf hf_joint hw hp
        xi eta N hF_meas hthetaStar h_int1) hG1_ion hG_sq_ion hu2_ion).trans (by linarith)
  let v_star_fn : EuclideanSpace ℝ (Fin dTheta) → ℝ :=
    fun θ ↦ ‖fun z : X × H ↦ V_th θ z - V_th thetaStar z‖
  have hvs_meas : Measurable v_star_fn :=
    continuous_norm.measurable.comp (measurable_pi_iff.mpr fun z ↦ (hV_meas z).sub measurable_const)
  have hvs_bdd : ∀ θ ∈ Theta, v_star_fn θ ≤ 2 * M_bd := fun θ hθ ↦
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun z ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by linarith [hV_bdd θ hθ z, hV_bdd thetaStar hthetaStar z])
  have hvs1_ion : IntegrableOn (fun θ ↦ v_star_fn θ * pN θ) Theta volume := ion hvs_meas
    (B := 2 * M_bd) fun θ hθ ↦ by rw [abs_of_nonneg (norm_nonneg _)]; exact hvs_bdd θ hθ
  have hvs2_ion : IntegrableOn (fun θ ↦ v_star_fn θ ^ 2 * pN θ) Theta volume :=
    ion (hvs_meas.pow_const 2) (B := (2 * M_bd) ^ 2) fun θ hθ ↦
      by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hvs_bdd θ hθ) 2
  have hvs2_le : ∫ θ in Theta, v_star_fn θ ^ 2 * pN θ ≤ 2 * K_V ^ 2 * S_N := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hvs2_ion (hprim_ion.const_mul (2 * K_V ^ 2)) hTheta fun θ hθ ↦ ?_
    rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (hp_nn θ)
    have h_sub := norm_policyValue_sub_le hF hXi hw hf γ C hγ₀ hγ₁ hC hc_meas hF_meas pi hθ
      hthetaStar
    let a := finiteActionValNorm (fun z u ↦ ℓ θ z u - ℓ thetaStar z u)
    have h_kv_bound : (1 - γ)⁻¹ * (a + γ * M_bd * dG θ) ≤ K_V * (a + dG θ) := by
      dsimp only [K_V, M_bd]; rw [mul_assoc (1 - γ)⁻¹]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h1γ.le); rw [mul_add]
      exact add_le_add (le_mul_of_one_le_left (finiteActionValNorm_nonneg _) (le_max_left _ _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (finiteTransKernelNorm_nonneg _))
    calc v_star_fn θ ^ 2
        ≤ ((1 - γ)⁻¹ * (a + γ * M_bd * dG θ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h_sub 2
      _ ≤ (K_V * (a + dG θ)) ^ 2 := pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr h1γ.le)
          (add_nonneg (finiteActionValNorm_nonneg _) (mul_nonneg (mul_nonneg hγ₀ hM_nn)
            (finiteTransKernelNorm_nonneg _)))) h_kv_bound 2
      _ ≤ K_V ^ 2 * (2 * (a ^ 2 + dG θ ^ 2)) := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (a - dG θ)])
            (sq_nonneg _)
      _ = 2 * K_V ^ 2 * primitiveSupDiffSq (X := X) (U := U) Xi c F f varpi thetaStar θ :=
          by rw [primitiveSupDiffSq_def]; ring
  have hB_le : ∫ θ in Theta, v_fn θ ^ 2 * pN θ ≤ 8 * K_V ^ 2 * S_N := by
    let c_V : ℝ := ‖fun z : X × H ↦ V_avg z - V_th thetaStar z‖
    have hcV_le : c_V ≤ ∫ θ in Theta, v_star_fn θ * pN θ := (pi_norm_le_iff_of_nonneg
      (setIntegral_nonneg hTheta fun θ _ ↦ mul_nonneg (norm_nonneg _) (hp_nn θ))).mpr fun z ↦ by
      rw [Real.norm_eq_abs]
      have h_c := integral_const_mul (V_th thetaStar z) pN (μ := volume.restrict Theta)
      rw [h_int1, mul_one] at h_c
      rw [show V_avg z - V_th thetaStar z = ∫ θ in Theta, (V_th θ z - V_th thetaStar z) * pN θ by
        rw [show (fun θ ↦ (V_th θ z - V_th thetaStar z) * pN θ) = fun θ ↦
            V_th θ z * pN θ - V_th thetaStar z * pN θ by ext θ; ring,
          integral_sub (hV_ion z) (hp_ion.const_mul (V_th thetaStar z)), h_c]]
      refine abs_integral_le_integral_abs.trans (setIntegral_mono_on (IntegrableOn.congr_fun
        ((hV_ion z).sub (hp_ion.const_mul (V_th thetaStar z)))
        (fun θ _ ↦ by simp only [Pi.sub_apply]; ring) hTheta).abs hvs1_ion hTheta fun θ _ ↦ ?_)
      have h_v := norm_le_pi_norm (fun w : X × H ↦ V_th θ w - V_th thetaStar w) z
      rw [Real.norm_eq_abs] at h_v; rw [abs_mul, abs_of_nonneg (hp_nn θ)]
      exact mul_le_mul_of_nonneg_right h_v (hp_nn θ)
    have hv_tri : ∀ θ ∈ Theta, v_fn θ ≤ v_star_fn θ + c_V := fun θ _ ↦ by
      dsimp only [v_fn, v_star_fn, c_V]
      rw [show (fun z : X × H ↦ V_th θ z - V_avg z) = (fun z : X × H ↦ V_th θ z - V_th thetaStar z)
        - (fun z : X × H ↦ V_avg z - V_th thetaStar z) by ext z; simp [Pi.sub_apply]]
      exact norm_sub_le _ _
    exact (integral_sq_le_four_mul_of_add hTheta hp_ion hp_nn h_int1 (norm_nonneg _) hv_nn
      hv_tri hcV_le hvs1_ion hvs2_ion hv2_ion).trans (by linarith)
  have h_cs_bound : ∫ θ in Theta, u_fn θ * v_fn θ * pN θ ≤ 4 * Real.sqrt 2 * K_V * S_N := by
    have hsq1 : Real.sqrt (∫ θ in Theta, u_fn θ ^ 2 * pN θ) ≤ 2 * Real.sqrt S_N :=
      (Real.sqrt_le_sqrt hA_le).trans_eq (by rw [show (4 : ℝ) * S_N = 2 ^ 2 * S_N by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)])
    have hsq2 : Real.sqrt (∫ θ in Theta, v_fn θ ^ 2 * pN θ) ≤
        2 * Real.sqrt 2 * K_V * Real.sqrt S_N := (Real.sqrt_le_sqrt hB_le).trans_eq (by
      rw [show 8 * K_V ^ 2 * S_N = (2 * K_V) ^ 2 * (2 * S_N) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num)]; ring)
    calc ∫ θ in Theta, u_fn θ * v_fn θ * pN θ
        ≤ Real.sqrt (∫ θ in Theta, u_fn θ ^ 2 * pN θ) *
            Real.sqrt (∫ θ in Theta, v_fn θ ^ 2 * pN θ) := integral_mul_le_sqrt_mul_sqrt hTheta
          (fun θ _ ↦ hp_nn θ) (fun θ _ ↦ hu_nn θ) (fun θ _ ↦ hv_nn θ) huv_ion hu2_ion hv2_ion
      _ ≤ (2 * Real.sqrt S_N) * (2 * Real.sqrt 2 * K_V * Real.sqrt S_N) :=
          mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (by positivity)
      _ = 4 * Real.sqrt 2 * K_V * S_N := by
          rw [show (2 * Real.sqrt S_N) * (2 * Real.sqrt 2 * K_V * Real.sqrt S_N) =
            4 * Real.sqrt 2 * K_V * (Real.sqrt S_N * Real.sqrt S_N) by ring,
            Real.mul_self_sqrt hS_nn]
  have hD_norm : ‖D_N‖ ≤ γ * ‖D_N‖ + γ * (4 * Real.sqrt 2 * K_V * S_N) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun z ↦ by
      rw [Real.norm_eq_abs]; exact (hD_pt z).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left h_cs_bound hγ₀))
  exact (show ‖D_N‖ ≤ (γ * (4 * Real.sqrt 2 * K_V) * S_N) / (1 - γ) from
    (le_div_iff₀' h1γ).mpr (by linarith)).trans_eq (by dsimp only [C_avg]; ring)

/-- **Fixed-policy posterior average proximity**: in the finite state-action setting,
$\|\overline{V}_N^{\pi^*} - \mathbb{E}_{\theta \sim \mathsf{p}_N}[V_\theta^{\pi^*}]\|_\infty
= O_{\mathbb{P}^*}(N^{-1})$. -/
theorem finite_fixed_policy_posterior_average [Fintype X] [Fintype H] [DecidableEq H] [Finite U]
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))} (hTheta_compact : IsCompact Theta)
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX)) (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hXi : MeasurableSet Xi) {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f) (hf_joint : ∀ h, Measurable (Function.uncurry (f h)))
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi) (nu : H → ℝ)
    (hnu : IsStationaryDist varpi nu) {p : EuclideanSpace ℝ (Fin dTheta) → ℝ}
    (hp : IsPriorDensity Theta p) {thetaStar : EuclideanSpace ℝ (Fin dTheta)}
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ)) (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    {VStar : BoundedContextFun X H} (piStar : X → H → U) (eta₁ : H)
    (hbvm : BvMAssumptions (dX := dX) (dU := dU) (dXi := dXi) (dTheta := dTheta)
      (X := X) (U := U) Xi Theta c F hF q f hw γ VStar piStar thetaStar)
    (hpos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.ball thetaStar hbvm.eps, 0 < f h θ ξ)
    {thetaHat : ℕ → (ℕ → EuclideanSpace ℝ (Fin dXi) × H) → EuclideanSpace ℝ (Fin dTheta)}
    (hcbvm : ContextualWeightedBvMAssumptions Xi Theta hq f hw nu p eta₁ thetaHat thetaStar) :
    let _ : MeasurableSpace H := ⊤
    IsStochasticBigO atTop (trueProcessLaw Xi q hw eta₁)
      (fun (N : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H) (z : X × H) ↦
        finiteFixedPolicyAvgValue Xi Theta c F hF hXi hTheta_compact.measurableSet f hf
          hf_joint varpi hw p hp hF_meas (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N
          γ hγ₀ hγ₁ piStar z -
        ∫ θ in Theta, (@dite _ (θ ∈ Theta) (Classical.propDecidable _)
          (fun hθ ↦ (policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas
            piStar hθ (fun _ _ ↦ measurable_of_finite_domain (Set.toFinite X) _)).1
            (DiscreteSpace.mk z)) (fun _ ↦ 0)) *
          postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ)
      (fun N ↦ (N : ℝ)⁻¹) := by
  let _ := Fintype.ofFinite U; let _ : MeasurableSpace H := ⊤
  have _ := isProbabilityMeasure_trueProcessLaw_aux Xi hq hw eta₁
  have h_conc := (isStochasticBigO_iff_measureReal atTop _ _ _).mp
    (finite_primitive_concentration hTheta_compact c F hF hXi hq hf hf_joint hw nu hnu
      hp γ C hC hc_meas hF_meas eta₁ hbvm hpos hcbvm).1
  have hthetaStar_Theta : thetaStar ∈ Theta := hbvm.ball_subset (Metric.mem_ball_self hbvm.eps_pos)
  refine (isStochasticBigO_iff_measureReal atTop _ _ _).mpr ⟨fun N ↦ measurable_pi_iff.mpr fun z ↦
    (measurable_finiteFixedPolicyAvgValue hF hXi hTheta_compact.measurableSet hf hf_joint hw hp
      hc_meas hF_meas N γ hγ₀ hγ₁ piStar z).sub (measurable_integral_mul_postDensityN Theta
      hf_joint varpi hp.1 (measurable_finitePolicyVal hTheta_compact.measurableSet hF hXi hw hf
        hf_joint γ C hγ₀ hγ₁ hC hc_meas hF_meas piStar z) N), fun ε hε ↦ ?_⟩
  obtain ⟨M₁, _, hM₁_ev⟩ := h_conc.2 (ε / 2) (half_pos hε)
  have hGood_compl := (tendsto_measureReal_not_goodPostDensityN hXi hq hf hf_joint hw hnu hp hbvm
    hpos hcbvm).eventually (gt_mem_nhds (half_pos hε))
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  let K_V : ℝ := (1 - γ)⁻¹ * max 1 (γ * (max C 0 / (1 - γ)))
  let C_avg : ℝ := (γ / (1 - γ)) * (4 * Real.sqrt 2 * K_V); let M : ℝ := max 1 (C_avg * M₁)
  refine ⟨M, by positivity, ?_⟩; filter_upwards [hM₁_ev, hGood_compl] with N hM₁_N hG_N
  let pN (ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H) :=
    postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N
  let diff_fn : (ℕ → EuclideanSpace ℝ (Fin dXi) × H) → (X × H) → ℝ := fun ω z ↦
    finiteFixedPolicyAvgValue Xi Theta c F hF hXi hTheta_compact.measurableSet f hf hf_joint
      varpi hw p hp hF_meas (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N γ hγ₀ hγ₁ piStar z -
    ∫ θ in Theta, finitePolicyVal hF hXi hw hf γ C hγ₀ hγ₁ hC hc_meas hF_meas piStar θ z * pN ω θ
  have h_sub : {ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H | M * |(N : ℝ)⁻¹| < ‖diff_fn ω‖} ⊆
      {ω | ¬ (1 ≤ N ∧ ∫ θ in Theta, pN ω θ = 1)} ∪ {ω | M₁ * |(N : ℝ)⁻¹| < ‖∫ θ in Theta,
        primitiveSupDiffSq (X := X) (U := U) Xi c F f varpi thetaStar θ * pN ω θ‖} := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hnot
    rcases hnot with ⟨⟨_, h_int1⟩, hSN_le⟩
    have hbd := norm_finiteFixedPolicyAvgValue_sub_postMean_le hXi hTheta_compact.measurableSet
      hF hf hf_joint hw hp (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N γ C hγ₀ hγ₁ hC hc_meas
      hF_meas piStar hthetaStar_Theta h_int1
    rw [Real.norm_of_nonneg (setIntegral_nonneg hTheta_compact.measurableSet fun θ _ ↦ by
      rw [primitiveSupDiffSq_def]; exact mul_nonneg (by positivity)
        (postDensityN_nonneg Theta f varpi p _ _ N θ hf.2.1 hw.1 hp.2.1))] at hSN_le
    have hC_nn : 0 ≤ C_avg := by dsimp only [C_avg, K_V]; positivity
    have h_le : ‖diff_fn ω‖ ≤ M * |(N : ℝ)⁻¹| := (hbd.trans (mul_le_mul_of_nonneg_left hSN_le
      hC_nn)).trans_eq (by ring) |>.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (abs_nonneg _))
    simp only [Set.mem_ofPred_eq] at hω; linarith
  exact (measureReal_mono h_sub (measure_ne_top _ _)).trans
    ((measureReal_union_le (μ := trueProcessLaw Xi q hw eta₁) _ _).trans (by linarith))

/-! ### 3. Asymptotic Expansion -/

private lemma finitePostQ_sub_optQ_le [Fintype X] [Fintype H] [Fintype U]
    (hTheta : MeasurableSet Theta) (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hXi : MeasurableSet Xi) {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    (hf : IsParamDensityFamily Xi Theta f) (hf_joint : ∀ h, Measurable (Function.uncurry (f h)))
    (hw : IsMarkovTransition varpi) (hp : IsPriorDensity Theta p)
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)} (hthetaStar : thetaStar ∈ Theta)
    (hcs : ∀ h, ∀ ξ ∈ Xi, f h thetaStar ξ = q h ξ) (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ)) (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (hU : U.Nonempty) (piStar : X → H → U)
    (hpiStar : ∀ x h, bellmanActionVal (Xi := Xi) c F hF varpi q γ (optValFin hF hXi hw hq
        γ C hγ₀ hγ₁ hC hc_meas hF_meas hU) x h (piStar x h) = ⨅ u : U, bellmanActionVal (Xi := Xi)
        c F hF varpi q γ (optValFin hF hXi hw hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU) x h u)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ) (z : X × H) (u : U) :
    let VStar := optValFin hF hXi hw hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU
    let V_bar := finiteFixedPolicyAvgValue Xi Theta c F hF hXi hTheta f hf hf_joint varpi hw
      p hp hF_meas xi eta N γ hγ₀ hγ₁ piStar
    let K_V : ℝ := (1 - γ)⁻¹ * max 1 (γ * (max C 0 / (1 - γ)))
    let dN : ℝ := finiteActionValNorm (fun z' u' ↦
        finitePostExpectedCost (X := X) (U := U) Xi Theta c f varpi p xi eta N z' u' -
        finiteStageExpectedCost (X := X) (U := U) Xi c f thetaStar z' u') +
      finiteTransKernelNorm (fun z'' z' u' ↦
        finitePostTransKernel (X := X) (U := U) Xi Theta F f varpi p xi eta N z'' z' u' -
        finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z'' z' u')
    |(finitePostExpectedCost (X := X) (U := U) Xi Theta c f varpi p xi eta N z u +
        γ * ∑ z' : X × H, finitePostTransKernel (X := X) (U := U) Xi Theta F f varpi p
          xi eta N z' z u * V_bar z') -
      (finiteStageExpectedCost (X := X) (U := U) Xi c f thetaStar z u + γ * ∑ z' : X × H,
        finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u *
          VStar.1 (DiscreteSpace.mk z'))| ≤ K_V * dN := by
  intro VStar V_bar K_V dN
  let ℓN := finitePostExpectedCost (X := X) (U := U) Xi Theta c f varpi p xi eta N
  let ℓS := finiteStageExpectedCost (X := X) (U := U) Xi c f thetaStar
  let GN := finitePostTransKernel (X := X) (U := U) Xi Theta F f varpi p xi eta N
  let GS := finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁; let M_bd : ℝ := max C 0 / (1 - γ)
  have hVStar_pol : VStar = policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas
      piStar hthetaStar (fun _ _ ↦ measurable_of_finite_domain (Set.toFinite X) _) :=
    optValue_eq_policyValue_at_thetaStar c F hF hXi varpi hw hq hf γ C hγ₀ hγ₁ hC
      hc_meas hF_meas hU _ hthetaStar hcs piStar hpiStar _
  have hVStar_bdd : ∀ z' : X × H, |VStar.1 (DiscreteSpace.mk z')| ≤ M_bd := fun z' ↦ by
    rw [hVStar_pol]; exact (BoundedContinuousFunction.norm_coe_le_norm _ _).trans
      (norm_policyValue_le c F hF hXi varpi hw hf γ C hγ₀ hγ₁ hC hc_meas hF_meas piStar
        hthetaStar _)
  have hVbar_fp : ∀ z' : X × H, V_bar z' = ℓN z' (piStar z'.1 z'.2) +
      γ * ∑ z'' : X × H, GN z'' z' (piStar z'.1 z'.2) * V_bar z'' := fun z' ↦
    (congrArg (fun W ↦ W z') (finiteFixedPolicyAvgOp_fixedPoint Xi Theta c F hF hXi hTheta f hf
      hf_joint varpi hw p hp hF_meas xi eta N γ hγ₀ hγ₁ piStar)).symm.trans
      (finiteFixedPolicyAvgOp_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  have hVStar_fp : ∀ z' : X × H, VStar.1 (DiscreteSpace.mk z') = ℓS z' (piStar z'.1 z'.2) + γ *
      ∑ z'' : X × H, GS z'' z' (piStar z'.1 z'.2) * VStar.1 (DiscreteSpace.mk z'') := fun z' ↦ by
    have hfp := congrArg (fun W : BoundedContextFun X H ↦ W.1 (DiscreteSpace.mk z'))
      (policyBellmanOp_policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas
        piStar hthetaStar (fun _ _ ↦ measurable_of_finite_domain (Set.toFinite X) _))
    rw [← hVStar_pol, policyBellmanOp_apply,
      bellmanActionVal_eq_finite hXi c F hF varpi hf γ C hC hc_meas hF_meas hthetaStar] at hfp
    exact hfp.symm
  have ha_nn := finiteActionValNorm_nonneg (fun z' u' ↦ ℓN z' u' - ℓS z' u')
  have hb_nn := finiteTransKernelNorm_nonneg (fun z'' z' u' ↦ GN z'' z' u' - GS z'' z' u')
  have h_diff_le : ∀ z' u', |(ℓN z' u' + γ * ∑ z'' : X × H, GN z'' z' u' * V_bar z'') -
        (ℓS z' u' + γ * ∑ z'' : X × H, GS z'' z' u' * VStar.1 (DiscreteSpace.mk z''))| ≤
        (1 - γ) * K_V * dN + γ * ‖V_bar - fun w ↦ VStar.1 (DiscreteSpace.mk w)‖ := fun z' u' ↦ by
    have h1 := bellman_action_diff_le ℓN ℓS GN GS V_bar (fun w ↦ VStar.1 (DiscreteSpace.mk w)) hγ₀
      (fun z'' z₁ u₁ ↦ finitePostTransKernel_nonneg hTheta hf hw hp xi eta N z'' z₁ u₁)
      (fun z₁ u₁ ↦ by rw [sum_finitePostTransKernel_eq_integral hXi hTheta hF hF_meas hf hf_joint
        hw hp xi eta N z₁ u₁]; exact integral_postDensityN_le_one Theta f varpi p xi eta N)
      hVStar_bdd z' u'
    have h_mul_kv : (1 - γ) * K_V = max 1 (γ * M_bd) := by
      dsimp only [K_V, M_bd]; rw [← mul_assoc, mul_inv_cancel₀ h1γ.ne', one_mul]
    have h_lin : finiteActionValNorm (fun z' u' ↦ ℓN z' u' - ℓS z' u') + γ * M_bd *
        finiteTransKernelNorm (fun z'' z' u' ↦ GN z'' z' u' - GS z'' z' u') ≤
        (1 - γ) * K_V * dN := by
      rw [h_mul_kv]; dsimp only [dN]
      nlinarith [le_max_left 1 (γ * M_bd), le_max_right 1 (γ * M_bd), ha_nn, hb_nn]
    exact h1.trans (add_le_add h_lin le_rfl)
  have hVbar_norm : ‖V_bar - fun w ↦ VStar.1 (DiscreteSpace.mk w)‖ ≤ K_V * dN := by
    have hnorm : ‖V_bar - fun w ↦ VStar.1 (DiscreteSpace.mk w)‖ ≤ (1 - γ) * K_V * dN +
        γ * ‖V_bar - fun w ↦ VStar.1 (DiscreteSpace.mk w)‖ := (pi_norm_le_iff_of_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg h1γ.le (mul_nonneg (inv_nonneg.mpr h1γ.le)
        (zero_le_one.trans (le_max_left _ _)))) (add_nonneg ha_nn hb_nn)) (mul_nonneg hγ₀
      (norm_nonneg _)))).mpr fun z' ↦ by
        rw [Pi.sub_apply, Real.norm_eq_abs, hVbar_fp z', hVStar_fp z']
        exact h_diff_le z' (piStar z'.1 z'.2)
    exact le_of_mul_le_mul_left (by linarith) h1γ
  exact (h_diff_le z u).trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hVbar_norm hγ₀)).trans_eq (by ring))

private lemma exists_bayesOptValue_eq_finiteFixedPolicyAvgValue_threshold
    [Fintype X] [Fintype H] [DecidableEq H] [Fintype U]
    (hTheta : MeasurableSet Theta) (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hXi : MeasurableSet Xi) {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    (hf : IsParamDensityFamily Xi Theta f) (hf_joint : ∀ h, Measurable (Function.uncurry (f h)))
    (hw : IsMarkovTransition varpi) (hp : IsPriorDensity Theta p)
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)} (hcs : ∀ h, ∀ ξ ∈ Xi, f h thetaStar ξ = q h ξ)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC₀ : 0 ≤ C)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ)) (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (hU : U.Nonempty) (piStar : X → H → U)
    (hpiStar : ∀ x h, bellmanActionVal (Xi := Xi) c F hF varpi q γ (optValFin hF hXi hw hq
        γ C hγ₀ hγ₁ hC hc_meas hF_meas hU) x h (piStar x h) = ⨅ u : U, bellmanActionVal (Xi := Xi)
        c F hF varpi q γ (optValFin hF hXi hw hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU) x h u)
    (hbvm : BvMAssumptions (dX := dX) (dU := dU) (dXi := dXi) (dTheta := dTheta)
      (X := X) (U := U) Xi Theta c F hF q f hw γ
      (optValFin hF hXi hw hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU) piStar thetaStar) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ),
      finiteActionValNorm (fun z u ↦
        finitePostExpectedCost (X := X) (U := U) Xi Theta c f varpi p xi eta N z u -
        finiteStageExpectedCost (X := X) (U := U) Xi c f thetaStar z u) +
      finiteTransKernelNorm (fun z' z u ↦
        finitePostTransKernel (X := X) (U := U) Xi Theta F f varpi p xi eta N z' z u -
        finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u) < δ₀ →
      ∀ z : X × H, (bayesOptValFin hF hXi hTheta hf hf_joint hw hp xi eta N
          γ C hγ₀ hγ₁ hC₀ hC hc_meas hF_meas hU).1 (DiscreteSpace.mk z) =
        finiteFixedPolicyAvgValue Xi Theta c F hF hXi hTheta f hf hf_joint varpi hw p hp
          hF_meas xi eta N γ hγ₀ hγ₁ piStar z := by
  classical
  have _ := hU.to_subtype
  have hthetaStar_Theta : thetaStar ∈ Theta := hbvm.ball_subset (Metric.mem_ball_self hbvm.eps_pos)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  let VStar := optValFin hF hXi hw hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU
  let K_V : ℝ := (1 - γ)⁻¹ * max 1 (γ * (max C 0 / (1 - γ)))
  let QStar : X × H → U → ℝ := fun z u ↦ finiteStageExpectedCost (X := X) (U := U) Xi c f
    thetaStar z u + γ * ∑ z' : X × H, finiteTransKernel (X := X) (U := U) Xi F f varpi
    thetaStar z' z u * VStar.1 (DiscreteSpace.mk z')
  have hQStar_eq : ∀ z : X × H, ∀ u : U,
      QStar z u = bellmanActionVal (Xi := Xi) c F hF varpi q γ VStar z.1 z.2 u := fun z u ↦ by
    rw [show bellmanActionVal (Xi := Xi) c F hF varpi q γ VStar z.1 z.2 u = bellmanActionVal
        (Xi := Xi) c F hF varpi (fun h' ξ ↦ f h' thetaStar ξ) γ VStar z.1 z.2 u by
      simp only [bellmanActionVal_def]; exact setIntegral_congr_fun hXi fun ξ hξ ↦ by
        rw [hcs z.2 ξ hξ], bellmanActionVal_eq_finite hXi c F hF varpi hf γ C hC hc_meas hF_meas
        hthetaStar_Theta]
  let liftV : (X × H → ℝ) → BoundedContextFun X H := fun V_bar ↦ mkBoundedContext V_bar
    (C := ‖V_bar‖) (fun xh ↦ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm V_bar xh)
    (fun _ ↦ measurable_of_finite_domain (Set.toFinite X) _)
  have h_fixed_of_opt : ∀ (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ),
      let V_bar := finiteFixedPolicyAvgValue Xi Theta c F hF hXi hTheta f hf hf_joint varpi hw
        p hp hF_meas xi eta N γ hγ₀ hγ₁ piStar
      let ℓN := finitePostExpectedCost (X := X) (U := U) Xi Theta c f varpi p xi eta N
      let GN := finitePostTransKernel (X := X) (U := U) Xi Theta F f varpi p xi eta N
      (∀ z : X × H, ∀ u : U, ℓN z (piStar z.1 z.2) + γ * ∑ z' : X × H, GN z' z (piStar z.1 z.2) *
        V_bar z' ≤ ℓN z u + γ * ∑ z' : X × H, GN z' z u * V_bar z') →
      ∀ z : X × H, (bayesOptValFin hF hXi hTheta hf hf_joint hw hp xi eta N
          γ C hγ₀ hγ₁ hC₀ hC hc_meas hF_meas hU).1 (DiscreteSpace.mk z) = V_bar z := by
    intro xi eta N V_bar ℓN GN h_min z; let W_bar := liftV V_bar
    let hbm := isBayesBellmanMeasurable_of_finite
      (Set.toFinite X) Xi Theta c F hF f varpi p xi eta N γ
    have hW_fp : bayesBellmanOp (X := X) (U := U) (Xi := Xi) c F hF f hf varpi hw p hp
        xi eta N γ C hγ₀ hC₀ hC hU hbm W_bar = W_bar := by
      ext d; rw [bayesBellmanOp_apply]
      have hbb : ∀ u : U, bayesBellmanActionVal (Xi := Xi) c F hF Theta f varpi p xi eta N γ
          W_bar d.as.1 d.as.2 u = ℓN d.as u + γ * ∑ z' : X × H, GN z' d.as u * V_bar z' :=
        fun u ↦ bayesBellmanActionVal_eq_finite hXi hTheta c F hF hf hf_joint hw hp _ _ N γ C hC
          hc_meas hF_meas W_bar d.as u
      rw [show ⨅ u : U, bayesBellmanActionVal (Xi := Xi) c F hF Theta f varpi p xi eta N γ W_bar
          d.as.1 d.as.2 u = bayesBellmanActionVal (Xi := Xi) c F hF Theta f varpi p xi eta N γ
          W_bar d.as.1 d.as.2 (piStar d.as.1 d.as.2) from le_antisymm (ciInf_le
        (Finite.bddBelow_range _) _) (le_ciInf fun u ↦ by rw [hbb, hbb]; exact h_min d.as u), hbb]
      have hfp := congrArg (fun W ↦ W d.as) (finiteFixedPolicyAvgOp_fixedPoint Xi Theta c F hF hXi
        hTheta f hf hf_joint varpi hw p hp hF_meas xi eta N γ hγ₀ hγ₁ piStar)
      rw [finiteFixedPolicyAvgOp_apply] at hfp; exact hfp
    have hcontr := contractingWith_bayesBellmanOp c F hF hXi hTheta f hf varpi hw p hp
      xi eta N γ C hγ₀ hγ₁ hC₀ hC hc_meas hF_meas hf_joint hU hbm
    have h_eq := (hcontr.fixedPoint_unique (bayesBellmanOp_bayesOptValue c F hF hXi hTheta f hf
      varpi hw p hp xi eta N γ C hγ₀ hγ₁ hC₀ hC hc_meas hF_meas hf_joint hU hbm)).trans
      (hcontr.fixedPoint_unique hW_fp).symm
    dsimp only [bayesOptValFin]; rw [h_eq]; rfl
  let A_alt : Finset ((X × H) × U) :=
    Finset.univ.filter fun p : (X × H) × U ↦ p.2 ≠ piStar p.1.1 p.1.2
  by_cases hA : A_alt.Nonempty
  · let Δ : ℝ := A_alt.inf' hA fun q_zu ↦
      QStar q_zu.1 q_zu.2 - QStar q_zu.1 (piStar q_zu.1.1 q_zu.1.2)
    have hΔ_pos : 0 < Δ := by
      obtain ⟨p₀, hp₀_mem, hp₀_eq⟩ := Finset.exists_mem_eq_inf' hA
        fun q_zu ↦ QStar q_zu.1 q_zu.2 - QStar q_zu.1 (piStar q_zu.1.1 q_zu.1.2)
      dsimp only [Δ]; rw [hp₀_eq]
      have h_le : QStar p₀.1 (piStar p₀.1.1 p₀.1.2) ≤ QStar p₀.1 p₀.2 := by
        rw [hQStar_eq p₀.1 (piStar p₀.1.1 p₀.1.2), hQStar_eq p₀.1 p₀.2, hpiStar p₀.1.1 p₀.1.2]
        exact ciInf_le (Finite.bddBelow_range _) p₀.2
      by_contra hnot; push Not at hnot
      let pi' : X → H → U := fun x h ↦ if (x, h) = p₀.1 then p₀.2 else piStar x h
      have hpi'_opt : ∀ x h, bellmanActionVal (Xi := Xi) c F hF varpi q γ VStar x h (pi' x h) =
          ⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ VStar x h u := fun x h ↦ by
        dsimp only [pi']; split_ifs with heq
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
          rw [← hQStar_eq _ p₀.2, show QStar p₀.1 p₀.2 = QStar p₀.1 (piStar p₀.1.1 p₀.1.2) by
            linarith, hQStar_eq _ (piStar _ _), hpiStar]
        · exact hpiStar x h
      have h_at := congrArg (fun π ↦ π p₀.1.1 p₀.1.2) (hbvm.unique_opt_policy pi' hpi'_opt)
      dsimp only [pi'] at h_at; simp only [Prod.mk.eta, ↓reduceIte] at h_at
      exact (Finset.mem_filter.mp hp₀_mem).2 h_at
    refine ⟨Δ / (3 * K_V), by positivity, fun xi eta N hdN z ↦
      h_fixed_of_opt xi eta N (fun z' u ↦ ?_) z⟩
    by_cases hu : u = piStar z'.1 z'.2
    · rw [hu]
    · have hgap : Δ ≤ QStar z' u - QStar z' (piStar z'.1 z'.2) := Finset.inf'_le (f := fun
        q_zu : (X × H) × U ↦ QStar q_zu.1 q_zu.2 - QStar q_zu.1 (piStar q_zu.1.1 q_zu.1.2))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (z', u), hu⟩)
      let hPQ (u' : U) := finitePostQ_sub_optQ_le hTheta hF hXi hq hf hf_joint hw hp
        hthetaStar_Theta hcs γ C hγ₀ hγ₁ hC hc_meas hF_meas hU piStar hpiStar xi eta N z' u'
      have hq1 := (abs_le.mp (hPQ u)).1; have hq2 := (abs_le.mp (hPQ (piStar z'.1 z'.2))).2
      have h_small := (mul_lt_mul_of_pos_left hdN (show 0 < K_V by positivity)).trans_eq
        (show K_V * (Δ / (3 * K_V)) = Δ / 3 by field_simp [show K_V ≠ 0 by positivity])
      linarith
  · refine ⟨1, one_pos, fun xi eta N _ z ↦ h_fixed_of_opt xi eta N (fun z' u ↦ ?_) z⟩
    rw [show u = piStar z'.1 z'.2 from by
      by_contra hne; exact hA ⟨(z', u), Finset.mem_filter.mpr ⟨Finset.mem_univ (z', u), hne⟩⟩]

/-- Uniform $O_{\mathbb{P}^*}(N^{-1})$ expansion of the Bayesian optimal value function
around the posterior mean of the fixed-policy value function in the finite state-action setting. -/
theorem bayesOptValue_sub_postMean_policyValue_isStochasticBigO
    [Fintype X] [Fintype H] [DecidableEq H] [Finite U]
    (hTheta_compact : IsCompact Theta)
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX)) (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hXi : MeasurableSet Xi) {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f) (hf_joint : ∀ h, Measurable (Function.uncurry (f h)))
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi) (nu : H → ℝ)
    (hnu : IsStationaryDist varpi nu) {p : EuclideanSpace ℝ (Fin dTheta) → ℝ}
    (hp : IsPriorDensity Theta p) {thetaStar : EuclideanSpace ℝ (Fin dTheta)}
    (hcs : ∀ h, ∀ ξ ∈ Xi, f h thetaStar ξ = q h ξ) (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC₀ : 0 ≤ C) (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ)) (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (hU : U.Nonempty) (piStar : X → H → U)
    (hpiStar : ∀ x h, bellmanActionVal (Xi := Xi) c F hF varpi q γ (optValue c F hF hXi varpi hw
        q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU (measurable_bellmanInf_of_finite (Set.toFinite X) Xi
          c F hF varpi q γ)) x h (piStar x h) = ⨅ u : U, bellmanActionVal (Xi := Xi) c F hF
        varpi q γ (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU
          (measurable_bellmanInf_of_finite (Set.toFinite X) Xi c F hF varpi q γ)) x h u)
    (eta₁ : H)
    (hbvm : BvMAssumptions (dX := dX) (dU := dU) (dXi := dXi) (dTheta := dTheta)
      (X := X) (U := U) Xi Theta c F hF q f hw γ
      (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU
        (measurable_bellmanInf_of_finite (Set.toFinite X) Xi c F hF varpi q γ)) piStar thetaStar)
    (hpos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.ball thetaStar hbvm.eps, 0 < f h θ ξ)
    {thetaHat : ℕ → (ℕ → EuclideanSpace ℝ (Fin dXi) × H) → EuclideanSpace ℝ (Fin dTheta)}
    (hcbvm : ContextualWeightedBvMAssumptions Xi Theta hq f hw nu p eta₁ thetaHat thetaStar) :
    let _ : MeasurableSpace H := ⊤
    IsStochasticBigO atTop (trueProcessLaw Xi q hw eta₁)
      (fun (N : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H) (z : X × H) ↦
        (bayesOptValue (X := X) (U := U) (Xi := Xi) (Theta := Theta) c F hF hXi
          hTheta_compact.measurableSet f hf varpi hw p hp (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N
          γ C hγ₀ hγ₁ hC₀ hC hc_meas hF_meas hf_joint hU (isBayesBellmanMeasurable_of_finite
            (Set.toFinite X) Xi Theta c F hF f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N γ)).1
            (DiscreteSpace.mk z) -
          ∫ θ in Theta, (@dite _ (θ ∈ Theta) (Classical.propDecidable _)
            (fun hθ ↦ (policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas
              piStar hθ (fun _ _ ↦ measurable_of_finite_domain (Set.toFinite X) _)).1
              (DiscreteSpace.mk z)) (fun _ ↦ 0)) *
            postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ)
      (fun N ↦ (N : ℝ)⁻¹) := by
  let _ := Fintype.ofFinite U; let _ : MeasurableSpace H := ⊤
  have _ := isProbabilityMeasure_trueProcessLaw_aux Xi hq hw eta₁
  refine (isStochasticBigO_iff_measureReal atTop _ _ _).mpr ⟨fun N ↦ measurable_pi_iff.mpr fun z ↦
    (measurable_bayesOptValue_finite hF hXi hTheta_compact.measurableSet hf hf_joint hw hp N γ C
      hγ₀ hγ₁ hC₀ hC hc_meas hF_meas hU z).sub (measurable_integral_mul_postDensityN Theta hf_joint
      varpi hp.1 (measurable_finitePolicyVal hTheta_compact.measurableSet hF hXi hw hf hf_joint γ C
        hγ₀ hγ₁ hC hc_meas hF_meas piStar z) N), fun ε hε ↦ ?_⟩
  have h_avg := (isStochasticBigO_iff_measureReal atTop _ _ _).mp
    (finite_fixed_policy_posterior_average hTheta_compact c F hF hXi hq hf hf_joint hw
      nu hnu hp γ C hγ₀ hγ₁ hC hc_meas hF_meas piStar eta₁ hbvm hpos hcbvm)
  have h_conc := (isStochasticBigO_iff_measureReal atTop _ _ _).mp
    (finite_primitive_concentration hTheta_compact c F hF hXi hq hf hf_joint hw nu hnu
      hp γ C hC hc_meas hF_meas eta₁ hbvm hpos hcbvm).2
  obtain ⟨M, hM_pos, hM_ev⟩ := h_avg.2 (ε / 2) (half_pos hε)
  obtain ⟨Md, _, hMd_ev⟩ := h_conc.2 (ε / 2) (half_pos hε)
  obtain ⟨δ₀, hδ₀, h_eq_of_lt⟩ := exists_bayesOptValue_eq_finiteFixedPolicyAvgValue_threshold
    hTheta_compact.measurableSet hF hXi hq hf hf_joint hw hp hcs γ C hγ₀ hγ₁ hC₀ hC hc_meas
    hF_meas hU piStar hpiStar hbvm
  have h_sqrt_inv : Tendsto (fun N : ℕ ↦ Md * (Real.sqrt N)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  refine ⟨M, hM_pos, ?_⟩
  filter_upwards [hM_ev, hMd_ev, h_sqrt_inv.eventually (gt_mem_nhds hδ₀)] with N hM_N hMd_N h_small
  let pN (ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H) :=
    postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N
  let V_th := finitePolicyVal hF hXi hw hf γ C hγ₀ hγ₁ hC hc_meas hF_meas piStar
  let dN_fn : (ℕ → EuclideanSpace ℝ (Fin dXi) × H) → ℝ := fun ω ↦
    finiteActionValNorm (fun z u ↦ finitePostExpectedCost (X := X) (U := U) Xi Theta c f varpi p
      (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N z u -
      finiteStageExpectedCost (X := X) (U := U) Xi c f thetaStar z u) +
    finiteTransKernelNorm (fun z' z u ↦ finitePostTransKernel (X := X) (U := U) Xi Theta F f varpi
      p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N z' z u -
      finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u)
  let bdiff : (ℕ → EuclideanSpace ℝ (Fin dXi) × H) → (X × H) → ℝ := fun ω z ↦
    (bayesOptValFin hF hXi hTheta_compact.measurableSet hf hf_joint hw hp (fun i ↦ (ω i).1)
      (fun i ↦ (ω i).2) N γ C hγ₀ hγ₁ hC₀ hC hc_meas hF_meas hU).1 (DiscreteSpace.mk z) -
    ∫ θ in Theta, V_th θ z * pN ω θ
  let fdiff : (ℕ → EuclideanSpace ℝ (Fin dXi) × H) → (X × H) → ℝ := fun ω z ↦
    finiteFixedPolicyAvgValue Xi Theta c F hF hXi hTheta_compact.measurableSet f hf hf_joint
      varpi hw p hp hF_meas (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N γ hγ₀ hγ₁ piStar z -
    ∫ θ in Theta, V_th θ z * pN ω θ
  change (trueProcessLaw Xi q hw eta₁).real {ω | M * |(N : ℝ)⁻¹| < ‖fdiff ω‖} ≤ ε / 2 at hM_N
  change (trueProcessLaw Xi q hw eta₁).real {ω | Md * |(Real.sqrt N)⁻¹| < ‖dN_fn ω‖} ≤
    ε / 2 at hMd_N
  have h_sub : {ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H | M * |(N : ℝ)⁻¹| < ‖bdiff ω‖} ⊆
      {ω | M * |(N : ℝ)⁻¹| < ‖fdiff ω‖} ∪ {ω | Md * |(Real.sqrt N)⁻¹| < ‖dN_fn ω‖} := by
    intro ω hω; by_cases hlt : dN_fn ω < δ₀
    · left; simpa only [Set.mem_ofPred_eq, show bdiff ω = fdiff ω from funext fun z ↦ by
        dsimp only [bdiff, fdiff]; rw [h_eq_of_lt _ _ N hlt z]] using hω
    · right; simp only [Set.mem_ofPred_eq, not_lt] at hlt ⊢
      rw [Real.norm_of_nonneg (add_nonneg (finiteActionValNorm_nonneg _)
        (finiteTransKernelNorm_nonneg _)), abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg N))]
      exact h_small.trans_le hlt
  exact (measureReal_mono h_sub (measure_ne_top _ _)).trans
    ((measureReal_union_le (μ := trueProcessLaw Xi q hw eta₁) _ _).trans (by linarith))

private lemma tendsto_measureReal_sqrt_mul_le_zero_of_isStochasticBigO
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsFiniteMeasure P]
    {R : ℕ → Ω → ι → ℝ} (hO_P : IsStochasticBigO atTop P R (fun N ↦ (N : ℝ)⁻¹)) (z₀ : ι) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun N : ℕ ↦ P.real {ω | δ ≤ |Real.sqrt N * R N ω z₀|})
      atTop (𝓝 0) := by
  intro δ hδ; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, _, hM_ev⟩ :=
    ((isStochasticBigO_iff_measureReal atTop P R _).mp hO_P).2 (ε / 2) (half_pos hε)
  have h_inv : Tendsto (fun N : ℕ ↦ M / Real.sqrt N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((hM_ev.and (eventually_ge_atTop 1)).and (h_inv.eventually (gt_mem_nhds hδ)))
  refine ⟨N₀, fun N hN ↦ ?_⟩; rcases hN₀ N hN with ⟨⟨hM_N, hN1⟩, hlt_δ⟩
  have h_sub : {ω | δ ≤ |Real.sqrt N * R N ω z₀|} ⊆ {ω | M * |(N : ℝ)⁻¹| < ‖R N ω‖} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
    have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast hN1)
    rw [abs_mul, abs_of_nonneg hsqrt_pos.le] at hω
    have h_r_ge : δ / Real.sqrt N ≤ |R N ω z₀| := (div_le_iff₀' hsqrt_pos).mpr hω
    rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)), show (N : ℝ)⁻¹ =
      (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ by rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg N)],
      show M * ((Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹) = (M / Real.sqrt N) * (Real.sqrt N)⁻¹ by ring]
    exact (mul_lt_mul_of_pos_right hlt_δ (inv_pos.mpr hsqrt_pos)).trans_le
      ((div_eq_mul_inv δ (Real.sqrt N)).symm.trans_le (h_r_ge.trans (by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (R N ω) z₀)))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg MeasureTheory.measureReal_nonneg]
  exact ((measureReal_mono h_sub (measure_ne_top _ _)).trans hM_N).trans_lt (half_lt_self hε)

/-- **Asymptotic equivalence in the finite state-action setting**:
verifies `\eqref{eq:asymptotic-expansion}` unconditionally when $\mathcal{X}$ and $\mathcal{U}$
are finite. -/
theorem prop_finite_state_action_asymptotic_expansion
    [Finite X] [Fintype H] [DecidableEq H] [Finite U]
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))} (hTheta_compact : IsCompact Theta)
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX)) (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hXi : MeasurableSet Xi) {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f) (hf_joint : ∀ h, Measurable (Function.uncurry (f h)))
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi) (nu : H → ℝ)
    (hnu : IsStationaryDist varpi nu) {p : EuclideanSpace ℝ (Fin dTheta) → ℝ}
    (hp : IsPriorDensity Theta p) {thetaStar : EuclideanSpace ℝ (Fin dTheta)}
    (hcs : ∀ h, ∀ ξ ∈ Xi, f h thetaStar ξ = q h ξ) (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC₀ : 0 ≤ C) (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ)) (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (hU : U.Nonempty) (piStar : X → H → U)
    (hpiStar : ∀ x h, bellmanActionVal (Xi := Xi) c F hF varpi q γ (optValue c F hF hXi varpi hw
        q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU (measurable_bellmanInf_of_finite (Set.toFinite X) Xi
          c F hF varpi q γ)) x h (piStar x h) = ⨅ u : U, bellmanActionVal (Xi := Xi) c F hF
        varpi q γ (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU
          (measurable_bellmanInf_of_finite (Set.toFinite X) Xi c F hF varpi q γ)) x h u)
    (x₁ : X) (eta₁ : H)
    (hbvm : BvMAssumptions (dX := dX) (dU := dU) (dXi := dXi) (dTheta := dTheta)
      (X := X) (U := U) Xi Theta c F hF q f hw γ
      (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU
        (measurable_bellmanInf_of_finite (Set.toFinite X) Xi c F hF varpi q γ)) piStar thetaStar)
    (hpos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.ball thetaStar hbvm.eps, 0 < f h θ ξ)
    {thetaHat : ℕ → (ℕ → EuclideanSpace ℝ (Fin dXi) × H) → EuclideanSpace ℝ (Fin dTheta)}
    (hcbvm : ContextualWeightedBvMAssumptions Xi Theta hq f hw nu p eta₁ thetaHat thetaStar) :
    let _ : MeasurableSpace H := ⊤
    ∀ δ : ℝ, 0 < δ →
      Tendsto (fun N : ℕ ↦ (trueProcessLaw Xi q hw eta₁).real
          {ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H |
            δ ≤ |Real.sqrt N * ((bayesOptValue (X := X) (U := U) (Xi := Xi) (Theta := Theta)
              c F hF hXi hTheta_compact.measurableSet f hf varpi hw p hp
              (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N γ C hγ₀ hγ₁ hC₀ hC hc_meas hF_meas
              hf_joint hU (isBayesBellmanMeasurable_of_finite (Set.toFinite X) Xi Theta c F hF
                f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N γ)).1
                (DiscreteSpace.mk (x₁, eta₁)) -
              ∫ θ in Theta, (@dite _ (θ ∈ Theta) (Classical.propDecidable _)
                (fun hθ ↦ (policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas
                  piStar hθ (fun _ _ ↦ measurable_of_finite_domain (Set.toFinite X) _)).1
                  (DiscreteSpace.mk (x₁, eta₁))) (fun _ ↦ 0)) *
                postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ)|})
        atTop (𝓝 0) := by
  let _ := Fintype.ofFinite X; let _ := Fintype.ofFinite U; let _ : MeasurableSpace H := ⊤
  have _ := isProbabilityMeasure_trueProcessLaw_aux Xi hq hw eta₁
  exact tendsto_measureReal_sqrt_mul_le_zero_of_isStochasticBigO
    (bayesOptValue_sub_postMean_policyValue_isStochasticBigO hTheta_compact c F hF hXi
      hq hf hf_joint hw nu hnu hp hcs γ C hγ₀ hγ₁ hC₀ hC hc_meas hF_meas hU piStar hpiStar eta₁
      hbvm hpos hcbvm) (x₁, eta₁)

/-! ### 4. Unconditional Finite State-Action Bernstein--von Mises Theorem -/

/-- **Unconditional finite state-action Bernstein--von Mises asymptotic normality**:
combines `prop_finite_state_action_asymptotic_expansion` with
`bvm_contextual_optimal_value_bayesOptValue` without any external measurability or asymptotic
expansion callbacks. -/
theorem bvm_contextual_optimal_value_of_finite
    [Finite X] [Fintype H] [DecidableEq H] [Finite U]
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))} (hTheta_compact : IsCompact Theta)
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hc_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ c p.1 p.2.1 p.2.2))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX)) (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi) {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f) (hf_joint : ∀ h, Measurable (Function.uncurry (f h)))
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi) (nu : H → ℝ)
    (hnu : IsStationaryDist varpi nu) {p : EuclideanSpace ℝ (Fin dTheta) → ℝ}
    (hp : IsPriorDensity Theta p) {thetaStar : EuclideanSpace ℝ (Fin dTheta)}
    (hcs : ∀ h, ∀ ξ ∈ Xi, f h thetaStar ξ = q h ξ) (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC₀ : 0 ≤ C) (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ)) (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (hU : U.Nonempty) (piStar : X → H → U)
    (hpiStar : ∀ x h, bellmanActionVal (Xi := Xi) c F hF varpi q γ (optValue c F hF hXi varpi hw
        q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU (measurable_bellmanInf_of_finite (Set.toFinite X) Xi
          c F hF varpi q γ)) x h (piStar x h) = ⨅ u : U, bellmanActionVal (Xi := Xi) c F hF
        varpi q γ (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU
          (measurable_bellmanInf_of_finite (Set.toFinite X) Xi c F hF varpi q γ)) x h u)
    (x₁ : X) (eta₁ : H)
    (hbvm : BvMAssumptions (dX := dX) (dU := dU) (dXi := dXi) (dTheta := dTheta)
      (X := X) (U := U) Xi Theta c F hF q f hw γ
      (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU
        (measurable_bellmanInf_of_finite (Set.toFinite X) Xi c F hF varpi q γ)) piStar thetaStar)
    (hpos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.ball thetaStar hbvm.eps, 0 < f h θ ξ)
    {thetaHat : ℕ → (ℕ → EuclideanSpace ℝ (Fin dXi) × H) → EuclideanSpace ℝ (Fin dTheta)}
    (hcbvm : ContextualWeightedBvMAssumptions Xi Theta hq f hw nu p eta₁ thetaHat thetaStar) :
    let _ : MeasurableSpace H := ⊤
    have _ : IsProbabilityMeasure (trueProcessLaw Xi q hw eta₁) :=
      isProbabilityMeasure_trueProcessLaw_aux Xi hq hw eta₁
    let v : EuclideanSpace ℝ (Fin dTheta) :=
      ∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
        sensitivityTerm (Xi := Xi) c F hF f piStar γ x₁ thetaStar ω
        ∂(paramProcessLaw Xi f hw eta₁ thetaStar)
    let avar_fisher : ℝ≥0 :=
      ⟨dotProduct v.ofLp ((fisherMatrix Xi f nu thetaStar)⁻¹.mulVec v.ofLp),
        fisherMatrix_inv_dotProduct_nonneg hXi hf hnu hbvm.eps_pos hbvm.contDiff_density hpos
          hbvm.score_sq_density_dom hcbvm.fisher_nonsingular v⟩
    MeasureTheory.TendstoInDistribution
      (fun (N : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H) ↦ Real.sqrt N *
        ((bayesOptValue (X := X) (U := U) (Xi := Xi) (Theta := Theta) c F hF hXi
          hTheta_compact.measurableSet f hf varpi hw p hp (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N
          γ C hγ₀ hγ₁ hC₀ hC hc_meas hF_meas hf_joint hU (isBayesBellmanMeasurable_of_finite
            (Set.toFinite X) Xi Theta c F hF f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N γ)).1
            (DiscreteSpace.mk (x₁, eta₁)) -
          (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU
            (measurable_bellmanInf_of_finite (Set.toFinite X) Xi c F hF varpi q γ)).1
            (DiscreteSpace.mk (x₁, eta₁))))
      atTop id (fun _ ↦ trueProcessLaw Xi q hw eta₁)
      (ProbabilityTheory.gaussianReal 0 avar_fisher) := by
  let _ := Fintype.ofFinite U; let _ := Fintype.ofFinite X; let _ : MeasurableSpace H := ⊤
  refine bvm_contextual_optimal_value_bayesOptValue hTheta_compact c hc_joint F hF hF_joint hXi hq
    hf hf_joint hw nu hnu hp hcs γ C hγ₀ hγ₁ hC₀ hC hc_meas hF_meas hU
    (measurable_bellmanInf_of_finite (Set.toFinite X) Xi c F hF varpi q γ)
    (fun xi eta N ↦ isBayesBellmanMeasurable_of_finite (Set.toFinite X) Xi Theta c F hF f varpi
      p xi eta N γ)
    piStar (measurable_policy_of_finite (Set.toFinite X) piStar) hpiStar x₁ eta₁ hbvm hpos hcbvm
    (fun N ↦ (measurable_const.mul ((measurable_bayesOptValue_finite hF hXi
      hTheta_compact.measurableSet hf hf_joint hw hp N γ C hγ₀ hγ₁ hC₀ hC hc_meas
      hF_meas hU (x₁, eta₁)).sub measurable_const)).aemeasurable)
    (prop_finite_state_action_asymptotic_expansion hTheta_compact c F hF hXi hq hf hf_joint hw nu
      hnu hp hcs γ C hγ₀ hγ₁ hC₀ hC hc_meas hF_meas hU piStar hpiStar x₁ eta₁ hbvm hpos hcbvm)

end Papers.arxiv_2602_22047
