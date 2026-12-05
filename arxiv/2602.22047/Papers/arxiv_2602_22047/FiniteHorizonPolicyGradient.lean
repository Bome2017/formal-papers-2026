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

public import Papers.arxiv_2602_22047.ScoreIntegrability

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Finite-Horizon Policy Gradient Differentiability

Differentiability of finite-horizon truncated expected discounted returns
$g_{T+1}(\theta) = \mathbb{E}_{\mathbb{P}_\theta}[W_{T+1}(x_1, \eta_1)]$ on
$B_{\epsilon/2}(\theta^*)$ and martingale-score orthogonal gradient representation for
Johannes Milz, Alexander Shapiro, and Enlu Zhou, *Stochastic Optimal Control with Side
Information and Bayesian Learning* (`arXiv:2602.22047v2`).

## Main declarations

* `Papers.arxiv_2602_22047.hasFDerivAt_expected_discountedReturnTrunc`: Fréchet differentiability
  and martingale-reduced gradient formula for finite-horizon truncated returns.

## Source correspondence

Corresponds to `ContextBayes-arXiv-v2.tex` (`arXiv:2602.22047v2`),
proof of Lemma 4.3 (`\label{lem:differentiability-cost}`, lines 1367--1477).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_22047
/-! ### 1. Finite-Horizon Differentiability and Lemma 4.3 -/

section Lemma41AndRemark3

variable {dX dU dXi dTheta : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
  {X : Set (EuclideanSpace ℝ (Fin dX))}
  {U : Set (EuclideanSpace ℝ (Fin dU))}
  {Xi : Set (EuclideanSpace ℝ (Fin dXi))}

omit [Fintype H] [DecidableEq H] in
lemma integrable_finset_sum {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [Fintype H] [DecidableEq H] in
lemma integral_finset_sum {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

omit [Fintype H] [DecidableEq H] in
private lemma integrable_fintype_prod_volume_restrict :
    ∀ {m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin dXi) → ℝ),
      (∀ i, Integrable (g i) (volume.restrict Xi)) →
      Integrable (fun xi : Fin m → EuclideanSpace ℝ (Fin dXi) ↦ ∏ i : Fin m, g i (xi i))
        (Measure.pi fun _ : Fin m ↦ volume.restrict Xi)
  | 0, _, _ => by simp
  | m + 1, g, hg => by
    let e := MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin dXi)) 0
    have hmp := measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ volume.restrict Xi) 0
    rw [← hmp.symm.integrable_comp_emb e.symm.measurableEmbedding]
    have h_split : (fun p : EuclideanSpace ℝ (Fin dXi) × (Fin m → EuclideanSpace ℝ (Fin dXi)) ↦
        ∏ i : Fin (m + 1), g i (e.symm p i)) =
        fun p ↦ g 0 p.1 * ∏ j : Fin m, g j.succ (p.2 j) := by
      ext p; rw [Fin.prod_univ_succ]; simp [e]
    dsimp only [Function.comp_def]
    rw [h_split]
    exact (hg 0).mul_prod
      (integrable_fintype_prod_volume_restrict (fun j ↦ g j.succ) (fun j ↦ hg j.succ))

omit [Fintype H] [DecidableEq H] in
private lemma ae_mem_Xi_pi_volume_restrict (hXi : MeasurableSet Xi) (m : ℕ) :
    ∀ᵐ xi ∂(Measure.pi fun _ : Fin m ↦ volume.restrict Xi), ∀ s : Fin m, xi s ∈ Xi := by
  classical
  rw [ae_all_iff]
  intro s
  rw [ae_iff]
  let S : Fin m → Set (EuclideanSpace ℝ (Fin dXi)) := fun r ↦ if r = s then Xiᶜ else Set.univ
  have h_eq_pi : {xi : Fin m → EuclideanSpace ℝ (Fin dXi) | ¬ xi s ∈ Xi} = Set.univ.pi S := by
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

omit [Fintype H] [DecidableEq H] in
private lemma hasFDerivAt_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq ι]
    (s : Finset ι) {g : ι → E → ℝ} {g' : ι → E →L[ℝ] ℝ} {x : E}
    (hg : ∀ i ∈ s, HasFDerivAt (g i) (g' i) x) :
    HasFDerivAt (fun y ↦ ∏ i ∈ s, g i y)
      (∑ i ∈ s, (∏ j ∈ s.erase i, g j x) • g' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (1 : ℝ) x
  | @insert a s ha ih =>
    have h_eq : (fun y ↦ ∏ i ∈ insert a s, g i y) =
        fun y ↦ g a y * ∏ i ∈ s, g i y := by
      ext y; rw [Finset.prod_insert ha]
    rw [h_eq]
    have hmul := (hg a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    refine hmul.congr_fderiv ?_
    ext v
    rw [Finset.sum_insert ha, Finset.erase_insert ha]
    simp only [add_apply, smul_apply,
      FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hba : a ≠ b := fun h ↦ ha (h ▸ hb)
    have ha_not : a ∉ s.erase b := fun h ↦ ha (Finset.mem_of_mem_erase h)
    have h_er : (insert a s).erase b = insert a (s.erase b) := by
      ext y
      simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hyb, rfl | hys⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hyb, hys⟩
      · rintro (rfl | ⟨hyb, hys⟩)
        · exact ⟨hba, Or.inl rfl⟩
        · exact ⟨hyb, Or.inr hys⟩
    rw [h_er, Finset.prod_insert ha_not]
    ring

omit [Fintype H] [DecidableEq H] in
/-- Differentiability of finite product densities
$\theta \mapsto \prod_{t} f(\eta_t, \theta, \xi_t)$ on $B_\epsilon(\theta^*)$ with derivative
$(\prod_t f(\eta_t, \theta, \xi_t)) \cdot
\langle \sum_t s(\xi_t \mid \eta_t, \theta), \cdot \rangle$. -/
private lemma hasFDerivAt_prod_density
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)} {eps : ℝ}
    (hcont : ∀ h, ∀ ξ ∈ Xi, ContDiffOn ℝ 1 (fun θ ↦ f h θ ξ) (Metric.ball thetaStar eps))
    (hpos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.ball thetaStar eps, 0 < f h θ ξ)
    {T : ℕ} (eta : Fin (T + 1) → H)
    {xi : Fin (T + 1) → EuclideanSpace ℝ (Fin dXi)} (hxi : ∀ t : Fin (T + 1), xi t ∈ Xi)
    {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Metric.ball thetaStar eps) :
    HasFDerivAt (fun θ' ↦ ∏ t : Fin (T + 1), f (eta t) θ' (xi t))
      ((∏ t : Fin (T + 1), f (eta t) θ (xi t)) •
        innerSL ℝ (∑ t : Fin (T + 1), scoreVec f (eta t) θ (xi t))) θ := by
  have h_each : ∀ t ∈ (Finset.univ : Finset (Fin (T + 1))),
      HasFDerivAt (fun θ' ↦ f (eta t) θ' (xi t))
        (innerSL ℝ (gradient (fun θ' ↦ f (eta t) θ' (xi t)) θ)) θ := by
    intro t _
    have hd : DifferentiableAt ℝ (fun θ' ↦ f (eta t) θ' (xi t)) θ :=
      ((hcont (eta t) (xi t) (hxi t)).differentiableOn one_ne_zero).differentiableAt
        (Metric.isOpen_ball.mem_nhds hθ)
    exact hd.hasGradientAt.hasFDerivAt
  have hprod := hasFDerivAt_finset_prod Finset.univ h_each
  refine hprod.congr_fderiv ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [gradient_log_density_eq hcont hpos (eta t) (hxi t) hθ, map_smul, smul_smul,
    mul_comm _ (f (eta t) θ (xi t)),
    Finset.mul_prod_erase Finset.univ (fun s ↦ f (eta s) θ (xi s)) (Finset.mem_univ t)]

/-- Differentiability of finite-horizon truncated expected return
$g_{T+1}(\theta) = \mathbb{E}_{\mathbb{P}_\theta}[W_{T+1}(x_1, \eta_1)]$ on
$B_{\epsilon/2}(\theta^*)$ with martingale-reduced gradient
$\sum_{t=0}^T \gamma^t \mathbb{E}_{\mathbb{P}_\theta}[\boldsymbol{c}_t S_{\theta, t+1}]$
(lines 1388--1443). -/
lemma hasFDerivAt_expected_discountedReturnTrunc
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
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (piStar : X → H → U) (hpi_meas : ∀ h : H, Measurable (fun x : X ↦ (piStar x h).1))
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)} {eps : ℝ}
    (heps : 0 < eps) (hball : Metric.ball thetaStar eps ⊆ Theta)
    (hcont : ∀ h, ∀ ξ ∈ Xi, ContDiffOn ℝ 1 (fun θ ↦ f h θ ξ) (Metric.ball thetaStar eps))
    (hpos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.ball thetaStar eps, 0 < f h θ ξ)
    (hdom : ∃ g : H → EuclideanSpace ℝ (Fin dXi) → ℝ,
      (∀ h, IntegrableOn (g h) Xi volume) ∧
      ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.closedBall thetaStar (eps / 2),
        ‖scoreVec f h θ ξ‖ ^ 2 * f h θ ξ ≤ g h ξ)
    (x₁ : X) (eta₁ : H) (T : ℕ)
    {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ_half : θ ∈ Metric.ball thetaStar (eps / 2)) :
    let _ : MeasurableSpace H := ⊤
    HasFDerivAt
      (fun θ' ↦ ∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
        discountedReturnTrunc (Xi := Xi) c F hF piStar γ x₁ (T + 1) ω
        ∂(paramProcessLaw Xi f hw eta₁ θ'))
      (innerSL ℝ
        (∑ t ∈ Finset.range (T + 1),
          ∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
            (γ ^ t *
              let xt := closedLoopState (Xi := Xi) F hF piStar x₁ ω t
              c xt.1 (piStar xt (ω t).2).1 (ω t).1) •
              cumScore f θ (t + 1) ω
            ∂(paramProcessLaw Xi f hw eta₁ θ))) θ := by
  let _ : MeasurableSpace H := ⊤
  obtain ⟨D₀, hD₀_int, hD₀_le⟩ :=
    exists_density_dom_closedBall_half hf heps hball hcont hpos hdom
  obtain ⟨D₁, hD₁_int, hD₁_le⟩ :=
    exists_grad_density_dom_closedBall_half hf heps hball hcont hpos hdom
  have h_sub_ball : Metric.ball thetaStar (eps / 2) ⊆ Metric.ball thetaStar eps :=
    Metric.ball_subset_ball (half_le_self heps.le)
  have hθ_ball : θ ∈ Metric.ball thetaStar eps := h_sub_ball hθ_half
  have hθ_cb : θ ∈ Metric.closedBall thetaStar (eps / 2) := Metric.ball_subset_closedBall hθ_half
  have h_nhds : Metric.ball thetaStar (eps / 2) ∈ 𝓝 θ := Metric.isOpen_ball.mem_nhds hθ_half
  let W_fin : (Fin (T + 1) → EuclideanSpace ℝ (Fin dXi)) → (Fin (T + 1) → H) → ℝ :=
    fun xi eta ↦ finiteDiscountedReturn (Xi := Xi) c F hF piStar γ x₁ (T + 1) xi eta
  have hW_meas : ∀ eta : Fin (T + 1) → H, Measurable fun xi ↦ W_fin xi eta := by
    intro eta
    simp only [W_fin, finiteDiscountedReturn_def]
    refine Finset.measurable_sum _ fun t _ ↦ ?_
    have h_xt_m := measurable_finiteClosedLoopState F hF hF_joint hXi piStar hpi_meas x₁ eta
      t.1 t.2.le
    exact measurable_const.mul (hc_joint.comp
      (h_xt_m.prodMk (((hpi_meas (eta t)).comp h_xt_m.subtype_mk).prodMk (measurable_pi_apply t))))
  let B_W : ℝ := ∑ t : Fin (T + 1), γ ^ t.1 * max C 0
  have hW_bdd : ∀ xi eta, (∀ s : Fin (T + 1), xi s ∈ Xi) → ‖W_fin xi eta‖ ≤ B_W := by
    intro xi eta hxi
    simp only [W_fin, finiteDiscountedReturn_def, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t.1)]
    exact mul_le_mul_of_nonneg_left
      ((hC _ (Subtype.property _) _ (Subtype.property _) _ (hxi t)).trans (le_max_left C 0))
      (pow_nonneg hγ₀ t.1)
  have h_trunc_eq : ∀ θ' ∈ Metric.ball thetaStar eps,
      (∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
        discountedReturnTrunc (Xi := Xi) c F hF piStar γ x₁ (T + 1) ω
        ∂(paramProcessLaw Xi f hw eta₁ θ')) =
      ∑ eta : Fin (T + 1) → H,
        contextCylinderWeight varpi eta₁ T eta *
          ∫ xi, (∏ s : Fin (T + 1), f (eta s) θ' (xi s)) * W_fin xi eta
            ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi) := by
    intro θ' hθ'
    have h_congr : (∫ ω, discountedReturnTrunc (Xi := Xi) c F hF piStar γ x₁ (T + 1) ω
        ∂(paramProcessLaw Xi f hw eta₁ θ')) =
        ∫ ω, W_fin (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)
          ∂(paramProcessLaw Xi f hw eta₁ θ') :=
      integral_congr_ae (ae_of_all _ fun ω ↦
        discountedReturnTrunc_eq_finite c F hF piStar γ x₁ (T + 1) ω)
    rw [h_congr, integral_finiteHorizon_paramProcessLaw hXi hf hw eta₁ (hball hθ') T
      W_fin hW_meas ⟨B_W, hW_bdd⟩]
    refine Finset.sum_congr rfl fun eta _ ↦ ?_
    simp [smul_eq_mul]
  let Φ_tot : (Fin (T + 1) → EuclideanSpace ℝ (Fin dXi)) → (Fin (T + 1) → H) →
      EuclideanSpace ℝ (Fin dTheta) :=
    fun xi eta ↦ W_fin xi eta • ∑ s : Fin (T + 1), scoreVec f (eta s) θ (xi s)
  have h_eta_fderiv : ∀ eta : Fin (T + 1) → H,
      HasFDerivAt
        (fun θ' ↦ ∫ xi, (∏ s : Fin (T + 1), f (eta s) θ' (xi s)) * W_fin xi eta
          ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi))
        (innerSL ℝ (∫ xi, (∏ s : Fin (T + 1), f (eta s) θ (xi s)) • Φ_tot xi eta
          ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi))) θ := by
    intro eta
    let μ_pi := Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi
    have hae_xi : ∀ᵐ xi ∂μ_pi, ∀ s : Fin (T + 1), xi s ∈ Xi :=
      ae_mem_Xi_pi_volume_restrict hXi (T + 1)
    let F_int : EuclideanSpace ℝ (Fin dTheta) → (Fin (T + 1) → EuclideanSpace ℝ (Fin dXi)) → ℝ :=
      fun θ' xi ↦ (∏ s : Fin (T + 1), f (eta s) θ' (xi s)) * W_fin xi eta
    let F'_int : EuclideanSpace ℝ (Fin dTheta) → (Fin (T + 1) → EuclideanSpace ℝ (Fin dXi)) →
        (EuclideanSpace ℝ (Fin dTheta) →L[ℝ] ℝ) :=
      fun θ' xi ↦
        ((∏ s : Fin (T + 1), f (eta s) θ' (xi s)) * W_fin xi eta) •
          innerSL ℝ (∑ s : Fin (T + 1), scoreVec f (eta s) θ' (xi s))
    have h_dom_bound : Integrable
        (fun xi : Fin (T + 1) → EuclideanSpace ℝ (Fin dXi) ↦
          B_W * ∑ t : Fin (T + 1),
            ∏ s : Fin (T + 1), (if s = t then D₁ (xi s) else D₀ (xi s))) μ_pi := by
      refine Integrable.const_mul (integrable_finset_sum _ fun t _ ↦ ?_) B_W
      refine integrable_fintype_prod_volume_restrict
        (fun s y ↦ if s = t then D₁ y else D₀ y) fun s ↦ ?_
      by_cases hs : s = t
      · subst hs; simp only [↓reduceIte]; exact hD₁_int
      · simp only [hs, ↓reduceIte]; exact hD₀_int
    have h_diff_each : ∀ᵐ xi ∂μ_pi, ∀ θ' ∈ Metric.ball thetaStar (eps / 2),
        HasFDerivAt (fun θ'' ↦ F_int θ'' xi) (F'_int θ' xi) θ' := by
      filter_upwards [hae_xi] with xi hxi θ' hθ'
      have hp := (hasFDerivAt_prod_density hcont hpos eta hxi (h_sub_ball hθ')).mul_const
        (W_fin xi eta)
      refine hp.congr_fderiv ?_
      ext v
      simp [F'_int, mul_comm, mul_assoc]
    have h_meas_θ' : ∀ᶠ θ' in 𝓝 θ, AEStronglyMeasurable (F_int θ') μ_pi := by
      filter_upwards [h_nhds] with θ' _
      exact ((Finset.measurable_prod _ fun s _ ↦
        (hf.1 (eta s) θ').comp (measurable_pi_apply s)).mul (hW_meas eta)).aestronglyMeasurable
    have h_int_θ : Integrable (F_int θ) μ_pi := by
      have h_dom0 : Integrable
          (fun xi : Fin (T + 1) → EuclideanSpace ℝ (Fin dXi) ↦
            B_W * ∏ s : Fin (T + 1), f (eta s) θ (xi s)) μ_pi :=
        Integrable.const_mul (integrable_fintype_prod_volume_restrict
          (fun s y ↦ f (eta s) θ y) fun s ↦
          integrable_of_integral_eq_one (hf.2.2 (eta s) θ (hball hθ_ball))) B_W
      refine h_dom0.mono'
        ((Finset.measurable_prod _ fun s _ ↦
          (hf.1 (eta s) θ).comp (measurable_pi_apply s)).mul (hW_meas eta)).aestronglyMeasurable ?_
      filter_upwards [hae_xi] with xi hxi
      dsimp only [F_int]
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Finset.prod_nonneg fun s _ ↦ hf.2.1 _ _ _), mul_comm]
      exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hW_bdd xi eta hxi)
        (Finset.prod_nonneg fun s _ ↦ hf.2.1 _ _ _)
    have h_grad_meas : AEStronglyMeasurable (F'_int θ) μ_pi := by
      have h_eq : F'_int θ = fun xi ↦
          innerSL ℝ ((∏ s : Fin (T + 1), f (eta s) θ (xi s)) • Φ_tot xi eta) := by
        ext xi v
        dsimp only [F'_int, Φ_tot]
        rw [map_smul, map_smul]
        simp only [smul_apply, smul_eq_mul]
        ring
      rw [h_eq]
      refine (innerSL ℝ).continuous.comp_aestronglyMeasurable ?_
      have h_fprod_m : Measurable fun xi : Fin (T + 1) → EuclideanSpace ℝ (Fin dXi) ↦
          ∏ s : Fin (T + 1), f (eta s) θ (xi s) :=
        Finset.measurable_prod Finset.univ fun s _ ↦
          (hf.1 (eta s) θ).comp (measurable_pi_apply s)
      have h_sum_s : AEStronglyMeasurable
          (fun xi : Fin (T + 1) → EuclideanSpace ℝ (Fin dXi) ↦
            ∑ s : Fin (T + 1), scoreVec f (eta s) θ (xi s)) μ_pi := by
        refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun s _ ↦ ?_
        refine ((measurable_indicator_scoreVec hXi hf hcont hpos
          (eta s) hθ_ball).comp (measurable_pi_apply s)).aestronglyMeasurable.congr ?_
        filter_upwards [hae_xi] with xi hxi
        simp [Set.indicator_of_mem (hxi s)]
      exact h_fprod_m.aestronglyMeasurable.smul ((hW_meas eta).aestronglyMeasurable.smul h_sum_s)
    have h_bound : ∀ᵐ xi ∂μ_pi, ∀ θ' ∈ Metric.ball thetaStar (eps / 2),
        ‖F'_int θ' xi‖ ≤ B_W * ∑ t : Fin (T + 1),
          ∏ s : Fin (T + 1), (if s = t then D₁ (xi s) else D₀ (xi s)) := by
      filter_upwards [hae_xi] with xi hxi θ' hθ'
      have h_rewrite_f' : F'_int θ' xi =
          innerSL ℝ (W_fin xi eta • ∑ t : Fin (T + 1),
            (∏ s ∈ Finset.univ.erase t, f (eta s) θ' (xi s)) •
              gradient (fun θ'' ↦ f (eta t) θ'' (xi t)) θ') := by
        dsimp only [F'_int]
        rw [map_sum, Finset.smul_sum, map_smul, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        ext v
        rw [gradient_log_density_eq hcont hpos (eta t) (hxi t) (h_sub_ball hθ')]
        simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, inner_smul_left,
          RCLike.conj_to_real]
        rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ f (eta s) θ' (xi s)) (Finset.mem_univ t)]
        ring
      rw [h_rewrite_f', innerSL_apply_norm, norm_smul]
      have hW_nn : 0 ≤ B_W :=
        Finset.sum_nonneg fun t _ ↦ mul_nonneg (pow_nonneg hγ₀ t.1) (le_max_right C 0)
      refine mul_le_mul (hW_bdd xi eta hxi) ?_ (norm_nonneg _) hW_nn
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (Finset.prod_nonneg fun s _ ↦ hf.2.1 _ _ _)]
      have hθ'_cb : θ' ∈ Metric.closedBall thetaStar (eps / 2) :=
        Metric.ball_subset_closedBall hθ'
      have h_prod_le : (∏ s ∈ Finset.univ.erase t, f (eta s) θ' (xi s)) ≤
          ∏ s ∈ Finset.univ.erase t, D₀ (xi s) := by
        gcongr
        · exact fun s _ ↦ hf.2.1 _ _ _
        · exact hD₀_le _ _ (hxi _) _ hθ'_cb
      calc
        (∏ s ∈ Finset.univ.erase t, f (eta s) θ' (xi s)) *
            ‖gradient (fun θ'' ↦ f (eta t) θ'' (xi t)) θ'‖
          ≤ (∏ s ∈ Finset.univ.erase t, D₀ (xi s)) * D₁ (xi t) :=
            mul_le_mul h_prod_le (hD₁_le _ (xi t) (hxi t) _ hθ'_cb) (norm_nonneg _)
              (Finset.prod_nonneg fun s _ ↦ (hf.2.1 (eta s) θ' (xi s)).trans
                (hD₀_le _ (xi s) (hxi s) _ hθ'_cb))
        _ = ∏ s : Fin (T + 1), (if s = t then D₁ (xi s) else D₀ (xi s)) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)]
            simp only [↓reduceIte, mul_comm]
            congr 1
            refine Finset.prod_congr rfl fun s hs ↦ ?_
            simp only [Finset.ne_of_mem_erase hs, ↓reduceIte]
    have h_int_deriv := hasFDerivAt_integral_of_dominated_of_fderiv_le
      h_nhds h_meas_θ' h_int_θ h_grad_meas h_bound h_dom_bound h_diff_each
    refine h_int_deriv.congr_fderiv ?_
    have h_eq_fn : (fun xi ↦ F'_int θ xi) = fun xi ↦
        innerSL ℝ ((∏ s : Fin (T + 1), f (eta s) θ (xi s)) • Φ_tot xi eta) := by
      ext xi v
      dsimp only [F'_int, Φ_tot]
      rw [map_smul, map_smul]
      simp only [smul_apply, smul_eq_mul]
      ring
    rw [h_eq_fn]
    change (∫ xi,
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin dTheta)))
          ((∏ s : Fin (T + 1), f (eta s) θ (xi s)) • Φ_tot xi eta) ∂μ_pi) = _
    exact (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin dTheta))).toContinuousLinearEquiv.integral_comp_comm _
  have h_sum_fderiv : HasFDerivAt
      (fun θ' ↦ ∑ eta : Fin (T + 1) → H,
        contextCylinderWeight varpi eta₁ T eta *
          ∫ xi, (∏ s : Fin (T + 1), f (eta s) θ' (xi s)) * W_fin xi eta
            ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi))
      (∑ eta : Fin (T + 1) → H,
        contextCylinderWeight varpi eta₁ T eta •
          innerSL ℝ (∫ xi, (∏ s : Fin (T + 1), f (eta s) θ (xi s)) • Φ_tot xi eta
            ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi))) θ := by
    simp_rw [← smul_eq_mul]
    exact HasFDerivAt.fun_sum (u := Finset.univ) fun eta _ ↦
      (h_eta_fderiv eta).const_smul (contextCylinderWeight varpi eta₁ T eta)
  have h_congr_fderiv := h_sum_fderiv.congr_of_eventuallyEq
    (by filter_upwards [h_nhds] with θ' hθ'; exact h_trunc_eq θ' (h_sub_ball hθ'))
  refine h_congr_fderiv.congr_fderiv ?_
  classical
  let Φ_tot' : (Fin (T + 1) → EuclideanSpace ℝ (Fin dXi)) → (Fin (T + 1) → H) →
      EuclideanSpace ℝ (Fin dTheta) :=
    fun xi eta ↦ if (∀ s : Fin (T + 1), xi s ∈ Xi) then Φ_tot xi eta else 0
  have hΦ_tot'_meas : ∀ eta, Measurable fun xi ↦ Φ_tot' xi eta := by
    intro eta
    have h_set_m : MeasurableSet {xi : Fin (T + 1) → EuclideanSpace ℝ (Fin dXi) |
        ∀ s : Fin (T + 1), xi s ∈ Xi} := by
      have heq : {xi : Fin (T + 1) → EuclideanSpace ℝ (Fin dXi) |
          ∀ s : Fin (T + 1), xi s ∈ Xi} =
          ⋂ s : Fin (T + 1), (fun xi ↦ xi s) ⁻¹' Xi := by ext xi; simp
      rw [heq]
      exact MeasurableSet.iInter fun s ↦ hXi.preimage (measurable_pi_apply s)
    have h_eq : (fun xi ↦ Φ_tot' xi eta) =
        fun xi ↦ if (∀ s : Fin (T + 1), xi s ∈ Xi) then
          W_fin xi eta • ∑ s : Fin (T + 1),
            (Xi.indicator fun y ↦ scoreVec f (eta s) θ y) (xi s)
          else 0 := by
      funext xi
      dsimp only [Φ_tot', Φ_tot]
      split_ifs with hall
      · congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Set.indicator_of_mem (hall s)]
      · rfl
    rw [h_eq]
    exact Measurable.ite h_set_m
      ((hW_meas eta).smul (Finset.measurable_sum _ fun s _ ↦
        (measurable_indicator_scoreVec hXi hf hcont hpos
          (eta s) hθ_ball).comp (measurable_pi_apply s)))
      measurable_const
  have hae_pi : ∀ᵐ xi ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi),
      ∀ s : Fin (T + 1), xi s ∈ Xi := ae_mem_Xi_pi_volume_restrict hXi (T + 1)
  have hΦ_tot_int : ∀ eta : Fin (T + 1) → H,
      Integrable (fun xi ↦ (∏ s : Fin (T + 1), f (eta s) θ (xi s)) • Φ_tot xi eta)
        (Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi) := by
    intro eta
    let μ_pi := Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi
    have h_dom : Integrable
        (fun xi : Fin (T + 1) → EuclideanSpace ℝ (Fin dXi) ↦
          B_W * ∑ t : Fin (T + 1),
            ∏ s : Fin (T + 1), (if s = t then D₁ (xi s) else f (eta s) θ (xi s))) μ_pi := by
      refine Integrable.const_mul (integrable_finset_sum _ fun t _ ↦ ?_) B_W
      refine integrable_fintype_prod_volume_restrict
        (fun s y ↦ if s = t then D₁ y else f (eta s) θ y) fun s ↦ ?_
      by_cases hs : s = t
      · subst hs; simp only [↓reduceIte]; exact hD₁_int
      · simp only [hs, ↓reduceIte]
        exact integrable_of_integral_eq_one (hf.2.2 (eta s) θ (hball hθ_ball))
    have h_fprod_m : Measurable fun xi : Fin (T + 1) → EuclideanSpace ℝ (Fin dXi) ↦
        ∏ s : Fin (T + 1), f (eta s) θ (xi s) :=
      Finset.measurable_prod Finset.univ fun s _ ↦
        (hf.1 (eta s) θ).comp (measurable_pi_apply s)
    have h_sum_s : AEStronglyMeasurable
        (fun xi : Fin (T + 1) → EuclideanSpace ℝ (Fin dXi) ↦
          ∑ s : Fin (T + 1), scoreVec f (eta s) θ (xi s)) μ_pi := by
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun s _ ↦ ?_
      refine ((measurable_indicator_scoreVec hXi hf hcont hpos
        (eta s) hθ_ball).comp (measurable_pi_apply s)).aestronglyMeasurable.congr ?_
      filter_upwards [hae_pi] with xi hxi
      simp [Set.indicator_of_mem (hxi s)]
    refine h_dom.mono'
      (h_fprod_m.aestronglyMeasurable.smul ((hW_meas eta).aestronglyMeasurable.smul h_sum_s)) ?_
    filter_upwards [hae_pi] with xi hxi
    dsimp only [Φ_tot]
    rw [norm_smul, Real.norm_of_nonneg (Finset.prod_nonneg fun s _ ↦ hf.2.1 _ _ _), norm_smul]
    have hW_nn : 0 ≤ B_W :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg (pow_nonneg hγ₀ t.1) (le_max_right C 0)
    have h_inner : (∏ s : Fin (T + 1), f (eta s) θ (xi s)) *
        ‖∑ t : Fin (T + 1), scoreVec f (eta t) θ (xi t)‖ ≤
        ∑ t : Fin (T + 1),
          ∏ s : Fin (T + 1), (if s = t then D₁ (xi s) else f (eta s) θ (xi s)) := by
      calc
        (∏ s : Fin (T + 1), f (eta s) θ (xi s)) *
            ‖∑ t : Fin (T + 1), scoreVec f (eta t) θ (xi t)‖
          ≤ (∏ s : Fin (T + 1), f (eta s) θ (xi s)) *
              ∑ t : Fin (T + 1), ‖scoreVec f (eta t) θ (xi t)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _)
              (Finset.prod_nonneg fun s _ ↦ hf.2.1 _ _ _)
        _ = ∑ t : Fin (T + 1),
              (∏ s ∈ Finset.univ.erase t, f (eta s) θ (xi s)) *
                (f (eta t) θ (xi t) * ‖scoreVec f (eta t) θ (xi t)‖) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)]
            ring
        _ ≤ ∑ t : Fin (T + 1),
              (∏ s ∈ Finset.univ.erase t, f (eta s) θ (xi s)) * D₁ (xi t) := by
            refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left ?_
              (Finset.prod_nonneg fun s _ ↦ hf.2.1 _ _ _)
            have h1 : ‖f (eta t) θ (xi t) • scoreVec f (eta t) θ (xi t)‖ =
                f (eta t) θ (xi t) * ‖scoreVec f (eta t) θ (xi t)‖ := by
              rw [norm_smul, Real.norm_of_nonneg (hf.2.1 _ _ _)]
            rw [← h1,
              ← gradient_log_density_eq hcont hpos (eta t) (hxi t) hθ_ball]
            exact hD₁_le (eta t) (xi t) (hxi t) θ hθ_cb
        _ = ∑ t : Fin (T + 1),
              ∏ s : Fin (T + 1), (if s = t then D₁ (xi s) else f (eta s) θ (xi s)) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)]
            simp only [↓reduceIte, mul_comm]
            congr 1
            refine Finset.prod_congr rfl fun s hs ↦ ?_
            simp only [Finset.ne_of_mem_erase hs, ↓reduceIte]
    calc
      (∏ s : Fin (T + 1), f (eta s) θ (xi s)) *
          (‖W_fin xi eta‖ * ‖∑ t : Fin (T + 1), scoreVec f (eta t) θ (xi t)‖)
        = ‖W_fin xi eta‖ *
            ((∏ s : Fin (T + 1), f (eta s) θ (xi s)) *
              ‖∑ t : Fin (T + 1), scoreVec f (eta t) θ (xi t)‖) := by ring
      _ ≤ B_W * ∑ t : Fin (T + 1),
            ∏ s : Fin (T + 1), (if s = t then D₁ (xi s) else f (eta s) θ (xi s)) :=
          mul_le_mul (hW_bdd xi eta hxi) h_inner
            (mul_nonneg (Finset.prod_nonneg fun s _ ↦ hf.2.1 _ _ _) (norm_nonneg _)) hW_nn
  have hΦ_tot'_int : ∀ eta : Fin (T + 1) → H,
      Integrable (fun xi ↦ (∏ s : Fin (T + 1), f (eta s) θ (xi s)) • Φ_tot' xi eta)
        (Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi) := by
    intro eta
    refine (hΦ_tot_int eta).congr ?_
    filter_upwards [hae_pi] with xi hall
    simp only [Φ_tot', hall, forall_const, ↓reduceIte]
  have h_fold := (integrable_and_integral_finiteHorizon_paramProcessLaw hXi hf hw eta₁
    (hball hθ_ball) T Φ_tot' hΦ_tot'_meas hΦ_tot'_int).2
  have h_sum_eta_eq :
      (∑ eta : Fin (T + 1) → H,
        contextCylinderWeight varpi eta₁ T eta •
          innerSL ℝ (∫ xi, (∏ s : Fin (T + 1), f (eta s) θ (xi s)) • Φ_tot xi eta
            ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi))) =
      innerSL ℝ (∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
        discountedReturnTrunc (Xi := Xi) c F hF piStar γ x₁ (T + 1) ω •
          cumScore f θ (T + 1) ω
        ∂(paramProcessLaw Xi f hw eta₁ θ)) := by
    have h1 : (∑ eta : Fin (T + 1) → H,
        contextCylinderWeight varpi eta₁ T eta •
          innerSL ℝ (∫ xi, (∏ s : Fin (T + 1), f (eta s) θ (xi s)) • Φ_tot xi eta
            ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi))) =
        innerSL ℝ (∑ eta : Fin (T + 1) → H,
          contextCylinderWeight varpi eta₁ T eta •
            ∫ xi, (∏ s : Fin (T + 1), f (eta s) θ (xi s)) • Φ_tot' xi eta
              ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun eta _ ↦ ?_
      rw [map_smul]
      refine congrArg (fun z ↦ contextCylinderWeight varpi eta₁ T eta • innerSL ℝ z)
        (integral_congr_ae ?_)
      filter_upwards [hae_pi] with xi hall
      simp only [Φ_tot', hall, forall_const, ↓reduceIte]
    rw [h1, ← h_fold]
    refine congrArg (innerSL ℝ) (integral_congr_ae ?_)
    filter_upwards [ae_mem_Xi_paramProcessLaw hXi varpi hw hf (hball hθ_ball) eta₁] with ω hω
    have hall : ∀ s : Fin (T + 1), (ω s.1).1 ∈ Xi := fun s ↦ hω s.1
    simp only [Φ_tot', Φ_tot, W_fin, hall, forall_const, ↓reduceIte,
      discountedReturnTrunc_eq_finite c F hF piStar γ x₁ (T + 1) ω,
      cumScore_def, ← Fin.sum_univ_eq_sum_range]
  rw [h_sum_eta_eq]
  congr 1
  have h_expand :
      (∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
        discountedReturnTrunc (Xi := Xi) c F hF piStar γ x₁ (T + 1) ω •
          cumScore f θ (T + 1) ω
        ∂(paramProcessLaw Xi f hw eta₁ θ)) =
      ∑ t ∈ Finset.range (T + 1), ∑ t' ∈ Finset.range (T + 1),
        ∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
          (γ ^ t *
            let xt := closedLoopState (Xi := Xi) F hF piStar x₁ ω t
            c xt.1 (piStar xt (ω t).2).1 (ω t).1) •
            scoreVec f (ω t').2 θ (ω t').1
          ∂(paramProcessLaw Xi f hw eta₁ θ) := by
    have h_pt : (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
        discountedReturnTrunc (Xi := Xi) c F hF piStar γ x₁ (T + 1) ω •
          cumScore f θ (T + 1) ω) =
        fun ω ↦ ∑ t ∈ Finset.range (T + 1), ∑ t' ∈ Finset.range (T + 1),
          (γ ^ t *
            let xt := closedLoopState (Xi := Xi) F hF piStar x₁ ω t
            c xt.1 (piStar xt (ω t).2).1 (ω t).1) •
            scoreVec f (ω t').2 θ (ω t').1 := by
      funext ω
      simp only [discountedReturnTrunc_def, cumScore_def, Finset.sum_smul]
      exact Finset.sum_congr rfl fun t _ ↦ Finset.smul_sum
    rw [h_pt, integral_finset_sum _ (fun t _ ↦
      integrable_finset_sum _ (fun t' _ ↦
        integrable_cost_mul_scoreVec_path c hc_joint F hF hF_joint hXi varpi hw hf
          γ C hγ₀ hC piStar hpi_meas heps hball hcont hpos hdom x₁ eta₁ hθ_cb t t'))]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [integral_finset_sum _ (fun t' _ ↦
      integrable_cost_mul_scoreVec_path c hc_joint F hF hF_joint hXi varpi hw hf
        γ C hγ₀ hC piStar hpi_meas heps hball hcont hpos hdom x₁ eta₁ hθ_cb t t')]
  rw [h_expand]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht_lt : t < T + 1 := Finset.mem_range.mp ht
  have h_split :
      (∑ t' ∈ Finset.range (T + 1),
        ∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
          (γ ^ t *
            let xt := closedLoopState (Xi := Xi) F hF piStar x₁ ω t
            c xt.1 (piStar xt (ω t).2).1 (ω t).1) •
            scoreVec f (ω t').2 θ (ω t').1
          ∂(paramProcessLaw Xi f hw eta₁ θ)) =
      ∑ t' ∈ Finset.range (t + 1),
        ∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
          (γ ^ t *
            let xt := closedLoopState (Xi := Xi) F hF piStar x₁ ω t
            c xt.1 (piStar xt (ω t).2).1 (ω t).1) •
            scoreVec f (ω t').2 θ (ω t').1
          ∂(paramProcessLaw Xi f hw eta₁ θ) := by
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt ht_lt))]
    intro t' ht' hnot
    have ht'_lt : t' < T + 1 := Finset.mem_range.mp ht'
    have htt' : t < t' := by
      have : ¬ t' < t + 1 := fun h ↦ hnot (Finset.mem_range.mpr h)
      omega
    exact integral_stageCost_mul_scoreVec_eq_zero_of_lt c hc_joint F hF hF_joint hXi
      varpi hw hf γ C hγ₀ hC piStar hpi_meas heps hball hcont hpos hdom x₁ eta₁ hθ_half
      T ⟨t, ht_lt⟩ ⟨t', ht'_lt⟩ htt'
  rw [h_split, ← integral_finset_sum _ (fun t' _ ↦
    integrable_cost_mul_scoreVec_path c hc_joint F hF hF_joint hXi varpi hw hf
      γ C hγ₀ hC piStar hpi_meas heps hball hcont hpos hdom x₁ eta₁ hθ_cb t t')]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only [cumScore_def, Finset.smul_sum]

end Lemma41AndRemark3

end Papers.arxiv_2602_22047
