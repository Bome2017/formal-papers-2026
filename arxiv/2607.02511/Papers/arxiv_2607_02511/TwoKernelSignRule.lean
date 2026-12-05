module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zakaria Derbazi, "A Probabilistic Sign Rule
   for Quotients of Positive Series and Integral Transforms", arXiv:2607.02511,
   https://arxiv.org/abs/2607.02511. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02511.OneKernelSignRule

/-!
# The Two-Kernel Sign Rule and Determinantal Inequalities

This module formalizes Subsection 2.3 of `arXiv:2607.02511` in Lean with standard axioms: the mixed
log-derivative covariance identity ($\partial_\theta \partial_\lambda \log \Phi$ and
$\partial_\lambda \partial_\theta \log \Phi$), the two-kernel sign rule and strict equality
criterion, $2 \times 2$ log-supermodular and log-submodular determinantal inequalities (including
strict inequalities on nondegenerate rectangles), and the one-parameter shift Turán reduction.

## Main declarations

* `Papers.arxiv_2607_02511.integrable_lambdaKernel_mul_thetaKernel`:
  integrability of $K_\lambda L_\theta$ under $P_\theta$.
* `Papers.arxiv_2607_02511.hasDerivAt_theta_deriv_lambda_log_weightIntegral`,
  `Papers.arxiv_2607_02511.deriv_theta_deriv_lambda_log_weightIntegral_eq_covariance`,
  `Papers.arxiv_2607_02511.hasLaw_deriv_theta_deriv_lambda_log_weightIntegral_eq_covariance`,
  `Papers.arxiv_2607_02511.deriv_lambda_deriv_theta_log_weightIntegral_eq_covariance`:
  mixed log-derivative covariance identities.
* `Papers.arxiv_2607_02511.twoKernel_sign_rule`,
  `Papers.arxiv_2607_02511.twoKernel_sign_rule_symm`,
  `Papers.arxiv_2607_02511.twoKernel_sign_rule_strict`,
  `Papers.arxiv_2607_02511.twoKernel_sign_rule_eq_zero_iff`:
  two-kernel sign rules, strict monotonicity criterion, and equality characterization.
* `Papers.arxiv_2607_02511.twoKernel_determinant_logSupermodular`,
  `Papers.arxiv_2607_02511.twoKernel_determinant_logSubmodular`,
  `Papers.arxiv_2607_02511.twoKernel_determinant_sign`,
  `Papers.arxiv_2607_02511.twoKernel_determinant_strict`,
  `Papers.arxiv_2607_02511.shift_determinant_eq_turan`,
  `Papers.arxiv_2607_02511.turan_sign_of_twoKernel`:
  log-supermodular/log-submodular determinantal inequalities and shift Turán reduction.

## Source correspondence

* Subsection 2.3:
  * Proposition:
    `deriv_theta_deriv_lambda_log_weightIntegral_eq_covariance`,
    `hasLaw_deriv_theta_deriv_lambda_log_weightIntegral_eq_covariance`,
    `deriv_lambda_deriv_theta_log_weightIntegral_eq_covariance`.
  * Theorem: `twoKernel_sign_rule`, `twoKernel_sign_rule_symm`.
  * Corollary: `twoKernel_sign_rule_strict`,
    `twoKernel_sign_rule_eq_zero_iff`.
  * Corollary: `twoKernel_determinant_logSupermodular`,
    `twoKernel_determinant_logSubmodular`, `twoKernel_determinant_sign`,
    `twoKernel_determinant_strict`.
  * Remark: `shift_determinant_eq_turan`, `turan_sign_of_twoKernel`.

## Formalization Notes

None in this module.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2607_02511

section TwoKernelSignRule

private theorem differentiableAt_weight_of_hasParamRegularity {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {J : Set α} {Λ : Set ℝ} (hΛ : IsOpen Λ) {v : ℝ → α → ℝ}
    (hv : HasParamRegularity μ J Λ v) {l : ℝ} (hl : l ∈ Λ) {t : α} (ht : t ∈ J) :
    DifferentiableAt ℝ (fun r ↦ v r t) l :=
  ((hv.hasDerivDomination.contDiffOn t ht).differentiableOn one_ne_zero l hl).differentiableAt
    (hΛ.mem_nhds hl)

private theorem weightIntegral_pos_of_hasParamRegularity {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) (hμJ : 0 < μ J) {Λ : Set ℝ}
    {w : ℝ → ℝ → α → ℝ} {θ : ℝ} (hw : HasParamRegularity μ J Λ (fun l t ↦ w l θ t))
    {l : ℝ} (hl : l ∈ Λ) :
    0 < weightIntegral μ J w l θ :=
  weightIntegral_pos hJ hμJ (hw.integrableOn l hl) (hw.pos l hl)

private theorem hasDerivAt_weightIntegral_of_hasParamRegularity {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) {Λ : Set ℝ} (hΛ : IsOpen Λ)
    {w : ℝ → ℝ → α → ℝ} {θ : ℝ} (hw : HasParamRegularity μ J Λ (fun l t ↦ w l θ t))
    {l : ℝ} (hl : l ∈ Λ) :
    IntegrableOn (fun t ↦ lambdaKernel w l θ t * w l θ t) J μ ∧
      HasDerivAt (fun r ↦ weightIntegral μ J w r θ)
        (∫ t in J, lambdaKernel w l θ t * w l θ t ∂μ) l := by
  obtain ⟨hint, hderiv⟩ := hw.hasDerivDomination.hasDerivAt_setIntegral hJ hΛ hl
  have hcongr : EqOn (fun t ↦ deriv (fun s ↦ w s θ t) l)
      (fun t ↦ lambdaKernel w l θ t * w l θ t) J := fun t ht ↦
    deriv_weight_eq_lambdaKernel_mul (hw.pos l hl t ht)
      (differentiableAt_weight_of_hasParamRegularity hΛ hw hl ht)
  exact ⟨hint.congr_fun hcongr hJ, by rw [← setIntegral_congr_fun hJ hcongr]; exact hderiv⟩

private theorem mixed_deriv_weight_eq_of_indep {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {J : Set α} {Λ Θ : Set ℝ} (hΛ : IsOpen Λ) (hΘ : IsOpen Θ) {w : ℝ → ℝ → α → ℝ}
    (hw : HasMixedRegularity μ J Λ Θ w) {l θ : ℝ} (hl : l ∈ Λ) (hθ : θ ∈ Θ)
    (hk_indep : ∀ θ' ∈ Θ, ∀ t ∈ J, lambdaKernel w l θ' t = lambdaKernel w l θ t)
    {t : α} (ht : t ∈ J) :
    deriv (fun r₁ ↦ deriv (fun r₂ ↦ w r₁ r₂ t) θ) l =
      lambdaKernel w l θ t * thetaKernel w l θ t * w l θ t := by
  have hopen : IsOpen (Λ ×ˢ Θ) := hΛ.prod hΘ
  have hd_w_all : ∀ᶠ p in 𝓝 (l, θ),
      DifferentiableAt ℝ (Function.uncurry fun r₁ r₂ ↦ w r₁ r₂ t) p := by
    filter_upwards [hopen.mem_nhds ⟨hl, hθ⟩] with p hp
    exact ((hw.contDiffOn_weight ht).contDiffAt (hopen.mem_nhds hp)).differentiableAt two_ne_zero
  have hd_l_near : ∀ᶠ r₂ in 𝓝 θ, DifferentiableAt ℝ (fun r₁ ↦ w r₁ r₂ t) l := by
    have htend : Tendsto (fun r₂ : ℝ ↦ (l, r₂)) (𝓝 θ) (𝓝 (l, θ)) :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [htend.eventually hd_w_all] with r₂ hr₂
    have hmk : DifferentiableAt ℝ (fun r₁ : ℝ ↦ (r₁, r₂)) l :=
      differentiableAt_id.prodMk (differentiableAt_const r₂)
    exact hr₂.comp (x := l) hmk
  have hk_ev : (fun r₂ ↦ lambdaKernel w l r₂ t) =ᶠ[𝓝 θ] fun _ ↦ lambdaKernel w l θ t := by
    filter_upwards [hΘ.mem_nhds hθ] with r₂ hr₂ using hk_indep r₂ hr₂ t ht
  have hw_deriv_eq : (fun r₂ ↦ deriv (fun r₁ ↦ w r₁ r₂ t) l) =ᶠ[𝓝 θ]
      fun r₂ ↦ lambdaKernel w l r₂ t * w l r₂ t := by
    filter_upwards [hΘ.mem_nhds hθ, hd_l_near] with r₂ hr₂ hdr₂
    exact deriv_weight_eq_lambdaKernel_mul (hw.pos l hl r₂ hr₂ t ht) hdr₂
  have hd_K_theta : HasDerivAt (fun r₂ ↦ lambdaKernel w l r₂ t) 0 θ :=
    (hasDerivAt_const θ (lambdaKernel w l θ t)).congr_of_eventuallyEq hk_ev
  have hd_w_theta : HasDerivAt (fun r₂ ↦ w l r₂ t)
      (thetaKernel w l θ t * w l θ t) θ := by
    have hdr := differentiableAt_weight_of_hasParamRegularity hΘ (hw.regularity_theta l hl) hθ ht
    rw [← deriv_weight_theta_eq_thetaKernel_mul (hw.pos l hl θ hθ t ht) hdr]
    exact hdr.hasDerivAt
  have hprod := hd_K_theta.fun_mul hd_w_theta
  rw [zero_mul, zero_add] at hprod
  rw [hw.deriv_deriv_weight_comm hΛ hΘ hl hθ ht, hw_deriv_eq.deriv_eq, hprod.deriv]
  ring

/-- Under mixed regularity and $\theta$-independence of $K_\lambda$, the product
$K_\lambda L_\theta$ is integrable with respect to the induced law $P_\theta$. -/
theorem integrable_lambdaKernel_mul_thetaKernel {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) (hμJ : 0 < μ J) {Λ Θ : Set ℝ}
    (hΛ : IsOpen Λ) (hΘ : IsOpen Θ) {w : ℝ → ℝ → α → ℝ}
    (hw : HasMixedRegularity μ J Λ Θ w) {l θ : ℝ} (hl : l ∈ Λ) (hθ : θ ∈ Θ)
    (hk_indep : ∀ θ' ∈ Θ, ∀ t ∈ J, lambdaKernel w l θ' t = lambdaKernel w l θ t) :
    Integrable (fun t ↦ lambdaKernel w l θ t * thetaKernel w l θ t)
      (inducedLaw μ J w l θ) := by
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp hΛ l hl
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.isOpen_iff.mp hΘ θ hθ
  let δ₁ := ε₁ / 2
  let δ₂ := ε₂ / 2
  have hδ₁ : 0 < δ₁ := half_pos hε₁
  have hδ₂ : 0 < δ₂ := half_pos hε₂
  have hIcc₁ : Set.Icc (l - δ₁) (l + δ₁) ⊆ Λ := fun r hr ↦ by
    refine hball₁ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hlt : δ₁ < ε₁ := half_lt_self hε₁
    constructor <;> linarith [hr.1, hr.2]
  have hIcc₂ : Set.Icc (θ - δ₂) (θ + δ₂) ⊆ Θ := fun r hr ↦ by
    refine hball₂ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hlt : δ₂ < ε₂ := half_lt_self hε₂
    constructor <;> linarith [hr.1, hr.2]
  obtain ⟨m, hm_int, hm_bound⟩ :=
    hw.exists_mixed_majorant (l - δ₁) (l + δ₁) (θ - δ₂) (θ + δ₂)
      (by linarith) (by linarith) hIcc₁ hIcc₂
  have hΦ := weightIntegral_pos_of_hasParamRegularity hJ hμJ (hw.regularity_lambda θ hθ) hl
  have hw_aem : AEStronglyMeasurable (fun t ↦ w l θ t) (μ.restrict J) :=
    ((hw.regularity_lambda θ hθ).integrableOn l hl).aestronglyMeasurable
  have hw_inv_aem : AEStronglyMeasurable (fun t ↦ (w l θ t)⁻¹) (μ.restrict J) :=
    hw_aem.aemeasurable.inv.aestronglyMeasurable
  have hK_aem : AEStronglyMeasurable (lambdaKernel w l θ) (μ.restrict J) := by
    have hint_Kw := (hasDerivAt_weightIntegral_of_hasParamRegularity hJ hΛ
      (hw.regularity_lambda θ hθ) hl).1
    refine (hint_Kw.aestronglyMeasurable.mul hw_inv_aem).congr ?_
    filter_upwards [ae_restrict_mem hJ] with t ht
    exact mul_inv_cancel_right₀ (hw.pos l hl θ hθ t ht).ne' _
  have hL_aem : AEStronglyMeasurable (thetaKernel w l θ) (μ.restrict J) := by
    have hint_Lw := ((hw.regularity_theta l hl).hasDerivDomination.hasDerivAt_setIntegral
      hJ hΘ hθ).1
    refine (hint_Lw.aestronglyMeasurable.mul hw_inv_aem).congr ?_
    filter_upwards [ae_restrict_mem hJ] with t ht
    have hdr := differentiableAt_weight_of_hasParamRegularity hΘ (hw.regularity_theta l hl) hθ ht
    rw [Pi.mul_apply, thetaKernel_eq_deriv_div (hw.pos l hl θ hθ t ht) hdr, div_eq_mul_inv]
  have hmeas : AEStronglyMeasurable (fun t ↦ (lambdaKernel w l θ t * thetaKernel w l θ t) * w l θ t)
      (μ.restrict J) :=
    (hK_aem.mul hL_aem).mul hw_aem
  have hdom : ∀ᵐ t ∂(μ.restrict J),
      ‖(lambdaKernel w l θ t * thetaKernel w l θ t) * w l θ t‖ ≤ m t := by
    filter_upwards [hm_bound, ae_restrict_mem hJ] with t ht_bd htJ
    rw [Real.norm_eq_abs, ← mixed_deriv_weight_eq_of_indep hΛ hΘ hw hl hθ hk_indep htJ]
    exact ht_bd l ⟨by linarith, by linarith⟩ θ ⟨by linarith, by linarith⟩
  exact (integrable_inducedLaw_iff hJ hΦ (fun t ht ↦ (hw.pos l hl θ hθ t ht).le) hw_aem).mpr
    (hm_int.mono' hmeas hdom)

private theorem hasDerivDomination_theta_lambdaKernel_mul_weight {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) {Λ Θ : Set ℝ}
    (hΛ : IsOpen Λ) (hΘ : IsOpen Θ) {w : ℝ → ℝ → α → ℝ}
    (hw : HasMixedRegularity μ J Λ Θ w) {l : ℝ} (hl : l ∈ Λ) :
    HasDerivDomination μ J Θ (fun θ' t ↦ lambdaKernel w l θ' t * w l θ' t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have heq : EqOn (fun θ' ↦ lambdaKernel w l θ' t * w l θ' t)
        (fun θ' ↦ deriv (fun r₁ ↦ w r₁ θ' t) l) Θ := fun θ' hθ' ↦ by
      have hdr := differentiableAt_weight_of_hasParamRegularity hΛ
        (hw.regularity_lambda θ' hθ') hl ht
      exact (deriv_weight_eq_lambdaKernel_mul (hw.pos l hl θ' hθ' t ht) hdr).symm
    have hcd_w : ContDiffOn ℝ 2 (Function.uncurry fun r₁ r₂ ↦ w r₁ r₂ t) (Λ ×ˢ Θ) :=
      hw.contDiffOn_weight ht
    have hcd_left : ContDiffOn ℝ 1
        (fun p : ℝ × ℝ ↦ fderiv ℝ (fun r₁ ↦ w r₁ p.2 t) p.1) (Λ ×ˢ Θ) :=
      hcd_w.fderiv_left (f := fun r₁ r₂ ↦ w r₁ r₂ t) hΛ
    have hfderiv : ContDiffOn ℝ 1 (fun θ' ↦ fderiv ℝ (fun r₁ ↦ w r₁ θ' t) l 1) Θ :=
      (hcd_left.comp (contDiffOn_const.prodMk contDiffOn_id) fun θ' hθ' ↦ ⟨hl, hθ'⟩).clm_apply
        contDiffOn_const
    exact (hfderiv.congr fun θ' _ ↦ by rw [← fderiv_apply_one_eq_deriv]).congr heq
  · intro θ' hθ'
    exact (hasDerivAt_weightIntegral_of_hasParamRegularity hJ hΛ (hw.regularity_lambda θ' hθ') hl).1
  · intro a b hab hsub
    have hl_sub : Set.Icc l l ⊆ Λ := fun x hx ↦ by
      rw [Set.mem_Icc] at hx
      rw [le_antisymm hx.2 hx.1]
      exact hl
    obtain ⟨m, hm_int, hm_bound⟩ := hw.exists_mixed_majorant l l a b le_rfl hab hl_sub hsub
    refine ⟨m, hm_int, ?_⟩
    filter_upwards [hm_bound, ae_restrict_mem hJ] with t ht_bd htJ θ' hθ'
    have hθ'Θ : θ' ∈ Θ := hsub hθ'
    have hdr_ev : (fun r ↦ lambdaKernel w l r t * w l r t) =ᶠ[𝓝 θ']
        fun r ↦ deriv (fun r₁ ↦ w r₁ r t) l := by
      filter_upwards [hΘ.mem_nhds hθ'Θ] with r hr
      have hdr :=
        differentiableAt_weight_of_hasParamRegularity hΛ (hw.regularity_lambda r hr) hl htJ
      exact (deriv_weight_eq_lambdaKernel_mul (hw.pos l hl r hr t htJ) hdr).symm
    rw [hdr_ev.deriv_eq, ← hw.deriv_deriv_weight_comm hΛ hΘ hl hθ'Θ htJ]
    exact ht_bd l ⟨le_rfl, le_rfl⟩ θ' hθ'

/-- Mixed log-derivative covariance identity (`HasDerivAt` form in $\theta$): when $K_\lambda$ is
independent of $\theta \in \Theta$, $\theta' \mapsto \partial_\lambda \log \Phi(\lambda, \theta')$
has derivative $\mathrm{Cov}_{P_\theta}(K_\lambda, L_\theta)$ at $\theta$. -/
theorem hasDerivAt_theta_deriv_lambda_log_weightIntegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) (hμJ : 0 < μ J) {Λ Θ : Set ℝ}
    (hΛ : IsOpen Λ) (hΘ : IsOpen Θ) {w : ℝ → ℝ → α → ℝ}
    (hw : HasMixedRegularity μ J Λ Θ w) {l θ : ℝ} (hl : l ∈ Λ) (hθ : θ ∈ Θ)
    (hk_indep : ∀ θ' ∈ Θ, ∀ t ∈ J, lambdaKernel w l θ' t = lambdaKernel w l θ t) :
    HasDerivAt (fun θ' ↦ deriv (fun l' ↦ Real.log (weightIntegral μ J w l' θ')) l)
      cov[lambdaKernel w l θ, thetaKernel w l θ; inducedLaw μ J w l θ] θ := by
  have hdom_K := hasDerivDomination_theta_lambdaKernel_mul_weight hJ hΛ hΘ hw hl
  have hK_diff : ∀ t ∈ J, DifferentiableAt ℝ (fun θ' ↦ lambdaKernel w l θ' t) θ := by
    intro t ht
    have hev : (fun θ' ↦ lambdaKernel w l θ' t) =ᶠ[𝓝 θ] fun _ ↦ lambdaKernel w l θ t := by
      filter_upwards [hΘ.mem_nhds hθ] with θ' hθ' using hk_indep θ' hθ' t ht
    exact (differentiableAt_const (lambdaKernel w l θ t)).congr_of_eventuallyEq hev
  have hdK_zero_ae :
      (fun t ↦ deriv (fun θ' ↦ lambdaKernel w l θ' t) θ) =ᵐ[inducedLaw μ J w l θ] 0 := by
    have hmem : ∀ᵐ t ∂(inducedLaw μ J w l θ), t ∈ J := by
      rw [ae_iff]; exact inducedLaw_compl_eq_zero hJ w l θ
    filter_upwards [hmem] with t ht
    have hev : (fun θ' ↦ lambdaKernel w l θ' t) =ᶠ[𝓝 θ] fun _ ↦ lambdaKernel w l θ t := by
      filter_upwards [hΘ.mem_nhds hθ] with θ' hθ' using hk_indep θ' hθ' t ht
    rw [Pi.zero_apply, hev.deriv_eq, deriv_const]
  have hK_int : Integrable (lambdaKernel w l θ) (inducedLaw μ J w l θ) :=
    integrable_lambdaKernel_inducedLaw hJ hμJ hΛ (hw.regularity_lambda θ hθ) hl
  have hdh_int : Integrable (fun t ↦ deriv (fun θ' ↦ lambdaKernel w l θ' t) θ)
      (inducedLaw μ J w l θ) :=
    (integrable_zero _ _ _).congr hdK_zero_ae.symm
  have hw_swap : HasParamRegularity μ J Θ (fun θ' t ↦ w l θ' t) := hw.regularity_theta l hl
  have hderiv := hasDerivAt_integral_inducedLaw (w := fun θ' _ t ↦ w l θ' t)
    hJ hμJ hΘ (θ := 0) hw_swap hdom_K hθ hK_diff hK_int hdh_int
  have hleft_eq : (fun θ' ↦ deriv (fun l' ↦ Real.log (weightIntegral μ J w l' θ')) l) =ᶠ[𝓝 θ]
      fun θ' ↦ ∫ t, lambdaKernel w l θ' t ∂(inducedLaw μ J w l θ') := by
    filter_upwards [hΘ.mem_nhds hθ] with θ' hθ'
    exact deriv_log_weightIntegral_eq_integral_lambdaKernel hJ hμJ hΛ
      (hw.regularity_lambda θ' hθ') hl
  have h0 : ∫ t, deriv (fun r ↦ lambdaKernel w l r t) θ ∂(inducedLaw μ J w l θ) +
      cov[lambdaKernel w l θ, thetaKernel w l θ; inducedLaw μ J w l θ] =
      cov[lambdaKernel w l θ, thetaKernel w l θ; inducedLaw μ J w l θ] := by
    rw [integral_congr_ae hdK_zero_ae, Pi.zero_def, integral_zero, zero_add]
  exact (hderiv.congr_of_eventuallyEq hleft_eq).congr_deriv h0

/-- Mixed log-derivative covariance identity ($\partial_\theta \partial_\lambda$ order): when
$K_\lambda$ is independent of $\theta \in \Theta$,
$\partial_\theta \partial_\lambda \log \Phi(\lambda, \theta) =
\mathrm{Cov}_{P_\theta}(K_\lambda, L_\theta)$. -/
theorem deriv_theta_deriv_lambda_log_weightIntegral_eq_covariance {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) (hμJ : 0 < μ J) {Λ Θ : Set ℝ}
    (hΛ : IsOpen Λ) (hΘ : IsOpen Θ) {w : ℝ → ℝ → α → ℝ}
    (hw : HasMixedRegularity μ J Λ Θ w) {l θ : ℝ} (hl : l ∈ Λ) (hθ : θ ∈ Θ)
    (hk_indep : ∀ θ' ∈ Θ, ∀ t ∈ J, lambdaKernel w l θ' t = lambdaKernel w l θ t) :
    deriv (fun θ' ↦ deriv (fun l' ↦ Real.log (weightIntegral μ J w l' θ')) l) θ =
      cov[lambdaKernel w l θ, thetaKernel w l θ; inducedLaw μ J w l θ] :=
  (hasDerivAt_theta_deriv_lambda_log_weightIntegral hJ hμJ hΛ hΘ hw hl hθ hk_indep).deriv

/-- Random-variable (`HasLaw`) form of the mixed log-derivative covariance identity. -/
theorem hasLaw_deriv_theta_deriv_lambda_log_weightIntegral_eq_covariance {α Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω] {P_amb : Measure Ω} {X : Ω → α}
    {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) (hμJ : 0 < μ J) {Λ Θ : Set ℝ}
    (hΛ : IsOpen Λ) (hΘ : IsOpen Θ) {w : ℝ → ℝ → α → ℝ}
    (hw : HasMixedRegularity μ J Λ Θ w) {l θ : ℝ} (hl : l ∈ Λ) (hθ : θ ∈ Θ)
    (hk_indep : ∀ θ' ∈ Θ, ∀ t ∈ J, lambdaKernel w l θ' t = lambdaKernel w l θ t)
    (hX : HasLaw X (inducedLaw μ J w l θ) P_amb) :
    deriv (fun θ' ↦ deriv (fun l' ↦ Real.log (weightIntegral μ J w l' θ')) l) θ =
      cov[fun v ↦ lambdaKernel w l θ (X v), fun v ↦ thetaKernel w l θ (X v); P_amb] := by
  have hK_int : Integrable (lambdaKernel w l θ) (inducedLaw μ J w l θ) :=
    integrable_lambdaKernel_inducedLaw hJ hμJ hΛ (hw.regularity_lambda θ hθ) hl
  have hL_int : Integrable (thetaKernel w l θ) (inducedLaw μ J w l θ) :=
    integrable_lambdaKernel_inducedLaw (w := fun θ' _ t ↦ w l θ' t) hJ hμJ hΘ
      (θ := 0) (hw.regularity_theta l hl) hθ
  have hcov_eq : cov[fun v ↦ lambdaKernel w l θ (X v), fun v ↦ thetaKernel w l θ (X v); P_amb] =
      cov[lambdaKernel w l θ, thetaKernel w l θ; inducedLaw μ J w l θ] := by
    have hcov := covariance_map_fun (Z := X) (μ := P_amb)
      (hX.map_eq ▸ hK_int.aestronglyMeasurable) (hX.map_eq ▸ hL_int.aestronglyMeasurable)
      hX.aemeasurable
    rw [hX.map_eq] at hcov
    exact hcov.symm
  rw [hcov_eq]
  exact deriv_theta_deriv_lambda_log_weightIntegral_eq_covariance hJ hμJ hΛ hΘ hw hl hθ hk_indep

private theorem hasDerivAt_theta_weightIntegral_of_hasMixedRegularity {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) {Λ Θ : Set ℝ}
    (hΘ : IsOpen Θ) {w : ℝ → ℝ → α → ℝ} (hw : HasMixedRegularity μ J Λ Θ w) {l θ : ℝ}
    (hl : l ∈ Λ) (hθ : θ ∈ Θ) :
    IntegrableOn (fun t ↦ thetaKernel w l θ t * w l θ t) J μ ∧
      HasDerivAt (fun r ↦ weightIntegral μ J w l r)
        (∫ t in J, thetaKernel w l θ t * w l θ t ∂μ) θ :=
  hasDerivAt_weightIntegral_of_hasParamRegularity (w := fun r _ t ↦ w l r t)
    hJ hΘ (hw.regularity_theta l hl) (θ := 0) hθ

private theorem hasDerivDomination_lambda_thetaKernel_mul_weight {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) {Λ Θ : Set ℝ}
    (hΛ : IsOpen Λ) (hΘ : IsOpen Θ) {w : ℝ → ℝ → α → ℝ}
    (hw : HasMixedRegularity μ J Λ Θ w) {θ : ℝ} (hθ : θ ∈ Θ) :
    HasDerivDomination μ J Λ (fun l' t ↦ thetaKernel w l' θ t * w l' θ t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have heq : EqOn (fun l' ↦ thetaKernel w l' θ t * w l' θ t)
        (fun l' ↦ deriv (fun r₂ ↦ w l' r₂ t) θ) Λ := fun l' hl' ↦ by
      have hdr := differentiableAt_weight_of_hasParamRegularity hΘ
        (hw.regularity_theta l' hl') hθ ht
      exact (deriv_weight_theta_eq_thetaKernel_mul (hw.pos l' hl' θ hθ t ht) hdr).symm
    have hcd_w : ContDiffOn ℝ 2 (Function.uncurry fun r₁ r₂ ↦ w r₁ r₂ t) (Λ ×ˢ Θ) :=
      hw.contDiffOn_weight ht
    have hcd_right : ContDiffOn ℝ 1
        (fun p : ℝ × ℝ ↦ fderiv ℝ (fun r₂ ↦ w p.1 r₂ t) p.2) (Λ ×ˢ Θ) :=
      hcd_w.fderiv_right (f := fun r₁ r₂ ↦ w r₁ r₂ t) hΘ
    have hfderiv : ContDiffOn ℝ 1 (fun l' ↦ fderiv ℝ (fun r₂ ↦ w l' r₂ t) θ 1) Λ :=
      (hcd_right.comp (contDiffOn_id.prodMk contDiffOn_const) fun l' hl' ↦ ⟨hl', hθ⟩).clm_apply
        contDiffOn_const
    exact (hfderiv.congr fun l' _ ↦ by rw [← fderiv_apply_one_eq_deriv]).congr heq
  · intro l' hl'
    exact (hasDerivAt_theta_weightIntegral_of_hasMixedRegularity hJ hΘ hw hl' hθ).1
  · intro a b hab hsub
    have hθ_sub : Set.Icc θ θ ⊆ Θ := fun x hx ↦ by
      rw [Set.mem_Icc] at hx
      rw [le_antisymm hx.2 hx.1]
      exact hθ
    obtain ⟨m, hm_int, hm_bound⟩ := hw.exists_mixed_majorant a b θ θ hab le_rfl hsub hθ_sub
    refine ⟨m, hm_int, ?_⟩
    filter_upwards [hm_bound, ae_restrict_mem hJ] with t ht_bd htJ l' hl'
    have hl'Λ : l' ∈ Λ := hsub hl'
    have hdr_ev : (fun r ↦ thetaKernel w r θ t * w r θ t) =ᶠ[𝓝 l']
        fun r ↦ deriv (fun r₂ ↦ w r r₂ t) θ := by
      filter_upwards [hΛ.mem_nhds hl'Λ] with r hr
      have hdr :=
        differentiableAt_weight_of_hasParamRegularity hΘ (hw.regularity_theta r hr) hθ htJ
      exact (deriv_weight_theta_eq_thetaKernel_mul (hw.pos r hr θ hθ t htJ) hdr).symm
    rw [hdr_ev.deriv_eq]
    exact ht_bd l' hl' θ ⟨le_rfl, le_rfl⟩

/-- Mixed log-derivative covariance identity ($\partial_\lambda \partial_\theta$ order): when
$K_{\lambda'}$ is independent of $\theta' \in \Theta$ on $\Lambda$,
$\partial_\lambda \partial_\theta \log \Phi(\lambda, \theta) =
\mathrm{Cov}_{P_\theta}(K_\lambda, L_\theta)$. -/
theorem deriv_lambda_deriv_theta_log_weightIntegral_eq_covariance {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) (hμJ : 0 < μ J) {Λ Θ : Set ℝ}
    (hΛ : IsOpen Λ) (hΘ : IsOpen Θ) {w : ℝ → ℝ → α → ℝ}
    (hw : HasMixedRegularity μ J Λ Θ w) {l θ : ℝ} (hl : l ∈ Λ) (hθ : θ ∈ Θ)
    (hk_indep : ∀ l' ∈ Λ, ∀ θ' ∈ Θ, ∀ t ∈ J, lambdaKernel w l' θ' t = lambdaKernel w l' θ t) :
    deriv (fun l' ↦ deriv (fun θ' ↦ Real.log (weightIntegral μ J w l' θ')) θ) l =
      cov[lambdaKernel w l θ, thetaKernel w l θ; inducedLaw μ J w l θ] := by
  have hdom_L := hasDerivDomination_lambda_thetaKernel_mul_weight hJ hΛ hΘ hw hθ
  have hL_diff : ∀ t ∈ J, DifferentiableAt ℝ (fun l' ↦ thetaKernel w l' θ t) l := by
    intro t ht
    have hcd_L : ContDiffOn ℝ 1 (fun l' ↦ thetaKernel w l' θ t) Λ := by
      have hcd_log : ContDiffOn ℝ ((1 : ℕ∞ω) + 1)
          (Function.uncurry fun r₁ r₂ ↦ Real.log (w r₁ r₂ t)) (Λ ×ˢ Θ) :=
        hw.contDiffOn_log t ht
      have hcd_right := hcd_log.fderiv_right (f := fun r₁ r₂ ↦ Real.log (w r₁ r₂ t)) hΘ
      have hfderiv : ContDiffOn ℝ 1
          (fun l' ↦ fderiv ℝ (fun r₂ ↦ Real.log (w l' r₂ t)) θ 1) Λ :=
        (hcd_right.comp (contDiffOn_id.prodMk contDiffOn_const) fun l' hl' ↦ ⟨hl', hθ⟩).clm_apply
          contDiffOn_const
      exact hfderiv.congr fun l' _ ↦ by rw [thetaKernel_def, ← fderiv_apply_one_eq_deriv]
    exact (hcd_L.differentiableOn one_ne_zero l hl).differentiableAt (hΛ.mem_nhds hl)
  have hdL_zero_ae :
      (fun t ↦ deriv (fun l' ↦ thetaKernel w l' θ t) l) =ᵐ[inducedLaw μ J w l θ] 0 := by
    have hmem : ∀ᵐ t ∂(inducedLaw μ J w l θ), t ∈ J := by
      rw [ae_iff]; exact inducedLaw_compl_eq_zero hJ w l θ
    filter_upwards [hmem] with t ht
    have hcomm := hw.deriv_theta_lambda_log_comm hΛ hΘ hl hθ ht
    have hk_ev : (fun r₂ ↦ lambdaKernel w l r₂ t) =ᶠ[𝓝 θ] fun _ ↦ lambdaKernel w l θ t := by
      filter_upwards [hΘ.mem_nhds hθ] with r₂ hr₂ using hk_indep l hl r₂ hr₂ t ht
    rw [Pi.zero_apply, hcomm, hk_ev.deriv_eq, deriv_const]
  have hL_int : Integrable (thetaKernel w l θ) (inducedLaw μ J w l θ) :=
    integrable_lambdaKernel_inducedLaw (w := fun r _ t ↦ w l r t) hJ hμJ hΘ
      (hw.regularity_theta l hl) (θ := 0) hθ
  have hdL_int : Integrable (fun t ↦ deriv (fun l' ↦ thetaKernel w l' θ t) l)
      (inducedLaw μ J w l θ) :=
    (integrable_zero _ _ _).congr hdL_zero_ae.symm
  have hderiv := deriv_integral_inducedLaw_eq_add_covariance hJ hμJ hΛ
    (hw.regularity_lambda θ hθ) hdom_L hl hL_diff hL_int hdL_int
  have hleft_eq : (fun l' ↦ deriv (fun θ' ↦ Real.log (weightIntegral μ J w l' θ')) θ) =ᶠ[𝓝 l]
      fun l' ↦ ∫ t, thetaKernel w l' θ t ∂(inducedLaw μ J w l' θ) := by
    filter_upwards [hΛ.mem_nhds hl] with l' hl'
    exact deriv_log_weightIntegral_eq_integral_lambdaKernel (w := fun r _ t ↦ w l' r t)
      hJ hμJ hΘ (hw.regularity_theta l' hl') (θ := 0) hθ
  rw [hleft_eq.deriv_eq, hderiv, integral_congr_ae hdL_zero_ae, Pi.zero_def, integral_zero,
    zero_add, covariance_comm]

private lemma twoKernel_prob_and_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {J : Set α} (hJ : MeasurableSet J) (hμJ : 0 < μ J) {Λ Θ : Set ℝ} (hΛ : IsOpen Λ)
    (hΘ : IsOpen Θ) {w : ℝ → ℝ → α → ℝ} (hw : HasMixedRegularity μ J Λ Θ w) {l θ : ℝ}
    (hl : l ∈ Λ) (hθ : θ ∈ Θ)
    (hk_indep : ∀ θ' ∈ Θ, ∀ t ∈ J, lambdaKernel w l θ' t = lambdaKernel w l θ t) :
    IsProbabilityMeasure (inducedLaw μ J w l θ) ∧
      Integrable (lambdaKernel w l θ) (inducedLaw μ J w l θ) ∧
      Integrable (thetaKernel w l θ) (inducedLaw μ J w l θ) ∧
      Integrable (fun t ↦ lambdaKernel w l θ t * thetaKernel w l θ t)
        (inducedLaw μ J w l θ) := by
  have hΦ := weightIntegral_pos_of_hasParamRegularity hJ hμJ (hw.regularity_lambda θ hθ) hl
  refine ⟨isProbabilityMeasure_inducedLaw hJ ((hw.regularity_lambda θ hθ).integrableOn l hl) hΦ
      (fun t ht ↦ (hw.pos l hl θ hθ t ht).le),
    integrable_lambdaKernel_inducedLaw hJ hμJ hΛ (hw.regularity_lambda θ hθ) hl,
    integrable_lambdaKernel_inducedLaw (w := fun r _ t ↦ w l r t) hJ hμJ hΘ
      (hw.regularity_theta l hl) (θ := 0) hθ,
    integrable_lambdaKernel_mul_thetaKernel hJ hμJ hΛ hΘ hw hl hθ hk_indep⟩

/-- Two-Kernel Sign Rule ($\partial_\theta \partial_\lambda$ order): when $K_\lambda$ is
independent of $\theta \in \Theta$ and $K_\lambda, L_\theta$ are monotone or antitone on $J$,
$\varepsilon_K\,\varepsilon_L\,\partial_\theta \partial_\lambda \log \Phi(\lambda, \theta) \ge 0$.
-/
theorem twoKernel_sign_rule {α : Type*} [LinearOrder α] [MeasurableSpace α]
    {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) (hμJ : 0 < μ J) {Λ Θ : Set ℝ}
    (hΛ : IsOpen Λ) (hΘ : IsOpen Θ) {w : ℝ → ℝ → α → ℝ} (hw : HasMixedRegularity μ J Λ Θ w)
    {l θ : ℝ} (hl : l ∈ Λ) (hθ : θ ∈ Θ)
    (hk_indep : ∀ θ' ∈ Θ, ∀ t ∈ J, lambdaKernel w l θ' t = lambdaKernel w l θ t)
    (hk_mono : MonotoneOn (lambdaKernel w l θ) J ∨ AntitoneOn (lambdaKernel w l θ) J)
    (hl_mono : MonotoneOn (thetaKernel w l θ) J ∨ AntitoneOn (thetaKernel w l θ) J) :
    0 ≤ monotonicitySignOn J (lambdaKernel w l θ) * monotonicitySignOn J (thetaKernel w l θ) *
      deriv (fun θ' ↦ deriv (fun l' ↦ Real.log (weightIntegral μ J w l' θ')) l) θ := by
  obtain ⟨hprob, hK_int, hL_int, hKL_int⟩ :=
    twoKernel_prob_and_integrable hJ hμJ hΛ hΘ hw hl hθ hk_indep
  rw [deriv_theta_deriv_lambda_log_weightIntegral_eq_covariance hJ hμJ hΛ hΘ hw hl hθ hk_indep]
  exact chebyshev_covariance_nonneg (inducedLaw_compl_eq_zero hJ w l θ) hK_int hL_int hKL_int
    hk_mono hl_mono

/-- Two-Kernel Sign Rule ($\partial_\lambda \partial_\theta$ order): when $K_{\lambda'}$ is
independent of $\theta' \in \Theta$ across $\Lambda$ and $K_\lambda, L_\theta$ are monotone or
antitone on $J$, $\varepsilon_K\,\varepsilon_L\,\partial_\lambda \partial_\theta \log \Phi(\lambda,
\theta) \ge 0$. -/
theorem twoKernel_sign_rule_symm {α : Type*} [LinearOrder α] [MeasurableSpace α]
    {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) (hμJ : 0 < μ J) {Λ Θ : Set ℝ}
    (hΛ : IsOpen Λ) (hΘ : IsOpen Θ) {w : ℝ → ℝ → α → ℝ} (hw : HasMixedRegularity μ J Λ Θ w)
    {l θ : ℝ} (hl : l ∈ Λ) (hθ : θ ∈ Θ)
    (hk_indep : ∀ l' ∈ Λ, ∀ θ' ∈ Θ, ∀ t ∈ J, lambdaKernel w l' θ' t = lambdaKernel w l' θ t)
    (hk_mono : MonotoneOn (lambdaKernel w l θ) J ∨ AntitoneOn (lambdaKernel w l θ) J)
    (hl_mono : MonotoneOn (thetaKernel w l θ) J ∨ AntitoneOn (thetaKernel w l θ) J) :
    0 ≤ monotonicitySignOn J (lambdaKernel w l θ) * monotonicitySignOn J (thetaKernel w l θ) *
      deriv (fun l' ↦ deriv (fun θ' ↦ Real.log (weightIntegral μ J w l' θ')) θ) l := by
  obtain ⟨hprob, hK_int, hL_int, hKL_int⟩ :=
    twoKernel_prob_and_integrable hJ hμJ hΛ hΘ hw hl hθ (hk_indep l hl)
  rw [deriv_lambda_deriv_theta_log_weightIntegral_eq_covariance hJ hμJ hΛ hΘ hw hl hθ hk_indep]
  exact chebyshev_covariance_nonneg (inducedLaw_compl_eq_zero hJ w l θ) hK_int hL_int hKL_int
    hk_mono hl_mono

/-- Strict Two-Kernel Sign Rule: when both kernels are strictly monotone (or strictly antitone) on
$J$ and the induced law $P_\theta$ has at least two support points, the mixed log-derivative sign
inequality is strict. -/
theorem twoKernel_sign_rule_strict {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderTopology α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α]
    {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) (hμJ : 0 < μ J) {Λ Θ : Set ℝ}
    (hΛ : IsOpen Λ) (hΘ : IsOpen Θ) {w : ℝ → ℝ → α → ℝ} (hw : HasMixedRegularity μ J Λ Θ w)
    {l θ : ℝ} (hl : l ∈ Λ) (hθ : θ ∈ Θ)
    (hk_indep : ∀ θ' ∈ Θ, ∀ t ∈ J, lambdaKernel w l θ' t = lambdaKernel w l θ t)
    (hk_strict : StrictMonoOn (lambdaKernel w l θ) J ∨ StrictAntiOn (lambdaKernel w l θ) J)
    (hl_strict : StrictMonoOn (thetaKernel w l θ) J ∨ StrictAntiOn (thetaKernel w l θ) J)
    (hsupp : (inducedLaw μ J w l θ).support.Nontrivial) :
    0 < monotonicitySignOn J (lambdaKernel w l θ) * monotonicitySignOn J (thetaKernel w l θ) *
      deriv (fun θ' ↦ deriv (fun l' ↦ Real.log (weightIntegral μ J w l' θ')) l) θ := by
  obtain ⟨hprob, hK_int, hL_int, hKL_int⟩ :=
    twoKernel_prob_and_integrable hJ hμJ hΛ hΘ hw hl hθ hk_indep
  rw [deriv_theta_deriv_lambda_log_weightIntegral_eq_covariance hJ hμJ hΛ hΘ hw hl hθ hk_indep]
  exact chebyshev_covariance_pos hJ (inducedLaw_compl_eq_zero hJ w l θ) hK_int hL_int hKL_int
    hk_strict hl_strict hsupp

/-- Equality criterion in the Two-Kernel Sign Rule: under strict
monotonicity of $K_\lambda$ and $L_\theta$ on $J$, the mixed derivative vanishes if and only if
the induced law $P_\theta$ is concentrated on a single point of $J$. -/
theorem twoKernel_sign_rule_eq_zero_iff {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderTopology α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α]
    {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) (hμJ : 0 < μ J) {Λ Θ : Set ℝ}
    (hΛ : IsOpen Λ) (hΘ : IsOpen Θ) {w : ℝ → ℝ → α → ℝ} (hw : HasMixedRegularity μ J Λ Θ w)
    {l θ : ℝ} (hl : l ∈ Λ) (hθ : θ ∈ Θ)
    (hk_indep : ∀ θ' ∈ Θ, ∀ t ∈ J, lambdaKernel w l θ' t = lambdaKernel w l θ t)
    (hk_strict : StrictMonoOn (lambdaKernel w l θ) J ∨ StrictAntiOn (lambdaKernel w l θ) J)
    (hl_strict : StrictMonoOn (thetaKernel w l θ) J ∨ StrictAntiOn (thetaKernel w l θ) J) :
    deriv (fun θ' ↦ deriv (fun l' ↦ Real.log (weightIntegral μ J w l' θ')) l) θ = 0 ↔
      ∃ c ∈ J, (fun t : α ↦ t) =ᵐ[inducedLaw μ J w l θ] Function.const α c := by
  let P := inducedLaw μ J w l θ
  obtain ⟨hprob, hK_int, hL_int, hKL_int⟩ :=
    twoKernel_prob_and_integrable hJ hμJ hΛ hΘ hw hl hθ hk_indep
  constructor
  · intro hd0
    have hnsupp : ¬ P.support.Nontrivial := by
      intro hsupp
      have hpos := twoKernel_sign_rule_strict hJ hμJ hΛ hΘ hw hl hθ hk_indep
        hk_strict hl_strict hsupp
      rw [hd0, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    have hP_ne : P ≠ 0 := by
      intro h0
      have h1 := measure_univ (μ := P)
      simp [h0] at h1
    obtain ⟨c, hc⟩ := Measure.nonempty_support hP_ne
    have hsub : P.support ⊆ ({c} : Set α) := fun t ht ↦ by
      by_contra htc
      exact hnsupp ⟨t, ht, c, hc, htc⟩
    have hPc : P ({c} : Set α)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr hsub) Measure.measure_compl_support
    have hae : (fun t : α ↦ t) =ᵐ[P] Function.const α c := by
      rw [Filter.EventuallyEq, ae_iff]
      exact hPc
    have hcJ : c ∈ J := by
      by_contra hcJ
      have hPJ : P J = 0 :=
        measure_mono_null (show J ⊆ ({c} : Set α)ᶜ from fun t ht htc ↦ hcJ (htc ▸ ht)) hPc
      have hP_univ : P Set.univ = 0 := by
        have huniv : Set.univ ⊆ J ∪ Jᶜ := fun _ _ ↦ em _
        exact le_antisymm ((measure_mono huniv).trans ((measure_union_le J Jᶜ).trans
          (by rw [hPJ, inducedLaw_compl_eq_zero hJ w l θ, add_zero]))) bot_le
      have h1 := measure_univ (μ := P)
      rw [hP_univ] at h1
      exact zero_ne_one h1
    exact ⟨c, hcJ, hae⟩
  · rintro ⟨c, _, hae⟩
    rw [deriv_theta_deriv_lambda_log_weightIntegral_eq_covariance hJ hμJ hΛ hΘ hw hl hθ hk_indep]
    have hPc : P ({c} : Set α)ᶜ = 0 := by
      rw [Filter.EventuallyEq, ae_iff] at hae
      exact hae
    have h2 := two_mul_covariance_eq_integral_prod P hK_int hL_int hKL_int
    have hP2 : (P.prod P) (({c} : Set α) ×ˢ ({c} : Set α))ᶜ = 0 := by
      have hsub : (({c} : Set α) ×ˢ ({c} : Set α))ᶜ =
          (({c} : Set α)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({c} : Set α)ᶜ) := by
        ext ⟨x, y⟩
        simp only [mem_compl_iff, mem_prod, not_and, mem_union, mem_univ, and_true, true_and]
        tauto
      rw [hsub]
      exact measure_union_null (by rw [Measure.prod_prod, hPc, zero_mul])
        (by rw [Measure.prod_prod, hPc, mul_zero])
    have hae_prod : (fun z : α × α ↦
        (lambdaKernel w l θ z.1 - lambdaKernel w l θ z.2) *
          (thetaKernel w l θ z.1 - thetaKernel w l θ z.2)) =ᵐ[P.prod P] 0 := by
      have hmem : ∀ᵐ z ∂(P.prod P), z ∈ ({c} : Set α) ×ˢ ({c} : Set α) := by
        rw [ae_iff]; exact hP2
      filter_upwards [hmem] with ⟨x, y⟩ ⟨hx, hy⟩
      have hx' : x = c := hx
      have hy' : y = c := hy
      dsimp only [Pi.zero_apply]
      rw [hx', hy', sub_self, zero_mul]
    rw [integral_congr_ae hae_prod, Pi.zero_def, integral_zero] at h2
    linarith

private theorem covariance_eq_zero_of_monotonicitySignOn_eq_zero {α : Type*} [LinearOrder α]
    [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P] {J : Set α} (hP : P Jᶜ = 0)
    {f g : α → ℝ} (hf_int : Integrable f P) (hg_int : Integrable g P)
    (hfg_int : Integrable (fun x ↦ f x * g x) P)
    (hf : MonotoneOn f J ∨ AntitoneOn f J) (hf0 : monotonicitySignOn J f = 0) :
    cov[f, g; P] = 0 := by
  have hconst : ∀ x ∈ J, ∀ y ∈ J, f x = f y := by
    have heqv := monotonicitySignOn_eq_zero_iff.mp hf0
    have ⟨hm, ha⟩ : MonotoneOn f J ∧ AntitoneOn f J := by
      rcases hf with h | h
      · exact ⟨h, heqv.mp h⟩
      · exact ⟨heqv.mpr h, h⟩
    intro x hx y hy
    rcases le_total x y with hxy | hyx
    · exact le_antisymm (hm hx hy hxy) (ha hx hy hxy)
    · exact le_antisymm (ha hy hx hyx) (hm hy hx hyx)
  have h2 := two_mul_covariance_eq_integral_prod P hf_int hg_int hfg_int
  have hP2 : (P.prod P) (J ×ˢ J)ᶜ = 0 := by
    have hsub : (J ×ˢ J)ᶜ = (Jᶜ ×ˢ univ) ∪ (univ ×ˢ Jᶜ) := by
      ext ⟨x, y⟩
      simp only [mem_compl_iff, mem_prod, not_and, mem_union, mem_univ, and_true, true_and]; tauto
    rw [hsub]
    exact measure_union_null (by rw [Measure.prod_prod, hP, zero_mul])
      (by rw [Measure.prod_prod, hP, mul_zero])
  have hae : (fun z : α × α ↦ (f z.1 - f z.2) * (g z.1 - g z.2)) =ᵐ[P.prod P] 0 := by
    have hmem : ∀ᵐ z ∂(P.prod P), z ∈ J ×ˢ J := by rw [ae_iff]; exact hP2
    filter_upwards [hmem] with ⟨x, y⟩ ⟨hx, hy⟩
    simp [hconst x hx y hy]
  rw [integral_congr_ae hae, Pi.zero_def, integral_zero] at h2
  linarith

private theorem covariance_signed_of_monotoneOn {α : Type*} [LinearOrder α] [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P] {J : Set α} (hP : P Jᶜ = 0) {f g : α → ℝ}
    (hf_int : Integrable f P) (hg_int : Integrable g P)
    (hfg_int : Integrable (fun x ↦ f x * g x) P)
    (hf : MonotoneOn f J ∨ AntitoneOn f J) (hg : MonotoneOn g J ∨ AntitoneOn g J) :
    (0 ≤ monotonicitySignOn J f * monotonicitySignOn J g → 0 ≤ cov[f, g; P]) ∧
      (monotonicitySignOn J f * monotonicitySignOn J g ≤ 0 → cov[f, g; P] ≤ 0) := by
  have hcheb := chebyshev_covariance_nonneg hP hf_int hg_int hfg_int hf hg
  have hcov_comm : cov[f, g; P] = cov[g, f; P] := covariance_comm f g
  refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
  · by_cases hf0 : monotonicitySignOn J f = 0
    · exact (covariance_eq_zero_of_monotonicitySignOn_eq_zero hP hf_int hg_int hfg_int hf hf0).ge
    by_cases hg0 : monotonicitySignOn J g = 0
    · have hc0 := covariance_eq_zero_of_monotonicitySignOn_eq_zero hP hg_int hf_int
        (hfg_int.congr (ae_of_all _ fun _ ↦ mul_comm _ _)) hg hg0
      rw [hcov_comm, hc0]
    have hpos : 0 < monotonicitySignOn J f * monotonicitySignOn J g :=
      lt_of_le_of_ne hs (Ne.symm (mul_ne_zero hf0 hg0))
    exact nonneg_of_mul_nonneg_right hcheb hpos
  · by_cases hf0 : monotonicitySignOn J f = 0
    · exact (covariance_eq_zero_of_monotonicitySignOn_eq_zero hP hf_int hg_int hfg_int hf hf0).le
    by_cases hg0 : monotonicitySignOn J g = 0
    · have hc0 := covariance_eq_zero_of_monotonicitySignOn_eq_zero hP hg_int hf_int
        (hfg_int.congr (ae_of_all _ fun _ ↦ mul_comm _ _)) hg hg0
      rw [hcov_comm, hc0]
    have hneg : monotonicitySignOn J f * monotonicitySignOn J g < 0 :=
      lt_of_le_of_ne hs (mul_ne_zero hf0 hg0)
    by_contra! hgt
    have : monotonicitySignOn J f * monotonicitySignOn J g * cov[f, g; P] < 0 :=
      mul_neg_of_neg_of_pos hneg hgt
    linarith

private theorem exists_mid_log_determinant_eq_mul_covariance {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) (hμJ : 0 < μ J) {Λ Θ : Set ℝ}
    (hΛ : IsOpen Λ) (hΛconv : Convex ℝ Λ) (hΘ : IsOpen Θ) (hΘconv : Convex ℝ Θ)
    {w : ℝ → ℝ → α → ℝ} (hw : HasMixedRegularity μ J Λ Θ w)
    (hk_indep : ∀ l ∈ Λ, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ t ∈ J,
      lambdaKernel w l θ₁ t = lambdaKernel w l θ₂ t)
    {l₁ l₂ θ₁ θ₂ : ℝ} (hl₁ : l₁ ∈ Λ) (hl₂ : l₂ ∈ Λ) (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ)
    (hl_lt : l₁ < l₂) (hθ_lt : θ₁ < θ₂) :
    ∃ l ∈ Set.Ioo l₁ l₂, ∃ θ ∈ Set.Ioo θ₁ θ₂,
      Real.log (weightIntegral μ J w l₂ θ₂ * weightIntegral μ J w l₁ θ₁ /
          (weightIntegral μ J w l₁ θ₂ * weightIntegral μ J w l₂ θ₁)) =
        (l₂ - l₁) * (θ₂ - θ₁) *
          cov[lambdaKernel w l θ, thetaKernel w l θ; inducedLaw μ J w l θ] := by
  let g : ℝ → ℝ := fun r ↦ Real.log (weightIntegral μ J w r θ₂ / weightIntegral μ J w r θ₁)
  let g' : ℝ → ℝ := fun r ↦
    deriv (fun l' ↦ Real.log (weightIntegral μ J w l' θ₂)) r -
      deriv (fun l' ↦ Real.log (weightIntegral μ J w l' θ₁)) r
  have hsub_Λ : Set.Icc l₁ l₂ ⊆ Λ := hΛconv.ordConnected.out hl₁ hl₂
  have hsub_Θ : Set.Icc θ₁ θ₂ ⊆ Θ := hΘconv.ordConnected.out hθ₁ hθ₂
  have hg_deriv : ∀ r ∈ Set.Icc l₁ l₂, HasDerivAt g (g' r) r := by
    intro r hr
    have hrΛ : r ∈ Λ := hsub_Λ hr
    have hd₂ := hasDerivAt_log_weightIntegral hJ hμJ hΛ (hw.regularity_lambda θ₂ hθ₂) hrΛ
    have hd₁ := hasDerivAt_log_weightIntegral hJ hμJ hΛ (hw.regularity_lambda θ₁ hθ₁) hrΛ
    have hlog_eq : g =ᶠ[𝓝 r]
        fun s ↦ Real.log (weightIntegral μ J w s θ₂) -
          Real.log (weightIntegral μ J w s θ₁) := by
      filter_upwards [hΛ.mem_nhds hrΛ] with s hs
      exact Real.log_div
        (weightIntegral_pos_of_hasParamRegularity hJ hμJ (hw.regularity_lambda θ₂ hθ₂) hs).ne'
        (weightIntegral_pos_of_hasParamRegularity hJ hμJ (hw.regularity_lambda θ₁ hθ₁) hs).ne'
    have hd_sub := (hd₂.fun_sub hd₁).congr_of_eventuallyEq hlog_eq
    refine hd_sub.congr_deriv ?_
    dsimp only [g']
    rw [deriv_log_weightIntegral_eq_integral_lambdaKernel hJ hμJ hΛ
      (hw.regularity_lambda θ₂ hθ₂) hrΛ,
      deriv_log_weightIntegral_eq_integral_lambdaKernel hJ hμJ hΛ
        (hw.regularity_lambda θ₁ hθ₁) hrΛ]
  obtain ⟨l, hl_mem, hl_slope⟩ := exists_hasDerivAt_eq_slope g g' hl_lt
    (fun r hr ↦ (hg_deriv r hr).continuousAt.continuousWithinAt)
    (fun r hr ↦ hg_deriv r ⟨hr.1.le, hr.2.le⟩)
  have hlΛ : l ∈ Λ := hsub_Λ ⟨hl_mem.1.le, hl_mem.2.le⟩
  let f : ℝ → ℝ := fun θ' ↦ deriv (fun l' ↦ Real.log (weightIntegral μ J w l' θ')) l
  let f' : ℝ → ℝ := fun θ' ↦
    cov[lambdaKernel w l θ', thetaKernel w l θ'; inducedLaw μ J w l θ']
  have hf_deriv : ∀ θ' ∈ Set.Icc θ₁ θ₂, HasDerivAt f (f' θ') θ' := fun θ' hθ' ↦
    hasDerivAt_theta_deriv_lambda_log_weightIntegral hJ hμJ hΛ hΘ hw hlΛ (hsub_Θ hθ')
      (fun θ'' hθ'' t ht ↦ hk_indep l hlΛ θ'' hθ'' θ' (hsub_Θ hθ') t ht)
  obtain ⟨θ, hθ_mem, hθ_slope⟩ := exists_hasDerivAt_eq_slope f f' hθ_lt
    (fun θ' hθ' ↦ (hf_deriv θ' hθ').continuousAt.continuousWithinAt)
    (fun θ' hθ' ↦ hf_deriv θ' ⟨hθ'.1.le, hθ'.2.le⟩)
  have hdiff_l : l₂ - l₁ ≠ 0 := sub_ne_zero.mpr hl_lt.ne'
  have hdiff_θ : θ₂ - θ₁ ≠ 0 := sub_ne_zero.mpr hθ_lt.ne'
  have hlog_comb : g l₂ - g l₁ =
      Real.log (weightIntegral μ J w l₂ θ₂ * weightIntegral μ J w l₁ θ₁ /
        (weightIntegral μ J w l₁ θ₂ * weightIntegral μ J w l₂ θ₁)) := by
    have h22 :=
      (weightIntegral_pos_of_hasParamRegularity hJ hμJ (hw.regularity_lambda θ₂ hθ₂) hl₂).ne'
    have h21 :=
      (weightIntegral_pos_of_hasParamRegularity hJ hμJ (hw.regularity_lambda θ₁ hθ₁) hl₂).ne'
    have h12 :=
      (weightIntegral_pos_of_hasParamRegularity hJ hμJ (hw.regularity_lambda θ₂ hθ₂) hl₁).ne'
    have h11 :=
      (weightIntegral_pos_of_hasParamRegularity hJ hμJ (hw.regularity_lambda θ₁ hθ₁) hl₁).ne'
    dsimp [g]
    rw [← Real.log_div (div_ne_zero h22 h21) (div_ne_zero h12 h11)]
    congr 1
    field_simp [h22, h21, h12, h11]
  refine ⟨l, hl_mem, θ, hθ_mem, ?_⟩
  rw [← hlog_comb]
  rw [eq_div_iff hdiff_l] at hl_slope
  rw [eq_div_iff hdiff_θ] at hθ_slope
  change f' θ * (θ₂ - θ₁) = f θ₂ - f θ₁ at hθ_slope
  change (f θ₂ - f θ₁) * (l₂ - l₁) = g l₂ - g l₁ at hl_slope
  rw [← hl_slope, ← hθ_slope]
  dsimp [f']
  ring

private lemma twoKernel_det_pos_pair {α : Type*} [MeasurableSpace α] {μ : Measure α} {J : Set α}
    (hJ : MeasurableSet J) (hμJ : 0 < μ J) {Λ Θ : Set ℝ} {w : ℝ → ℝ → α → ℝ}
    (hw : HasMixedRegularity μ J Λ Θ w) {l₁ l₂ θ₁ θ₂ : ℝ} (hl₁ : l₁ ∈ Λ) (hl₂ : l₂ ∈ Λ)
    (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) :
    0 < weightIntegral μ J w l₂ θ₂ * weightIntegral μ J w l₁ θ₁ ∧
      0 < weightIntegral μ J w l₁ θ₂ * weightIntegral μ J w l₂ θ₁ :=
  ⟨mul_pos
      (weightIntegral_pos_of_hasParamRegularity hJ hμJ (hw.regularity_lambda θ₂ hθ₂) hl₂)
      (weightIntegral_pos_of_hasParamRegularity hJ hμJ (hw.regularity_lambda θ₁ hθ₁) hl₁),
    mul_pos
      (weightIntegral_pos_of_hasParamRegularity hJ hμJ (hw.regularity_lambda θ₂ hθ₂) hl₁)
      (weightIntegral_pos_of_hasParamRegularity hJ hμJ (hw.regularity_lambda θ₁ hθ₁) hl₂)⟩

/-- Two-kernel determinantal inequality (log-supermodular case): when both kernels have the same
monotone orientation ($\varepsilon_K \varepsilon_L \ge 0$), $\Phi$ is log-supermodular:
$\Phi(\lambda_2, \theta_2)\,\Phi(\lambda_1, \theta_1) \ge
\Phi(\lambda_1, \theta_2)\,\Phi(\lambda_2, \theta_1)$ for $\lambda_1 \le \lambda_2$ and
$\theta_1 \le \theta_2$. -/
theorem twoKernel_determinant_logSupermodular {α : Type*} [LinearOrder α] [MeasurableSpace α]
    {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) (hμJ : 0 < μ J) {Λ Θ : Set ℝ}
    (hΛ : IsOpen Λ) (hΛconv : Convex ℝ Λ) (hΘ : IsOpen Θ) (hΘconv : Convex ℝ Θ)
    {w : ℝ → ℝ → α → ℝ} (hw : HasMixedRegularity μ J Λ Θ w)
    (hk_indep : ∀ l ∈ Λ, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ t ∈ J,
      lambdaKernel w l θ₁ t = lambdaKernel w l θ₂ t)
    (hk_mono : ∀ l ∈ Λ, ∀ θ ∈ Θ, MonotoneOn (lambdaKernel w l θ) J ∨
      AntitoneOn (lambdaKernel w l θ) J)
    (hl_mono : ∀ l ∈ Λ, ∀ θ ∈ Θ, MonotoneOn (thetaKernel w l θ) J ∨
      AntitoneOn (thetaKernel w l θ) J)
    (hsign : ∀ l ∈ Λ, ∀ θ ∈ Θ,
      0 ≤ monotonicitySignOn J (lambdaKernel w l θ) * monotonicitySignOn J (thetaKernel w l θ))
    {l₁ l₂ θ₁ θ₂ : ℝ} (hl₁ : l₁ ∈ Λ) (hl₂ : l₂ ∈ Λ) (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ)
    (hl_le : l₁ ≤ l₂) (hθ_le : θ₁ ≤ θ₂) :
    weightIntegral μ J w l₁ θ₂ * weightIntegral μ J w l₂ θ₁ ≤
      weightIntegral μ J w l₂ θ₂ * weightIntegral μ J w l₁ θ₁ := by
  rcases eq_or_lt_of_le hl_le with rfl | hl_lt
  · simp [mul_comm]
  rcases eq_or_lt_of_le hθ_le with rfl | hθ_lt
  · simp [mul_comm]
  obtain ⟨l, hl_mem, θ, hθ_mem, hlog⟩ := exists_mid_log_determinant_eq_mul_covariance
    hJ hμJ hΛ hΛconv hΘ hΘconv hw hk_indep hl₁ hl₂ hθ₁ hθ₂ hl_lt hθ_lt
  have hlΛ : l ∈ Λ := hΛconv.ordConnected.out hl₁ hl₂ ⟨hl_mem.1.le, hl_mem.2.le⟩
  have hθΘ : θ ∈ Θ := hΘconv.ordConnected.out hθ₁ hθ₂ ⟨hθ_mem.1.le, hθ_mem.2.le⟩
  obtain ⟨_, hK_int, hL_int, hKL_int⟩ := twoKernel_prob_and_integrable hJ hμJ hΛ hΘ hw hlΛ hθΘ
    (fun θ' hθ' t ht ↦ hk_indep l hlΛ θ' hθ' θ hθΘ t ht)
  have hcov_nn : 0 ≤ cov[lambdaKernel w l θ, thetaKernel w l θ; inducedLaw μ J w l θ] :=
    (covariance_signed_of_monotoneOn (inducedLaw_compl_eq_zero hJ w l θ) hK_int hL_int hKL_int
      (hk_mono l hlΛ θ hθΘ) (hl_mono l hlΛ θ hθΘ)).1 (hsign l hlΛ θ hθΘ)
  have hlog_nn : 0 ≤ Real.log (weightIntegral μ J w l₂ θ₂ * weightIntegral μ J w l₁ θ₁ /
      (weightIntegral μ J w l₁ θ₂ * weightIntegral μ J w l₂ θ₁)) := by
    rw [hlog]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hl_lt.le) (sub_nonneg.mpr hθ_lt.le)) hcov_nn
  obtain ⟨hnum_pos, hden_pos⟩ := twoKernel_det_pos_pair hJ hμJ hw hl₁ hl₂ hθ₁ hθ₂
  exact (one_le_div hden_pos).mp ((Real.log_nonneg_iff (div_pos hnum_pos hden_pos)).mp hlog_nn)

/-- Two-kernel determinantal inequality (log-submodular case): when both kernels have opposite
monotone orientations ($\varepsilon_K \varepsilon_L \le 0$), $\Phi$ is log-submodular:
$\Phi(\lambda_2, \theta_2)\,\Phi(\lambda_1, \theta_1) \le
\Phi(\lambda_1, \theta_2)\,\Phi(\lambda_2, \theta_1)$ for $\lambda_1 \le \lambda_2$ and
$\theta_1 \le \theta_2$. -/
theorem twoKernel_determinant_logSubmodular {α : Type*} [LinearOrder α] [MeasurableSpace α]
    {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) (hμJ : 0 < μ J) {Λ Θ : Set ℝ}
    (hΛ : IsOpen Λ) (hΛconv : Convex ℝ Λ) (hΘ : IsOpen Θ) (hΘconv : Convex ℝ Θ)
    {w : ℝ → ℝ → α → ℝ} (hw : HasMixedRegularity μ J Λ Θ w)
    (hk_indep : ∀ l ∈ Λ, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ t ∈ J,
      lambdaKernel w l θ₁ t = lambdaKernel w l θ₂ t)
    (hk_mono : ∀ l ∈ Λ, ∀ θ ∈ Θ, MonotoneOn (lambdaKernel w l θ) J ∨
      AntitoneOn (lambdaKernel w l θ) J)
    (hl_mono : ∀ l ∈ Λ, ∀ θ ∈ Θ, MonotoneOn (thetaKernel w l θ) J ∨
      AntitoneOn (thetaKernel w l θ) J)
    (hsign : ∀ l ∈ Λ, ∀ θ ∈ Θ,
      monotonicitySignOn J (lambdaKernel w l θ) * monotonicitySignOn J (thetaKernel w l θ) ≤ 0)
    {l₁ l₂ θ₁ θ₂ : ℝ} (hl₁ : l₁ ∈ Λ) (hl₂ : l₂ ∈ Λ) (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ)
    (hl_le : l₁ ≤ l₂) (hθ_le : θ₁ ≤ θ₂) :
    weightIntegral μ J w l₂ θ₂ * weightIntegral μ J w l₁ θ₁ ≤
      weightIntegral μ J w l₁ θ₂ * weightIntegral μ J w l₂ θ₁ := by
  rcases eq_or_lt_of_le hl_le with rfl | hl_lt
  · simp [mul_comm]
  rcases eq_or_lt_of_le hθ_le with rfl | hθ_lt
  · simp [mul_comm]
  obtain ⟨l, hl_mem, θ, hθ_mem, hlog⟩ := exists_mid_log_determinant_eq_mul_covariance
    hJ hμJ hΛ hΛconv hΘ hΘconv hw hk_indep hl₁ hl₂ hθ₁ hθ₂ hl_lt hθ_lt
  have hlΛ : l ∈ Λ := hΛconv.ordConnected.out hl₁ hl₂ ⟨hl_mem.1.le, hl_mem.2.le⟩
  have hθΘ : θ ∈ Θ := hΘconv.ordConnected.out hθ₁ hθ₂ ⟨hθ_mem.1.le, hθ_mem.2.le⟩
  obtain ⟨_, hK_int, hL_int, hKL_int⟩ := twoKernel_prob_and_integrable hJ hμJ hΛ hΘ hw hlΛ hθΘ
    (fun θ' hθ' t ht ↦ hk_indep l hlΛ θ' hθ' θ hθΘ t ht)
  have hcov_np : cov[lambdaKernel w l θ, thetaKernel w l θ; inducedLaw μ J w l θ] ≤ 0 :=
    (covariance_signed_of_monotoneOn (inducedLaw_compl_eq_zero hJ w l θ) hK_int hL_int hKL_int
      (hk_mono l hlΛ θ hθΘ) (hl_mono l hlΛ θ hθΘ)).2 (hsign l hlΛ θ hθΘ)
  have hlog_np : Real.log (weightIntegral μ J w l₂ θ₂ * weightIntegral μ J w l₁ θ₁ /
      (weightIntegral μ J w l₁ θ₂ * weightIntegral μ J w l₂ θ₁)) ≤ 0 := by
    rw [hlog]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (sub_nonneg.mpr hl_lt.le) (sub_nonneg.mpr hθ_lt.le)) hcov_np
  obtain ⟨hnum_pos, hden_pos⟩ := twoKernel_det_pos_pair hJ hμJ hw hl₁ hl₂ hθ₁ hθ₂
  exact (div_le_one hden_pos).mp
    (Real.log_nonpos_iff (div_pos hnum_pos hden_pos).le |>.mp hlog_np)

/-- Signed two-kernel $2 \times 2$ determinant inequality: if the kernels are monotone or antitone
on $J$ with uniform directional signs $\varepsilon_K, \varepsilon_L$ across $\Lambda \times \Theta$,
then $\varepsilon_K \varepsilon_L (\Phi(\xi_2, \eta_2)\Phi(\xi_1, \eta_1) - \Phi(\xi_1, \eta_2)
\Phi(\xi_2, \eta_1)) \ge 0$ for $\xi_1 \le \xi_2$ in $\Lambda$ and $\eta_1 \le \eta_2$ in
$\Theta$. -/
theorem twoKernel_determinant_sign {α : Type*} [LinearOrder α] [MeasurableSpace α]
    {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) (hμJ : 0 < μ J) {Λ Θ : Set ℝ}
    (hΛ : IsOpen Λ) (hΛconv : Convex ℝ Λ) (hΘ : IsOpen Θ) (hΘconv : Convex ℝ Θ)
    {w : ℝ → ℝ → α → ℝ} (hw : HasMixedRegularity μ J Λ Θ w)
    (hk_indep : ∀ l ∈ Λ, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ t ∈ J,
      lambdaKernel w l θ₁ t = lambdaKernel w l θ₂ t)
    (hk_mono : ∀ l ∈ Λ, ∀ θ ∈ Θ, MonotoneOn (lambdaKernel w l θ) J ∨
      AntitoneOn (lambdaKernel w l θ) J)
    (hl_mono : ∀ l ∈ Λ, ∀ θ ∈ Θ, MonotoneOn (thetaKernel w l θ) J ∨
      AntitoneOn (thetaKernel w l θ) J)
    {εK εL : ℝ}
    (hεK : ∀ l ∈ Λ, ∀ θ ∈ Θ, monotonicitySignOn J (lambdaKernel w l θ) = εK)
    (hεL : ∀ l ∈ Λ, ∀ θ ∈ Θ, monotonicitySignOn J (thetaKernel w l θ) = εL)
    {l₁ l₂ θ₁ θ₂ : ℝ} (hl₁ : l₁ ∈ Λ) (hl₂ : l₂ ∈ Λ) (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ)
    (hl_le : l₁ ≤ l₂) (hθ_le : θ₁ ≤ θ₂) :
    0 ≤ εK * εL *
      (weightIntegral μ J w l₂ θ₂ * weightIntegral μ J w l₁ θ₁ -
        weightIntegral μ J w l₁ θ₂ * weightIntegral μ J w l₂ θ₁) := by
  rcases le_total 0 (εK * εL) with hnn | hnp
  · refine mul_nonneg hnn (sub_nonneg.mpr ?_)
    exact twoKernel_determinant_logSupermodular hJ hμJ hΛ hΛconv hΘ hΘconv hw hk_indep
      hk_mono hl_mono (fun l hl θ hθ ↦ by rw [hεK l hl θ hθ, hεL l hl θ hθ]; exact hnn)
      hl₁ hl₂ hθ₁ hθ₂ hl_le hθ_le
  · refine mul_nonneg_of_nonpos_of_nonpos hnp (sub_nonpos.mpr ?_)
    exact twoKernel_determinant_logSubmodular hJ hμJ hΛ hΛconv hΘ hΘconv hw hk_indep
      hk_mono hl_mono (fun l hl θ hθ ↦ by rw [hεK l hl θ hθ, hεL l hl θ hθ]; exact hnp)
      hl₁ hl₂ hθ₁ hθ₂ hl_le hθ_le

/-- Strict two-kernel $2 \times 2$ determinant inequality on nondegenerate rectangles: when
$\lambda_1 < \lambda_2$, $\theta_1 < \theta_2$, both kernels are strictly monotone or strictly
antitone on $J$ with uniform signs $\varepsilon_K, \varepsilon_L$ on $(\lambda_1, \lambda_2) \times
(\theta_1, \theta_2)$, and the induced law has nontrivial support throughout the open rectangle, the
determinantal inequality is strict. -/
theorem twoKernel_determinant_strict {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderTopology α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α]
    {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) (hμJ : 0 < μ J) {Λ Θ : Set ℝ}
    (hΛ : IsOpen Λ) (hΛconv : Convex ℝ Λ) (hΘ : IsOpen Θ) (hΘconv : Convex ℝ Θ)
    {w : ℝ → ℝ → α → ℝ} (hw : HasMixedRegularity μ J Λ Θ w)
    (hk_indep : ∀ l ∈ Λ, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ t ∈ J,
      lambdaKernel w l θ₁ t = lambdaKernel w l θ₂ t)
    {l₁ l₂ θ₁ θ₂ : ℝ} (hl₁ : l₁ ∈ Λ) (hl₂ : l₂ ∈ Λ) (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ)
    (hl_lt : l₁ < l₂) (hθ_lt : θ₁ < θ₂)
    (hk_strict : ∀ l ∈ Set.Ioo l₁ l₂, ∀ θ ∈ Set.Ioo θ₁ θ₂,
      StrictMonoOn (lambdaKernel w l θ) J ∨ StrictAntiOn (lambdaKernel w l θ) J)
    (hl_strict : ∀ l ∈ Set.Ioo l₁ l₂, ∀ θ ∈ Set.Ioo θ₁ θ₂,
      StrictMonoOn (thetaKernel w l θ) J ∨ StrictAntiOn (thetaKernel w l θ) J)
    (hsupp : ∀ l ∈ Set.Ioo l₁ l₂, ∀ θ ∈ Set.Ioo θ₁ θ₂, (inducedLaw μ J w l θ).support.Nontrivial)
    {εK εL : ℝ}
    (hεK : ∀ l ∈ Set.Ioo l₁ l₂, ∀ θ ∈ Set.Ioo θ₁ θ₂,
      monotonicitySignOn J (lambdaKernel w l θ) = εK)
    (hεL : ∀ l ∈ Set.Ioo l₁ l₂, ∀ θ ∈ Set.Ioo θ₁ θ₂,
      monotonicitySignOn J (thetaKernel w l θ) = εL) :
    0 < εK * εL *
      (weightIntegral μ J w l₂ θ₂ * weightIntegral μ J w l₁ θ₁ -
        weightIntegral μ J w l₁ θ₂ * weightIntegral μ J w l₂ θ₁) := by
  obtain ⟨l, hl_mem, θ, hθ_mem, hlog⟩ := exists_mid_log_determinant_eq_mul_covariance
    hJ hμJ hΛ hΛconv hΘ hΘconv hw hk_indep hl₁ hl₂ hθ₁ hθ₂ hl_lt hθ_lt
  have hlΛ : l ∈ Λ := hΛconv.ordConnected.out hl₁ hl₂ ⟨hl_mem.1.le, hl_mem.2.le⟩
  have hθΘ : θ ∈ Θ := hΘconv.ordConnected.out hθ₁ hθ₂ ⟨hθ_mem.1.le, hθ_mem.2.le⟩
  have hstrict_cov := twoKernel_sign_rule_strict hJ hμJ hΛ hΘ hw hlΛ hθΘ
    (fun θ' hθ' t ht ↦ hk_indep l hlΛ θ' hθ' θ hθΘ t ht) (hk_strict l hl_mem θ hθ_mem)
    (hl_strict l hl_mem θ hθ_mem) (hsupp l hl_mem θ hθ_mem)
  rw [hεK l hl_mem θ hθ_mem, hεL l hl_mem θ hθ_mem,
    deriv_theta_deriv_lambda_log_weightIntegral_eq_covariance hJ hμJ hΛ hΘ hw hlΛ hθΘ
      (fun θ' hθ' t ht ↦ hk_indep l hlΛ θ' hθ' θ hθΘ t ht)] at hstrict_cov
  obtain ⟨hnum_pos, hden_pos⟩ := twoKernel_det_pos_pair hJ hμJ hw hl₁ hl₂ hθ₁ hθ₂
  have hrect : 0 < (l₂ - l₁) * (θ₂ - θ₁) := mul_pos (sub_pos.mpr hl_lt) (sub_pos.mpr hθ_lt)
  have hprod_pos : 0 < εK * εL *
      Real.log (weightIntegral μ J w l₂ θ₂ * weightIntegral μ J w l₁ θ₁ /
        (weightIntegral μ J w l₁ θ₂ * weightIntegral μ J w l₂ θ₁)) := by
    rw [hlog]
    nlinarith
  rcases lt_trichotomy (εK * εL) 0 with hneg | hzero | hpos
  · have hlog_neg : Real.log (weightIntegral μ J w l₂ θ₂ * weightIntegral μ J w l₁ θ₁ /
        (weightIntegral μ J w l₁ θ₂ * weightIntegral μ J w l₂ θ₁)) < 0 :=
      neg_of_mul_pos_right hprod_pos hneg.le
    have hlt : weightIntegral μ J w l₂ θ₂ * weightIntegral μ J w l₁ θ₁ <
        weightIntegral μ J w l₁ θ₂ * weightIntegral μ J w l₂ θ₁ :=
      (div_lt_one hden_pos).mp (Real.log_neg_iff (div_pos hnum_pos hden_pos) |>.mp hlog_neg)
    exact mul_pos_of_neg_of_neg hneg (sub_neg.mpr hlt)
  · rw [hzero, zero_mul] at hprod_pos; exact False.elim (lt_irrefl 0 hprod_pos)
  · have hlog_pos : 0 < Real.log (weightIntegral μ J w l₂ θ₂ * weightIntegral μ J w l₁ θ₁ /
        (weightIntegral μ J w l₁ θ₂ * weightIntegral μ J w l₂ θ₁)) :=
      pos_of_mul_pos_right hprod_pos hpos.le
    have hgt : weightIntegral μ J w l₁ θ₂ * weightIntegral μ J w l₂ θ₁ <
        weightIntegral μ J w l₂ θ₂ * weightIntegral μ J w l₁ θ₁ :=
      (one_lt_div hden_pos).mp ((Real.log_pos_iff (div_pos hnum_pos hden_pos).le).mp hlog_pos)
    exact mul_pos hpos (sub_pos.mpr hgt)

/-- Shift-parameter determinant reduction: when $\Phi(\lambda, \theta) = F(\lambda + \theta)$,
setting $u = \xi_1 + \eta_1$, $\alpha = \xi_2 - \xi_1$, and $\beta = \eta_2 - \eta_1$ rewrites
the $2 \times 2$ determinant $\Phi(\xi_2, \eta_2)\Phi(\xi_1, \eta_1) - \Phi(\xi_1, \eta_2)
\Phi(\xi_2, \eta_1)$ as the Turán-type difference $F(u + \alpha + \beta) F(u) -
F(u + \alpha) F(u + \beta)$. -/
theorem shift_determinant_eq_turan (F : ℝ → ℝ) (l₁ l₂ θ₁ θ₂ : ℝ) :
    F (l₂ + θ₂) * F (l₁ + θ₁) - F (l₁ + θ₂) * F (l₂ + θ₁) =
      F ((l₁ + θ₁) + (l₂ - l₁) + (θ₂ - θ₁)) * F (l₁ + θ₁) -
        F ((l₁ + θ₁) + (l₂ - l₁)) * F ((l₁ + θ₁) + (θ₂ - θ₁)) := by
  have h1 : l₂ + θ₂ = (l₁ + θ₁) + (l₂ - l₁) + (θ₂ - θ₁) := by ring
  have h2 : l₂ + θ₁ = (l₁ + θ₁) + (l₂ - l₁) := by ring
  have h3 : l₁ + θ₂ = (l₁ + θ₁) + (θ₂ - θ₁) := by ring
  rw [h1, h2, h3]
  ring

/-- Turán-type inequality for shifted families $\Phi(\lambda, \theta) = F(\lambda + \theta)$
derived from the signed two-kernel determinant rule: for $u = \xi_1 + \eta_1$ and $\alpha, \beta
\ge 0$, $\varepsilon_K \varepsilon_L \bigl(F(u + \alpha + \beta) F(u) -
F(u + \alpha) F(u + \beta)\bigr) \ge 0$. -/
theorem turan_sign_of_twoKernel {α : Type*} [LinearOrder α] [MeasurableSpace α]
    {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) (hμJ : 0 < μ J) {Λ Θ : Set ℝ}
    (hΛ : IsOpen Λ) (hΛconv : Convex ℝ Λ) (hΘ : IsOpen Θ) (hΘconv : Convex ℝ Θ)
    {w : ℝ → ℝ → α → ℝ} {F : ℝ → ℝ}
    (hF : ∀ l ∈ Λ, ∀ θ ∈ Θ, weightIntegral μ J w l θ = F (l + θ))
    (hw : HasMixedRegularity μ J Λ Θ w)
    (hk_indep : ∀ l ∈ Λ, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ t ∈ J,
      lambdaKernel w l θ₁ t = lambdaKernel w l θ₂ t)
    (hk_mono : ∀ l ∈ Λ, ∀ θ ∈ Θ, MonotoneOn (lambdaKernel w l θ) J ∨
      AntitoneOn (lambdaKernel w l θ) J)
    (hl_mono : ∀ l ∈ Λ, ∀ θ ∈ Θ, MonotoneOn (thetaKernel w l θ) J ∨
      AntitoneOn (thetaKernel w l θ) J)
    {εK εL : ℝ}
    (hεK : ∀ l ∈ Λ, ∀ θ ∈ Θ, monotonicitySignOn J (lambdaKernel w l θ) = εK)
    (hεL : ∀ l ∈ Λ, ∀ θ ∈ Θ, monotonicitySignOn J (thetaKernel w l θ) = εL)
    {l₁ l₂ θ₁ θ₂ : ℝ} (hl₁ : l₁ ∈ Λ) (hl₂ : l₂ ∈ Λ) (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ)
    (hl_le : l₁ ≤ l₂) (hθ_le : θ₁ ≤ θ₂) :
    0 ≤ εK * εL *
      (F ((l₁ + θ₁) + (l₂ - l₁) + (θ₂ - θ₁)) * F (l₁ + θ₁) -
        F ((l₁ + θ₁) + (l₂ - l₁)) * F ((l₁ + θ₁) + (θ₂ - θ₁))) := by
  have hdet := twoKernel_determinant_sign hJ hμJ hΛ hΛconv hΘ hΘconv hw hk_indep hk_mono hl_mono
    hεK hεL hl₁ hl₂ hθ₁ hθ₂ hl_le hθ_le
  rwa [hF l₂ hl₂ θ₂ hθ₂, hF l₁ hl₁ θ₁ hθ₁, hF l₁ hl₁ θ₂ hθ₂, hF l₂ hl₂ θ₁ hθ₁,
    shift_determinant_eq_turan] at hdet

end TwoKernelSignRule

end Papers.arxiv_2607_02511
