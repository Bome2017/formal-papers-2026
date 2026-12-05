module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaichen Shen, Peng Chen, "Sequential
   Bayesian Optimal Experimental Design in Infinite Dimensions via Policy Gradient
   Reinforcement Learning", arXiv:2601.05868 (v1), https://arxiv.org/abs/2601.05868.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05868.ContaminantSetup

/-!
# Contaminant Source Tracking: Advection-Diffusion, First-Order Adjoint, and Gradient

This module formalizes the continuous MAP objective, space-time integration by parts,
first-order Lagrangian, weak adjoint problem, and weak/strong Fréchet cost-gradient identities of
Section 6.4 Part 1 ("Case study: Optimal tracking of contaminant source", lines 740–789) of Shen
and Chen (`arXiv:2601.05868v1`) under standard Lean axioms on bounded Euclidean domains equipped
with `MeasureTheory.GaussGreenBundle` and `MeasureTheory.IsGaussGreenBoundaryDomain`, building on
`Papers.arxiv_2601_05868.ContaminantSetup`.

## Main declarations

* `Papers.arxiv_2601_05868.intervalIntegral_setIntegral_time_ibp`: space-time integration by
  parts over $[0, T] \times \Omega$.
* `Papers.arxiv_2601_05868.weakFwdIntegrand`,
  `Papers.arxiv_2601_05868.weakAdjIntegrand`: weak forward and backward adjoint space-time
  integrands with `_def`/`_apply` and linearity APIs.
* `Papers.arxiv_2601_05868.advectionDiffusionOp`, `Papers.arxiv_2601_05868.contMapCost`,
  `Papers.arxiv_2601_05868.IsParabolicTrialField`,
  `Papers.arxiv_2601_05868.IsParabolicTestField`,
  `Papers.arxiv_2601_05868.isParabolicTrialField_of_contDiff`,
  `Papers.arxiv_2601_05868.firstOrderLagrangian`,
  `Papers.arxiv_2601_05868.firstOrderLagrangian_eq_contMapCost_of_forward`: continuous MAP
  objective, parabolic trial/test spaces $\mathcal{U}, \mathcal{P}$, and first-order Lagrangian
  functional.
* `Papers.arxiv_2601_05868.adjointWeakResidual`,
  `Papers.arxiv_2601_05868.deriv_firstOrderLagrangian_u`,
  `Papers.arxiv_2601_05868.costGradWeak`, `Papers.arxiv_2601_05868.costGradStrong`,
  `Papers.arxiv_2601_05868.deriv_firstOrderLagrangian_m`,
  `Papers.arxiv_2601_05868.deriv_reducedContMapCost`,
  `Papers.arxiv_2601_05868.costGradWeak_eq_strong_robin`,
  `Papers.arxiv_2601_05868.eqOn_costGradStrong_of_robin_weak`: weak adjoint residual, weak and
  strong cost-functional Fréchet gradients, reduced directional derivative identity, and Riesz
  uniqueness under Robin boundary conditions.

## Source correspondence

* §6.4 Part 1 (`\eqref{eq: MAP optimization cost functional integral}`–
  `\eqref{eq: cost functional gradient evaluation}`, lines 740–789): `advectionDiffusionOp`,
  `contMapCost`, `firstOrderLagrangian`, `adjointWeakResidual`, `costGradWeak`, `costGradStrong`,
  `deriv_firstOrderLagrangian_u`, `deriv_firstOrderLagrangian_m`, `deriv_reducedContMapCost`,
  `costGradWeak_eq_strong_robin`, `eqOn_costGradStrong_of_robin_weak`.

## Formalization Notes

None for §6.4 Part 1; see `Papers.arxiv-2601.05868.AdjointHessian` for the
`\eqref{eq: incremental forward problem weak form}` discrepancy in §6.4 Part 2.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Gradient InnerProductSpace Laplacian Topology

namespace Papers.arxiv_2601_05868

/-! ### Continuous Cost Functional, First-Order Lagrangian, Adjoint Weak Form, and Gradient -/

section CostFunctionalAndFirstOrderAdjoint

lemma hasDerivAt_time_of_uncurry {d_x : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d_x)) :
    HasDerivAt (fun τ ↦ u τ x) (fderiv ℝ (Function.uncurry u) (t, x) (1, 0)) t := by
  let γ_t : ℝ → ℝ × EuclideanSpace ℝ (Fin d_x) := fun τ ↦ (τ, x)
  have hγ : HasFDerivAt γ_t
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d_x))) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
  have hcomp : HasFDerivAt (Function.uncurry u ∘ γ_t)
      ((fderiv ℝ (Function.uncurry u) (t, x)).comp
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d_x)))) t :=
    (hu.differentiable one_ne_zero (t, x)).hasFDerivAt.comp t hγ
  simpa [γ_t, Function.comp_def] using hcomp.hasDerivAt

lemma continuous_uncurry_time_deriv {d_x : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u)) :
    Continuous (Function.uncurry fun t x ↦ deriv (fun τ ↦ u τ x) t) := by
  have hc : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d_x) ↦
      fderiv ℝ (Function.uncurry u) z (1, 0)) :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  convert hc using 1
  ext ⟨t, x⟩; exact (hasDerivAt_time_of_uncurry hu t x).deriv

lemma differentiableAt_space_of_uncurry {d_x : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d_x)) :
    HasFDerivAt (u t)
      ((fderiv ℝ (Function.uncurry u) (t, x)).comp
        ((0 : EuclideanSpace ℝ (Fin d_x) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _))) x :=
  (hu.differentiable one_ne_zero (t, x)).hasFDerivAt.comp x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))

lemma continuous_uncurry_space_grad {d_x : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u)) :
    Continuous (Function.uncurry fun t x ↦ gradient (u t) x) := by
  rw [← (EuclideanSpace.equiv (Fin d_x) ℝ).comp_continuous_iff, continuous_pi_iff]
  intro i
  have hc : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d_x) ↦
      fderiv ℝ (Function.uncurry u) z (0, EuclideanSpace.single i 1)) :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  convert hc using 1
  ext ⟨t, x⟩; change gradient (u t) x i = _
  rw [TauCeti.PDE.gradient_apply_eq_fderiv, (differentiableAt_space_of_uncurry hu t x).fderiv]
  rfl

lemma integrable_uncurry_Ioc_prod {d_x : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d_x))}
    (hΩ : Bornology.IsBounded Ω) {a b : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ} (hf : Continuous (Function.uncurry f)) :
    Integrable (Function.uncurry f) ((volume.restrict (Ioc a b)).prod (volume.restrict Ω)) := by
  rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact
    (isCompact_Icc.prod hΩ.isCompact_closure)).mono_set
      (prod_mono Ioc_subset_Icc_self subset_closure)

lemma intervalIntegrable_setIntegral_of_continuous {d_x : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d_x))} (hΩ : Bornology.IsBounded Ω)
    {a b : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    IntervalIntegrable (fun t ↦ ∫ x in Ω, f t x) volume a b := by
  rw [intervalIntegrable_iff]
  change Integrable (fun t ↦ ∫ x in Ω, f t x) (volume.restrict (uIoc a b))
  exact (integrable_uncurry_Ioc_prod hΩ (a := min a b) (b := max a b) hf).integral_prod_left

/-- Space-time integration by parts in $t \in [0, T]$ over a bounded spatial domain $\Omega$:
$\int_0^T \int_\Omega (\partial_t u)\,p = \int_\Omega u(T) p(T) - \int_\Omega u(0) p(0) -
\int_0^T \int_\Omega u\,(\partial_t p)$. -/
theorem intervalIntegral_setIntegral_time_ibp {d_x : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d_x))} (hΩ : Bornology.IsBounded Ω) {T : ℝ} (hT : 0 ≤ T)
    {u p : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hp : ContDiff ℝ 1 (Function.uncurry p)) :
    (∫ t in (0 : ℝ)..T, ∫ x in Ω, deriv (fun τ ↦ u τ x) t * p t x) =
      (∫ x in Ω, u T x * p T x) - (∫ x in Ω, u 0 x * p 0 x) -
        ∫ t in (0 : ℝ)..T, ∫ x in Ω, u t x * deriv (fun τ ↦ p τ x) t := by
  let F₁ : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ := fun t x ↦ deriv (fun τ ↦ u τ x) t * p t x
  let F₂ : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ := fun t x ↦ u t x * deriv (fun τ ↦ p τ x) t
  have hc₁ : Continuous (Function.uncurry F₁) :=
    (continuous_uncurry_time_deriv hu).mul hp.continuous
  have hc₂ : Continuous (Function.uncurry F₂) :=
    hu.continuous.mul (continuous_uncurry_time_deriv hp)
  have hi₁ := integrable_uncurry_Ioc_prod hΩ (a := 0) (b := T) hc₁
  have hi₂ := integrable_uncurry_Ioc_prod hΩ (a := 0) (b := T) hc₂
  have hswap₁ : (∫ t in (0 : ℝ)..T, ∫ x in Ω, F₁ t x) = ∫ x in Ω, ∫ t in (0 : ℝ)..T, F₁ t x := by
    simp only [intervalIntegral.integral_of_le hT]; exact MeasureTheory.integral_integral_swap hi₁
  have hswap₂ : (∫ t in (0 : ℝ)..T, ∫ x in Ω, F₂ t x) = ∫ x in Ω, ∫ t in (0 : ℝ)..T, F₂ t x := by
    simp only [intervalIntegral.integral_of_le hT]; exact MeasureTheory.integral_integral_swap hi₂
  have hftc : ∀ x, (∫ t in (0 : ℝ)..T, F₁ t x) =
      (u T x * p T x - u 0 x * p 0 x) - ∫ t in (0 : ℝ)..T, F₂ t x := fun x ↦ by
    have hd : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (fun τ ↦ u τ x * p τ x) (F₁ t x + F₂ t x) t :=
      fun t _ ↦ by
        have hdu := hasDerivAt_time_of_uncurry hu t x
        have hdp := hasDerivAt_time_of_uncurry hp t x
        simpa [F₁, F₂, hdu.deriv, hdp.deriv] using hdu.fun_mul hdp
    have hii₁ : IntervalIntegrable (fun t ↦ F₁ t x) volume 0 T :=
      (hc₁.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 T
    have hii₂ : IntervalIntegrable (fun t ↦ F₂ t x) volume 0 T :=
      (hc₂.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 T
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hii₁.add hii₂)
    rw [intervalIntegral.integral_add hii₁ hii₂] at heq; linarith
  have hi_uT : IntegrableOn (fun x ↦ u T x * p T x) Ω volume :=
    integrableOn_of_continuous_of_isBounded hΩ
      ((hu.continuous.comp (continuous_const.prodMk continuous_id)).mul
        (hp.continuous.comp (continuous_const.prodMk continuous_id)))
  have hi_u0 : IntegrableOn (fun x ↦ u 0 x * p 0 x) Ω volume :=
    integrableOn_of_continuous_of_isBounded hΩ
      ((hu.continuous.comp (continuous_const.prodMk continuous_id)).mul
        (hp.continuous.comp (continuous_const.prodMk continuous_id)))
  have hi_int₂ : IntegrableOn (fun x ↦ ∫ t in (0 : ℝ)..T, F₂ t x) Ω volume := by
    simp only [intervalIntegral.integral_of_le hT]; exact hi₂.integral_prod_right
  change (∫ t in (0 : ℝ)..T, ∫ x in Ω, F₁ t x) =
    (∫ x in Ω, u T x * p T x) - (∫ x in Ω, u 0 x * p 0 x) - ∫ t in (0 : ℝ)..T, ∫ x in Ω, F₂ t x
  rw [hswap₁, hswap₂]
  simp_rw [hftc]
  have hsub₁ := integral_sub (μ := volume.restrict Ω) (hi_uT.sub hi_u0) hi_int₂
  have hsub₂ := integral_sub (μ := volume.restrict Ω) hi_uT hi_u0
  exact hsub₁.trans (by rw [← hsub₂]; rfl)

/-- Weak forward advection-diffusion integrand
$(\partial_t u)\,p + \kappa \langle \nabla u, \nabla p \rangle + \langle v, \nabla u \rangle p$.
-/
def weakFwdIntegrand {d_x : ℕ} (κ : ℝ)
    (v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    (u p : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d_x)) : ℝ :=
  deriv (fun τ ↦ u τ x) t * p t x + κ * ⟪gradient (u t) x, gradient (p t) x⟫_ℝ +
    ⟪v x, gradient (u t) x⟫_ℝ * p t x
/-- Definitional unfolding of `weakFwdIntegrand`. -/
theorem weakFwdIntegrand_def {d_x : ℕ} (κ : ℝ)
    (v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    (u p : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) :
    weakFwdIntegrand κ v u p = fun t x ↦
      deriv (fun τ ↦ u τ x) t * p t x + κ * ⟪gradient (u t) x, gradient (p t) x⟫_ℝ +
        ⟪v x, gradient (u t) x⟫_ℝ * p t x := by rfl
/-- Pointwise evaluation of `weakFwdIntegrand`. -/
@[simp, grind =] theorem weakFwdIntegrand_apply {d_x : ℕ} (κ : ℝ)
    (v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    (u p : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d_x)) :
    weakFwdIntegrand κ v u p t x =
      deriv (fun τ ↦ u τ x) t * p t x + κ * ⟪gradient (u t) x, gradient (p t) x⟫_ℝ +
        ⟪v x, gradient (u t) x⟫_ℝ * p t x := by rfl

/-- Weak backward adjoint integrand
$-u\,(\partial_t p) + \kappa \langle \nabla u, \nabla p \rangle + \langle v, \nabla u \rangle p$.
-/
def weakAdjIntegrand {d_x : ℕ} (κ : ℝ)
    (v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    (u p : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d_x)) : ℝ :=
  -u t x * deriv (fun τ ↦ p τ x) t + κ * ⟪gradient (u t) x, gradient (p t) x⟫_ℝ +
    ⟪v x, gradient (u t) x⟫_ℝ * p t x
/-- Definitional unfolding of `weakAdjIntegrand`. -/
theorem weakAdjIntegrand_def {d_x : ℕ} (κ : ℝ)
    (v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    (u p : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) :
    weakAdjIntegrand κ v u p = fun t x ↦
      -u t x * deriv (fun τ ↦ p τ x) t + κ * ⟪gradient (u t) x, gradient (p t) x⟫_ℝ +
        ⟪v x, gradient (u t) x⟫_ℝ * p t x := by rfl
/-- Pointwise evaluation of `weakAdjIntegrand`. -/
@[simp, grind =] theorem weakAdjIntegrand_apply {d_x : ℕ} (κ : ℝ)
    (v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    (u p : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d_x)) :
    weakAdjIntegrand κ v u p t x =
      -u t x * deriv (fun τ ↦ p τ x) t + κ * ⟪gradient (u t) x, gradient (p t) x⟫_ℝ +
        ⟪v x, gradient (u t) x⟫_ℝ * p t x := by rfl

lemma cont_weakFwdIntegrand {d_x : ℕ} {κ : ℝ}
    {v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x)} (hv : Continuous v)
    {u p : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hp : ContDiff ℝ 1 (Function.uncurry p)) :
    Continuous (Function.uncurry (weakFwdIntegrand κ v u p)) :=
  (((continuous_uncurry_time_deriv hu).mul hp.continuous).add (continuous_const.mul
    ((continuous_uncurry_space_grad hu).inner (continuous_uncurry_space_grad hp)))).add
      (((hv.comp continuous_snd).inner (continuous_uncurry_space_grad hu)).mul hp.continuous)

lemma cont_weakAdjIntegrand {d_x : ℕ} {κ : ℝ}
    {v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x)} (hv : Continuous v)
    {u p : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hp : ContDiff ℝ 1 (Function.uncurry p)) :
    Continuous (Function.uncurry (weakAdjIntegrand κ v u p)) :=
  (((hu.continuous.neg).mul (continuous_uncurry_time_deriv hp)).add (continuous_const.mul
    ((continuous_uncurry_space_grad hu).inner (continuous_uncurry_space_grad hp)))).add
      (((hv.comp continuous_snd).inner (continuous_uncurry_space_grad hu)).mul hp.continuous)

lemma weakFwd_linear_left {d_x : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d_x))}
    (hΩ : Bornology.IsBounded Ω) {T κ : ℝ} (ε : ℝ)
    {v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x)} (hv : Continuous v)
    {u u_hat p : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hu_hat : ContDiff ℝ 1 (Function.uncurry u_hat))
    (hp : ContDiff ℝ 1 (Function.uncurry p)) :
    (∫ t in (0 : ℝ)..T, ∫ x in Ω,
      weakFwdIntegrand κ v (fun t x ↦ u t x + ε * u_hat t x) p t x) =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω, weakFwdIntegrand κ v u p t x) +
        ε * ∫ t in (0 : ℝ)..T, ∫ x in Ω, weakFwdIntegrand κ v u_hat p t x := by
  have hc1 := cont_weakFwdIntegrand (κ := κ) hv hu hp
  have hc2 := cont_weakFwdIntegrand (κ := κ) hv hu_hat hp
  have hpt : ∀ t, (∫ x in Ω, weakFwdIntegrand κ v (fun t x ↦ u t x + ε * u_hat t x) p t x) =
      (∫ x in Ω, weakFwdIntegrand κ v u p t x) +
        ε * ∫ x in Ω, weakFwdIntegrand κ v u_hat p t x := fun t ↦ by
    have hfun : (fun x ↦ weakFwdIntegrand κ v (fun t x ↦ u t x + ε * u_hat t x) p t x) =
        fun x ↦ weakFwdIntegrand κ v u p t x + ε * weakFwdIntegrand κ v u_hat p t x := by
      ext x
      have hdt : deriv (fun τ ↦ u τ x + ε * u_hat τ x) t =
          deriv (fun τ ↦ u τ x) t + ε * deriv (fun τ ↦ u_hat τ x) t := by
        have hd1 := hasDerivAt_time_of_uncurry hu t x
        have hd2 := hasDerivAt_time_of_uncurry hu_hat t x
        simpa [hd1.deriv, hd2.deriv] using (hd1.fun_add (hd2.const_mul ε)).deriv
      have hgx : gradient (fun y ↦ u t y + ε * u_hat t y) x =
          gradient (u t) x + ε • gradient (u_hat t) x := by
        have hadd := ((differentiableAt_space_of_uncurry hu t x).fun_add
          ((differentiableAt_space_of_uncurry hu_hat t x).const_mul ε)).fderiv
        ext i
        rw [TauCeti.PDE.gradient_apply_eq_fderiv, hadd, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, TauCeti.PDE.gradient_apply_eq_fderiv, TauCeti.PDE.gradient_apply_eq_fderiv]
        have hL1 := (differentiableAt_space_of_uncurry hu t x).fderiv
        have hL2 := (differentiableAt_space_of_uncurry hu_hat t x).fderiv
        rw [← hL1, ← hL2]
        rfl
      simp only [weakFwdIntegrand_apply, hdt, hgx, inner_add_left, inner_smul_left,
        inner_add_right, inner_smul_right, RCLike.conj_to_real]; ring
    have hc1t : Continuous fun x ↦ weakFwdIntegrand κ v u p t x :=
      hc1.comp (continuous_const.prodMk continuous_id)
    have hc2t : Continuous fun x ↦ ε * weakFwdIntegrand κ v u_hat p t x :=
      continuous_const.mul (hc2.comp (continuous_const.prodMk continuous_id))
    rw [hfun, setIntegral_add_of_cont hΩ hc1t hc2t, integral_const_mul]
  simp_rw [hpt]
  rw [intervalIntegral.integral_add (intervalIntegrable_setIntegral_of_continuous hΩ hc1)
    ((intervalIntegrable_setIntegral_of_continuous hΩ hc2).const_mul ε),
    intervalIntegral.integral_const_mul]

lemma weakAdj_linear_right {d_x : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d_x))}
    (hΩ : Bornology.IsBounded Ω) {T κ : ℝ} (ε : ℝ)
    {v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x)} (hv : Continuous v)
    {u p p_hat : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hp : ContDiff ℝ 1 (Function.uncurry p))
    (hp_hat : ContDiff ℝ 1 (Function.uncurry p_hat)) :
    (∫ t in (0 : ℝ)..T, ∫ x in Ω,
      weakAdjIntegrand κ v u (fun t x ↦ p t x + ε * p_hat t x) t x) =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω, weakAdjIntegrand κ v u p t x) +
        ε * ∫ t in (0 : ℝ)..T, ∫ x in Ω, weakAdjIntegrand κ v u p_hat t x := by
  have hc1 := cont_weakAdjIntegrand (κ := κ) hv hu hp
  have hc2 := cont_weakAdjIntegrand (κ := κ) hv hu hp_hat
  have hpt : ∀ t, (∫ x in Ω, weakAdjIntegrand κ v u (fun t x ↦ p t x + ε * p_hat t x) t x) =
      (∫ x in Ω, weakAdjIntegrand κ v u p t x) +
        ε * ∫ x in Ω, weakAdjIntegrand κ v u p_hat t x := fun t ↦ by
    have hfun : (fun x ↦ weakAdjIntegrand κ v u (fun t x ↦ p t x + ε * p_hat t x) t x) =
        fun x ↦ weakAdjIntegrand κ v u p t x + ε * weakAdjIntegrand κ v u p_hat t x := by
      ext x
      have hdt : deriv (fun τ ↦ p τ x + ε * p_hat τ x) t =
          deriv (fun τ ↦ p τ x) t + ε * deriv (fun τ ↦ p_hat τ x) t := by
        have hd1 := hasDerivAt_time_of_uncurry hp t x
        have hd2 := hasDerivAt_time_of_uncurry hp_hat t x
        simpa [hd1.deriv, hd2.deriv] using (hd1.fun_add (hd2.const_mul ε)).deriv
      have hgx : gradient (fun y ↦ p t y + ε * p_hat t y) x =
          gradient (p t) x + ε • gradient (p_hat t) x := by
        have hadd := ((differentiableAt_space_of_uncurry hp t x).fun_add
          ((differentiableAt_space_of_uncurry hp_hat t x).const_mul ε)).fderiv
        ext i
        rw [TauCeti.PDE.gradient_apply_eq_fderiv, hadd, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, TauCeti.PDE.gradient_apply_eq_fderiv, TauCeti.PDE.gradient_apply_eq_fderiv]
        have hL1 := (differentiableAt_space_of_uncurry hp t x).fderiv
        have hL2 := (differentiableAt_space_of_uncurry hp_hat t x).fderiv
        rw [← hL1, ← hL2]
        rfl
      simp only [weakAdjIntegrand_apply, hdt, hgx, inner_add_right, inner_smul_right]; ring
    have hc1t : Continuous fun x ↦ weakAdjIntegrand κ v u p t x :=
      hc1.comp (continuous_const.prodMk continuous_id)
    have hc2t : Continuous fun x ↦ ε * weakAdjIntegrand κ v u p_hat t x :=
      continuous_const.mul (hc2.comp (continuous_const.prodMk continuous_id))
    rw [hfun, setIntegral_add_of_cont hΩ hc1t hc2t, integral_const_mul]
  simp_rw [hpt]
  rw [intervalIntegral.integral_add (intervalIntegrable_setIntegral_of_continuous hΩ hc1)
    ((intervalIntegrable_setIntegral_of_continuous hΩ hc2).const_mul ε),
    intervalIntegral.integral_const_mul]

lemma weakFwd_sub_weakAdj_eq {d_x : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d_x))}
    (hΩ : Bornology.IsBounded Ω) {T κ : ℝ} (hT : 0 ≤ T)
    {v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x)} (hv : Continuous v)
    {u p : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hp : ContDiff ℝ 1 (Function.uncurry p)) :
    (∫ t in (0 : ℝ)..T, ∫ x in Ω, weakFwdIntegrand κ v u p t x) -
      (∫ t in (0 : ℝ)..T, ∫ x in Ω, weakAdjIntegrand κ v u p t x) =
      (∫ x in Ω, u T x * p T x) - ∫ x in Ω, u 0 x * p 0 x := by
  have hcF := cont_weakFwdIntegrand (κ := κ) hv hu hp
  have hcA := cont_weakAdjIntegrand (κ := κ) hv hu hp
  rw [← intervalIntegral.integral_sub (intervalIntegrable_setIntegral_of_continuous hΩ hcF)
    (intervalIntegrable_setIntegral_of_continuous hΩ hcA)]
  have hpt : ∀ t, (∫ x in Ω, weakFwdIntegrand κ v u p t x) -
      (∫ x in Ω, weakAdjIntegrand κ v u p t x) =
      (∫ x in Ω, deriv (fun τ ↦ u τ x) t * p t x) +
        ∫ x in Ω, u t x * deriv (fun τ ↦ p τ x) t := fun t ↦ by
    have hFt : Continuous fun x ↦ weakFwdIntegrand κ v u p t x :=
      hcF.comp (continuous_const.prodMk continuous_id)
    have hAt : Continuous fun x ↦ weakAdjIntegrand κ v u p t x :=
      hcA.comp (continuous_const.prodMk continuous_id)
    have h1t : Continuous fun x ↦ deriv (fun τ ↦ u τ x) t * p t x :=
      ((continuous_uncurry_time_deriv hu).mul hp.continuous).comp
        (continuous_const.prodMk continuous_id)
    have h2t : Continuous fun x ↦ u t x * deriv (fun τ ↦ p τ x) t :=
      (hu.continuous.mul (continuous_uncurry_time_deriv hp)).comp
        (continuous_const.prodMk continuous_id)
    rw [← setIntegral_sub_of_cont hΩ hFt hAt, ← setIntegral_add_of_cont hΩ h1t h2t]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [weakFwdIntegrand_apply, weakAdjIntegrand_apply]; ring
  simp_rw [hpt]
  have hi1 : IntervalIntegrable (fun t ↦ ∫ x in Ω, deriv (fun τ ↦ u τ x) t * p t x) volume 0 T :=
    intervalIntegrable_setIntegral_of_continuous hΩ
      (f := fun t x ↦ deriv (fun τ ↦ u τ x) t * p t x)
      ((continuous_uncurry_time_deriv hu).mul hp.continuous)
  have hi2 : IntervalIntegrable (fun t ↦ ∫ x in Ω, u t x * deriv (fun τ ↦ p τ x) t) volume 0 T :=
    intervalIntegrable_setIntegral_of_continuous hΩ
      (f := fun t x ↦ u t x * deriv (fun τ ↦ p τ x) t)
      (hu.continuous.mul (continuous_uncurry_time_deriv hp))
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral_setIntegral_time_ibp hΩ hT hu hp]
  ring

/-- Strong forward advection-diffusion PDE operator
$\partial_t u(t, x) - \kappa \Delta u(t, x) + \langle v(x), \nabla u(t, x) \rangle$. -/
def advectionDiffusionOp {d_x : ℕ} (κ : ℝ)
    (v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    (u : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d_x)) : ℝ :=
  deriv (fun τ ↦ u τ x) t - κ * Δ (u t) x + ⟪v x, gradient (u t) x⟫_ℝ
/-- Definitional unfolding of `advectionDiffusionOp`. -/
theorem advectionDiffusionOp_def {d_x : ℕ} (κ : ℝ)
    (v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    (u : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) :
    advectionDiffusionOp κ v u =
      fun t x ↦ deriv (fun τ ↦ u τ x) t - κ * Δ (u t) x + ⟪v x, gradient (u t) x⟫_ℝ := by rfl
/-- Pointwise evaluation of `advectionDiffusionOp`. -/
@[simp, grind =] theorem advectionDiffusionOp_apply {d_x : ℕ} (κ : ℝ)
    (v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    (u : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d_x)) :
    advectionDiffusionOp κ v u t x =
      deriv (fun τ ↦ u τ x) t - κ * Δ (u t) x + ⟪v x, gradient (u t) x⟫_ℝ := by rfl

/-- Continuous MAP objective functional combining observation misfit at active observation times
and quadratic Matérn prior regularization $\frac{1}{2}\int_\Omega |\mathcal{A}(m -
m_{\mathrm{prior}})|^2$. -/
def contMapCost {d_x K d_y : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d_x))) (σ : ℝ)
    (t_obs : Fin K → ℝ)
    (B : Fin K → ((EuclideanSpace ℝ (Fin d_x) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_y)))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) (active : Finset (Fin K))
    (γ δ : ℝ) (m_prior : EuclideanSpace ℝ (Fin d_x) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) (m : EuclideanSpace ℝ (Fin d_x) → ℝ) : ℝ :=
  (1 / (2 * σ ^ 2)) * (∑ k ∈ active, ‖B k (u (t_obs k)) - y k‖ ^ 2) +
    (1 / 2) * ∫ x in Ω, (ellipticMaternOp γ δ (fun z ↦ m z - m_prior z) x) ^ 2
/-- Definitional unfolding of `contMapCost`. -/
theorem contMapCost_def {d_x K d_y : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d_x))) (σ : ℝ)
    (t_obs : Fin K → ℝ)
    (B : Fin K → ((EuclideanSpace ℝ (Fin d_x) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_y)))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) (active : Finset (Fin K))
    (γ δ : ℝ) (m_prior : EuclideanSpace ℝ (Fin d_x) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) (m : EuclideanSpace ℝ (Fin d_x) → ℝ) :
    contMapCost Ω σ t_obs B y active γ δ m_prior u m =
      (1 / (2 * σ ^ 2)) * (∑ k ∈ active, ‖B k (u (t_obs k)) - y k‖ ^ 2) +
        (1 / 2) * ∫ x in Ω, (ellipticMaternOp γ δ (fun z ↦ m z - m_prior z) x) ^ 2 := by rfl
/-- Evaluation of `contMapCost`. -/
@[simp, grind =] theorem contMapCost_apply {d_x K d_y : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d_x))) (σ : ℝ) (t_obs : Fin K → ℝ)
    (B : Fin K → ((EuclideanSpace ℝ (Fin d_x) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_y)))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) (active : Finset (Fin K))
    (γ δ : ℝ) (m_prior : EuclideanSpace ℝ (Fin d_x) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) (m : EuclideanSpace ℝ (Fin d_x) → ℝ) :
    contMapCost Ω σ t_obs B y active γ δ m_prior u m =
      (1 / (2 * σ ^ 2)) * (∑ k ∈ active, ‖B k (u (t_obs k)) - y k‖ ^ 2) +
        (1 / 2) * ∫ x in Ω, (ellipticMaternOp γ δ (fun z ↦ m z - m_prior z) x) ^ 2 := by rfl

private lemma memLp_two_of_continuous_of_isBounded
    {α E : Type*} [PseudoMetricSpace α] [ProperSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [SecondCountableTopology α]
    {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    [NormedAddCommGroup E] {s : Set α} (hs : Bornology.IsBounded s)
    {g : α → E} (hg : Continuous g) :
    MeasureTheory.MemLp g 2 (μ.restrict s) := by
  have hK : IsCompact (closure s) := hs.isCompact_closure
  have : IsFiniteMeasure (μ.restrict (closure s)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  have htop : MeasureTheory.MemLp g ⊤ (μ.restrict (closure s)) :=
    memLp_top_of_bound hg.aestronglyMeasurable C
      ((ae_restrict_mem isClosed_closure.measurableSet).mono fun x hx ↦ hC x hx)
  exact (htop.mono_exponent le_top).mono_measure (Measure.restrict_mono_set μ subset_closure)

private lemma gradient_smul_eq {d_x : ℕ} (c : ℝ) (f : EuclideanSpace ℝ (Fin d_x) → ℝ) :
    gradient (c • f) = c • gradient f := by
  ext x i
  change gradient (c • f) x i = c * gradient f x i
  rw [TauCeti.PDE.gradient_apply_eq_fderiv, TauCeti.PDE.gradient_apply_eq_fderiv,
    fderiv_const_smul_field c]
  rfl

private lemma gradient_add_eq_of_diff {d_x : ℕ} {f g : EuclideanSpace ℝ (Fin d_x) → ℝ}
    {x : EuclideanSpace ℝ (Fin d_x)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    gradient (f + g) x = gradient f x + gradient g x := by
  ext i
  have hsum := (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  rw [PiLp.add_apply, TauCeti.PDE.gradient_apply_eq_fderiv,
    TauCeti.PDE.gradient_apply_eq_fderiv, TauCeti.PDE.gradient_apply_eq_fderiv, hsum]
  simp

/-- Parabolic state trial space
$\mathcal{U} := L^2((0, T); H^1(\Omega)) \cap C^0((0, T); L^2(\Omega))$:
every spatial slice $u(t, \cdot)$ for $t \in (0, T)$ is differentiable on $\Omega$ with
$u(t, \cdot) \in L^2(\Omega)$ and $\nabla u(t, \cdot) \in L^2(\Omega)$, $(u, \nabla u)$ belongs
to $L^2((0, T) \times \Omega)$, and $t \mapsto u(t, \cdot)$ is continuous on $(0, T)$ in the
$L^2(\Omega)$ norm. -/
def IsParabolicTrialField {d_x : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d_x))) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) : Prop :=
  (∀ t ∈ Ioo 0 T, (∀ x ∈ Ω, DifferentiableAt ℝ (u t) x) ∧
    MeasureTheory.MemLp (u t) 2 (volume.restrict Ω) ∧
    MeasureTheory.MemLp (gradient (u t)) 2 (volume.restrict Ω)) ∧
    MeasureTheory.MemLp (Function.uncurry u) 2
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict Ω)) ∧
    MeasureTheory.MemLp (Function.uncurry fun t x ↦ gradient (u t) x) 2
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict Ω)) ∧
    ∀ t₀ ∈ Ioo 0 T,
      Filter.Tendsto (fun t ↦ ∫ x in Ω, (u t x - u t₀ x) ^ 2) (𝓝[Ioo 0 T] t₀) (𝓝 0)
/-- Definitional unfolding of `IsParabolicTrialField`. -/
theorem isParabolicTrialField_def {d_x : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d_x))) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) :
    IsParabolicTrialField Ω T u =
      ((∀ t ∈ Ioo 0 T, (∀ x ∈ Ω, DifferentiableAt ℝ (u t) x) ∧
        MeasureTheory.MemLp (u t) 2 (volume.restrict Ω) ∧
        MeasureTheory.MemLp (gradient (u t)) 2 (volume.restrict Ω)) ∧
        MeasureTheory.MemLp (Function.uncurry u) 2
          ((volume.restrict (Ioo 0 T)).prod (volume.restrict Ω)) ∧
        MeasureTheory.MemLp (Function.uncurry fun t x ↦ gradient (u t) x) 2
          ((volume.restrict (Ioo 0 T)).prod (volume.restrict Ω)) ∧
        ∀ t₀ ∈ Ioo 0 T,
          Filter.Tendsto (fun t ↦ ∫ x in Ω, (u t x - u t₀ x) ^ 2) (𝓝[Ioo 0 T] t₀) (𝓝 0)) := by
  rfl
/-- Characterization of `IsParabolicTrialField`. -/
@[simp, grind =] theorem isParabolicTrialField_iff {d_x : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d_x))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ} :
    IsParabolicTrialField Ω T u ↔
      (∀ t ∈ Ioo 0 T, (∀ x ∈ Ω, DifferentiableAt ℝ (u t) x) ∧
        MeasureTheory.MemLp (u t) 2 (volume.restrict Ω) ∧
        MeasureTheory.MemLp (gradient (u t)) 2 (volume.restrict Ω)) ∧
        MeasureTheory.MemLp (Function.uncurry u) 2
          ((volume.restrict (Ioo 0 T)).prod (volume.restrict Ω)) ∧
        MeasureTheory.MemLp (Function.uncurry fun t x ↦ gradient (u t) x) 2
          ((volume.restrict (Ioo 0 T)).prod (volume.restrict Ω)) ∧
        ∀ t₀ ∈ Ioo 0 T,
          Filter.Tendsto (fun t ↦ ∫ x in Ω, (u t x - u t₀ x) ^ 2) (𝓝[Ioo 0 T] t₀) (𝓝 0) :=
  Iff.rfl

/-- Parabolic adjoint test space
$\mathcal{P} := L^2((0, T); H^1(\Omega)) \cap C^0((0, T); L^2(\Omega))$ for weak enforcement of
the advection-diffusion state and sensitivity equations. -/
def IsParabolicTestField {d_x : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d_x))) (T : ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) : Prop :=
  (∀ t ∈ Ioo 0 T, (∀ x ∈ Ω, DifferentiableAt ℝ (p t) x) ∧
    MeasureTheory.MemLp (p t) 2 (volume.restrict Ω) ∧
    MeasureTheory.MemLp (gradient (p t)) 2 (volume.restrict Ω)) ∧
    MeasureTheory.MemLp (Function.uncurry p) 2
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict Ω)) ∧
    MeasureTheory.MemLp (Function.uncurry fun t x ↦ gradient (p t) x) 2
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict Ω)) ∧
    ∀ t₀ ∈ Ioo 0 T,
      Filter.Tendsto (fun t ↦ ∫ x in Ω, (p t x - p t₀ x) ^ 2) (𝓝[Ioo 0 T] t₀) (𝓝 0)
/-- Definitional unfolding of `IsParabolicTestField`. -/
theorem isParabolicTestField_def {d_x : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d_x))) (T : ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) :
    IsParabolicTestField Ω T p =
      ((∀ t ∈ Ioo 0 T, (∀ x ∈ Ω, DifferentiableAt ℝ (p t) x) ∧
        MeasureTheory.MemLp (p t) 2 (volume.restrict Ω) ∧
        MeasureTheory.MemLp (gradient (p t)) 2 (volume.restrict Ω)) ∧
        MeasureTheory.MemLp (Function.uncurry p) 2
          ((volume.restrict (Ioo 0 T)).prod (volume.restrict Ω)) ∧
        MeasureTheory.MemLp (Function.uncurry fun t x ↦ gradient (p t) x) 2
          ((volume.restrict (Ioo 0 T)).prod (volume.restrict Ω)) ∧
        ∀ t₀ ∈ Ioo 0 T,
          Filter.Tendsto (fun t ↦ ∫ x in Ω, (p t x - p t₀ x) ^ 2) (𝓝[Ioo 0 T] t₀) (𝓝 0)) := by
  rfl
/-- Characterization of `IsParabolicTestField`. -/
@[simp, grind =] theorem isParabolicTestField_iff {d_x : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d_x))} {T : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ} :
    IsParabolicTestField Ω T p ↔
      (∀ t ∈ Ioo 0 T, (∀ x ∈ Ω, DifferentiableAt ℝ (p t) x) ∧
        MeasureTheory.MemLp (p t) 2 (volume.restrict Ω) ∧
        MeasureTheory.MemLp (gradient (p t)) 2 (volume.restrict Ω)) ∧
        MeasureTheory.MemLp (Function.uncurry p) 2
          ((volume.restrict (Ioo 0 T)).prod (volume.restrict Ω)) ∧
        MeasureTheory.MemLp (Function.uncurry fun t x ↦ gradient (p t) x) 2
          ((volume.restrict (Ioo 0 T)).prod (volume.restrict Ω)) ∧
        ∀ t₀ ∈ Ioo 0 T,
          Filter.Tendsto (fun t ↦ ∫ x in Ω, (p t x - p t₀ x) ^ 2) (𝓝[Ioo 0 T] t₀) (𝓝 0) :=
  Iff.rfl

/-- Exact coincidence $\mathcal{P} = \mathcal{U}$ of the parabolic test and trial spaces. -/
theorem isParabolicTestField_iff_isParabolicTrialField {d_x : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d_x))} {T : ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ} :
    IsParabolicTestField Ω T w ↔ IsParabolicTrialField Ω T w := Iff.rfl

/-- Bochner $L^2((0, T); H^1(\Omega))$ squared-norm integrability: for any trial field
$u \in \mathcal{U}$, $t \mapsto \int_\Omega u(t, x)^2\,dx + \int_\Omega \|\nabla u(t, x)\|^2\,dx$
is Lebesgue-integrable over $(0, T)$. -/
theorem IsParabolicTrialField.integrableOn_h1NormSq {d_x : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d_x))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ} (hu : IsParabolicTrialField Ω T u) :
    IntegrableOn (fun t ↦ (∫ x in Ω, (u t x) ^ 2) + ∫ x in Ω, ‖gradient (u t) x‖ ^ 2)
      (Ioo 0 T) volume := by
  have h1 : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin d_x) ↦ (u z.1 z.2) ^ 2)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict Ω)) := by
    simpa [Function.uncurry, Real.norm_eq_abs, sq_abs] using
      hu.2.1.integrable_norm_pow two_ne_zero
  have h2 : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin d_x) ↦ ‖gradient (u z.1) z.2‖ ^ 2)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict Ω)) := by
    simpa [Function.uncurry] using hu.2.2.1.integrable_norm_pow two_ne_zero
  exact h1.integral_prod_left.add h2.integral_prod_left

/-- The zero space-time field belongs to the parabolic trial space $\mathcal{U}$. -/
theorem isParabolicTrialField_zero {d_x : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d_x))) (T : ℝ) :
    IsParabolicTrialField Ω T 0 := by
  have hg0 : ∀ t : ℝ,
      gradient ((0 : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) t) = 0 := fun _ ↦ by
    ext x i; simp
  refine ⟨fun t _ ↦ ⟨fun _ _ ↦ differentiableAt_const 0, MemLp.zero, ?_⟩, ?_, ?_, fun _ _ ↦ ?_⟩
  · rw [hg0 t]; exact MemLp.zero
  · change MeasureTheory.MemLp 0 2 _; exact MemLp.zero
  · have hgu0 : (Function.uncurry fun t x ↦
        gradient ((0 : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) t) x) = 0 := by
      ext ⟨t, x⟩; rw [Function.uncurry_apply_pair, hg0 t]; rfl
    rw [hgu0]; exact MemLp.zero
  · have h0 : (fun _ : ℝ ↦ ∫ _ in Ω, ((0 : ℝ) - 0) ^ 2) = fun _ ↦ (0 : ℝ) := by ext; simp
    simpa [h0] using (tendsto_const_nhds (x := (0 : ℝ)))

/-- Closure of the parabolic trial space $\mathcal{U}$ under scalar multiplication. -/
theorem IsParabolicTrialField.smul {d_x : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d_x))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ} (hu : IsParabolicTrialField Ω T u) (c : ℝ) :
    IsParabolicTrialField Ω T (c • u) := by
  refine ⟨fun t ht ↦ ⟨fun x hx ↦ ((hu.1 t ht).1 x hx).const_smul c,
      ((hu.1 t ht).2.1).const_smul c, ?_⟩, ?_, ?_, fun t₀ ht₀ ↦ ?_⟩
  · rw [Pi.smul_apply, gradient_smul_eq]; exact ((hu.1 t ht).2.2).const_smul c
  · exact hu.2.1.const_smul c
  · have hgu : (Function.uncurry fun t x ↦ gradient ((c • u) t) x) =
        c • Function.uncurry fun t x ↦ gradient (u t) x := by
      ext ⟨t, x⟩; simp [gradient_smul_eq]
    rw [hgu]; exact hu.2.2.1.const_smul c
  · have hpt : (fun t ↦ ∫ x in Ω, ((c • u) t x - (c • u) t₀ x) ^ 2) =
        fun t ↦ c ^ 2 * ∫ x in Ω, (u t x - u t₀ x) ^ 2 := by
      ext t
      have hf : (fun x ↦ (c * u t x - c * u t₀ x) ^ 2) =
          fun x ↦ c ^ 2 * (u t x - u t₀ x) ^ 2 := by ext x; ring
      simp only [Pi.smul_apply, smul_eq_mul, hf, integral_const_mul]
    rw [hpt]; simpa [mul_zero] using (hu.2.2.2 t₀ ht₀).const_mul (c ^ 2)

/-- Closure of the parabolic trial space $\mathcal{U}$ under addition on any measurable spatial
domain $\Omega$. -/
theorem IsParabolicTrialField.add {d_x : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d_x))} (hΩ : MeasurableSet Ω) {T : ℝ}
    {u w : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ}
    (hu : IsParabolicTrialField Ω T u) (hw : IsParabolicTrialField Ω T w) :
    IsParabolicTrialField Ω T (u + w) := by
  refine ⟨fun t ht ↦ ⟨fun x hx ↦ ((hu.1 t ht).1 x hx).add ((hw.1 t ht).1 x hx),
      ((hu.1 t ht).2.1).add ((hw.1 t ht).2.1), ?_⟩,
      hu.2.1.add hw.2.1, ?_, fun t₀ ht₀ ↦ ?_⟩
  · refine (((hu.1 t ht).2.2).add ((hw.1 t ht).2.2)).ae_eq ?_
    exact (ae_restrict_mem hΩ).mono fun x hx ↦
      (gradient_add_eq_of_diff ((hu.1 t ht).1 x hx) ((hw.1 t ht).1 x hx)).symm
  · refine (hu.2.2.1.add hw.2.2.1).ae_eq ?_
    rw [Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_Ioo.prod hΩ)).mono fun z hz ↦
      (gradient_add_eq_of_diff ((hu.1 z.1 hz.1).1 z.2 hz.2)
        ((hw.1 z.1 hz.1).1 z.2 hz.2)).symm
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (((hu.2.2.2 t₀ ht₀).const_mul 2).add ((hw.2.2.2 t₀ ht₀).const_mul 2)))
      (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
    refine eventually_mem_nhdsWithin.mono fun t ht ↦ ?_
    have hdu : MeasureTheory.MemLp (u t - u t₀) 2 (volume.restrict Ω) :=
      (hu.1 t ht).2.1.sub (hu.1 t₀ ht₀).2.1
    have hdw : MeasureTheory.MemLp (w t - w t₀) 2 (volume.restrict Ω) :=
      (hw.1 t ht).2.1.sub (hw.1 t₀ ht₀).2.1
    have hiu : Integrable (fun x ↦ (u t x - u t₀ x) ^ 2) (volume.restrict Ω) := by
      simpa [Real.norm_eq_abs, sq_abs] using hdu.integrable_norm_pow two_ne_zero
    have hiw : Integrable (fun x ↦ (w t x - w t₀ x) ^ 2) (volume.restrict Ω) := by
      simpa [Real.norm_eq_abs, sq_abs] using hdw.integrable_norm_pow two_ne_zero
    have hiuw : Integrable (fun x ↦ ((u + w) t x - (u + w) t₀ x) ^ 2) (volume.restrict Ω) := by
      have hsum : (fun x ↦ ((u + w) t x - (u + w) t₀ x) ^ 2) =
          fun x ↦ ((u t - u t₀ + (w t - w t₀)) x) ^ 2 := by ext x; simp; ring
      rw [hsum]
      simpa [Real.norm_eq_abs, sq_abs] using (hdu.add hdw).integrable_norm_pow two_ne_zero
    have hrhs : Integrable (fun x ↦ 2 * (u t x - u t₀ x) ^ 2 + 2 * (w t x - w t₀ x) ^ 2)
        (volume.restrict Ω) := (hiu.const_mul 2).add (hiw.const_mul 2)
    have hmono := integral_mono hiuw hrhs fun x ↦ by
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg ((u t x - u t₀ x) - (w t x - w t₀ x))]
    rwa [integral_add (hiu.const_mul 2) (hiw.const_mul 2), integral_const_mul,
      integral_const_mul] at hmono

/-- Every $C^1$ space-time field on a bounded domain $\Omega$ belongs unconditionally to the
parabolic trial space $\mathcal{U}$. -/
theorem isParabolicTrialField_of_contDiff {d_x : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d_x))} (hΩ : Bornology.IsBounded Ω) (T : ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u)) :
    IsParabolicTrialField Ω T u := by
  have hIoo_bd : Bornology.IsBounded (Ioo (0 : ℝ) T) :=
    isCompact_Icc.isBounded.subset Ioo_subset_Icc_self
  refine ⟨fun t _ ↦ ⟨fun x _ ↦ (differentiableAt_space_of_uncurry hu t x).differentiableAt,
      memLp_two_of_continuous_of_isBounded hΩ
        (hu.continuous.comp (continuous_const.prodMk continuous_id)),
      memLp_two_of_continuous_of_isBounded hΩ
        ((continuous_uncurry_space_grad hu).comp (continuous_const.prodMk continuous_id))⟩,
    ?_, ?_, fun t₀ ht₀ ↦ ?_⟩
  · rw [Measure.prod_restrict]
    exact memLp_two_of_continuous_of_isBounded (hIoo_bd.prod hΩ) hu.continuous
  · rw [Measure.prod_restrict]
    exact memLp_two_of_continuous_of_isBounded (hIoo_bd.prod hΩ) (continuous_uncurry_space_grad hu)
  · let du : ℝ × EuclideanSpace ℝ (Fin d_x) → ℝ :=
      Function.uncurry fun t x ↦ deriv (fun τ ↦ u τ x) t
    have hdu_cont : Continuous du := continuous_uncurry_time_deriv hu
    obtain ⟨C, hC⟩ :=
      ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
        hΩ.isCompact_closure).exists_bound_of_continuousOn hdu_cont.continuousOn
    let M : ℝ := max C 0
    have hupper : Filter.Tendsto
        (fun t : ℝ ↦ volume.real (closure Ω) * (M ^ 2 * (t - t₀) ^ 2))
        (𝓝[Ioo 0 T] t₀) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ volume.real (closure Ω) * (M ^ 2 * (t - t₀) ^ 2)) :=
        continuous_const.mul (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))
      have h0 : volume.real (closure Ω) * (M ^ 2 * (t₀ - t₀) ^ 2) = 0 := by ring
      rw [← h0]
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
    refine eventually_mem_nhdsWithin.mono fun t ht ↦ ?_
    have hpt : ∀ x ∈ closure Ω, (u t x - u t₀ x) ^ 2 ≤ M ^ 2 * (t - t₀) ^ 2 := fun x hx ↦ by
      have hd : ∀ τ ∈ uIcc t₀ t, HasDerivAt (fun s ↦ u s x) (du (τ, x)) τ := fun τ _ ↦ by
        have h := hasDerivAt_time_of_uncurry hu τ x
        simpa [du, h.deriv] using h
      have hii : IntervalIntegrable (fun τ ↦ du (τ, x)) volume t₀ t :=
        (hdu_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable t₀ t
      have hftc : (∫ τ in t₀..t, du (τ, x)) = u t x - u t₀ x :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd hii
      have hbd : ∀ τ ∈ uIoc t₀ t, ‖du (τ, x)‖ ≤ M := fun τ hτ ↦ by
        have hτ_icc : τ ∈ Icc (0 : ℝ) T := by
          rw [Set.mem_uIoc] at hτ
          rcases hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;>
            linarith [ht₀.1, ht₀.2, ht.1, ht.2]
        exact (hC (τ, x) ⟨hτ_icc, hx⟩).trans (le_max_left C 0)
      have hnorm : |u t x - u t₀ x| ≤ M * |t - t₀| := by
        rw [← Real.norm_eq_abs, ← hftc]
        exact intervalIntegral.norm_integral_le_of_norm_le_const hbd
      have hsq : |u t x - u t₀ x| ^ 2 ≤ (M * |t - t₀|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hnorm 2
      simpa only [sq_abs, mul_pow] using hsq
    have hi_cl : IntegrableOn (fun x ↦ (u t x - u t₀ x) ^ 2) (closure Ω) volume :=
      (((hu.continuous.comp (continuous_const.prodMk continuous_id)).sub
        (hu.continuous.comp (continuous_const.prodMk continuous_id))).pow 2
          ).continuousOn.integrableOn_compact hΩ.isCompact_closure
    have hi_const : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d_x) ↦ M ^ 2 * (t - t₀) ^ 2)
        (closure Ω) volume :=
      continuousOn_const.integrableOn_compact hΩ.isCompact_closure
    calc (∫ x in Ω, (u t x - u t₀ x) ^ 2)
        ≤ ∫ x in closure Ω, (u t x - u t₀ x) ^ 2 :=
          setIntegral_mono_set hi_cl (ae_of_all _ fun _ ↦ sq_nonneg _)
            (ae_of_all _ subset_closure)
      _ ≤ ∫ x in closure Ω, M ^ 2 * (t - t₀) ^ 2 :=
          setIntegral_mono_on hi_cl hi_const isClosed_closure.measurableSet hpt
      _ = volume.real (closure Ω) * (M ^ 2 * (t - t₀) ^ 2) := by
          rw [setIntegral_const, smul_eq_mul]

/-- First-order Lagrangian functional $\mathcal{L}^g(u, p, q, m)$ enforcing the weak
advection-diffusion state equation against $p$ and squared initial condition against $q$. -/
def firstOrderLagrangian {d_x K d_y : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d_x))) (T κ σ : ℝ)
    (v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    (t_obs : Fin K → ℝ)
    (B : Fin K → ((EuclideanSpace ℝ (Fin d_x) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_y)))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) (active : Finset (Fin K))
    (γ δ : ℝ) (m_prior : EuclideanSpace ℝ (Fin d_x) → ℝ)
    (u p : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ)
    (q m : EuclideanSpace ℝ (Fin d_x) → ℝ) : ℝ :=
  contMapCost Ω σ t_obs B y active γ δ m_prior u m +
    (∫ t in (0 : ℝ)..T, ∫ x in Ω,
      (deriv (fun τ ↦ u τ x) t * p t x + κ * ⟪gradient (u t) x, gradient (p t) x⟫_ℝ +
        ⟪v x, gradient (u t) x⟫_ℝ * p t x)) +
    ∫ x in Ω, q x * (u 0 x - squaredInitialCond m x)
/-- Definitional unfolding of `firstOrderLagrangian`. -/
theorem firstOrderLagrangian_def {d_x K d_y : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d_x)))
    (T κ σ : ℝ) (v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    (t_obs : Fin K → ℝ)
    (B : Fin K → ((EuclideanSpace ℝ (Fin d_x) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_y)))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) (active : Finset (Fin K))
    (γ δ : ℝ) (m_prior : EuclideanSpace ℝ (Fin d_x) → ℝ)
    (u p : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) (q m : EuclideanSpace ℝ (Fin d_x) → ℝ) :
    firstOrderLagrangian Ω T κ σ v t_obs B y active γ δ m_prior u p q m =
      contMapCost Ω σ t_obs B y active γ δ m_prior u m +
        (∫ t in (0 : ℝ)..T, ∫ x in Ω,
          (deriv (fun τ ↦ u τ x) t * p t x + κ * ⟪gradient (u t) x, gradient (p t) x⟫_ℝ +
            ⟪v x, gradient (u t) x⟫_ℝ * p t x)) +
        ∫ x in Ω, q x * (u 0 x - squaredInitialCond m x) := by rfl

/-- When $u$ solves the strong forward advection-diffusion PDE on $(0, T) \times \Omega$ with
homogeneous Neumann boundary conditions and $u(0, x) = m(x)^2$ on $\Omega$,
`firstOrderLagrangian` coincides with `contMapCost`. -/
theorem firstOrderLagrangian_eq_contMapCost_of_forward {d_x K d_y : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d_x))} {D : MeasureTheory.GaussGreenBundle d_x}
    (hΩ_bd : Bornology.IsBounded Ω)
    (hGG : MeasureTheory.IsGaussGreenBoundaryDomain Ω D)
    {T κ σ : ℝ} (hT : 0 ≤ T)
    {v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x)} (hv : Continuous v)
    (t_obs : Fin K → ℝ)
    (B : Fin K → ((EuclideanSpace ℝ (Fin d_x) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_y)))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) (active : Finset (Fin K))
    (γ δ : ℝ) (m_prior : EuclideanSpace ℝ (Fin d_x) → ℝ)
    {u p : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ} {q m : EuclideanSpace ℝ (Fin d_x) → ℝ}
    (hu_t : ContDiff ℝ 1 (Function.uncurry u))
    (hu_x : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (u t)) (hp_x : ∀ t ∈ Ioo 0 T, ContDiff ℝ 1 (p t))
    (hpde : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, advectionDiffusionOp κ v u t x = 0)
    (hbc : ∀ t ∈ Ioo 0 T, ∀ x ∈ frontier Ω, ⟪gradient (u t) x, D.outwardNormal x⟫_ℝ = 0)
    (hu0 : ∀ x ∈ Ω, u 0 x = squaredInitialCond m x) :
    firstOrderLagrangian Ω T κ σ v t_obs B y active γ δ m_prior u p q m =
      contMapCost Ω σ t_obs B y active γ δ m_prior u m := by
  rw [firstOrderLagrangian_def]
  have hic0 : (∫ x in Ω, q x * (u 0 x - squaredInitialCond m x)) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hu0 x hx, sub_self, mul_zero]
  have hpde0 : (∫ t in (0 : ℝ)..T, ∫ x in Ω,
      (deriv (fun τ ↦ u τ x) t * p t x + κ * ⟪gradient (u t) x, gradient (p t) x⟫_ℝ +
        ⟪v x, gradient (u t) x⟫_ℝ * p t x)) = 0 := by
    rw [intervalIntegral.integral_of_le hT, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    have hdu_c : Continuous fun x ↦ deriv (fun τ ↦ u τ x) t :=
      (continuous_uncurry_time_deriv hu_t).comp (continuous_const.prodMk continuous_id)
    have hc1 : Continuous fun x ↦ deriv (fun τ ↦ u τ x) t * p t x :=
      hdu_c.mul (hp_x t ht).continuous
    have hc2 : Continuous fun x ↦ κ * ⟪gradient (u t) x, gradient (p t) x⟫_ℝ :=
      continuous_const.mul
        ((TauCeti.PDE.contDiff_gradient (k := 1) (hu_x t ht)).continuous.inner
          (TauCeti.PDE.contDiff_gradient (k := 0) (hp_x t ht)).continuous)
    have hc3 : Continuous fun x ↦ ⟪v x, gradient (u t) x⟫_ℝ * p t x :=
      (hv.inner (TauCeti.PDE.contDiff_gradient (k := 1) (hu_x t ht)).continuous).mul
        (hp_x t ht).continuous
    have hclap : Continuous fun x ↦ (-κ * Δ (u t) x) * p t x :=
      (continuous_const.mul (hu_x t ht).continuous_laplacian).mul (hp_x t ht).continuous
    have hadd1 := setIntegral_add_of_cont hΩ_bd (hc1.add hc2) hc3
    have hadd2 := setIntegral_add_of_cont hΩ_bd hc1 hc2
    have hadd3 := setIntegral_add_of_cont hΩ_bd hc1 hclap
    have hadd4 := setIntegral_add_of_cont hΩ_bd (hc1.add hclap) hc3
    have hmul : (∫ x in Ω, κ * ⟪gradient (u t) x, gradient (p t) x⟫_ℝ) =
        κ * ∫ x in Ω, ⟪gradient (u t) x, gradient (p t) x⟫_ℝ := integral_const_mul _ _
    have hlap := neumann_laplacian_ibp hΩ_bd hGG κ (hu_x t ht) (hp_x t ht) (hbc t ht)
    have hzero : (∫ x in Ω,
        ((fun x ↦ deriv (fun τ ↦ u τ x) t * p t x) +
          fun x ↦ (-κ * Δ (u t) x) * p t x) x +
          ⟪v x, gradient (u t) x⟫_ℝ * p t x) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hz := hpde t ht x hx; simp only [advectionDiffusionOp_apply] at hz
      change deriv (fun τ ↦ u τ x) t * p t x + (-κ * Δ (u t) x) * p t x +
          ⟪v x, gradient (u t) x⟫_ℝ * p t x = 0
      calc deriv (fun τ ↦ u τ x) t * p t x + (-κ * Δ (u t) x) * p t x +
            ⟪v x, gradient (u t) x⟫_ℝ * p t x
          = (deriv (fun τ ↦ u τ x) t - κ * Δ (u t) x + ⟪v x, gradient (u t) x⟫_ℝ) * p t x := by
            ring
        _ = 0 := by rw [hz, zero_mul]
    rw [hadd4] at hzero
    change (∫ x in Ω, deriv (fun τ ↦ u τ x) t * p t x + -κ * Δ (u t) x * p t x) +
        ∫ (x : EuclideanSpace ℝ (Fin d_x)) in Ω, ⟪v x, gradient (u t) x⟫_ℝ * p t x = 0 at hzero
    rw [hadd3] at hzero
    change (∫ x in Ω,
        ((fun x ↦ deriv (fun τ ↦ u τ x) t * p t x) +
          fun x ↦ κ * ⟪gradient (u t) x, gradient (p t) x⟫_ℝ) x +
          ⟪v x, gradient (u t) x⟫_ℝ * p t x) = 0
    rw [hadd1]
    change (∫ x in Ω, deriv (fun τ ↦ u τ x) t * p t x +
        κ * ⟪gradient (u t) x, gradient (p t) x⟫_ℝ) +
        ∫ x in Ω, ⟪v x, gradient (u t) x⟫_ℝ * p t x = 0
    rw [hadd2, hmul, ← hlap]
    exact hzero
  rw [hpde0, hic0, add_zero, add_zero]

/-- Weak adjoint residual tested against a state perturbation $\hat{u}$. -/
def adjointWeakResidual {d_x K d_y : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d_x))) (T κ σ : ℝ)
    (v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    (t_obs : Fin K → ℝ)
    (B : Fin K → ((EuclideanSpace ℝ (Fin d_x) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_y)))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) (active : Finset (Fin K))
    (u p u_hat : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) : ℝ :=
  (1 / σ ^ 2) * (∑ k ∈ active, ⟪B k (u (t_obs k)) - y k, B k (u_hat (t_obs k))⟫_ℝ) +
    ∫ t in (0 : ℝ)..T, ∫ x in Ω,
      (-u_hat t x * deriv (fun τ ↦ p τ x) t + κ * ⟪gradient (u_hat t) x, gradient (p t) x⟫_ℝ +
        ⟪v x, gradient (u_hat t) x⟫_ℝ * p t x)
/-- Definitional unfolding of `adjointWeakResidual`. -/
theorem adjointWeakResidual_def {d_x K d_y : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d_x)))
    (T κ σ : ℝ) (v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    (t_obs : Fin K → ℝ)
    (B : Fin K → ((EuclideanSpace ℝ (Fin d_x) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_y)))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) (active : Finset (Fin K))
    (u p u_hat : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) :
    adjointWeakResidual Ω T κ σ v t_obs B y active u p u_hat =
      (1 / σ ^ 2) * (∑ k ∈ active, ⟪B k (u (t_obs k)) - y k, B k (u_hat (t_obs k))⟫_ℝ) +
        ∫ t in (0 : ℝ)..T, ∫ x in Ω,
          (-u_hat t x * deriv (fun τ ↦ p τ x) t +
            κ * ⟪gradient (u_hat t) x, gradient (p t) x⟫_ℝ +
            ⟪v x, gradient (u_hat t) x⟫_ℝ * p t x) := by rfl

/-- First variation $\delta_u \mathcal{L}^g \hat{u}$ of `firstOrderLagrangian` in state direction
$\hat{u}$ under $p(T, x) = 0$ and $q(x) = p(0, x)$ on $\Omega$. -/
theorem deriv_firstOrderLagrangian_u {d_x K d_y : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d_x))} (hΩ_open : IsOpen Ω) (hΩ_bd : Bornology.IsBounded Ω)
    {T κ σ : ℝ} (hT : 0 ≤ T)
    {v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x)} (hv : Continuous v)
    (t_obs : Fin K → ℝ)
    (B : Fin K → ((EuclideanSpace ℝ (Fin d_x) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_y)))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) (active : Finset (Fin K))
    (γ δ : ℝ) (m_prior : EuclideanSpace ℝ (Fin d_x) → ℝ)
    {u p u_hat : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ} {q m : EuclideanSpace ℝ (Fin d_x) → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hu_hat : ContDiff ℝ 1 (Function.uncurry u_hat))
    (hp : ContDiff ℝ 1 (Function.uncurry p)) (hq : Continuous q) (hm : Continuous m)
    (hpT : ∀ x ∈ Ω, p T x = 0) (hqp : ∀ x ∈ Ω, q x = p 0 x) :
    deriv (fun ε : ℝ ↦ firstOrderLagrangian Ω T κ σ v t_obs B y active γ δ m_prior
      (fun t x ↦ u t x + ε * u_hat t x) p q m) 0 =
      adjointWeakResidual Ω T κ σ v t_obs B y active u p u_hat := by
  have hquad : (fun ε : ℝ ↦ firstOrderLagrangian Ω T κ σ v t_obs B y active γ δ m_prior
      (fun t x ↦ u t x + ε * u_hat t x) p q m) =
      fun ε : ℝ ↦ firstOrderLagrangian Ω T κ σ v t_obs B y active γ δ m_prior u p q m +
        ε * ((1 / σ ^ 2) * (∑ k ∈ active, ⟪B k (u (t_obs k)) - y k, B k (u_hat (t_obs k))⟫_ℝ) +
          (∫ t in (0 : ℝ)..T, ∫ x in Ω, weakFwdIntegrand κ v u_hat p t x) +
          ∫ x in Ω, q x * u_hat 0 x) +
        ε ^ 2 * ((1 / (2 * σ ^ 2)) * ∑ k ∈ active, ‖B k (u_hat (t_obs k))‖ ^ 2) := by
    ext ε
    have hmis : (∑ k ∈ active, ‖B k (fun x ↦ u (t_obs k) x + ε * u_hat (t_obs k) x) - y k‖ ^ 2) =
        (∑ k ∈ active, ‖B k (u (t_obs k)) - y k‖ ^ 2) +
          2 * ε * (∑ k ∈ active, ⟪B k (u (t_obs k)) - y k, B k (u_hat (t_obs k))⟫_ℝ) +
          ε ^ 2 * ∑ k ∈ active, ‖B k (u_hat (t_obs k))‖ ^ 2 := by
      have hterm : ∀ k ∈ active,
          ‖B k (fun x ↦ u (t_obs k) x + ε * u_hat (t_obs k) x) - y k‖ ^ 2 =
            ‖B k (u (t_obs k)) - y k‖ ^ 2 +
              2 * ε * ⟪B k (u (t_obs k)) - y k, B k (u_hat (t_obs k))⟫_ℝ +
              ε ^ 2 * ‖B k (u_hat (t_obs k))‖ ^ 2 := fun k _ ↦ by
        have hlin : B k (fun x ↦ u (t_obs k) x + ε * u_hat (t_obs k) x) - y k =
            (B k (u (t_obs k)) - y k) + ε • B k (u_hat (t_obs k)) := by
          change B k (u (t_obs k) + ε • u_hat (t_obs k)) - y k = _
          rw [map_add, map_smul]; abel
        rw [hlin, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
          sq_abs]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    have hpde := weakFwd_linear_left (κ := κ) hΩ_bd (T := T) ε hv hu hu_hat hp
    have hic : (∫ x in Ω, q x * ((u 0 x + ε * u_hat 0 x) - squaredInitialCond m x)) =
        (∫ x in Ω, q x * (u 0 x - squaredInitialCond m x)) + ε * ∫ x in Ω, q x * u_hat 0 x := by
      have hf : (fun x ↦ q x * ((u 0 x + ε * u_hat 0 x) - squaredInitialCond m x)) =
          fun x ↦ q x * (u 0 x - squaredInitialCond m x) + ε * (q x * u_hat 0 x) := by ext x; ring
      have hc0 : Continuous fun x ↦ q x * (u 0 x - squaredInitialCond m x) :=
        hq.mul ((hu.continuous.comp (continuous_const.prodMk continuous_id)).sub
          (by rw [squaredInitialCond_def]; exact hm.pow 2))
      have hc1 : Continuous fun x ↦ ε * (q x * u_hat 0 x) :=
        continuous_const.mul
          (hq.mul (hu_hat.continuous.comp (continuous_const.prodMk continuous_id)))
      rw [hf, setIntegral_add_of_cont hΩ_bd hc0 hc1, integral_const_mul]
    simp only [firstOrderLagrangian_def, contMapCost_def]
    change ((1 / (2 * σ ^ 2)) * ∑ k ∈ active,
        ‖B k (fun x ↦ u (t_obs k) x + ε * u_hat (t_obs k) x) - y k‖ ^ 2 +
        (1 / 2) * ∫ x in Ω, ellipticMaternOp γ δ (fun z ↦ m z - m_prior z) x ^ 2) +
        (∫ t in (0 : ℝ)..T, ∫ x in Ω,
          weakFwdIntegrand κ v (fun t x ↦ u t x + ε * u_hat t x) p t x) +
        ∫ x in Ω, q x * (u 0 x + ε * u_hat 0 x - squaredInitialCond m x) = _
    rw [hmis, hpde, hic]
    change _ = (((1 / (2 * σ ^ 2)) * ∑ k ∈ active, ‖B k (u (t_obs k)) - y k‖ ^ 2 +
        (1 / 2) * ∫ x in Ω, ellipticMaternOp γ δ (fun z ↦ m z - m_prior z) x ^ 2) +
        (∫ t in (0 : ℝ)..T, ∫ x in Ω, weakFwdIntegrand κ v u p t x) +
        ∫ x in Ω, q x * (u 0 x - squaredInitialCond m x)) +
      ε * ((1 / σ ^ 2) * (∑ k ∈ active, ⟪B k (u (t_obs k)) - y k, B k (u_hat (t_obs k))⟫_ℝ) +
        (∫ t in (0 : ℝ)..T, ∫ x in Ω, weakFwdIntegrand κ v u_hat p t x) +
        ∫ x in Ω, q x * u_hat 0 x) +
      ε ^ 2 * ((1 / (2 * σ ^ 2)) * ∑ k ∈ active, ‖B k (u_hat (t_obs k))‖ ^ 2)
    ring
  rw [hquad, (hasDerivAt_quad_zero _ _ _).deriv]
  have hibp := weakFwd_sub_weakAdj_eq (κ := κ) hΩ_bd hT hv hu_hat hp
  have hT0 : (∫ x in Ω, u_hat T x * p T x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hpT x hx, mul_zero]
  have hq0 : (∫ x in Ω, q x * u_hat 0 x) = ∫ x in Ω, u_hat 0 x * p 0 x :=
    setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ by rw [hqp x hx, mul_comm]
  rw [adjointWeakResidual_def]
  change _ = 1 / σ ^ 2 * _ + ∫ t in (0 : ℝ)..T, ∫ x in Ω, weakAdjIntegrand κ v u_hat p t x
  linarith

/-- Weak form $(G(m), \hat{m})$ of the cost-functional gradient in direction $\hat{m}$. -/
def costGradWeak {d_x : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d_x))) (γ δ : ℝ)
    (m_prior : EuclideanSpace ℝ (Fin d_x) → ℝ) (p0 m m_hat : EuclideanSpace ℝ (Fin d_x) → ℝ) :
    ℝ :=
  (∫ x in Ω, ellipticMaternOp γ δ (fun z ↦ m z - m_prior z) x * ellipticMaternOp γ δ m_hat x) -
    ∫ x in Ω, 2 * p0 x * m x * m_hat x
/-- Definitional unfolding of `costGradWeak`. -/
theorem costGradWeak_def {d_x : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d_x))) (γ δ : ℝ)
    (m_prior p0 m m_hat : EuclideanSpace ℝ (Fin d_x) → ℝ) :
    costGradWeak Ω γ δ m_prior p0 m m_hat =
      (∫ x in Ω, ellipticMaternOp γ δ (fun z ↦ m z - m_prior z) x *
        ellipticMaternOp γ δ m_hat x) - ∫ x in Ω, 2 * p0 x * m x * m_hat x := by rfl

/-- Strong interior form $G(m)(x) = \mathcal{A}^2(m - m_{\mathrm{prior}})(x) - 2 p(0, x) m(x)$
of the cost-functional gradient. -/
def costGradStrong {d_x : ℕ} (γ δ : ℝ) (m_prior p0 m : EuclideanSpace ℝ (Fin d_x) → ℝ)
    (x : EuclideanSpace ℝ (Fin d_x)) : ℝ :=
  ellipticMaternOp γ δ (ellipticMaternOp γ δ (fun z ↦ m z - m_prior z)) x - 2 * p0 x * m x
/-- Definitional unfolding of `costGradStrong`. -/
theorem costGradStrong_def {d_x : ℕ} (γ δ : ℝ) (m_prior p0 m : EuclideanSpace ℝ (Fin d_x) → ℝ) :
    costGradStrong γ δ m_prior p0 m =
      fun x ↦ ellipticMaternOp γ δ (ellipticMaternOp γ δ (fun z ↦ m z - m_prior z)) x -
        2 * p0 x * m x := by rfl
/-- Pointwise evaluation of `costGradStrong`. -/
@[simp, grind =] theorem costGradStrong_apply {d_x : ℕ} (γ δ : ℝ)
    (m_prior p0 m : EuclideanSpace ℝ (Fin d_x) → ℝ) (x : EuclideanSpace ℝ (Fin d_x)) :
    costGradStrong γ δ m_prior p0 m x =
      ellipticMaternOp γ δ (ellipticMaternOp γ δ (fun z ↦ m z - m_prior z)) x -
        2 * p0 x * m x := by rfl

private lemma priorReg_quad_expand {d_x : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d_x))}
    (hΩ : Bornology.IsBounded Ω) (γ δ ε : ℝ)
    {w m_hat : EuclideanSpace ℝ (Fin d_x) → ℝ} (hw : ContDiff ℝ 2 w)
    (hm_hat : ContDiff ℝ 2 m_hat) :
    (1 / 2 : ℝ) * (∫ x in Ω, (ellipticMaternOp γ δ (fun z ↦ w z + ε * m_hat z) x) ^ 2) =
      (1 / 2) * (∫ x in Ω, (ellipticMaternOp γ δ w x) ^ 2) +
        ε * (∫ x in Ω, ellipticMaternOp γ δ w x * ellipticMaternOp γ δ m_hat x) +
        ε ^ 2 * ((1 / 2) * ∫ x in Ω, (ellipticMaternOp γ δ m_hat x) ^ 2) := by
  have hcAw := continuous_ellipticMaternOp γ δ hw
  have hcAh := continuous_ellipticMaternOp γ δ hm_hat
  have hfun : (fun x ↦ (ellipticMaternOp γ δ (fun z ↦ w z + ε * m_hat z) x) ^ 2) =
      fun x ↦ ((ellipticMaternOp γ δ w x) ^ 2 +
        2 * ε * (ellipticMaternOp γ δ w x * ellipticMaternOp γ δ m_hat x)) +
        ε ^ 2 * (ellipticMaternOp γ δ m_hat x) ^ 2 := by
    ext x
    rw [ellipticMaternOp_add γ δ hw (contDiff_const.mul hm_hat) x,
      ellipticMaternOp_const_mul γ δ ε hm_hat x]; ring
  have hc0 : Continuous fun x ↦ (ellipticMaternOp γ δ w x) ^ 2 := hcAw.pow 2
  have hc1 : Continuous fun x ↦ 2 * ε * (ellipticMaternOp γ δ w x * ellipticMaternOp γ δ m_hat x) :=
    continuous_const.mul (hcAw.mul hcAh)
  have hc2 : Continuous fun x ↦ ε ^ 2 * (ellipticMaternOp γ δ m_hat x) ^ 2 :=
    continuous_const.mul (hcAh.pow 2)
  have hadd1 := setIntegral_add_of_cont hΩ (hc0.add hc1) hc2
  have hadd2 := setIntegral_add_of_cont hΩ hc0 hc1
  change (1 / 2 : ℝ) * (∫ x in Ω, ellipticMaternOp γ δ (fun z ↦ w z + ε * m_hat z) x ^ 2) = _
  rw [hfun]
  change (1 / 2 : ℝ) * (∫ x in Ω,
      (((fun x ↦ ellipticMaternOp γ δ w x ^ 2) +
        fun x ↦ 2 * ε * (ellipticMaternOp γ δ w x * ellipticMaternOp γ δ m_hat x)) x +
        ε ^ 2 * ellipticMaternOp γ δ m_hat x ^ 2)) = _
  rw [hadd1]
  change (1 / 2 : ℝ) * ((∫ x in Ω,
      ellipticMaternOp γ δ w x ^ 2 +
        2 * ε * (ellipticMaternOp γ δ w x * ellipticMaternOp γ δ m_hat x)) +
      ∫ x in Ω, ε ^ 2 * ellipticMaternOp γ δ m_hat x ^ 2) = _
  rw [hadd2, integral_const_mul, integral_const_mul]; ring

/-- First variation $\delta_m \mathcal{L}^g \hat{m}$ of `firstOrderLagrangian` in parameter
direction $\hat{m}$ when $q(x) = p(0, x)$ on $\Omega$, yielding `costGradWeak`. -/
theorem deriv_firstOrderLagrangian_m {d_x K d_y : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d_x))} (hΩ_open : IsOpen Ω) (hΩ_bd : Bornology.IsBounded Ω)
    (T κ σ : ℝ) (v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    (t_obs : Fin K → ℝ)
    (B : Fin K → ((EuclideanSpace ℝ (Fin d_x) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_y)))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) (active : Finset (Fin K))
    (γ δ : ℝ) {m_prior : EuclideanSpace ℝ (Fin d_x) → ℝ}
    (u p : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ)
    {q m m_hat : EuclideanSpace ℝ (Fin d_x) → ℝ}
    (hm : ContDiff ℝ 2 m) (hm_prior : ContDiff ℝ 2 m_prior) (hm_hat : ContDiff ℝ 2 m_hat)
    (hu0 : Continuous (u 0)) (hq : Continuous q) (hqp : ∀ x ∈ Ω, q x = p 0 x) :
    deriv (fun ε : ℝ ↦ firstOrderLagrangian Ω T κ σ v t_obs B y active γ δ m_prior u p q
      (fun x ↦ m x + ε * m_hat x)) 0 =
      costGradWeak Ω γ δ m_prior (p 0) m m_hat := by
  have hquad : (fun ε : ℝ ↦ firstOrderLagrangian Ω T κ σ v t_obs B y active γ δ m_prior u p q
      (fun x ↦ m x + ε * m_hat x)) =
      fun ε : ℝ ↦ firstOrderLagrangian Ω T κ σ v t_obs B y active γ δ m_prior u p q m +
        ε * ((∫ x in Ω, ellipticMaternOp γ δ (fun z ↦ m z - m_prior z) x *
            ellipticMaternOp γ δ m_hat x) - ∫ x in Ω, q x * (2 * m x * m_hat x)) +
        ε ^ 2 * ((1 / 2) * (∫ x in Ω, (ellipticMaternOp γ δ m_hat x) ^ 2) -
          ∫ x in Ω, q x * (m_hat x) ^ 2) := by
    ext ε
    have hreg : (1 / 2 : ℝ) * (∫ x in Ω,
        (ellipticMaternOp γ δ (fun z ↦ (m z + ε * m_hat z) - m_prior z) x) ^ 2) =
        (1 / 2) * (∫ x in Ω, (ellipticMaternOp γ δ (fun z ↦ m z - m_prior z) x) ^ 2) +
          ε * (∫ x in Ω, ellipticMaternOp γ δ (fun z ↦ m z - m_prior z) x *
            ellipticMaternOp γ δ m_hat x) +
          ε ^ 2 * ((1 / 2) * ∫ x in Ω, (ellipticMaternOp γ δ m_hat x) ^ 2) := by
      have hsub : (fun z ↦ (m z + ε * m_hat z) - m_prior z) =
          fun z ↦ (m z - m_prior z) + ε * m_hat z := by ext z; ring
      rw [hsub]
      exact priorReg_quad_expand hΩ_bd γ δ ε (hm.sub hm_prior) hm_hat
    have hic : (∫ x in Ω, q x * (u 0 x - squaredInitialCond (fun z ↦ m z + ε * m_hat z) x)) =
        ((∫ x in Ω, q x * (u 0 x - squaredInitialCond m x)) -
          ε * ∫ x in Ω, q x * (2 * m x * m_hat x)) -
          ε ^ 2 * ∫ x in Ω, q x * (m_hat x) ^ 2 := by
      have hfun : (fun x ↦ q x * (u 0 x - squaredInitialCond (fun z ↦ m z + ε * m_hat z) x)) =
          fun x ↦ (q x * (u 0 x - squaredInitialCond m x) - ε * (q x * (2 * m x * m_hat x))) -
            ε ^ 2 * (q x * (m_hat x) ^ 2) := by
        ext x; rw [squaredInitialCond_line_expand]; ring
      have hc0 : Continuous fun x ↦ q x * (u 0 x - squaredInitialCond m x) :=
        hq.mul (hu0.sub (by rw [squaredInitialCond_def]; exact hm.continuous.pow 2))
      have hc1 : Continuous fun x ↦ ε * (q x * (2 * m x * m_hat x)) :=
        continuous_const.mul (hq.mul ((continuous_const.mul hm.continuous).mul hm_hat.continuous))
      have hc2 : Continuous fun x ↦ ε ^ 2 * (q x * (m_hat x) ^ 2) :=
        continuous_const.mul (hq.mul (hm_hat.continuous.pow 2))
      have hsub1 := setIntegral_sub_of_cont hΩ_bd (hc0.sub hc1) hc2
      have hsub2 := setIntegral_sub_of_cont hΩ_bd hc0 hc1
      rw [hfun]
      change (∫ x in Ω,
          ((fun x ↦ q x * (u 0 x - squaredInitialCond m x)) -
            fun x ↦ ε * (q x * (2 * m x * m_hat x))) x -
            ε ^ 2 * (q x * m_hat x ^ 2)) = _
      rw [hsub1]
      change (∫ x in Ω, q x * (u 0 x - squaredInitialCond m x) -
          ε * (q x * (2 * m x * m_hat x))) -
          ∫ x in Ω, ε ^ 2 * (q x * m_hat x ^ 2) = _
      rw [hsub2, integral_const_mul, integral_const_mul]
    simp only [firstOrderLagrangian_def, contMapCost_def]
    rw [hreg, hic]; ring
  rw [hquad, (hasDerivAt_quad_zero _ _ _).deriv, costGradWeak_def]
  congr 1
  exact setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ by rw [hqp x hx]; ring

/-- Total directional derivative of the reduced cost functional
$\varepsilon \mapsto \mathcal{J}(u(m + \varepsilon \hat{m}), m + \varepsilon \hat{m})$ along a
state trajectory with sensitivity $\hat{u}$ satisfying $\hat{u}(0) = 2 m \hat{m}$ and weak
forward evolution, paired with an adjoint solution $p$. -/
theorem deriv_reducedContMapCost {d_x K d_y : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d_x))} (hΩ_open : IsOpen Ω) (hΩ_bd : Bornology.IsBounded Ω)
    {T κ σ : ℝ} (hT : 0 ≤ T) (hσ : σ ≠ 0)
    {v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x)} (hv : Continuous v)
    (t_obs : Fin K → ℝ)
    (B : Fin K → ((EuclideanSpace ℝ (Fin d_x) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_y)))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) (active : Finset (Fin K))
    (γ δ : ℝ) {m_prior m m_hat : EuclideanSpace ℝ (Fin d_x) → ℝ}
    {u_curve : ℝ → ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ}
    {u_hat p : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ}
    (hm : ContDiff ℝ 2 m) (hm_prior : ContDiff ℝ 2 m_prior) (hm_hat : ContDiff ℝ 2 m_hat)
    (hu_hat : ContDiff ℝ 1 (Function.uncurry u_hat)) (hp : ContDiff ℝ 1 (Function.uncurry p))
    (hobs_deriv : ∀ k ∈ active, HasDerivAt (fun ε ↦ B k (u_curve ε (t_obs k)))
      (B k (u_hat (t_obs k))) 0)
    (hsens_weak : (∫ t in (0 : ℝ)..T, ∫ x in Ω,
      (deriv (fun τ ↦ u_hat τ x) t * p t x + κ * ⟪gradient (u_hat t) x, gradient (p t) x⟫_ℝ +
        ⟪v x, gradient (u_hat t) x⟫_ℝ * p t x)) = 0)
    (hsens_ic : ∀ x ∈ Ω, u_hat 0 x = 2 * m x * m_hat x)
    (hadj : adjointWeakResidual Ω T κ σ v t_obs B y active (u_curve 0) p u_hat = 0)
    (hpT : ∀ x ∈ Ω, p T x = 0) :
    deriv (fun ε : ℝ ↦ contMapCost Ω σ t_obs B y active γ δ m_prior
      (u_curve ε) (fun x ↦ m x + ε * m_hat x)) 0 =
      costGradWeak Ω γ δ m_prior (p 0) m m_hat := by
  have hmis_d : HasDerivAt (fun ε : ℝ ↦ (1 / (2 * σ ^ 2)) *
      ∑ k ∈ active, ‖B k (u_curve ε (t_obs k)) - y k‖ ^ 2)
      ((1 / σ ^ 2) *
        ∑ k ∈ active, ⟪B k (u_curve 0 (t_obs k)) - y k, B k (u_hat (t_obs k))⟫_ℝ) 0 := by
    have hsum : HasDerivAt (fun ε ↦ ∑ k ∈ active, ‖B k (u_curve ε (t_obs k)) - y k‖ ^ 2)
        (∑ k ∈ active, 2 * ⟪B k (u_curve 0 (t_obs k)) - y k, B k (u_hat (t_obs k))⟫_ℝ) 0 := by
      refine HasDerivAt.fun_sum fun k hk ↦ ?_
      have hd_sub : HasDerivAt (fun ε ↦ B k (u_curve ε (t_obs k)) - y k)
          (B k (u_hat (t_obs k))) 0 := by simpa using (hobs_deriv k hk).sub_const (y k)
      have hnsq := (hasStrictFDerivAt_norm_sq (B k (u_curve 0 (t_obs k)) - y k)).hasFDerivAt
      have hcomp := hnsq.comp_hasDerivAt (0 : ℝ) hd_sub
      refine hcomp.congr_deriv ?_
      simp [two_smul, inner_sub_left]; ring
    convert hsum.const_mul (1 / (2 * σ ^ 2)) using 1
    rw [← Finset.mul_sum]; field_simp
  have hreg_d : HasDerivAt (fun ε : ℝ ↦ (1 / 2) * ∫ x in Ω,
      (ellipticMaternOp γ δ (fun z ↦ (m z + ε * m_hat z) - m_prior z) x) ^ 2)
      (∫ x in Ω, ellipticMaternOp γ δ (fun z ↦ m z - m_prior z) x *
        ellipticMaternOp γ δ m_hat x) 0 := by
    have heq : (fun ε : ℝ ↦ (1 / 2) * ∫ x in Ω,
        (ellipticMaternOp γ δ (fun z ↦ (m z + ε * m_hat z) - m_prior z) x) ^ 2) =
        fun ε ↦ (1 / 2) * (∫ x in Ω, (ellipticMaternOp γ δ (fun z ↦ m z - m_prior z) x) ^ 2) +
          ε * (∫ x in Ω, ellipticMaternOp γ δ (fun z ↦ m z - m_prior z) x *
            ellipticMaternOp γ δ m_hat x) +
          ε ^ 2 * ((1 / 2) * ∫ x in Ω, (ellipticMaternOp γ δ m_hat x) ^ 2) := by
      ext ε
      have hsub : (fun z ↦ (m z + ε * m_hat z) - m_prior z) =
          fun z ↦ (m z - m_prior z) + ε * m_hat z := by ext z; ring
      rw [hsub]; exact priorReg_quad_expand hΩ_bd γ δ ε (hm.sub hm_prior) hm_hat
    rw [heq]; exact hasDerivAt_quad_zero _ _ _
  have htot := hmis_d.fun_add hreg_d
  change deriv (fun ε ↦ (1 / (2 * σ ^ 2)) * _ + (1 / 2) * _) 0 = _
  rw [htot.deriv]
  have hibp := weakFwd_sub_weakAdj_eq (κ := κ) hΩ_bd hT hv hu_hat hp
  have hfwd0 : (∫ t in (0 : ℝ)..T, ∫ x in Ω, weakFwdIntegrand κ v u_hat p t x) = 0 := hsens_weak
  have hT0 : (∫ x in Ω, u_hat T x * p T x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hpT x hx, mul_zero]
  have hic_eq : (∫ x in Ω, u_hat 0 x * p 0 x) = ∫ x in Ω, 2 * p 0 x * m x * m_hat x :=
    setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ by rw [hsens_ic x hx]; ring
  rw [adjointWeakResidual_def] at hadj
  rw [costGradWeak_def]
  change (1 / σ ^ 2) *
      (∑ k ∈ active, ⟪B k (u_curve 0 (t_obs k)) - y k, B k (u_hat (t_obs k))⟫_ℝ) +
      (∫ x in Ω, ellipticMaternOp γ δ (fun z ↦ m z - m_prior z) x *
        ellipticMaternOp γ δ m_hat x) = _
  have hadj' : (1 / σ ^ 2) * (∑ k ∈ active,
      ⟪B k (u_curve 0 (t_obs k)) - y k, B k (u_hat (t_obs k))⟫_ℝ) +
      (∫ t in (0 : ℝ)..T, ∫ x in Ω, weakAdjIntegrand κ v u_hat p t x) = 0 := hadj
  linarith

/-- Under Robin boundary conditions on $\mathcal{A}(m - m_{\mathrm{prior}})$ and $\hat{m}$, the
weak gradient equals the $L^2(\Omega)$ inner product with `costGradStrong`. -/
theorem costGradWeak_eq_strong_robin {d_x : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d_x))}
    {D : MeasureTheory.GaussGreenBundle d_x}
    (hΩ : Bornology.IsBounded Ω) (hGG : MeasureTheory.IsGaussGreenBoundaryDomain Ω D)
    (γ δ β : ℝ) {m_prior p0 m m_hat : EuclideanSpace ℝ (Fin d_x) → ℝ}
    (hm : ContDiff ℝ 4 m) (hm_prior : ContDiff ℝ 4 m_prior) (hm_hat : ContDiff ℝ 2 m_hat)
    (hp0 : Continuous p0)
    (hbc_Am : ∀ x ∈ frontier Ω,
      γ * ⟪gradient (ellipticMaternOp γ δ (fun z ↦ m z - m_prior z)) x, D.outwardNormal x⟫_ℝ +
        β * ellipticMaternOp γ δ (fun z ↦ m z - m_prior z) x = 0)
    (hbc_hat : ∀ x ∈ frontier Ω,
      γ * ⟪gradient m_hat x, D.outwardNormal x⟫_ℝ + β * m_hat x = 0) :
    costGradWeak Ω γ δ m_prior p0 m m_hat =
      ∫ x in Ω, costGradStrong γ δ m_prior p0 m x * m_hat x := by
  rw [costGradWeak_def, ellipticMaternOp_sq_robin hΩ hGG γ δ β hm hm_prior hm_hat hbc_Am hbc_hat]
  have hcA2 : Continuous (ellipticMaternOp γ δ (ellipticMaternOp γ δ (fun z ↦ m z - m_prior z))) :=
    continuous_ellipticMaternOp γ δ
      (contDiff_ellipticMaternOp γ δ (hm.sub hm_prior) (by norm_num))
  have hc1 : Continuous fun x ↦
      ellipticMaternOp γ δ (ellipticMaternOp γ δ (fun z ↦ m z - m_prior z)) x * m_hat x :=
    hcA2.mul hm_hat.continuous
  have hc2 : Continuous fun x ↦ 2 * p0 x * m x * m_hat x :=
    ((continuous_const.mul hp0).mul hm.continuous).mul hm_hat.continuous
  have hsub := setIntegral_sub_of_cont hΩ hc1 hc2
  change (∫ x in Ω,
      ellipticMaternOp γ δ (ellipticMaternOp γ δ (fun z ↦ m z - m_prior z)) x * m_hat x) -
      ∫ x in Ω, 2 * p0 x * m x * m_hat x = _
  rw [← hsub]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [costGradStrong_apply]; ring)

/-- Riesz uniqueness of the strong gradient: any continuous field $G$ representing
`costGradWeak` in $L^2(\Omega)$ for all Robin-admissible $C^2$ directions $\hat{m}$ coincides
with `costGradStrong` everywhere on $\Omega$. -/
theorem eqOn_costGradStrong_of_robin_weak {d_x : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d_x))}
    {D : MeasureTheory.GaussGreenBundle d_x}
    (hΩ_open : IsOpen Ω) (hΩ_bd : Bornology.IsBounded Ω)
    (hGG : MeasureTheory.IsGaussGreenBoundaryDomain Ω D)
    (γ δ β : ℝ) {m_prior p0 m G : EuclideanSpace ℝ (Fin d_x) → ℝ}
    (hm : ContDiff ℝ 4 m) (hm_prior : ContDiff ℝ 4 m_prior)
    (hp0 : Continuous p0) (hG : Continuous G)
    (hbc_Am : ∀ x ∈ frontier Ω,
      γ * ⟪gradient (ellipticMaternOp γ δ (fun z ↦ m z - m_prior z)) x, D.outwardNormal x⟫_ℝ +
        β * ellipticMaternOp γ δ (fun z ↦ m z - m_prior z) x = 0)
    (hrep : ∀ m_hat : EuclideanSpace ℝ (Fin d_x) → ℝ, ContDiff ℝ 2 m_hat →
      (∀ x ∈ frontier Ω, γ * ⟪gradient m_hat x, D.outwardNormal x⟫_ℝ + β * m_hat x = 0) →
      (∫ x in Ω, G x * m_hat x) = costGradWeak Ω γ δ m_prior p0 m m_hat) :
    ∀ x ∈ Ω, G x = costGradStrong γ δ m_prior p0 m x := by
  have hcS : Continuous (costGradStrong γ δ m_prior p0 m) :=
    (continuous_ellipticMaternOp γ δ
      (contDiff_ellipticMaternOp γ δ (hm.sub hm_prior) (by norm_num))).sub
      ((continuous_const.mul hp0).mul hm.continuous)
  refine eqOn_of_setIntegral_mul_eq_of_isOpen hΩ_open hG hcS fun φ hφ _ hsupp ↦ ?_
  have hbc_φ := robin_bc_of_tsupport_subset_open hΩ_open γ β D.outwardNormal hsupp
  rw [hrep φ (hφ.of_le (WithTop.coe_le_coe.mpr le_top)) hbc_φ,
    costGradWeak_eq_strong_robin hΩ_bd hGG γ δ β hm hm_prior
      (hφ.of_le (WithTop.coe_le_coe.mpr le_top)) hp0 hbc_Am hbc_φ]

end CostFunctionalAndFirstOrderAdjoint

end Papers.arxiv_2601_05868

end
