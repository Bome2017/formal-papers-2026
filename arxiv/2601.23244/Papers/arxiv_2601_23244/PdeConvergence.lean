module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hailiang Liu, Laura Zinnel,
   "A Primal-Dual Level Set Method for Computing Geodesic Distances",
   arXiv:2601.23244 (v1), https://arxiv.org/abs/2601.23244.
   Original paper copyright (c) 2026 Hailiang Liu, Laura Zinnel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_23244.EquilibriumAnalysis

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.Prod

/-!
# High-Resolution PDE System and Exponential Lyapunov Convergence

Formalization of Sections 3.1 and 3.3 of Liu and Zinnel (`arXiv:2601.23244v1`):
difference-quotient and forward-Euler correspondence between semi-discrete PDHG updates and the
high-resolution PDE system, uniqueness via $L^2([0, 1])$ energy integration by parts (both under
explicit trajectory bounds and under global `LipschitzWith` gradient regularity), variation-of-
constants dual tube bounds, 1D Poincaré inequality, exponential Lyapunov decay (Theorem 5), $L^2$
Cauchy trajectory convergence, and a non-stationary horizontal-plane witness. Equilibrium geodesic
results from Sections 3.1–3.2 are re-exported from `Papers.arxiv_2601_23244.EquilibriumAnalysis`.

## Main declarations and source correspondence

- Section 3.1, `\label{sec:PDEsystem}` and Theorem 3 (`ll. 413–448`):
  `Papers.arxiv_2601_23244.regDualStep_sub_div_eq`,
  `Papers.arxiv_2601_23244.pdhgPrimalStep_sub_div_eq`,
  `Papers.arxiv_2601_23244.pdhgStep_eq_euler_pdeRHS`,
  `Papers.arxiv_2601_23244.pdhgPde_unique_of_lipschitz`,
  `Papers.arxiv_2601_23244.pdhgPde_unique_of_lipschitzWith_gradient`.
- Section 3.3, Assumption A and `\label{thm5}` (Theorem 5, `ll. 543–662`):
  `Papers.arxiv_2601_23244.pdhgPde_dual_bound`,
  `Papers.arxiv_2601_23244.pdhgPde_dual_plus_alpha_deriv_bound`,
  `Papers.arxiv_2601_23244.four_mul_integral_norm_sq_le_integral_norm_curveVel_sq`,
  `Papers.arxiv_2601_23244.pdhgLyapunov_hasDerivWithinAt_le`,
  `Papers.arxiv_2601_23244.pdhgPde_exponential_convergence`,
  `Papers.arxiv_2601_23244.pdhgPde_exponential_l2_cauchy`,
  `Papers.arxiv_2601_23244.pdhgPde_exponential_convergence_witness`.

## Formalization Notes

- Section 3.3, proof of Theorem 5 (`ll. 591–593`, `arXiv:2601.23244v1`): in $\mathbb{R}^3$,
  $-2\mu\alpha(\nabla\phi(\gamma)\cdot\gamma')^2$ is not identically equal to
  $-2\mu\alpha|\nabla\phi(\gamma)|^2|\gamma'|^2$ (for nonzero tangential variations
  $\gamma' \perp \nabla\phi(\gamma)$, $(\nabla\phi(\gamma)\cdot\gamma')^2 = 0 <
  |\nabla\phi(\gamma)|^2|\gamma'|^2$). Retaining the Dirichlet gradient dissipation term
  $-2\mu\int_0^1 |\dot{\gamma}'|^2\,dt$ (dropped at `l. 607`) and applying the 1D Poincaré
  inequality $\int_0^1 |\dot{\gamma}'|^2\,dt \ge 4\int_0^1 |\gamma'|^2\,dt$ yields exponential
  Lyapunov decay $J(U(s)) \le J(U(S))e^{-\beta(s - S)}$ for all $\varepsilon > \nu / 8$ and
  $1/2 < \alpha\varepsilon < 1$ (`Papers.arxiv_2601_23244.pdhgPde_exponential_convergence`).
-/

public section

namespace Papers.arxiv_2601_23244

open EuclideanGeometry Filter MeasureTheory Set
open scoped InnerProductSpace Matrix RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Section 3.1: Difference-quotient identities, PDE system, and equilibrium structure -/

/-- Difference-quotient identity for the regularized dual update `regDualStep`:
$(\lambda_{k+1}(t) - \lambda_k(t)) / \tau_\lambda
= -\frac{\varepsilon}{1 + \varepsilon\tau_\lambda}\lambda_k(t)
+ \frac{1}{1 + \varepsilon\tau_\lambda}\varphi(\gamma_k(t))$. -/
theorem regDualStep_sub_div_eq (φ : ℝ³ → ℝ) {ε τLam : ℝ}
    (hτ : τLam ≠ 0) (hden : 1 + ε * τLam ≠ 0) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) :
    (regDualStep φ ε τLam lam γ t - lam t) / τLam =
      -(ε / (1 + ε * τLam)) * lam t + (1 / (1 + ε * τLam)) * φ (γ t) := by
  rw [regDualStep_apply]
  field_simp [hτ, hden]
  ring

/-- Difference-quotient identity for the accelerated PDHG primal update `pdhgPrimalStep`:
$(\gamma_{k+1}(t) - \gamma_k(t)) / \tau_\gamma
= \ddot{\gamma}_k(t) - \left[\left(1 - \frac{1 + \omega}{1 + \varepsilon\tau_\lambda}
\varepsilon\tau_\lambda\right)\lambda_k(t)
+ \frac{(1 + \omega)\tau_\lambda}{1 + \varepsilon\tau_\lambda}\varphi(\gamma_k(t))\right]
\nabla\varphi(\gamma_k(t))$. -/
theorem pdhgPrimalStep_sub_div_eq (φ : ℝ³ → ℝ) {ε τLam τGam ω : ℝ}
    (hτ : τGam ≠ 0) (hden : 1 + ε * τLam ≠ 0) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) :
    τGam⁻¹ • (pdhgPrimalStep φ ε τLam τGam ω lam γ t - γ t) =
      curveAccel γ t -
        ((1 - ((1 + ω) / (1 + ε * τLam)) * ε * τLam) * lam t +
          ((1 + ω) * τLam / (1 + ε * τLam)) * φ (γ t)) • gradient φ (γ t) := by
  rw [pdhgPrimalStep_apply, sub_sub_cancel_left, smul_neg, smul_smul, inv_mul_cancel₀ hτ, one_smul,
    neg_add_rev, neg_neg, add_comm, ← sub_eq_add_neg, pdhgExtrapolatedDual_apply,
    extrapolatedDual_apply, regDualStep_apply]
  congr 2
  field_simp [hden]
  ring

/-- Exact forward-Euler correspondence between `pdhgStep` and the high-resolution PDE right-hand
side when $\tau = \tau_\gamma = \frac{\tau_\lambda}{1 + \varepsilon\tau_\lambda}$ and
$\alpha = (1 + \omega)\tau$. -/
theorem pdhgStep_eq_euler_pdeRHS (φ : ℝ³ → ℝ) {ε τLam τGam ω τ α : ℝ}
    (hden : 1 + ε * τLam ≠ 0) (hτLam : τ = τLam / (1 + ε * τLam))
    (hτGam : τGam = τ) (hα : α = (1 + ω) * τ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) :
    pdhgStep φ ε τLam τGam ω (lam, γ) =
      (fun t ↦ lam t + τ * (-ε * lam t + φ (γ t)),
       fun t ↦ γ t + τ • (curveAccel γ t -
         ((1 - α * ε) * lam t + α * φ (γ t)) • gradient φ (γ t))) := by
  refine Prod.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_)
  · simp only [pdhgStep_apply, regDualStep_apply, hτLam]
    field_simp [hden]
    ring
  · simp only [pdhgStep_apply, pdhgPrimalStep_apply, hτGam,
      pdhgExtrapolatedDual_eq_convex_comb φ hden (hα.trans (by rw [hτLam]))]
    rw [sub_eq_add_neg, ← smul_neg]
    refine congrArg (fun x : ℝ³ ↦ γ t + τ • x) ?_
    abel

private lemma uncurry_fst_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} (hf : ContDiff ℝ 1 (Function.uncurry f)) (s t : ℝ) :
    HasDerivAt (fun u ↦ f u t) (fderiv ℝ (Function.uncurry f) (s, t) (1, 0)) s := by
  have hp : HasDerivAt (fun u : ℝ ↦ (u, t)) (1, 0) s :=
    HasFDerivAtFilter.prodMk (hasDerivAt_id' s) (hasDerivAt_const s t)
  exact (hf.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s hp

private lemma uncurry_fst_derivWithin_eq_rhs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} (hf : ContDiff ℝ 1 (Function.uncurry f)) {S : Set ℝ} {u : ℝ}
    (hu : UniqueDiffWithinAt ℝ S u) (t : ℝ) {rhs : E}
    (hrhs : HasDerivWithinAt (fun τ ↦ f τ t) rhs S u) :
    fderiv ℝ (Function.uncurry f) (u, t) (1, 0) = rhs :=
  ((uncurry_fst_hasDerivAt hf u t).hasDerivWithinAt.derivWithin hu).symm.trans
    (hrhs.derivWithin hu)

/-- Uniqueness for the high-resolution PDHG PDE system on $[0, S]$ via $L^2([0, 1])$ energy
integration by parts (Theorem 3): when $\varphi$ and $\nabla\varphi$ are continuous and satisfy
Lipschitz and boundedness bounds along the trajectories and
$\lambda_i, \gamma_i \in C^1([0, S] \times [0, 1])$, two solutions with identical initial data at
$s = 0$ coincide on $[0, S] \times [0, 1]$. -/
theorem pdhgPde_unique_of_lipschitz {φ : ℝ³ → ℝ} {ε α S L : ℝ} (hS : 0 ≤ S) (hL : 0 ≤ L)
    (hφ_cont : Continuous φ) (hgrad_cont : Continuous (gradient φ))
    {p q : ℝ³} {lam₁ lam₂ : ℝ → ℝ → ℝ} {γ₁ γ₂ : ℝ → ℝ → ℝ³}
    (hsol₁ : IsPdhgPdeSolution φ ε α p q (Set.Icc 0 S) lam₁ γ₁)
    (hsol₂ : IsPdhgPdeSolution φ ε α p q (Set.Icc 0 S) lam₂ γ₂)
    (hlam₁_smooth : ContDiff ℝ 1 (Function.uncurry lam₁))
    (hlam₂_smooth : ContDiff ℝ 1 (Function.uncurry lam₂))
    (hgam₁_smooth : ContDiff ℝ 1 (Function.uncurry γ₁))
    (hgam₂_smooth : ContDiff ℝ 1 (Function.uncurry γ₂))
    (hinit_lam : ∀ t ∈ Set.Icc (0 : ℝ) 1, lam₁ 0 t = lam₂ 0 t)
    (hinit_gam : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ₁ 0 t = γ₂ 0 t)
    (hφ_lip : ∀ s ∈ Set.Icc 0 S, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |φ (γ₁ s t) - φ (γ₂ s t)| ≤ L * ‖γ₁ s t - γ₂ s t‖)
    (hg_lip : ∀ s ∈ Set.Icc 0 S, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖gradient φ (γ₁ s t) - gradient φ (γ₂ s t)‖ ≤ L * ‖γ₁ s t - γ₂ s t‖)
    (hg_bdd : ∀ s ∈ Set.Icc 0 S, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖gradient φ (γ₁ s t)‖ ≤ L)
    (hc_bdd : ∀ s ∈ Set.Icc 0 S, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(1 - α * ε) * lam₂ s t + α * φ (γ₂ s t)| ≤ L) :
    ∀ s ∈ Set.Icc 0 S, ∀ t ∈ Set.Icc (0 : ℝ) 1, lam₁ s t = lam₂ s t ∧ γ₁ s t = γ₂ s t := by
  let dlam : ℝ → ℝ → ℝ := fun u t ↦ lam₁ u t - lam₂ u t
  let dgam : ℝ → ℝ → ℝ³ := fun u t ↦ γ₁ u t - γ₂ u t
  have hdlam_smooth : ContDiff ℝ 1 (Function.uncurry dlam) := hlam₁_smooth.sub hlam₂_smooth
  have hdgam_smooth : ContDiff ℝ 1 (Function.uncurry dgam) := hgam₁_smooth.sub hgam₂_smooth
  let u_lam : ℝ → ℝ → ℝ := fun u t ↦ fderiv ℝ (Function.uncurry dlam) (u, t) (1, 0)
  let v_gam : ℝ → ℝ → ℝ³ := fun u t ↦ fderiv ℝ (Function.uncurry dgam) (u, t) (1, 0)
  have hu_cont : Continuous (Function.uncurry u_lam) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous).comp
      (hdlam_smooth.fderiv_right (m := 0) (by norm_num)).continuous
  have hv_cont : Continuous (Function.uncurry v_gam) :=
    ((ContinuousLinearMap.apply ℝ ℝ³ ((1 : ℝ), (0 : ℝ))).continuous).comp
      (hdgam_smooth.fderiv_right (m := 0) (by norm_num)).continuous
  let F : ℝ → ℝ → ℝ := fun u t ↦ dlam u t ^ 2 + ‖dgam u t‖ ^ 2
  let F' : ℝ → ℝ → ℝ := fun u t ↦ 2 * dlam u t * u_lam u t + 2 * ⟪dgam u t, v_gam u t⟫_ℝ
  have hF_cont : Continuous (Function.uncurry F) :=
    (hdlam_smooth.continuous.pow 2).add (hdgam_smooth.continuous.norm.pow 2)
  have hF'_cont : Continuous (Function.uncurry F') :=
    ((continuous_const.mul hdlam_smooth.continuous).mul hu_cont).add
      (continuous_const.mul (hdgam_smooth.continuous.inner (𝕜 := ℝ) hv_cont))
  let E : ℝ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..1, F u t
  have hE0 : E 0 = 0 := by
    have h0 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, F 0 t = 0 := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      simp [F, dlam, dgam, hinit_lam t ht, hinit_gam t ht]
    rw [show E 0 = ∫ t in (0 : ℝ)..1, F 0 t from rfl,
      intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hF'_cont.continuousOn (s := Set.Icc (-1) (S + 1) ×ˢ Set.Icc 0 1))
  have hF_deriv : ∀ u t : ℝ, HasDerivAt (fun x ↦ F x t) (F' u t) u := fun u t ↦ by
    have h1 : HasDerivAt (fun x ↦ dlam x t ^ 2) (2 * dlam u t * u_lam u t) u := by
      have hd := uncurry_fst_hasDerivAt hdlam_smooth u t
      convert hd.mul hd using 1
      · ext x; simp [sq]
      · dsimp only [u_lam]; ring
    have h2 : HasDerivAt (fun x ↦ ‖dgam x t‖ ^ 2) (2 * ⟪dgam u t, v_gam u t⟫_ℝ) u := by
      have hd := uncurry_fst_hasDerivAt hdgam_smooth u t
      convert hd.inner ℝ hd using 1
      · ext x; rw [real_inner_self_eq_norm_sq]
      · dsimp only [v_gam]; rw [real_inner_comm (v_gam u t) (dgam u t)]; ring
    exact h1.add h2
  have hE_deriv : ∀ u ∈ Set.Ioo (-1) (S + 1), HasDerivAt E (∫ t in (0 : ℝ)..1, F' u t) u :=
    fun u hu ↦
      (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (s := Set.Icc (-1) (S + 1)) (bound := fun _ ↦ M)
        (Icc_mem_nhds hu.1 hu.2)
        (Eventually.of_forall fun x ↦
          (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        ((hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
        ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun t ht x hx ↦ by
          rw [uIoc_of_le zero_le_one] at ht; exact hM (x, t) ⟨hx, Ioc_subset_Icc_self ht⟩)
        intervalIntegrable_const (Eventually.of_forall fun t _ x _ ↦ hF_deriv x t)).2
  have hE_cont : ContinuousOn E (Set.Icc 0 S) := fun u hu ↦
    (hE_deriv u ⟨by linarith [hu.1], by linarith [hu.2]⟩).continuousAt.continuousWithinAt
  let K : ℝ := 2 * |ε| + 2 * L + 2 * L * (|1 - α * ε| + |α| * L) + 2 * L ^ 2
  have hE_bound : ∀ u ∈ Set.Ioo 0 S, deriv E u ≤ K * E u := fun u hu ↦ by
    have hu_Icc := Ioo_subset_Icc_self hu
    have hu_Ioo : u ∈ Set.Ioo (-1) (S + 1) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hud := uniqueDiffOn_Icc (hu.1.trans hu.2) u hu_Icc
    rw [(hE_deriv u hu_Ioo).deriv]
    have hu_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        u_lam u t = (-ε * lam₁ u t + φ (γ₁ u t)) - (-ε * lam₂ u t + φ (γ₂ u t)) :=
      fun t ht ↦ uncurry_fst_derivWithin_eq_rhs hdlam_smooth hud t
        (((isPdhgPdeSolution_iff.mp hsol₁).2.2 u hu_Icc t ht).1.sub
          ((isPdhgPdeSolution_iff.mp hsol₂).2.2 u hu_Icc t ht).1)
    have hv_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        v_gam u t =
          (curveAccel (γ₁ u) t - ((1 - α * ε) * lam₁ u t + α * φ (γ₁ u t)) • gradient φ (γ₁ u t)) -
          (curveAccel (γ₂ u) t -
            ((1 - α * ε) * lam₂ u t + α * φ (γ₂ u t)) • gradient φ (γ₂ u t)) :=
      fun t ht ↦ uncurry_fst_derivWithin_eq_rhs hdgam_smooth hud t
        (((isPdhgPdeSolution_iff.mp hsol₁).2.2 u hu_Icc t ht).2.sub
          ((isPdhgPdeSolution_iff.mp hsol₂).2.2 u hu_Icc t ht).2)
    have hγ₁_C2 := ((isPdhgPdeSolution_iff.mp hsol₁).2.1 u hu_Icc).2
    have hγ₂_C2 := ((isPdhgPdeSolution_iff.mp hsol₂).2.1 u hu_Icc).2
    have hdgam_C2 : ContDiffOn ℝ 2 (dgam u) (Set.Icc 0 1) := hγ₁_C2.sub hγ₂_C2
    have hdgam0 : dgam u 0 = 0 := by
      simp [dgam, ((isPdhgPdeSolution_iff.mp hsol₁).1 u hu_Icc).1,
        ((isPdhgPdeSolution_iff.mp hsol₂).1 u hu_Icc).1]
    have hdgam1 : dgam u 1 = 0 := by
      simp [dgam, ((isPdhgPdeSolution_iff.mp hsol₁).1 u hu_Icc).2,
        ((isPdhgPdeSolution_iff.mp hsol₂).1 u hu_Icc).2]
    have hibp : ∫ t in (0 : ℝ)..1, ⟪dgam u t, curveAccel (γ₁ u) t - curveAccel (γ₂ u) t⟫_ℝ ≤ 0 := by
      have h := integral_inner_curveVel_eq_sub hdgam_C2 (hdgam_C2.of_le one_le_two)
      rw [hdgam0, hdgam1, inner_zero_right, inner_zero_right, sub_self, zero_sub] at h
      have hcongr : ∫ t in (0 : ℝ)..1, ⟪dgam u t, curveAccel (γ₁ u) t - curveAccel (γ₂ u) t⟫_ℝ =
          ∫ t in (0 : ℝ)..1, ⟪curveAccel (dgam u) t, dgam u t⟫_ℝ := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le zero_le_one] at ht
        rw [← curveAccel_sub ht hγ₁_C2 hγ₂_C2, real_inner_comm]
      linarith [intervalIntegral.integral_nonneg (μ := volume) zero_le_one
        fun t (_ : t ∈ Set.Icc (0 : ℝ) 1) ↦ real_inner_self_nonneg (x := curveVel (dgam u) t)]
    let G : ℝ → ℝ := fun t ↦
      2 * dlam u t * u_lam u t -
        2 * ⟪dgam u t,
          ((1 - α * ε) * lam₁ u t + α * φ (γ₁ u t)) • gradient φ (γ₁ u t) -
          ((1 - α * ε) * lam₂ u t + α * φ (γ₂ u t)) • gradient φ (γ₂ u t)⟫_ℝ
    have hG_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, G t ≤ K * F u t := fun t ht ↦ by
      dsimp only [G, F]
      set a := dlam u t
      set b := ‖dgam u t‖
      have hb_nn : 0 ≤ b := norm_nonneg _
      have h1 : |u_lam u t| ≤ |ε| * |a| + L * b := by
        rw [hu_eq t ht,
          show (-ε * lam₁ u t + φ (γ₁ u t)) - (-ε * lam₂ u t + φ (γ₂ u t)) =
            (-ε) * a + (φ (γ₁ u t) - φ (γ₂ u t)) by dsimp only [a, dlam]; ring]
        exact (abs_add_le _ _).trans
          (add_le_add (by rw [abs_mul, abs_neg]) (hφ_lip u hu_Icc t ht))
      set c₁ := (1 - α * ε) * lam₁ u t + α * φ (γ₁ u t)
      set c₂ := (1 - α * ε) * lam₂ u t + α * φ (γ₂ u t)
      have hc_diff : |c₁ - c₂| ≤ |1 - α * ε| * |a| + |α| * L * b := by
        rw [show c₁ - c₂ = (1 - α * ε) * a + α * (φ (γ₁ u t) - φ (γ₂ u t)) by
          dsimp only [c₁, c₂, a, dlam]; ring]
        refine (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) ?_)
        rw [abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hφ_lip u hu_Icc t ht) (abs_nonneg _)
      have h2 : ‖c₁ • gradient φ (γ₁ u t) - c₂ • gradient φ (γ₂ u t)‖ ≤
          (L * (|α| * L) + L ^ 2) * b + (L * |1 - α * ε|) * |a| := by
        rw [show c₁ • gradient φ (γ₁ u t) - c₂ • gradient φ (γ₂ u t) =
          (c₁ - c₂) • gradient φ (γ₁ u t) + c₂ • (gradient φ (γ₁ u t) - gradient φ (γ₂ u t)) by
          rw [sub_smul, smul_sub]; abel]
        have hn := norm_add_le ((c₁ - c₂) • gradient φ (γ₁ u t))
          (c₂ • (gradient φ (γ₁ u t) - gradient φ (γ₂ u t)))
        rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs] at hn
        have hp1 := mul_le_mul hc_diff (hg_bdd u hu_Icc t ht) (norm_nonneg _) (by positivity)
        have hp2 := mul_le_mul (hc_bdd u hu_Icc t ht) (hg_lip u hu_Icc t ht) (norm_nonneg _) hL
        linarith
      have ht1 : 2 * a * u_lam u t ≤ 2 * |a| * (|ε| * |a| + L * b) :=
        (le_abs_self _).trans <| by
          rw [abs_mul, abs_mul, Nat.abs_ofNat]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have ht2 : -2 * ⟪dgam u t, c₁ • gradient φ (γ₁ u t) - c₂ • gradient φ (γ₂ u t)⟫_ℝ ≤
          2 * b * ((L * (|α| * L) + L ^ 2) * b + (L * |1 - α * ε|) * |a|) := by
        have hcs := abs_real_inner_le_norm (dgam u t)
          (c₁ • gradient φ (γ₁ u t) - c₂ • gradient φ (γ₂ u t))
        have hle := neg_le_abs
          (2 * ⟪dgam u t, c₁ • gradient φ (γ₁ u t) - c₂ • gradient φ (γ₂ u t)⟫_ℝ)
        rw [abs_mul, Nat.abs_ofNat] at hle
        have hmul := hcs.trans (mul_le_mul_of_nonneg_left h2 hb_nn)
        dsimp only [b] at hmul ⊢; linarith
      have hab : 2 * |a| * b ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_abs a, sq_nonneg (|a| - b)]
      have hcross : (L + L * |1 - α * ε|) * (2 * |a| * b) ≤
          (L + L * |1 - α * ε|) * (a ^ 2 + b ^ 2) :=
        mul_le_mul_of_nonneg_left hab (by positivity)
      rw [← sq_abs a] at *
      have ha_rem : 0 ≤ (K - (2 * |ε| + L + L * |1 - α * ε|)) * |a| ^ 2 := by
        dsimp only [K]; ring_nf; positivity
      have hb_rem : 0 ≤ (K - (L + L * |1 - α * ε| + 2 * L * (|α| * L) + 2 * L ^ 2)) * b ^ 2 := by
        dsimp only [K]; ring_nf; positivity
      ring_nf at ht1 ht2 hcross ha_rem hb_rem ⊢
      dsimp only [a, b] at ht1 ht2 hcross ha_rem hb_rem ⊢
      simp only [sub_eq_add_neg] at ht1 ht2 hcross ha_rem hb_rem ⊢
      linarith
    have hG_cont : Continuous G := by
      have : Continuous (dlam u) :=
        hdlam_smooth.continuous.comp (continuous_const.prodMk continuous_id)
      have : Continuous (u_lam u) := hu_cont.comp (continuous_const.prodMk continuous_id)
      have : Continuous (dgam u) :=
        hdgam_smooth.continuous.comp (continuous_const.prodMk continuous_id)
      have : Continuous (lam₁ u) :=
        hlam₁_smooth.continuous.comp (continuous_const.prodMk continuous_id)
      have : Continuous (lam₂ u) :=
        hlam₂_smooth.continuous.comp (continuous_const.prodMk continuous_id)
      have : Continuous (γ₁ u) :=
        hgam₁_smooth.continuous.comp (continuous_const.prodMk continuous_id)
      have : Continuous (γ₂ u) :=
        hgam₂_smooth.continuous.comp (continuous_const.prodMk continuous_id)
      fun_prop
    have hi_acc : IntervalIntegrable
        (fun t ↦ 2 * ⟪dgam u t, curveAccel (γ₁ u) t - curveAccel (γ₂ u) t⟫_ℝ) volume 0 1 :=
      (continuousOn_const.mul ((hdgam_C2.continuousOn).inner (𝕜 := ℝ)
        ((continuousOn_curveAccel hγ₁_C2).sub
          (continuousOn_curveAccel hγ₂_C2)))).intervalIntegrable_of_Icc zero_le_one
    have hi_G : IntervalIntegrable G volume 0 1 := hG_cont.intervalIntegrable 0 1
    have hsplit : ∫ t in (0 : ℝ)..1, F' u t =
        (∫ t in (0 : ℝ)..1, 2 * ⟪dgam u t, curveAccel (γ₁ u) t - curveAccel (γ₂ u) t⟫_ℝ) +
          (∫ t in (0 : ℝ)..1, G t) := by
      rw [← intervalIntegral.integral_add hi_acc hi_G]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht; dsimp only [F', G]
      rw [hv_eq t ht, inner_sub_right, inner_sub_right, inner_sub_right, inner_sub_right,
        inner_sub_right]
      ring
    have hG_int_le : ∫ t in (0 : ℝ)..1, G t ≤ K * E u := by
      rw [show K * E u = ∫ t in (0 : ℝ)..1, K * F u t from
        (intervalIntegral.integral_const_mul K (F u)).symm]
      exact intervalIntegral.integral_mono_on zero_le_one hi_G
        ((continuous_const.mul
          (hF_cont.comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1) hG_le
    rw [intervalIntegral.integral_const_mul] at hsplit
    linarith
  have hW_anti : AntitoneOn (fun u ↦ Real.exp (-K * u) * E u) (Set.Icc 0 S) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 S)
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        hE_cont)
      (fun u hu ↦ by
        rw [interior_Icc] at hu
        exact ((((hasDerivAt_id' u).const_mul (-K)).exp.differentiableAt).mul
          (hE_deriv u ⟨by linarith [hu.1], by linarith [hu.2]⟩).differentiableAt
          ).differentiableWithinAt)
      (fun u hu ↦ by
        rw [interior_Icc] at hu
        have hu_Ioo : u ∈ Set.Ioo (-1) (S + 1) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-K * x)) (Real.exp (-K * u) * (-K)) u := by
          simpa using ((hasDerivAt_id' u).const_mul (-K)).exp
        have hW_d : HasDerivAt (fun x ↦ Real.exp (-K * x) * E x)
            (Real.exp (-K * u) * (-K) * E u + Real.exp (-K * u) * deriv E u) u := by
          convert hexp.mul (hE_deriv u hu_Ioo).differentiableAt.hasDerivAt using 1
        rw [hW_d.deriv]
        have hle := hE_bound u hu
        nlinarith [Real.exp_pos (-K * u)])
  intro s hs t ht
  have hWs_le : Real.exp (-K * s) * E s ≤ 0 :=
    (hW_anti (left_mem_Icc.mpr hS) hs hs.1).trans_eq (by simp [hE0])
  have hEs_nn : 0 ≤ E s :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hEs_zero : E s = 0 := by nlinarith [Real.exp_pos (-K * s)]
  have hFs_zero := eq_zero_of_continuousOn_nonneg_integral_eq_zero
    ((hF_cont.comp (continuous_const.prodMk continuous_id)).continuousOn)
    (fun x _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) hEs_zero t ht
  dsimp only [Function.comp_apply, Function.uncurry_apply_pair, id_eq, F] at hFs_zero
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖dgam s t‖])),
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (dlam s t)])))⟩

/-- Theorem 3 uniqueness under global `LipschitzWith` gradient regularity: if $\varphi$ is
differentiable on $\mathbb{R}^3$ with $K$-Lipschitz gradient, then any two $C^1([0, S] \times
[0, 1])$ solutions $(\lambda_1, \gamma_1)$ and $(\lambda_2, \gamma_2)$ of the high-resolution
PDHG PDE system on $[0, S]$ ($S \ge 0$) sharing initial data at $s = 0$ coincide on
$[0, S] \times [0, 1]$. -/
theorem pdhgPde_unique_of_lipschitzWith_gradient {φ : ℝ³ → ℝ} {K : NNReal} {ε α S : ℝ}
    (hS : 0 ≤ S) (hφ : Differentiable ℝ φ) (hgrad_lip : LipschitzWith K (gradient φ))
    {p q : ℝ³} {lam₁ lam₂ : ℝ → ℝ → ℝ} {γ₁ γ₂ : ℝ → ℝ → ℝ³}
    (hsol₁ : IsPdhgPdeSolution φ ε α p q (Set.Icc 0 S) lam₁ γ₁)
    (hsol₂ : IsPdhgPdeSolution φ ε α p q (Set.Icc 0 S) lam₂ γ₂)
    (hlam₁_smooth : ContDiff ℝ 1 (Function.uncurry lam₁))
    (hlam₂_smooth : ContDiff ℝ 1 (Function.uncurry lam₂))
    (hgam₁_smooth : ContDiff ℝ 1 (Function.uncurry γ₁))
    (hgam₂_smooth : ContDiff ℝ 1 (Function.uncurry γ₂))
    (hinit_lam : ∀ t ∈ Set.Icc (0 : ℝ) 1, lam₁ 0 t = lam₂ 0 t)
    (hinit_gam : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ₁ 0 t = γ₂ 0 t) :
    ∀ s ∈ Set.Icc 0 S, ∀ t ∈ Set.Icc (0 : ℝ) 1, lam₁ s t = lam₂ s t ∧ γ₁ s t = γ₂ s t := by
  have hP : IsCompact (Set.Icc 0 S ×ˢ Set.Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₁, hM₁⟩ := hP.exists_bound_of_continuousOn
    (hgam₁_smooth.continuous.continuousOn (s := Set.Icc 0 S ×ˢ Set.Icc 0 1))
  obtain ⟨M₂, hM₂⟩ := hP.exists_bound_of_continuousOn
    (hgam₂_smooth.continuous.continuousOn (s := Set.Icc 0 S ×ˢ Set.Icc 0 1))
  let R : ℝ := max 0 (max M₁ M₂)
  have hgam₁_ball : ∀ s ∈ Set.Icc 0 S, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      γ₁ s t ∈ Metric.closedBall (0 : ℝ³) R := fun s hs t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hM₁ (s, t) ⟨hs, ht⟩).trans (le_trans (le_max_left _ _) (le_max_right _ _))
  have hgam₂_ball : ∀ s ∈ Set.Icc 0 S, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      γ₂ s t ∈ Metric.closedBall (0 : ℝ³) R := fun s hs t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hM₂ (s, t) ⟨hs, ht⟩).trans (le_trans (le_max_right _ _) (le_max_right _ _))
  let Lg : ℝ := (K : ℝ) * R + ‖gradient φ 0‖
  have hgrad_ball : ∀ x ∈ Metric.closedBall (0 : ℝ³) R, ‖gradient φ x‖ ≤ Lg := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have h1 := norm_add_le (gradient φ x - gradient φ 0) (gradient φ 0)
    rw [sub_add_cancel] at h1
    have h2 : ‖gradient φ x - gradient φ 0‖ ≤ (K : ℝ) * ‖x‖ := by
      simpa [dist_eq_norm] using hgrad_lip.dist_le_mul x 0
    have h3 : (K : ℝ) * ‖x‖ ≤ (K : ℝ) * R := mul_le_mul_of_nonneg_left hx K.coe_nonneg
    linarith
  have hφ_mvt : ∀ x ∈ Metric.closedBall (0 : ℝ³) R, ∀ y ∈ Metric.closedBall (0 : ℝ³) R,
      |φ x - φ y| ≤ Lg * ‖x - y‖ := fun x hx y hy ↦ by
    simpa [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hφ z)
        (fun z hz ↦ by
          rw [(hφ z).hasGradientAt.hasFDerivAt.fderiv, LinearIsometryEquiv.norm_map]
          exact hgrad_ball z hz)
        (convex_closedBall (0 : ℝ³) R) hy hx
  obtain ⟨Mc, hMc⟩ := hP.exists_bound_of_continuousOn
    (((continuous_const.mul hlam₂_smooth.continuous).add
      (continuous_const.mul (hφ.continuous.comp hgam₂_smooth.continuous))).continuousOn
      (s := Set.Icc 0 S ×ˢ Set.Icc 0 1))
  let L : ℝ := max (max Lg (K : ℝ)) (max Mc 0)
  refine pdhgPde_unique_of_lipschitz hS (le_trans (le_max_right _ _) (le_max_right _ _))
    hφ.continuous hgrad_lip.continuous hsol₁ hsol₂
    hlam₁_smooth hlam₂_smooth hgam₁_smooth hgam₂_smooth hinit_lam hinit_gam
    (fun s hs t ht ↦ (hφ_mvt _ (hgam₁_ball s hs t ht) _ (hgam₂_ball s hs t ht)).trans
      (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) (norm_nonneg _)))
    (fun s hs t ht ↦ (hgrad_lip.norm_sub_le (γ₁ s t) (γ₂ s t)).trans
      (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _))
        (norm_nonneg _)))
    (fun s hs t ht ↦ (hgrad_ball _ (hgam₁_ball s hs t ht)).trans
      (le_trans (le_max_left _ _) (le_max_left _ _)))
    (fun s hs t ht ↦ (by simpa [Real.norm_eq_abs] using hMc (s, t) ⟨hs, ht⟩ :
      |(1 - α * ε) * lam₂ s t + α * φ (γ₂ s t)| ≤ Mc).trans
      (le_trans (le_max_left _ _) (le_max_right _ _)))

/-! ### Section 3.3: Dual tube bound, exponential Lyapunov decay (Theorem 5), and Remark 6 -/

/-- Variation-of-constants tube bound for the dual ODE $\lambda'(s) = -\varepsilon\lambda(s) +
\varphi(\gamma(s))$: if $\varepsilon > 0$ and $|\varphi(\gamma(\tau))| \le a$ for all
$\tau \in [0, s]$ ($s \ge 0$), then
$|\lambda(s)| \le |\lambda(0)|e^{-\varepsilon s} + a / \varepsilon$. -/
theorem pdhgPde_dual_bound {φ : ℝ³ → ℝ} {ε a s : ℝ} (hε : 0 < ε) (hs : 0 ≤ s)
    {lam : ℝ → ℝ} {γ : ℝ → ℝ³}
    (hode : ∀ τ ∈ Set.Icc 0 s, HasDerivWithinAt lam (-ε * lam τ + φ (γ τ)) (Set.Icc 0 s) τ)
    (htube : ∀ τ ∈ Set.Icc 0 s, γ τ ∈ closedTube φ a) :
    |lam s| ≤ |lam 0| * Real.exp (-ε * s) + a / ε := by
  have hexp_mul : Real.exp (ε * s) * Real.exp (-ε * s) = 1 := by
    rw [← Real.exp_add]; simp
  have h_upper : ∀ σ : ℝ, |σ| = 1 →
      ∀ τ ∈ Set.Ioo 0 s,
        deriv (fun x : ℝ ↦ Real.exp (ε * x) * (σ * lam x - a / ε)) τ ≤ 0 := fun σ hσ τ hτ ↦ by
    have hτ_Icc := Ioo_subset_Icc_self hτ
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (ε * x)) (Real.exp (ε * τ) * ε) τ := by
      simpa using ((hasDerivAt_id' τ).const_mul ε).exp
    have hld := (hode τ hτ_Icc).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
    have hd : HasDerivAt (fun x : ℝ ↦ Real.exp (ε * x) * (σ * lam x - a / ε))
        (Real.exp (ε * τ) * (σ * φ (γ τ) - a)) τ := by
      refine (hexp.mul ((hld.const_mul σ).sub_const (a / ε))).congr_deriv ?_
      field_simp [hε.ne']; ring
    rw [hd.deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have habs : σ * φ (γ τ) ≤ a := (le_abs_self _).trans <| by
      rw [abs_mul, hσ, one_mul]; exact mem_closedTube_iff.mp (htube τ hτ_Icc)
    linarith
  have h_anti : ∀ σ : ℝ, |σ| = 1 →
      AntitoneOn (fun x : ℝ ↦ Real.exp (ε * x) * (σ * lam x - a / ε)) (Set.Icc 0 s) :=
    fun σ hσ ↦ antitoneOn_of_deriv_nonpos (convex_Icc 0 s)
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        ((continuousOn_const.mul fun τ hτ ↦ (hode τ hτ).continuousWithinAt).sub
          continuousOn_const))
      (fun τ hτ ↦ by
        rw [interior_Icc] at hτ
        exact ((((hasDerivAt_id' τ).const_mul ε).exp.differentiableAt).mul
          ((((hode τ (Ioo_subset_Icc_self hτ)).hasDerivAt
            (Icc_mem_nhds hτ.1 hτ.2)).differentiableAt.const_mul σ).sub_const
            (a / ε))).differentiableWithinAt)
      (fun τ hτ ↦ by rw [interior_Icc] at hτ; exact h_upper σ hσ τ hτ)
  have ha_nn : 0 ≤ a :=
    (abs_nonneg (φ (γ 0))).trans (mem_closedTube_iff.mp (htube 0 (left_mem_Icc.mpr hs)))
  have h_signed : ∀ σ : ℝ, |σ| = 1 → σ * lam s ≤ |lam 0| * Real.exp (-ε * s) + a / ε :=
    fun σ hσ ↦ by
      have hle := h_anti σ hσ (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
      simp only [mul_zero, Real.exp_zero, one_mul] at hle
      have hmul : σ * lam s - a / ε ≤ (σ * lam 0 - a / ε) * Real.exp (-ε * s) := by
        calc σ * lam s - a / ε
            = (Real.exp (ε * s) * (σ * lam s - a / ε)) * Real.exp (-ε * s) := by
                rw [mul_assoc, mul_comm (σ * lam s - a / ε), ← mul_assoc, hexp_mul, one_mul]
          _ ≤ (σ * lam 0 - a / ε) * Real.exp (-ε * s) :=
              mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
      have h1 : σ * lam 0 * Real.exp (-ε * s) ≤ |lam 0| * Real.exp (-ε * s) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        calc σ * lam 0 ≤ |σ * lam 0| := le_abs_self _
          _ = |lam 0| := by rw [abs_mul, hσ, one_mul]
      have h2 : 0 ≤ (a / ε) * Real.exp (-ε * s) :=
        mul_nonneg (div_nonneg ha_nn hε.le) (Real.exp_pos _).le
      linarith
  have hp := h_signed 1 (by norm_num)
  have hn := h_signed (-1) (by norm_num)
  rw [one_mul] at hp; rw [neg_one_mul] at hn
  exact abs_le.mpr ⟨by linarith, hp⟩

/-- Combined bound on $|\lambda(s) + \alpha\lambda'(s)|$ along the PDE trajectory in
$\mathrm{closedTube}\,\varphi\,a$ when $\varepsilon > 0$ and $0 < \alpha\varepsilon < 1$:
$|\lambda(s) + \alpha\lambda'(s)|
\le (1 - \alpha\varepsilon)|\lambda(0)|e^{-\varepsilon s} + a / \varepsilon$. -/
theorem pdhgPde_dual_plus_alpha_deriv_bound {φ : ℝ³ → ℝ} {ε α a s : ℝ}
    (hε : 0 < ε) (hαε0 : 0 < α * ε) (hαε1 : α * ε < 1) (hs : 0 ≤ s)
    {lam : ℝ → ℝ} {γ : ℝ → ℝ³}
    (hode : ∀ τ ∈ Set.Icc 0 s, HasDerivWithinAt lam (-ε * lam τ + φ (γ τ)) (Set.Icc 0 s) τ)
    (htube : ∀ τ ∈ Set.Icc 0 s, γ τ ∈ closedTube φ a) :
    |lam s + α * (-ε * lam s + φ (γ s))| ≤ (1 - α * ε) * |lam 0| * Real.exp (-ε * s) + a / ε := by
  have hα_pos : 0 < α := pos_of_mul_pos_left hαε0 hε.le
  have h1_pos : 0 < 1 - α * ε := by linarith
  have hlam_bdd := pdhgPde_dual_bound hε hs hode htube
  have hphi_bdd : |φ (γ s)| ≤ a := mem_closedTube_iff.mp (htube s (right_mem_Icc.mpr hs))
  rw [show lam s + α * (-ε * lam s + φ (γ s)) = (1 - α * ε) * lam s + α * φ (γ s) by ring]
  calc |(1 - α * ε) * lam s + α * φ (γ s)|
      ≤ |(1 - α * ε) * lam s| + |α * φ (γ s)| := abs_add_le _ _
    _ = (1 - α * ε) * |lam s| + α * |φ (γ s)| := by
        rw [abs_mul, abs_of_pos h1_pos, abs_mul, abs_of_pos hα_pos]
    _ ≤ (1 - α * ε) * (|lam 0| * Real.exp (-ε * s) + a / ε) + α * a :=
        add_le_add (mul_le_mul_of_nonneg_left hlam_bdd h1_pos.le)
          (mul_le_mul_of_nonneg_left hphi_bdd hα_pos.le)
    _ = (1 - α * ε) * |lam 0| * Real.exp (-ε * s) + a / ε := by
        field_simp [hε.ne']; ring

private lemma uncurry_snd_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} (hf : ContDiff ℝ 1 (Function.uncurry f)) (s t : ℝ) :
    HasDerivAt (fun x ↦ f s x) (fderiv ℝ (Function.uncurry f) (s, t) (0, 1)) t := by
  have hp : HasDerivAt (fun x : ℝ ↦ (s, x)) (0, 1) t :=
    HasFDerivAtFilter.prodMk (hasDerivAt_const t s) (hasDerivAt_id' t)
  exact (hf.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hp

private lemma uncurry_curveVel_eq {γ : ℝ → ℝ → ℝ³}
    (hγ : ContDiff ℝ 1 (Function.uncurry γ)) (s : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    curveVel (γ s) t = fderiv ℝ (Function.uncurry γ) (s, t) (0, 1) := by
  rw [curveVel_eq_deriv_of_differentiableAt ht (uncurry_snd_hasDerivAt hγ s t).differentiableAt,
    (uncurry_snd_hasDerivAt hγ s t).deriv]

private lemma uncurry_curveAccel_eq {γ : ℝ → ℝ → ℝ³}
    (hγ : ContDiff ℝ 2 (Function.uncurry γ)) (s : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    curveAccel (γ s) t =
      fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry γ) p (0, 1)) (s, t) (0, 1) := by
  let g₁ : ℝ → ℝ → ℝ³ := fun u x ↦ fderiv ℝ (Function.uncurry γ) (u, x) (0, 1)
  have hg₁ : ContDiff ℝ 1 (Function.uncurry g₁) :=
    ((ContinuousLinearMap.apply ℝ ℝ³ ((0 : ℝ), (1 : ℝ))).contDiff).comp
      (hγ.fderiv_right (m := 1) (by norm_num))
  have h1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, curveVel (γ s) x = g₁ s x := fun x hx ↦
    uncurry_curveVel_eq (hγ.of_le one_le_two) s hx
  have hd : HasDerivWithinAt (fun x ↦ g₁ s x)
      (fderiv ℝ (Function.uncurry g₁) (s, t) (0, 1)) (Set.Icc 0 1) t :=
    (uncurry_snd_hasDerivAt hg₁ s t).hasDerivWithinAt (s := Set.Icc 0 1)
  rw [curveAccel_def]
  exact (hd.congr h1 (h1 t ht)).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

private lemma uncurry_hasDerivAt_curveAccel {γ : ℝ → ℝ → ℝ³}
    (hγ : ContDiff ℝ 3 (Function.uncurry γ)) (s : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun u ↦ curveAccel (γ u) t)
      (curveAccel (fun x ↦ fderiv ℝ (Function.uncurry γ) (s, x) (1, 0)) t) s := by
  let g_t : ℝ × ℝ → ℝ³ := fun p ↦ fderiv ℝ (Function.uncurry γ) p (0, 1)
  let g_s : ℝ → ℝ → ℝ³ := fun u x ↦ fderiv ℝ (Function.uncurry γ) (u, x) (1, 0)
  have hg_t : ContDiff ℝ 2 g_t :=
    ((ContinuousLinearMap.apply ℝ ℝ³ ((0 : ℝ), (1 : ℝ))).contDiff).comp
      (hγ.fderiv_right (m := 2) (by norm_num))
  have hg_s : ContDiff ℝ 2 (Function.uncurry g_s) :=
    ((ContinuousLinearMap.apply ℝ ℝ³ ((1 : ℝ), (0 : ℝ))).contDiff).comp
      (hγ.fderiv_right (m := 2) (by norm_num))
  have hfd_apply : ∀ {F : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ³} (hF : ContDiff ℝ 1 F) (v p : ℝ × ℝ),
      fderiv ℝ (fun q ↦ F q v) p = (fderiv ℝ F p).flip v := fun {F} hF v p ↦ by
    have h1 : HasFDerivAt (fun q ↦ F q v)
        ((ContinuousLinearMap.apply ℝ ℝ³ v).comp (fderiv ℝ F p)) p :=
      ((ContinuousLinearMap.apply ℝ ℝ³ v).hasFDerivAt (x := F p)).comp p
        (hF.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt
    rw [h1.fderiv]; rfl
  have hγ_fd : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry γ)) :=
    (hγ.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).fderiv_right (m := 1) (by norm_num)
  have hcomm1 : ∀ p : ℝ × ℝ,
      fderiv ℝ g_t p (1, 0) = fderiv ℝ (Function.uncurry g_s) p (0, 1) := fun p ↦ by
    change fderiv ℝ (fun q ↦ fderiv ℝ (Function.uncurry γ) q (0, 1)) p (1, 0) =
      fderiv ℝ (fun q ↦ fderiv ℝ (Function.uncurry γ) q (1, 0)) p (0, 1)
    rw [hfd_apply hγ_fd (0, 1) p, hfd_apply hγ_fd (1, 0) p]
    exact ((hγ.contDiffAt (x := p)).isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, 1)
  let h_tt : ℝ → ℝ → ℝ³ := fun u x ↦ fderiv ℝ g_t (u, x) (0, 1)
  have hh_tt : ContDiff ℝ 1 (Function.uncurry h_tt) :=
    ((ContinuousLinearMap.apply ℝ ℝ³ ((0 : ℝ), (1 : ℝ))).contDiff).comp
      (hg_t.fderiv_right (m := 1) (by norm_num))
  have hd : HasDerivAt (fun u ↦ h_tt u t) (fderiv ℝ (Function.uncurry h_tt) (s, t) (1, 0)) s :=
    uncurry_fst_hasDerivAt hh_tt s t
  rw [show (fun u ↦ curveAccel (γ u) t) = fun u ↦ h_tt u t from
    funext fun u ↦ uncurry_curveAccel_eq (hγ.of_le (by norm_num)) u ht]
  refine hd.congr_deriv ?_
  have hgt_fd : ContDiff ℝ 1 (fderiv ℝ g_t) := hg_t.fderiv_right (m := 1) (by norm_num)
  have hfd_hh : fderiv ℝ (Function.uncurry h_tt) (s, t) (1, 0) =
      fderiv ℝ (fderiv ℝ g_t) (s, t) (1, 0) (0, 1) := by
    change fderiv ℝ (fun q ↦ fderiv ℝ g_t q (0, 1)) (s, t) (1, 0) =
      fderiv ℝ (fderiv ℝ g_t) (s, t) (1, 0) (0, 1)
    rw [hfd_apply hgt_fd (0, 1) (s, t)]; rfl
  have hsymm2 : fderiv ℝ (fderiv ℝ g_t) (s, t) (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ g_t) (s, t) (0, 1) (1, 0) :=
    ((hg_t.contDiffAt (x := (s, t))).isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
  have heq_fderiv : fderiv ℝ (fun p ↦ fderiv ℝ g_t p (1, 0)) (s, t) (0, 1) =
      fderiv ℝ (fderiv ℝ g_t) (s, t) (0, 1) (1, 0) := by
    rw [hfd_apply hgt_fd (1, 0) (s, t)]; rfl
  rw [hfd_hh, hsymm2, ← heq_fderiv,
    show (fun p ↦ fderiv ℝ g_t p (1, 0)) = fun p ↦ fderiv ℝ (Function.uncurry g_s) p (0, 1) from
      funext hcomm1]
  exact (uncurry_curveAccel_eq hg_s s ht).symm

/-- Elementary 1D Poincaré inequality on $[0, 1]$ for $C^1$ curves $v$ vanishing at both
endpoints ($v(0) = v(1) = 0$):
$4 \int_0^1 \|v(t)\|^2\,dt \le \int_0^1 \|\dot{v}(t)\|^2\,dt$. -/
theorem four_mul_integral_norm_sq_le_integral_norm_curveVel_sq {v : ℝ → ℝ³}
    (hv : ContDiffOn ℝ 1 v (Set.Icc 0 1)) (hv0 : v 0 = 0) (hv1 : v 1 = 0) :
    4 * ∫ t in (0 : ℝ)..1, ‖v t‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖curveVel v t‖ ^ 2 := by
  set D := ∫ u in (0 : ℝ)..1, ‖curveVel v u‖ ^ 2
  have hvel_cont : ContinuousOn (fun u ↦ ‖curveVel v u‖) (Set.Icc 0 1) :=
    (continuousOn_curveVel hv).norm
  have hvel_sq_cont : ContinuousOn (fun u ↦ ‖curveVel v u‖ ^ 2) (Set.Icc 0 1) :=
    hvel_cont.pow 2
  have hvel_int := hvel_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hvel_sq_int := hvel_sq_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hcs_sub : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      (∫ u in a..b, ‖curveVel v u‖) ^ 2 ≤ (b - a) * D := fun a b ha hab hb ↦ by
    have hsub_int := hvel_int.mono_set (uIcc_subset_uIcc (a₁ := a) (b₁ := b) (a₂ := 0) (b₂ := 1)
      (by simp [ha, hab.trans hb]) (by simp [ha.trans hab, hb]))
    have hsub_sq_int := hvel_sq_int.mono_set (uIcc_subset_uIcc (a₁ := a) (b₁ := b) (a₂ := 0)
      (b₂ := 1) (by simp [ha, hab.trans hb]) (by simp [ha.trans hab, hb]))
    set c : ℝ := ∫ u in a..b, ‖curveVel v u‖
    have hquad : 0 ≤ ∫ u in a..b, ((b - a) * ‖curveVel v u‖ - c) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hexp : ∫ u in a..b, ((b - a) * ‖curveVel v u‖ - c) ^ 2 =
        (b - a) * ((b - a) * (∫ u in a..b, ‖curveVel v u‖ ^ 2) - c ^ 2) := by
      have hi1 := hsub_sq_int.const_mul ((b - a) ^ 2)
      have hi2 := hsub_int.const_mul (2 * (b - a) * c)
      rw [intervalIntegral.integral_congr (fun _ _ ↦ by ring :
          ∀ u ∈ Set.uIcc a b, ((b - a) * ‖curveVel v u‖ - c) ^ 2 =
            ((b - a) ^ 2 * ‖curveVel v u‖ ^ 2 - 2 * (b - a) * c * ‖curveVel v u‖) + c ^ 2),
        intervalIntegral.integral_add (hi1.sub hi2) intervalIntegrable_const,
        intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [c]; ring
    have hle_ab : c ^ 2 ≤ (b - a) * ∫ u in a..b, ‖curveVel v u‖ ^ 2 := by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp [c]
      · rw [hexp] at hquad; have hpos : 0 < b - a := sub_pos.mpr hlt; nlinarith
    have hi_0a := hvel_sq_int.mono_set (uIcc_subset_uIcc (a₁ := 0) (b₁ := a) (a₂ := 0) (b₂ := 1)
      (by simp) (by simp [ha, hab.trans hb]))
    have hi_0b := hvel_sq_int.mono_set (uIcc_subset_uIcc (a₁ := 0) (b₁ := b) (a₂ := 0) (b₂ := 1)
      (by simp) (by simp [ha.trans hab, hb]))
    have hi_b1 := hvel_sq_int.mono_set (uIcc_subset_uIcc (a₁ := b) (b₁ := 1) (a₂ := 0) (b₂ := 1)
      (by simp [ha.trans hab, hb]) (by simp))
    have hsplit_D : D = (∫ u in (0 : ℝ)..a, ‖curveVel v u‖ ^ 2) +
        ((∫ u in a..b, ‖curveVel v u‖ ^ 2) + ∫ u in b..(1 : ℝ), ‖curveVel v u‖ ^ 2) := by
      dsimp only [D]
      rw [← intervalIntegral.integral_add_adjacent_intervals hi_0b hi_b1,
        ← intervalIntegral.integral_add_adjacent_intervals hi_0a hsub_sq_int, add_assoc]
    have hnn_0a : 0 ≤ ∫ u in (0 : ℝ)..a, ‖curveVel v u‖ ^ 2 :=
      intervalIntegral.integral_nonneg ha fun _ _ ↦ sq_nonneg _
    have hnn_b1 : 0 ≤ ∫ u in b..(1 : ℝ), ‖curveVel v u‖ ^ 2 :=
      intervalIntegral.integral_nonneg hb fun _ _ ↦ sq_nonneg _
    exact hle_ab.trans (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hab))
  have hftc_sub : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      ∫ u in a..b, curveVel v u = v b - v a := fun a b ha hab hb ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hsub : Set.Icc a b ⊆ Set.Icc 0 1 := fun u hu ↦ ⟨ha.trans hu.1, hu.2.trans hb⟩
      refine (intervalIntegral.integral_congr fun u hu ↦ ?_).trans
        (intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc (hv.mono hsub) hab)
      rw [uIcc_of_le hab] at hu
      rw [curveVel_def]
      exact (((hv u (hsub hu)).differentiableWithinAt one_ne_zero).hasDerivWithinAt.mono
        hsub |>.derivWithin (uniqueDiffOn_Icc hlt u hu)).symm
  have hleft : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), ‖v t‖ ^ 2 ≤ t * D := fun t ht ↦ by
    have hn : ‖v t‖ ≤ ∫ u in (0 : ℝ)..t, ‖curveVel v u‖ := by
      rw [← sub_zero (v t), ← hv0, ← hftc_sub 0 t le_rfl ht.1 (by linarith [ht.2])]
      exact intervalIntegral.norm_integral_le_integral_norm ht.1
    calc ‖v t‖ ^ 2 ≤ (∫ u in (0 : ℝ)..t, ‖curveVel v u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ ≤ (t - 0) * D := hcs_sub 0 t le_rfl ht.1 (by linarith [ht.2])
      _ = t * D := by ring
  have hright : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1, ‖v t‖ ^ 2 ≤ (1 - t) * D := fun t ht ↦ by
    have hn : ‖v t‖ ≤ ∫ u in t..(1 : ℝ), ‖curveVel v u‖ := by
      rw [← norm_neg, ← zero_sub (v t), ← hv1, ← hftc_sub t 1 (by linarith [ht.1]) ht.2 le_rfl]
      exact intervalIntegral.norm_integral_le_integral_norm ht.2
    calc ‖v t‖ ^ 2 ≤ (∫ u in t..(1 : ℝ), ‖curveVel v u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ ≤ (1 - t) * D := hcs_sub t 1 (by linarith [ht.1]) ht.2 le_rfl
  have hv_sq_cont : ContinuousOn (fun t ↦ ‖v t‖ ^ 2) (Set.Icc 0 1) := hv.continuousOn.norm.pow 2
  have hv_sq_int := hv_sq_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hv_left_int := hv_sq_int.mono_set (uIcc_subset_uIcc (a₁ := 0) (b₁ := 1 / 2) (a₂ := 0)
    (b₂ := 1) (by norm_num) (by norm_num))
  have hv_right_int := hv_sq_int.mono_set (uIcc_subset_uIcc (a₁ := 1 / 2) (b₁ := 1) (a₂ := 0)
    (b₂ := 1) (by norm_num) (by norm_num))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hv_left_int hv_right_int
  have hint_id_eq : ∀ a b : ℝ, ∫ x in a..b, x = (b ^ 2 - a ^ 2) / 2 := fun a b ↦ by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ x ^ 2 / 2) (f' := fun x : ℝ ↦ x)
      (fun x _ ↦ (((hasDerivAt_id' x).pow 2).div_const 2).congr_deriv (by ring))
      ((continuous_id : Continuous fun x : ℝ ↦ x).intervalIntegrable a b)
    linarith
  have hi_left : ∫ t in (0 : ℝ)..(1 / 2), ‖v t‖ ^ 2 ≤ (1 / 8 : ℝ) * D := by
    have h := intervalIntegral.integral_mono_on (by norm_num) hv_left_int
      ((continuous_id.mul continuous_const).intervalIntegrable 0 (1 / 2)) hleft
    simp only [Pi.mul_apply, id_eq] at h
    rw [intervalIntegral.integral_mul_const D (fun t : ℝ ↦ t), hint_id_eq] at h
    linarith
  have hi_right : ∫ t in (1 / 2 : ℝ)..1, ‖v t‖ ^ 2 ≤ (1 / 8 : ℝ) * D := by
    have h := intervalIntegral.integral_mono_on (by norm_num) hv_right_int
      (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable (1 / 2) 1)
      hright
    simp only [Pi.mul_apply, Pi.sub_apply, id_eq] at h
    have hint_one_sub : ∫ x in (1 / 2 : ℝ)..1, (1 - x) = 1 / 8 := by
      have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume (1 / 2) 1 :=
        intervalIntegrable_const
      have h2 : IntervalIntegrable (fun x : ℝ ↦ x) volume (1 / 2) 1 :=
        continuous_id.intervalIntegrable (1 / 2) 1
      rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const, hint_id_eq,
        smul_eq_mul]
      norm_num
    rw [intervalIntegral.integral_mul_const D (fun t : ℝ ↦ 1 - t), hint_one_sub] at h
    linarith
  linarith

private lemma pdhgLyapunov_eq_deriv_sq_add {φ : ℝ³ → ℝ} {ε α μ : ℝ}
    {p q : ℝ³} {lam : ℝ → ℝ → ℝ} {γ : ℝ → ℝ → ℝ³}
    (hsol : IsPdhgPdeSolution φ ε α p q (Set.Ici 0) lam γ)
    (hlam_smooth : ContDiff ℝ 2 (Function.uncurry lam))
    (hgam_smooth : ContDiff ℝ 3 (Function.uncurry γ)) {τ : ℝ} (hτ : 0 ≤ τ) :
    pdhgLyapunov φ ε α μ (lam τ) (γ τ) =
      (∫ t in (0 : ℝ)..1, (fderiv ℝ (Function.uncurry lam) (τ, t) (1, 0)) ^ 2) +
        μ * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ (Function.uncurry γ) (τ, t) (1, 0)‖ ^ 2 := by
  have hud := uniqueDiffOn_Ici 0 τ hτ
  rw [pdhgLyapunov_def]
  have hc1 : ∫ t in (0 : ℝ)..1, (-ε * lam τ t + φ (γ τ t)) ^ 2 =
      ∫ t in (0 : ℝ)..1, (fderiv ℝ (Function.uncurry lam) (τ, t) (1, 0)) ^ 2 := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [← uncurry_fst_derivWithin_eq_rhs (hlam_smooth.of_le one_le_two) hud t
      ((isPdhgPdeSolution_iff.mp hsol).2.2 τ hτ t ht).1]
  have hc2 : ∫ t in (0 : ℝ)..1,
      ‖curveAccel (γ τ) t - ((1 - α * ε) * lam τ t + α * φ (γ τ t)) • gradient φ (γ τ t)‖ ^ 2 =
      ∫ t in (0 : ℝ)..1, ‖fderiv ℝ (Function.uncurry γ) (τ, t) (1, 0)‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [← uncurry_fst_derivWithin_eq_rhs
      (hgam_smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)) hud t
      ((isPdhgPdeSolution_iff.mp hsol).2.2 τ hτ t ht).2]
  rw [hc1, hc2]

/-- Differential inequality for the Lyapunov functional
$J(s) = \mathrm{pdhgLyapunov}\,\varphi\,\varepsilon\,\alpha\,\mu\,(\lambda(s))\,(\gamma(s))$
with $\mu = (1 - \alpha\varepsilon)^{-1}$ along a smooth solution of the high-resolution PDE
system remaining in `closedTube φ a` under Assumption A (`IsLevelSetTubeRegular φ a ν`):
retaining the Dirichlet gradient dissipation $-2\mu\int_0^1 \|\dot{\gamma}'\|^2\,dt$ and applying
Poincaré's inequality yields
$J'(s) \le -2\varepsilon\int_0^1 (\lambda'(s, t))^2\,dt
- \left(8\mu - \frac{M_0\nu}{a}e^{-\varepsilon s} - \frac{\mu\nu}{\varepsilon}\right)
\int_0^1 \|\gamma'(s, t)\|^2\,dt$ for all $s \ge 0$. -/
theorem pdhgLyapunov_hasDerivWithinAt_le {φ : ℝ³ → ℝ} {ε α a ν M₀ : ℝ}
    (hε : 0 < ε) (hαε0 : 0 < α * ε) (hαε1 : α * ε < 1)
    (htube_reg : IsLevelSetTubeRegular φ a ν)
    (hφ : ∀ x ∈ closedTube φ a, ContDiffAt ℝ 2 φ x)
    {p q : ℝ³} {lam : ℝ → ℝ → ℝ} {γ : ℝ → ℝ → ℝ³}
    (hsol : IsPdhgPdeSolution φ ε α p q (Set.Ici 0) lam γ)
    (hlam_smooth : ContDiff ℝ 2 (Function.uncurry lam))
    (hgam_smooth : ContDiff ℝ 3 (Function.uncurry γ))
    (htube_traj : ∀ s ≥ 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, γ s t ∈ closedTube φ a)
    (hlam0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |lam 0 t| ≤ M₀)
    {s : ℝ} (hs : 0 ≤ s) :
    ∃ J' : ℝ,
      HasDerivWithinAt
        (fun u ↦ pdhgLyapunov φ ε α (1 / (1 - α * ε)) (lam u) (γ u)) J' (Set.Ici 0) s ∧
      J' ≤ -2 * ε * (∫ t in (0 : ℝ)..1, (fderiv ℝ (Function.uncurry lam) (s, t) (1, 0)) ^ 2) -
        (8 * (1 / (1 - α * ε)) - (M₀ * ν / a) * Real.exp (-ε * s) -
          (1 / (1 - α * ε)) * ν / ε) *
          ∫ t in (0 : ℝ)..1, ‖fderiv ℝ (Function.uncurry γ) (s, t) (1, 0)‖ ^ 2 := by
  obtain ⟨ha_pos, hν_pos, _, hreg_tube⟩ := isLevelSetTubeRegular_iff.mp htube_reg
  have h1_pos : 0 < 1 - α * ε := by linarith
  have hα_pos : 0 < α := pos_of_mul_pos_left hαε0 hε.le
  set μ : ℝ := 1 / (1 - α * ε)
  have hμ_pos : 0 < μ := div_pos zero_lt_one h1_pos
  let u : ℝ → ℝ → ℝ := fun τ t ↦ fderiv ℝ (Function.uncurry lam) (τ, t) (1, 0)
  let v : ℝ → ℝ → ℝ³ := fun τ t ↦ fderiv ℝ (Function.uncurry γ) (τ, t) (1, 0)
  have hu_smooth : ContDiff ℝ 1 (Function.uncurry u) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff).comp
      (hlam_smooth.fderiv_right (m := 1) (by norm_num))
  have hv_smooth : ContDiff ℝ 2 (Function.uncurry v) :=
    ((ContinuousLinearMap.apply ℝ ℝ³ ((1 : ℝ), (0 : ℝ))).contDiff).comp
      (hgam_smooth.fderiv_right (m := 2) (by norm_num))
  have hu_eq : ∀ τ ≥ 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, u τ t = -ε * lam τ t + φ (γ τ t) :=
    fun τ hτ t ht ↦ uncurry_fst_derivWithin_eq_rhs (hlam_smooth.of_le one_le_two)
      (uniqueDiffOn_Ici 0 τ hτ) t ((isPdhgPdeSolution_iff.mp hsol).2.2 τ hτ t ht).1
  have hv_eq : ∀ τ ≥ 0, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      v τ t = curveAccel (γ τ) t -
        ((1 - α * ε) * lam τ t + α * φ (γ τ t)) • gradient φ (γ τ t) := fun τ hτ t ht ↦
    uncurry_fst_derivWithin_eq_rhs (hgam_smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3))
      (uniqueDiffOn_Ici 0 τ hτ) t ((isPdhgPdeSolution_iff.mp hsol).2.2 τ hτ t ht).2
  let u' : ℝ → ℝ → ℝ := fun τ t ↦ fderiv ℝ (Function.uncurry u) (τ, t) (1, 0)
  let v' : ℝ → ℝ → ℝ³ := fun τ t ↦ fderiv ℝ (Function.uncurry v) (τ, t) (1, 0)
  have hu'_cont : Continuous (Function.uncurry u') :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous).comp
      (contDiff_one_iff_fderiv.mp hu_smooth).2
  have hv'_cont : Continuous (Function.uncurry v') :=
    ((ContinuousLinearMap.apply ℝ ℝ³ ((1 : ℝ), (0 : ℝ))).continuous).comp
      (contDiff_one_iff_fderiv.mp (hv_smooth.of_le one_le_two)).2
  let F : ℝ → ℝ → ℝ := fun τ t ↦ u τ t ^ 2 + μ * ‖v τ t‖ ^ 2
  let F' : ℝ → ℝ → ℝ := fun τ t ↦ 2 * u τ t * u' τ t + 2 * μ * ⟪v τ t, v' τ t⟫_ℝ
  have hF_cont : Continuous (Function.uncurry F) :=
    (hu_smooth.continuous.pow 2).add (continuous_const.mul (hv_smooth.continuous.norm.pow 2))
  have hF'_cont : Continuous (Function.uncurry F') :=
    ((continuous_const.mul hu_smooth.continuous).mul hu'_cont).add
      (continuous_const.mul (hv_smooth.continuous.inner (𝕜 := ℝ) hv'_cont))
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hF'_cont.continuousOn (s := Set.Icc (s - 1) (s + 1) ×ˢ Set.Icc 0 1))
  have hF_deriv : ∀ τ t : ℝ, HasDerivAt (fun x ↦ F x t) (F' τ t) τ := fun τ t ↦ by
    have h1 : HasDerivAt (fun x ↦ u x t ^ 2) (2 * u τ t * u' τ t) τ := by
      have hu_d := uncurry_fst_hasDerivAt hu_smooth τ t
      convert hu_d.mul hu_d using 1 <;> [ext x; dsimp only [u']] <;> [simp [sq]; ring]
    have h2 : HasDerivAt (fun x ↦ μ * ‖v x t‖ ^ 2) (2 * μ * ⟪v τ t, v' τ t⟫_ℝ) τ := by
      have hv_d := uncurry_fst_hasDerivAt (hv_smooth.of_le one_le_two) τ t
      convert (hv_d.inner ℝ hv_d).const_mul μ using 1
      · ext x; rw [real_inner_self_eq_norm_sq]
      · dsimp only [v']; rw [real_inner_comm (v' τ t) (v τ t)]; ring
    exact h1.add h2
  have hint_F : HasDerivAt (fun τ ↦ ∫ t in (0 : ℝ)..1, F τ t) (∫ t in (0 : ℝ)..1, F' s t) s :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Set.Icc (s - 1) (s + 1)) (bound := fun _ ↦ M)
      (Icc_mem_nhds (by linarith) (by linarith))
      (Eventually.of_forall fun τ ↦
        (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
      ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun t ht τ hτ ↦ by
        rw [uIoc_of_le zero_le_one] at ht; exact hM (τ, t) ⟨hτ, Ioc_subset_Icc_self ht⟩)
      intervalIntegrable_const (Eventually.of_forall fun t _ τ _ ↦ hF_deriv τ t)).2
  have hi_u : ∀ τ : ℝ, IntervalIntegrable (fun t ↦ u τ t ^ 2) volume 0 1 := fun τ ↦
    ((hu_smooth.continuous.comp (continuous_const.prodMk continuous_id)).pow 2).intervalIntegrable
      0 1
  have hi_v : ∀ τ : ℝ, IntervalIntegrable (fun t ↦ ‖v τ t‖ ^ 2) volume 0 1 := fun τ ↦
    ((hv_smooth.continuous.comp (continuous_const.prodMk continuous_id)).norm.pow
      2).intervalIntegrable 0 1
  have hcongr_J : ∀ τ ≥ 0,
      pdhgLyapunov φ ε α μ (lam τ) (γ τ) = ∫ t in (0 : ℝ)..1, F τ t := fun τ hτ ↦ by
    rw [pdhgLyapunov_eq_deriv_sq_add hsol hlam_smooth hgam_smooth hτ,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (hi_u τ)
        ((hi_v τ).const_mul μ)]
  have hJ_deriv : HasDerivWithinAt
      (fun τ ↦ pdhgLyapunov φ ε α μ (lam τ) (γ τ)) (∫ t in (0 : ℝ)..1, F' s t) (Set.Ici 0) s :=
    (hint_F.hasDerivWithinAt).congr (fun τ hτ ↦ hcongr_J τ hτ) (hcongr_J s hs)
  refine ⟨∫ t in (0 : ℝ)..1, F' s t, hJ_deriv, ?_⟩
  have hgrad_C1 : ∀ x ∈ closedTube φ a, ContDiffAt ℝ 1 (gradient φ) x := fun x hx ↦
    (InnerProductSpace.toDual ℝ ℝ³).symm.toContinuousLinearMap.contDiff.contDiffAt.comp
      x ((hφ x hx).fderiv_right (m := 1) (by norm_num))
  have hφ_diff : ∀ x ∈ closedTube φ a, DifferentiableAt ℝ φ x := fun x hx ↦
    ((hφ x hx).of_le one_le_two).differentiableAt one_ne_zero
  have hg_diff : ∀ x ∈ closedTube φ a, DifferentiableAt ℝ (gradient φ) x := fun x hx ↦
    (hgrad_C1 x hx).differentiableAt one_ne_zero
  have hd_lam : ∀ t : ℝ, HasDerivWithinAt (fun τ ↦ lam τ t) (u s t) (Set.Ici 0) s := fun t ↦
    (uncurry_fst_hasDerivAt (hlam_smooth.of_le one_le_two) s t).hasDerivWithinAt
  have hd_gam : ∀ t : ℝ, HasDerivWithinAt (fun τ ↦ γ τ t) (v s t) (Set.Ici 0) s := fun t ↦
    (uncurry_fst_hasDerivAt
      (hgam_smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)) s t).hasDerivWithinAt
  have hd_phi : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun τ ↦ φ (γ τ t))
      ⟪gradient φ (γ s t), v s t⟫_ℝ (Set.Ici 0) s := fun t ht ↦ by
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      (hφ_diff (γ s t) (htube_traj s hs t ht)).hasGradientAt.hasFDerivAt.comp_hasDerivWithinAt
        (f := fun τ ↦ γ τ t) s (hd_gam t)
  have hu'_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      u' s t = -ε * u s t + ⟪gradient φ (γ s t), v s t⟫_ℝ := fun t ht ↦
    uncurry_fst_derivWithin_eq_rhs hu_smooth (uniqueDiffOn_Ici 0 s hs) t
      ((by convert ((hd_lam t).const_mul (-ε)).add (hd_phi t ht) using 1 :
        HasDerivWithinAt (fun τ ↦ -ε * lam τ t + φ (γ τ t))
          (-ε * u s t + ⟪gradient φ (γ s t), v s t⟫_ℝ) (Set.Ici 0) s).congr
        (fun τ hτ ↦ hu_eq τ hτ t ht) (hu_eq s hs t ht))
  have hv'_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      v' s t = curveAccel (v s) t -
        (((1 - α * ε) * u s t + α * ⟪gradient φ (γ s t), v s t⟫_ℝ) • gradient φ (γ s t) +
          (lam s t + α * u s t) • fderiv ℝ (gradient φ) (γ s t) (v s t)) := fun t ht ↦ by
    have hd_acc : HasDerivWithinAt (fun τ ↦ curveAccel (γ τ) t) (curveAccel (v s) t)
        (Set.Ici 0) s := (uncurry_hasDerivAt_curveAccel hgam_smooth s ht).hasDerivWithinAt
    have hd_c : HasDerivWithinAt (fun τ ↦ (1 - α * ε) * lam τ t + α * φ (γ τ t))
        ((1 - α * ε) * u s t + α * ⟪gradient φ (γ s t), v s t⟫_ℝ) (Set.Ici 0) s := by
      convert ((hd_lam t).const_mul (1 - α * ε)).add ((hd_phi t ht).const_mul α) using 1
    have hd_g : HasDerivWithinAt (fun τ ↦ gradient φ (γ τ t))
        (fderiv ℝ (gradient φ) (γ s t) (v s t)) (Set.Ici 0) s :=
      (hg_diff (γ s t) (htube_traj s hs t ht)).hasFDerivAt.comp_hasDerivWithinAt
        (f := fun τ ↦ γ τ t) s (hd_gam t)
    have hd_rhs : HasDerivWithinAt
        (fun τ ↦ curveAccel (γ τ) t -
          ((1 - α * ε) * lam τ t + α * φ (γ τ t)) • gradient φ (γ τ t))
        (curveAccel (v s) t -
          (((1 - α * ε) * u s t + α * ⟪gradient φ (γ s t), v s t⟫_ℝ) • gradient φ (γ s t) +
            ((1 - α * ε) * lam s t + α * φ (γ s t)) • fderiv ℝ (gradient φ) (γ s t) (v s t)))
        (Set.Ici 0) s := by
      convert hd_acc.sub (hd_c.smul hd_g) using 1; rw [add_comm]
    have heq_s := uncurry_fst_derivWithin_eq_rhs (hv_smooth.of_le one_le_two)
      (uniqueDiffOn_Ici 0 s hs) t (hd_rhs.congr (fun τ hτ ↦ hv_eq τ hτ t ht) (hv_eq s hs t ht))
    rwa [show (1 - α * ε) * lam s t + α * φ (γ s t) = lam s t + α * u s t by
      rw [hu_eq s hs t ht]; ring] at heq_s
  have hv0 : v s 0 = 0 := uncurry_fst_derivWithin_eq_rhs
    (hgam_smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)) (uniqueDiffOn_Ici 0 s hs) 0
    ((hasDerivWithinAt_const s (Set.Ici 0) p).congr
      (fun τ hτ ↦ ((isPdhgPdeSolution_iff.mp hsol).1 τ hτ).1)
      ((isPdhgPdeSolution_iff.mp hsol).1 s hs).1)
  have hv1 : v s 1 = 0 := uncurry_fst_derivWithin_eq_rhs
    (hgam_smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)) (uniqueDiffOn_Ici 0 s hs) 1
    ((hasDerivWithinAt_const s (Set.Ici 0) q).congr
      (fun τ hτ ↦ ((isPdhgPdeSolution_iff.mp hsol).1 τ hτ).2)
      ((isPdhgPdeSolution_iff.mp hsol).1 s hs).2)
  have hv_C2 : ContDiffOn ℝ 2 (v s) (Set.Icc 0 1) :=
    (hv_smooth.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
  have hibp : ∫ t in (0 : ℝ)..1, ⟪v s t, curveAccel (v s) t⟫_ℝ =
      -∫ t in (0 : ℝ)..1, ‖curveVel (v s) t‖ ^ 2 := by
    have h := integral_inner_curveVel_eq_sub hv_C2 (hv_C2.of_le one_le_two)
    rw [hv0, hv1, inner_zero_right, inner_zero_right, sub_self, zero_sub] at h
    have h1 : ∫ t in (0 : ℝ)..1, ⟪v s t, curveAccel (v s) t⟫_ℝ =
        ∫ t in (0 : ℝ)..1, ⟪curveAccel (v s) t, v s t⟫_ℝ :=
      intervalIntegral.integral_congr fun _ _ ↦ real_inner_comm _ _
    have h2 : ∫ t in (0 : ℝ)..1, ⟪curveVel (v s) t, curveVel (v s) t⟫_ℝ =
        ∫ t in (0 : ℝ)..1, ‖curveVel (v s) t‖ ^ 2 :=
      intervalIntegral.integral_congr fun _ _ ↦ real_inner_self_eq_norm_sq _
    linarith
  have hpoincare := four_mul_integral_norm_sq_le_integral_norm_curveVel_sq
    (hv_C2.of_le one_le_two) hv0 hv1
  have hpointwise : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      F' s t ≤ -2 * ε * (u s t ^ 2) + 2 * μ * ⟪v s t, curveAccel (v s) t⟫_ℝ +
        ((M₀ * ν / a) * Real.exp (-ε * s) + μ * ν / ε) * ‖v s t‖ ^ 2 := fun t ht ↦ by
    dsimp only [F']
    rw [hu'_eq t ht, hv'_eq t ht, inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right]
    have hcomm : ⟪v s t, gradient φ (γ s t)⟫_ℝ = ⟪gradient φ (γ s t), v s t⟫_ℝ :=
      real_inner_comm _ _
    have hμ_cancel : μ * (1 - α * ε) = 1 := div_mul_cancel₀ 1 h1_pos.ne'
    have hquad_nn : 0 ≤ 2 * μ * α * ⟪gradient φ (γ s t), v s t⟫_ℝ ^ 2 := by positivity
    have hlam_bound := pdhgPde_dual_plus_alpha_deriv_bound hε hαε0 hαε1 hs
      (fun τ hτ ↦ ((isPdhgPdeSolution_iff.mp hsol).2.2 τ hτ.1 t ht).1.mono Set.Icc_subset_Ici_self)
      (fun τ hτ ↦ htube_traj τ hτ.1 t ht)
    rw [← hu_eq s hs t ht] at hlam_bound
    have hhess_bound : ‖fderiv ℝ (gradient φ) (γ s t)‖ ≤ ν / (2 * a) := by
      rw [norm_fderiv_gradient_eq_norm_toEuclideanCLM_euclideanHessian
        (hφ (γ s t) (htube_traj s hs t ht))]
      exact (le_div_iff₀' (by positivity)).mpr (hreg_tube (γ s t) (htube_traj s hs t ht)).2
    have hhess_term : -2 * μ * (lam s t + α * u s t) *
        ⟪v s t, fderiv ℝ (gradient φ) (γ s t) (v s t)⟫_ℝ ≤
        ((M₀ * ν / a) * Real.exp (-ε * s) + μ * ν / ε) * ‖v s t‖ ^ 2 := by
      have hcs : |⟪v s t, fderiv ℝ (gradient φ) (γ s t) (v s t)⟫_ℝ| ≤
          (ν / (2 * a)) * ‖v s t‖ ^ 2 := by
        have h1 := (abs_real_inner_le_norm (v s t) (fderiv ℝ (gradient φ) (γ s t) (v s t))).trans
          (mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.le_opNorm (fderiv ℝ (gradient φ) (γ s t)) (v s t))
            (norm_nonneg (v s t)))
        have h2 := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hhess_bound (norm_nonneg (v s t))) (norm_nonneg (v s t))
        linarith [show ‖v s t‖ * ((ν / (2 * a)) * ‖v s t‖) = (ν / (2 * a)) * ‖v s t‖ ^ 2 by ring]
      have hc_abs : |lam s t + α * u s t| ≤ (1 - α * ε) * M₀ * Real.exp (-ε * s) + a / ε :=
        hlam_bound.trans (add_le_add_left
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hlam0 t ht) h1_pos.le) (Real.exp_pos _).le) _)
      have hprod_le : |lam s t + α * u s t| * |⟪v s t, fderiv ℝ (gradient φ) (γ s t) (v s t)⟫_ℝ| ≤
          ((1 - α * ε) * M₀ * Real.exp (-ε * s) + a / ε) * ((ν / (2 * a)) * ‖v s t‖ ^ 2) :=
        mul_le_mul hc_abs hcs (abs_nonneg _) ((abs_nonneg _).trans hc_abs)
      have hμ_id : 2 * μ * (((1 - α * ε) * M₀ * Real.exp (-ε * s) + a / ε) * (ν / (2 * a))) =
          (M₀ * ν / a) * Real.exp (-ε * s) + μ * ν / ε := by
        calc 2 * μ * (((1 - α * ε) * M₀ * Real.exp (-ε * s) + a / ε) * (ν / (2 * a)))
            = (μ * (1 - α * ε)) * (M₀ * ν / a) * Real.exp (-ε * s) + μ * ν / ε := by
                field_simp [ha_pos.ne', hε.ne']
          _ = (M₀ * ν / a) * Real.exp (-ε * s) + μ * ν / ε := by rw [hμ_cancel, one_mul]
      calc -2 * μ * (lam s t + α * u s t) * ⟪v s t, fderiv ℝ (gradient φ) (γ s t) (v s t)⟫_ℝ
          ≤ |-2 * μ * (lam s t + α * u s t) * ⟪v s t, fderiv ℝ (gradient φ) (γ s t) (v s t)⟫_ℝ| :=
            le_abs_self _
        _ = 2 * μ * (|lam s t + α * u s t| *
              |⟪v s t, fderiv ℝ (gradient φ) (γ s t) (v s t)⟫_ℝ|) := by
            rw [abs_mul, abs_mul, neg_mul, abs_neg, abs_mul, abs_two, abs_of_pos hμ_pos, mul_assoc]
        _ ≤ 2 * μ * (((1 - α * ε) * M₀ * Real.exp (-ε * s) + a / ε) *
              ((ν / (2 * a)) * ‖v s t‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hprod_le (by positivity)
        _ = ((M₀ * ν / a) * Real.exp (-ε * s) + μ * ν / ε) * ‖v s t‖ ^ 2 := by
            rw [← mul_assoc _ (ν / (2 * a)), ← mul_assoc (2 * μ), hμ_id]
    simp_rw [hcomm]
    have hrew : 2 * u s t * (-ε * u s t + ⟪gradient φ (γ s t), v s t⟫_ℝ) +
          2 * μ * (⟪v s t, curveAccel (v s) t⟫_ℝ -
            (((1 - α * ε) * u s t + α * ⟪gradient φ (γ s t), v s t⟫_ℝ) *
              ⟪gradient φ (γ s t), v s t⟫_ℝ +
             (lam s t + α * u s t) * ⟪v s t, fderiv ℝ (gradient φ) (γ s t) (v s t)⟫_ℝ)) =
        -2 * ε * (u s t ^ 2) + 2 * μ * ⟪v s t, curveAccel (v s) t⟫_ℝ -
          2 * μ * α * ⟪gradient φ (γ s t), v s t⟫_ℝ ^ 2 -
          2 * μ * (lam s t + α * u s t) * ⟪v s t, fderiv ℝ (gradient φ) (γ s t) (v s t)⟫_ℝ +
          2 * (1 - μ * (1 - α * ε)) * u s t * ⟪gradient φ (γ s t), v s t⟫_ℝ := by ring
    rw [hrew, hμ_cancel]; linarith
  set C := (M₀ * ν / a) * Real.exp (-ε * s) + μ * ν / ε
  have hi_acc : IntervalIntegrable (fun t ↦ ⟪v s t, curveAccel (v s) t⟫_ℝ) volume 0 1 :=
    ((hv_C2.continuousOn).inner (𝕜 := ℝ) (continuousOn_curveAccel hv_C2)).intervalIntegrable_of_Icc
      zero_le_one
  have hint_le : ∫ t in (0 : ℝ)..1, F' s t ≤
      -2 * ε * (∫ t in (0 : ℝ)..1, u s t ^ 2) +
        2 * μ * (∫ t in (0 : ℝ)..1, ⟪v s t, curveAccel (v s) t⟫_ℝ) +
        C * ∫ t in (0 : ℝ)..1, ‖v s t‖ ^ 2 := by
    have hmono := intervalIntegral.integral_mono_on zero_le_one
      ((hF'_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
      ((((hi_u s).const_mul (-2 * ε)).add (hi_acc.const_mul (2 * μ))).add
        ((hi_v s).const_mul C))
      hpointwise
    rw [intervalIntegral.integral_add
        (((hi_u s).const_mul (-2 * ε)).add (hi_acc.const_mul (2 * μ))) ((hi_v s).const_mul C),
      intervalIntegral.integral_add ((hi_u s).const_mul (-2 * ε)) (hi_acc.const_mul (2 * μ)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hmono
    exact hmono
  rw [hibp] at hint_le
  dsimp only [C, μ] at hint_le
  have hpoincare_μ : 2 * μ * (4 * ∫ t in (0 : ℝ)..1, ‖v s t‖ ^ 2) ≤
      2 * μ * ∫ t in (0 : ℝ)..1, ‖curveVel (v s) t‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hpoincare (by positivity)
  linarith

/-- Exponential convergence of the Lyapunov functional (Theorem 5): under Assumption A
(`IsLevelSetTubeRegular φ a ν`), for any $\varepsilon > \nu / 8$ and $\alpha$ satisfying
$1/2 < \alpha\varepsilon < 1$, choosing $S \ge 0$ such that
$\frac{M_0\nu}{a}e^{-\varepsilon S} \le \frac{1}{2(1 - \alpha\varepsilon)}
\left(8 - \frac{\nu}{\varepsilon}\right)$
and setting $\beta = \min\left(2\varepsilon, 4 - \frac{\nu}{2\varepsilon}\right) > 0$, we have
$J(\lambda(s), \gamma(s)) \le J(\lambda(S), \gamma(S)) e^{-\beta(s - S)}$ for all $s \ge S$,
and $\lim_{s \to \infty} J(\lambda(s), \gamma(s)) = 0$. -/
theorem pdhgPde_exponential_convergence {φ : ℝ³ → ℝ} {ε α a ν M₀ S : ℝ}
    (hε_lb : ν / 8 < ε) (hαε0 : 1 / 2 < α * ε) (hαε1 : α * ε < 1)
    (htube_reg : IsLevelSetTubeRegular φ a ν)
    (hφ : ∀ x ∈ closedTube φ a, ContDiffAt ℝ 2 φ x)
    {p q : ℝ³} {lam : ℝ → ℝ → ℝ} {γ : ℝ → ℝ → ℝ³}
    (hsol : IsPdhgPdeSolution φ ε α p q (Set.Ici 0) lam γ)
    (hlam_smooth : ContDiff ℝ 2 (Function.uncurry lam))
    (hgam_smooth : ContDiff ℝ 3 (Function.uncurry γ))
    (htube_traj : ∀ s ≥ 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, γ s t ∈ closedTube φ a)
    (hlam0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |lam 0 t| ≤ M₀) (hM₀ : 0 ≤ M₀)
    (hS_nonneg : 0 ≤ S)
    (hS_large : (M₀ * ν / a) * Real.exp (-ε * S) ≤
      (1 / 2) * (1 / (1 - α * ε)) * (8 - ν / ε)) :
    let β := min (2 * ε) (4 - ν / (2 * ε))
    0 < β ∧
      (∀ s ≥ S,
        pdhgLyapunov φ ε α (1 / (1 - α * ε)) (lam s) (γ s) ≤
          pdhgLyapunov φ ε α (1 / (1 - α * ε)) (lam S) (γ S) * Real.exp (-β * (s - S))) ∧
      Tendsto (fun s ↦ pdhgLyapunov φ ε α (1 / (1 - α * ε)) (lam s) (γ s)) atTop (𝓝 0) := by
  obtain ⟨ha_pos, hν_pos, _, _⟩ := isLevelSetTubeRegular_iff.mp htube_reg
  have hε : 0 < ε := by linarith
  have h1_pos : 0 < 1 - α * ε := by linarith
  set μ : ℝ := 1 / (1 - α * ε)
  have hμ_pos : 0 < μ := div_pos zero_lt_one h1_pos
  have hgap_pos : 0 < 8 - ν / ε := by rw [sub_pos, div_lt_iff₀ hε]; linarith
  set β : ℝ := min (2 * ε) (4 - ν / (2 * ε))
  have hβ_pos : 0 < β := by
    refine lt_min (by linarith) ?_
    have : 4 - ν / (2 * ε) = (8 - ν / ε) / 2 := by field_simp [hε.ne']; ring
    linarith
  have hdecay : ∀ s ≥ S,
      pdhgLyapunov φ ε α μ (lam s) (γ s) ≤
        pdhgLyapunov φ ε α μ (lam S) (γ S) * Real.exp (-β * (s - S)) := by
    let J : ℝ → ℝ := fun s ↦ pdhgLyapunov φ ε α μ (lam s) (γ s)
    let W : ℝ → ℝ := fun s ↦ Real.exp (β * s) * J s
    have hJ_deriv : ∀ s ≥ S, ∃ J' : ℝ, HasDerivWithinAt J J' (Set.Ici 0) s ∧ J' ≤ -β * J s :=
      fun s hs ↦ by
        obtain ⟨J', hJd, hJle⟩ := pdhgLyapunov_hasDerivWithinAt_le hε (by linarith) hαε1
          htube_reg hφ hsol hlam_smooth hgam_smooth htube_traj hlam0 (hS_nonneg.trans hs)
        refine ⟨J', hJd, ?_⟩
        set I₁ := ∫ t in (0 : ℝ)..1, (fderiv ℝ (Function.uncurry lam) (s, t) (1, 0)) ^ 2
        set I₂ := ∫ t in (0 : ℝ)..1, ‖fderiv ℝ (Function.uncurry γ) (s, t) (1, 0)‖ ^ 2
        have hI₁_nn : 0 ≤ I₁ := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
        have hI₂_nn : 0 ≤ I₂ := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
        have hexp_le : (M₀ * ν / a) * Real.exp (-ε * s) ≤ (1 / 2) * μ * (8 - ν / ε) :=
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
            (by positivity)).trans hS_large
        have hcoeff_ge : 8 * μ - (M₀ * ν / a) * Real.exp (-ε * s) - μ * ν / ε ≥
            (4 - ν / (2 * ε)) * μ := by
          have hid : 8 * μ - (1 / 2) * μ * (8 - ν / ε) - μ * ν / ε = (4 - ν / (2 * ε)) * μ := by
            field_simp [hε.ne']; ring
          linarith
        have hJ_eq : J s = I₁ + μ * I₂ :=
          pdhgLyapunov_eq_deriv_sq_add hsol hlam_smooth hgam_smooth (hS_nonneg.trans hs)
        have hβ1 : β ≤ 2 * ε := min_le_left _ _
        have hβ2 : β ≤ 4 - ν / (2 * ε) := min_le_right _ _
        calc J' ≤ -2 * ε * I₁ - (8 * μ - (M₀ * ν / a) * Real.exp (-ε * s) - μ * ν / ε) * I₂ := hJle
          _ ≤ -β * I₁ - ((4 - ν / (2 * ε)) * μ) * I₂ := by nlinarith
          _ ≤ -β * I₁ - (β * μ) * I₂ := by nlinarith [mul_nonneg hμ_pos.le hI₂_nn]
          _ = -β * J s := by rw [hJ_eq]; ring
    have hW_anti : AntitoneOn W (Set.Ici S) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici S) ?_ ?_ ?_
      · intro s hs
        obtain ⟨J', hJd, _⟩ := hJ_deriv s hs
        exact ((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).continuousAt.continuousWithinAt).mul
          (hJd.continuousWithinAt.mono (Set.Ici_subset_Ici.mpr hS_nonneg))
      · intro s hs
        rw [interior_Ici] at hs
        obtain ⟨J', hJd, _⟩ := hJ_deriv s hs.le
        exact ((((hasDerivAt_id' s).const_mul β).exp.differentiableAt).mul
          (hJd.hasDerivAt (Ici_mem_nhds
            (lt_of_le_of_lt hS_nonneg hs))).differentiableAt).differentiableWithinAt
      · intro s hs
        rw [interior_Ici] at hs
        obtain ⟨J', hJd, hJle⟩ := hJ_deriv s hs.le
        have hJd_at := hJd.hasDerivAt (Ici_mem_nhds (lt_of_le_of_lt hS_nonneg hs))
        have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (β * x)) (Real.exp (β * s) * β) s := by
          simpa using ((hasDerivAt_id' s).const_mul β).exp
        have hW_d : HasDerivAt W (Real.exp (β * s) * β * J s + Real.exp (β * s) * J') s := by
          convert hexp.mul hJd_at using 1
        rw [hW_d.deriv]
        nlinarith [Real.exp_pos (β * s)]
    intro s hs
    have hle := hW_anti (le_refl S : S ∈ Set.Ici S) hs hs
    dsimp only [W] at hle
    have hexp_s : Real.exp (β * s) * Real.exp (-β * s) = 1 := by rw [← Real.exp_add]; simp
    have hexp_diff : Real.exp (β * S) * Real.exp (-β * s) = Real.exp (-β * (s - S)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc J s = (Real.exp (β * s) * J s) * Real.exp (-β * s) := by
          rw [mul_assoc, mul_comm (J s), ← mul_assoc, hexp_s, one_mul]
      _ ≤ (Real.exp (β * S) * J S) * Real.exp (-β * s) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
      _ = J S * Real.exp (-β * (s - S)) := by rw [← hexp_diff]; ring
  refine ⟨hβ_pos, hdecay, ?_⟩
  set C₀ := pdhgLyapunov φ ε α μ (lam S) (γ S) * Real.exp (β * S)
  have h1 : Tendsto (fun s : ℝ ↦ -β * s) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
  have hlim : Tendsto (fun s : ℝ ↦ C₀ * Real.exp (-β * s)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp h1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun s ↦ pdhgLyapunov_nonneg hμ_pos.le (lam s) (γ s)) ?_
  filter_upwards [eventually_ge_atTop S] with s hs
  exact (hdecay s hs).trans_eq (by dsimp only [C₀]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring)

private lemma intervalIntegrable_integral_of_continuous {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) :
    IntervalIntegrable (fun x ↦ ∫ y in c..d, F x y) volume a b := by
  have h1 : IntegrableOn (Function.uncurry F) (Set.uIoc a b ×ˢ Set.uIoc c d) :=
    (hF.continuousOn.integrableOn_compact
      ((isCompact_uIcc (a := a) (b := b)).prod (isCompact_uIcc (a := c) (b := d)))).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have h2 : Integrable (Function.uncurry F)
      ((volume.restrict (Set.uIoc a b)).prod (volume.restrict (Set.uIoc c d))) := by
    rw [MeasureTheory.Measure.prod_restrict]; exact h1.integrable
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr ?_
  have hi := h2.integral_prod_left
  rw [uIoc_of_le hab] at hi
  exact hi.congr (ae_of_all _ fun x ↦ by
    dsimp only [Function.uncurry_apply_pair]
    rw [intervalIntegral.integral_of_le hcd, uIoc_of_le hcd])

private lemma intervalIntegral_norm_sub_sq_le_of_exp_decay
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → ℝ → E} (hf : ContDiff ℝ 1 (Function.uncurry f))
    {C β S : ℝ} (hC : 0 ≤ C) (hβ : 0 < β)
    (hdecay : ∀ u ≥ S,
      ∫ t in (0 : ℝ)..1, ‖fderiv ℝ (Function.uncurry f) (u, t) (1, 0)‖ ^ 2 ≤
        C * Real.exp (-β * (u - S)))
    {s₁ s₂ : ℝ} (hs₁ : S ≤ s₁) (hs₁₂ : s₁ ≤ s₂) :
    ∫ t in (0 : ℝ)..1, ‖f s₂ t - f s₁ t‖ ^ 2 ≤
      (4 / β ^ 2) * C * Real.exp (-β * (s₁ - S)) := by
  let df : ℝ → ℝ → E := fun u t ↦ fderiv ℝ (Function.uncurry f) (u, t) (1, 0)
  have hdf_cont : Continuous (Function.uncurry df) :=
    ((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))).continuous).comp
      (contDiff_one_iff_fderiv.mp hf).2
  let w : ℝ → ℝ := fun u ↦ Real.exp (-(β / 2) * (u - S))
  have hw_pos : ∀ u : ℝ, 0 < w u := fun u ↦ Real.exp_pos _
  have hw_cont : Continuous w :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hw_sq : ∀ u : ℝ, w u ^ 2 = Real.exp (-β * (u - S)) := fun u ↦ by
    dsimp only [w]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hpt_cs : ∀ t : ℝ, ‖f s₂ t - f s₁ t‖ ^ 2 ≤
      (∫ u in s₁..s₂, w u) * (∫ u in s₁..s₂, (w u)⁻¹ * ‖df u t‖ ^ 2) := fun t ↦ by
    rcases eq_or_lt_of_le hs₁₂ with rfl | hlt
    · simp
    · have hdf_t : Continuous (fun u ↦ df u t) :=
        hdf_cont.comp (continuous_id.prodMk continuous_const)
      have hftc : ∫ u in s₁..s₂, df u t = f s₂ t - f s₁ t :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u _ ↦ uncurry_fst_hasDerivAt hf u t) (hdf_t.intervalIntegrable s₁ s₂)
      let a : ℝ → ℝ := fun u ↦ Real.sqrt (w u)
      let b : ℝ → ℝ := fun u ↦ (Real.sqrt (w u))⁻¹ * ‖df u t‖
      have ha_cont : Continuous a := hw_cont.sqrt
      have hb_cont : Continuous b :=
        (hw_cont.sqrt.inv₀ fun u ↦ (Real.sqrt_pos.mpr (hw_pos u)).ne').mul hdf_t.norm
      have ha_sq : ∀ u : ℝ, a u ^ 2 = w u := fun u ↦ Real.sq_sqrt (hw_pos u).le
      have hb_sq : ∀ u : ℝ, b u ^ 2 = (w u)⁻¹ * ‖df u t‖ ^ 2 := fun u ↦ by
        dsimp only [b]; rw [mul_pow, inv_pow, Real.sq_sqrt (hw_pos u).le]
      set A := ∫ u in s₁..s₂, a u ^ 2
      set B := ∫ u in s₁..s₂, b u ^ 2
      set I := ∫ u in s₁..s₂, a u * b u
      have hiA : IntervalIntegrable (fun u ↦ a u ^ 2) volume s₁ s₂ :=
        (ha_cont.pow 2).intervalIntegrable s₁ s₂
      have hiB : IntervalIntegrable (fun u ↦ b u ^ 2) volume s₁ s₂ :=
        (hb_cont.pow 2).intervalIntegrable s₁ s₂
      have hiI : IntervalIntegrable (fun u ↦ a u * b u) volume s₁ s₂ :=
        (ha_cont.mul hb_cont).intervalIntegrable s₁ s₂
      have hquad : 0 ≤ ∫ u in s₁..s₂, (A * b u - I * a u) ^ 2 :=
        intervalIntegral.integral_nonneg hlt.le fun _ _ ↦ sq_nonneg _
      have hcongr : ∫ u in s₁..s₂, (A * b u - I * a u) ^ 2 =
          A ^ 2 * B - 2 * A * I ^ 2 + I ^ 2 * A := by
        rw [intervalIntegral.integral_congr (fun _ _ ↦ by ring :
            ∀ u ∈ Set.uIcc s₁ s₂, (A * b u - I * a u) ^ 2 =
              ((A ^ 2 * b u ^ 2 - 2 * A * I * (a u * b u)) + I ^ 2 * a u ^ 2)),
          intervalIntegral.integral_add ((hiB.const_mul _).sub (hiI.const_mul _))
            (hiA.const_mul _),
          intervalIntegral.integral_sub (hiB.const_mul _) (hiI.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
        dsimp only [A, B, I]; ring
      have hA_pos : 0 < A := intervalIntegral.intervalIntegral_pos_of_pos
        hiA (fun u ↦ by rw [ha_sq u]; exact hw_pos u) hlt
      have hcs : I ^ 2 ≤ A * B := by nlinarith
      have hnorm_le : ‖f s₂ t - f s₁ t‖ ≤ I := by
        rw [← hftc, show I = ∫ u in s₁..s₂, ‖df u t‖ from intervalIntegral.integral_congr
          fun u _ ↦ by
            dsimp only [a, b]
            rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hw_pos u)).ne', one_mul]]
        exact intervalIntegral.norm_integral_le_integral_norm hlt.le
      have hnorm_sq : ‖f s₂ t - f s₁ t‖ ^ 2 ≤ I ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      dsimp only [A, B] at hcs
      rw [intervalIntegral.integral_congr fun u _ ↦ ha_sq u,
        intervalIntegral.integral_congr fun u _ ↦ hb_sq u] at hcs
      exact hnorm_sq.trans hcs
  let g : ℝ → ℝ → ℝ := fun t u ↦ (w u)⁻¹ * ‖df u t‖ ^ 2
  have hg_cont : Continuous (Function.uncurry g) :=
    ((hw_cont.comp continuous_snd).inv₀ fun p ↦ (hw_pos p.2).ne').mul
      ((hdf_cont.comp (continuous_snd.prodMk continuous_fst)).norm.pow 2)
  have hg_intOn : IntegrableOn (Function.uncurry g) (Set.uIoc 0 1 ×ˢ Set.uIoc s₁ s₂) :=
    (hg_cont.continuousOn.integrableOn_compact
      ((isCompact_uIcc (a := (0 : ℝ)) (b := 1)).prod
        (isCompact_uIcc (a := s₁) (b := s₂)))).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have h_inner_int := intervalIntegrable_integral_of_continuous zero_le_one hs₁₂ hg_cont
  have h_outer_int := intervalIntegrable_integral_of_continuous (F := fun u t ↦ g t u)
    hs₁₂ zero_le_one (hg_cont.comp continuous_swap)
  have h_lhs_cont : Continuous (fun t ↦ ‖f s₂ t - f s₁ t‖ ^ 2) :=
    ((hf.continuous.comp (continuous_const.prodMk continuous_id)).sub
      (hf.continuous.comp (continuous_const.prodMk continuous_id))).norm.pow 2
  have hint_t := intervalIntegral.integral_mono_on zero_le_one (h_lhs_cont.intervalIntegrable 0 1)
    (h_inner_int.const_mul _) fun t _ ↦ hpt_cs t
  rw [intervalIntegral.integral_const_mul,
    MeasureTheory.intervalIntegral_intervalIntegral_swap hg_intOn] at hint_t
  have hu_le : ∀ u ∈ Set.Icc s₁ s₂, ∫ t in (0 : ℝ)..1, g t u ≤ C * w u := fun u hu ↦ by
    dsimp only [g]; rw [intervalIntegral.integral_const_mul]
    calc (w u)⁻¹ * ∫ t in (0 : ℝ)..1, ‖df u t‖ ^ 2
        ≤ (w u)⁻¹ * (C * Real.exp (-β * (u - S))) :=
          mul_le_mul_of_nonneg_left (hdecay u (hs₁.trans hu.1)) (inv_nonneg.mpr (hw_pos u).le)
      _ = C * ((w u)⁻¹ * (w u * w u)) := by rw [← sq, hw_sq u]; ring
      _ = C * w u := by rw [← mul_assoc (w u)⁻¹, inv_mul_cancel₀ (hw_pos u).ne', one_mul]
  have hint_u := intervalIntegral.integral_mono_on hs₁₂ h_outer_int
    ((hw_cont.const_mul C).intervalIntegrable s₁ s₂) hu_le
  rw [intervalIntegral.integral_const_mul] at hint_u
  have hw_int_nn : 0 ≤ ∫ u in s₁..s₂, w u :=
    intervalIntegral.integral_nonneg hs₁₂ fun u _ ↦ (hw_pos u).le
  have hw_int_le : ∫ u in s₁..s₂, w u ≤ (2 / β) * Real.exp (-(β / 2) * (s₁ - S)) := by
    let F : ℝ → ℝ := fun u ↦ -(2 / β) * Real.exp (-(β / 2) * (u - S))
    have hF : ∀ u : ℝ, HasDerivAt F (w u) u := fun u ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ -(β / 2) * (x - S)) (-(β / 2)) u := by
        simpa using ((hasDerivAt_id' u).sub_const S).const_mul (-(β / 2))
      exact (hlin.exp.const_mul (-(2 / β))).congr_deriv (by dsimp only [w]; field_simp [hβ.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hF u)
      (hw_cont.intervalIntegrable s₁ s₂)]
    have hpos2 : 0 < (2 / β) * Real.exp (-(β / 2) * (s₂ - S)) := by positivity
    dsimp only [F]; linarith
  calc ∫ t in (0 : ℝ)..1, ‖f s₂ t - f s₁ t‖ ^ 2
      ≤ (∫ u in s₁..s₂, w u) * ∫ u in s₁..s₂, ∫ t in (0 : ℝ)..1, g t u := hint_t
    _ ≤ (∫ u in s₁..s₂, w u) * (C * ∫ u in s₁..s₂, w u) :=
        mul_le_mul_of_nonneg_left hint_u hw_int_nn
    _ = C * (∫ u in s₁..s₂, w u) ^ 2 := by ring
    _ ≤ C * ((2 / β) * Real.exp (-(β / 2) * (s₁ - S))) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw_int_nn hw_int_le 2) hC
    _ = (4 / β ^ 2) * C * Real.exp (-β * (s₁ - S)) := by
        have h2 : Real.exp (-(β / 2) * (s₁ - S)) ^ 2 = Real.exp (-β * (s₁ - S)) := hw_sq s₁
        calc C * ((2 / β) * Real.exp (-(β / 2) * (s₁ - S))) ^ 2
            = (4 / β ^ 2) * C * Real.exp (-(β / 2) * (s₁ - S)) ^ 2 := by ring
          _ = (4 / β ^ 2) * C * Real.exp (-β * (s₁ - S)) := by rw [h2]

/-- Quantitative $L^2([0, 1])$ Cauchy convergence of the high-resolution PDHG PDE trajectories
$(\lambda(s), \gamma(s))$ for $s \ge S$ under the hypotheses of
`pdhgPde_exponential_convergence`. -/
theorem pdhgPde_exponential_l2_cauchy {φ : ℝ³ → ℝ} {ε α a ν M₀ S : ℝ}
    (hε_lb : ν / 8 < ε) (hαε0 : 1 / 2 < α * ε) (hαε1 : α * ε < 1)
    (htube_reg : IsLevelSetTubeRegular φ a ν)
    (hφ : ∀ x ∈ closedTube φ a, ContDiffAt ℝ 2 φ x)
    {p q : ℝ³} {lam : ℝ → ℝ → ℝ} {γ : ℝ → ℝ → ℝ³}
    (hsol : IsPdhgPdeSolution φ ε α p q (Set.Ici 0) lam γ)
    (hlam_smooth : ContDiff ℝ 2 (Function.uncurry lam))
    (hgam_smooth : ContDiff ℝ 3 (Function.uncurry γ))
    (htube_traj : ∀ s ≥ 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, γ s t ∈ closedTube φ a)
    (hlam0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |lam 0 t| ≤ M₀) (hM₀ : 0 ≤ M₀)
    (hS_nonneg : 0 ≤ S)
    (hS_large : (M₀ * ν / a) * Real.exp (-ε * S) ≤
      (1 / 2) * (1 / (1 - α * ε)) * (8 - ν / ε)) :
    let β := min (2 * ε) (4 - ν / (2 * ε))
    let μ := 1 / (1 - α * ε)
    ∀ s₁ s₂ : ℝ, S ≤ s₁ → s₁ ≤ s₂ →
      (∫ t in (0 : ℝ)..1, (lam s₂ t - lam s₁ t) ^ 2 ≤
        (4 / β ^ 2) * pdhgLyapunov φ ε α μ (lam S) (γ S) * Real.exp (-β * (s₁ - S))) ∧
      (∫ t in (0 : ℝ)..1, ‖γ s₂ t - γ s₁ t‖ ^ 2 ≤
        (4 / (β ^ 2 * μ)) * pdhgLyapunov φ ε α μ (lam S) (γ S) *
          Real.exp (-β * (s₁ - S))) := by
  intro β μ s₁ s₂ hs₁ hs₁₂
  obtain ⟨hβ_pos, hdecay, _⟩ := pdhgPde_exponential_convergence hε_lb hαε0 hαε1 htube_reg hφ hsol
    hlam_smooth hgam_smooth htube_traj hlam0 hM₀ hS_nonneg hS_large
  have hμ_pos : 0 < μ := div_pos zero_lt_one (by linarith)
  set J_S := pdhgLyapunov φ ε α μ (lam S) (γ S)
  have hJS_nn : 0 ≤ J_S := pdhgLyapunov_nonneg hμ_pos.le (lam S) (γ S)
  have hJ_split : ∀ u ≥ S,
      (∫ t in (0 : ℝ)..1, ‖fderiv ℝ (Function.uncurry lam) (u, t) (1, 0)‖ ^ 2) +
        μ * (∫ t in (0 : ℝ)..1, ‖fderiv ℝ (Function.uncurry γ) (u, t) (1, 0)‖ ^ 2) =
        pdhgLyapunov φ ε α μ (lam u) (γ u) := fun u hu ↦ by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (pdhgLyapunov_eq_deriv_sq_add hsol hlam_smooth hgam_smooth (hS_nonneg.trans hu)).symm
  have hlam_decay : ∀ u ≥ S,
      ∫ t in (0 : ℝ)..1, ‖fderiv ℝ (Function.uncurry lam) (u, t) (1, 0)‖ ^ 2 ≤
        J_S * Real.exp (-β * (u - S)) := fun u hu ↦ by
    have hnn : 0 ≤ μ * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ (Function.uncurry γ) (u, t) (1, 0)‖ ^ 2 :=
      mul_nonneg hμ_pos.le (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
    linarith [hJ_split u hu, hdecay u hu]
  have hgam_decay : ∀ u ≥ S,
      ∫ t in (0 : ℝ)..1, ‖fderiv ℝ (Function.uncurry γ) (u, t) (1, 0)‖ ^ 2 ≤
        (J_S / μ) * Real.exp (-β * (u - S)) := fun u hu ↦ by
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, ‖fderiv ℝ (Function.uncurry lam) (u, t) (1, 0)‖ ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    rw [div_mul_eq_mul_div, le_div_iff₀' hμ_pos]
    linarith [hJ_split u hu, hdecay u hu]
  refine ⟨?_, ?_⟩
  · simpa only [Real.norm_eq_abs, sq_abs] using
      intervalIntegral_norm_sub_sq_le_of_exp_decay (hlam_smooth.of_le one_le_two)
        hJS_nn hβ_pos hlam_decay hs₁ hs₁₂
  · exact (intervalIntegral_norm_sub_sq_le_of_exp_decay
      (hgam_smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3))
      (div_nonneg hJS_nn hμ_pos.le) hβ_pos hgam_decay hs₁ hs₁₂).trans_eq (by ring)

/-- Non-stationary, non-degenerate joint-hypothesis witness for `pdhgPde_exponential_convergence`
on the horizontal plane $\varphi(x) = \langle e_2, x\rangle$ with $a = 1, \nu = 1, \varepsilon = 1,
\alpha = 3/4, M_0 = 0, S = 0, p = e_0, q = e_1$, $\lambda(s, t) = 0$, and
$\gamma(s, t) = (1 - t)e_0 + t e_1 + e^{-\pi^2 s}\sin(\pi t)e_0$. -/
theorem pdhgPde_exponential_convergence_witness :
    let φ : ℝ³ → ℝ := fun x ↦ ⟪stdBasisVec 2, x⟫_ℝ
    let p : ℝ³ := stdBasisVec 0
    let q : ℝ³ := stdBasisVec 1
    let lam : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let γ : ℝ → ℝ → ℝ³ := fun s t ↦
      lineInitCurve p q t +
        (Real.exp (-Real.pi ^ 2 * s) * Real.sin (Real.pi * t)) • stdBasisVec 0
    let μ : ℝ := 1 / (1 - (3 / 4 : ℝ) * 1)
    let β : ℝ := min (2 * (1 : ℝ)) (4 - 1 / (2 * 1))
    IsLevelSetTubeRegular φ 1 1 ∧
      IsPdhgPdeSolution φ 1 (3 / 4) p q (Set.Ici 0) lam γ ∧
      (∀ s ≥ 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, γ s t ∈ closedTube φ 1) ∧
      0 < pdhgLyapunov φ 1 (3 / 4) μ (lam 0) (γ 0) ∧
      0 < β ∧
      (∀ s ≥ 0,
        pdhgLyapunov φ 1 (3 / 4) μ (lam s) (γ s) ≤
          pdhgLyapunov φ 1 (3 / 4) μ (lam 0) (γ 0) * Real.exp (-β * (s - 0))) ∧
      Tendsto (fun s ↦ pdhgLyapunov φ 1 (3 / 4) μ (lam s) (γ s)) atTop (𝓝 0) := by
  intro φ p q lam γ μ β
  have hφ_C2 : ContDiff ℝ 2 φ := (innerSL ℝ (stdBasisVec 2 : ℝ³)).contDiff
  have hgrad : ∀ x : ℝ³, gradient φ x = stdBasisVec 2 := fun x ↦
    (hasGradientAt_iff_hasFDerivAt.mpr ((innerSL ℝ (stdBasisVec 2 : ℝ³)).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp))).gradient
  have htube_reg : IsLevelSetTubeRegular φ 1 1 := by
    refine isLevelSetTubeRegular_iff.mpr ⟨zero_lt_one, zero_lt_one, hφ_C2.contDiffOn, fun x _ ↦ ?_⟩
    refine ⟨by rw [hgrad x, norm_stdBasisVec, one_pow], ?_⟩
    rw [← norm_fderiv_gradient_eq_norm_toEuclideanCLM_euclideanHessian hφ_C2.contDiffAt,
      show gradient φ = fun _ ↦ (stdBasisVec 2 : ℝ³) from funext hgrad, fderiv_const_apply,
      norm_zero, mul_zero]
    exact zero_le_one
  have hφ_gam : ∀ s t : ℝ, φ (γ s t) = 0 := fun s t ↦ by
    dsimp only [φ, γ, p, q]
    rw [inner_add_right, lineInitCurve_apply, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, inner_stdBasisVec, inner_stdBasisVec]
    norm_num
  have hgam_smooth : ContDiff ℝ 3 (Function.uncurry γ) :=
    ((((contDiff_const.sub contDiff_snd).smul contDiff_const).add
        (contDiff_snd.smul contDiff_const)).add
      (((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).mul
        (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd))).smul
        (contDiff_const : ContDiff ℝ ⊤ fun _ : ℝ × ℝ ↦ (stdBasisVec 0 : ℝ³)))).of_le le_top
  have hgam_s_C2 : ∀ s : ℝ, ContDiff ℝ 2 (γ s) := fun s ↦
    (hgam_smooth.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).comp
      (contDiff_const.prodMk contDiff_id)
  have hmul_pi : ∀ x : ℝ, HasDerivAt (fun z : ℝ ↦ Real.pi * z) Real.pi x := fun x ↦ by
    simpa using (hasDerivAt_id' x).const_mul Real.pi
  have hacc_gam : ∀ s : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      curveAccel (γ s) t =
        (-Real.pi ^ 2 * Real.exp (-Real.pi ^ 2 * s) * Real.sin (Real.pi * t)) • stdBasisVec 0 :=
    fun s t ht ↦ by
      rw [curveAccel_eq_deriv_deriv_of_contDiff ht (hgam_s_C2 s)]
      have hd1 : ∀ u : ℝ, HasDerivAt (γ s)
          ((q - p) + (Real.exp (-Real.pi ^ 2 * s) * Real.pi * Real.cos (Real.pi * u)) •
            stdBasisVec 0) u := fun u ↦ by
        have ha := ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).smul_const p
        have hb := (hasDerivAt_id' u).smul_const q
        have hsin : HasDerivAt (fun x : ℝ ↦ Real.exp (-Real.pi ^ 2 * s) * Real.sin (Real.pi * x))
            (Real.exp (-Real.pi ^ 2 * s) * Real.pi * Real.cos (Real.pi * u)) u :=
          (((Real.hasDerivAt_sin (Real.pi * u)).comp u (hmul_pi u)).const_mul
            (Real.exp (-Real.pi ^ 2 * s))).congr_deriv (by ring)
        exact ((ha.add hb).congr_deriv (by simp [sub_eq_add_neg, add_comm])).add
          (hsin.smul_const (stdBasisVec 0))
      rw [show deriv (γ s) = fun u ↦
          (q - p) + (Real.exp (-Real.pi ^ 2 * s) * Real.pi * Real.cos (Real.pi * u)) •
            stdBasisVec 0 from funext fun u ↦ (hd1 u).deriv]
      have hcos : HasDerivAt
          (fun u : ℝ ↦ Real.exp (-Real.pi ^ 2 * s) * Real.pi * Real.cos (Real.pi * u))
          (-Real.pi ^ 2 * Real.exp (-Real.pi ^ 2 * s) * Real.sin (Real.pi * t)) t :=
        (((Real.hasDerivAt_cos (Real.pi * t)).comp t (hmul_pi t)).const_mul
          (Real.exp (-Real.pi ^ 2 * s) * Real.pi)).congr_deriv (by ring)
      exact (HasDerivAt.const_add (q - p) (hcos.smul_const (stdBasisVec 0))).deriv
  have hds_gam : ∀ s t : ℝ, HasDerivAt (fun u ↦ γ u t)
      ((-Real.pi ^ 2 * Real.exp (-Real.pi ^ 2 * s) * Real.sin (Real.pi * t)) • stdBasisVec 0) s :=
    fun s t ↦ by
      have hmul_s : HasDerivAt (fun u : ℝ ↦ -Real.pi ^ 2 * u) (-Real.pi ^ 2) s := by
        simpa using (hasDerivAt_id' s).const_mul (-Real.pi ^ 2)
      have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-Real.pi ^ 2 * u) * Real.sin (Real.pi * t))
          (-Real.pi ^ 2 * Real.exp (-Real.pi ^ 2 * s) * Real.sin (Real.pi * t)) s :=
        ((hmul_s.exp).mul_const (Real.sin (Real.pi * t))).congr_deriv (by ring)
      exact HasDerivAt.const_add (lineInitCurve p q t) (hexp.smul_const (stdBasisVec 0))
  have hsol : IsPdhgPdeSolution φ 1 (3 / 4) p q (Set.Ici 0) lam γ := by
    refine isPdhgPdeSolution_iff.mpr ⟨fun s _ ↦ ⟨by simp [γ], by simp [γ, Real.sin_pi]⟩,
      fun s _ ↦ ⟨continuousOn_const, (hgam_s_C2 s).contDiffOn⟩, fun s _ t ht ↦ ⟨?_, ?_⟩⟩
    · simp only [lam, mul_zero, hφ_gam, add_zero]
      exact hasDerivWithinAt_const s (Set.Ici 0) (0 : ℝ)
    · simp only [lam, mul_zero, hφ_gam, add_zero, zero_smul, sub_zero]
      rw [hacc_gam s t ht]
      exact (hds_gam s t).hasDerivWithinAt
  have htube_traj : ∀ s ≥ 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, γ s t ∈ closedTube φ 1 := fun s _ t _ ↦ by
    rw [mem_closedTube_iff, hφ_gam, abs_zero]; exact zero_le_one
  have hlyap_pos : 0 < pdhgLyapunov φ 1 (3 / 4) μ (lam 0) (γ 0) := by
    rw [pdhgLyapunov_def]
    have h1_nn : 0 ≤ ∫ t in (0 : ℝ)..1, (-1 * lam 0 t + φ (γ 0 t)) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    let f₀ : ℝ → ℝ := fun t ↦
      ‖curveAccel (γ 0) t -
        ((1 - (3 / 4 : ℝ) * 1) * lam 0 t + (3 / 4 : ℝ) * φ (γ 0 t)) • gradient φ (γ 0 t)‖ ^ 2
    have hf₀_cont : ContinuousOn f₀ (Set.Icc 0 1) :=
      ((continuousOn_curveAccel (hgam_s_C2 0).contDiffOn).sub
        (((continuousOn_const.mul continuousOn_const).add
          (continuousOn_const.mul (hφ_C2.continuous.comp_continuousOn
            (hgam_s_C2 0).contDiffOn.continuousOn))).smul
          ((continuousOn_const (c := (stdBasisVec 2 : ℝ³))).congr
            fun t _ ↦ hgrad (γ 0 t)))).norm.pow 2
    have hf₀_half : 0 < f₀ (1 / 2) := by
      dsimp only [f₀]
      simp only [lam, mul_zero, hφ_gam, add_zero, zero_smul, sub_zero]
      rw [hacc_gam 0 (1 / 2) ⟨by norm_num, by norm_num⟩, mul_zero, Real.exp_zero, mul_one,
        show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one,
        norm_smul, Real.norm_of_nonpos (neg_nonpos.mpr (sq_nonneg _)), neg_neg,
        norm_stdBasisVec, mul_one]
      positivity
    have hint_pos : 0 < ∫ t in (0 : ℝ)..1, f₀ t :=
      intervalIntegral.integral_pos zero_lt_one hf₀_cont (fun _ _ ↦ sq_nonneg _)
        ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hf₀_half⟩
    have hμ_pos : 0 < μ := by dsimp only [μ]; norm_num
    exact lt_of_lt_of_le (mul_pos hμ_pos hint_pos) (le_add_of_nonneg_left h1_nn)
  obtain ⟨hβ_pos, hdecay, htend⟩ := pdhgPde_exponential_convergence (by norm_num) (by norm_num)
    (by norm_num) htube_reg (fun _ _ ↦ hφ_C2.contDiffAt) hsol contDiff_const hgam_smooth htube_traj
    (fun t _ ↦ by simp [lam]) le_rfl le_rfl (by norm_num)
  exact ⟨htube_reg, hsol, htube_traj, hlyap_pos, hβ_pos, hdecay, htend⟩

end Papers.arxiv_2601_23244

