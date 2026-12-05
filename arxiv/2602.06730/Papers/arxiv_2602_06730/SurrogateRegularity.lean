module

public import Papers.arxiv_2602_06730.Defs

import PaperLib.Optimization.Minimax.DanskinEnvelope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Regularity, Convexity-Concavity, and Danskin Calculus (`arXiv:2602.06730v2`)

Exact partial gradients, strong concavity in the adversarial variable, strong convexity in the
decision parameter, gradient Lipschitz bounds, parametric argmax continuity, Danskin envelope
differentiability, and decoupled-risk expectation differentiability for the Lagrangian robust
surrogate of Siyi Wang, Zifan Wang, and Karl H. Johansson, *Wasserstein Robust Performative
Prediction via Lagrangian Relaxation* (`arXiv:2602.06730v2`).

## Main declarations

- **Exact partial gradients of `sqDistCost` and `robustSurrogate`**:
  `Papers.arxiv_2602_06730.hasGradientAt_sqDistCost_snd`,
  `Papers.arxiv_2602_06730.gradient_sqDistCost_snd`,
  `Papers.arxiv_2602_06730.hasGradientAt_robustSurrogate_theta`,
  `Papers.arxiv_2602_06730.gradient_robustSurrogate_theta`,
  `Papers.arxiv_2602_06730.hasGradientAt_robustSurrogate_zeta`,
  `Papers.arxiv_2602_06730.gradient_robustSurrogate_zeta`,
  `Papers.arxiv_2602_06730.continuous_gradient_robustSurrogate_theta`.
- **Strong concavity in `ζ` and strong convexity in `θ`**:
  `Papers.arxiv_2602_06730.strongConcaveOn_robustSurrogate_zeta`,
  `Papers.arxiv_2602_06730.isSurrogateConcaveOn_of_isLossConcaveOn`,
  `Papers.arxiv_2602_06730.isSurrogateConcaveOn_of_lipschitzGrad_snd`,
  `Papers.arxiv_2602_06730.strongConvexOn_robustSurrogate_theta`,
  `Papers.arxiv_2602_06730.continuousOn_worstCaseSurrogate_xi`,
  `Papers.arxiv_2602_06730.integrable_worstCaseSurrogate_xi`,
  `Papers.arxiv_2602_06730.strongConvexOn_worstCaseSurrogate_theta`,
  `Papers.arxiv_2602_06730.strongConvexOn_decoupledRisk_snd`.
- **Gradient Lipschitz regularity of `robustSurrogate`**:
  `Papers.arxiv_2602_06730.norm_gradient_robustSurrogate_theta_sub_theta_le`,
  `Papers.arxiv_2602_06730.norm_gradient_robustSurrogate_theta_sub_xi_le`,
  `Papers.arxiv_2602_06730.norm_gradient_robustSurrogate_theta_sub_zeta_le`,
  `Papers.arxiv_2602_06730.norm_gradient_robustSurrogate_zeta_sub_theta_le`,
  `Papers.arxiv_2602_06730.norm_gradient_robustSurrogate_zeta_sub_xi_le`.
- **Adversarial perturbation stability, Danskin calculus, and `decoupledRisk` gradients**:
  `Papers.arxiv_2602_06730.existsUnique_isMaxOn_robustSurrogate`,
  `Papers.arxiv_2602_06730.continuousAt_advPerturbation_prod`,
  `Papers.arxiv_2602_06730.continuousAt_advPerturbation_theta`,
  `Papers.arxiv_2602_06730.hasGradientAt_worstCaseSurrogate_theta`,
  `Papers.arxiv_2602_06730.gradient_worstCaseSurrogate_theta`,
  `Papers.arxiv_2602_06730.norm_advPerturbation_sub_theta_le`,
  `Papers.arxiv_2602_06730.norm_gradient_worstCaseSurrogate_sub_theta_le`,
  `Papers.arxiv_2602_06730.norm_advPerturbation_sub_xi_le`,
  `Papers.arxiv_2602_06730.norm_gradient_worstCaseSurrogate_sub_xi_le`,
  `Papers.arxiv_2602_06730.continuousOn_gradient_worstCaseSurrogate_xi`,
  `Papers.arxiv_2602_06730.integrable_gradient_worstCaseSurrogate_xi`,
  `Papers.arxiv_2602_06730.hasGradientAt_decoupledRisk_snd`,
  `Papers.arxiv_2602_06730.gradient_decoupledRisk_snd`.
- **Sample-wise Lipschitz regularity of `worstCaseSurrogate`**:
  `Papers.arxiv_2602_06730.abs_worstCaseSurrogate_sub_xi_le`.
- **Hypothesis-sharpness counterexamples**:
  `Papers.arxiv_2602_06730.not_strongConvexOn_robustSurrogate_theta_of_isLossSmoothOn`,
  `Papers.arxiv_2602_06730.not_existsUnique_isMaxOn_robustSurrogate_of_lam_min_eq_zero`.

## Source correspondence

Anchored to `{3algorithm,3analysis,6appendix}.tex`:

- `3algorithm.tex` (`\label{sec:alg}`,
  lines 74–87): `strongConcaveOn_robustSurrogate_zeta`, `isSurrogateConcaveOn_of_isLossConcaveOn`,
  `isSurrogateConcaveOn_of_lipschitzGrad_snd`, `strongConvexOn_robustSurrogate_theta`,
  `strongConvexOn_worstCaseSurrogate_theta`, `strongConvexOn_decoupledRisk_snd`.
- `3algorithm.tex` (Lemma 3) and `6appendix.tex`
  (lines 2–68): `hasGradientAt_sqDistCost_snd`, `hasGradientAt_robustSurrogate_theta`,
  `hasGradientAt_robustSurrogate_zeta`, `norm_gradient_robustSurrogate_theta_sub_theta_le`,
  `norm_gradient_robustSurrogate_theta_sub_xi_le`,
  `norm_gradient_robustSurrogate_theta_sub_zeta_le`,
  `norm_gradient_robustSurrogate_zeta_sub_theta_le`,
  `norm_gradient_robustSurrogate_zeta_sub_xi_le`.
- `3algorithm.tex` (Lemma 4) and `6appendix.tex` (lines 70–136):
  `existsUnique_isMaxOn_robustSurrogate`, `continuousAt_advPerturbation_theta`,
  `hasGradientAt_worstCaseSurrogate_theta`, `gradient_worstCaseSurrogate_theta`,
  `norm_advPerturbation_sub_theta_le`, `norm_gradient_worstCaseSurrogate_sub_theta_le`,
  `norm_advPerturbation_sub_xi_le`, `norm_gradient_worstCaseSurrogate_sub_xi_le`,
  `hasGradientAt_decoupledRisk_snd`, `gradient_decoupledRisk_snd`.
- `3analysis.tex` (Lemma 5) and `6appendix.tex` (lines 354–368):
  `abs_worstCaseSurrogate_sub_xi_le`.

## Hypothesis sharpness

- **Strong convexity of `l` in `\label{assumption:strongly convex}`**:
  `not_strongConvexOn_robustSurrogate_theta_of_isLossSmoothOn` shows that `m`-strong convexity of
  the loss `l` in `θ` cannot be omitted when deriving strong convexity of `robustSurrogate` in `θ`
  from `\label{assumption:loss function}` and `\label{assumption:lambda}` alone.
- **Strict positivity `0 < \lambda_{\min}` / `0 < \mu` in `\label{assumption:lambda}` and
  `\label{assumption:concave}`**:
  `not_existsUnique_isMaxOn_robustSurrogate_of_lam_min_eq_zero` shows that maximizer uniqueness
  for `ζ ↦ robustSurrogate l lam sqDistCost θ ξ ζ` fails on nontrivial compact convex sets if
  `\lambda_{\min}` (and hence `\mu`) is permitted to equal zero.
-/

public section

namespace Papers.arxiv_2602_06730

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Exact gradients of `sqDistCost` and `robustSurrogate` -/

section SqDistCostGrad

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The squared-norm transport cost `z ↦ sqDistCost ξ z` has gradient `(2 : ℝ) • (ζ - ξ)` at `ζ`.
-/
theorem hasGradientAt_sqDistCost_snd (ξ ζ : F) :
    HasGradientAt (fun z ↦ sqDistCost ξ z) ((2 : ℝ) • (ζ - ξ)) ζ := by
  rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
  have hnorm : HasFDerivAt (fun z : F ↦ ‖z - ξ‖ ^ 2)
      (2 • (innerSL ℝ (ζ - ξ)).comp (ContinuousLinearMap.id ℝ F)) ζ :=
    ((hasFDerivAt_id ζ).sub_const ξ).norm_sq
  have hfun : (fun z : F ↦ ‖z - ξ‖ ^ 2) = fun z : F ↦ sqDistCost ξ z :=
    funext fun z ↦ by rw [sqDistCost_apply, norm_sub_rev]
  have hlin : (2 • (innerSL ℝ (ζ - ξ)).comp (ContinuousLinearMap.id ℝ F)) =
      innerSL ℝ ((2 : ℝ) • (ζ - ξ)) := by
    ext v; simp [two_smul]
  rwa [hfun, hlin] at hnorm

/-- Evaluation of the gradient of `z ↦ sqDistCost ξ z` at `ζ`. -/
theorem gradient_sqDistCost_snd (ξ ζ : F) :
    gradient (fun z ↦ sqDistCost ξ z) ζ = (2 : ℝ) • (ζ - ξ) :=
  (hasGradientAt_sqDistCost_snd ξ ζ).gradient

end SqDistCostGrad

section SurrogateGradients

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Under `IsLossSmoothOn` and `IsPenaltyRegularOn`, the partial gradient of
`x ↦ robustSurrogate l lam sqDistCost x ξ ζ` at `θ` is
`gradient (fun x ↦ l x ζ) θ - sqDistCost ξ ζ • gradient lam θ`. -/
theorem hasGradientAt_robustSurrogate_theta {Θ : Set E} {Ξ : Set F}
    {L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam : ℝ} {l : E → F → ℝ} {lam : E → ℝ}
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (θ : E) (ξ ζ : F) :
    HasGradientAt (fun x ↦ robustSurrogate l lam sqDistCost x ξ ζ)
      (gradient (fun x ↦ l x ζ) θ - sqDistCost ξ ζ • gradient lam θ) θ := by
  rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
  have h1 : HasFDerivAt (fun x ↦ l x ζ) (innerSL ℝ (gradient (fun x ↦ l x ζ) θ)) θ :=
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hl.hasGradientAt_fst θ ζ)
  have h2 : HasFDerivAt lam (innerSL ℝ (gradient lam θ)) θ :=
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hlam.hasGradientAt θ)
  have hsub := h1.sub (h2.mul_const (sqDistCost ξ ζ))
  have hfun : ((fun x ↦ l x ζ) - fun y ↦ lam y * sqDistCost ξ ζ) =
      fun x ↦ robustSurrogate l lam sqDistCost x ξ ζ :=
    funext fun x ↦ by simp only [Pi.sub_apply, robustSurrogate_apply]
  have hlin : innerSL ℝ (gradient (fun x ↦ l x ζ) θ) -
      sqDistCost ξ ζ • innerSL ℝ (gradient lam θ) =
      innerSL ℝ (gradient (fun x ↦ l x ζ) θ - sqDistCost ξ ζ • gradient lam θ) := by
    ext v
    simp only [sub_apply, smul_apply, innerSL_apply_apply, inner_sub_left, real_inner_smul_left,
      smul_eq_mul]
  rwa [hfun, hlin] at hsub

/-- Formula for `gradient (fun x ↦ robustSurrogate l lam sqDistCost x ξ ζ) θ` under
`IsLossSmoothOn` and `IsPenaltyRegularOn`. -/
theorem gradient_robustSurrogate_theta {Θ : Set E} {Ξ : Set F}
    {L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam : ℝ} {l : E → F → ℝ} {lam : E → ℝ}
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (θ : E) (ξ ζ : F) :
    gradient (fun x ↦ robustSurrogate l lam sqDistCost x ξ ζ) θ =
      gradient (fun x ↦ l x ζ) θ - sqDistCost ξ ζ • gradient lam θ :=
  (hasGradientAt_robustSurrogate_theta hl hlam θ ξ ζ).gradient

/-- Under `IsLossSmoothOn`, the partial gradient of
`z ↦ robustSurrogate l lam sqDistCost θ ξ z` at `ζ` is
`gradient (fun z ↦ l θ z) ζ - (2 * lam θ) • (ζ - ξ)`. -/
theorem hasGradientAt_robustSurrogate_zeta {Θ : Set E} {Ξ : Set F}
    {L_θθ L_θζ L_ζθ : ℝ} {l : E → F → ℝ} {lam : E → ℝ}
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (θ : E) (ξ ζ : F) :
    HasGradientAt (fun z ↦ robustSurrogate l lam sqDistCost θ ξ z)
      (gradient (fun z ↦ l θ z) ζ - (2 * lam θ) • (ζ - ξ)) ζ := by
  rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
  have h1 : HasFDerivAt (fun z ↦ l θ z) (innerSL ℝ (gradient (fun z ↦ l θ z) ζ)) ζ :=
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hl.hasGradientAt_snd θ ζ)
  have h2 : HasFDerivAt (fun z ↦ sqDistCost ξ z) (innerSL ℝ ((2 : ℝ) • (ζ - ξ))) ζ :=
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_sqDistCost_snd ξ ζ)
  have hsub := h1.sub (h2.const_mul (lam θ))
  have hfun : ((fun z ↦ l θ z) - fun y ↦ lam θ * sqDistCost ξ y) =
      fun z ↦ robustSurrogate l lam sqDistCost θ ξ z :=
    funext fun z ↦ by simp only [Pi.sub_apply, robustSurrogate_apply]
  have hlin : innerSL ℝ (gradient (fun z ↦ l θ z) ζ) -
      lam θ • innerSL ℝ ((2 : ℝ) • (ζ - ξ)) =
      innerSL ℝ (gradient (fun z ↦ l θ z) ζ - (2 * lam θ) • (ζ - ξ)) := by
    ext v
    simp only [sub_apply, smul_apply, innerSL_apply_apply, inner_sub_left, real_inner_smul_left,
      smul_eq_mul]
    ring
  rwa [hfun, hlin] at hsub

/-- Formula for `gradient (fun z ↦ robustSurrogate l lam sqDistCost θ ξ z) ζ` under
`IsLossSmoothOn`. -/
theorem gradient_robustSurrogate_zeta {Θ : Set E} {Ξ : Set F}
    {L_θθ L_θζ L_ζθ : ℝ} {l : E → F → ℝ} {lam : E → ℝ}
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (θ : E) (ξ ζ : F) :
    gradient (fun z ↦ robustSurrogate l lam sqDistCost θ ξ z) ζ =
      gradient (fun z ↦ l θ z) ζ - (2 * lam θ) • (ζ - ξ) :=
  (hasGradientAt_robustSurrogate_zeta hl θ ξ ζ).gradient

/-- Joint continuity of `(θ, ζ) ↦ gradient (fun x ↦ robustSurrogate l lam sqDistCost x ξ ζ) θ` on
`E × F` for any fixed `ξ : F`, under `IsLossSmoothOn` and `IsPenaltyRegularOn`. -/
theorem continuous_gradient_robustSurrogate_theta {Θ : Set E} {Ξ : Set F}
    {L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam : ℝ} {l : E → F → ℝ} {lam : E → ℝ}
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam) (ξ : F) :
    Continuous (fun p : E × F ↦
      gradient (fun x ↦ robustSurrogate l lam sqDistCost x ξ p.2) p.1) := by
  have heq : (fun p : E × F ↦
      gradient (fun x ↦ robustSurrogate l lam sqDistCost x ξ p.2) p.1) =
      fun p : E × F ↦ gradient (fun x ↦ l x p.2) p.1 - sqDistCost ξ p.2 • gradient lam p.1 :=
    funext fun p ↦ gradient_robustSurrogate_theta hl hlam p.1 ξ p.2
  rw [heq]
  have hc_cost : Continuous (fun p : E × F ↦ sqDistCost ξ p.2) :=
    continuous_sqDistCost.comp (continuous_const.prodMk continuous_snd)
  exact hl.continuous_gradient_fst.sub (hc_cost.smul (hlam.continuous_gradient.comp continuous_fst))

end SurrogateGradients

/-! ### Strong concavity in `ζ` and strong convexity in `θ` -/

section ZetaConcave

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Strong concavity of `robustSurrogate` in `ζ`**: if `Ξ` is convex, `l` satisfies
`IsLossConcaveOn Θ Ξ l`, `lam` satisfies `IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam`,
and `θ ∈ Θ`, then `ζ ↦ robustSurrogate l lam sqDistCost θ ξ ζ` is `(2 * lam_min)`-strongly concave
on `Ξ` for every `ξ : F`. -/
theorem strongConcaveOn_robustSurrogate_zeta {Θ : Set E} {Ξ : Set F}
    {lam_min lam_max L_lam H_lam : ℝ} {l : E → F → ℝ} {lam : E → ℝ}
    (hΞconv : Convex ℝ Ξ) (hconc : IsLossConcaveOn Θ Ξ l)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    {θ : E} (hθ : θ ∈ Θ) (ξ : F) :
    StrongConcaveOn Ξ (2 * lam_min) (robustSurrogate l lam sqDistCost θ ξ) := by
  rw [Optimization.strongConcaveOn_iff_strongConvexOn_neg]
  have hlc : ConcaveOn ℝ Ξ (fun ζ ↦ l θ ζ) := ⟨hΞconv, (isLossConcaveOn_iff.mp hconc θ hθ).2⟩
  have hlam_ge : lam_min ≤ lam θ := ((isPenaltyRegularOn_iff.mp hlam).2.2.2.2.2.1 θ hθ).1
  refine ⟨hΞconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hconv := hlc.neg.2 hx hy ha hb hab
  have hsq_id : ‖(a • x + b • y) - ξ‖ ^ 2 =
      a * ‖x - ξ‖ ^ 2 + b * ‖y - ξ‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
    have h1 : (a • x + b • y) - ξ = a • (x - ξ) + b • (y - ξ) := by
      calc (a • x + b • y) - ξ = (a • x + b • y) - (a + b) • ξ := by rw [hab, one_smul]
        _ = a • (x - ξ) + b • (y - ξ) := by rw [add_smul, smul_sub, smul_sub]; abel
    have h2 : (x - ξ) - (y - ξ) = x - y := sub_sub_sub_cancel_right x y ξ
    rw [h1, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
    have h3 := norm_sub_sq_real (x - ξ) (y - ξ)
    rw [h2] at h3
    linear_combination (a * ‖x - ξ‖ ^ 2 + b * ‖y - ξ‖ ^ 2) * hab + (a * b) * h3
  have hmul_sq : lam θ * ‖(a • x + b • y) - ξ‖ ^ 2 =
      a * (lam θ * ‖x - ξ‖ ^ 2) + b * (lam θ * ‖y - ξ‖ ^ 2) -
        lam θ * (a * b * ‖x - y‖ ^ 2) := by
    rw [hsq_id]; ring
  have hmul : lam_min * (a * b * ‖x - y‖ ^ 2) ≤ lam θ * (a * b * ‖x - y‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hlam_ge (by positivity)
  simp only [Pi.neg_apply, robustSurrogate_apply, sqDistCost_apply, norm_sub_rev ξ,
    smul_eq_mul] at hconv ⊢
  linarith

/-- **Strong surrogate concavity from concave loss**: if `Ξ` is convex, `l` satisfies
`IsLossConcaveOn Θ Ξ l`, `lam` satisfies `IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam`,
and `0 < lam_min`, then `IsSurrogateConcaveOn Θ Ξ l lam sqDistCost (2 * lam_min)`. -/
theorem isSurrogateConcaveOn_of_isLossConcaveOn {Θ : Set E} {Ξ : Set F}
    {lam_min lam_max L_lam H_lam : ℝ} {l : E → F → ℝ} {lam : E → ℝ}
    (hΞconv : Convex ℝ Ξ) (hconc : IsLossConcaveOn Θ Ξ l)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hlam_pos : 0 < lam_min) :
    IsSurrogateConcaveOn Θ Ξ l lam sqDistCost (2 * lam_min) :=
  isSurrogateConcaveOn_iff.mpr
    ⟨by positivity, fun _ hθ ξ _ ↦ strongConcaveOn_robustSurrogate_zeta hΞconv hconc hlam hθ ξ⟩

/-- **Strong surrogate concavity from second-argument gradient Lipschitzness**: if `Ξ` is convex,
`l` satisfies `IsLossSmoothOn`, `lam` satisfies `IsPenaltyRegularOn`,
`ζ ↦ gradient (fun z ↦ l θ z) ζ` is `L_ζζ`-Lipschitz on `Ξ` for all `θ ∈ Θ` with
`0 ≤ L_ζζ < 2 * lam_min`, then `IsSurrogateConcaveOn Θ Ξ l lam sqDistCost (2 * lam_min - L_ζζ)`.
-/
theorem isSurrogateConcaveOn_of_lipschitzGrad_snd {Θ : Set E} {Ξ : Set F} [CompleteSpace F]
    {L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam L_ζζ : ℝ} {l : E → F → ℝ} {lam : E → ℝ}
    (hΞconv : Convex ℝ Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hL_ζζ0 : 0 ≤ L_ζζ)
    (hl_lip : ∀ θ ∈ Θ, ∀ ζ ∈ Ξ, ∀ ζ' ∈ Ξ,
      ‖gradient (fun z ↦ l θ z) ζ - gradient (fun z ↦ l θ z) ζ'‖ ≤ L_ζζ * ‖ζ - ζ'‖)
    (hL_lt : L_ζζ < 2 * lam_min) :
    IsSurrogateConcaveOn Θ Ξ l lam sqDistCost (2 * lam_min - L_ζζ) := by
  refine isSurrogateConcaveOn_iff.mpr ⟨sub_pos.mpr hL_lt, fun θ hθ ξ _ ↦ ?_⟩
  have hlam_ge : lam_min ≤ lam θ := ((isPenaltyRegularOn_iff.mp hlam).2.2.2.2.2.1 θ hθ).1
  have hlg : PaperLib.Optimization.IsLipschitzGradOn L_ζζ (fun z ↦ l θ z)
      (fun z ↦ gradient (fun w ↦ l θ w) z) Ξ :=
    PaperLib.Optimization.isLipschitzGradOn_iff.mpr
      ⟨hL_ζζ0,
        fun ζ _ ↦ Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hl.hasGradientAt_snd θ ζ),
        hl_lip θ hθ⟩
  have hsc := (Optimization.strongConcaveOn_sub_half_mul_norm_sub_sq_of_isLipschitzGradOn
    hlg hΞconv (2 * lam θ) ξ).mono (by linarith : 2 * lam_min - L_ζζ ≤ 2 * lam θ - L_ζζ)
  have heq : (fun v : F ↦ l θ v - (2 * lam θ) / 2 * ‖v - ξ‖ ^ 2) =
      robustSurrogate l lam sqDistCost θ ξ := by
    funext v; simp only [robustSurrogate_apply, sqDistCost_apply, norm_sub_rev ξ v]; ring
  rwa [heq] at hsc

end ZetaConcave

section ThetaConvexPointwise

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F]

/-- **Strong convexity of `robustSurrogate` in `θ`**: if `Θ` is convex, `Ξ` is bounded, `lam`
satisfies `IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam`, `ξ, ζ ∈ Ξ`, and
`θ ↦ l θ ζ` is `γ_l`-strongly convex on `Θ`, then
`θ ↦ robustSurrogate l lam sqDistCost θ ξ ζ` is `(γ_l - H_lam * Metric.diam Ξ ^ 2)`-strongly convex
on `Θ`. -/
theorem strongConvexOn_robustSurrogate_theta {Θ : Set E} {Ξ : Set F}
    {lam_min lam_max L_lam H_lam γ_l : ℝ} {l : E → F → ℝ} {lam : E → ℝ}
    (hΘ : Convex ℝ Θ) (hΞ : Bornology.IsBounded Ξ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    {ξ ζ : F} (hξ : ξ ∈ Ξ) (hζ : ζ ∈ Ξ)
    (hl_sc : StrongConvexOn Θ γ_l (fun θ ↦ l θ ζ)) :
    StrongConvexOn Θ (γ_l - H_lam * Metric.diam Ξ ^ 2)
      (fun θ ↦ robustSurrogate l lam sqDistCost θ ξ ζ) := by
  obtain ⟨_, _, _, _, hH_lam0, _, _, hlam_lip⟩ := isPenaltyRegularOn_iff.mp hlam
  have hlip_on : PaperLib.Optimization.IsLipschitzGradOn H_lam lam (gradient lam) Θ :=
    PaperLib.Optimization.isLipschitzGradOn_iff.mpr
      ⟨hH_lam0,
        fun θ _ ↦ Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hlam.hasGradientAt θ),
        fun θ hθ θ' hθ' ↦ hlam_lip θ hθ θ' hθ'⟩
  have hsc_pen : StrongConvexOn Θ (-H_lam) (-lam) := by
    have hsc := Optimization.strongConcaveOn_sub_half_mul_norm_sub_sq_of_isLipschitzGradOn
      hlip_on hΘ 0 0
    simp only [zero_sub, zero_div, zero_mul, sub_zero] at hsc
    exact Optimization.strongConcaveOn_iff_strongConvexOn_neg.mp hsc
  have hcost_le : sqDistCost ξ ζ * H_lam ≤ H_lam * Metric.diam Ξ ^ 2 := by
    nlinarith [sqDistCost_le_diam_sq hΞ hξ hζ]
  refine ⟨hΘ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := hl_sc.2 hx hy ha hb hab
  have h2 := hsc_pen.2 hx hy ha hb hab
  have h2' := mul_le_mul_of_nonneg_left h2 (sqDistCost_nonneg ξ ζ)
  have hmul : sqDistCost ξ ζ * H_lam * (a * b * ‖x - y‖ ^ 2) ≤
      H_lam * Metric.diam Ξ ^ 2 * (a * b * ‖x - y‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hcost_le (by positivity)
  simp only [Pi.neg_apply, smul_eq_mul, robustSurrogate_apply] at h1 h2' ⊢
  linarith

end ThetaConvexPointwise

section ThetaConvexWorstCase

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private lemma continuousOn_robustSurrogate_zeta {Θ : Set E} {Ξ : Set F}
    {L_θθ L_θζ L_ζθ : ℝ} {l : E → F → ℝ}
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l) (lam : E → ℝ) (θ : E) (ξ : F) :
    ContinuousOn (robustSurrogate l lam sqDistCost θ ξ) Ξ := by
  have hl_cont : Continuous (fun ζ : F ↦ l θ ζ) :=
    hl.continuous.comp (continuous_const.prodMk continuous_id)
  have hc_cont : Continuous (fun ζ : F ↦ sqDistCost ξ ζ) :=
    continuous_sqDistCost.comp (continuous_const.prodMk continuous_id)
  have hfun : robustSurrogate l lam sqDistCost θ ξ =
      (fun ζ ↦ l θ ζ) - (fun _ ↦ lam θ) * fun ζ ↦ sqDistCost ξ ζ :=
    funext fun ζ ↦ by simp only [Pi.sub_apply, Pi.mul_apply, robustSurrogate_apply]
  rw [hfun]
  exact (hl_cont.sub (continuous_const.mul hc_cont)).continuousOn

/-- Continuity of `ξ ↦ worstCaseSurrogate l lam sqDistCost Ξ θ ξ` on a nonempty compact set `Ξ`
under `IsLossSmoothOn`. -/
theorem continuousOn_worstCaseSurrogate_xi {Θ : Set E} {Ξ : Set F}
    {L_θθ L_θζ L_ζθ : ℝ} {l : E → F → ℝ}
    (hΞne : Ξ.Nonempty) (hΞ : IsCompact Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l) (lam : E → ℝ) (θ : E) :
    ContinuousOn (worstCaseSurrogate l lam sqDistCost Ξ θ) Ξ := by
  set K : ℝ := |lam θ| * (2 * Metric.diam Ξ)
  have hK : 0 ≤ K := mul_nonneg (abs_nonneg _) (mul_nonneg zero_le_two Metric.diam_nonneg)
  have hstep : ∀ ξ₁ ∈ Ξ, ∀ ξ₂ ∈ Ξ,
      worstCaseSurrogate l lam sqDistCost Ξ θ ξ₁ -
        worstCaseSurrogate l lam sqDistCost Ξ θ ξ₂ ≤ K * ‖ξ₁ - ξ₂‖ := by
    intro ξ₁ hξ₁ ξ₂ hξ₂
    obtain ⟨hζ₁, _, heq₁⟩ := advPerturbation_mem_and_isMaxOn hΞne hΞ
      (continuousOn_robustSurrogate_zeta hl lam θ ξ₁)
    obtain ⟨_, hmax₂, heq₂⟩ := advPerturbation_mem_and_isMaxOn hΞne hΞ
      (continuousOn_robustSurrogate_zeta hl lam θ ξ₂)
    set ζ₁ := advPerturbation l lam sqDistCost Ξ θ ξ₁
    have hle : robustSurrogate l lam sqDistCost θ ξ₂ ζ₁ ≤
        worstCaseSurrogate l lam sqDistCost Ξ θ ξ₂ := heq₂ ▸ isMaxOn_iff.mp hmax₂ _ hζ₁
    have hdiff : worstCaseSurrogate l lam sqDistCost Ξ θ ξ₁ -
        robustSurrogate l lam sqDistCost θ ξ₂ ζ₁ =
        -lam θ * (sqDistCost ξ₁ ζ₁ - sqDistCost ξ₂ ζ₁) := by
      rw [heq₁, robustSurrogate_apply, robustSurrogate_apply]; ring
    have habs : |-lam θ * (sqDistCost ξ₁ ζ₁ - sqDistCost ξ₂ ζ₁)| ≤ K * ‖ξ₁ - ξ₂‖ := by
      rw [abs_mul, abs_neg]
      simpa only [K, mul_assoc] using mul_le_mul_of_nonneg_left
        (abs_sqDistCost_sub_left_le hΞ.isBounded hξ₁ hξ₂ hζ₁) (abs_nonneg _)
    linarith [le_abs_self (-lam θ * (sqDistCost ξ₁ ζ₁ - sqDistCost ξ₂ ζ₁))]
  refine (lipschitzOnWith_iff_norm_sub_le (C := Real.toNNReal K)).mpr (fun ξ₁ hξ₁ ξ₂ hξ₂ ↦ ?_)
    |>.continuousOn
  rw [Real.coe_toNNReal K hK, Real.norm_eq_abs]
  have h21 := hstep ξ₂ hξ₂ ξ₁ hξ₁
  rw [norm_sub_rev ξ₂ ξ₁] at h21
  exact abs_le.mpr ⟨by linarith, hstep ξ₁ hξ₁ ξ₂ hξ₂⟩

/-- **Strong convexity of `worstCaseSurrogate` in `θ`**: on nonempty compact `Ξ` and convex `Θ`, if
`l` satisfies `IsLossSmoothOn`, `lam` satisfies `IsPenaltyRegularOn`, and `θ ↦ l θ ζ` is
`γ_l`-strongly convex on `Θ` for all `ζ ∈ Ξ`, then `θ ↦ worstCaseSurrogate l lam sqDistCost Ξ θ ξ`
is `(γ_l - H_lam * Metric.diam Ξ ^ 2)`-strongly convex on `Θ` for every `ξ ∈ Ξ`. -/
theorem strongConvexOn_worstCaseSurrogate_theta {Θ : Set E} {Ξ : Set F}
    {L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam γ_l : ℝ} {l : E → F → ℝ} {lam : E → ℝ}
    (hΘ : Convex ℝ Θ) (hΞne : Ξ.Nonempty) (hΞ : IsCompact Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hl_sc : ∀ ζ ∈ Ξ, StrongConvexOn Θ γ_l (fun θ ↦ l θ ζ))
    {ξ : F} (hξ : ξ ∈ Ξ) :
    StrongConvexOn Θ (γ_l - H_lam * Metric.diam Ξ ^ 2)
      (fun θ ↦ worstCaseSurrogate l lam sqDistCost Ξ θ ξ) := by
  refine ⟨hΘ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set θ_ab : E := a • x + b • y
  obtain ⟨hζ_ab, _, heq_ab⟩ := advPerturbation_mem_and_isMaxOn hΞne hΞ
    (continuousOn_robustSurrogate_zeta hl lam θ_ab ξ)
  obtain ⟨_, hmax_x, heq_x⟩ := advPerturbation_mem_and_isMaxOn hΞne hΞ
    (continuousOn_robustSurrogate_zeta hl lam x ξ)
  obtain ⟨_, hmax_y, heq_y⟩ := advPerturbation_mem_and_isMaxOn hΞne hΞ
    (continuousOn_robustSurrogate_zeta hl lam y ξ)
  set ζ_ab : F := advPerturbation l lam sqDistCost Ξ θ_ab ξ
  have hcomb := (strongConvexOn_robustSurrogate_theta hΘ hΞ.isBounded hlam hξ hζ_ab
    (hl_sc ζ_ab hζ_ab)).2 hx hy ha hb hab
  have hx_le : robustSurrogate l lam sqDistCost x ξ ζ_ab ≤
      worstCaseSurrogate l lam sqDistCost Ξ x ξ := heq_x ▸ isMaxOn_iff.mp hmax_x ζ_ab hζ_ab
  have hy_le : robustSurrogate l lam sqDistCost y ξ ζ_ab ≤
      worstCaseSurrogate l lam sqDistCost Ξ y ξ := heq_y ▸ isMaxOn_iff.mp hmax_y ζ_ab hζ_ab
  simp only [smul_eq_mul] at hcomb ⊢
  rw [heq_ab]
  linarith [mul_le_mul_of_nonneg_left hx_le ha, mul_le_mul_of_nonneg_left hy_le hb]

end ThetaConvexWorstCase

section ThetaConvexDecoupled

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [OpensMeasurableSpace F]

/-- Bochner integrability of `ξ ↦ worstCaseSurrogate l lam sqDistCost Ξ θ ξ` against any
probability measure `μ ∈ supportedProbMeasures Ξ` on compact `Ξ` under `IsLossSmoothOn`. -/
theorem integrable_worstCaseSurrogate_xi {Θ : Set E} {Ξ : Set F}
    {L_θθ L_θζ L_ζθ : ℝ} {l : E → F → ℝ} {μ : Measure F}
    (hΞ : IsCompact Ξ) (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hμ : μ ∈ supportedProbMeasures Ξ) (lam : E → ℝ) (θ : E) :
    Integrable (worstCaseSurrogate l lam sqDistCost Ξ θ) μ :=
  integrable_of_continuousOn_of_mem_supportedProbMeasures hΞ
    (continuousOn_worstCaseSurrogate_xi (nonempty_of_mem_supportedProbMeasures hμ) hΞ hl lam θ) hμ

/-- **Strong convexity of `decoupledRisk` in its second argument**: if `Θ` is convex, `Ξ` is
compact, `l` satisfies `IsLossSmoothOn`, `lam` satisfies `IsPenaltyRegularOn`, `θ ↦ l θ ζ` is
`γ_l`-strongly convex on `Θ` for all `ζ ∈ Ξ`, and `P_hat θ₀ ∈ supportedProbMeasures Ξ`, then
`θ ↦ decoupledRisk l lam sqDistCost Ξ P_hat θ₀ θ` is
`(γ_l - H_lam * Metric.diam Ξ ^ 2)`-strongly convex on `Θ`. -/
theorem strongConvexOn_decoupledRisk_snd {Θ : Set E} {Ξ : Set F}
    {L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam γ_l : ℝ} {l : E → F → ℝ} {lam : E → ℝ}
    {P_hat : E → Measure F} {θ₀ : E}
    (hΘ : Convex ℝ Θ) (hΞ : IsCompact Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hl_sc : ∀ ζ ∈ Ξ, StrongConvexOn Θ γ_l (fun θ ↦ l θ ζ))
    (hP : P_hat θ₀ ∈ supportedProbMeasures Ξ) :
    StrongConvexOn Θ (γ_l - H_lam * Metric.diam Ξ ^ 2)
      (fun θ ↦ decoupledRisk l lam sqDistCost Ξ P_hat θ₀ θ) := by
  classical
  obtain ⟨ξ₀, hξ₀⟩ := nonempty_of_mem_supportedProbMeasures hP
  have hΞne : Ξ.Nonempty := ⟨ξ₀, hξ₀⟩
  have hprob : IsProbabilityMeasure (P_hat θ₀) :=
    isProbabilityMeasure_of_mem_supportedProbMeasures hP
  let ℓ : E → F → ℝ := fun θ ξ ↦
    if ξ ∈ Ξ then worstCaseSurrogate l lam sqDistCost Ξ θ ξ
    else worstCaseSurrogate l lam sqDistCost Ξ θ ξ₀
  have hℓ_sc : ∀ ξ : F, StrongConvexOn Θ (γ_l - H_lam * Metric.diam Ξ ^ 2) (fun θ ↦ ℓ θ ξ) := by
    intro ξ; by_cases hξ : ξ ∈ Ξ
    · simpa only [ℓ, hξ, ↓reduceIte] using
        strongConvexOn_worstCaseSurrogate_theta hΘ hΞne hΞ hl hlam hl_sc hξ
    · simpa only [ℓ, hξ, ↓reduceIte] using
        strongConvexOn_worstCaseSurrogate_theta hΘ hΞne hΞ hl hlam hl_sc hξ₀
  have hae_eq : ∀ θ : E, ℓ θ =ᵐ[P_hat θ₀] worstCaseSurrogate l lam sqDistCost Ξ θ := fun θ ↦
    (ae_mem_of_mem_supportedProbMeasures hP).mono fun ξ hξ ↦ by simp [ℓ, hξ]
  have hint : ∀ θ ∈ Θ, Integrable (ℓ θ) (P_hat θ₀) := fun θ _ ↦
    (integrable_worstCaseSurrogate_xi hΞ hl hP lam θ).congr (hae_eq θ).symm
  have hsc_int := Performative.strongConvexOn_integral hΘ hℓ_sc hint
  have hcongr : ∀ θ : E, ∫ ξ, ℓ θ ξ ∂(P_hat θ₀) = decoupledRisk l lam sqDistCost Ξ P_hat θ₀ θ :=
    fun θ ↦ by rw [decoupledRisk_apply]; exact integral_congr_ae (hae_eq θ)
  simpa only [funext hcongr] using hsc_int

end ThetaConvexDecoupled

/-! ### Gradient Lipschitz regularity of `robustSurrogate` -/

section SurrogateGradLipschitz

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Lipschitz bound of `∇_θ φ(·, ξ, ζ)` in `θ` on `Θ` with constant
`phiLipThetaTheta L_θθ H_lam (Metric.diam Ξ)`. -/
theorem norm_gradient_robustSurrogate_theta_sub_theta_le {Θ : Set E} {Ξ : Set F}
    {L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam : ℝ} {l : E → F → ℝ} {lam : E → ℝ}
    (hΞ : Bornology.IsBounded Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    {θ θ' : E} {ξ ζ : F} (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ) (hξ : ξ ∈ Ξ) (hζ : ζ ∈ Ξ) :
    ‖gradient (fun x ↦ robustSurrogate l lam sqDistCost x ξ ζ) θ -
      gradient (fun x ↦ robustSurrogate l lam sqDistCost x ξ ζ) θ'‖ ≤
      phiLipThetaTheta L_θθ H_lam (Metric.diam Ξ) * ‖θ - θ'‖ := by
  obtain ⟨_, _, _, _, hlip_θθ, _, _⟩ := isLossSmoothOn_iff.mp hl
  obtain ⟨_, _, _, _, _, _, _, hlam_lip⟩ := isPenaltyRegularOn_iff.mp hlam
  rw [gradient_robustSurrogate_theta hl hlam θ ξ ζ,
    gradient_robustSurrogate_theta hl hlam θ' ξ ζ]
  have hsplit : (gradient (fun x ↦ l x ζ) θ - sqDistCost ξ ζ • gradient lam θ) -
      (gradient (fun x ↦ l x ζ) θ' - sqDistCost ξ ζ • gradient lam θ') =
      (gradient (fun x ↦ l x ζ) θ - gradient (fun x ↦ l x ζ) θ') -
        sqDistCost ξ ζ • (gradient lam θ - gradient lam θ') := by rw [smul_sub]; abel
  rw [hsplit, phiLipThetaTheta_apply]
  have htri := (norm_sub_le (gradient (fun x ↦ l x ζ) θ - gradient (fun x ↦ l x ζ) θ')
    (sqDistCost ξ ζ • (gradient lam θ - gradient lam θ'))).trans_eq
    (by rw [norm_smul, Real.norm_of_nonneg (sqDistCost_nonneg ξ ζ)])
  have h2 : sqDistCost ξ ζ * ‖gradient lam θ - gradient lam θ'‖ ≤
      (H_lam * Metric.diam Ξ ^ 2) * ‖θ - θ'‖ := by
    simpa only [mul_comm (Metric.diam Ξ ^ 2), mul_assoc] using
      mul_le_mul (sqDistCost_le_diam_sq hΞ hξ hζ) (hlam_lip θ hθ θ' hθ')
        (norm_nonneg _) (sq_nonneg _)
  linarith [hlip_θθ θ hθ θ' hθ' ζ hζ]

/-- Lipschitz bound of `∇_θ φ(θ, ·, ζ)` in `ξ` on `Ξ` with constant
`phiLipThetaXi L_lam (Metric.diam Ξ)`. -/
theorem norm_gradient_robustSurrogate_theta_sub_xi_le {Θ : Set E} {Ξ : Set F}
    {L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam : ℝ} {l : E → F → ℝ} {lam : E → ℝ}
    (hΞ : Bornology.IsBounded Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    {θ : E} {ξ ξ' ζ : F} (hθ : θ ∈ Θ) (hξ : ξ ∈ Ξ) (hξ' : ξ' ∈ Ξ) (hζ : ζ ∈ Ξ) :
    ‖gradient (fun x ↦ robustSurrogate l lam sqDistCost x ξ ζ) θ -
      gradient (fun x ↦ robustSurrogate l lam sqDistCost x ξ' ζ) θ‖ ≤
      phiLipThetaXi L_lam (Metric.diam Ξ) * ‖ξ - ξ'‖ := by
  obtain ⟨_, _, _, _, _, _, hgrad_le, _⟩ := isPenaltyRegularOn_iff.mp hlam
  rw [gradient_robustSurrogate_theta hl hlam θ ξ ζ,
    gradient_robustSurrogate_theta hl hlam θ ξ' ζ]
  have hsub : (gradient (fun x ↦ l x ζ) θ - sqDistCost ξ ζ • gradient lam θ) -
      (gradient (fun x ↦ l x ζ) θ - sqDistCost ξ' ζ • gradient lam θ) =
      -(sqDistCost ξ ζ - sqDistCost ξ' ζ) • gradient lam θ := by rw [neg_sub, sub_smul]; abel
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, phiLipThetaXi_apply]
  calc
    |sqDistCost ξ ζ - sqDistCost ξ' ζ| * ‖gradient lam θ‖
        ≤ (2 * Metric.diam Ξ * ‖ξ - ξ'‖) * L_lam :=
      mul_le_mul (abs_sqDistCost_sub_left_le hΞ hξ hξ' hζ) (hgrad_le θ hθ)
        (norm_nonneg _) (mul_nonneg (mul_nonneg zero_le_two Metric.diam_nonneg) (norm_nonneg _))
    _ = 2 * L_lam * Metric.diam Ξ * ‖ξ - ξ'‖ := by ring

/-- Lipschitz bound of `∇_θ φ(θ, ξ, ·)` in `ζ` on `Ξ` with constant
`phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ)`. -/
theorem norm_gradient_robustSurrogate_theta_sub_zeta_le {Θ : Set E} {Ξ : Set F}
    {L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam : ℝ} {l : E → F → ℝ} {lam : E → ℝ}
    (hΞ : Bornology.IsBounded Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    {θ : E} {ξ ζ ζ' : F} (hθ : θ ∈ Θ) (hξ : ξ ∈ Ξ) (hζ : ζ ∈ Ξ) (hζ' : ζ' ∈ Ξ) :
    ‖gradient (fun x ↦ robustSurrogate l lam sqDistCost x ξ ζ) θ -
      gradient (fun x ↦ robustSurrogate l lam sqDistCost x ξ ζ') θ‖ ≤
      phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ) * ‖ζ - ζ'‖ := by
  obtain ⟨_, _, _, _, _, hlip_θζ, _⟩ := isLossSmoothOn_iff.mp hl
  obtain ⟨_, _, _, _, _, _, hgrad_le, _⟩ := isPenaltyRegularOn_iff.mp hlam
  rw [gradient_robustSurrogate_theta hl hlam θ ξ ζ,
    gradient_robustSurrogate_theta hl hlam θ ξ ζ']
  have hsplit : (gradient (fun x ↦ l x ζ) θ - sqDistCost ξ ζ • gradient lam θ) -
      (gradient (fun x ↦ l x ζ') θ - sqDistCost ξ ζ' • gradient lam θ) =
      (gradient (fun x ↦ l x ζ) θ - gradient (fun x ↦ l x ζ') θ) -
        (sqDistCost ξ ζ - sqDistCost ξ ζ') • gradient lam θ := by rw [sub_smul]; abel
  rw [hsplit, phiLipThetaZeta_apply]
  have htri := (norm_sub_le (gradient (fun x ↦ l x ζ) θ - gradient (fun x ↦ l x ζ') θ)
    ((sqDistCost ξ ζ - sqDistCost ξ ζ') • gradient lam θ)).trans_eq
    (by rw [norm_smul, Real.norm_eq_abs])
  have h2 : |sqDistCost ξ ζ - sqDistCost ξ ζ'| * ‖gradient lam θ‖ ≤
      (2 * L_lam * Metric.diam Ξ) * ‖ζ - ζ'‖ := by
    calc
      |sqDistCost ξ ζ - sqDistCost ξ ζ'| * ‖gradient lam θ‖
          ≤ (2 * Metric.diam Ξ * ‖ζ - ζ'‖) * L_lam :=
        mul_le_mul (abs_sqDistCost_sub_right_le hΞ hξ hζ hζ') (hgrad_le θ hθ)
          (norm_nonneg _) (mul_nonneg (mul_nonneg zero_le_two Metric.diam_nonneg) (norm_nonneg _))
      _ = (2 * L_lam * Metric.diam Ξ) * ‖ζ - ζ'‖ := by ring
  linarith [hlip_θζ θ hθ ζ hζ ζ' hζ']

/-- Lipschitz bound of `∇_ζ φ(·, ξ, ζ)` in `θ` on convex `Θ` with constant
`phiLipZetaTheta L_ζθ L_lam (Metric.diam Ξ)`. -/
theorem norm_gradient_robustSurrogate_zeta_sub_theta_le {Θ : Set E} {Ξ : Set F}
    {L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam : ℝ} {l : E → F → ℝ} {lam : E → ℝ}
    (hΘ : Convex ℝ Θ) (hΞ : Bornology.IsBounded Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    {θ θ' : E} {ξ ζ : F} (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ) (hξ : ξ ∈ Ξ) (hζ : ζ ∈ Ξ) :
    ‖gradient (fun z ↦ robustSurrogate l lam sqDistCost θ ξ z) ζ -
      gradient (fun z ↦ robustSurrogate l lam sqDistCost θ' ξ z) ζ‖ ≤
      phiLipZetaTheta L_ζθ L_lam (Metric.diam Ξ) * ‖θ - θ'‖ := by
  obtain ⟨_, _, _, _, _, _, hlip_ζθ⟩ := isLossSmoothOn_iff.mp hl
  obtain ⟨_, _, _, hL_lam0, _, _, _, _⟩ := isPenaltyRegularOn_iff.mp hlam
  rw [gradient_robustSurrogate_zeta hl θ ξ ζ, gradient_robustSurrogate_zeta hl θ' ξ ζ]
  have hsplit : (gradient (fun z ↦ l θ z) ζ - (2 * lam θ) • (ζ - ξ)) -
      (gradient (fun z ↦ l θ' z) ζ - (2 * lam θ') • (ζ - ξ)) =
      (gradient (fun z ↦ l θ z) ζ - gradient (fun z ↦ l θ' z) ζ) -
        (2 * (lam θ - lam θ')) • (ζ - ξ) := by rw [mul_sub, sub_smul]; abel
  rw [hsplit, phiLipZetaTheta_apply]
  have htri := (norm_sub_le (gradient (fun z ↦ l θ z) ζ - gradient (fun z ↦ l θ' z) ζ)
    ((2 * (lam θ - lam θ')) • (ζ - ξ))).trans_eq
    (by rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two])
  have hd : ‖ζ - ξ‖ ≤ Metric.diam Ξ :=
    dist_eq_norm ζ ξ ▸ Metric.dist_le_diam_of_mem hΞ hζ hξ
  have hlam_diff := hlam.norm_sub_le hΘ hθ hθ'
  have h2 : 2 * |lam θ - lam θ'| * ‖ζ - ξ‖ ≤ (2 * Metric.diam Ξ * L_lam) * ‖θ - θ'‖ := by
    calc
      2 * |lam θ - lam θ'| * ‖ζ - ξ‖ ≤ 2 * (L_lam * ‖θ - θ'‖) * Metric.diam Ξ := by gcongr
      _ = (2 * Metric.diam Ξ * L_lam) * ‖θ - θ'‖ := by ring
  linarith [hlip_ζθ θ hθ θ' hθ' ζ hζ]

/-- Lipschitz bound of `∇_ζ φ(θ, ·, ζ)` in `ξ` with constant `phiLipZetaXi lam_max = 2 * lam_max`.
-/
theorem norm_gradient_robustSurrogate_zeta_sub_xi_le {Θ : Set E} {Ξ : Set F}
    {L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam : ℝ} {l : E → F → ℝ} {lam : E → ℝ}
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    {θ : E} (hθ : θ ∈ Θ) (ξ ξ' ζ : F) :
    ‖gradient (fun z ↦ robustSurrogate l lam sqDistCost θ ξ z) ζ -
      gradient (fun z ↦ robustSurrogate l lam sqDistCost θ ξ' z) ζ‖ ≤
      phiLipZetaXi lam_max * ‖ξ - ξ'‖ := by
  obtain ⟨_, hlam_min0, _, _, _, hbounds, _, _⟩ := isPenaltyRegularOn_iff.mp hlam
  have hlam0 : 0 ≤ lam θ := hlam_min0.trans (hbounds θ hθ).1
  have hlam_le : lam θ ≤ lam_max := (hbounds θ hθ).2
  rw [gradient_robustSurrogate_zeta hl θ ξ ζ, gradient_robustSurrogate_zeta hl θ ξ' ζ]
  have hsub : (gradient (fun z ↦ l θ z) ζ - (2 * lam θ) • (ζ - ξ)) -
      (gradient (fun z ↦ l θ z) ζ - (2 * lam θ) • (ζ - ξ')) =
      (2 * lam θ) • (ξ - ξ') := by rw [sub_sub_sub_cancel_left, ← smul_sub, sub_sub_sub_cancel_left]
  rw [hsub, norm_smul, Real.norm_of_nonneg (mul_nonneg zero_le_two hlam0), phiLipZetaXi_apply]
  gcongr

end SurrogateGradLipschitz

/-! ### Adversarial perturbation stability, Danskin calculus, and `decoupledRisk` gradients -/

section PointwiseDanskin

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **Existence and uniqueness of the adversarial perturbation**: on a nonempty compact set `Ξ`
under `IsLossSmoothOn` and `IsSurrogateConcaveOn`, for every `θ ∈ Θ` and `ξ ∈ Ξ`,
`ζ ↦ robustSurrogate l lam sqDistCost θ ξ ζ` admits a unique maximizer on `Ξ`. -/
theorem existsUnique_isMaxOn_robustSurrogate {Θ : Set E} {Ξ : Set F}
    {L_θθ L_θζ L_ζθ μ : ℝ} {l : E → F → ℝ} {lam : E → ℝ}
    (hΞne : Ξ.Nonempty) (hΞ : IsCompact Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    {θ : E} {ξ : F} (hθ : θ ∈ Θ) (hξ : ξ ∈ Ξ) :
    ∃! ζ, ζ ∈ Ξ ∧ IsMaxOn (robustSurrogate l lam sqDistCost θ ξ) Ξ ζ :=
  Optimization.existsUnique_isMaxOn_of_strongConcaveOn hΞne hΞ.isClosed
    (continuousOn_robustSurrogate_zeta hl lam θ ξ)
    (hconc.strongConcaveOn hθ hξ)
    hconc.pos

/-- **Joint continuity of `advPerturbation` at `(θ₀, ξ₀)`**: for every `θ₀ ∈ Θ` (including boundary
points of `Θ`) and `ξ₀ ∈ Ξ`, `(x, y) ↦ advPerturbation l lam sqDistCost Ξ x y` is continuous at
`(θ₀, ξ₀)` in the ambient product topology on `E × F`. -/
theorem continuousAt_advPerturbation_prod {Θ : Set E} {Ξ : Set F}
    {L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam μ : ℝ} {l : E → F → ℝ} {lam : E → ℝ}
    (hΞne : Ξ.Nonempty) (hΞ : IsCompact Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    {θ₀ : E} {ξ₀ : F} (hθ₀ : θ₀ ∈ Θ) (hξ₀ : ξ₀ ∈ Ξ) :
    ContinuousAt (fun p : E × F ↦ advPerturbation l lam sqDistCost Ξ p.1 p.2) (θ₀, ξ₀) := by
  by_contra hnot
  rw [Metric.continuousAt_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hεpos, hfreq⟩ := hnot
  choose p hp_dist hp_ge using fun n : ℕ ↦ hfreq (1 / ((n : ℝ) + 1)) (by positivity)
  have hp_tend : Tendsto p atTop (𝓝 (θ₀, ξ₀)) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn ↦ (hp_dist n).trans_le ?_⟩
    exact (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le
  set u : ℕ → F := fun n ↦ advPerturbation l lam sqDistCost Ξ (p n).1 (p n).2
  have hu_spec : ∀ n,
      u n ∈ Ξ ∧ IsMaxOn (robustSurrogate l lam sqDistCost (p n).1 (p n).2) Ξ (u n) :=
    fun n ↦ by
      have h := advPerturbation_mem_and_isMaxOn hΞne hΞ
        (continuousOn_robustSurrogate_zeta hl lam (p n).1 (p n).2)
      exact ⟨h.1, h.2.1⟩
  obtain ⟨u_bar, hu_bar_mem, φ, hφ_mono, hu_sub⟩ := hΞ.tendsto_subseq fun n ↦ (hu_spec n).1
  have hφ_cont : Continuous (fun q : (E × F) × F ↦
      robustSurrogate l lam sqDistCost q.1.1 q.1.2 q.2) := by
    have hl_c : Continuous (fun q : (E × F) × F ↦ l q.1.1 q.2) :=
      hl.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have hlam_c : Continuous (fun q : (E × F) × F ↦ lam q.1.1) :=
      (isPenaltyRegularOn_iff.mp hlam).1.continuous.comp (continuous_fst.comp continuous_fst)
    have hc_c : Continuous (fun q : (E × F) × F ↦ sqDistCost q.1.2 q.2) :=
      continuous_sqDistCost.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    have hfun : (fun q : (E × F) × F ↦ robustSurrogate l lam sqDistCost q.1.1 q.1.2 q.2) =
        ((fun q ↦ l q.1.1 q.2) - (fun q ↦ lam q.1.1) * fun q ↦ sqDistCost q.1.2 q.2) :=
      funext fun q ↦ by simp only [Pi.sub_apply, Pi.mul_apply, robustSurrogate_apply]
    rw [hfun]; exact hl_c.sub (hlam_c.mul hc_c)
  have hp_sub : Tendsto (p ∘ φ) atTop (𝓝 (θ₀, ξ₀)) := hp_tend.comp hφ_mono.tendsto_atTop
  have hbar_max : IsMaxOn (robustSurrogate l lam sqDistCost θ₀ ξ₀) Ξ u_bar := by
    refine isMaxOn_iff.mpr fun v hv ↦ ?_
    have hlhs : Tendsto (fun k ↦ robustSurrogate l lam sqDistCost (p (φ k)).1 (p (φ k)).2 v)
        atTop (𝓝 (robustSurrogate l lam sqDistCost θ₀ ξ₀ v)) :=
      hφ_cont.continuousAt.tendsto.comp (hp_sub.prodMk_nhds tendsto_const_nhds)
    have hrhs : Tendsto (fun k ↦
        robustSurrogate l lam sqDistCost (p (φ k)).1 (p (φ k)).2 (u (φ k)))
        atTop (𝓝 (robustSurrogate l lam sqDistCost θ₀ ξ₀ u_bar)) :=
      hφ_cont.continuousAt.tendsto.comp (hp_sub.prodMk_nhds hu_sub)
    exact le_of_tendsto_of_tendsto hlhs hrhs
      (Eventually.of_forall fun k ↦ isMaxOn_iff.mp (hu_spec (φ k)).2 v hv)
  have huniq := existsUnique_isMaxOn_robustSurrogate hΞne hΞ hl hconc hθ₀ hξ₀
  have hubar_eq : u_bar = advPerturbation l lam sqDistCost Ξ θ₀ ξ₀ :=
    (eq_advPerturbation_of_unique huniq).mpr ⟨hu_bar_mem, hbar_max⟩
  rw [hubar_eq] at hu_sub
  have hdist_zero : Tendsto (fun k ↦ dist (u (φ k)) (advPerturbation l lam sqDistCost Ξ θ₀ ξ₀))
      atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.mp hu_sub
  have hle_zero : ε ≤ 0 := ge_of_tendsto hdist_zero (Eventually.of_forall fun k ↦ hp_ge (φ k))
  linarith

/-- **Continuity of `advPerturbation` in `θ` at any `θ₀ ∈ Θ`** for `ξ ∈ Ξ` (including boundary
points of `Θ`). -/
theorem continuousAt_advPerturbation_theta {Θ : Set E} {Ξ : Set F}
    {L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam μ : ℝ} {l : E → F → ℝ} {lam : E → ℝ}
    (hΞne : Ξ.Nonempty) (hΞ : IsCompact Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    {θ₀ : E} {ξ : F} (hθ₀ : θ₀ ∈ Θ) (hξ : ξ ∈ Ξ) :
    ContinuousAt (fun x ↦ advPerturbation l lam sqDistCost Ξ x ξ) θ₀ :=
  ContinuousAt.comp (g := fun p : E × F ↦ advPerturbation l lam sqDistCost Ξ p.1 p.2)
    (f := fun x : E ↦ (x, ξ))
    (continuousAt_advPerturbation_prod hΞne hΞ hl hconc hlam hθ₀ hξ)
    (continuousAt_id.prodMk continuousAt_const)

/-- **Danskin envelope gradient of `worstCaseSurrogate` in `θ`**: for every `θ₀ ∈ Θ` and `ξ ∈ Ξ`,
`x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ` has gradient
`gradient (fun x ↦ robustSurrogate l lam sqDistCost x ξ (advPerturbation ... θ₀ ξ)) θ₀` at `θ₀`.
-/
theorem hasGradientAt_worstCaseSurrogate_theta {Θ : Set E} {Ξ : Set F}
    {L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam μ : ℝ} {l : E → F → ℝ} {lam : E → ℝ}
    (hΞne : Ξ.Nonempty) (hΞ : IsCompact Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    {θ₀ : E} {ξ : F} (hθ₀ : θ₀ ∈ Θ) (hξ : ξ ∈ Ξ) :
    HasGradientAt (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ)
      (gradient (fun x ↦
        robustSurrogate l lam sqDistCost x ξ (advPerturbation l lam sqDistCost Ξ θ₀ ξ)) θ₀) θ₀ := by
  have hdanskin := Optimization.hasGradientAt_sSup_of_isMaxOn
    (C := Ξ) (φ := fun x ζ ↦ robustSurrogate l lam sqDistCost x ξ ζ)
    (gx := fun x ζ ↦ gradient (fun w ↦ robustSurrogate l lam sqDistCost w ξ ζ) x)
    (u := fun x ↦ advPerturbation l lam sqDistCost Ξ x ξ) (x₀ := θ₀)
    (Eventually.of_forall fun x ↦ by
      have h := advPerturbation_mem_and_isMaxOn hΞne hΞ
        (continuousOn_robustSurrogate_zeta hl lam x ξ)
      exact ⟨h.1, h.2.1⟩)
    (continuousAt_advPerturbation_theta hΞne hΞ hl hconc hlam hθ₀ hξ)
    (Eventually.of_forall fun p ↦ by
      rw [gradient_robustSurrogate_theta hl hlam p.1 ξ p.2]
      exact hasGradientAt_robustSurrogate_theta hl hlam p.1 ξ p.2)
    (continuous_gradient_robustSurrogate_theta hl hlam ξ).continuousAt
  have hfun : (fun x ↦ sSup ((fun ζ ↦ robustSurrogate l lam sqDistCost x ξ ζ) '' Ξ)) =
      fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ :=
    funext fun x ↦ (worstCaseSurrogate_def l lam sqDistCost Ξ x ξ).symm
  rwa [hfun] at hdanskin

/-- Formula for `gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ) θ₀` at `θ₀ ∈ Θ`
and `ξ ∈ Ξ`. -/
theorem gradient_worstCaseSurrogate_theta {Θ : Set E} {Ξ : Set F}
    {L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam μ : ℝ} {l : E → F → ℝ} {lam : E → ℝ}
    (hΞne : Ξ.Nonempty) (hΞ : IsCompact Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    {θ₀ : E} {ξ : F} (hθ₀ : θ₀ ∈ Θ) (hξ : ξ ∈ Ξ) :
    gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ) θ₀ =
      gradient (fun x ↦
        robustSurrogate l lam sqDistCost x ξ (advPerturbation l lam sqDistCost Ξ θ₀ ξ)) θ₀ :=
  (hasGradientAt_worstCaseSurrogate_theta hΞne hΞ hl hconc hlam hθ₀ hξ).gradient

/-- **Lipschitz stability of `advPerturbation` in `θ`**: for `θ, θ' ∈ Θ` and `ξ ∈ Ξ`,
`‖advPerturbation ... θ ξ - advPerturbation ... θ' ξ‖ ≤
  phiLipZetaTheta L_ζθ L_lam (Metric.diam Ξ) / μ * ‖θ - θ'‖`. -/
theorem norm_advPerturbation_sub_theta_le {Θ : Set E} {Ξ : Set F}
    {L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam μ : ℝ} {l : E → F → ℝ} {lam : E → ℝ}
    (hΘ : Convex ℝ Θ) (hΞne : Ξ.Nonempty) (hΞ : IsCompact Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    {θ θ' : E} {ξ : F} (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ) (hξ : ξ ∈ Ξ) :
    ‖advPerturbation l lam sqDistCost Ξ θ ξ - advPerturbation l lam sqDistCost Ξ θ' ξ‖ ≤
      phiLipZetaTheta L_ζθ L_lam (Metric.diam Ξ) / μ * ‖θ - θ'‖ := by
  have hμ : 0 < μ := hconc.pos
  obtain ⟨hu₁, hmax₁, _⟩ := advPerturbation_mem_and_isMaxOn hΞne hΞ
    (continuousOn_robustSurrogate_zeta hl lam θ ξ)
  obtain ⟨hu₂, hmax₂, _⟩ := advPerturbation_mem_and_isMaxOn hΞne hΞ
    (continuousOn_robustSurrogate_zeta hl lam θ' ξ)
  have hfd : ∀ (x : E) (z : F), HasFDerivAt (robustSurrogate l lam sqDistCost x ξ)
      (innerSL ℝ (gradient (fun w ↦ robustSurrogate l lam sqDistCost x ξ w) z)) z := fun x z ↦
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
      ((hasGradientAt_robustSurrogate_zeta hl x ξ z).gradient ▸
        hasGradientAt_robustSurrogate_zeta hl x ξ z)
  have hstab := Optimization.norm_sub_le_of_isMaxOn_strongConcaveOn hμ
    (hconc.strongConcaveOn hθ hξ)
    hu₁ hu₂ hmax₁ hmax₂ (hfd θ _) (hfd θ _) (hfd θ' _)
  have hgrad := norm_gradient_robustSurrogate_zeta_sub_theta_le hΘ hΞ.isBounded hl hlam
    hθ hθ' hξ hu₂
  exact hstab.trans ((div_le_div_of_nonneg_right hgrad hμ.le).trans_eq (mul_div_right_comm _ _ _))

/-- **Gradient smoothness of `worstCaseSurrogate` in `θ`**: for `θ, θ' ∈ Θ` and `ξ ∈ Ξ`,
`‖∇_θ f(θ, ξ) - ∇_θ f(θ', ξ)‖ ≤
  surrogateLipThetaTheta L_θθ H_lam L_θζ L_ζθ L_lam (Metric.diam Ξ) μ * ‖θ - θ'‖`. -/
theorem norm_gradient_worstCaseSurrogate_sub_theta_le {Θ : Set E} {Ξ : Set F}
    {L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam μ : ℝ} {l : E → F → ℝ} {lam : E → ℝ}
    (hΘ : Convex ℝ Θ) (hΞne : Ξ.Nonempty) (hΞ : IsCompact Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    {θ θ' : E} {ξ : F} (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ) (hξ : ξ ∈ Ξ) :
    ‖gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ) θ -
      gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ) θ'‖ ≤
      surrogateLipThetaTheta L_θθ H_lam L_θζ L_ζθ L_lam (Metric.diam Ξ) μ * ‖θ - θ'‖ := by
  obtain ⟨_, _, hL_θζ0, _, _, _, _⟩ := isLossSmoothOn_iff.mp hl
  obtain ⟨_, _, _, hL_lam0, _, _, _, _⟩ := isPenaltyRegularOn_iff.mp hlam
  rw [gradient_worstCaseSurrogate_theta hΞne hΞ hl hconc hlam hθ hξ,
    gradient_worstCaseSurrogate_theta hΞne hΞ hl hconc hlam hθ' hξ]
  set u := advPerturbation l lam sqDistCost Ξ θ ξ
  set u' := advPerturbation l lam sqDistCost Ξ θ' ξ
  have hu :=
    (advPerturbation_mem_and_isMaxOn hΞne hΞ (continuousOn_robustSurrogate_zeta hl lam θ ξ)).1
  have hu' :=
    (advPerturbation_mem_and_isMaxOn hΞne hΞ (continuousOn_robustSurrogate_zeta hl lam θ' ξ)).1
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (gradient (fun x ↦ robustSurrogate l lam sqDistCost x ξ u) θ)
    (gradient (fun x ↦ robustSurrogate l lam sqDistCost x ξ u) θ')
    (gradient (fun x ↦ robustSurrogate l lam sqDistCost x ξ u') θ')
  have h1 := norm_gradient_robustSurrogate_theta_sub_theta_le hΞ.isBounded hl hlam hθ hθ' hξ hu
  have h2 := norm_gradient_robustSurrogate_theta_sub_zeta_le hΞ.isBounded hl hlam hθ' hξ hu hu'
  have hadv := norm_advPerturbation_sub_theta_le hΘ hΞne hΞ hl hconc hlam hθ hθ' hξ
  have hphi_nn : 0 ≤ phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ) := by
    rw [phiLipThetaZeta_apply]; have := Metric.diam_nonneg (s := Ξ); positivity
  have h2' := h2.trans (mul_le_mul_of_nonneg_left hadv hphi_nn)
  have hconst : phiLipThetaTheta L_θθ H_lam (Metric.diam Ξ) * ‖θ - θ'‖ +
      phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ) *
        (phiLipZetaTheta L_ζθ L_lam (Metric.diam Ξ) / μ * ‖θ - θ'‖) =
      surrogateLipThetaTheta L_θθ H_lam L_θζ L_ζθ L_lam (Metric.diam Ξ) μ * ‖θ - θ'‖ := by
    simp only [phiLipThetaTheta_apply, phiLipThetaZeta_apply, phiLipZetaTheta_apply,
      surrogateLipThetaTheta_apply]; ring
  linarith

/-- **Lipschitz stability of `advPerturbation` in `ξ`**: for `θ ∈ Θ` and `ξ, ξ' ∈ Ξ`,
`‖advPerturbation ... θ ξ - advPerturbation ... θ ξ'‖ ≤
  phiLipZetaXi lam_max / μ * ‖ξ - ξ'‖`. -/
theorem norm_advPerturbation_sub_xi_le {Θ : Set E} {Ξ : Set F}
    {L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam μ : ℝ} {l : E → F → ℝ} {lam : E → ℝ}
    (hΞne : Ξ.Nonempty) (hΞ : IsCompact Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    {θ : E} {ξ ξ' : F} (hθ : θ ∈ Θ) (hξ : ξ ∈ Ξ) (hξ' : ξ' ∈ Ξ) :
    ‖advPerturbation l lam sqDistCost Ξ θ ξ - advPerturbation l lam sqDistCost Ξ θ ξ'‖ ≤
      phiLipZetaXi lam_max / μ * ‖ξ - ξ'‖ := by
  have hμ : 0 < μ := hconc.pos
  obtain ⟨_, hlam_min0, _, _, _, hbounds, _, _⟩ := isPenaltyRegularOn_iff.mp hlam
  have hlam0 : 0 ≤ lam θ := hlam_min0.trans (hbounds θ hθ).1
  have hlam_le : lam θ ≤ lam_max := (hbounds θ hθ).2
  have hlam_max0 : 0 ≤ lam_max := hlam0.trans hlam_le
  set u₁ := advPerturbation l lam sqDistCost Ξ θ ξ
  set u₂ := advPerturbation l lam sqDistCost Ξ θ ξ'
  obtain ⟨hu₁, hmax₁, _⟩ := advPerturbation_mem_and_isMaxOn hΞne hΞ
    (continuousOn_robustSurrogate_zeta hl lam θ ξ)
  obtain ⟨hu₂, hmax₂, _⟩ := advPerturbation_mem_and_isMaxOn hΞne hΞ
    (continuousOn_robustSurrogate_zeta hl lam θ ξ')
  by_cases heq : u₁ = u₂
  · rw [heq, sub_self, norm_zero, phiLipZetaXi_apply]
    positivity
  · have hu_pos : 0 < ‖u₁ - u₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
    have h1 := Optimization.half_mul_norm_sub_sq_le_sub_of_isMaxOn_strongConcaveOn
      (hconc.strongConcaveOn hθ hξ) hmax₁ hu₁ hu₂
    have h2 := Optimization.half_mul_norm_sub_sq_le_sub_of_isMaxOn_strongConcaveOn
      (hconc.strongConcaveOn hθ hξ') hmax₂ hu₂ hu₁
    rw [norm_sub_rev u₂ u₁] at h1
    have hdiff : (robustSurrogate l lam sqDistCost θ ξ u₁ -
          robustSurrogate l lam sqDistCost θ ξ u₂) +
        (robustSurrogate l lam sqDistCost θ ξ' u₂ -
          robustSurrogate l lam sqDistCost θ ξ' u₁) =
        2 * lam θ * ⟪ξ - ξ', u₁ - u₂⟫_ℝ := by
      simp only [robustSurrogate_apply, sqDistCost_apply, norm_sub_sq_real,
        inner_sub_left, inner_sub_right]
      ring
    have hcs : 2 * lam θ * ⟪ξ - ξ', u₁ - u₂⟫_ℝ ≤ 2 * lam_max * ‖ξ - ξ'‖ * ‖u₁ - u₂‖ := by
      calc
        2 * lam θ * ⟪ξ - ξ', u₁ - u₂⟫_ℝ
            ≤ 2 * lam θ * (‖ξ - ξ'‖ * ‖u₁ - u₂‖) := by
          gcongr; exact real_inner_le_norm _ _
        _ ≤ 2 * lam_max * (‖ξ - ξ'‖ * ‖u₁ - u₂‖) := by gcongr
        _ = 2 * lam_max * ‖ξ - ξ'‖ * ‖u₁ - u₂‖ := by ring
    have hsq : μ * ‖u₁ - u₂‖ ^ 2 ≤ 2 * lam_max * ‖ξ - ξ'‖ * ‖u₁ - u₂‖ := by linarith
    have hmul : μ * ‖u₁ - u₂‖ ≤ 2 * lam_max * ‖ξ - ξ'‖ := by
      refine le_of_mul_le_mul_right ?_ hu_pos
      calc
        (μ * ‖u₁ - u₂‖) * ‖u₁ - u₂‖ = μ * ‖u₁ - u₂‖ ^ 2 := by ring
        _ ≤ 2 * lam_max * ‖ξ - ξ'‖ * ‖u₁ - u₂‖ := hsq
    rw [phiLipZetaXi_apply]
    exact ((le_div_iff₀' hμ).mpr hmul).trans_eq (mul_div_right_comm _ _ _)

/-- **Lipschitz regularity of `∇_θ worstCaseSurrogate` in `ξ`**: for `θ ∈ Θ` and `ξ, ξ' ∈ Ξ`,
`‖∇_θ f(θ, ξ) - ∇_θ f(θ, ξ')‖ ≤
  surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ * ‖ξ - ξ'‖`. -/
theorem norm_gradient_worstCaseSurrogate_sub_xi_le {Θ : Set E} {Ξ : Set F}
    {L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam μ : ℝ} {l : E → F → ℝ} {lam : E → ℝ}
    (hΞne : Ξ.Nonempty) (hΞ : IsCompact Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    {θ : E} {ξ ξ' : F} (hθ : θ ∈ Θ) (hξ : ξ ∈ Ξ) (hξ' : ξ' ∈ Ξ) :
    ‖gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ) θ -
      gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ') θ‖ ≤
      surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ * ‖ξ - ξ'‖ := by
  obtain ⟨_, _, hL_θζ0, _, _, _, _⟩ := isLossSmoothOn_iff.mp hl
  obtain ⟨_, _, _, hL_lam0, _, _, _, _⟩ := isPenaltyRegularOn_iff.mp hlam
  rw [gradient_worstCaseSurrogate_theta hΞne hΞ hl hconc hlam hθ hξ,
    gradient_worstCaseSurrogate_theta hΞne hΞ hl hconc hlam hθ hξ']
  set u := advPerturbation l lam sqDistCost Ξ θ ξ
  set u' := advPerturbation l lam sqDistCost Ξ θ ξ'
  have hu :=
    (advPerturbation_mem_and_isMaxOn hΞne hΞ (continuousOn_robustSurrogate_zeta hl lam θ ξ)).1
  have hu' :=
    (advPerturbation_mem_and_isMaxOn hΞne hΞ (continuousOn_robustSurrogate_zeta hl lam θ ξ')).1
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (gradient (fun x ↦ robustSurrogate l lam sqDistCost x ξ u) θ)
    (gradient (fun x ↦ robustSurrogate l lam sqDistCost x ξ u') θ)
    (gradient (fun x ↦ robustSurrogate l lam sqDistCost x ξ' u') θ)
  have h1 := norm_gradient_robustSurrogate_theta_sub_zeta_le hΞ.isBounded hl hlam hθ hξ hu hu'
  have h2 := norm_gradient_robustSurrogate_theta_sub_xi_le hΞ.isBounded hl hlam hθ hξ hξ' hu'
  have hadv := norm_advPerturbation_sub_xi_le hΞne hΞ hl hconc hlam hθ hξ hξ'
  have hphi_nn : 0 ≤ phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ) := by
    rw [phiLipThetaZeta_apply]; have := Metric.diam_nonneg (s := Ξ); positivity
  have h1' := h1.trans (mul_le_mul_of_nonneg_left hadv hphi_nn)
  have hconst : phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ) *
        (phiLipZetaXi lam_max / μ * ‖ξ - ξ'‖) +
      phiLipThetaXi L_lam (Metric.diam Ξ) * ‖ξ - ξ'‖ =
      surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ * ‖ξ - ξ'‖ := by
    simp only [phiLipThetaZeta_apply, phiLipZetaXi_apply, phiLipThetaXi_apply,
      surrogateLipThetaXi_apply]; ring
  linarith

/-- Continuity of `ξ ↦ gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ) θ` on `Ξ` for
`θ ∈ Θ`. -/
theorem continuousOn_gradient_worstCaseSurrogate_xi {Θ : Set E} {Ξ : Set F}
    {L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam μ : ℝ} {l : E → F → ℝ} {lam : E → ℝ}
    (hΞne : Ξ.Nonempty) (hΞ : IsCompact Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    {θ : E} (hθ : θ ∈ Θ) :
    ContinuousOn (fun ξ ↦ gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ) θ) Ξ := by
  obtain ⟨_, _, hL_θζ0, _, _, _, _⟩ := isLossSmoothOn_iff.mp hl
  obtain ⟨_, hlam_min0, hlam_minmax, hL_lam0, _, _, _, _⟩ := isPenaltyRegularOn_iff.mp hlam
  set K : ℝ := surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ
  have hK : 0 ≤ K := by
    simp only [K, surrogateLipThetaXi_apply]
    have := hlam_min0.trans hlam_minmax
    have := Metric.diam_nonneg (s := Ξ)
    have := hconc.pos
    positivity
  refine (lipschitzOnWith_iff_norm_sub_le (C := Real.toNNReal K)).mpr (fun ξ hξ ξ' hξ' ↦ ?_)
    |>.continuousOn
  rw [Real.coe_toNNReal K hK]
  exact norm_gradient_worstCaseSurrogate_sub_xi_le hΞne hΞ hl hconc hlam hθ hξ hξ'

end PointwiseDanskin

section DecoupledRiskGradient

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [OpensMeasurableSpace F]

/-- Bochner integrability of `ξ ↦ gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ) θ`
against any `ν ∈ supportedProbMeasures Ξ` for `θ ∈ Θ`. -/
theorem integrable_gradient_worstCaseSurrogate_xi {Θ : Set E} {Ξ : Set F}
    {L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam μ : ℝ} {l : E → F → ℝ} {lam : E → ℝ}
    {ν : Measure F}
    (hΞ : IsCompact Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    {θ : E} (hθ : θ ∈ Θ) (hν : ν ∈ supportedProbMeasures Ξ) :
    Integrable (fun ξ ↦ gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ) θ) ν :=
  integrable_of_continuousOn_of_mem_supportedProbMeasures hΞ
    (continuousOn_gradient_worstCaseSurrogate_xi (nonempty_of_mem_supportedProbMeasures hν) hΞ
      hl hconc hlam hθ) hν

/-- **Differentiation under the expectation for `decoupledRisk`**: for any `θ₀ : E` with
`P_hat θ₀ ∈ supportedProbMeasures Ξ` and any `θ ∈ Θ` (including boundary points of `Θ`),
`x ↦ decoupledRisk l lam sqDistCost Ξ P_hat θ₀ x` has gradient
`∫ ξ, gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ) θ ∂(P_hat θ₀)` at `θ`. -/
theorem hasGradientAt_decoupledRisk_snd {Θ : Set E} {Ξ : Set F}
    {L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam μ : ℝ} {l : E → F → ℝ} {lam : E → ℝ}
    {P_hat : E → Measure F} {θ₀ θ : E}
    (hΞ : IsCompact Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hP : P_hat θ₀ ∈ supportedProbMeasures Ξ) (hθ : θ ∈ Θ) :
    HasGradientAt (fun x ↦ decoupledRisk l lam sqDistCost Ξ P_hat θ₀ x)
      (∫ ξ, gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ) θ ∂(P_hat θ₀)) θ := by
  have hΞne : Ξ.Nonempty := nonempty_of_mem_supportedProbMeasures hP
  have hprob : IsProbabilityMeasure (P_hat θ₀) :=
    isProbabilityMeasure_of_mem_supportedProbMeasures hP
  rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL, hasFDerivAt_iff_isLittleO,
    Asymptotics.isLittleO_iff]
  intro ε hε
  let g : E → F → F → E := fun z ξ ζ ↦
    gradient (fun w ↦ robustSurrogate l lam sqDistCost w ξ ζ) z
  let u : E → F → F := fun w ξ ↦ advPerturbation l lam sqDistCost Ξ w ξ
  let Q : (E × E) × F → E := fun q ↦ g q.1.1 q.2 (u q.1.2 q.2) - g θ q.2 (u θ q.2)
  have hg_cont : Continuous (fun r : E × F × F ↦ g r.1 r.2.1 r.2.2) := by
    have heq : (fun r : E × F × F ↦ g r.1 r.2.1 r.2.2) =
        fun r : E × F × F ↦ gradient (fun w ↦ l w r.2.2) r.1 -
          sqDistCost r.2.1 r.2.2 • gradient lam r.1 :=
      funext fun r ↦ gradient_robustSurrogate_theta hl hlam r.1 r.2.1 r.2.2
    rw [heq]
    have hl_g : Continuous (fun r : E × F × F ↦ gradient (fun w ↦ l w r.2.2) r.1) :=
      hl.continuous_gradient_fst.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    have hc_g : Continuous (fun r : E × F × F ↦ sqDistCost r.2.1 r.2.2) :=
      continuous_sqDistCost.comp continuous_snd
    exact hl_g.sub (hc_g.smul (hlam.continuous_gradient.comp continuous_fst))
  have hQ_cont : ∀ ξ ∈ Ξ, ContinuousAt Q ((θ, θ), ξ) := by
    intro ξ hξ
    have hu_w : ContinuousAt (fun q : (E × E) × F ↦ u q.1.2 q.2) ((θ, θ), ξ) :=
      ContinuousAt.comp (g := fun p : E × F ↦ u p.1 p.2)
        (f := fun q : (E × E) × F ↦ (q.1.2, q.2))
        (continuousAt_advPerturbation_prod hΞne hΞ hl hconc hlam hθ hξ)
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousAt
    have hu_θ : ContinuousAt (fun q : (E × E) × F ↦ u θ q.2) ((θ, θ), ξ) :=
      ContinuousAt.comp (g := fun p : E × F ↦ u p.1 p.2)
        (f := fun q : (E × E) × F ↦ (θ, q.2))
        (continuousAt_advPerturbation_prod hΞne hΞ hl hconc hlam hθ hξ)
        (continuous_const.prodMk continuous_snd).continuousAt
    have h1 : ContinuousAt (fun q : (E × E) × F ↦ g q.1.1 q.2 (u q.1.2 q.2)) ((θ, θ), ξ) :=
      ContinuousAt.comp (g := fun r : E × F × F ↦ g r.1 r.2.1 r.2.2)
        (f := fun q : (E × E) × F ↦ (q.1.1, q.2, u q.1.2 q.2))
        hg_cont.continuousAt
        ((continuous_fst.comp continuous_fst).continuousAt.prodMk
          (continuous_snd.continuousAt.prodMk hu_w))
    have h2 : ContinuousAt (fun q : (E × E) × F ↦ g θ q.2 (u θ q.2)) ((θ, θ), ξ) :=
      ContinuousAt.comp (g := fun r : E × F × F ↦ g r.1 r.2.1 r.2.2)
        (f := fun q : (E × E) × F ↦ (θ, q.2, u θ q.2))
        hg_cont.continuousAt
        (continuousAt_const.prodMk (continuous_snd.continuousAt.prodMk hu_θ))
    exact h1.sub h2
  have hδ_exists : ∃ δ > 0, ∀ z ∈ Metric.ball θ δ, ∀ w ∈ Metric.ball θ δ, ∀ ξ ∈ Ξ,
      ‖Q ((z, w), ξ)‖ ≤ ε := by
    by_contra hno; push Not at hno
    choose z hz w hw ξ hξ hgt using fun n : ℕ ↦ hno (1 / ((n : ℝ) + 1)) (by positivity)
    have hball_tend : ∀ s : ℕ → E, (∀ n : ℕ, s n ∈ Metric.ball θ (1 / ((n : ℝ) + 1))) →
        Tendsto s atTop (𝓝 θ) := fun s hs ↦ by
      rw [Metric.tendsto_atTop]; intro r hr
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
      refine ⟨N, fun n hn ↦ (Metric.mem_ball.mp (hs n)).trans_le ?_⟩
      exact (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le
    obtain ⟨ξ_bar, hξ_bar, φ, hφ_mono, hξ_sub⟩ := hΞ.tendsto_subseq hξ
    have hq_sub : Tendsto (fun k ↦ ((z (φ k), w (φ k)), ξ (φ k))) atTop (𝓝 ((θ, θ), ξ_bar)) :=
      (((hball_tend z hz).comp hφ_mono.tendsto_atTop).prodMk_nhds
        ((hball_tend w hw).comp hφ_mono.tendsto_atTop)).prodMk_nhds hξ_sub
    have hQ_tend : Tendsto (fun k ↦ ‖Q ((z (φ k), w (φ k)), ξ (φ k))‖) atTop (𝓝 0) := by
      simpa [Q] using ((hQ_cont ξ_bar hξ_bar).tendsto.comp hq_sub).norm
    linarith [ge_of_tendsto hQ_tend (Eventually.of_forall fun k ↦ (hgt (φ k)).le)]
  obtain ⟨δ, hδpos, hδ⟩ := hδ_exists
  filter_upwards [Metric.ball_mem_nhds θ hδpos] with x hx
  have hθ_ball : θ ∈ Metric.ball θ δ := Metric.mem_ball_self hδpos
  have hpt : ∀ ξ ∈ Ξ,
      |worstCaseSurrogate l lam sqDistCost Ξ x ξ -
        worstCaseSurrogate l lam sqDistCost Ξ θ ξ -
        ⟪gradient (fun w ↦ worstCaseSurrogate l lam sqDistCost Ξ w ξ) θ, x - θ⟫_ℝ| ≤
        ε * ‖x - θ‖ := by
    intro ξ hξ
    rw [gradient_worstCaseSurrogate_theta hΞne hΞ hl hconc hlam hθ hξ]
    change |worstCaseSurrogate l lam sqDistCost Ξ x ξ -
      worstCaseSurrogate l lam sqDistCost Ξ θ ξ - ⟪g θ ξ (u θ ξ), x - θ⟫_ℝ| ≤ ε * ‖x - θ‖
    obtain ⟨hux_mem, hux_max, heq_x⟩ := advPerturbation_mem_and_isMaxOn hΞne hΞ
      (continuousOn_robustSurrogate_zeta hl lam x ξ)
    obtain ⟨huθ_mem, huθ_max, heq_θ⟩ := advPerturbation_mem_and_isMaxOn hΞne hΞ
      (continuousOn_robustSurrogate_zeta hl lam θ ξ)
    have hmvt : ∀ w ∈ Metric.ball θ δ,
        |robustSurrogate l lam sqDistCost x ξ (u w ξ) -
          robustSurrogate l lam sqDistCost θ ξ (u w ξ) -
          ⟪g θ ξ (u θ ξ), x - θ⟫_ℝ| ≤ ε * ‖x - θ‖ := by
      intro w hw
      let ψ : E → ℝ := fun z ↦
        robustSurrogate l lam sqDistCost z ξ (u w ξ) - innerSL ℝ (g θ ξ (u θ ξ)) z
      have hψ_deriv : ∀ z ∈ Metric.ball θ δ,
          HasFDerivWithinAt ψ (innerSL ℝ (g z ξ (u w ξ) - g θ ξ (u θ ξ)))
            (Metric.ball θ δ) z := by
        intro z _
        have hg1 : HasGradientAt (fun y ↦ robustSurrogate l lam sqDistCost y ξ (u w ξ))
            (g z ξ (u w ξ)) z := by
          dsimp only [g]
          rw [gradient_robustSurrogate_theta hl hlam z ξ (u w ξ)]
          exact hasGradientAt_robustSurrogate_theta hl hlam z ξ (u w ξ)
        have hd1 := Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp hg1
        have hd2 := (innerSL ℝ (g θ ξ (u θ ξ))).hasFDerivAt (x := z)
        have hd := hd1.sub hd2
        have hlin : innerSL ℝ (g z ξ (u w ξ)) - innerSL ℝ (g θ ξ (u θ ξ)) =
            innerSL ℝ (g z ξ (u w ξ) - g θ ξ (u θ ξ)) := by
          ext v; simp only [sub_apply, innerSL_apply_apply, inner_sub_left]
        rw [hlin] at hd
        exact hd.hasFDerivWithinAt
      have hψ_bound : ∀ z ∈ Metric.ball θ δ,
          ‖innerSL ℝ (g z ξ (u w ξ) - g θ ξ (u θ ξ))‖ ≤ ε := fun z hz ↦ by
        rw [innerSL_apply_norm]; exact hδ z hz w hw ξ hξ
      have hseg := (convex_ball θ δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
        hψ_deriv hψ_bound hθ_ball hx
      have hdiff : ψ x - ψ θ =
          robustSurrogate l lam sqDistCost x ξ (u w ξ) -
            robustSurrogate l lam sqDistCost θ ξ (u w ξ) -
            ⟪g θ ξ (u θ ξ), x - θ⟫_ℝ := by
        simp only [ψ, innerSL_apply_apply]; rw [inner_sub_right]; ring
      rwa [hdiff, Real.norm_eq_abs] at hseg
    have hup_mvt := (abs_le.mp (hmvt x hx)).2
    have hlo_mvt := (abs_le.mp (hmvt θ hθ_ball)).1
    have hmax_θ : robustSurrogate l lam sqDistCost θ ξ (u x ξ) ≤
        worstCaseSurrogate l lam sqDistCost Ξ θ ξ := heq_θ ▸ isMaxOn_iff.mp huθ_max _ hux_mem
    have hmax_x : robustSurrogate l lam sqDistCost x ξ (u θ ξ) ≤
        worstCaseSurrogate l lam sqDistCost Ξ x ξ := heq_x ▸ isMaxOn_iff.mp hux_max _ huθ_mem
    dsimp only [u] at hup_mvt hlo_mvt hmax_θ hmax_x
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hint_fx := integrable_worstCaseSurrogate_xi hΞ hl hP lam x
  have hint_fθ := integrable_worstCaseSurrogate_xi hΞ hl hP lam θ
  have hint_diff : Integrable (fun ξ ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ -
      worstCaseSurrogate l lam sqDistCost Ξ θ ξ) (P_hat θ₀) := hint_fx.sub hint_fθ
  have hint_g := integrable_gradient_worstCaseSurrogate_xi hΞ hl hconc hlam hθ hP
  let L_step : E →L[ℝ] ℝ := (innerSL ℝ).flip (x - θ)
  have hint_inner : Integrable
      (fun ξ ↦ ⟪gradient (fun w ↦ worstCaseSurrogate l lam sqDistCost Ξ w ξ) θ, x - θ⟫_ℝ)
      (P_hat θ₀) := L_step.integrable_comp hint_g
  have hcomm_inner : ∫ ξ,
      ⟪gradient (fun w ↦ worstCaseSurrogate l lam sqDistCost Ξ w ξ) θ, x - θ⟫_ℝ ∂(P_hat θ₀) =
      ⟪∫ ξ, gradient (fun w ↦ worstCaseSurrogate l lam sqDistCost Ξ w ξ) θ ∂(P_hat θ₀),
        x - θ⟫_ℝ := L_step.integral_comp_comm hint_g
  rw [decoupledRisk_apply, decoupledRisk_apply, innerSL_apply_apply, ← hcomm_inner,
    ← integral_sub hint_fx hint_fθ, ← integral_sub hint_diff hint_inner]
  calc
    ‖∫ ξ, (worstCaseSurrogate l lam sqDistCost Ξ x ξ -
        worstCaseSurrogate l lam sqDistCost Ξ θ ξ -
        ⟪gradient (fun w ↦ worstCaseSurrogate l lam sqDistCost Ξ w ξ) θ, x - θ⟫_ℝ)
        ∂(P_hat θ₀)‖
        ≤ ∫ ξ, ‖worstCaseSurrogate l lam sqDistCost Ξ x ξ -
            worstCaseSurrogate l lam sqDistCost Ξ θ ξ -
            ⟪gradient (fun w ↦ worstCaseSurrogate l lam sqDistCost Ξ w ξ) θ, x - θ⟫_ℝ‖
            ∂(P_hat θ₀) := norm_integral_le_integral_norm _
    _ ≤ ∫ _ξ, ε * ‖x - θ‖ ∂(P_hat θ₀) :=
        integral_mono_ae (hint_diff.sub hint_inner).norm (integrable_const _)
          ((ae_mem_of_mem_supportedProbMeasures hP).mono fun ξ hξ ↦
            (Real.norm_eq_abs _).trans_le (hpt ξ hξ))
    _ = ε * ‖x - θ‖ := by rw [integral_const, probReal_univ, one_smul]

/-- Evaluation of `gradient (fun x ↦ decoupledRisk l lam sqDistCost Ξ P_hat θ₀ x) θ` as the
Bochner expectation of `∇_θ worstCaseSurrogate` at `θ ∈ Θ`. -/
theorem gradient_decoupledRisk_snd {Θ : Set E} {Ξ : Set F}
    {L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam μ : ℝ} {l : E → F → ℝ} {lam : E → ℝ}
    {P_hat : E → Measure F} {θ₀ θ : E}
    (hΞ : IsCompact Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hP : P_hat θ₀ ∈ supportedProbMeasures Ξ) (hθ : θ ∈ Θ) :
    gradient (fun x ↦ decoupledRisk l lam sqDistCost Ξ P_hat θ₀ x) θ =
      ∫ ξ, gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ) θ ∂(P_hat θ₀) :=
  (hasGradientAt_decoupledRisk_snd hΞ hl hconc hlam hP hθ).gradient

end DecoupledRiskGradient

/-! ### Sample-wise Lipschitz regularity of `worstCaseSurrogate` -/

section WorstCaseSurrogateLipXi

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **Lipschitz regularity of `worstCaseSurrogate` in `ξ`**: if `l(θ, ·)` is `L_ζ`-Lipschitz on
`Ξ` (`0 ≤ L_ζ`), then for all `θ ∈ Θ` and `ξ₁, ξ₂ ∈ Ξ`,
`|worstCaseSurrogate ... θ ξ₁ - worstCaseSurrogate ... θ ξ₂| ≤
  surrogateLipXi lam_max L_ζ (Metric.diam Ξ) μ * ‖ξ₁ - ξ₂‖`. -/
theorem abs_worstCaseSurrogate_sub_xi_le {Θ : Set E} {Ξ : Set F}
    {L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam μ L_ζ : ℝ} {l : E → F → ℝ} {lam : E → ℝ}
    (hΞne : Ξ.Nonempty) (hΞ : IsCompact Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hL_ζ : 0 ≤ L_ζ)
    (hl_lip : ∀ θ ∈ Θ, ∀ ζ ∈ Ξ, ∀ ζ' ∈ Ξ, |l θ ζ - l θ ζ'| ≤ L_ζ * ‖ζ - ζ'‖)
    {θ : E} {ξ₁ ξ₂ : F} (hθ : θ ∈ Θ) (hξ₁ : ξ₁ ∈ Ξ) (hξ₂ : ξ₂ ∈ Ξ) :
    |worstCaseSurrogate l lam sqDistCost Ξ θ ξ₁ -
      worstCaseSurrogate l lam sqDistCost Ξ θ ξ₂| ≤
      surrogateLipXi lam_max L_ζ (Metric.diam Ξ) μ * ‖ξ₁ - ξ₂‖ := by
  obtain ⟨_, hlam_min0, _, _, _, hbounds, _, _⟩ := isPenaltyRegularOn_iff.mp hlam
  have hlam0 : 0 ≤ lam θ := hlam_min0.trans (hbounds θ hθ).1
  have hlam_le : lam θ ≤ lam_max := (hbounds θ hθ).2
  have hlam_max0 : 0 ≤ lam_max := hlam0.trans hlam_le
  obtain ⟨hζ₁, _, heq₁⟩ := advPerturbation_mem_and_isMaxOn hΞne hΞ
    (continuousOn_robustSurrogate_zeta hl lam θ ξ₁)
  obtain ⟨hζ₂, _, heq₂⟩ := advPerturbation_mem_and_isMaxOn hΞne hΞ
    (continuousOn_robustSurrogate_zeta hl lam θ ξ₂)
  set ζ₁ := advPerturbation l lam sqDistCost Ξ θ ξ₁
  set ζ₂ := advPerturbation l lam sqDistCost Ξ θ ξ₂
  rw [heq₁, heq₂, robustSurrogate_apply, robustSurrogate_apply]
  have hsplit : (l θ ζ₁ - lam θ * sqDistCost ξ₁ ζ₁) - (l θ ζ₂ - lam θ * sqDistCost ξ₂ ζ₂) =
      (l θ ζ₁ - l θ ζ₂) - lam θ * ((sqDistCost ξ₁ ζ₁ - sqDistCost ξ₁ ζ₂) +
        (sqDistCost ξ₁ ζ₂ - sqDistCost ξ₂ ζ₂)) := by ring
  rw [hsplit]
  have hcost_tri : |lam θ * ((sqDistCost ξ₁ ζ₁ - sqDistCost ξ₁ ζ₂) +
      (sqDistCost ξ₁ ζ₂ - sqDistCost ξ₂ ζ₂))| ≤
      lam_max * (2 * Metric.diam Ξ * ‖ζ₁ - ζ₂‖ + 2 * Metric.diam Ξ * ‖ξ₁ - ξ₂‖) := by
    rw [abs_mul, abs_of_nonneg hlam0]
    exact mul_le_mul hlam_le ((abs_add_le _ _).trans
      (add_le_add (abs_sqDistCost_sub_right_le hΞ.isBounded hξ₁ hζ₁ hζ₂)
        (abs_sqDistCost_sub_left_le hΞ.isBounded hξ₁ hξ₂ hζ₂))) (abs_nonneg _) hlam_max0
  have htot : |(l θ ζ₁ - l θ ζ₂) -
      lam θ * ((sqDistCost ξ₁ ζ₁ - sqDistCost ξ₁ ζ₂) +
        (sqDistCost ξ₁ ζ₂ - sqDistCost ξ₂ ζ₂))| ≤
      (L_ζ + 2 * lam_max * Metric.diam Ξ) * ‖ζ₁ - ζ₂‖ +
        2 * lam_max * Metric.diam Ξ * ‖ξ₁ - ξ₂‖ := by
    have hsub_abs := abs_sub (l θ ζ₁ - l θ ζ₂)
      (lam θ * ((sqDistCost ξ₁ ζ₁ - sqDistCost ξ₁ ζ₂) + (sqDistCost ξ₁ ζ₂ - sqDistCost ξ₂ ζ₂)))
    linarith [hl_lip θ hθ ζ₁ hζ₁ ζ₂ hζ₂]
  have hadv := norm_advPerturbation_sub_xi_le hΞne hΞ hl hconc hlam hθ hξ₁ hξ₂
  have hcoeff_nn : 0 ≤ L_ζ + 2 * lam_max * Metric.diam Ξ := by
    have := Metric.diam_nonneg (s := Ξ); positivity
  have hmul_adv := mul_le_mul_of_nonneg_left hadv hcoeff_nn
  have hconst : (L_ζ + 2 * lam_max * Metric.diam Ξ) *
        (phiLipZetaXi lam_max / μ * ‖ξ₁ - ξ₂‖) +
      2 * lam_max * Metric.diam Ξ * ‖ξ₁ - ξ₂‖ =
      surrogateLipXi lam_max L_ζ (Metric.diam Ξ) μ * ‖ξ₁ - ξ₂‖ := by
    simp only [phiLipZetaXi_apply, surrogateLipXi_apply]; ring
  linarith

end WorstCaseSurrogateLipXi

/-! ### Hypothesis-sharpness counterexamples -/

section SharpnessCounterexamples

/-- **Sharpness of loss strong convexity in `θ`**: on `Θ = Ξ = Set.Icc (-1) 1 ⊆ ℝ`,
the zero loss `l _ _ = 0` and unit penalty `lam _ = 1` satisfy `IsLossSmoothOn Θ Ξ 1 0 0 l`,
`IsLossConcaveOn Θ Ξ l`, and `IsPenaltyRegularOn Θ 1 1 0 0 lam` with
`1 - 0 * Metric.diam Ξ ^ 2 = 1`, yet `θ ↦ robustSurrogate l lam sqDistCost θ 0 0` is not
`1`-strongly convex on `Θ` without a positive strong-convexity assumption on `l`. -/
theorem not_strongConvexOn_robustSurrogate_theta_of_isLossSmoothOn :
    ∃ (Θ Ξ : Set ℝ) (l : ℝ → ℝ → ℝ) (lam : ℝ → ℝ) (ξ ζ : ℝ),
      Θ.Nonempty ∧ IsCompact Θ ∧ Convex ℝ Θ ∧
      Ξ.Nonempty ∧ IsCompact Ξ ∧ Convex ℝ Ξ ∧
      ξ ∈ Ξ ∧ ζ ∈ Ξ ∧
      IsLossSmoothOn Θ Ξ 1 0 0 l ∧
      IsLossConcaveOn Θ Ξ l ∧
      IsPenaltyRegularOn Θ 1 1 0 0 lam ∧
      0 < (1 : ℝ) - 0 * Metric.diam Ξ ^ 2 ∧
      ¬ StrongConvexOn Θ (1 - 0 * Metric.diam Ξ ^ 2)
        (fun θ ↦ robustSurrogate l lam sqDistCost θ ξ ζ) := by
  refine ⟨Icc (-1) 1, Icc (-1) 1, fun _ _ ↦ 0, fun _ ↦ 1, 0, 0,
    ⟨0, by norm_num⟩, isCompact_Icc, convex_Icc (-1) 1,
    ⟨0, by norm_num⟩, isCompact_Icc, convex_Icc (-1) 1,
    by norm_num, by norm_num, ?_, ?_, ?_, by norm_num, ?_⟩
  · rw [isLossSmoothOn_iff]
    refine ⟨contDiff_const, zero_le_one, le_rfl, le_rfl, ?_, ?_, ?_⟩
    · intro _ _ _ _ _ _; simp
    · intro _ _ _ _ _ _; simp
    · intro _ _ _ _ _ _; simp
  · rw [isLossConcaveOn_iff]
    exact fun _ _ ↦ concaveOn_const 0 (convex_Icc (-1) 1)
  · rw [isPenaltyRegularOn_iff]
    refine ⟨contDiff_const, zero_le_one, le_rfl, le_rfl, le_rfl,
      fun _ _ ↦ ⟨le_rfl, le_rfl⟩, ?_, ?_⟩
    · intro _ _; simp
    · intro _ _ _ _; simp
  · intro hsc
    have hmid := hsc.2 (show (-1 : ℝ) ∈ Icc (-1) 1 by norm_num)
      (show (1 : ℝ) ∈ Icc (-1) 1 by norm_num)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [robustSurrogate_apply, sqDistCost_self, mul_zero, sub_zero, smul_eq_mul] at hmid
    norm_num at hmid

/-- **Sharpness of strict positivity `0 < lam_min` / `0 < μ`**: on
`Θ = Ξ = Set.Icc (-1) 1 ⊆ ℝ`, the zero loss `l _ _ = 0` and zero penalty `lam _ = 0` satisfy
`IsLossSmoothOn Θ Ξ 0 0 0 l`, `IsLossConcaveOn Θ Ξ l`, and
`IsPenaltyRegularOn Θ 0 0 0 0 lam` with `lam_min = 0`, yet
`ζ ↦ robustSurrogate l lam sqDistCost 0 0 ζ` does not have a unique maximizer on `Ξ`. -/
theorem not_existsUnique_isMaxOn_robustSurrogate_of_lam_min_eq_zero :
    ∃ (Θ Ξ : Set ℝ) (l : ℝ → ℝ → ℝ) (lam : ℝ → ℝ) (θ ξ : ℝ),
      Θ.Nonempty ∧ IsCompact Θ ∧ Convex ℝ Θ ∧
      Ξ.Nonempty ∧ IsCompact Ξ ∧ Convex ℝ Ξ ∧
      θ ∈ Θ ∧ ξ ∈ Ξ ∧
      IsLossSmoothOn Θ Ξ 0 0 0 l ∧
      IsLossConcaveOn Θ Ξ l ∧
      IsPenaltyRegularOn Θ 0 0 0 0 lam ∧
      ¬ ∃! ζ, ζ ∈ Ξ ∧ IsMaxOn (robustSurrogate l lam sqDistCost θ ξ) Ξ ζ := by
  refine ⟨Icc (-1) 1, Icc (-1) 1, fun _ _ ↦ 0, fun _ ↦ 0, 0, 0,
    ⟨0, by norm_num⟩, isCompact_Icc, convex_Icc (-1) 1,
    ⟨0, by norm_num⟩, isCompact_Icc, convex_Icc (-1) 1,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [isLossSmoothOn_iff]
    refine ⟨contDiff_const, le_rfl, le_rfl, le_rfl, ?_, ?_, ?_⟩
    · intro _ _ _ _ _ _; simp
    · intro _ _ _ _ _ _; simp
    · intro _ _ _ _ _ _; simp
  · rw [isLossConcaveOn_iff]
    exact fun _ _ ↦ concaveOn_const 0 (convex_Icc (-1) 1)
  · rw [isPenaltyRegularOn_iff]
    refine ⟨contDiff_const, le_rfl, le_rfl, le_rfl, le_rfl,
      fun _ _ ↦ ⟨le_rfl, le_rfl⟩, ?_, ?_⟩
    · intro _ _; simp
    · intro _ _ _ _; simp
  · rintro ⟨ζ₀, _, huniq⟩
    have hm1 : (-1 : ℝ) = ζ₀ := huniq (-1) ⟨by norm_num, isMaxOn_iff.mpr fun _ _ ↦ by simp⟩
    have hp1 : (1 : ℝ) = ζ₀ := huniq 1 ⟨by norm_num, isMaxOn_iff.mpr fun _ _ ↦ by simp⟩
    linarith

end SharpnessCounterexamples

end Papers.arxiv_2602_06730
