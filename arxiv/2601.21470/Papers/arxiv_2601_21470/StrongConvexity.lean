module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruicheng Ao, Hongyu Chen, Haoyang Liu,
   David Simchi-Levi, Will Wei Sun, "PPI-SVRG: Unifying Prediction-Powered Inference and
   Variance Reduction for Semi-Supervised Optimization", arXiv:2601.21470 (v1),
   https://arxiv.org/abs/2601.21470. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_21470.FiniteCondVar
public import Papers.arxiv_2601_21470.Formulation

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Convergence of PPI-SVRG under Strong Convexity

Formalizes the theoretical convergence analysis of Algorithm 1 (`PPI-SVRG`) for convex
$\lambda$-smooth component losses and $\gamma$-strongly convex empirical objectives from
Section 5.1 and Appendix A of `arXiv:2601.21470v1`:

* First-order optimality gap $h_\theta^i$ and coercive smoothness gradient-difference inequality
  $\frac{1}{n}\sum_{i=1}^n \|\nabla_\theta \ell_i(\theta) - \nabla_\theta \ell_i(\theta_\star)\|_2^2
  \le 2\lambda (L_\theta^n - L_{\theta_\star}^n)$.
* Second-moment bound on the variance-reduced update direction $v_t$ via
  orthogonal conditional expectation decomposition.
* Single inner-step expected squared-distance contraction and $m$-step
  inner-loop telescoping inequality over uniform sample paths $\omega \in (\mathrm{Fin}\,n)^m$.
* Outer-loop contraction under $\gamma$-strong convexity and the law of total variance bound.
* Multi-epoch rollout `ppiSvrgMultiSnapWithAnchor` (supporting both Algorithm 1's pooled anchor
  `ppiSnapGrad` and the exact-expectation anchor `empiricalGrad n gradG`), Theorem 5.2, Remark 5.3
  specializations for perfect ($F = Y$) and uninformative predictions, Remark 5.4, and a
  concrete non-vacuity witness.

## Main declarations

* `Papers.arxiv_2601_21470.firstOrderGap`,
  `Papers.arxiv_2601_21470.norm_grad_sub_sq_le_two_mul_firstOrderGap`,
  `Papers.arxiv_2601_21470.empSecondMoment_grad_sub_le_two_mul_sub`: component and empirical
  coercive smoothness gradient-difference inequalities.
* `Papers.arxiv_2601_21470.empSecondMoment_ppiSvrgDir_le_of_condExpFin`,
  `Papers.arxiv_2601_21470.empScalarMean_norm_ppiSvrgStep_sub_sq_le`: update-direction second
  moment bound and single inner-step contraction.
* `Papers.arxiv_2601_21470.ppiSvrgEpochTermDistSq`,
  `Papers.arxiv_2601_21470.ppiSvrgEpochSumGap`,
  `Papers.arxiv_2601_21470.ppiSvrgEpochGap`,
  `Papers.arxiv_2601_21470.ppiSvrgEpochTermDistSq_add_mul_sumGap_le`,
  `Papers.arxiv_2601_21470.ppiSvrg_outer_loop_bound`,
  `Papers.arxiv_2601_21470.ppiSvrg_outer_loop_gap_le`: inner-loop $m$-step telescoping and
  single-epoch strong-convexity bounds.
* `Papers.arxiv_2601_21470.ppiSvrgAlpha`, `Papers.arxiv_2601_21470.ppiSvrgBeta`,
  `Papers.arxiv_2601_21470.ppiSvrg_one_epoch_sub_condVar_le`,
  `Papers.arxiv_2601_21470.ppiSvrg_one_epoch_le`,
  `Papers.arxiv_2601_21470.ppiSvrgMultiSnapWithAnchor`,
  `Papers.arxiv_2601_21470.ppiSvrgMultiEpochGapWithAnchor`,
  `Papers.arxiv_2601_21470.ppiSvrgMultiSnap`,
  `Papers.arxiv_2601_21470.ppiSvrgMultiEpochGap`,
  `Papers.arxiv_2601_21470.ppiSvrg_convergence`,
  `Papers.arxiv_2601_21470.ppiSvrg_convergence_of_perfect_predictions`,
  `Papers.arxiv_2601_21470.ppiSvrg_convergence_of_uninformative_predictions`: multi-epoch rollout
  of Algorithm 1, main convergence theorem, and extreme-case corollaries.

## Source correspondence

From `arXiv:2601.21470`, Section 5.1 and Appendix A:

* Assumption 5.1 and `\label{eq:gradient_diff_upper_bound}`:
  `Papers.arxiv_2601_21470.firstOrderGap`,
  `Papers.arxiv_2601_21470.norm_grad_sub_sq_le_two_mul_firstOrderGap`,
  `Papers.arxiv_2601_21470.empSecondMoment_grad_sub_le_two_mul_sub`.
* `\label{eq:bound_v_t}`:
  `Papers.arxiv_2601_21470.empSecondMoment_ppiSvrgDir_le`,
  `Papers.arxiv_2601_21470.empSecondMoment_ppiSvrgDir_le_of_condExpFin`.
* `\label{eq:bound_w}`:
  `Papers.arxiv_2601_21470.empScalarMean_norm_ppiSvrgStep_sub_sq_eq`,
  `Papers.arxiv_2601_21470.empScalarMean_norm_ppiSvrgStep_sub_sq_le`.
* `\label{eq:bound_outer_loop}`, `\label{eq:bound_outer_loop2}`:
  `Papers.arxiv_2601_21470.ppiSvrgEpochTermDistSq_add_mul_sumGap_le`,
  `Papers.arxiv_2601_21470.ppiSvrg_outer_loop_bound`,
  `Papers.arxiv_2601_21470.ppiSvrg_outer_loop_gap_le`.
* `\label{eq:bound_var}`:
  `Papers.arxiv_2601_21470.empVar_grad_sub_le_two_mul_sub`,
  `Papers.arxiv_2601_21470.empVar_condExpFin_grad_sub_le`,
  `Papers.arxiv_2601_21470.ppiSvrg_one_epoch_sub_condVar_le`.
* Theorem 5.2:
  `Papers.arxiv_2601_21470.ppiSvrgAlpha`, `Papers.arxiv_2601_21470.ppiSvrgBeta`,
  `Papers.arxiv_2601_21470.ppiSvrg_one_epoch_le`,
  `Papers.arxiv_2601_21470.ppiSvrg_convergence_rec`,
  `Papers.arxiv_2601_21470.ppiSvrg_convergence`.
* Remarks 5.3–5.4:
  `Papers.arxiv_2601_21470.ppiSvrg_convergence_of_perfect_predictions`,
  `Papers.arxiv_2601_21470.ppiSvrg_convergence_of_uninformative_predictions`,
  `Papers.arxiv_2601_21470.ppiSvrg_error_floor_le_feature_floor`.

## Formalization notes

See `Papers/arxiv_2601_21470/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2601_21470/Counterexamples.lean`: Theorem 5.2 requires both component convexity of
each $\ell_i$ (omitted in Assumption 5.1) and the exact-expectation snapshot anchor
$\tilde\mu_s = \mathbb{E}_i[\nabla g_{\tilde\theta_s}]$ used in Appendix A (rather than a biased
finite-sample pooled anchor).
-/

public section

noncomputable section

open Finset Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2601_21470

/-! ### First-order optimality gap and coercive gradient-difference bound -/

section CoerciveSmoothness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First-order optimality gap (Bregman divergence at `θStar`)
$h_\theta = f(\theta) - f(\theta_\star) -
\langle \nabla f(\theta_\star), \theta - \theta_\star \rangle$. -/
def firstOrderGap (f : E → ℝ) (gradF : E → E) (θStar θ : E) : ℝ :=
  f θ - f θStar - ⟪gradF θStar, θ - θStar⟫

/-- Defining formula for `firstOrderGap`. -/
theorem firstOrderGap_def (f : E → ℝ) (gradF : E → E) (θStar θ : E) :
    firstOrderGap f gradF θStar θ = f θ - f θStar - ⟪gradF θStar, θ - θStar⟫ := by rfl

/-- The first-order optimality gap vanishes at the reference point `θStar`. -/
@[simp, grind =]
theorem firstOrderGap_self (f : E → ℝ) (gradF : E → E) (θStar : E) :
    firstOrderGap f gradF θStar θStar = 0 := by
  simp [firstOrderGap]

/-- For a convex function `f` differentiable at `θStar` with gradient `gradF θStar`, the
first-order optimality gap is nonnegative everywhere. -/
theorem firstOrderGap_nonneg {f : E → ℝ} {gradF : E → E} {θStar : E}
    (hconv : ConvexOn ℝ univ f) (hd : HasFDerivAt f (innerSL ℝ (gradF θStar)) θStar) (θ : E) :
    0 ≤ firstOrderGap f gradF θStar θ := by
  have hle := hconv.add_inner_le_of_hasFDerivAt hd θ
  rw [firstOrderGap]
  linarith

/-- For a convex function `f` differentiable at `θStar`, `θStar` is a global minimizer of
`firstOrderGap f gradF θStar` on `univ`. -/
theorem isMinOn_firstOrderGap {f : E → ℝ} {gradF : E → E} {θStar : E}
    (hconv : ConvexOn ℝ univ f) (hd : HasFDerivAt f (innerSL ℝ (gradF θStar)) θStar) :
    IsMinOn (firstOrderGap f gradF θStar) univ θStar := by
  intro θ _
  simp [firstOrderGap_self, firstOrderGap_nonneg hconv hd θ]

/-- If `f` is `λ`-smooth with gradient `gradF`, then `firstOrderGap f gradF θStar` is `λ`-smooth
with gradient `fun θ ↦ gradF θ - gradF θStar`. -/
theorem hasLipschitzGrad_firstOrderGap {lam : ℝ} {f : E → ℝ} {gradF : E → E}
    (hs : TauCeti.HasLipschitzGrad lam f gradF) (θStar : E) :
    TauCeti.HasLipschitzGrad lam (firstOrderGap f gradF θStar)
      (fun θ ↦ gradF θ - gradF θStar) := by
  refine ⟨hs.nonneg, fun θ ↦ ?_, fun x y ↦ ?_⟩
  · have h1 : HasFDerivAt (fun x ↦ f x - f θStar) (innerSL ℝ (gradF θ)) θ :=
      (hs.hasFDerivAt θ).sub_const (f θStar)
    have h2 : HasFDerivAt (fun x ↦ ⟪gradF θStar, x - θStar⟫) (innerSL ℝ (gradF θStar)) θ := by
      have hid : HasFDerivAt (fun x : E ↦ x - θStar) (ContinuousLinearMap.id ℝ E) θ :=
        (hasFDerivAt_id θ).sub_const θStar
      simpa [Function.comp_def] using (innerSL ℝ (gradF θStar)).hasFDerivAt.comp θ hid
    have hlin : innerSL ℝ (gradF θ) - innerSL ℝ (gradF θStar) =
        innerSL ℝ (gradF θ - gradF θStar) := (map_sub (innerSL ℝ) (gradF θ) (gradF θStar)).symm
    exact hlin ▸ (h1.sub h2)
  · have hrew : (gradF x - gradF θStar) - (gradF y - gradF θStar) = gradF x - gradF y := by abel
    rw [hrew]
    exact hs.lipschitz x y

/-- Coercive smoothness inequality for a convex `λ`-smooth function `f`:
$\|\nabla f(\theta) - \nabla f(\theta_\star)\|_2^2 \le
2\lambda (f(\theta) - f(\theta_\star) -
\langle \nabla f(\theta_\star), \theta - \theta_\star \rangle)$. -/
theorem norm_grad_sub_sq_le_two_mul_firstOrderGap {lam : ℝ} {f : E → ℝ} {gradF : E → E}
    (hconv : ConvexOn ℝ univ f) (hs : TauCeti.HasLipschitzGrad lam f gradF) (θStar θ : E) :
    ‖gradF θ - gradF θStar‖ ^ 2 ≤ 2 * lam * firstOrderGap f gradF θStar θ := by
  have hgap := (hasLipschitzGrad_firstOrderGap hs θStar).norm_grad_sq_le_two_mul_sub_of_isMin
    (isMinOn_firstOrderGap hconv (hs.hasFDerivAt θStar)) θ
  simpa [firstOrderGap_self] using hgap

/-- Empirical average gradient-difference upper bound:
for convex `λ`-smooth component losses `ell i` and any global minimizer `θStar` of
`empiricalLoss n ell`,
$\frac{1}{n}\sum_{i=1}^n \|\nabla \ell_i(\theta) - \nabla \ell_i(\theta_\star)\|_2^2 \le
2\lambda (L_\theta^n - L_{\theta_\star}^n)$. -/
theorem empSecondMoment_grad_sub_le_two_mul_sub {n : ℕ} {lam : ℝ} {ell : Fin n → E → ℝ}
    {gradEll : Fin n → E → E} {θStar : E} (hlam : 0 ≤ lam)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ell i))
    (hs : ∀ i : Fin n, TauCeti.HasLipschitzGrad lam (ell i) (gradEll i))
    (hmin : IsMinOn (empiricalLoss n ell) univ θStar) (θ : E) :
    empSecondMoment (fun i ↦ gradEll i θ - gradEll i θStar) ≤
      2 * lam * (empiricalLoss n ell θ - empiricalLoss n ell θStar) := by
  have hgrad0 : empiricalGrad n gradEll θStar = 0 :=
    empiricalGrad_eq_zero_of_isMin (hasLipschitzGrad_empiricalLoss hlam hs) hmin
  have hinner0 : (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪gradEll i θStar, θ - θStar⟫ = 0 := by
    rw [← sum_inner, ← real_inner_smul_left, ← empiricalGrad_def, hgrad0, inner_zero_left]
  have hsum : ∑ i : Fin n, ‖gradEll i θ - gradEll i θStar‖ ^ 2 ≤
      ∑ i : Fin n, 2 * lam * firstOrderGap (ell i) (gradEll i) θStar θ :=
    sum_le_sum fun i _ ↦ norm_grad_sub_sq_le_two_mul_firstOrderGap (hconv i) (hs i) θStar θ
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (Nat.cast_nonneg n))
  have hrhs : (n : ℝ)⁻¹ * ∑ i : Fin n, 2 * lam * firstOrderGap (ell i) (gradEll i) θStar θ =
      2 * lam * (empiricalLoss n ell θ - empiricalLoss n ell θStar) := by
    simp only [firstOrderGap, ← mul_sum, sum_sub_distrib]
    calc
      (n : ℝ)⁻¹ * (2 * lam * ((∑ x : Fin n, ell x θ - ∑ x : Fin n, ell x θStar) -
          ∑ x : Fin n, ⟪gradEll x θStar, θ - θStar⟫))
        = 2 * lam * (empiricalLoss n ell θ - empiricalLoss n ell θStar -
            (n : ℝ)⁻¹ * ∑ x : Fin n, ⟪gradEll x θStar, θ - θStar⟫) := by
          simp only [empiricalLoss_def]
          ring
      _ = 2 * lam * (empiricalLoss n ell θ - empiricalLoss n ell θStar) := by
          rw [hinner0, sub_zero]
  rw [empSecondMoment_def]
  exact hmul.trans_eq hrhs

end CoerciveSmoothness

/-! ### Update-direction second moment and single inner-step contraction -/

section SingleStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Second-moment upper bound on the PPI-SVRG update direction centered at a stationary point
`θStar` where `empiricalGrad n gradEll θStar = 0`:
$\mathbb{E}_i[\|v_t\|_2^2] \le
2\mathbb{E}_i[\|\nabla \ell_i(\theta) - \nabla \ell_i(\theta_\star)\|_2^2] +
2\mathrm{Var}_i(\nabla \ell_i(\theta_\star) - \nabla g_i(\tilde\theta_s))$. -/
theorem empSecondMoment_ppiSvrgDir_le {n : ℕ} (hn : 0 < n) (gradEll gradG : Fin n → E → E)
    {θStar : E} (hgrad0 : empiricalGrad n gradEll θStar = 0) (θ θSnap : E) :
    empSecondMoment
        (ppiSvrgDir n gradEll gradG (empiricalGrad n gradG θSnap) θ θSnap) ≤
      2 * empSecondMoment (fun i ↦ gradEll i θ - gradEll i θStar) +
        2 * empVar (fun i ↦ gradEll i θStar - gradG i θSnap) := by
  have hpt : ∀ i : Fin n,
      ‖ppiSvrgDir n gradEll gradG (empiricalGrad n gradG θSnap) θ θSnap i‖ ^ 2 ≤
        2 * ‖gradEll i θ - gradEll i θStar‖ ^ 2 +
          2 * ‖gradEll i θStar - gradG i θSnap + empiricalGrad n gradG θSnap‖ ^ 2 := by
    intro i
    have hsplit : ppiSvrgDir n gradEll gradG (empiricalGrad n gradG θSnap) θ θSnap i =
        (gradEll i θ - gradEll i θStar) +
          (gradEll i θStar - gradG i θSnap + empiricalGrad n gradG θSnap) := by
      simp only [ppiSvrgDir_def]
      abel
    rw [hsplit]
    exact norm_add_sq_le_two_mul_norm_sq _ _
  have hsum := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun i _ ↦ hpt i)
    (inv_nonneg.2 (Nat.cast_nonneg n))
  have hmean : empMean (fun i ↦ gradEll i θStar - gradG i θSnap) =
      -empiricalGrad n gradG θSnap := by
    rw [empMean_sub, empMean_def, empMean_def, ← empiricalGrad_def, ← empiricalGrad_def, hgrad0,
      zero_sub]
  have hvar := empSecondMoment_add_eq_empVar_of_empMean_eq_neg hn
    (fun i ↦ gradEll i θStar - gradG i θSnap) hmean
  calc
    empSecondMoment (ppiSvrgDir n gradEll gradG (empiricalGrad n gradG θSnap) θ θSnap)
      ≤ 2 * empSecondMoment (fun i ↦ gradEll i θ - gradEll i θStar) +
          2 * empSecondMoment
            (fun i ↦ gradEll i θStar - gradG i θSnap + empiricalGrad n gradG θSnap) := by
        simp only [empSecondMoment_def, sum_add_distrib, ← mul_sum] at hsum ⊢
        linarith
    _ = 2 * empSecondMoment (fun i ↦ gradEll i θ - gradEll i θStar) +
          2 * empVar (fun i ↦ gradEll i θStar - gradG i θSnap) := by
        rw [hvar]

/-- Second-moment upper bound on the PPI-SVRG update direction under the
conditional expectation property $\nabla g_\theta = \mathbb{E}[\nabla \ell_\theta \mid \pi]$:
$\mathbb{E}_i[\|v_t\|_2^2] \le 4\lambda (L_\theta^n - L_{\theta_\star}^n) +
2\mathrm{Var}(\nabla \ell_{\theta_\star} - \nabla g_{\theta_\star}) +
2\mathrm{Var}(\nabla g_{\theta_\star} - \nabla g_{\tilde\theta_s})$. -/
theorem empSecondMoment_ppiSvrgDir_le_of_condExpFin {n : ℕ} {Z : Type*} [DecidableEq Z]
    (hn : 0 < n) {lam : ℝ} {ell : Fin n → E → ℝ} {gradEll gradG : Fin n → E → E}
    (π : Fin n → Z) {θStar : E} (hlam : 0 ≤ lam)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ell i))
    (hs : ∀ i : Fin n, TauCeti.HasLipschitzGrad lam (ell i) (gradEll i))
    (hmin : IsMinOn (empiricalLoss n ell) univ θStar)
    (hg : ∀ θ i, gradG i θ = condExpFin π (fun j ↦ gradEll j θ) i) (θ θSnap : E) :
    empSecondMoment
        (ppiSvrgDir n gradEll gradG (empiricalGrad n gradG θSnap) θ θSnap) ≤
      4 * lam * (empiricalLoss n ell θ - empiricalLoss n ell θStar) +
        2 * empVar (fun i ↦ gradEll i θStar - gradG i θStar) +
        2 * empVar (fun i ↦ gradG i θStar - gradG i θSnap) := by
  have hgrad0 : empiricalGrad n gradEll θStar = 0 :=
    empiricalGrad_eq_zero_of_isMin (hasLipschitzGrad_empiricalLoss hlam hs) hmin
  have h1 := empSecondMoment_ppiSvrgDir_le hn gradEll gradG hgrad0 θ θSnap
  have h2 := empSecondMoment_grad_sub_le_two_mul_sub hlam hconv hs hmin θ
  have h3 : empVar (fun i ↦ gradEll i θStar - gradG i θSnap) =
      empVar (fun i ↦ gradEll i θStar - gradG i θStar) +
        empVar (fun i ↦ gradG i θStar - gradG i θSnap) := by
    simpa [← hg] using empVar_sub_add_eq_of_condExpFin π
      (fun i ↦ gradEll i θStar) (fun i ↦ gradEll i θSnap)
  linarith

/-- Exact single inner-step expected squared-distance identity under uniform sampling of
`i : Fin n` with unbiased anchor `μSnap = empiricalGrad n gradG θSnap`. -/
theorem empScalarMean_norm_ppiSvrgStep_sub_sq_eq {n : ℕ} (hn : 0 < n)
    (gradEll gradG : Fin n → E → E) (η : ℝ) (θStar θ θSnap : E) :
    empScalarMean (fun i ↦
        ‖ppiSvrgStep n gradEll gradG (empiricalGrad n gradG θSnap) η θ θSnap i - θStar‖ ^ 2) =
      ‖θ - θStar‖ ^ 2 - 2 * η * ⟪θ - θStar, empiricalGrad n gradEll θ⟫ +
        η ^ 2 * empSecondMoment
          (ppiSvrgDir n gradEll gradG (empiricalGrad n gradG θSnap) θ θSnap) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hpt : ∀ i : Fin n,
      ‖ppiSvrgStep n gradEll gradG (empiricalGrad n gradG θSnap) η θ θSnap i - θStar‖ ^ 2 =
        ‖θ - θStar‖ ^ 2 -
          2 * η * ⟪θ - θStar,
            ppiSvrgDir n gradEll gradG (empiricalGrad n gradG θSnap) θ θSnap i⟫ +
          η ^ 2 * ‖ppiSvrgDir n gradEll gradG (empiricalGrad n gradG θSnap) θ θSnap i‖ ^ 2 := by
    intro i
    have hrew : ppiSvrgStep n gradEll gradG (empiricalGrad n gradG θSnap) η θ θSnap i - θStar =
        (θ - θStar) - η • ppiSvrgDir n gradEll gradG (empiricalGrad n gradG θSnap) θ θSnap i := by
      simp only [ppiSvrgStep_def]
      abel
    rw [hrew, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have havg := avg_ppiSvrgDir_eq_empiricalGrad hn gradEll gradG θ θSnap
  simp only [empScalarMean_def, empSecondMoment_def, hpt, sum_add_distrib, sum_sub_distrib,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← inner_sum]
  have hinner : (n : ℝ)⁻¹ * (2 * η * ⟪θ - θStar,
      ∑ i : Fin n, ppiSvrgDir n gradEll gradG (empiricalGrad n gradG θSnap) θ θSnap i⟫) =
      2 * η * ⟪θ - θStar, empiricalGrad n gradEll θ⟫ := by
    rw [← havg, real_inner_smul_right]
    ring
  calc
    (n : ℝ)⁻¹ * ((n : ℝ) * ‖θ - θStar‖ ^ 2 -
        2 * η * ⟪θ - θStar,
          ∑ x : Fin n, ppiSvrgDir n gradEll gradG (empiricalGrad n gradG θSnap) θ θSnap x⟫ +
        η ^ 2 * ∑ x : Fin n,
          ‖ppiSvrgDir n gradEll gradG (empiricalGrad n gradG θSnap) θ θSnap x‖ ^ 2)
      = (n : ℝ)⁻¹ * ((n : ℝ) * ‖θ - θStar‖ ^ 2) -
          (n : ℝ)⁻¹ * (2 * η * ⟪θ - θStar,
            ∑ x : Fin n, ppiSvrgDir n gradEll gradG (empiricalGrad n gradG θSnap) θ θSnap x⟫) +
          η ^ 2 * ((n : ℝ)⁻¹ * ∑ x : Fin n,
            ‖ppiSvrgDir n gradEll gradG (empiricalGrad n gradG θSnap) θ θSnap x‖ ^ 2) := by
        ring
    _ = ‖θ - θStar‖ ^ 2 - 2 * η * ⟪θ - θStar, empiricalGrad n gradEll θ⟫ +
          η ^ 2 * ((n : ℝ)⁻¹ * ∑ x : Fin n,
            ‖ppiSvrgDir n gradEll gradG (empiricalGrad n gradG θSnap) θ θSnap x‖ ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul, hinner]

/-- Single inner-step expected squared-distance contraction:
$\mathbb{E}_{i_t}[\|\theta_t - \theta_\star\|_2^2] \le
\|\theta_{t-1} - \theta_\star\|_2^2 -
2\eta(1 - 2\lambda\eta)(L_{\theta_{t-1}}^n - L_{\theta_\star}^n) +
2\eta^2\mathrm{Var}(\nabla \ell_{\theta_\star} - \nabla g_{\theta_\star}) +
2\eta^2\mathrm{Var}(\nabla g_{\theta_\star} - \nabla g_{\tilde\theta_s})$. -/
theorem empScalarMean_norm_ppiSvrgStep_sub_sq_le {n : ℕ} {Z : Type*} [DecidableEq Z]
    (hn : 0 < n) {lam η : ℝ} {ell : Fin n → E → ℝ} {gradEll gradG : Fin n → E → E}
    (π : Fin n → Z) {θStar : E} (hlam : 0 ≤ lam) (hη : 0 ≤ η)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ell i))
    (hs : ∀ i : Fin n, TauCeti.HasLipschitzGrad lam (ell i) (gradEll i))
    (hmin : IsMinOn (empiricalLoss n ell) univ θStar)
    (hg : ∀ θ i, gradG i θ = condExpFin π (fun j ↦ gradEll j θ) i) (θ θSnap : E) :
    empScalarMean (fun i ↦
        ‖ppiSvrgStep n gradEll gradG (empiricalGrad n gradG θSnap) η θ θSnap i - θStar‖ ^ 2) ≤
      ‖θ - θStar‖ ^ 2 - 2 * η * (1 - 2 * lam * η) *
          (empiricalLoss n ell θ - empiricalLoss n ell θStar) +
        2 * η ^ 2 * empVar (fun i ↦ gradEll i θStar - gradG i θStar) +
        2 * η ^ 2 * empVar (fun i ↦ gradG i θStar - gradG i θSnap) := by
  rw [empScalarMean_norm_ppiSvrgStep_sub_sq_eq hn gradEll gradG η θStar θ θSnap]
  have hLconv := convexOn_empiricalLoss hconv
  have hLsmooth := hasLipschitzGrad_empiricalLoss hlam hs
  have hsupp := hLconv.add_inner_le_of_hasFDerivAt (hLsmooth.hasFDerivAt θ) θStar
  have hinner : empiricalLoss n ell θ - empiricalLoss n ell θStar ≤
      ⟪θ - θStar, empiricalGrad n gradEll θ⟫ := by
    have hrev : ⟪empiricalGrad n gradEll θ, θStar - θ⟫ =
        -⟪θ - θStar, empiricalGrad n gradEll θ⟫ := by
      rw [real_inner_comm, ← inner_neg_left, neg_sub]
    linarith
  have hv := empSecondMoment_ppiSvrgDir_le_of_condExpFin hn π hlam hconv hs hmin hg θ θSnap
  have hmul1 : 2 * η * (empiricalLoss n ell θ - empiricalLoss n ell θStar) ≤
      2 * η * ⟪θ - θStar, empiricalGrad n gradEll θ⟫ :=
    mul_le_mul_of_nonneg_left hinner (by linarith)
  have hmul2 := mul_le_mul_of_nonneg_left hv (sq_nonneg η)
  linarith

end SingleStep

/-! ### Inner-loop $m$-step telescoping and single-epoch strong-convexity bounds -/

section EpochTelescoping

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Expected terminal squared distance $\mathbb{E}_\omega[\|\theta_m(\omega) - \theta_\star\|_2^2]$
after `m` inner steps of PPI-SVRG from initial iterate `θInit` with snapshot `θSnap` and anchor
`μSnap`. -/
def ppiSvrgEpochTermDistSq (n m : ℕ) (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ)
    (θStar θInit θSnap : E) : ℝ :=
  ((n : ℝ) ^ m)⁻¹ * ∑ ω : Fin m → Fin n,
    ‖ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω (Fin.last m) - θStar‖ ^ 2

/-- Defining formula for `ppiSvrgEpochTermDistSq`. -/
theorem ppiSvrgEpochTermDistSq_def (n m : ℕ) (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ)
    (θStar θInit θSnap : E) :
    ppiSvrgEpochTermDistSq n m gradEll gradG μSnap η θStar θInit θSnap =
      ((n : ℝ) ^ m)⁻¹ * ∑ ω : Fin m → Fin n,
        ‖ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω (Fin.last m) - θStar‖ ^ 2 := by rfl

/-- `ppiSvrgEpochTermDistSq` is nonnegative. -/
theorem ppiSvrgEpochTermDistSq_nonneg (n m : ℕ) (gradEll gradG : Fin n → E → E) (μSnap : E)
    (η : ℝ) (θStar θInit θSnap : E) :
    0 ≤ ppiSvrgEpochTermDistSq n m gradEll gradG μSnap η θStar θInit θSnap :=
  mul_nonneg (inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg n) m))
    (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Expected sum of suboptimality gaps
$\mathbb{E}_\omega[\sum_{t=0}^{m-1} (L_{\theta_t(\omega)}^n - L_{\theta_\star}^n)]$ over `m` inner
steps of PPI-SVRG. -/
def ppiSvrgEpochSumGap (n m : ℕ) (ell : Fin n → E → ℝ) (gradEll gradG : Fin n → E → E)
    (μSnap : E) (η : ℝ) (θStar θInit θSnap : E) : ℝ :=
  ((n : ℝ) ^ m)⁻¹ * ∑ ω : Fin m → Fin n, ∑ τ : Fin m,
    (empiricalLoss n ell (ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω (Fin.castSucc τ)) -
      empiricalLoss n ell θStar)

/-- Defining formula for `ppiSvrgEpochSumGap`. -/
theorem ppiSvrgEpochSumGap_def (n m : ℕ) (ell : Fin n → E → ℝ) (gradEll gradG : Fin n → E → E)
    (μSnap : E) (η : ℝ) (θStar θInit θSnap : E) :
    ppiSvrgEpochSumGap n m ell gradEll gradG μSnap η θStar θInit θSnap =
      ((n : ℝ) ^ m)⁻¹ * ∑ ω : Fin m → Fin n, ∑ τ : Fin m,
        (empiricalLoss n ell
          (ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω (Fin.castSucc τ)) -
          empiricalLoss n ell θStar) := by rfl

/-- Expected suboptimality gap
$\mathbb{E}_{\omega, \tau}[L_{\theta_\tau(\omega)}^n - L_{\theta_\star}^n]$ of the uniformly
selected inner iterate $\tau \sim \mathrm{Uniform}(\{0, \dots, m - 1\})$. -/
def ppiSvrgEpochGap (n m : ℕ) (ell : Fin n → E → ℝ) (gradEll gradG : Fin n → E → E)
    (μSnap : E) (η : ℝ) (θStar θInit θSnap : E) : ℝ :=
  (m : ℝ)⁻¹ * ppiSvrgEpochSumGap n m ell gradEll gradG μSnap η θStar θInit θSnap

/-- Defining formula for `ppiSvrgEpochGap`. -/
theorem ppiSvrgEpochGap_def (n m : ℕ) (ell : Fin n → E → ℝ) (gradEll gradG : Fin n → E → E)
    (μSnap : E) (η : ℝ) (θStar θInit θSnap : E) :
    ppiSvrgEpochGap n m ell gradEll gradG μSnap η θStar θInit θSnap =
      (m : ℝ)⁻¹ * ppiSvrgEpochSumGap n m ell gradEll gradG μSnap η θStar θInit θSnap := by rfl

/-- For `0 < m`, `ppiSvrgEpochSumGap` equals `(m : ℝ) * ppiSvrgEpochGap`. -/
theorem ppiSvrgEpochSumGap_eq_mul_epochGap {n m : ℕ} (hm : 0 < m) (ell : Fin n → E → ℝ)
    (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ) (θStar θInit θSnap : E) :
    ppiSvrgEpochSumGap n m ell gradEll gradG μSnap η θStar θInit θSnap =
      (m : ℝ) * ppiSvrgEpochGap n m ell gradEll gradG μSnap η θStar θInit θSnap := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  rw [ppiSvrgEpochGap, ← mul_assoc, mul_inv_cancel₀ hm0, one_mul]

/-- If `θStar` is a global minimizer of `empiricalLoss n ell`, then `ppiSvrgEpochSumGap` is
nonnegative. -/
theorem ppiSvrgEpochSumGap_nonneg {n m : ℕ} {ell : Fin n → E → ℝ}
    (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ) {θStar : E}
    (hmin : IsMinOn (empiricalLoss n ell) univ θStar) (θInit θSnap : E) :
    0 ≤ ppiSvrgEpochSumGap n m ell gradEll gradG μSnap η θStar θInit θSnap :=
  mul_nonneg (inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg n) m))
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sub_nonneg.2 (hmin (mem_univ _)))

/-- If `θStar` is a global minimizer of `empiricalLoss n ell`, then `ppiSvrgEpochGap` is
nonnegative. -/
theorem ppiSvrgEpochGap_nonneg {n m : ℕ} {ell : Fin n → E → ℝ}
    (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ) {θStar : E}
    (hmin : IsMinOn (empiricalLoss n ell) univ θStar) (θInit θSnap : E) :
    0 ≤ ppiSvrgEpochGap n m ell gradEll gradG μSnap η θStar θInit θSnap :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg m))
    (ppiSvrgEpochSumGap_nonneg gradEll gradG μSnap η hmin θInit θSnap)

/-- Stepwise recurrence for `ppiSvrgEpochSumGap` from `m` to `m + 1` inner iterations. -/
theorem ppiSvrgEpochSumGap_succ {n m : ℕ} (hn : 0 < n) (ell : Fin n → E → ℝ)
    (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ) (θStar θInit θSnap : E) :
    ppiSvrgEpochSumGap n (m + 1) ell gradEll gradG μSnap η θStar θInit θSnap =
      ppiSvrgEpochSumGap n m ell gradEll gradG μSnap η θStar θInit θSnap +
        ((n : ℝ) ^ m)⁻¹ * ∑ ω₀ : Fin m → Fin n,
          (empiricalLoss n ell
            (ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω₀ (Fin.last m)) -
            empiricalLoss n ell θStar) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [ppiSvrgEpochSumGap, sum_comm, Fin.sum_univ_castSucc]
  have h1 : ∑ x : Fin m, ∑ y : Fin (m + 1) → Fin n,
      (empiricalLoss n ell
        (ppiSvrgPath n gradEll gradG μSnap η θInit θSnap y (Fin.castSucc (Fin.castSucc x))) -
        empiricalLoss n ell θStar) =
      (n : ℝ) * ∑ ω₀ : Fin m → Fin n, ∑ x : Fin m,
        (empiricalLoss n ell
          (ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω₀ (Fin.castSucc x)) -
          empiricalLoss n ell θStar) := by
    have hpt : ∀ x : Fin m, ∑ y : Fin (m + 1) → Fin n,
        (empiricalLoss n ell
          (ppiSvrgPath n gradEll gradG μSnap η θInit θSnap y (Fin.castSucc (Fin.castSucc x))) -
          empiricalLoss n ell θStar) =
        (n : ℝ) * ∑ ω₀ : Fin m → Fin n,
          (empiricalLoss n ell
            (ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω₀ (Fin.castSucc x)) -
            empiricalLoss n ell θStar) :=
      fun x ↦ sum_ppiSvrgPath_castSucc gradEll gradG μSnap η θInit θSnap (Fin.castSucc x)
        (fun θ ↦ empiricalLoss n ell θ - empiricalLoss n ell θStar)
    simp_rw [hpt, ← mul_sum]
    rw [sum_comm]
  have h2 : ∑ y : Fin (m + 1) → Fin n,
      (empiricalLoss n ell
        (ppiSvrgPath n gradEll gradG μSnap η θInit θSnap y (Fin.castSucc (Fin.last m))) -
        empiricalLoss n ell θStar) =
      (n : ℝ) * ∑ ω₀ : Fin m → Fin n,
        (empiricalLoss n ell
          (ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω₀ (Fin.last m)) -
          empiricalLoss n ell θStar) :=
    sum_ppiSvrgPath_castSucc gradEll gradG μSnap η θInit θSnap (Fin.last m)
      (fun θ ↦ empiricalLoss n ell θ - empiricalLoss n ell θStar)
  rw [h1, h2, pow_succ, mul_inv, mul_add]
  congr 1
  · rw [ppiSvrgEpochSumGap, mul_assoc ((n : ℝ) ^ m)⁻¹, inv_mul_cancel_left₀ hn0]
  · rw [mul_assoc ((n : ℝ) ^ m)⁻¹, inv_mul_cancel_left₀ hn0]

/-- General $m$-step inner-loop telescoping bound: any single-step descent inequality with gap
coefficient `c` and additive variance `V` telescopes across `m` inner steps of `ppiSvrgPath`. -/
theorem ppiSvrgEpochTermDistSq_add_mul_sumGap_le {n : ℕ} (hn : 0 < n) (m : ℕ)
    (ell : Fin n → E → ℝ) (gradEll gradG : Fin n → E → E) (μSnap : E) (η c V : ℝ)
    (θStar θInit θSnap : E)
    (hstep : ∀ θ : E,
      empScalarMean (fun i ↦ ‖ppiSvrgStep n gradEll gradG μSnap η θ θSnap i - θStar‖ ^ 2) +
        c * (empiricalLoss n ell θ - empiricalLoss n ell θStar) ≤
      ‖θ - θStar‖ ^ 2 + V) :
    ppiSvrgEpochTermDistSq n m gradEll gradG μSnap η θStar θInit θSnap +
        c * ppiSvrgEpochSumGap n m ell gradEll gradG μSnap η θStar θInit θSnap ≤
      ‖θInit - θStar‖ ^ 2 + (m : ℝ) * V := by
  induction m with
  | zero =>
    simp [ppiSvrgEpochTermDistSq, ppiSvrgEpochSumGap]
  | succ m ih =>
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ m := pow_pos hn_pos m
    have hterm : ppiSvrgEpochTermDistSq n (m + 1) gradEll gradG μSnap η θStar θInit θSnap =
        ((n : ℝ) ^ m)⁻¹ * ∑ ω₀ : Fin m → Fin n,
          empScalarMean (fun i ↦
            ‖ppiSvrgStep n gradEll gradG μSnap η
              (ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω₀ (Fin.last m)) θSnap i -
              θStar‖ ^ 2) := by
      rw [ppiSvrgEpochTermDistSq]
      have hlast := sum_ppiSvrgPath_last_succ (m := m) gradEll gradG μSnap η θInit θSnap
        (fun θ ↦ ‖θ - θStar‖ ^ 2)
      rw [hlast, pow_succ, mul_inv, mul_assoc]
      simp only [empScalarMean_def, mul_sum]
    have hgap_succ := ppiSvrgEpochSumGap_succ (m := m) hn ell gradEll gradG μSnap η θStar θInit
      θSnap
    have hcomb : ((n : ℝ) ^ m)⁻¹ * ∑ ω₀ : Fin m → Fin n,
        empScalarMean (fun i ↦
          ‖ppiSvrgStep n gradEll gradG μSnap η
            (ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω₀ (Fin.last m)) θSnap i -
            θStar‖ ^ 2) +
        c * (((n : ℝ) ^ m)⁻¹ * ∑ ω₀ : Fin m → Fin n,
          (empiricalLoss n ell
            (ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω₀ (Fin.last m)) -
            empiricalLoss n ell θStar)) ≤
        ppiSvrgEpochTermDistSq n m gradEll gradG μSnap η θStar θInit θSnap + V := by
      have hsum_le : ∑ ω₀ : Fin m → Fin n,
          (empScalarMean (fun i ↦
            ‖ppiSvrgStep n gradEll gradG μSnap η
              (ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω₀ (Fin.last m)) θSnap i -
              θStar‖ ^ 2) +
            c * (empiricalLoss n ell
              (ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω₀ (Fin.last m)) -
              empiricalLoss n ell θStar)) ≤
          ∑ ω₀ : Fin m → Fin n,
            (‖ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω₀ (Fin.last m) - θStar‖ ^ 2 +
              V) :=
        sum_le_sum fun ω₀ _ ↦
          hstep (ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω₀ (Fin.last m))
      have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hpow_pos.le)
      have hlhs : ((n : ℝ) ^ m)⁻¹ * ∑ ω₀ : Fin m → Fin n,
          (empScalarMean (fun i ↦
            ‖ppiSvrgStep n gradEll gradG μSnap η
              (ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω₀ (Fin.last m)) θSnap i -
              θStar‖ ^ 2) +
            c * (empiricalLoss n ell
              (ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω₀ (Fin.last m)) -
              empiricalLoss n ell θStar)) =
          ((n : ℝ) ^ m)⁻¹ * ∑ ω₀ : Fin m → Fin n,
            empScalarMean (fun i ↦
              ‖ppiSvrgStep n gradEll gradG μSnap η
                (ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω₀ (Fin.last m)) θSnap i -
                θStar‖ ^ 2) +
          c * (((n : ℝ) ^ m)⁻¹ * ∑ ω₀ : Fin m → Fin n,
            (empiricalLoss n ell
              (ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω₀ (Fin.last m)) -
              empiricalLoss n ell θStar)) := by
        rw [sum_add_distrib, ← mul_sum, mul_add, mul_left_comm c]
      have hrhs : ((n : ℝ) ^ m)⁻¹ * ∑ ω₀ : Fin m → Fin n,
          (‖ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω₀ (Fin.last m) - θStar‖ ^ 2 + V) =
          ppiSvrgEpochTermDistSq n m gradEll gradG μSnap η θStar θInit θSnap + V := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_pi, prod_const, card_fin,
          Fintype.card_fin, nsmul_eq_mul, mul_add, ← ppiSvrgEpochTermDistSq, Nat.cast_pow,
          ← mul_assoc, inv_mul_cancel₀ hpow_pos.ne', one_mul]
      linarith
    rw [hterm, hgap_succ, mul_add]
    push_cast
    linarith

/-- Outer-loop inequality for one epoch of Algorithm 1 under
$\gamma$-strong convexity of $L^n$:
$\mathbb{E}[\|\theta_m - \theta_\star\|_2^2] +
2m\eta(1 - 2\lambda\eta)\mathbb{E}[L_{\tilde\theta_{s+1}}^n - L_{\theta_\star}^n] \le
\frac{2}{\gamma}(L_{\tilde\theta_s}^n - L_{\theta_\star}^n) +
2m\eta^2[\mathrm{Var}(\nabla \ell_{\theta_\star} - \nabla g_{\theta_\star}) +
\mathrm{Var}(\nabla g_{\theta_\star} - \nabla g_{\tilde\theta_s})]$. -/
theorem ppiSvrg_outer_loop_bound {n m : ℕ} {Z : Type*} [DecidableEq Z] (hn : 0 < n) (hm : 0 < m)
    {lam gam η : ℝ} {ell : Fin n → E → ℝ} {gradEll gradG : Fin n → E → E} (π : Fin n → Z)
    {θStar : E} (hlam : 0 ≤ lam) (hgam : 0 < gam) (hη : 0 ≤ η)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ell i))
    (hs : ∀ i : Fin n, TauCeti.HasLipschitzGrad lam (ell i) (gradEll i))
    (hstrong : StrongConvexOn univ gam (empiricalLoss n ell))
    (hmin : IsMinOn (empiricalLoss n ell) univ θStar)
    (hg : ∀ θ i, gradG i θ = condExpFin π (fun j ↦ gradEll j θ) i) (θSnap : E) :
    ppiSvrgEpochTermDistSq n m gradEll gradG (empiricalGrad n gradG θSnap) η
        θStar θSnap θSnap +
      2 * (m : ℝ) * η * (1 - 2 * lam * η) *
        ppiSvrgEpochGap n m ell gradEll gradG (empiricalGrad n gradG θSnap) η
          θStar θSnap θSnap ≤
      2 / gam * (empiricalLoss n ell θSnap - empiricalLoss n ell θStar) +
        2 * (m : ℝ) * η ^ 2 * empVar (fun i ↦ gradEll i θStar - gradG i θStar) +
        2 * (m : ℝ) * η ^ 2 * empVar (fun i ↦ gradG i θStar - gradG i θSnap) := by
  have htel := ppiSvrgEpochTermDistSq_add_mul_sumGap_le hn m ell gradEll gradG
    (empiricalGrad n gradG θSnap) η (2 * η * (1 - 2 * lam * η))
    (2 * η ^ 2 * empVar (fun i ↦ gradEll i θStar - gradG i θStar) +
      2 * η ^ 2 * empVar (fun i ↦ gradG i θStar - gradG i θSnap))
    θStar θSnap θSnap fun θ ↦ by
      have h1 := empScalarMean_norm_ppiSvrgStep_sub_sq_le hn π hlam hη hconv hs hmin hg θ θSnap
      linarith
  rw [ppiSvrgEpochSumGap_eq_mul_epochGap hm] at htel
  have hqg := hstrong.half_mul_norm_sub_sq_le_of_isMin hmin θSnap
  have hdist : ‖θSnap - θStar‖ ^ 2 ≤
      2 / gam * (empiricalLoss n ell θSnap - empiricalLoss n ell θStar) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hgam]
    linarith
  linarith

/-- Divided outer-loop inequality for one epoch of Algorithm 1:
$\mathbb{E}[L_{\tilde\theta_{s+1}}^n - L_{\theta_\star}^n] \le
\frac{1}{\gamma\eta(1 - 2\lambda\eta)m}(L_{\tilde\theta_s}^n - L_{\theta_\star}^n) +
\frac{\eta}{1 - 2\lambda\eta}[\mathrm{Var}(\nabla \ell_{\theta_\star} -
\nabla g_{\theta_\star}) +
\mathrm{Var}(\nabla g_{\theta_\star} - \nabla g_{\tilde\theta_s})]$. -/
theorem ppiSvrg_outer_loop_gap_le {n m : ℕ} {Z : Type*} [DecidableEq Z] (hn : 0 < n) (hm : 0 < m)
    {lam gam η : ℝ} {ell : Fin n → E → ℝ} {gradEll gradG : Fin n → E → E} (π : Fin n → Z)
    {θStar : E} (hlam : 0 ≤ lam) (hgam : 0 < gam) (hη : 0 < η) (hstep : 0 < 1 - 2 * lam * η)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ell i))
    (hs : ∀ i : Fin n, TauCeti.HasLipschitzGrad lam (ell i) (gradEll i))
    (hstrong : StrongConvexOn univ gam (empiricalLoss n ell))
    (hmin : IsMinOn (empiricalLoss n ell) univ θStar)
    (hg : ∀ θ i, gradG i θ = condExpFin π (fun j ↦ gradEll j θ) i) (θSnap : E) :
    ppiSvrgEpochGap n m ell gradEll gradG (empiricalGrad n gradG θSnap) η θStar θSnap θSnap ≤
      1 / (gam * η * (1 - 2 * lam * η) * (m : ℝ)) *
          (empiricalLoss n ell θSnap - empiricalLoss n ell θStar) +
        η / (1 - 2 * lam * η) *
          (empVar (fun i ↦ gradEll i θStar - gradG i θStar) +
            empVar (fun i ↦ gradG i θStar - gradG i θSnap)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hdenom : 0 < 2 * (m : ℝ) * η * (1 - 2 * lam * η) := by positivity
  have houter := ppiSvrg_outer_loop_bound hn hm π hlam hgam hη.le hconv hs hstrong hmin hg θSnap
  have hterm_nonneg := ppiSvrgEpochTermDistSq_nonneg n m gradEll gradG
    (empiricalGrad n gradG θSnap) η θStar θSnap θSnap
  have hden1 : gam * η * (1 - 2 * lam * η) * (m : ℝ) ≠ 0 := by positivity
  have hstep0 : 1 - 2 * lam * η ≠ 0 := hstep.ne'
  have hc1 : 2 * (m : ℝ) * η * (1 - 2 * lam * η) *
      (1 / (gam * η * (1 - 2 * lam * η) * (m : ℝ))) = 2 / gam := by
    rw [mul_one_div, div_eq_div_iff hden1 hgam.ne']
    ring
  have hc2 : 2 * (m : ℝ) * η * (1 - 2 * lam * η) * (η / (1 - 2 * lam * η)) =
      2 * (m : ℝ) * η ^ 2 := by
    rw [mul_div_assoc', div_eq_iff hstep0]
    ring
  have hmul : 2 * (m : ℝ) * η * (1 - 2 * lam * η) *
      ppiSvrgEpochGap n m ell gradEll gradG (empiricalGrad n gradG θSnap) η θStar θSnap θSnap ≤
      2 * (m : ℝ) * η * (1 - 2 * lam * η) *
        (1 / (gam * η * (1 - 2 * lam * η) * (m : ℝ)) *
            (empiricalLoss n ell θSnap - empiricalLoss n ell θStar) +
          η / (1 - 2 * lam * η) *
            (empVar (fun i ↦ gradEll i θStar - gradG i θStar) +
              empVar (fun i ↦ gradG i θStar - gradG i θSnap))) := by
    have hrhs : 2 * (m : ℝ) * η * (1 - 2 * lam * η) *
        (1 / (gam * η * (1 - 2 * lam * η) * (m : ℝ)) *
            (empiricalLoss n ell θSnap - empiricalLoss n ell θStar) +
          η / (1 - 2 * lam * η) *
            (empVar (fun i ↦ gradEll i θStar - gradG i θStar) +
              empVar (fun i ↦ gradG i θStar - gradG i θSnap))) =
        2 / gam * (empiricalLoss n ell θSnap - empiricalLoss n ell θStar) +
          2 * (m : ℝ) * η ^ 2 * empVar (fun i ↦ gradEll i θStar - gradG i θStar) +
          2 * (m : ℝ) * η ^ 2 * empVar (fun i ↦ gradG i θStar - gradG i θSnap) := by
      rw [mul_add, ← mul_assoc, ← mul_assoc, hc1, hc2]
      ring
    linarith
  exact le_of_mul_le_mul_left hmul hdenom

/-- Variance upper bound:
$\mathrm{Var}(\nabla \ell_{\theta_\star} - \nabla \ell_{\tilde\theta_s}) \le
\mathbb{E}[\|\nabla \ell_{\theta_\star} - \nabla \ell_{\tilde\theta_s}\|_2^2] \le
2\lambda (L_{\tilde\theta_s}^n - L_{\theta_\star}^n)$. -/
theorem empVar_grad_sub_le_two_mul_sub {n : ℕ} {lam : ℝ} {ell : Fin n → E → ℝ}
    {gradEll : Fin n → E → E} {θStar : E} (hlam : 0 ≤ lam)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ell i))
    (hs : ∀ i : Fin n, TauCeti.HasLipschitzGrad lam (ell i) (gradEll i))
    (hmin : IsMinOn (empiricalLoss n ell) univ θStar) (θSnap : E) :
    empVar (fun i ↦ gradEll i θStar - gradEll i θSnap) ≤
      2 * lam * (empiricalLoss n ell θSnap - empiricalLoss n ell θStar) := by
  rw [empVar_sub_comm]
  exact (empVar_le_empSecondMoment _).trans
    (empSecondMoment_grad_sub_le_two_mul_sub hlam hconv hs hmin θSnap)

/-- Law-of-total-variance upper bound on
$\mathrm{Var}(\nabla g_{\theta_\star} - \nabla g_{\tilde\theta_s})$ retaining the negative
conditional variance term:
$\mathrm{Var}(\nabla g_{\theta_\star} - \nabla g_{\tilde\theta_s}) \le
2\lambda (L_{\tilde\theta_s}^n - L_{\theta_\star}^n) -
\mathbb{E}[\mathrm{Var}(\nabla \ell_{\theta_\star} -
\nabla \ell_{\tilde\theta_s} \mid \pi)]$. -/
theorem empVar_condExpFin_grad_sub_le {n : ℕ} {Z : Type*} [DecidableEq Z] {lam : ℝ}
    {ell : Fin n → E → ℝ} {gradEll gradG : Fin n → E → E} (π : Fin n → Z) {θStar : E}
    (hlam : 0 ≤ lam) (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ell i))
    (hs : ∀ i : Fin n, TauCeti.HasLipschitzGrad lam (ell i) (gradEll i))
    (hmin : IsMinOn (empiricalLoss n ell) univ θStar)
    (hg : ∀ θ i, gradG i θ = condExpFin π (fun j ↦ gradEll j θ) i) (θSnap : E) :
    empVar (fun i ↦ gradG i θStar - gradG i θSnap) ≤
      2 * lam * (empiricalLoss n ell θSnap - empiricalLoss n ell θStar) -
        empScalarMean (condVarFin π (fun i ↦ gradEll i θStar - gradEll i θSnap)) := by
  have hrew : (fun i ↦ gradG i θStar - gradG i θSnap) =
      condExpFin π (fun i ↦ gradEll i θStar - gradEll i θSnap) := by
    ext i
    rw [hg θStar i, hg θSnap i, ← condExpFin_sub]
  have htot := empVar_eq_empMean_condVarFin_add_empVar_condExpFin π
    (fun i ↦ gradEll i θStar - gradEll i θSnap)
  have hbound := empVar_grad_sub_le_two_mul_sub hlam hconv hs hmin θSnap
  rw [hrew]
  linarith

end EpochTelescoping

/-! ### Convergence rate parameters, multi-epoch rollout, and Theorem 5.2 -/

section ConvergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Contraction rate
$\alpha = \frac{1}{\gamma\eta(1 - 2\lambda\eta)m} + \frac{2\lambda\eta}{1 - 2\lambda\eta}$ of
PPI-SVRG and standard SVRG under $\lambda$-smoothness and $\gamma$-strong convexity. -/
def ppiSvrgAlpha (lam gam η : ℝ) (m : ℕ) : ℝ :=
  1 / (gam * η * (1 - 2 * lam * η) * (m : ℝ)) + 2 * lam * η / (1 - 2 * lam * η)

/-- Defining formula for `ppiSvrgAlpha`. -/
theorem ppiSvrgAlpha_def (lam gam η : ℝ) (m : ℕ) :
    ppiSvrgAlpha lam gam η m =
      1 / (gam * η * (1 - 2 * lam * η) * (m : ℝ)) + 2 * lam * η / (1 - 2 * lam * η) := by rfl

/-- Prediction-uncertainty step factor $\beta = \frac{\eta}{1 - 2\lambda\eta}$ of PPI-SVRG. -/
def ppiSvrgBeta (lam η : ℝ) : ℝ :=
  η / (1 - 2 * lam * η)

/-- Defining formula for `ppiSvrgBeta`. -/
theorem ppiSvrgBeta_def (lam η : ℝ) :
    ppiSvrgBeta lam η = η / (1 - 2 * lam * η) := by rfl

/-- Algebraic relation $\alpha = \frac{1}{\gamma\eta(1 - 2\lambda\eta)m} + 2\lambda\beta$. -/
theorem ppiSvrgAlpha_eq_add_two_mul_beta (lam gam η : ℝ) (m : ℕ) :
    ppiSvrgAlpha lam gam η m =
      1 / (gam * η * (1 - 2 * lam * η) * (m : ℝ)) + 2 * lam * ppiSvrgBeta lam η := by
  rw [ppiSvrgAlpha, ppiSvrgBeta]
  ring

/-- Nonnegativity of `ppiSvrgAlpha` for `0 ≤ lam`, `0 < gam`, `0 < η`, `0 < 1 - 2 * lam * η`. -/
theorem ppiSvrgAlpha_nonneg {lam gam η : ℝ} {m : ℕ} (hlam : 0 ≤ lam) (hgam : 0 < gam)
    (hη : 0 < η) (hstep : 0 < 1 - 2 * lam * η) :
    0 ≤ ppiSvrgAlpha lam gam η m := by
  rw [ppiSvrgAlpha]
  positivity

/-- Strict positivity of `ppiSvrgBeta` for `0 < η` and `0 < 1 - 2 * lam * η`. -/
theorem ppiSvrgBeta_pos {lam η : ℝ} (hη : 0 < η) (hstep : 0 < 1 - 2 * lam * η) :
    0 < ppiSvrgBeta lam η :=
  div_pos hη hstep

/-- Sharp one-epoch contraction inequality (Appendix A lines 120–124) retaining the negative
conditional variance term:
$\mathbb{E}[L_{\tilde\theta_{s+1}}^n - L_{\theta_\star}^n] \le
\alpha (L_{\tilde\theta_s}^n - L_{\theta_\star}^n) +
\beta \mathbb{E}[\mathrm{Var}(\nabla \ell_{\theta_\star} \mid \pi)] -
\beta \mathbb{E}[\mathrm{Var}(\nabla \ell_{\theta_\star} -
\nabla \ell_{\tilde\theta_s} \mid \pi)]$. -/
theorem ppiSvrg_one_epoch_sub_condVar_le {n m : ℕ} {Z : Type*} [DecidableEq Z]
    (hn : 0 < n) (hm : 0 < m) {lam gam η : ℝ} {ell : Fin n → E → ℝ}
    {gradEll gradG : Fin n → E → E} (π : Fin n → Z) {θStar : E}
    (hlam : 0 ≤ lam) (hgam : 0 < gam) (hη : 0 < η) (hstep : 0 < 1 - 2 * lam * η)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ell i))
    (hs : ∀ i : Fin n, TauCeti.HasLipschitzGrad lam (ell i) (gradEll i))
    (hstrong : StrongConvexOn univ gam (empiricalLoss n ell))
    (hmin : IsMinOn (empiricalLoss n ell) univ θStar)
    (hg : ∀ θ i, gradG i θ = condExpFin π (fun j ↦ gradEll j θ) i) (θSnap : E) :
    ppiSvrgEpochGap n m ell gradEll gradG (empiricalGrad n gradG θSnap) η θStar θSnap θSnap ≤
      ppiSvrgAlpha lam gam η m * (empiricalLoss n ell θSnap - empiricalLoss n ell θStar) +
        ppiSvrgBeta lam η * empScalarMean (condVarFin π (fun i ↦ gradEll i θStar)) -
        ppiSvrgBeta lam η *
          empScalarMean (condVarFin π (fun i ↦ gradEll i θStar - gradEll i θSnap)) := by
  have h1 := ppiSvrg_outer_loop_gap_le hn hm π hlam hgam hη hstep hconv hs hstrong hmin hg θSnap
  have h2 : empVar (fun i ↦ gradEll i θStar - gradG i θStar) =
      empScalarMean (condVarFin π (fun i ↦ gradEll i θStar)) := by
    have hrew : (fun i ↦ gradEll i θStar - gradG i θStar) =
        (fun i ↦ gradEll i θStar - condExpFin π (fun j ↦ gradEll j θStar) i) := by
      ext i
      rw [hg θStar i]
    rw [hrew, empVar_sub_condExpFin_eq_empScalarMean_condVarFin]
  have h3 := empVar_condExpFin_grad_sub_le π hlam hconv hs hmin hg θSnap
  have hbeta : 0 ≤ η / (1 - 2 * lam * η) := (div_pos hη hstep).le
  have hmul := mul_le_mul_of_nonneg_left h3 hbeta
  rw [h2, mul_add] at h1
  have hrhs_eq : ppiSvrgAlpha lam gam η m *
        (empiricalLoss n ell θSnap - empiricalLoss n ell θStar) +
      ppiSvrgBeta lam η * empScalarMean (condVarFin π (fun i ↦ gradEll i θStar)) -
      ppiSvrgBeta lam η *
        empScalarMean (condVarFin π (fun i ↦ gradEll i θStar - gradEll i θSnap)) =
      1 / (gam * η * (1 - 2 * lam * η) * (m : ℝ)) *
        (empiricalLoss n ell θSnap - empiricalLoss n ell θStar) +
      η / (1 - 2 * lam * η) * empScalarMean (condVarFin π (fun i ↦ gradEll i θStar)) +
      η / (1 - 2 * lam * η) *
        (2 * lam * (empiricalLoss n ell θSnap - empiricalLoss n ell θStar) -
          empScalarMean (condVarFin π (fun i ↦ gradEll i θStar - gradEll i θSnap))) := by
    rw [ppiSvrgAlpha_eq_add_two_mul_beta, ppiSvrgBeta]
    ring
  rw [hrhs_eq]
  linarith

/-- One-epoch linear contraction inequality for Algorithm 1 (`PPI-SVRG`):
$\mathbb{E}[L_{\tilde\theta_{s+1}}^n - L_{\theta_\star}^n] \le
\alpha (L_{\tilde\theta_s}^n - L_{\theta_\star}^n) +
\beta \mathbb{E}[\mathrm{Var}(\nabla \ell_{\theta_\star} \mid \pi)]$. -/
theorem ppiSvrg_one_epoch_le {n m : ℕ} {Z : Type*} [DecidableEq Z]
    (hn : 0 < n) (hm : 0 < m) {lam gam η : ℝ} {ell : Fin n → E → ℝ}
    {gradEll gradG : Fin n → E → E} (π : Fin n → Z) {θStar : E}
    (hlam : 0 ≤ lam) (hgam : 0 < gam) (hη : 0 < η) (hstep : 0 < 1 - 2 * lam * η)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ell i))
    (hs : ∀ i : Fin n, TauCeti.HasLipschitzGrad lam (ell i) (gradEll i))
    (hstrong : StrongConvexOn univ gam (empiricalLoss n ell))
    (hmin : IsMinOn (empiricalLoss n ell) univ θStar)
    (hg : ∀ θ i, gradG i θ = condExpFin π (fun j ↦ gradEll j θ) i) (θSnap : E) :
    ppiSvrgEpochGap n m ell gradEll gradG (empiricalGrad n gradG θSnap) η θStar θSnap θSnap ≤
      ppiSvrgAlpha lam gam η m * (empiricalLoss n ell θSnap - empiricalLoss n ell θStar) +
        ppiSvrgBeta lam η * empScalarMean (condVarFin π (fun i ↦ gradEll i θStar)) := by
  have h1 := ppiSvrg_one_epoch_sub_condVar_le hn hm π hlam hgam hη hstep hconv hs hstrong
    hmin hg θSnap
  have hnonneg : 0 ≤ ppiSvrgBeta lam η *
      empScalarMean (condVarFin π (fun i ↦ gradEll i θStar - gradEll i θSnap)) :=
    mul_nonneg (ppiSvrgBeta_pos hη hstep).le
      (empScalarMean_nonneg (condVarFin_nonneg π _))
  linarith

/-- Multi-epoch snapshot trajectory $\tilde\theta_s$ of Algorithm 1
with an arbitrary snapshot-anchor map `μSnapFn : E → E` (e.g., the pooled anchor
`ppiSnapGrad (N + n) gradGAll` of Algorithm 1 line 79, or the exact-expectation anchor
`empiricalGrad n gradG` of Appendix A). -/
def ppiSvrgMultiSnapWithAnchor (n m : ℕ) (gradEll gradG : Fin n → E → E) (μSnapFn : E → E)
    (η : ℝ) (θ₀ : E) : ∀ {s : ℕ}, (Fin s → (Fin m → Fin n) × Fin m) → E
  | 0, _ => θ₀
  | s + 1, Ω =>
    let θPrev := ppiSvrgMultiSnapWithAnchor n m gradEll gradG μSnapFn η θ₀ (Ω ∘ Fin.castSucc)
    let stepChoice := Ω (Fin.last s)
    ppiSvrgPath n gradEll gradG (μSnapFn θPrev) η θPrev θPrev
      stepChoice.1 (Fin.castSucc stepChoice.2)

/-- At `s = 0` epochs, `ppiSvrgMultiSnapWithAnchor` equals `θ₀`. -/
@[simp, grind =]
theorem ppiSvrgMultiSnapWithAnchor_zero (n m : ℕ) (gradEll gradG : Fin n → E → E)
    (μSnapFn : E → E) (η : ℝ) (θ₀ : E) (Ω : Fin 0 → (Fin m → Fin n) × Fin m) :
    ppiSvrgMultiSnapWithAnchor n m gradEll gradG μSnapFn η θ₀ Ω = θ₀ := by rfl

/-- Multi-epoch expected suboptimality gap
$\mathbb{E}[L_{\tilde\theta_s}^n - L_{\theta_\star}^n]$ of Algorithm 1 with arbitrary snapshot
anchor `μSnapFn : E → E`. -/
def ppiSvrgMultiEpochGapWithAnchor (n m : ℕ) (ell : Fin n → E → ℝ)
    (gradEll gradG : Fin n → E → E) (μSnapFn : E → E) (η : ℝ) (θStar θ₀ : E) (s : ℕ) : ℝ :=
  (((m * n ^ m : ℕ) : ℝ) ^ s)⁻¹ *
    ∑ Ω : Fin s → (Fin m → Fin n) × Fin m,
      (empiricalLoss n ell (ppiSvrgMultiSnapWithAnchor n m gradEll gradG μSnapFn η θ₀ Ω) -
        empiricalLoss n ell θStar)

/-- Defining formula for `ppiSvrgMultiEpochGapWithAnchor`. -/
theorem ppiSvrgMultiEpochGapWithAnchor_def (n m : ℕ) (ell : Fin n → E → ℝ)
    (gradEll gradG : Fin n → E → E) (μSnapFn : E → E) (η : ℝ) (θStar θ₀ : E) (s : ℕ) :
    ppiSvrgMultiEpochGapWithAnchor n m ell gradEll gradG μSnapFn η θStar θ₀ s =
      (((m * n ^ m : ℕ) : ℝ) ^ s)⁻¹ *
        ∑ Ω : Fin s → (Fin m → Fin n) × Fin m,
          (empiricalLoss n ell (ppiSvrgMultiSnapWithAnchor n m gradEll gradG μSnapFn η θ₀ Ω) -
            empiricalLoss n ell θStar) := by rfl

/-- At `s = 0` epochs, `ppiSvrgMultiEpochGapWithAnchor` equals the initial suboptimality gap
$L_{\theta_0}^n - L_{\theta_\star}^n$. -/
@[simp, grind =]
theorem ppiSvrgMultiEpochGapWithAnchor_zero (n m : ℕ) (ell : Fin n → E → ℝ)
    (gradEll gradG : Fin n → E → E) (μSnapFn : E → E) (η : ℝ) (θStar θ₀ : E) :
    ppiSvrgMultiEpochGapWithAnchor n m ell gradEll gradG μSnapFn η θStar θ₀ 0 =
      empiricalLoss n ell θ₀ - empiricalLoss n ell θStar := by
  simp [ppiSvrgMultiEpochGapWithAnchor]

/-- One-step outer-epoch conditioning identity for `ppiSvrgMultiEpochGapWithAnchor`. -/
theorem ppiSvrgMultiEpochGapWithAnchor_succ (n m : ℕ) (ell : Fin n → E → ℝ)
    (gradEll gradG : Fin n → E → E) (μSnapFn : E → E) (η : ℝ) (θStar θ₀ : E) (s : ℕ) :
    ppiSvrgMultiEpochGapWithAnchor n m ell gradEll gradG μSnapFn η θStar θ₀ (s + 1) =
      (((m * n ^ m : ℕ) : ℝ) ^ s)⁻¹ *
        ∑ Ω₀ : Fin s → (Fin m → Fin n) × Fin m,
          ppiSvrgEpochGap n m ell gradEll gradG
            (μSnapFn (ppiSvrgMultiSnapWithAnchor n m gradEll gradG μSnapFn η θ₀ Ω₀)) η
            θStar (ppiSvrgMultiSnapWithAnchor n m gradEll gradG μSnapFn η θ₀ Ω₀)
            (ppiSvrgMultiSnapWithAnchor n m gradEll gradG μSnapFn η θ₀ Ω₀) := by
  rw [ppiSvrgMultiEpochGapWithAnchor]
  have heq := (Equiv.sum_comp
    (Fin.snocEquiv (fun _ : Fin (s + 1) ↦ (Fin m → Fin n) × Fin m))
    (fun Ω : Fin (s + 1) → (Fin m → Fin n) × Fin m ↦
      empiricalLoss n ell (ppiSvrgMultiSnapWithAnchor n m gradEll gradG μSnapFn η θ₀ Ω) -
        empiricalLoss n ell θStar)).symm
  rw [heq, Fintype.sum_prod_type, sum_comm]
  have hinner : ∀ Ω₀ : Fin s → (Fin m → Fin n) × Fin m,
      ((m * n ^ m : ℕ) : ℝ)⁻¹ *
        ∑ c : (Fin m → Fin n) × Fin m,
          (empiricalLoss n ell
            (ppiSvrgMultiSnapWithAnchor n m gradEll gradG μSnapFn η θ₀ (Fin.snoc Ω₀ c)) -
            empiricalLoss n ell θStar) =
        ppiSvrgEpochGap n m ell gradEll gradG
          (μSnapFn (ppiSvrgMultiSnapWithAnchor n m gradEll gradG μSnapFn η θ₀ Ω₀)) η
          θStar (ppiSvrgMultiSnapWithAnchor n m gradEll gradG μSnapFn η θ₀ Ω₀)
          (ppiSvrgMultiSnapWithAnchor n m gradEll gradG μSnapFn η θ₀ Ω₀) := by
    intro Ω₀
    have hcomp : ∀ c : (Fin m → Fin n) × Fin m, Fin.snoc Ω₀ c ∘ Fin.castSucc = Ω₀ := by
      intro c
      funext i
      simp [Function.comp_apply]
    rw [Fintype.sum_prod_type]
    simp only [ppiSvrgMultiSnapWithAnchor, hcomp, Fin.snoc_last, ppiSvrgEpochGap,
      ppiSvrgEpochSumGap, Nat.cast_mul, Nat.cast_pow, mul_inv, mul_assoc]
  rw [pow_succ, mul_inv, mul_assoc, mul_sum]
  refine congrArg (((((m * n ^ m : ℕ) : ℝ) ^ s)⁻¹) * ·) (sum_congr rfl fun Ω₀ _ ↦ hinner Ω₀)

/-- Concrete multi-epoch snapshot trajectory $\tilde\theta_s$ of Algorithm 1
with the exact-expectation snapshot anchor $\tilde\mu_s = \mathbb{E}_i[\nabla g_{\tilde\theta_s}]$
analyzed in Appendix A. -/
def ppiSvrgMultiSnap (n m : ℕ) (gradEll gradG : Fin n → E → E) (η : ℝ) (θ₀ : E)
    {s : ℕ} (Ω : Fin s → (Fin m → Fin n) × Fin m) : E :=
  ppiSvrgMultiSnapWithAnchor n m gradEll gradG (empiricalGrad n gradG) η θ₀ Ω

/-- At `s = 0` epochs, `ppiSvrgMultiSnap` is the initial snapshot `θ₀`. -/
@[simp, grind =]
theorem ppiSvrgMultiSnap_zero (n m : ℕ) (gradEll gradG : Fin n → E → E) (η : ℝ) (θ₀ : E)
    (Ω : Fin 0 → (Fin m → Fin n) × Fin m) :
    ppiSvrgMultiSnap n m gradEll gradG η θ₀ Ω = θ₀ := by rfl

/-- Exact multi-epoch expected suboptimality gap
$\mathbb{E}[L_{\tilde\theta_s}^n - L_{\theta_\star}^n]$ of Algorithm 1 with the exact-expectation
anchor analyzed in Theorem 5.2 and Appendix A. -/
def ppiSvrgMultiEpochGap (n m : ℕ) (ell : Fin n → E → ℝ) (gradEll gradG : Fin n → E → E)
    (η : ℝ) (θStar θ₀ : E) (s : ℕ) : ℝ :=
  ppiSvrgMultiEpochGapWithAnchor n m ell gradEll gradG (empiricalGrad n gradG) η θStar θ₀ s

/-- Defining formula for `ppiSvrgMultiEpochGap`. -/
theorem ppiSvrgMultiEpochGap_def (n m : ℕ) (ell : Fin n → E → ℝ) (gradEll gradG : Fin n → E → E)
    (η : ℝ) (θStar θ₀ : E) (s : ℕ) :
    ppiSvrgMultiEpochGap n m ell gradEll gradG η θStar θ₀ s =
      ppiSvrgMultiEpochGapWithAnchor n m ell gradEll gradG (empiricalGrad n gradG)
        η θStar θ₀ s := by rfl

/-- At `s = 0` epochs, `ppiSvrgMultiEpochGap` equals $L_{\theta_0}^n - L_{\theta_\star}^n$. -/
@[simp, grind =]
theorem ppiSvrgMultiEpochGap_zero (n m : ℕ) (ell : Fin n → E → ℝ) (gradEll gradG : Fin n → E → E)
    (η : ℝ) (θStar θ₀ : E) :
    ppiSvrgMultiEpochGap n m ell gradEll gradG η θStar θ₀ 0 =
      empiricalLoss n ell θ₀ - empiricalLoss n ell θStar :=
  ppiSvrgMultiEpochGapWithAnchor_zero n m ell gradEll gradG (empiricalGrad n gradG) η θStar θ₀

/-- One-step outer-epoch conditioning identity for `ppiSvrgMultiEpochGap`. -/
theorem ppiSvrgMultiEpochGap_succ (n m : ℕ) (ell : Fin n → E → ℝ) (gradEll gradG : Fin n → E → E)
    (η : ℝ) (θStar θ₀ : E) (s : ℕ) :
    ppiSvrgMultiEpochGap n m ell gradEll gradG η θStar θ₀ (s + 1) =
      (((m * n ^ m : ℕ) : ℝ) ^ s)⁻¹ *
        ∑ Ω₀ : Fin s → (Fin m → Fin n) × Fin m,
          ppiSvrgEpochGap n m ell gradEll gradG
            (empiricalGrad n gradG (ppiSvrgMultiSnap n m gradEll gradG η θ₀ Ω₀)) η
            θStar (ppiSvrgMultiSnap n m gradEll gradG η θ₀ Ω₀)
            (ppiSvrgMultiSnap n m gradEll gradG η θ₀ Ω₀) :=
  ppiSvrgMultiEpochGapWithAnchor_succ n m ell gradEll gradG (empiricalGrad n gradG) η θStar θ₀ s

/-- General affine recurrence bound: if $e_{s+1} \le \alpha e_s + c$ with $0 \le \alpha \ne 1$,
then $e_s \le \alpha^s e_0 + c \frac{1 - \alpha^s}{1 - \alpha}$. -/
theorem affine_recurrence_le {e : ℕ → ℝ} {α c : ℝ} (hα_nonneg : 0 ≤ α) (hα_ne : α ≠ 1)
    (hrec : ∀ s : ℕ, e (s + 1) ≤ α * e s + c) (s : ℕ) :
    e s ≤ α ^ s * e 0 + c * ((1 - α ^ s) / (1 - α)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 : 1 - α ≠ 0 := sub_ne_zero.2 hα_ne.symm
    have hmul := mul_le_mul_of_nonneg_left ih hα_nonneg
    have halg : α * (α ^ s * e 0 + c * ((1 - α ^ s) / (1 - α))) + c =
        α ^ (s + 1) * e 0 + c * ((1 - α ^ (s + 1)) / (1 - α)) := by
      rw [pow_succ']
      field_simp
      ring
    linarith [hrec s]

/-- **Convergence of PPI-SVRG** for any
epoch-expectation sequence satisfying the single-epoch contraction recurrence. -/
theorem ppiSvrg_convergence_rec {e : ℕ → ℝ} {lam gam η condVarStar : ℝ} {m : ℕ}
    (hlam : 0 ≤ lam) (hgam : 0 < gam) (hη : 0 < η) (hstep : 0 < 1 - 2 * lam * η)
    (hα_lt : ppiSvrgAlpha lam gam η m < 1)
    (hrec : ∀ s : ℕ,
      e (s + 1) ≤ ppiSvrgAlpha lam gam η m * e s + ppiSvrgBeta lam η * condVarStar) (s : ℕ) :
    e s ≤ ppiSvrgAlpha lam gam η m ^ s * e 0 +
      ppiSvrgBeta lam η * ((1 - ppiSvrgAlpha lam gam η m ^ s) / (1 - ppiSvrgAlpha lam gam η m)) *
        condVarStar := by
  have h := affine_recurrence_le (ppiSvrgAlpha_nonneg hlam hgam hη hstep) hα_lt.ne hrec s
  linarith

/-- **Convergence of PPI-SVRG** on the
concrete multi-epoch rollout `ppiSvrgMultiSnap` of Algorithm 1 with exact-expectation anchor:
for convex $\lambda$-smooth component losses $\ell_i$, $\gamma$-strongly convex empirical loss
$L^n$, and conditional-expectation auxiliary gradients
$\nabla g_\theta = \mathbb{E}[\nabla \ell_\theta \mid \pi]$, after $s$ epochs from initial
parameter $\tilde\theta_0$:
$\mathbb{E}[L_{\tilde\theta_s}^n - L_{\theta_\star}^n] \le
\alpha^s (L_{\tilde\theta_0}^n - L_{\theta_\star}^n) +
\beta \frac{1 - \alpha^s}{1 - \alpha}
\mathbb{E}[\mathrm{Var}(\nabla_\theta \ell_{\theta_\star}(X^i, Y^i) \mid X^i, F^i)]$. -/
theorem ppiSvrg_convergence {n m : ℕ} {Z : Type*} [DecidableEq Z] (hn : 0 < n) (hm : 0 < m)
    {lam gam η : ℝ} {ell : Fin n → E → ℝ} {gradEll gradG : Fin n → E → E} (π : Fin n → Z)
    {θStar : E} (hlam : 0 ≤ lam) (hgam : 0 < gam) (hη : 0 < η) (hstep : 0 < 1 - 2 * lam * η)
    (hα_lt : ppiSvrgAlpha lam gam η m < 1)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ell i))
    (hs : ∀ i : Fin n, TauCeti.HasLipschitzGrad lam (ell i) (gradEll i))
    (hstrong : StrongConvexOn univ gam (empiricalLoss n ell))
    (hmin : IsMinOn (empiricalLoss n ell) univ θStar)
    (hg : ∀ θ i, gradG i θ = condExpFin π (fun j ↦ gradEll j θ) i) (θ₀ : E) (s : ℕ) :
    ppiSvrgMultiEpochGap n m ell gradEll gradG η θStar θ₀ s ≤
      ppiSvrgAlpha lam gam η m ^ s * (empiricalLoss n ell θ₀ - empiricalLoss n ell θStar) +
        ppiSvrgBeta lam η *
          ((1 - ppiSvrgAlpha lam gam η m ^ s) / (1 - ppiSvrgAlpha lam gam η m)) *
          empScalarMean (condVarFin π (fun i ↦ gradEll i θStar)) := by
  have hrec : ∀ k : ℕ,
      ppiSvrgMultiEpochGap n m ell gradEll gradG η θStar θ₀ (k + 1) ≤
        ppiSvrgAlpha lam gam η m * ppiSvrgMultiEpochGap n m ell gradEll gradG η θStar θ₀ k +
          ppiSvrgBeta lam η * empScalarMean (condVarFin π (fun i ↦ gradEll i θStar)) := by
    intro k
    rw [ppiSvrgMultiEpochGap_succ]
    have hcard_pos : (0 : ℝ) < ((m * n ^ m : ℕ) : ℝ) ^ k :=
      pow_pos (Nat.cast_pos.2 (Nat.mul_pos hm (Nat.pow_pos hn))) k
    have hsum_le : ∑ Ω₀ : Fin k → (Fin m → Fin n) × Fin m,
        ppiSvrgEpochGap n m ell gradEll gradG
          (empiricalGrad n gradG (ppiSvrgMultiSnap n m gradEll gradG η θ₀ Ω₀)) η
          θStar (ppiSvrgMultiSnap n m gradEll gradG η θ₀ Ω₀)
          (ppiSvrgMultiSnap n m gradEll gradG η θ₀ Ω₀) ≤
        ∑ Ω₀ : Fin k → (Fin m → Fin n) × Fin m,
          (ppiSvrgAlpha lam gam η m *
            (empiricalLoss n ell (ppiSvrgMultiSnap n m gradEll gradG η θ₀ Ω₀) -
              empiricalLoss n ell θStar) +
            ppiSvrgBeta lam η * empScalarMean (condVarFin π (fun i ↦ gradEll i θStar))) :=
      sum_le_sum fun Ω₀ _ ↦ ppiSvrg_one_epoch_le hn hm π hlam hgam hη hstep hconv hs hstrong hmin
        hg (ppiSvrgMultiSnap n m gradEll gradG η θ₀ Ω₀)
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hcard_pos.le)
    have hrhs : (((m * n ^ m : ℕ) : ℝ) ^ k)⁻¹ *
        ∑ Ω₀ : Fin k → (Fin m → Fin n) × Fin m,
          (ppiSvrgAlpha lam gam η m *
            (empiricalLoss n ell (ppiSvrgMultiSnap n m gradEll gradG η θ₀ Ω₀) -
              empiricalLoss n ell θStar) +
            ppiSvrgBeta lam η * empScalarMean (condVarFin π (fun i ↦ gradEll i θStar))) =
        ppiSvrgAlpha lam gam η m * ppiSvrgMultiEpochGap n m ell gradEll gradG η θStar θ₀ k +
          ppiSvrgBeta lam η * empScalarMean (condVarFin π (fun i ↦ gradEll i θStar)) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, mul_add]
      simp only [card_univ, Fintype.card_pi, prod_const, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul]
      have hcard_eq : (((n ^ m * m) ^ k : ℕ) : ℝ) = ((m * n ^ m : ℕ) : ℝ) ^ k := by
        push_cast
        ring
      rw [hcard_eq, inv_mul_cancel_left₀ hcard_pos.ne', ppiSvrgMultiEpochGap,
        ppiSvrgMultiEpochGapWithAnchor, mul_left_comm]
      simp only [ppiSvrgMultiSnap]
    exact hmul.trans_eq hrhs
  simpa [ppiSvrgMultiEpochGap_zero] using
    ppiSvrg_convergence_rec hlam hgam hη hstep hα_lt hrec s

/-- **Perfect-Prediction SVRG Recovery** (`\label{rem:extreme}` and Section 5.1 lines 29–37):
when $(X^i, F^i)$ determines $\nabla_\theta \ell_{\theta_\star}(X^i, Y^i)$ (in particular when
$F = Y$), the conditional variance vanishes and the PPI-SVRG convergence bound reduces to the
exact standard SVRG rate $\mathbb{E}[L_{\tilde\theta_s}^n - L_{\theta_\star}^n] \le
\alpha^s (L_{\tilde\theta_0}^n - L_{\theta_\star}^n)$. -/
theorem ppiSvrg_convergence_of_perfect_predictions {n m : ℕ} {Z : Type*} [DecidableEq Z]
    (hn : 0 < n) (hm : 0 < m) {lam gam η : ℝ} {ell : Fin n → E → ℝ}
    {gradEll gradG : Fin n → E → E} (π : Fin n → Z) {θStar : E}
    (hlam : 0 ≤ lam) (hgam : 0 < gam) (hη : 0 < η) (hstep : 0 < 1 - 2 * lam * η)
    (hα_lt : ppiSvrgAlpha lam gam η m < 1)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ell i))
    (hs : ∀ i : Fin n, TauCeti.HasLipschitzGrad lam (ell i) (gradEll i))
    (hstrong : StrongConvexOn univ gam (empiricalLoss n ell))
    (hmin : IsMinOn (empiricalLoss n ell) univ θStar)
    (hg : ∀ θ i, gradG i θ = condExpFin π (fun j ↦ gradEll j θ) i)
    (hperf : ∀ i j : Fin n, π i = π j → gradEll i θStar = gradEll j θStar) (θ₀ : E) (s : ℕ) :
    ppiSvrgMultiEpochGap n m ell gradEll gradG η θStar θ₀ s ≤
      ppiSvrgAlpha lam gam η m ^ s * (empiricalLoss n ell θ₀ - empiricalLoss n ell θStar) := by
  have hconv_bound := ppiSvrg_convergence hn hm π hlam hgam hη hstep hα_lt hconv hs hstrong
    hmin hg θ₀ s
  rw [empScalarMean_condVarFin_eq_zero_of_const_on_fibers π _ hperf, mul_zero,
    add_zero] at hconv_bound
  exact hconv_bound

/-- **Uninformative-Prediction Reduction**: when predictions $F$ are
conditionally uninformative given $X$ ($\mathbb{E}[\nabla \ell_{\theta_\star} \mid X, F] =
\mathbb{E}[\nabla \ell_{\theta_\star} \mid X]$), the prediction-uncertainty floor in PPI-SVRG
equals the feature-only conditional variance floor
$\beta \frac{1 - \alpha^s}{1 - \alpha}
\mathbb{E}[\mathrm{Var}(\nabla \ell_{\theta_\star} \mid X)]$. -/
theorem ppiSvrg_convergence_of_uninformative_predictions {n m : ℕ} {Z₁ Z₂ : Type*}
    [DecidableEq Z₁] [DecidableEq Z₂] (hn : 0 < n) (hm : 0 < m) {lam gam η : ℝ}
    {ell : Fin n → E → ℝ} {gradEll gradG : Fin n → E → E} (π₁ : Fin n → Z₁) (h : Z₁ → Z₂)
    {θStar : E} (hlam : 0 ≤ lam) (hgam : 0 < gam) (hη : 0 < η) (hstep : 0 < 1 - 2 * lam * η)
    (hα_lt : ppiSvrgAlpha lam gam η m < 1)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ell i))
    (hs : ∀ i : Fin n, TauCeti.HasLipschitzGrad lam (ell i) (gradEll i))
    (hstrong : StrongConvexOn univ gam (empiricalLoss n ell))
    (hmin : IsMinOn (empiricalLoss n ell) univ θStar)
    (hg : ∀ θ i, gradG i θ = condExpFin π₁ (fun j ↦ gradEll j θ) i)
    (huninf : ∀ i : Fin n,
      condExpFin π₁ (fun j ↦ gradEll j θStar) i =
        condExpFin (h ∘ π₁) (fun j ↦ gradEll j θStar) i)
    (θ₀ : E) (s : ℕ) :
    ppiSvrgMultiEpochGap n m ell gradEll gradG η θStar θ₀ s ≤
      ppiSvrgAlpha lam gam η m ^ s * (empiricalLoss n ell θ₀ - empiricalLoss n ell θStar) +
        ppiSvrgBeta lam η *
          ((1 - ppiSvrgAlpha lam gam η m ^ s) / (1 - ppiSvrgAlpha lam gam η m)) *
          empScalarMean (condVarFin (h ∘ π₁) (fun i ↦ gradEll i θStar)) := by
  rw [← empMean_condVarFin_eq_of_uninformative π₁ h _ huninf]
  exact ppiSvrg_convergence hn hm π₁ hlam hgam hη hstep hα_lt hconv hs hstrong hmin hg θ₀ s

/-- Uniform upper bound by the unconditioned feature variance: for any predictor $F$ refining
$X$ (`π_X = h ∘ π_{X, F}`), the
PPI-SVRG error floor is never larger than the feature-only error floor. -/
theorem ppiSvrg_error_floor_le_feature_floor {n : ℕ} {Z₁ Z₂ : Type*}
    [DecidableEq Z₁] [DecidableEq Z₂] {lam gam η : ℝ} {m : ℕ} (π₁ : Fin n → Z₁) (h : Z₁ → Z₂)
    (gradEllStar : Fin n → E) (hlam : 0 ≤ lam) (hgam : 0 < gam) (hη : 0 < η)
    (hstep : 0 < 1 - 2 * lam * η) (hα_lt : ppiSvrgAlpha lam gam η m < 1) (s : ℕ) :
    ppiSvrgBeta lam η *
        ((1 - ppiSvrgAlpha lam gam η m ^ s) / (1 - ppiSvrgAlpha lam gam η m)) *
        empScalarMean (condVarFin π₁ gradEllStar) ≤
      ppiSvrgBeta lam η *
        ((1 - ppiSvrgAlpha lam gam η m ^ s) / (1 - ppiSvrgAlpha lam gam η m)) *
        empScalarMean (condVarFin (h ∘ π₁) gradEllStar) := by
  have hα0 : 0 ≤ ppiSvrgAlpha lam gam η m := ppiSvrgAlpha_nonneg hlam hgam hη hstep
  have hpow : ppiSvrgAlpha lam gam η m ^ s ≤ 1 := pow_le_one₀ hα0 hα_lt.le
  have hcoeff : 0 ≤ ppiSvrgBeta lam η *
      ((1 - ppiSvrgAlpha lam gam η m ^ s) / (1 - ppiSvrgAlpha lam gam η m)) :=
    mul_nonneg (ppiSvrgBeta_pos hη hstep).le
      (div_nonneg (sub_nonneg.2 hpow) (sub_nonneg.2 hα_lt.le))
  exact mul_le_mul_of_nonneg_left (empMean_condVarFin_le_of_comp π₁ h gradEllStar) hcoeff

end ConvergenceTheorem

/-! ### Concrete intended-domain non-vacuity witness -/

section NonVacuity

private lemma strongConvexOn_half_sub_sq (c : ℝ) :
    StrongConvexOn univ (1 : ℝ) (fun θ : ℝ ↦ (1 / 2 : ℝ) * (θ - c) ^ 2) := by
  refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
  simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  linarith

private lemma convexOn_half_sub_sq (c : ℝ) :
    ConvexOn ℝ univ (fun θ : ℝ ↦ (1 / 2 : ℝ) * (θ - c) ^ 2) := by
  refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
  have hsc := (strongConvexOn_half_sub_sq c).2 (mem_univ x) (mem_univ z) ha hb hab
  simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul] at hsc ⊢
  have hnonneg : 0 ≤ a * b * (1 / 2 * (x - z) ^ 2) := by positivity
  linarith

private lemma hasLipschitzGrad_half_sub_sq (c : ℝ) :
    TauCeti.HasLipschitzGrad (1 : ℝ) (fun θ : ℝ ↦ (1 / 2 : ℝ) * (θ - c) ^ 2)
      (fun θ : ℝ ↦ θ - c) := by
  refine ⟨zero_le_one, fun θ ↦ ?_, fun x z ↦ ?_⟩
  · have h1 : HasFDerivAt (fun t : ℝ ↦ t - c) (ContinuousLinearMap.id ℝ ℝ) θ :=
      (hasFDerivAt_id θ).sub_const c
    have h2 := (h1.fun_mul h1).const_mul (1 / 2 : ℝ)
    have hfun : (fun t : ℝ ↦ (1 / 2 : ℝ) * ((t - c) * (t - c))) =
        (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - c) ^ 2) := by
      ext t; ring
    have hlin : (1 / 2 : ℝ) • ((θ - c) • ContinuousLinearMap.id ℝ ℝ +
        (θ - c) • ContinuousLinearMap.id ℝ ℝ) = innerSL ℝ (θ - c) := by
      ext; simp [innerSL_apply_apply]; ring
    rw [hfun, hlin] at h2
    exact h2
  · simp only [sub_sub_sub_cancel_right, one_mul, le_refl]

/-- Concrete non-vacuity witness for `ppiSvrg_convergence` on a genuine 2-sample strongly convex
quadratic problem $\ell_0(\theta) = \frac{1}{2}(\theta - 1)^2$,
$\ell_1(\theta) = \frac{1}{2}(\theta + 1)^2$ with $\lambda = \gamma = 1$, $\theta_\star = 0$,
step size $\eta = \frac{1}{6}$, inner loop length $m = 20$, and contraction rate
$\alpha = \frac{29}{40} < 1$. -/
theorem exists_ppiSvrg_strongConvex_witness :
    ∃ (ell : Fin 2 → ℝ → ℝ) (gradEll : Fin 2 → ℝ → ℝ) (lam gam η : ℝ) (m : ℕ) (θStar : ℝ),
      0 < (2 : ℕ) ∧ 0 < m ∧ 0 < lam ∧ 0 < gam ∧ 0 < η ∧ 0 < 1 - 2 * lam * η ∧
      ppiSvrgAlpha lam gam η m < 1 ∧
      (∀ i : Fin 2, ConvexOn ℝ univ (ell i)) ∧
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad lam (ell i) (gradEll i)) ∧
      StrongConvexOn univ gam (empiricalLoss 2 ell) ∧
      IsMinOn (empiricalLoss 2 ell) univ θStar ∧
      gradEll 0 θStar ≠ gradEll 1 θStar := by
  let y : Fin 2 → ℝ := ![1, -1]
  let ell : Fin 2 → ℝ → ℝ := fun i θ ↦ (1 / 2 : ℝ) * (θ - y i) ^ 2
  let gradEll : Fin 2 → ℝ → ℝ := fun i θ ↦ θ - y i
  refine ⟨ell, gradEll, 1, 1, 1 / 6, 20, 0, by decide, by decide, zero_lt_one, zero_lt_one,
    by norm_num, by norm_num, ?_, fun i ↦ convexOn_half_sub_sq (y i),
    fun i ↦ hasLipschitzGrad_half_sub_sq (y i), ?_, ?_, ?_⟩
  · simp only [ppiSvrgAlpha]; norm_num
  · have hEq : empiricalLoss 2 ell = fun θ : ℝ ↦ (1 / 2 : ℝ) * (θ - 0) ^ 2 + (1 / 2 : ℝ) := by
      ext θ
      simp only [empiricalLoss_def, ell, Fin.sum_univ_two, y, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    rw [hEq]
    have h0 := strongConvexOn_half_sub_sq 0
    refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
    have hstep := h0.2 (mem_univ x) (mem_univ z) ha hb hab
    simp only [smul_eq_mul] at hstep ⊢
    linarith
  · intro θ _
    change empiricalLoss 2 ell 0 ≤ empiricalLoss 2 ell θ
    have hEq : ∀ t : ℝ, empiricalLoss 2 ell t = (1 / 2 : ℝ) * t ^ 2 + (1 / 2 : ℝ) := by
      intro t
      simp only [empiricalLoss_def, ell, Fin.sum_univ_two, y, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    rw [hEq 0, hEq θ]
    nlinarith [sq_nonneg θ]
  · norm_num [gradEll, y]

end NonVacuity

end Papers.arxiv_2601_21470
