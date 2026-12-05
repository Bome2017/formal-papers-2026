module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Heredia, "From Adam to Adam-Like
   Lagrangians: Second-Order Nonlocal Dynamics", arXiv:2602.09101 (v1),
   https://arxiv.org/abs/2602.09101. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09101.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import Papers.arxiv_2602_09101.AlphaRecovery

/-!
# First-Order Moment ODEs, Tracking Error, Uniform Shift Estimate, and Lyapunov Step

Differential equations and envelopes for `firstOrderMoment1` and `firstOrderMoment2`,
variation-of-constants control of `trackingError`, weighted Cauchy–Schwarz moment comparison,
step-size-independent shift and residual bounds for `firstOrderDrift`, and the pointwise
dissipation step for `adamLyapunov`.

## Source correspondence

Read against `iclr_conference.tex` (`arXiv:2602.09101v1`):
- Section 3 (`\label{sec:stability}`, lines 673–690 & 780–838):
  first-order moment ODEs and `exists_lyapunov_dissipation_step`.
- Appendix A (`\label{app:shift-estimate}`, lines 1680–1921): uniform moment
  and bias-correction derivative bounds, `momentComparisonConst`, weighted Cauchy–Schwarz,
  `norm_firstOrderDrift_shift_sub_le`, and `norm_deriv_sub_firstOrderDrift_le`.
- Appendix B (`\label{app:tracking-error}`, lines 1923–1971): `trackingError`,
  `trackingError_eq_exp_add_integral`, `norm_trackingError_le`, and
  `norm_trackingError_le_mul_lr_div`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_09101

open Filter InnerProductSpace MeasureTheory Optimization Real Set
open scoped RealInnerProductSpace Topology

/-! ### 1. First-Order Moment ODEs, Envelopes, and Zero-Locking -/

private lemma continuous_firstOrderKernel (α β : ℝ) : Continuous (firstOrderKernel α β) := by
  rw [funext (firstOrderKernel_def α β)]; fun_prop

private def expConv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α β : ℝ) (φ : ℝ → E) (t : ℝ) : E :=
  ∫ τ in (0 : ℝ)..t, firstOrderKernel α β (t - τ) • φ τ

private lemma firstOrderMoment1_eq_expConv {d : ℕ} (cfg : AdamParams)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ → EuclideanSpace ℝ (Fin d)) :
    firstOrderMoment1 cfg f θ = expConv cfg.lr cfg.beta1 (fun s ↦ gradient f (θ s)) :=
  funext (firstOrderMoment1_def cfg f θ)

private lemma firstOrderMoment2_eq_expConv {d : ℕ} (cfg : AdamParams)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ → EuclideanSpace ℝ (Fin d)) :
    firstOrderMoment2 cfg f θ = expConv cfg.lr cfg.beta2 (fun s ↦ ‖gradient f (θ s)‖ ^ 2) :=
  funext fun s ↦ by rw [firstOrderMoment2_def, expConv]; rfl

private lemma expConv_eq_smul_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α β : ℝ) (φ : ℝ → E) (t : ℝ) :
    expConv α β φ t = (momentRate α β * exp (-momentRate α β * t)) •
      ∫ τ in (0 : ℝ)..t, exp (momentRate α β * τ) • φ τ := by
  rw [expConv, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [firstOrderKernel_def, show -momentRate α β * (t - τ) =
    -momentRate α β * t + momentRate α β * τ by ring, exp_add, ← mul_assoc, mul_smul]

private lemma hasDerivAt_expConv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {α β : ℝ} {φ : ℝ → E} (hφ : Continuous φ) (t : ℝ) :
    HasDerivAt (expConv α β φ) (momentRate α β • (φ t - expConv α β φ t)) t := by
  set lam := momentRate α β
  have hI : HasDerivAt (fun u ↦ ∫ τ in (0 : ℝ)..u, exp (lam * τ) • φ τ) (exp (lam * t) • φ t) t :=
    (Continuous.integral_hasStrictDerivAt (by fun_prop) 0 t).hasDerivAt
  have hc : HasDerivAt (fun u ↦ lam * exp (-lam * u)) (-lam * (lam * exp (-lam * t))) t :=
    (((hasDerivAt_id' t).const_mul (-lam)).exp.const_mul lam).congr_deriv (by ring)
  refine ((hc.fun_smul hI).congr_of_eventuallyEq
    (Eventually.of_forall (expConv_eq_smul_integral α β φ))).congr_deriv ?_
  have hexp : lam * exp (-lam * t) * exp (lam * t) = lam := by
    rw [mul_assoc, ← exp_add, show -lam * t + lam * t = 0 by ring, exp_zero, mul_one]
  rw [expConv_eq_smul_integral, smul_sub, ← mul_smul, ← mul_smul, hexp,
    show -lam * (lam * exp (-lam * t)) = -(lam * (momentRate α β * exp (-lam * t))) by
      dsimp only [lam]; ring, neg_smul, sub_eq_add_neg]

private lemma contDiff_expConv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {α β : ℝ} {φ : ℝ → E} (hφ : Continuous φ) :
    ContDiff ℝ 1 (expConv α β φ) := by
  have hd := hasDerivAt_expConv (α := α) (β := β) hφ
  have hdiff : Differentiable ℝ (expConv α β φ) := fun t ↦ (hd t).differentiableAt
  exact contDiff_one_iff_deriv.mpr
    ⟨hdiff, (funext fun t ↦ (hd t).deriv) ▸ continuous_const.smul (hφ.sub hdiff.continuous)⟩

private lemma expConv_projIcc_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α β T : ℝ} (hT : 0 ≤ T) (φ : ℝ → E) {t : ℝ} (ht : t ∈ Icc 0 T) :
    expConv α β (fun s ↦ φ (projIcc 0 T hT s)) t = expConv α β φ t :=
  intervalIntegral.integral_congr fun τ hτ ↦ by
    rw [uIcc_of_le ht.1] at hτ; simp [projIcc_of_mem hT ⟨hτ.1, hτ.2.trans ht.2⟩]

private lemma hasDerivWithinAt_expConv_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {α β T : ℝ} (hT : 0 ≤ T) {φ : ℝ → E} (hφ : ContinuousOn φ (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (expConv α β φ) (momentRate α β • (φ t - expConv α β φ t)) (Icc 0 T) t := by
  let φExt : ℝ → E := fun s ↦ φ (projIcc 0 T hT s)
  have hφExt : Continuous φExt :=
    (continuousOn_iff_continuous_domRestrict.mp hφ).comp continuous_projIcc
  have hd := (hasDerivAt_expConv (α := α) (β := β) hφExt t).hasDerivWithinAt (s := Icc 0 T)
  rw [show φExt t = φ t by simp [φExt, projIcc_of_mem hT ht], expConv_projIcc_eq hT φ ht] at hd
  exact hd.congr (fun _ hs ↦ (expConv_projIcc_eq hT φ hs).symm)
    (expConv_projIcc_eq hT φ ht).symm

private lemma contDiffOn_expConv_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {α β T : ℝ} (hT : 0 ≤ T) {φ : ℝ → E} (hφ : ContinuousOn φ (Icc 0 T)) :
    ContDiffOn ℝ 1 (expConv α β φ) (Icc 0 T) :=
  ((contDiff_expConv (α := α) (β := β)
    ((continuousOn_iff_continuous_domRestrict.mp hφ).comp continuous_projIcc)).contDiffOn).congr
    fun _ hs ↦ (expConv_projIcc_eq hT φ hs).symm

/-- Pointwise derivative `M₁'(t) = λ₁ • (∇f(θ(t)) - M₁(t))` of `firstOrderMoment1`. -/
theorem hasDerivAt_firstOrderMoment1 {d : ℕ} {cfg : AdamParams}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hg : Continuous fun t ↦ gradient f (θ t)) (t : ℝ) :
    HasDerivAt (firstOrderMoment1 cfg f θ)
      (momentRate cfg.lr cfg.beta1 • (gradient f (θ t) - firstOrderMoment1 cfg f θ t)) t := by
  rw [firstOrderMoment1_eq_expConv]; exact hasDerivAt_expConv hg t

/-- Linear relaxation differential equation `M₁'(t) + λ₁ • M₁(t) = λ₁ • ∇f(θ(t))`. -/
theorem firstOrderMoment1_ode {d : ℕ} {cfg : AdamParams} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : ℝ → EuclideanSpace ℝ (Fin d)} (hg : Continuous fun t ↦ gradient f (θ t)) (t : ℝ) :
    deriv (firstOrderMoment1 cfg f θ) t +
        momentRate cfg.lr cfg.beta1 • firstOrderMoment1 cfg f θ t =
      momentRate cfg.lr cfg.beta1 • gradient f (θ t) := by
  rw [(hasDerivAt_firstOrderMoment1 hg t).deriv, smul_sub, sub_add_cancel]

/-- Continuous differentiability of `firstOrderMoment1` for continuous `t ↦ gradient f (θ t)`. -/
theorem contDiff_firstOrderMoment1 {d : ℕ} {cfg : AdamParams}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hg : Continuous fun t ↦ gradient f (θ t)) : ContDiff ℝ 1 (firstOrderMoment1 cfg f θ) := by
  rw [firstOrderMoment1_eq_expConv]; exact contDiff_expConv hg

/-- Derivative within `Icc 0 T` of `firstOrderMoment1` for gradient continuous on `Icc 0 T`. -/
theorem hasDerivWithinAt_firstOrderMoment1 {d : ℕ} {cfg : AdamParams}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ → EuclideanSpace ℝ (Fin d)} {T t : ℝ}
    (hT : 0 ≤ T) (hg : ContinuousOn (fun s ↦ gradient f (θ s)) (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (firstOrderMoment1 cfg f θ)
      (momentRate cfg.lr cfg.beta1 • (gradient f (θ t) - firstOrderMoment1 cfg f θ t))
      (Icc 0 T) t := by
  rw [firstOrderMoment1_eq_expConv]; exact hasDerivWithinAt_expConv_Icc hT hg ht

/-- `C^1` regularity of `firstOrderMoment1` on `Icc 0 T` for gradient continuous on `Icc 0 T`. -/
theorem contDiffOn_firstOrderMoment1 {d : ℕ} {cfg : AdamParams}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hT : 0 ≤ T) (hg : ContinuousOn (fun s ↦ gradient f (θ s)) (Icc 0 T)) :
    ContDiffOn ℝ 1 (firstOrderMoment1 cfg f θ) (Icc 0 T) := by
  rw [firstOrderMoment1_eq_expConv]; exact contDiffOn_expConv_Icc hT hg

/-- Pointwise derivative `M₂'(t) = λ₂ * (‖∇f(θ(t))‖^2 - M₂(t))` of `firstOrderMoment2`. -/
theorem hasDerivAt_firstOrderMoment2 {d : ℕ} {cfg : AdamParams}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hg : Continuous fun t ↦ gradient f (θ t)) (t : ℝ) :
    HasDerivAt (firstOrderMoment2 cfg f θ)
      (momentRate cfg.lr cfg.beta2 *
        (‖gradient f (θ t)‖ ^ 2 - firstOrderMoment2 cfg f θ t)) t := by
  rw [firstOrderMoment2_eq_expConv, ← smul_eq_mul]; exact hasDerivAt_expConv ((hg.norm).pow 2) t

/-- Linear relaxation differential equation `M₂'(t) + λ₂ * M₂(t) = λ₂ * ‖∇f(θ(t))‖^2`. -/
theorem firstOrderMoment2_ode {d : ℕ} {cfg : AdamParams} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : ℝ → EuclideanSpace ℝ (Fin d)} (hg : Continuous fun t ↦ gradient f (θ t)) (t : ℝ) :
    deriv (firstOrderMoment2 cfg f θ) t +
        momentRate cfg.lr cfg.beta2 * firstOrderMoment2 cfg f θ t =
      momentRate cfg.lr cfg.beta2 * ‖gradient f (θ t)‖ ^ 2 := by
  rw [(hasDerivAt_firstOrderMoment2 hg t).deriv]; ring

/-- Derivative within `Icc 0 T` of `firstOrderMoment2` for gradient continuous on `Icc 0 T`. -/
theorem hasDerivWithinAt_firstOrderMoment2 {d : ℕ} {cfg : AdamParams}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ → EuclideanSpace ℝ (Fin d)} {T t : ℝ}
    (hT : 0 ≤ T) (hg : ContinuousOn (fun s ↦ gradient f (θ s)) (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (firstOrderMoment2 cfg f θ)
      (momentRate cfg.lr cfg.beta2 * (‖gradient f (θ t)‖ ^ 2 - firstOrderMoment2 cfg f θ t))
      (Icc 0 T) t := by
  rw [firstOrderMoment2_eq_expConv, ← smul_eq_mul]
  exact hasDerivWithinAt_expConv_Icc hT ((hg.norm).pow 2) ht

/-- Uniform envelope `firstOrderMoment2 cfg f θ t ≤ G₀^2` when `‖gradient f (θ s)‖ ≤ G₀`. -/
theorem norm_firstOrderMoment2_le {d : ℕ} {cfg : AdamParams}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ → EuclideanSpace ℝ (Fin d)} {t G₀ : ℝ}
    (hα : 0 < cfg.lr) (hβ₂ : cfg.beta2 < 1) (ht : 0 ≤ t)
    (hG : ∀ s ∈ Icc 0 t, ‖gradient f (θ s)‖ ≤ G₀) :
    firstOrderMoment2 cfg f θ t ≤ G₀ ^ 2 := by
  rw [← abs_of_nonneg (firstOrderMoment2_nonneg f θ hα hβ₂ ht), ← Real.norm_eq_abs,
    firstOrderMoment2_eq_sub_conv]
  have hmaj : IntervalIntegrable
      (fun τ ↦ firstOrderKernel cfg.lr cfg.beta2 τ * G₀ ^ 2) volume 0 t :=
    ((continuous_firstOrderKernel _ _).mul continuous_const).intervalIntegrable 0 t
  refine (intervalIntegral.norm_integral_le_of_norm_le ht
    (ae_of_all _ fun τ hτ ↦ ?_) hmaj).trans ?_
  · have hkern := firstOrderKernel_nonneg hα hβ₂ τ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hkern (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hG (t - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩) 2)
      hkern
  · rw [intervalIntegral.integral_mul_const]
    exact (mul_le_mul_of_nonneg_right (integral_firstOrderKernel_le_one cfg.lr cfg.beta2 t)
      (sq_nonneg G₀)).trans_eq (one_mul _)

/-- Zero-locking of `firstOrderMoment2`: if `firstOrderMoment2 cfg f θ t = 0` for `t > 0`, then
`gradient f (θ s) = 0` on `Icc 0 t` and `firstOrderMoment1 cfg f θ t = 0`. -/
theorem firstOrderMoment1_eq_zero_and_gradient_eq_zero_of_firstOrderMoment2_eq_zero {d : ℕ}
    {cfg : AdamParams} {f : EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ → EuclideanSpace ℝ (Fin d)}
    {t : ℝ} (hα : 0 < cfg.lr) (hβ₂ : cfg.beta2 < 1) (ht : 0 < t)
    (hg : ContinuousOn (fun s ↦ gradient f (θ s)) (Icc 0 t))
    (hm2 : firstOrderMoment2 cfg f θ t = 0) :
    (∀ s ∈ Icc 0 t, gradient f (θ s) = 0) ∧ firstOrderMoment1 cfg f θ t = 0 := by
  rw [firstOrderMoment2_def] at hm2
  let ψ : ℝ → ℝ := fun s ↦ firstOrderKernel cfg.lr cfg.beta2 (t - s) * ‖gradient f (θ s)‖ ^ 2
  have hψc : ContinuousOn ψ (Icc 0 t) :=
    (((continuous_firstOrderKernel _ _).comp (by fun_prop)).continuousOn).mul ((hg.norm).pow 2)
  let ψExt : ℝ → ℝ := fun s ↦ ψ (projIcc 0 t ht.le s)
  have hψExt : Continuous ψExt :=
    (continuousOn_iff_continuous_domRestrict.mp hψc).comp continuous_projIcc
  have hψnn : ∀ s, 0 ≤ ψExt s := fun s ↦
    mul_nonneg (firstOrderKernel_nonneg hα hβ₂ _) (sq_nonneg _)
  have hInt_t : ∫ τ in (0 : ℝ)..t, ψExt τ = 0 := by
    refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans hm2
    rw [uIcc_of_le ht.le] at hs; simp [ψExt, ψ, projIcc_of_mem ht.le hs]
  have hF0 : ∀ u ∈ Icc 0 t, ∫ τ in (0 : ℝ)..u, ψExt τ = 0 := fun u hu ↦ by
    have h1 : 0 ≤ ∫ τ in (0 : ℝ)..u, ψExt τ :=
      intervalIntegral.integral_nonneg hu.1 fun s _ ↦ hψnn s
    have h2 : 0 ≤ ∫ τ in u..t, ψExt τ :=
      intervalIntegral.integral_nonneg hu.2 fun s _ ↦ hψnn s
    have hsum := intervalIntegral.integral_add_adjacent_intervals
      (hψExt.intervalIntegrable (μ := volume) 0 u) (hψExt.intervalIntegrable (μ := volume) u t)
    linarith
  have hgrad : ∀ s ∈ Icc 0 t, gradient f (θ s) = 0 := fun s hs ↦ by
    have hu := uniqueDiffOn_Icc ht s hs
    have hd1 : HasDerivWithinAt (fun u ↦ ∫ τ in (0 : ℝ)..u, ψExt τ) (ψ s) (Icc 0 t) s :=
      ((hψExt.integral_hasStrictDerivAt 0 s).hasDerivAt.hasDerivWithinAt).congr_deriv
        (by simp [ψExt, projIcc_of_mem ht.le hs])
    have hd0 : HasDerivWithinAt (fun u ↦ ∫ τ in (0 : ℝ)..u, ψExt τ) 0 (Icc 0 t) s :=
      ((hasDerivAt_const s (0 : ℝ)).hasDerivWithinAt).congr
        (fun u hu' ↦ hF0 u hu') (hF0 s hs)
    have hψ0 : ψ s = 0 := by rw [← hd1.derivWithin hu, hd0.derivWithin hu]
    have hk_pos : 0 < firstOrderKernel cfg.lr cfg.beta2 (t - s) :=
      mul_pos (momentRate_pos hα hβ₂) (exp_pos _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hψ0).resolve_left hk_pos.ne'))
  refine ⟨hgrad, ?_⟩
  rw [firstOrderMoment1_def, show (∫ τ in (0 : ℝ)..t,
      firstOrderKernel cfg.lr cfg.beta1 (t - τ) • gradient f (θ τ)) =
      ∫ _ in (0 : ℝ)..t, (0 : EuclideanSpace ℝ (Fin d)) from
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le ht.le] at hτ; rw [hgrad τ hτ, smul_zero], intervalIntegral.integral_zero]

/-! ### 2. Tracking Error Representation and Bounds -/

/-- Moment tracking error `e(t) = ∇f(θ(t)) - M₁(t)` along a trajectory `θ`. -/
def trackingError {d : ℕ} (cfg : AdamParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  gradient f (θ t) - firstOrderMoment1 cfg f θ t

/-- Unfolding equation for `trackingError`. -/
theorem trackingError_def {d : ℕ} (cfg : AdamParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    trackingError cfg f θ t = gradient f (θ t) - firstOrderMoment1 cfg f θ t := by rfl

@[simp, grind =]
theorem trackingError_zero {d : ℕ} (cfg : AdamParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ℝ → EuclideanSpace ℝ (Fin d)) :
    trackingError cfg f θ 0 = gradient f (θ 0) := by simp [trackingError]

private lemma sub_expConv_eq_exp_add_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {α β T t : ℝ} (hT : 0 < T) {φ : ℝ → E}
    (hφ : ContDiffOn ℝ 1 φ (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    φ t - expConv α β φ t = exp (-momentRate α β * t) • φ 0 +
      ∫ s in (0 : ℝ)..t, exp (-momentRate α β * (t - s)) • derivWithin φ (Icc 0 T) s := by
  set lam := momentRate α β; have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hdφ := hφ.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
  let ψ : ℝ → E := fun s ↦ exp (-lam * (t - s)) • φ s
  let ψ' : ℝ → E := fun s ↦
    firstOrderKernel α β (t - s) • φ s + exp (-lam * (t - s)) • derivWithin φ (Icc 0 T) s
  have hψc : ContinuousOn ψ (Icc 0 t) :=
    (by fun_prop : Continuous fun s : ℝ ↦ exp (-lam * (t - s))).continuousOn.smul
      (hφ.continuousOn.mono hsub)
  have h1_int : IntervalIntegrable (fun s ↦ firstOrderKernel α β (t - s) • φ s) volume 0 t :=
    ((((continuous_firstOrderKernel α β).comp (by fun_prop)).continuousOn).smul
      (hφ.continuousOn.mono (uIcc_of_le ht.1 ▸ hsub))).intervalIntegrable
  have h2_int : IntervalIntegrable
      (fun s ↦ exp (-lam * (t - s)) • derivWithin φ (Icc 0 T) s) volume 0 t :=
    ((by fun_prop : Continuous fun s : ℝ ↦ exp (-lam * (t - s))).continuousOn.smul
      (hdφ.mono (uIcc_of_le ht.1 ▸ hsub))).intervalIntegrable
  have hψ_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt ψ (ψ' s) s := fun s hs ↦ by
    have hsI : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hφs : HasDerivAt φ (derivWithin φ (Icc 0 T) s) s :=
      ((hφ.differentiableOn one_ne_zero s hsI).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
    have hes : HasDerivAt (fun u ↦ exp (-lam * (t - u))) (firstOrderKernel α β (t - s)) s :=
      ((((hasDerivAt_const s t).fun_sub (hasDerivAt_id' s)).const_mul (-lam)).exp).congr_deriv
        (by rw [firstOrderKernel_def]; dsimp only [lam]; ring)
    exact (hes.fun_smul hφs).congr_deriv (add_comm _ _)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hψc hψ_deriv
    (h1_int.add h2_int)
  rw [intervalIntegral.integral_add h1_int h2_int, show ψ t = φ t by simp [ψ],
    show ψ 0 = exp (-lam * t) • φ 0 by simp [ψ]] at hftc
  rw [expConv, show φ t - ∫ τ in (0 : ℝ)..t, firstOrderKernel α β (t - τ) • φ τ =
      (φ t - exp (-lam * t) • φ 0 - ∫ τ in (0 : ℝ)..t, firstOrderKernel α β (t - τ) • φ τ) +
        exp (-lam * t) • φ 0 by abel, ← hftc]; abel

private lemma norm_sub_expConv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {α β T dG t : ℝ} (hT : 0 < T) (hα : 0 < α) (hβ : β < 1)
    {φ : ℝ → E} (hφ : ContDiffOn ℝ 1 φ (Icc 0 T))
    (hdG : ∀ s ∈ Icc 0 t, ‖derivWithin φ (Icc 0 T) s‖ ≤ dG) (ht : t ∈ Icc 0 T) :
    ‖φ t - expConv α β φ t‖ ≤ exp (-momentRate α β * t) * ‖φ 0‖ + (α / (1 - β)) * dG := by
  have hdG0 : 0 ≤ dG := (norm_nonneg _).trans (hdG 0 ⟨le_rfl, ht.1⟩)
  have hlam : 0 < momentRate α β := momentRate_pos hα hβ
  rw [sub_expConv_eq_exp_add_integral hT hφ ht]; refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_exp]
  refine add_le_add le_rfl ((intervalIntegral.norm_integral_le_of_norm_le ht.1
    (ae_of_all _ fun s hs ↦ ?_) ((by fun_prop :
      Continuous fun s ↦ exp (-momentRate α β * (t - s)) * dG).intervalIntegrable 0 t)).trans ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_exp]
    exact mul_le_mul_of_nonneg_left (hdG s ⟨hs.1.le, hs.2⟩) (exp_pos _).le
  · rw [intervalIntegral.integral_mul_const]
    have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t)
      (fun u ↦ exp (-momentRate α β * u)) t
    simp only [sub_zero, sub_self] at hsub
    have hk := integral_firstOrderKernel_le_one α β t
    rw [show (∫ τ in (0 : ℝ)..t, firstOrderKernel α β τ) =
        momentRate α β * ∫ τ in (0 : ℝ)..t, exp (-momentRate α β * τ) by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ ↦ firstOrderKernel_def α β τ] at hk
    refine mul_le_mul_of_nonneg_right ?_ hdG0; rw [hsub]
    exact ((le_div_iff₀' hlam).mpr hk).trans_eq (by rw [momentRate_def]; field_simp [hα.ne'])

/-- Variation-of-constants representation of `trackingError` on `Icc 0 T`. -/
theorem trackingError_eq_exp_add_integral {d : ℕ} {cfg : AdamParams}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ → EuclideanSpace ℝ (Fin d)} {T t : ℝ}
    (hT : 0 < T) (hg : ContDiffOn ℝ 1 (fun s ↦ gradient f (θ s)) (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    trackingError cfg f θ t = exp (-momentRate cfg.lr cfg.beta1 * t) • gradient f (θ 0) +
      ∫ s in (0 : ℝ)..t, exp (-momentRate cfg.lr cfg.beta1 * (t - s)) •
        derivWithin (fun u ↦ gradient f (θ u)) (Icc 0 T) s := by
  rw [trackingError_def, firstOrderMoment1_def]; exact sub_expConv_eq_exp_add_integral hT hg ht

/-- Pointwise tracking-error bound on `Icc 0 T`. -/
theorem norm_trackingError_le {d : ℕ} {cfg : AdamParams} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : ℝ → EuclideanSpace ℝ (Fin d)} {T dG t : ℝ} (hT : 0 < T) (hα : 0 < cfg.lr)
    (hβ₁ : cfg.beta1 < 1) (hg : ContDiffOn ℝ 1 (fun s ↦ gradient f (θ s)) (Icc 0 T))
    (hdG : ∀ s ∈ Icc 0 t, ‖derivWithin (fun u ↦ gradient f (θ u)) (Icc 0 T) s‖ ≤ dG)
    (ht : t ∈ Icc 0 T) :
    ‖trackingError cfg f θ t‖ ≤ exp (-momentRate cfg.lr cfg.beta1 * t) * ‖gradient f (θ 0)‖ +
      (cfg.lr / (1 - cfg.beta1)) * dG := by
  rw [trackingError_def, firstOrderMoment1_def]; exact norm_sub_expConv_le hT hα hβ₁ hg hdG ht

/-- Uniform post-initial tracking-error bound on `Icc δ T` (`0 < δ`). -/
theorem norm_trackingError_le_mul_lr_div {d : ℕ} {cfg : AdamParams}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ → EuclideanSpace ℝ (Fin d)} {δ T dG t : ℝ}
    (hα : 0 < cfg.lr) (hβ₁ : cfg.beta1 < 1) (hδ : 0 < δ)
    (hg : ContDiffOn ℝ 1 (fun s ↦ gradient f (θ s)) (Icc 0 T))
    (hdG : ∀ s ∈ Icc 0 t, ‖derivWithin (fun u ↦ gradient f (θ u)) (Icc 0 T) s‖ ≤ dG)
    (ht : t ∈ Icc δ T) :
    ‖trackingError cfg f θ t‖ ≤
      (‖gradient f (θ 0)‖ / δ + dG) * (cfg.lr / (1 - cfg.beta1)) := by
  have hT : 0 < T := hδ.trans_le (ht.1.trans ht.2)
  have hlam : 0 < momentRate cfg.lr cfg.beta1 := momentRate_pos hα hβ₁
  have hexp : exp (-momentRate cfg.lr cfg.beta1 * t) ≤ (1 / δ) * (cfg.lr / (1 - cfg.beta1)) := by
    have hle1 : exp (-momentRate cfg.lr cfg.beta1 * t) ≤
        exp (-(momentRate cfg.lr cfg.beta1 * δ)) := exp_le_exp.mpr (by nlinarith [ht.1])
    have hle2 : exp (-(momentRate cfg.lr cfg.beta1 * δ)) ≤
        (momentRate cfg.lr cfg.beta1 * δ)⁻¹ := by
      rw [exp_neg]
      exact inv_anti₀ (mul_pos hlam hδ)
        (by linarith [add_one_le_exp (momentRate cfg.lr cfg.beta1 * δ)])
    exact (hle1.trans hle2).trans_eq
      (by rw [momentRate_def]; field_simp [hα.ne', hδ.ne', (sub_pos.mpr hβ₁).ne'])
  exact (norm_trackingError_le hT hα hβ₁ hg hdG ⟨hδ.le.trans ht.1, ht.2⟩).trans
    ((add_le_add (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)) le_rfl).trans_eq (by ring))

/-! ### 3. Uniform Derivative Bounds, Moment Comparison, and Shift Estimate -/

/-- Elementary exponential bound `x * exp(-x) ≤ exp(-1)` for all `x : ℝ`. -/
theorem mul_exp_neg_le_inv_exp_one (x : ℝ) : x * exp (-x) ≤ exp (-1) := by
  calc x * exp (-x) ≤ exp (x - 1) * exp (-x) :=
        mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (x - 1)]) (exp_pos _).le
    _ = exp (-1) := by rw [← exp_add]; ring_nf

private lemma norm_derivWithin_expConv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {α β δ T dG t : ℝ} (hα : 0 < α) (hβ : β < 1) (hδ : 0 < δ)
    {φ : ℝ → E} (hφ : ContDiffOn ℝ 1 φ (Icc 0 T))
    (hdG : ∀ s ∈ Icc 0 t, ‖derivWithin φ (Icc 0 T) s‖ ≤ dG) (ht : t ∈ Icc δ T) :
    ‖derivWithin (expConv α β φ) (Icc 0 T) t‖ ≤ ‖φ 0‖ / (exp 1 * δ) + dG := by
  have hT : 0 < T := hδ.trans_le (ht.1.trans ht.2)
  have ht0 : t ∈ Icc 0 T := ⟨hδ.le.trans ht.1, ht.2⟩
  have hlam : 0 < momentRate α β := momentRate_pos hα hβ
  rw [(hasDerivWithinAt_expConv_Icc (α := α) (β := β) hT.le hφ.continuousOn ht0).derivWithin
    (uniqueDiffOn_Icc hT t ht0), norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
  have hprod : momentRate α β * exp (-momentRate α β * t) ≤ (exp 1 * δ)⁻¹ := by
    have ht_pos : 0 < t := hδ.trans_le ht.1
    have h1 : momentRate α β * exp (-momentRate α β * t) ≤ (exp 1 * t)⁻¹ := by
      rw [mul_inv, ← exp_neg]; refine ((le_div_iff₀ ht_pos).mpr ?_).trans_eq (div_eq_mul_inv _ _)
      simpa only [neg_mul, mul_right_comm] using mul_exp_neg_le_inv_exp_one (momentRate α β * t)
    exact h1.trans (inv_anti₀ (mul_pos (exp_pos 1) hδ)
      (mul_le_mul_of_nonneg_left ht.1 (exp_pos 1).le))
  have hcancel : momentRate α β * (α / (1 - β)) = 1 := by
    rw [momentRate_def]; field_simp [hα.ne', (sub_pos.mpr hβ).ne']
  calc momentRate α β * ‖φ t - expConv α β φ t‖
      ≤ (momentRate α β * exp (-momentRate α β * t)) * ‖φ 0‖ +
          (momentRate α β * (α / (1 - β))) * dG :=
        (mul_le_mul_of_nonneg_left (norm_sub_expConv_le hT hα hβ hφ hdG ht0) hlam.le).trans_eq
          (by ring)
    _ ≤ ‖φ 0‖ / (exp 1 * δ) + dG :=
        (add_le_add (mul_le_mul_of_nonneg_right hprod (norm_nonneg _))
          (by rw [hcancel])).trans_eq (by ring)

/-- Step-size-independent bound `‖M₁'(t)‖ ≤ ‖∇f(θ(0))‖ / (e * δ) + dG` on `Icc δ T`. -/
theorem norm_derivWithin_firstOrderMoment1_le {d : ℕ} {cfg : AdamParams}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ → EuclideanSpace ℝ (Fin d)} {δ T dG t : ℝ}
    (hα : 0 < cfg.lr) (hβ₁ : cfg.beta1 < 1) (hδ : 0 < δ)
    (hg : ContDiffOn ℝ 1 (fun s ↦ gradient f (θ s)) (Icc 0 T))
    (hdG : ∀ s ∈ Icc 0 t, ‖derivWithin (fun u ↦ gradient f (θ u)) (Icc 0 T) s‖ ≤ dG)
    (ht : t ∈ Icc δ T) :
    ‖derivWithin (firstOrderMoment1 cfg f θ) (Icc 0 T) t‖ ≤
      ‖gradient f (θ 0)‖ / (exp 1 * δ) + dG := by
  rw [firstOrderMoment1_eq_expConv]; exact norm_derivWithin_expConv_le hα hβ₁ hδ hg hdG ht

/-- Step-size-independent bound `|M₂'(t)| ≤ ‖∇f(θ(0))‖^2 / (e * δ) + dR` on `Icc δ T`. -/
theorem abs_derivWithin_firstOrderMoment2_le {d : ℕ} {cfg : AdamParams}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ → EuclideanSpace ℝ (Fin d)} {δ T dR t : ℝ}
    (hα : 0 < cfg.lr) (hβ₂ : cfg.beta2 < 1) (hδ : 0 < δ)
    (hr : ContDiffOn ℝ 1 (fun s ↦ ‖gradient f (θ s)‖ ^ 2) (Icc 0 T))
    (hdR : ∀ s ∈ Icc 0 t, |derivWithin (fun u ↦ ‖gradient f (θ u)‖ ^ 2) (Icc 0 T) s| ≤ dR)
    (ht : t ∈ Icc δ T) :
    |derivWithin (firstOrderMoment2 cfg f θ) (Icc 0 T) t| ≤
      ‖gradient f (θ 0)‖ ^ 2 / (exp 1 * δ) + dR := by
  rw [firstOrderMoment2_eq_expConv]
  simpa only [Real.norm_eq_abs, abs_sq, norm_norm] using
    norm_derivWithin_expConv_le (α := cfg.lr) (β := cfg.beta2) hα hβ₂ hδ hr
      (fun s hs ↦ by simpa only [Real.norm_eq_abs] using hdR s hs) ht

private lemma rpow_le_self_of_one_le {β x : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hx : 1 ≤ x) :
    β ^ x ≤ β := by
  rcases eq_or_lt_of_le hβ₀ with rfl | hβpos
  · rw [zero_rpow (by linarith)]
  · exact (rpow_le_rpow_of_exponent_ge hβpos hβ₁.le hx).trans_eq (rpow_one β)

private lemma adamEps_pos_of_lr_le {cfg : AdamParams} {δ t : ℝ} (hε : 0 < cfg.eps)
    (hβ₂₀ : 0 ≤ cfg.beta2) (hβ₂₁ : cfg.beta2 < 1) (hα : 0 < cfg.lr) (hαδ : cfg.lr ≤ δ)
    (ht : δ ≤ t) : 0 < adamEps cfg t :=
  lt_of_lt_of_le (mul_pos hε (sqrt_pos.mpr (sub_pos.mpr hβ₂₁)))
    (adamEps_ge_of_lr_le hε hβ₂₀ hβ₂₁ hα le_rfl hαδ ht)

private lemma effectiveStep_nonneg_of_lr_le {d : ℕ} {cfg : AdamParams}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ → EuclideanSpace ℝ (Fin d)) {δ t : ℝ}
    (hβ₁₀ : 0 ≤ cfg.beta1) (hβ₁₁ : cfg.beta1 < 1) (hβ₂₀ : 0 ≤ cfg.beta2) (hβ₂₁ : cfg.beta2 < 1)
    (hε : 0 < cfg.eps) (hα : 0 < cfg.lr) (hαδ : cfg.lr ≤ δ) (ht : δ ≤ t) :
    0 ≤ effectiveStep cfg f θ t := by
  rw [effectiveStep_def]
  exact div_nonneg (adamEta_nonneg_of_lr_le hβ₁₀ hβ₁₁ hα hαδ ht)
    (add_nonneg (sqrt_nonneg _) (adamEps_pos_of_lr_le hε hβ₂₀ hβ₂₁ hα hαδ ht).le)

/-- Uniform post-initial lower bound `√(1 - β₂) ≤ adamEta cfg t` for `0 < cfg.lr ≤ δ ≤ t`. -/
theorem adamEta_ge_sqrt_one_sub_beta2 {cfg : AdamParams} {δ t : ℝ} (hβ₁₀ : 0 ≤ cfg.beta1)
    (hβ₁₁ : cfg.beta1 < 1) (hβ₂₀ : 0 ≤ cfg.beta2) (hβ₂₁ : cfg.beta2 < 1) (hα : 0 < cfg.lr)
    (hαδ : cfg.lr ≤ δ) (ht : δ ≤ t) : sqrt (1 - cfg.beta2) ≤ adamEta cfg t := by
  rw [adamEta_def]; have hx : 1 ≤ t / cfg.lr := (one_le_div hα).mpr (hαδ.trans ht)
  have hp1 := rpow_le_self_of_one_le hβ₁₀ hβ₁₁ hx; have hp1_nn := rpow_nonneg hβ₁₀ (t / cfg.lr)
  have hp2 := rpow_le_self_of_one_le hβ₂₀ hβ₂₁ hx
  exact (sqrt_le_sqrt (by linarith)).trans ((le_div_iff₀ (by linarith)).mpr
    (mul_le_of_le_one_right (sqrt_nonneg _) (by linarith)))

/-- Uniform post-initial lower bound `√(1 - β₂) / (G₀ + ε) ≤ effectiveStep cfg f θ t`. -/
theorem effectiveStep_ge {d : ℕ} {cfg : AdamParams} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : ℝ → EuclideanSpace ℝ (Fin d)} {δ G₀ t : ℝ} (hβ₁₀ : 0 ≤ cfg.beta1)
    (hβ₁₁ : cfg.beta1 < 1) (hβ₂₀ : 0 ≤ cfg.beta2) (hβ₂₁ : cfg.beta2 < 1) (hε : 0 < cfg.eps)
    (hα : 0 < cfg.lr) (hαδ : cfg.lr ≤ δ) (ht : δ ≤ t) (hG₀ : 0 ≤ G₀)
    (hG : ∀ s ∈ Icc 0 t, ‖gradient f (θ s)‖ ≤ G₀) :
    sqrt (1 - cfg.beta2) / (G₀ + cfg.eps) ≤ effectiveStep cfg f θ t := by
  rw [effectiveStep_def]
  have heta := adamEta_ge_sqrt_one_sub_beta2 hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hα hαδ ht
  have hden_pos : 0 < sqrt (firstOrderMoment2 cfg f θ t) + adamEps cfg t :=
    add_pos_of_nonneg_of_pos (sqrt_nonneg _) (adamEps_pos_of_lr_le hε hβ₂₀ hβ₂₁ hα hαδ ht)
  have hm2_le : sqrt (firstOrderMoment2 cfg f θ t) ≤ G₀ :=
    (sqrt_le_sqrt (norm_firstOrderMoment2_le hα hβ₂₁ (hα.le.trans (hαδ.trans ht)) hG)).trans_eq
      (sqrt_sq hG₀)
  have heps_le : adamEps cfg t ≤ cfg.eps := by
    rw [adamEps_def]
    exact mul_le_of_le_one_right hε.le
      ((sqrt_le_sqrt (by linarith [rpow_nonneg hβ₂₀ (t / cfg.lr)])).trans_eq sqrt_one)
  exact (div_le_div_of_nonneg_left (sqrt_nonneg _) hden_pos
    (add_le_add hm2_le heps_le)).trans (div_le_div_of_nonneg_right heta hden_pos.le)

/-- Uniform post-initial upper bound
`effectiveStep cfg f θ t ≤ (1 - β₁)⁻¹ / (ε * √(1 - β₂))`. -/
theorem effectiveStep_le {d : ℕ} {cfg : AdamParams} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : ℝ → EuclideanSpace ℝ (Fin d)} {δ t : ℝ} (hβ₁₀ : 0 ≤ cfg.beta1)
    (hβ₁₁ : cfg.beta1 < 1) (hβ₂₀ : 0 ≤ cfg.beta2) (hβ₂₁ : cfg.beta2 < 1) (hε : 0 < cfg.eps)
    (hα : 0 < cfg.lr) (hαδ : cfg.lr ≤ δ) (ht : δ ≤ t) :
    effectiveStep cfg f θ t ≤ (1 - cfg.beta1)⁻¹ / (cfg.eps * sqrt (1 - cfg.beta2)) := by
  rw [effectiveStep_def]; have heta := adamEta_le_of_lr_le hβ₁₀ hβ₁₁ hβ₂₀ hα hαδ ht
  have heps₀ : 0 < cfg.eps * sqrt (1 - cfg.beta2) :=
    mul_pos hε (sqrt_pos.mpr (sub_pos.mpr hβ₂₁))
  have hden : cfg.eps * sqrt (1 - cfg.beta2) ≤
      sqrt (firstOrderMoment2 cfg f θ t) + adamEps cfg t :=
    le_add_of_nonneg_of_le (sqrt_nonneg _) (adamEps_ge_of_lr_le hε hβ₂₀ hβ₂₁ hα le_rfl hαδ ht)
  exact (div_le_div_of_nonneg_right heta (heps₀.le.trans hden)).trans
    (div_le_div_of_nonneg_left (inv_nonneg.mpr (sub_pos.mpr hβ₁₁).le) heps₀ hden)

private lemma hasDerivAt_rpow_div {β α δ t : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hα : 0 < α)
    (hδ : 0 < δ) (ht : δ ≤ t) :
    HasDerivAt (fun u ↦ β ^ (u / α)) ((Real.log β / α) * β ^ (t / α)) t ∧
      (Real.log β / α) * β ^ (t / α) ≤ 0 ∧
      -(Real.log β / α * β ^ (t / α)) ≤ 1 / (exp 1 * δ) := by
  have ht_pos : 0 < t := hδ.trans_le ht
  rcases eq_or_lt_of_le hβ₀ with rfl | hβpos
  · have hev : (fun u ↦ (0 : ℝ) ^ (u / α)) =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [isOpen_Ioi.mem_nhds ht_pos] with u hu using zero_rpow (div_pos hu hα).ne'
    rw [Real.log_zero, zero_div, zero_mul, neg_zero]
    exact ⟨(hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev, le_rfl, by positivity⟩
  · have hd := ((hasDerivAt_id' t).div_const α).const_rpow hβpos
    have hval : (Real.log β / α) * β ^ (t / α) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (Real.log_neg hβpos hβ₁).le hα.le)
        (rpow_nonneg hβpos.le _)
    refine ⟨hd.congr_deriv (by ring), hval, ?_⟩
    rw [rpow_def_of_pos hβpos]; set x := (-Real.log β) * t / α
    rw [show -(Real.log β / α * exp (Real.log β * (t / α))) = (x * exp (-x)) / t by
      dsimp only [x]; field_simp [hα.ne', ht_pos.ne']]
    exact (div_le_div_of_nonneg_right (mul_exp_neg_le_inv_exp_one x) ht_pos.le).trans
      ((div_le_div_of_nonneg_left (exp_pos _).le hδ ht).trans_eq (by rw [exp_neg]; field_simp))

private lemma hasDerivAt_adamEps_and_bounds {cfg : AdamParams} {δ t : ℝ} (hβ₂₀ : 0 ≤ cfg.beta2)
    (hβ₂₁ : cfg.beta2 < 1) (hε : 0 < cfg.eps) (hα : 0 < cfg.lr) (hαδ : cfg.lr ≤ δ)
    (hδ : 0 < δ) (ht : δ ≤ t) :
    ∃ ε' : ℝ, HasDerivAt (adamEps cfg) ε' t ∧ 0 ≤ ε' ∧
      ε' ≤ cfg.eps / (2 * exp 1 * δ * sqrt (1 - cfg.beta2)) := by
  obtain ⟨hdp2, hp2_nonpos, hp2_bd⟩ := hasDerivAt_rpow_div hβ₂₀ hβ₂₁ hα hδ ht
  have hp2_le := rpow_le_self_of_one_le hβ₂₀ hβ₂₁ ((one_le_div hα).mpr (hαδ.trans ht))
  have h1p2 : 0 < 1 - cfg.beta2 ^ (t / cfg.lr) := by linarith
  have hsq_ge : sqrt (1 - cfg.beta2) ≤ sqrt (1 - cfg.beta2 ^ (t / cfg.lr)) :=
    sqrt_le_sqrt (by linarith)
  have hd_sub := (hasDerivAt_const t (1 : ℝ)).fun_sub hdp2; rw [zero_sub] at hd_sub
  have hd_eps := ((hd_sub.sqrt h1p2.ne').const_mul cfg.eps).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ (adamEps_def cfg u).symm)
  refine ⟨_, hd_eps, ?_, ?_⟩
  · exact mul_nonneg hε.le (div_nonneg (neg_nonneg.mpr hp2_nonpos) (by positivity))
  · have hsq_pos : 0 < sqrt (1 - cfg.beta2) := sqrt_pos.mpr (sub_pos.mpr hβ₂₁)
    have hden : 2 * sqrt (1 - cfg.beta2) ≤ 2 * sqrt (1 - cfg.beta2 ^ (t / cfg.lr)) := by linarith
    exact (mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hp2_bd (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)) hε.le).trans_eq
        (by field_simp)

private lemma hasDerivAt_adamEta_and_bounds {cfg : AdamParams} {δ t : ℝ} (hβ₁₀ : 0 ≤ cfg.beta1)
    (hβ₁₁ : cfg.beta1 < 1) (hβ₂₀ : 0 ≤ cfg.beta2) (hβ₂₁ : cfg.beta2 < 1) (hα : 0 < cfg.lr)
    (hαδ : cfg.lr ≤ δ) (hδ : 0 < δ) (ht : δ ≤ t) :
    ∃ η' : ℝ, HasDerivAt (adamEta cfg) η' t ∧
      η' ≤ (1 / (2 * exp 1 * δ * (1 - cfg.beta2))) * adamEta cfg t ∧
      |η'| ≤ 1 / (2 * exp 1 * δ * sqrt (1 - cfg.beta2) * (1 - cfg.beta1)) +
        1 / (exp 1 * δ * (1 - cfg.beta1) ^ 2) := by
  obtain ⟨hdp1, hp1_nonpos, hp1_bd⟩ := hasDerivAt_rpow_div hβ₁₀ hβ₁₁ hα hδ ht
  obtain ⟨hdp2, hp2_nonpos, hp2_bd⟩ := hasDerivAt_rpow_div hβ₂₀ hβ₂₁ hα hδ ht
  have hx : 1 ≤ t / cfg.lr := (one_le_div hα).mpr (hαδ.trans ht)
  have hp1_le := rpow_le_self_of_one_le hβ₁₀ hβ₁₁ hx
  have hp2_le := rpow_le_self_of_one_le hβ₂₀ hβ₂₁ hx
  have h1β₁ : 0 < 1 - cfg.beta1 := sub_pos.mpr hβ₁₁
  have h1β₂ : 0 < 1 - cfg.beta2 := sub_pos.mpr hβ₂₁
  have hQ_ge : 1 - cfg.beta1 ≤ 1 - cfg.beta1 ^ (t / cfg.lr) := by linarith
  have hQ_pos : 0 < 1 - cfg.beta1 ^ (t / cfg.lr) := by linarith
  have h1p2_ge : 1 - cfg.beta2 ≤ 1 - cfg.beta2 ^ (t / cfg.lr) := by linarith
  have h1p2_pos : 0 < 1 - cfg.beta2 ^ (t / cfg.lr) := by linarith
  have hN_ge : sqrt (1 - cfg.beta2) ≤ sqrt (1 - cfg.beta2 ^ (t / cfg.lr)) := sqrt_le_sqrt h1p2_ge
  have hN_le : sqrt (1 - cfg.beta2 ^ (t / cfg.lr)) ≤ 1 :=
    (sqrt_le_sqrt (by linarith [rpow_nonneg hβ₂₀ (t / cfg.lr)])).trans_eq sqrt_one
  have hdQ := (hasDerivAt_const t (1 : ℝ)).fun_sub hdp1; rw [zero_sub] at hdQ
  have hd1p2 := (hasDerivAt_const t (1 : ℝ)).fun_sub hdp2; rw [zero_sub] at hd1p2
  have hd_eta := ((hd1p2.sqrt h1p2_pos.ne').div hdQ hQ_pos.ne').congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ (adamEta_def cfg u).symm)
  set p1' := -(Real.log cfg.beta1 / cfg.lr * cfg.beta1 ^ (t / cfg.lr))
  set p2' := -(Real.log cfg.beta2 / cfg.lr * cfg.beta2 ^ (t / cfg.lr))
  set N := sqrt (1 - cfg.beta2 ^ (t / cfg.lr)); set Q := 1 - cfg.beta1 ^ (t / cfg.lr)
  have hp1'_nn : 0 ≤ p1' := neg_nonneg.mpr hp1_nonpos
  have hp2'_nn : 0 ≤ p2' := neg_nonneg.mpr hp2_nonpos
  have hN_pos : 0 < N := (sqrt_pos.mpr h1β₂).trans_le hN_ge
  refine ⟨_, hd_eta, ?_, ?_⟩
  · have hdrop : (p2' / (2 * N) * Q - N * p1') / Q ^ 2 ≤ (p2' / (2 * N ^ 2)) * (N / Q) :=
      (div_le_div_of_nonneg_right (sub_le_self _ (mul_nonneg hN_pos.le hp1'_nn))
        (sq_nonneg Q)).trans_eq (by field_simp [hN_pos.ne', hQ_pos.ne'])
    rw [adamEta_def]; refine hdrop.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [sq_sqrt h1p2_pos.le]
    have hden_ge : 2 * (1 - cfg.beta2) ≤ 2 * (1 - cfg.beta2 ^ (t / cfg.lr)) := by linarith
    exact ((div_le_div_of_nonneg_right hp2_bd (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge)).trans_eq
        (by field_simp [hδ.ne', h1β₂.ne'])
  · rw [show (p2' / (2 * N) * Q - N * p1') / Q ^ 2 = p2' / (2 * N * Q) - (N * p1') / Q ^ 2 by
      field_simp [hN_pos.ne', hQ_pos.ne']]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (by positivity)]
      have hsq2 : 0 < sqrt (1 - cfg.beta2) := sqrt_pos.mpr h1β₂
      have hden : 2 * sqrt (1 - cfg.beta2) * (1 - cfg.beta1) ≤ 2 * N * Q := by nlinarith
      exact ((div_le_div_of_nonneg_right hp2_bd (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)).trans_eq
          (by field_simp [hδ.ne', hsq2.ne', h1β₁.ne'])
    · rw [abs_of_nonneg (by positivity)]
      have hnum := (mul_le_of_le_one_left hp1'_nn hN_le).trans hp1_bd
      have hden : (1 - cfg.beta1) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ h1β₁.le hQ_ge 2
      exact ((div_le_div_of_nonneg_right hnum (sq_nonneg Q)).trans
        (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h1β₁) hden)).trans_eq
          (by field_simp [hδ.ne', h1β₁.ne'])

/-- Step-size-independent moment comparison constant
`C_{12}^* = (1 - β₁)^2 / ((1 - β₂) * (1 + β₂ - 2 * β₁))`. -/
def momentComparisonConst (β₁ β₂ : ℝ) : ℝ :=
  (1 - β₁) ^ 2 / ((1 - β₂) * (1 + β₂ - 2 * β₁))

/-- Unfolding equation for `momentComparisonConst`. -/
theorem momentComparisonConst_def (β₁ β₂ : ℝ) :
    momentComparisonConst β₁ β₂ = (1 - β₁) ^ 2 / ((1 - β₂) * (1 + β₂ - 2 * β₁)) := by rfl

private lemma one_add_beta2_sub_two_beta1_pos {β₁ β₂ : ℝ} (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1)
    (hβ₂₀ : 0 ≤ β₂) (hβ₁₂ : β₁ ≤ sqrt β₂) : 0 < 1 + β₂ - 2 * β₁ := by
  have hsq : β₁ ^ 2 ≤ β₂ := (pow_le_pow_left₀ hβ₁₀ hβ₁₂ 2).trans_eq (sq_sqrt hβ₂₀)
  nlinarith [sq_pos_of_pos (sub_pos.mpr hβ₁₁)]

/-- Strict positivity of `2 * momentRate α β₁ - momentRate α β₂` under `β₁ ≤ √β₂`. -/
theorem two_momentRate_sub_pos {α β₁ β₂ : ℝ} (hα : 0 < α) (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1)
    (hβ₂₀ : 0 ≤ β₂) (hβ₁₂ : β₁ ≤ sqrt β₂) : 0 < 2 * momentRate α β₁ - momentRate α β₂ := by
  rw [momentRate_def, momentRate_def, show 2 * ((1 - β₁) / α) - (1 - β₂) / α =
    (1 + β₂ - 2 * β₁) / α by ring]
  exact div_pos (one_add_beta2_sub_two_beta1_pos hβ₁₀ hβ₁₁ hβ₂₀ hβ₁₂) hα

/-- Strict positivity of `momentComparisonConst β₁ β₂` under `0 ≤ β₁ < 1`, `0 ≤ β₂ < 1`,
`β₁ ≤ √β₂`. -/
theorem momentComparisonConst_pos {β₁ β₂ : ℝ} (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1)
    (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1) (hβ₁₂ : β₁ ≤ sqrt β₂) :
    0 < momentComparisonConst β₁ β₂ := by
  rw [momentComparisonConst_def]
  exact div_pos (sq_pos_of_pos (sub_pos.mpr hβ₁₁))
    (mul_pos (sub_pos.mpr hβ₂₁) (one_add_beta2_sub_two_beta1_pos hβ₁₀ hβ₁₁ hβ₂₀ hβ₁₂))

private lemma intervalIntegral_mul_sq_le {a b : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ha : ContinuousOn a (Icc 0 t)) (hb : ContinuousOn b (Icc 0 t)) :
    (∫ τ in (0 : ℝ)..t, a τ * b τ) ^ 2 ≤
      (∫ τ in (0 : ℝ)..t, a τ ^ 2) * ∫ τ in (0 : ℝ)..t, b τ ^ 2 := by
  set A := ∫ τ in (0 : ℝ)..t, a τ ^ 2; set B := ∫ τ in (0 : ℝ)..t, b τ ^ 2
  set I := ∫ τ in (0 : ℝ)..t, a τ * b τ
  have hiA : IntervalIntegrable (fun τ ↦ a τ ^ 2) volume 0 t :=
    (uIcc_of_le ht ▸ ha.pow 2).intervalIntegrable
  have hiB : IntervalIntegrable (fun τ ↦ b τ ^ 2) volume 0 t :=
    (uIcc_of_le ht ▸ hb.pow 2).intervalIntegrable
  have hiI : IntervalIntegrable (fun τ ↦ a τ * b τ) volume 0 t :=
    (uIcc_of_le ht ▸ ha.mul hb).intervalIntegrable
  have hquad : ∀ r : ℝ, 0 ≤ A - 2 * r * I + r ^ 2 * B := fun r ↦ by
    have hnn : 0 ≤ ∫ τ in (0 : ℝ)..t, (a τ - r * b τ) ^ 2 :=
      intervalIntegral.integral_nonneg ht fun τ _ ↦ sq_nonneg _
    rw [show (fun τ ↦ (a τ - r * b τ) ^ 2) =
        fun τ ↦ (a τ ^ 2 - (2 * r) * (a τ * b τ)) + r ^ 2 * b τ ^ 2 by ext τ; ring,
      intervalIntegral.integral_add (hiA.sub (hiI.const_mul _)) (hiB.const_mul _),
      intervalIntegral.integral_sub hiA (hiI.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hnn; exact hnn
  have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg ht fun τ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hB_nn with hB0 | hBpos
  · rw [← hB0, mul_zero]; by_contra hIne
    have hI0 : I ≠ 0 := fun h0 ↦ hIne (by simp [h0])
    have hq := hquad ((A + 1) / (2 * I))
    rw [← hB0, mul_zero, add_zero,
      show 2 * ((A + 1) / (2 * I)) * I = A + 1 by field_simp [hI0]] at hq; linarith
  · have hmul : 0 ≤ (A - 2 * (I / B) * I + (I / B) ^ 2 * B) * B :=
      mul_nonneg (hquad (I / B)) hBpos.le
    have hsimp : (A - 2 * (I / B) * I + (I / B) ^ 2 * B) * B = A * B - I ^ 2 := by
      field_simp [hBpos.ne']; ring
    linarith

/-- Weighted Cauchy–Schwarz moment comparison
`‖firstOrderMoment1 cfg f θ t‖^2 ≤ momentComparisonConst cfg.beta1 cfg.beta2 * firstOrderMoment2`
under `β₁ ≤ √β₂`. -/
theorem norm_firstOrderMoment1_sq_le_mul_firstOrderMoment2 {d : ℕ} {cfg : AdamParams}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hα : 0 < cfg.lr) (hβ₁₀ : 0 ≤ cfg.beta1) (hβ₁₁ : cfg.beta1 < 1)
    (hβ₂₀ : 0 ≤ cfg.beta2) (hβ₂₁ : cfg.beta2 < 1) (hβ₁₂ : cfg.beta1 ≤ sqrt cfg.beta2)
    (ht : 0 ≤ t) (hg : ContinuousOn (fun s ↦ gradient f (θ s)) (Icc 0 t)) :
    ‖firstOrderMoment1 cfg f θ t‖ ^ 2 ≤
      momentComparisonConst cfg.beta1 cfg.beta2 * firstOrderMoment2 cfg f θ t := by
  set M₁ := firstOrderMoment1 cfg f θ t; set M₂ := firstOrderMoment2 cfg f θ t
  have hC_pos := momentComparisonConst_pos hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hβ₁₂
  by_cases hM₁ : M₁ = 0
  · rw [hM₁, norm_zero, sq, zero_mul]
    exact mul_nonneg hC_pos.le (firstOrderMoment2_nonneg f θ hα hβ₂₁ ht)
  · have hnorm_pos : 0 < ‖M₁‖ := norm_pos_iff.mpr hM₁; let u := ‖M₁‖⁻¹ • M₁
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm_pos.ne']
    have hu_inner : ⟪u, M₁⟫ = ‖M₁‖ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hnorm_pos.ne', one_mul]
    set H₁ := firstOrderKernel cfg.lr cfg.beta1; set H₂ := firstOrderKernel cfg.lr cfg.beta2
    have hgt_cont : ContinuousOn (fun τ ↦ gradient f (θ (t - τ))) (Icc 0 t) :=
      hg.comp (by fun_prop : Continuous fun τ : ℝ ↦ t - τ).continuousOn
        fun τ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hH1_cont := continuous_firstOrderKernel cfg.lr cfg.beta1
    have hH2_cont := continuous_firstOrderKernel cfg.lr cfg.beta2
    have hH2_pos : ∀ τ, 0 < H₂ τ := fun τ ↦ mul_pos (momentRate_pos hα hβ₂₁) (exp_pos _)
    have hint_vec : IntervalIntegrable (fun τ ↦ H₁ τ • gradient f (θ (t - τ))) volume 0 t :=
      (hH1_cont.continuousOn.smul (uIcc_of_le ht ▸ hgt_cont)).intervalIntegrable
    let a : ℝ → ℝ := fun τ ↦ H₁ τ / sqrt (H₂ τ)
    let b : ℝ → ℝ := fun τ ↦ sqrt (H₂ τ) * ⟪u, gradient f (θ (t - τ))⟫
    have hM1_scalar : ‖M₁‖ = ∫ τ in (0 : ℝ)..t, a τ * b τ := by
      rw [← hu_inner, ← innerSL_apply_apply ℝ u M₁]; dsimp only [M₁, a, b]
      rw [firstOrderMoment1_eq_sub_conv, ← (innerSL ℝ u).intervalIntegral_comp_comm hint_vec]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      simp only [map_smul, innerSL_apply_apply, smul_eq_mul]
      field_simp [(sqrt_pos.mpr (hH2_pos τ)).ne']
    have ha_cont : ContinuousOn a (Icc 0 t) :=
      hH1_cont.continuousOn.div hH2_cont.sqrt.continuousOn
        fun τ _ ↦ (sqrt_pos.mpr (hH2_pos τ)).ne'
    have hb_cont : ContinuousOn b (Icc 0 t) :=
      hH2_cont.sqrt.continuousOn.mul (continuousOn_const.inner hgt_cont)
    have hcs := intervalIntegral_mul_sq_le ht ha_cont hb_cont; rw [← hM1_scalar] at hcs
    have hA_le : (∫ τ in (0 : ℝ)..t, a τ ^ 2) ≤ momentComparisonConst cfg.beta1 cfg.beta2 := by
      set lam1 := momentRate cfg.lr cfg.beta1; set lam2 := momentRate cfg.lr cfg.beta2
      set mu := 2 * lam1 - lam2
      have hmu : 0 < mu := two_momentRate_sub_pos hα hβ₁₀ hβ₁₁ hβ₂₀ hβ₁₂
      have hlam2 : 0 < lam2 := momentRate_pos hα hβ₂₁
      have ha_eq : ∀ τ, a τ ^ 2 = (lam1 ^ 2 / lam2) * exp (-mu * τ) := fun τ ↦ by
        dsimp only [a]; rw [div_pow, sq_sqrt (hH2_pos τ).le]
        simp only [H₁, H₂, firstOrderKernel_def, lam1, lam2, mu]
        rw [mul_pow, ← exp_nat_mul, mul_div_mul_comm, ← exp_sub]; congr 2; push_cast; ring
      have hd_prim : ∀ x ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun τ ↦ -(lam1 ^ 2 / (lam2 * mu)) * exp (-mu * τ)) (a x ^ 2) x :=
        fun x _ ↦ ((((hasDerivAt_id' x).const_mul (-mu)).exp).const_mul
          (-(lam1 ^ 2 / (lam2 * mu)))).congr_deriv
            (by rw [ha_eq]; field_simp [hlam2.ne', hmu.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_prim
        (uIcc_of_le ht ▸ ha_cont.pow 2).intervalIntegrable]
      simp only [mul_zero, exp_zero, mul_one]
      have hconst_eq : lam1 ^ 2 / (lam2 * mu) = momentComparisonConst cfg.beta1 cfg.beta2 := by
        dsimp only [lam1, lam2, mu]
        rw [momentRate_def, momentRate_def, momentComparisonConst_def]
        have hden2 := one_add_beta2_sub_two_beta1_pos hβ₁₀ hβ₁₁ hβ₂₀ hβ₁₂
        field_simp [hα.ne', (sub_pos.mpr hβ₂₁).ne', hden2.ne']; ring
      linarith [show 0 ≤ (lam1 ^ 2 / (lam2 * mu)) * exp (-mu * t) by positivity]
    have hB_le : (∫ τ in (0 : ℝ)..t, b τ ^ 2) ≤ M₂ := by
      dsimp only [M₂]; rw [firstOrderMoment2_eq_sub_conv]
      have hb2_int := (uIcc_of_le ht ▸ hb_cont.pow 2).intervalIntegrable (μ := volume)
      have hmaj_int :=
        (hH2_cont.continuousOn.mul (uIcc_of_le ht ▸ (hgt_cont.norm).pow 2)).intervalIntegrable
          (μ := volume)
      refine intervalIntegral.integral_mono_on ht hb2_int hmaj_int fun τ _ ↦ ?_
      dsimp only [b]; rw [mul_pow, sq_sqrt (hH2_pos τ).le]
      refine mul_le_mul_of_nonneg_left ?_ (hH2_pos τ).le; rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_real_inner_le_norm u _).trans_eq (by rw [hu_norm, one_mul])) 2
    exact hcs.trans (mul_le_mul hA_le hB_le
      (intervalIntegral.integral_nonneg ht fun τ _ ↦ sq_nonneg _) hC_pos.le)

/-- Square-root form of the moment comparison inequality under `β₁ ≤ √β₂`. -/
theorem norm_firstOrderMoment1_le_sqrt_mul_sqrt {d : ℕ} {cfg : AdamParams}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hα : 0 < cfg.lr) (hβ₁₀ : 0 ≤ cfg.beta1) (hβ₁₁ : cfg.beta1 < 1)
    (hβ₂₀ : 0 ≤ cfg.beta2) (hβ₂₁ : cfg.beta2 < 1) (hβ₁₂ : cfg.beta1 ≤ sqrt cfg.beta2)
    (ht : 0 ≤ t) (hg : ContinuousOn (fun s ↦ gradient f (θ s)) (Icc 0 t)) :
    ‖firstOrderMoment1 cfg f θ t‖ ≤
      sqrt (momentComparisonConst cfg.beta1 cfg.beta2) * sqrt (firstOrderMoment2 cfg f θ t) := by
  have hsq := norm_firstOrderMoment1_sq_le_mul_firstOrderMoment2 hα hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hβ₁₂ ht hg
  have hC := (momentComparisonConst_pos hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hβ₁₂).le
  simpa only [sqrt_sq (norm_nonneg _), sqrt_mul hC] using sqrt_le_sqrt hsq

private lemma hasDerivWithinAt_zero_smul_of_bounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : ℝ → ℝ} {M : ℝ → E} {S : Set ℝ} {s B : ℝ}
    (hμ : ∀ u ∈ S, |μ u| ≤ B) (hMs : M s = 0) (hMd : HasDerivWithinAt M 0 S s) :
    HasDerivWithinAt (fun u ↦ μ u • M u) 0 S s := by
  rw [hasDerivWithinAt_iff_tendsto] at hMd ⊢; simp only [hMs, smul_zero, sub_zero] at hMd ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using hMd.const_mul B)
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [norm_smul, Real.norm_eq_abs, mul_left_comm]
  exact mul_le_mul_of_nonneg_right (hμ u hu) (by positivity)

private lemma contDiffOn_norm_sq_and_derivWithin_le {d : ℕ}
    {g : ℝ → EuclideanSpace ℝ (Fin d)} {T G₀ dG : ℝ} (hT : 0 < T)
    (hg : ContDiffOn ℝ 1 g (Icc 0 T)) (hG₀ : ∀ s ∈ Icc 0 T, ‖g s‖ ≤ G₀)
    (hdG : ∀ s ∈ Icc 0 T, ‖derivWithin g (Icc 0 T) s‖ ≤ dG) :
    ContDiffOn ℝ 1 (fun s ↦ ‖g s‖ ^ 2) (Icc 0 T) ∧
      ∀ s ∈ Icc 0 T, |derivWithin (fun u ↦ ‖g u‖ ^ 2) (Icc 0 T) s| ≤
        2 * max G₀ 0 * max dG 0 := by
  rw [show (fun s ↦ ‖g s‖ ^ 2) = fun s ↦ ⟪g s, g s⟫ from
    funext fun s ↦ (real_inner_self_eq_norm_sq (g s)).symm]
  refine ⟨hg.inner ℝ hg, fun s hs ↦ ?_⟩
  have hgd := (hg.differentiableOn one_ne_zero s hs).hasDerivWithinAt
  rw [(hgd.inner ℝ hgd).derivWithin (uniqueDiffOn_Icc hT s hs),
    real_inner_comm (g s) (derivWithin g (Icc 0 T) s), ← two_mul, abs_mul, abs_of_pos two_pos]
  exact (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm (g s) _).trans
    (mul_le_mul ((hG₀ s hs).trans (le_max_left G₀ 0)) ((hdG s hs).trans (le_max_left dG 0))
      (norm_nonneg _) (le_max_right G₀ 0))) two_pos.le).trans_eq (mul_assoc _ _ _).symm

/-- Uniform shift estimate for `firstOrderDrift`: away from `t = 0` and under `β₁ ≤ √β₂`, there
exists `C_shift > 0` independent of `α ∈ (0, α₀]`, `f`, and `θ` such that
`‖firstOrderDrift cfg f θ (t + α) - firstOrderDrift cfg f θ t‖ ≤ C_shift * α`. -/
theorem norm_firstOrderDrift_shift_sub_le {d : ℕ} {β₁ β₂ ε δ T α₀ G₀ dG : ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hβ₁₂ : β₁ ≤ sqrt β₂) (hε : 0 < ε) (hδ : 0 < δ) (hδT : δ < T)
    (hα₀ : α₀ ∈ Ioo 0 δ) :
    ∃ C_shift > 0, ∀ α ∈ Ioc 0 α₀, let cfg : AdamParams := ⟨α, β₁, β₂, ε⟩
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ → EuclideanSpace ℝ (Fin d)),
        ContDiffOn ℝ 1 (fun s ↦ gradient f (θ s)) (Icc 0 T) →
        (∀ s ∈ Icc 0 T, ‖gradient f (θ s)‖ ≤ G₀) →
        (∀ s ∈ Icc 0 T, ‖derivWithin (fun u ↦ gradient f (θ u)) (Icc 0 T) s‖ ≤ dG) →
        ∀ t ∈ Icc δ (T - cfg.lr),
          ‖firstOrderDrift cfg f θ (t + cfg.lr) - firstOrderDrift cfg f θ t‖ ≤
            C_shift * cfg.lr := by
  have hT : 0 < T := hδ.trans hδT
  let G₀' := max G₀ 0; let dG' := max dG 0; let dR' := 2 * G₀' * dG'
  let ε₀ := ε * sqrt (1 - β₂); have hε₀ : 0 < ε₀ := mul_pos hε (sqrt_pos.mpr (sub_pos.mpr hβ₂₁))
  let C_η0 := (1 - β₁)⁻¹; have hC_η0 : 0 < C_η0 := inv_pos.mpr (sub_pos.mpr hβ₁₁)
  let C_η1 := 1 / (2 * exp 1 * δ * sqrt (1 - β₂) * (1 - β₁)) + 1 / (exp 1 * δ * (1 - β₁) ^ 2)
  have hC_η1 : 0 < C_η1 := by positivity
  let ε₁ := ε / (2 * exp 1 * δ * sqrt (1 - β₂)); have hε₁ : 0 < ε₁ := div_pos hε (by positivity)
  let C_M1 := G₀' / (exp 1 * δ) + dG'; let C_M2 := G₀' ^ 2 / (exp 1 * δ) + dR'
  let C_12 := momentComparisonConst β₁ β₂
  have hC_12 : 0 < C_12 := momentComparisonConst_pos hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hβ₁₂
  let C_shift := 1 + (C_η1 * G₀' + C_η0 * C_M1) / ε₀ + (C_η0 * G₀' * ε₁) / ε₀ ^ 2 +
    (C_η0 / (2 * ε₀ ^ 2)) * sqrt C_12 * C_M2
  have hC_shift : 0 < C_shift := by
    have : 0 ≤ G₀' := le_max_right _ _; have : 0 ≤ dG' := le_max_right _ _; positivity
  refine ⟨C_shift, hC_shift, ?_⟩; intro α hα cfg f θ hg hG₀ hdG
  have hα_pos : 0 < cfg.lr := hα.1; have hαδ : cfg.lr ≤ δ := hα.2.trans hα₀.2.le
  have hG₀' : ∀ s ∈ Icc 0 T, ‖gradient f (θ s)‖ ≤ G₀' :=
    fun s hs ↦ (hG₀ s hs).trans (le_max_left _ _)
  have hdG' : ∀ s ∈ Icc 0 T, ‖derivWithin (fun u ↦ gradient f (θ u)) (Icc 0 T) s‖ ≤ dG' :=
    fun s hs ↦ (hdG s hs).trans (le_max_left _ _)
  obtain ⟨hr, hdR'⟩ := contDiffOn_norm_sq_and_derivWithin_le hT hg hG₀ hdG
  have hsub_δT : Icc δ T ⊆ Icc 0 T := Icc_subset_Icc hδ.le le_rfl
  have huI : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hderiv_bound : ∀ s ∈ Icc δ T, ∃ F' : EuclideanSpace ℝ (Fin d),
      HasDerivWithinAt (firstOrderDrift cfg f θ) F' (Icc δ T) s ∧ ‖F'‖ ≤ C_shift := by
    intro s hs; have hs0 : s ∈ Icc 0 T := hsub_δT hs
    rcases eq_or_lt_of_le (firstOrderMoment2_nonneg f θ hα_pos hβ₂₁ hs0.1) with hm2_0 | hm2_pos
    · obtain ⟨hgrad0, hm1_0⟩ :=
        firstOrderMoment1_eq_zero_and_gradient_eq_zero_of_firstOrderMoment2_eq_zero hα_pos hβ₂₁
          (hδ.trans_le hs.1) (hg.continuousOn.mono (Icc_subset_Icc le_rfl hs.2)) hm2_0.symm
      have hm1_deriv0 : HasDerivWithinAt (firstOrderMoment1 cfg f θ) 0 (Icc δ T) s := by
        simpa only [hgrad0 s ⟨hs0.1, le_rfl⟩, hm1_0, sub_self, smul_zero] using
          (hasDerivWithinAt_firstOrderMoment1 (cfg := cfg) hT.le hg.continuousOn hs0).mono hsub_δT
      have hμ_bdd : ∀ u ∈ Icc δ T, |(-effectiveStep cfg f θ u)| ≤ C_η0 / ε₀ := fun u hu ↦ by
        rw [abs_neg, abs_of_nonneg
          (effectiveStep_nonneg_of_lr_le f θ hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε hα_pos hαδ hu.1)]
        exact effectiveStep_le hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε hα_pos hαδ hu.1
      have hdF : HasDerivWithinAt (firstOrderDrift cfg f θ) 0 (Icc δ T) s :=
        (hasDerivWithinAt_zero_smul_of_bounded hμ_bdd hm1_0 hm1_deriv0).congr
          (fun u _ ↦ by rw [firstOrderDrift_def, neg_smul])
          (by rw [firstOrderDrift_def, neg_smul])
      exact ⟨0, hdF, by simpa only [norm_zero] using hC_shift.le⟩
    · obtain ⟨ε', hdε, hε'_nn, hε'_le⟩ :=
        hasDerivAt_adamEps_and_bounds hβ₂₀ hβ₂₁ hε hα_pos hαδ hδ hs.1
      obtain ⟨η', hdη, _, hη'_abs⟩ :=
        hasDerivAt_adamEta_and_bounds hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hα_pos hαδ hδ hs.1
      have hm1_d0 := hasDerivWithinAt_firstOrderMoment1 (cfg := cfg) hT.le hg.continuousOn hs0
      have hm2_d0 := hasDerivWithinAt_firstOrderMoment2 (cfg := cfg) hT.le hg.continuousOn hs0
      set m1' := derivWithin (firstOrderMoment1 cfg f θ) (Icc 0 T) s
      set m2' := derivWithin (firstOrderMoment2 cfg f θ) (Icc 0 T) s
      have hm1_d : HasDerivWithinAt (firstOrderMoment1 cfg f θ) m1' (Icc δ T) s :=
        (hm1_d0.derivWithin (huI s hs0) ▸ hm1_d0).mono hsub_δT
      have hm2_d : HasDerivWithinAt (firstOrderMoment2 cfg f θ) m2' (Icc δ T) s :=
        (hm2_d0.derivWithin (huI s hs0) ▸ hm2_d0).mono hsub_δT
      have hsqrt_m2 : HasDerivWithinAt (fun u ↦ sqrt (firstOrderMoment2 cfg f θ u))
          (m2' / (2 * sqrt (firstOrderMoment2 cfg f θ s))) (Icc δ T) s :=
        ((hasDerivAt_sqrt hm2_pos.ne').comp_hasDerivWithinAt s hm2_d).congr_deriv (by ring)
      set D := fun u ↦ sqrt (firstOrderMoment2 cfg f θ u) + adamEps cfg u
      have hDs_ge : ε₀ ≤ D s := le_add_of_nonneg_of_le (sqrt_nonneg _)
        (adamEps_ge_of_lr_le hε hβ₂₀ hβ₂₁ hα_pos hα.2 hα₀.2.le hs.1)
      have hDs_pos : 0 < D s := hε₀.trans_le hDs_ge
      have hdμ : HasDerivWithinAt (effectiveStep cfg f θ)
          ((η' * D s - adamEta cfg s * (m2' / (2 * sqrt (firstOrderMoment2 cfg f θ s)) + ε')) /
            D s ^ 2) (Icc δ T) s :=
        (hdη.hasDerivWithinAt.div (hsqrt_m2.add hdε.hasDerivWithinAt) hDs_pos.ne').congr
          (fun u _ ↦ effectiveStep_def cfg f θ u) (effectiveStep_def cfg f θ s)
      have hdF := ((hdμ.fun_smul hm1_d).neg).congr
        (fun u _ ↦ firstOrderDrift_def cfg f θ u) (firstOrderDrift_def cfg f θ s)
      refine ⟨_, hdF, ?_⟩
      set M₁s := firstOrderMoment1 cfg f θ s; set M₂s := firstOrderMoment2 cfg f θ s
      set ηs := adamEta cfg s; have hG0_at0 := hG₀' 0 ⟨le_rfl, hT.le⟩
      have hη_nn := adamEta_nonneg_of_lr_le hβ₁₀ hβ₁₁ hα_pos hαδ hs.1
      have hη_le : ηs ≤ C_η0 := adamEta_le_of_lr_le hβ₁₀ hβ₁₁ hβ₂₀ hα_pos hαδ hs.1
      have hM1_le : ‖M₁s‖ ≤ G₀' := norm_firstOrderMoment1_le hα_pos hβ₁₁ hs0.1
        (le_max_right _ _) fun u hu ↦ hG₀' u ⟨hu.1, hu.2.trans hs.2⟩
      have hm1'_le : ‖m1'‖ ≤ C_M1 :=
        (norm_derivWithin_firstOrderMoment1_le hα_pos hβ₁₁ hδ hg
          (fun u hu ↦ hdG' u ⟨hu.1, hu.2.trans hs.2⟩) hs).trans
          (add_le_add (div_le_div_of_nonneg_right hG0_at0 (by positivity)) le_rfl)
      have hm2'_le : |m2'| ≤ C_M2 :=
        (abs_derivWithin_firstOrderMoment2_le hα_pos hβ₂₁ hδ hr
          (fun u hu ↦ hdR' u ⟨hu.1, hu.2.trans hs.2⟩) hs).trans
          (add_le_add (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) hG0_at0 2) (by positivity)) le_rfl)
      have hratio_le : ‖M₁s‖ / sqrt M₂s ≤ sqrt C_12 :=
        (div_le_iff₀ (sqrt_pos.mpr hm2_pos)).mpr
          (norm_firstOrderMoment1_le_sqrt_mul_sqrt hα_pos hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hβ₁₂ hs0.1
            (hg.continuousOn.mono (Icc_subset_Icc le_rfl hs.2)))
      have hdecomp : -(effectiveStep cfg f θ s • m1' +
            ((η' * D s - ηs * (m2' / (2 * sqrt M₂s) + ε')) / D s ^ 2) • M₁s) =
          -((η' / D s) • M₁s + (ηs / D s) • m1') + ((ηs * ε') / D s ^ 2) • M₁s +
            ((ηs * m2') / (2 * D s ^ 2 * sqrt M₂s)) • M₁s := by
        rw [effectiveStep_def, show (η' * D s - ηs * (m2' / (2 * sqrt M₂s) + ε')) / D s ^ 2 =
          η' / D s - (ηs * ε') / D s ^ 2 - (ηs * m2') / (2 * D s ^ 2 * sqrt M₂s) by
          field_simp [hDs_pos.ne', (sqrt_pos.mpr hm2_pos).ne']; ring, sub_smul, sub_smul]; abel
      rw [hdecomp]; have hD2_ge : ε₀ ^ 2 ≤ D s ^ 2 := pow_le_pow_left₀ hε₀.le hDs_ge 2
      have hb1 : ‖-((η' / D s) • M₁s + (ηs / D s) • m1')‖ ≤
          (C_η1 * G₀' + C_η0 * C_M1) / ε₀ := by
        rw [norm_neg]; refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div,
          abs_of_pos hDs_pos, abs_of_nonneg hη_nn, div_mul_eq_mul_div, div_mul_eq_mul_div,
          ← add_div]
        exact (div_le_div_of_nonneg_right (add_le_add
          (mul_le_mul hη'_abs hM1_le (norm_nonneg _) hC_η1.le)
          (mul_le_mul hη_le hm1'_le (norm_nonneg _) hC_η0.le)) hDs_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) hε₀ hDs_ge)
      have hb2 : ‖((ηs * ε') / D s ^ 2) • M₁s‖ ≤ (C_η0 * G₀' * ε₁) / ε₀ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (mul_nonneg hη_nn hε'_nn),
          abs_of_pos (sq_pos_of_pos hDs_pos), div_mul_eq_mul_div]
        have hnum : ηs * ε' * ‖M₁s‖ ≤ C_η0 * G₀' * ε₁ :=
          (mul_le_mul (mul_le_mul hη_le hε'_le hε'_nn hC_η0.le) hM1_le (norm_nonneg _)
            (mul_nonneg hC_η0.le hε₁.le)).trans_eq (by ring)
        exact (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans
          (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hε₀) hD2_ge)
      have hb3 : ‖((ηs * m2') / (2 * D s ^ 2 * sqrt M₂s)) • M₁s‖ ≤
          (C_η0 / (2 * ε₀ ^ 2)) * sqrt C_12 * C_M2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hη_nn,
          abs_of_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos hDs_pos)) (sqrt_pos.mpr hm2_pos)),
          show (ηs * |m2'| / (2 * D s ^ 2 * sqrt M₂s)) * ‖M₁s‖ =
            (ηs / (2 * D s ^ 2)) * (‖M₁s‖ / sqrt M₂s) * |m2'| by
            field_simp [hDs_pos.ne', (sqrt_pos.mpr hm2_pos).ne']]
        have hfac1 : ηs / (2 * D s ^ 2) ≤ C_η0 / (2 * ε₀ ^ 2) :=
          (div_le_div_of_nonneg_right hη_le (by positivity)).trans
            (div_le_div_of_nonneg_left hC_η0.le (by positivity) (by linarith))
        exact mul_le_mul (mul_le_mul hfac1 hratio_le (by positivity) (by positivity))
          hm2'_le (abs_nonneg _) (by positivity)
      have htot := ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
        (add_le_add (add_le_add hb1 hb2) hb3)
      dsimp only [C_shift]; linarith
  choose F' hF'_deriv hF'_bound using fun s (hs : s ∈ Icc δ T) ↦ hderiv_bound s hs
  intro t ht
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := firstOrderDrift cfg f θ) (f' := fun s ↦ if hs : s ∈ Icc δ T then F' s hs else 0)
    (s := Icc δ T) (x := t) (y := t + cfg.lr) (C := C_shift)
    (fun s hs ↦ by simp only [hs, ↓reduceDIte]; exact hF'_deriv s hs)
    (fun s hs ↦ by simp only [hs, ↓reduceDIte]; exact hF'_bound s hs) (convex_Icc δ T)
    ⟨ht.1, by linarith [ht.2, hα_pos]⟩ ⟨by linarith [ht.1, hα_pos], by linarith [ht.2]⟩
  simpa only [add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos hα_pos] using hmvt

/-- Perturbed unshifted first-order drift form on `Icc δ (T - α)`: combining small-step moment
recovery with the uniform shift estimate yields
`‖θ'(t) - firstOrderDrift cfg f θ t‖ ≤ C_R * adamRho cfg`. -/
theorem norm_deriv_sub_firstOrderDrift_le {d : ℕ} {β₁ β₂ ε δ T α₀ G₀ G₂ R₂ C_T : ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hβ₁₂ : β₁ ≤ sqrt β₂) (hε : 0 < ε) (hδ : 0 < δ) (hδT : δ < T)
    (hα₀ : α₀ ∈ Ioo 0 δ) :
    ∃ C_R > 0, ∀ α ∈ Ioc 0 α₀, let cfg : AdamParams := ⟨α, β₁, β₂, ε⟩
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ → EuclideanSpace ℝ (Fin d)),
        ContDiffOn ℝ 2 (fun t ↦ gradient f (θ t)) (Icc 0 T) →
        ContDiffOn ℝ 2 (fun t ↦ ‖gradient f (θ t)‖ ^ 2) (Icc 0 T) →
        (∀ t ∈ Icc 0 T, ‖gradient f (θ t)‖ ≤ G₀) →
        (∀ t ∈ Icc 0 T,
          ‖iteratedDerivWithin 2 (fun s ↦ gradient f (θ s)) (Icc 0 T) t‖ ≤ G₂) →
        (∀ t ∈ Icc 0 T,
          ‖iteratedDerivWithin 2 (fun s ↦ ‖gradient f (θ s)‖ ^ 2) (Icc 0 T) t‖ ≤ R₂) →
        (∀ t ∈ Icc δ T, 0 ≤ adamMoment2 cfg f θ t) →
        (∀ t ∈ Icc δ (T - cfg.lr), ‖deriv (deriv θ) t‖ ≤ C_T) →
        SolvesInertialAdamOn cfg f θ (Icc δ (T - cfg.lr)) →
        ∀ t ∈ Icc δ (T - cfg.lr),
          ‖deriv θ t - firstOrderDrift cfg f θ t‖ ≤ C_R * adamRho cfg := by
  have hT : 0 < T := hδ.trans hδT
  let G₀' := max G₀ 0; let G₂' := max G₂ 0; let CT' := max C_T 0
  let dG := 4 * G₀' / T + G₂' * T / 4
  obtain ⟨_, _, C_rec, hC_rec, H_rec⟩ := alpha_recovery_uniform (d := d)
    (G₀ := G₀) (G₂ := G₂) (R₂ := R₂) (C_T := C_T) hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε hδ hδT hα₀
  obtain ⟨C_sh, hC_sh, H_sh⟩ := norm_firstOrderDrift_shift_sub_le (d := d)
    (G₀ := G₀) (dG := dG) hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hβ₁₂ hε hδ hδT hα₀
  let C_R := (1 - β₁)⁻¹ * C_rec + CT' / 2 + C_sh
  have hC_R : 0 < C_R := by
    have : 0 < (1 - β₁)⁻¹ := inv_pos.mpr (sub_pos.mpr hβ₁₁)
    have : 0 ≤ CT' := le_max_right _ _; positivity
  refine ⟨C_R, hC_R, ?_⟩; intro α hα cfg f θ hg2 hgn2 hG₀ hG₂ hR₂ hv2 hddθ hsol t ht
  have hα_pos : 0 < cfg.lr := hα.1; have hαδ : cfg.lr ≤ δ := hα.2.trans hα₀.2.le
  obtain ⟨_, _, _, hforce, _⟩ := H_rec α hα f θ hg2 hgn2 hG₀ hG₂ hR₂ hv2
  have hdG_bd : ∀ s ∈ Icc 0 T, ‖derivWithin (fun u ↦ gradient f (θ u)) (Icc 0 T) s‖ ≤ dG :=
    norm_derivWithin_le_of_contDiffOn_two hT hg2
      (fun s hs ↦ (hG₀ s hs).trans (le_max_left _ _))
      (fun s hs ↦ (hG₂ s hs).trans (le_max_left _ _))
  have hsh := H_sh α hα f θ (hg2.of_le (by norm_num)) hG₀ hdG_bd t ht
  set s := t + cfg.lr; have hs : s ∈ Icc δ T := ⟨by linarith [ht.1, hα_pos], by linarith [ht.2]⟩
  have hpert : ‖deriv θ t - firstOrderDrift cfg f θ s‖ ≤
      ((1 - β₁)⁻¹ * C_rec + CT' / 2) * adamRho cfg := by
    rw [show deriv θ t - firstOrderDrift cfg f θ s =
      -(adamEta cfg s • (adamNormalizedForce cfg f θ s - firstOrderNormalizedForce cfg f θ s)) -
        (cfg.lr / 2) • deriv (deriv θ) t by
      rw [firstOrderDrift_eq_neg_eta_smul, smul_sub,
        eq_sub_of_add_eq' (solvesInertialAdamOn_iff.mp hsol t ht)]; abel]
    have heta0 := adamEta_nonneg_of_lr_le hβ₁₀ hβ₁₁ hα_pos hαδ hs.1
    have heta1 := adamEta_le_of_lr_le hβ₁₀ hβ₁₁ hβ₂₀ hα_pos hαδ hs.1
    have hρ_nn : 0 ≤ adamRho cfg := hα_pos.le.trans (lr_le_adamRho cfg)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg heta0, abs_of_pos (half_pos hα_pos)]
    have hmax_le :
        max ((cfg.lr / (1 - cfg.beta1)) ^ 2) (cfg.lr / (1 - cfg.beta2)) ≤ adamRho cfg := by
      rw [adamRho_def]; exact le_max_right _ _
    have hb1 : adamEta cfg s *
        ‖adamNormalizedForce cfg f θ s - firstOrderNormalizedForce cfg f θ s‖ ≤
        (1 - β₁)⁻¹ * C_rec * adamRho cfg :=
      ((mul_le_mul heta1 (hforce s hs) (norm_nonneg _)
        (inv_nonneg.mpr (sub_pos.mpr hβ₁₁).le)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmax_le hC_rec.le)
          (inv_nonneg.mpr (sub_pos.mpr hβ₁₁).le))).trans_eq (by ring)
    have hb2 : (cfg.lr / 2) * ‖deriv (deriv θ) t‖ ≤ (CT' / 2) * adamRho cfg :=
      (mul_le_mul (div_le_div_of_nonneg_right (lr_le_adamRho cfg) zero_le_two)
        ((hddθ t ht).trans (le_max_left C_T 0)) (norm_nonneg _)
        (div_nonneg hρ_nn zero_le_two)).trans_eq (by ring)
    exact (add_le_add hb1 hb2).trans_eq (by ring)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (firstOrderDrift cfg f θ s) _).trans
    ((add_le_add hpert
      (hsh.trans (mul_le_mul_of_nonneg_left (lr_le_adamRho cfg) hC_sh.le))).trans_eq
      (by dsimp only [C_R]; ring))

/-! ### 4. Lyapunov Functional Differentiability and Dissipation Step -/

private lemma continuous_gradient_of_contDiff_one {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (gradient f) := by
  have heq : gradient f = (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ∘ fderiv ℝ f := by
    ext x i
    exact congrArg (fun v ↦ v i) ((toDual ℝ (EuclideanSpace ℝ (Fin d))).symm_apply_eq.mpr
      (toDual_gradient (f := f) (x := x)).symm).symm
  rw [heq]
  exact (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
    (hf.continuous_fderiv one_ne_zero)

private lemma hasDerivWithinAt_objectiveGap {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {fStar : ℝ} {θ : ℝ → EuclideanSpace ℝ (Fin d)} {θ' : EuclideanSpace ℝ (Fin d)}
    {S : Set ℝ} {t : ℝ} (hf : ContDiff ℝ 1 f) (hθ : HasDerivWithinAt θ θ' S t) :
    HasDerivWithinAt (objectiveGap f fStar θ) ⟪gradient f (θ t), θ'⟫ S t := by
  have hcomp := (hf.differentiable one_ne_zero (θ t)).hasFDerivAt.comp_hasDerivWithinAt t hθ
  rw [← inner_gradient_left] at hcomp
  exact (hcomp.sub_const fStar).congr (fun s _ ↦ (objectiveGap_def f fStar θ s).symm)
    (objectiveGap_def f fStar θ t).symm

/-- Pointwise Lyapunov dissipation step on `Icc δ (T - α)`: given `0 ≤ β₁ < 1`, `0 ≤ β₂ < 1`,
`β₁ ≤ √β₂`, `0 < ε`, `0 < δ`, and `0 ≤ G₀`, there exist `α₀ ∈ Ioo 0 δ` and `c₀ > 0` depending
only on `(β₁, β₂, ε, δ, G₀)` such that `adamLyapunov cfg f fStar θ` is continuous on
`Icc δ (T - α)` and its within-interval derivative satisfies
`V'(t) ≤ -c₀ * ‖M₁(t)‖^2 + ⟪∇f(θ(t)), θ'(t) - firstOrderDrift cfg f θ t⟫`. -/
theorem exists_lyapunov_dissipation_step {d : ℕ} {β₁ β₂ ε δ G₀ : ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hβ₁₂ : β₁ ≤ sqrt β₂) (hε : 0 < ε) (hδ : 0 < δ) (hG₀ : 0 ≤ G₀) :
    ∃ α₀ ∈ Ioo 0 δ, ∃ c₀ > 0,
      ∀ α ∈ Ioc 0 α₀, let cfg : AdamParams := ⟨α, β₁, β₂, ε⟩
        ∀ {T : ℝ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (fStar : ℝ)
          (θ : ℝ → EuclideanSpace ℝ (Fin d)),
          ContDiff ℝ 1 f →
          ContDiffOn ℝ 1 θ (Icc 0 T) →
          (∀ s ∈ Icc 0 T, ‖gradient f (θ s)‖ ≤ G₀) →
          δ ≤ T - cfg.lr →
          ContinuousOn (adamLyapunov cfg f fStar θ) (Icc δ (T - cfg.lr)) ∧
          ∀ t ∈ Icc δ (T - cfg.lr),
            ∃ v' : ℝ,
              HasDerivWithinAt (adamLyapunov cfg f fStar θ) v' (Icc δ (T - cfg.lr)) t ∧
              v' ≤ -c₀ * ‖firstOrderMoment1 cfg f θ t‖ ^ 2 +
                ⟪gradient f (θ t), derivWithin θ (Icc 0 T) t - firstOrderDrift cfg f θ t⟫ := by
  let C_η := 1 / (2 * exp 1 * δ * (1 - β₂)); have hC_η_pos : 0 < C_η := by positivity
  let α₀ := min (δ / 2) ((1 - β₁) / (2 * C_η))
  have hα₀_mem : α₀ ∈ Ioo 0 δ := ⟨lt_min (half_pos hδ) (div_pos (sub_pos.mpr hβ₁₁) (by positivity)),
    (min_le_left _ _).trans_lt (half_lt_self hδ)⟩
  let μ_min := sqrt (1 - β₂) / (G₀ + ε)
  have hμ_min_pos : 0 < μ_min := div_pos (sqrt_pos.mpr (sub_pos.mpr hβ₂₁)) (by linarith)
  let c₀ := μ_min / 4; refine ⟨α₀, hα₀_mem, c₀, div_pos hμ_min_pos (by norm_num), ?_⟩
  intro α hα cfg T f fStar θ hf hθ hG hδT
  have hα_pos : 0 < cfg.lr := hα.1; have hαδ : cfg.lr ≤ δ := hα.2.trans hα₀_mem.2.le
  have hT_pos : 0 < T := by linarith
  let J := Icc δ (T - cfg.lr); have hJ_sub : J ⊆ Icc 0 T := Icc_subset_Icc hδ.le (by linarith)
  have hg_cont : ContinuousOn (fun s ↦ gradient f (θ s)) (Icc 0 T) :=
    (continuous_gradient_of_contDiff_one hf).comp_continuousOn hθ.continuousOn
  have hM1_c1 := contDiffOn_firstOrderMoment1 (cfg := cfg) hT_pos.le hg_cont
  have hM2_cont : ContinuousOn (firstOrderMoment2 cfg f θ) (Icc 0 T) := by
    rw [firstOrderMoment2_eq_expConv]
    exact (contDiffOn_expConv_Icc hT_pos.le ((hg_cont.norm).pow 2)).continuousOn
  have heta_cont : ContinuousOn (adamEta cfg) J := fun s hs ↦
    (hasDerivAt_adamEta_and_bounds hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hα_pos hαδ hδ hs.1).choose_spec.1
      |>.continuousAt.continuousWithinAt
  have heps_cont : ContinuousOn (adamEps cfg) J := fun s hs ↦
    (hasDerivAt_adamEps_and_bounds hβ₂₀ hβ₂₁ hε hα_pos hαδ hδ hs.1).choose_spec.1
      |>.continuousAt.continuousWithinAt
  have hμ_cont : ContinuousOn (effectiveStep cfg f θ) J := by
    rw [funext (effectiveStep_def cfg f θ)]
    exact heta_cont.div (((hM2_cont.mono hJ_sub).sqrt).add heps_cont) fun s hs ↦
      (add_pos_of_nonneg_of_pos (sqrt_nonneg _)
        (adamEps_pos_of_lr_le hε hβ₂₀ hβ₂₁ hα_pos hαδ hs.1)).ne'
  have hV_cont : ContinuousOn (adamLyapunov cfg f fStar θ) J := by
    rw [funext (adamLyapunov_def cfg f fStar θ)]
    have hgap_c : ContinuousOn (objectiveGap f fStar θ) J := by
      rw [funext (objectiveGap_def f fStar θ)]
      exact (hf.continuous.comp_continuousOn (hθ.continuousOn.mono hJ_sub)).sub continuousOn_const
    exact hgap_c.add ((hμ_cont.div_const _).mul (((hM1_c1.continuousOn.mono hJ_sub).norm).pow 2))
  refine ⟨hV_cont, fun t ht ↦ ?_⟩; have ht0 : t ∈ Icc 0 T := hJ_sub ht
  set lam1 := momentRate cfg.lr cfg.beta1; set lam2 := momentRate cfg.lr cfg.beta2
  have hlam1_pos : 0 < lam1 := momentRate_pos hα_pos hβ₁₁
  have hθ_d := ((hθ.differentiableOn one_ne_zero t ht0).hasDerivWithinAt).mono hJ_sub
  have hgap_d := hasDerivWithinAt_objectiveGap (fStar := fStar) hf hθ_d
  have hm1_d := (hasDerivWithinAt_firstOrderMoment1 (cfg := cfg) hT_pos.le hg_cont ht0).mono hJ_sub
  have hu_d : HasDerivWithinAt (fun s ↦ ‖firstOrderMoment1 cfg f θ s‖ ^ 2)
      (2 * lam1 * (⟪firstOrderMoment1 cfg f θ t, gradient f (θ t)⟫ -
        ‖firstOrderMoment1 cfg f θ t‖ ^ 2)) J t := by
    rw [show (fun s ↦ ‖firstOrderMoment1 cfg f θ s‖ ^ 2) =
      fun s ↦ ⟪firstOrderMoment1 cfg f θ s, firstOrderMoment1 cfg f θ s⟫ from
        funext fun s ↦ (real_inner_self_eq_norm_sq _).symm]
    refine (hm1_d.inner ℝ hm1_d).congr_deriv ?_
    rw [real_inner_comm _ (lam1 • _), ← two_mul, real_inner_smul_right, inner_sub_right,
      real_inner_self_eq_norm_sq]; dsimp only [lam1]; ring
  rcases eq_or_lt_of_le (firstOrderMoment2_nonneg f θ hα_pos hβ₂₁ ht0.1) with hm2_0 | hm2_pos
  · obtain ⟨hgrad0, hm1_0⟩ :=
      firstOrderMoment1_eq_zero_and_gradient_eq_zero_of_firstOrderMoment2_eq_zero hα_pos hβ₂₁
        (hδ.trans_le ht.1) (hg_cont.mono (Icc_subset_Icc le_rfl ht0.2)) hm2_0.symm
    have hgt0 : gradient f (θ t) = 0 := hgrad0 t ⟨ht0.1, le_rfl⟩
    have hu_d0 : HasDerivWithinAt (fun s ↦ ‖firstOrderMoment1 cfg f θ s‖ ^ 2) 0 J t := by
      simpa only [hm1_0, hgt0, inner_zero_left, norm_zero, sq, mul_zero, sub_self] using hu_d
    have hcoeff_bdd : ∀ u ∈ J, |effectiveStep cfg f θ u / (2 * lam1)| ≤
        ((1 - β₁)⁻¹ / (cfg.eps * sqrt (1 - β₂))) / (2 * lam1) := fun u hu ↦ by
      rw [abs_of_nonneg (div_nonneg
        (effectiveStep_nonneg_of_lr_le f θ hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε hα_pos hαδ hu.1) (by positivity))]
      exact div_le_div_of_nonneg_right
        (effectiveStep_le hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε hα_pos hαδ hu.1) (by positivity)
    have hW_d0 : HasDerivWithinAt
        (fun u ↦ (effectiveStep cfg f θ u / (2 * lam1)) * ‖firstOrderMoment1 cfg f θ u‖ ^ 2)
        0 J t := by
      simpa only [smul_eq_mul] using
        hasDerivWithinAt_zero_smul_of_bounded hcoeff_bdd (by simp [hm1_0]) hu_d0
    have hgap_d0 : HasDerivWithinAt (objectiveGap f fStar θ) 0 J t := by
      simpa only [hgt0, inner_zero_left] using hgap_d
    refine ⟨0, ((hgap_d0.add hW_d0).congr_deriv (add_zero 0)).congr
      (fun u _ ↦ (adamLyapunov_def cfg f fStar θ u).symm)
      (adamLyapunov_def cfg f fStar θ t).symm, by simp [hm1_0, hgt0]⟩
  · obtain ⟨ε', hdε, hε'_nn, _⟩ := hasDerivAt_adamEps_and_bounds hβ₂₀ hβ₂₁ hε hα_pos hαδ hδ ht.1
    obtain ⟨η', hdη, hη'_le, _⟩ :=
      hasDerivAt_adamEta_and_bounds hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hα_pos hαδ hδ ht.1
    have hm2_d :=
      (hasDerivWithinAt_firstOrderMoment2 (cfg := cfg) hT_pos.le hg_cont ht0).mono hJ_sub
    set M₁t := firstOrderMoment1 cfg f θ t; set M₂t := firstOrderMoment2 cfg f θ t
    set gt := gradient f (θ t); set m2' := lam2 * (‖gt‖ ^ 2 - M₂t)
    set D := fun u ↦ sqrt (firstOrderMoment2 cfg f θ u) + adamEps cfg u
    set D' := m2' / (2 * sqrt M₂t) + ε'
    have hDt_pos : 0 < D t := add_pos_of_pos_of_nonneg (sqrt_pos.mpr hm2_pos)
      (adamEps_pos_of_lr_le hε hβ₂₀ hβ₂₁ hα_pos hαδ ht.1).le
    have hsqrt_d : HasDerivWithinAt (fun u ↦ sqrt (firstOrderMoment2 cfg f θ u))
        (m2' / (2 * sqrt M₂t)) J t :=
      ((hasDerivAt_sqrt hm2_pos.ne').comp_hasDerivWithinAt t hm2_d).congr_deriv (by ring)
    set μt := effectiveStep cfg f θ t; set μ' := (η' * D t - adamEta cfg t * D') / (D t) ^ 2
    have hdμ : HasDerivWithinAt (effectiveStep cfg f θ) μ' J t :=
      (hdη.hasDerivWithinAt.div (hsqrt_d.add hdε.hasDerivWithinAt)
        hDt_pos.ne').congr (fun u _ ↦ effectiveStep_def cfg f θ u)
          (effectiveStep_def cfg f θ t)
    have hdV := (hgap_d.add ((hdμ.div_const (2 * lam1)).mul hu_d)).congr
      (fun u _ ↦ (adamLyapunov_def cfg f fStar θ u).symm)
      (adamLyapunov_def cfg f fStar θ t).symm
    refine ⟨_, hdV, ?_⟩
    have hcancel_inner :
        ⟪gt, derivWithin θ (Icc 0 T) t⟫ + ((μ' / (2 * lam1)) * ‖M₁t‖ ^ 2 +
            (μt / (2 * lam1)) * (2 * lam1 * (⟪M₁t, gt⟫ - ‖M₁t‖ ^ 2))) =
        (μ' / (2 * lam1) - μt) * ‖M₁t‖ ^ 2 +
          ⟪gt, derivWithin θ (Icc 0 T) t - firstOrderDrift cfg f θ t⟫ := by
      have hdrift_in : ⟪gt, firstOrderDrift cfg f θ t⟫ = -μt * ⟪M₁t, gt⟫ := by
        rw [firstOrderDrift_def, inner_neg_right, real_inner_smul_right, real_inner_comm]; ring
      rw [inner_sub_right, hdrift_in]; field_simp [hlam1_pos.ne']; ring
    rw [hcancel_inner]; refine add_le_add ?_ le_rfl
    have hμt_ge : μ_min ≤ μt := effectiveStep_ge hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε hα_pos hαδ ht.1 hG₀
      fun s hs ↦ hG s ⟨hs.1, hs.2.trans ht0.2⟩
    have hμt_pos : 0 < μt := hμ_min_pos.trans_le hμt_ge
    have hlam2_pos : 0 < lam2 := momentRate_pos hα_pos hβ₂₁
    have hD'_ge : -(lam2 / 2) * D t ≤ D' := by
      have hm2'_ge : -lam2 * M₂t ≤ m2' := by dsimp only [m2']; nlinarith [sq_nonneg ‖gt‖]
      have hsq_pos : 0 < sqrt M₂t := sqrt_pos.mpr hm2_pos
      have hdiv_ge : -(lam2 / 2) * sqrt M₂t ≤ m2' / (2 * sqrt M₂t) := by
        have heq_div : -(lam2 / 2) * sqrt M₂t = (-lam2 * M₂t) / (2 * sqrt M₂t) := by
          rw [eq_div_iff (mul_ne_zero two_ne_zero hsq_pos.ne')]
          calc -(lam2 / 2) * sqrt M₂t * (2 * sqrt M₂t)
              = -lam2 * (sqrt M₂t * sqrt M₂t) := by ring
            _ = -lam2 * M₂t := by rw [mul_self_sqrt hm2_pos.le]
        rw [heq_div]; exact div_le_div_of_nonneg_right hm2'_ge (by positivity)
      have heps_pos := adamEps_pos_of_lr_le hε hβ₂₀ hβ₂₁ hα_pos hαδ ht.1
      have hle_D : sqrt M₂t ≤ D t := by dsimp only [D]; linarith
      dsimp only [D']; nlinarith
    have hμ'_le : μ' ≤ μt * (C_η + lam2 / 2) := by
      have hμ_eq : adamEta cfg t / D t = μt := (effectiveStep_def cfg f θ t).symm
      have h1 : μ' = η' / D t - μt * (D' / D t) := by
        dsimp only [μ']; rw [← hμ_eq]; field_simp [hDt_pos.ne']
      have h2 : η' / D t ≤ C_η * μt := by
        rw [← hμ_eq, ← mul_div_assoc]; exact div_le_div_of_nonneg_right hη'_le hDt_pos.le
      have h3 : -(lam2 / 2) ≤ D' / D t := (le_div_iff₀ hDt_pos).mpr hD'_ge
      rw [h1]; nlinarith
    have hratio1 : C_η / (2 * lam1) ≤ 1 / 4 := by
      have hα_le : cfg.lr ≤ (1 - β₁) / (2 * C_η) := hα.2.trans (min_le_right _ _)
      dsimp only [lam1, cfg] at hα_pos hα_le ⊢
      rw [momentRate_def, show C_η / (2 * ((1 - β₁) / α)) =
        (C_η * α) / (2 * (1 - β₁)) by field_simp [hα_pos.ne']]
      exact (div_le_iff₀ (mul_pos two_pos (sub_pos.mpr hβ₁₁))).mpr (by
        have hmul := mul_le_mul_of_nonneg_left hα_le hC_η_pos.le
        have hsimp : C_η * ((1 - β₁) / (2 * C_η)) = (1 - β₁) / 2 := by field_simp [hC_η_pos.ne']
        linarith)
    have hratio2 : (lam2 / 2) / (2 * lam1) ≤ 1 / 2 := by
      dsimp only [lam1, lam2, cfg] at hα_pos ⊢
      rw [momentRate_def, momentRate_def,
        show ((1 - β₂) / α / 2) / (2 * ((1 - β₁) / α)) =
          (1 - β₂) / (4 * (1 - β₁)) by field_simp [hα_pos.ne']; ring]
      have hgap := one_add_beta2_sub_two_beta1_pos hβ₁₀ hβ₁₁ hβ₂₀ hβ₁₂
      exact (div_le_iff₀ (by linarith [sub_pos.mpr hβ₁₁])).mpr (by linarith)
    have hcoeff_le : μ' / (2 * lam1) - μt ≤ -c₀ := by
      have hdiv_le : μ' / (2 * lam1) ≤ μt * (C_η / (2 * lam1) + (lam2 / 2) / (2 * lam1)) :=
        (div_le_div_of_nonneg_right hμ'_le (by positivity)).trans_eq
          (by field_simp [hlam1_pos.ne'])
      have hq : μ' / (2 * lam1) - μt ≤ -(1 / 4) * μt := by nlinarith
      dsimp only [c₀]; linarith
    exact mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg _)

end Papers.arxiv_2602_09101
