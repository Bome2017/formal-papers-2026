/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Chayti, Mohamad Fakhouri, "RanSOM:
   Second-Order Momentum with Randomized Scaling for Constrained and Unconstrained
   Optimization", arXiv:2602.06824 (v3), https://arxiv.org/abs/2602.06824v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Optimization.Conic.AsymptoticConic.DualNorm
public import Papers.arxiv_2602_06824.Defs
public import TauCeti.Analysis.InnerProductSpace.Polar.Finite
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.PartialIsometry
import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Geometric Smoothness, Pointwise $(L_0, L_1)$ Grönwall Bounds, and Geometries

Quadratic upper bounds and gradient Lipschitz inequalities from geometric Hessian operator-norm
bounds on convex sets, ray Grönwall estimates and Taylor integral bounds under pointwise
$(L_0, L_1)$-smoothness, effective smoothness over compact sets, $\ell_\infty$ geometry (SignSGD)
on `EuclideanSpace ℝ (Fin n)`, spectral-norm geometry (Muon) on real matrices `Matrix m n ℝ`, and
equivalence between `dualNorm` / `HasNormCompatibility` and the dual-norm formulation on
finite-dimensional spaces.

## Main declarations

- **Operator and gradient bounds**: `HasGlobalHessianBound.opNorm_le`,
  `grad_sub_norm_le_of_hessian_bound_on_convex`, `HasGlobalHessianBound.grad_sub_norm_le`.
- **Quadratic descent and compact smoothness**: `quad_bound_of_hessian_bound_on_convex`,
  `HasGlobalHessianBound.hasStepQuadraticBound`,
  `HasPointwiseL0L1HessianBound.exists_effective_smoothness_on_compact`,
  `HasLocalL0L1HessianBound.exists_effective_smoothness_on_compact`.
- **Pointwise $(L_0, L_1)$ ray Grönwall estimates**:
  `HasPointwiseL0L1HessianBound.ray_grad_dualNorm_le`,
  `HasPointwiseL0L1HessianBound.ray_curvature_le`,
  `HasPointwiseL0L1HessianBound.ray_geomOpNorm_le`,
  `HasPointwiseL0L1HessianBound.taylor_ray_le`,
  `HasPointwiseL0L1HessianBound.abs_ray_sub_le`,
  `HasPointwiseL0L1HessianBound.ray_grad_sub_dualNorm_le`.
- **$\ell_\infty$ geometry**: `linfSeminorm`, `linfSeminorm_apply`, `linfSeminorm_eq_zero_iff`,
  `dualNorm_linfSeminorm`, `isBallLmo_linfBallLmo`, `hasNormCompatibility_linfSeminorm`.
- **Spectral geometry (Muon)**: `matrixNuclearNorm`, `matrixPolarFactor`, `spectralSeminorm`,
  `spectralSeminorm_apply`, `spectralSeminorm_eq_zero_iff`, `spectralBallLmo`,
  `spectralBallLmo_def`, `dualNorm_spectralSeminorm`, `isBallLmo_spectralBallLmo`,
  `hasNormCompatibility_spectralSeminorm`.
- **Dual-norm bridge**: `dualNorm_eq_convex_dualNorm`, `hasNormCompatibility_iff_dual`.

## Source correspondence

Formalizes Section 3.3, Section 4.1, Assumption 4.2,
Assumption 4.3, Appendix C.3,
C.5, C.6, and C.7 of `preprint.tex` and
`appendix_body.tex` (`arXiv:2602.06824v3`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_06824

open Filter MeasureTheory Set
open scoped BigOperators NNReal RealInnerProductSpace Topology

/-! ### Operator norm, gradient Lipschitz, and quadratic Taylor bounds -/

section HessianBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma opNorm_le_of_geomOpNorm_le {N : Seminorm ℝ E} (hN_zero : ∀ x : E, N x = 0 → x = 0)
    {κ L : ℝ} (hN : HasNormCompatibility N κ) (hL : 0 ≤ L) {H : E →L[ℝ] E}
    (hH : geomOpNorm N H ≤ L) : ‖H‖ ≤ κ ^ 2 * L := by
  have hκ0 : 0 ≤ κ := zero_le_one.trans hN.one_le
  refine ContinuousLinearMap.opNorm_le_bound H (mul_nonneg (sq_nonneg κ) hL) fun u ↦ ?_
  have h1 : ‖H u‖ ≤ κ * dualNorm N (H u) := hN.norm_le_mul_dualNorm (H u)
  have h2 : dualNorm N (H u) ≤ geomOpNorm N H * N u :=
    dualNorm_apply_le_geomOpNorm hN_zero hN H u
  have h3 : geomOpNorm N H * N u ≤ L * N u :=
    mul_le_mul_of_nonneg_right hH (apply_nonneg N u)
  have h4 : L * N u ≤ L * (κ * ‖u‖) :=
    mul_le_mul_of_nonneg_left (hN.apply_le_mul u) hL
  calc
    ‖H u‖ ≤ κ * dualNorm N (H u) := h1
    _ ≤ κ * (geomOpNorm N H * N u) := mul_le_mul_of_nonneg_left h2 hκ0
    _ ≤ κ * (L * N u) := mul_le_mul_of_nonneg_left h3 hκ0
    _ ≤ κ * (L * (κ * ‖u‖)) := mul_le_mul_of_nonneg_left h4 hκ0
    _ = κ ^ 2 * L * ‖u‖ := by ring

/-- Global Hessian operator-norm bound `geomOpNorm N (fderiv ℝ (gradient f) x) ≤ L₀` implies the
Euclidean operator-norm bound `‖fderiv ℝ (gradient f) x‖ ≤ κ ^ 2 * L₀`. -/
theorem HasGlobalHessianBound.opNorm_le [CompleteSpace E] {N : Seminorm ℝ E}
    (hN_zero : ∀ x : E, N x = 0 → x = 0) {κ L₀ : ℝ} (hN : HasNormCompatibility N κ)
    {f : E → ℝ} (hf : HasGlobalHessianBound N L₀ f) (x : E) :
    ‖fderiv ℝ (gradient f) x‖ ≤ κ ^ 2 * L₀ :=
  opNorm_le_of_geomOpNorm_le hN_zero hN hf.1 (hf.2.2 x)

private lemma hasDerivAt_line (x d : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
  simpa using ((hasDerivAt_id t).smul_const d).const_add x

private lemma hasDerivAt_inner_grad_line [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (x d v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ inner ℝ (gradient f (x + s • d)) v)
      (inner ℝ (fderiv ℝ (gradient f) (x + t • d) d) v) t := by
  have hg : ContDiff ℝ 1 (gradient f) :=
    hf.gradient_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hgf : HasFDerivAt (gradient f) (fderiv ℝ (gradient f) (x + t • d)) (x + t • d) :=
    (hg.differentiable one_ne_zero (x + t • d)).hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ ↦ gradient f (x + s • d))
      (fderiv ℝ (gradient f) (x + t • d) d) t :=
    HasFDerivAt.comp_hasDerivAt (l := gradient f) t hgf (hasDerivAt_line x d t)
  have hlin : HasDerivAt (fun s : ℝ ↦ inner ℝ v (gradient f (x + s • d)))
      (inner ℝ v (fderiv ℝ (gradient f) (x + t • d) d)) t :=
    (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t hcomp
  simpa [real_inner_comm] using hlin

private lemma hasDerivAt_grad_line_inner [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (x d : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • d)) (inner ℝ (gradient f (x + t • d)) d) t := by
  have hdiff : DifferentiableAt ℝ f (x + t • d) :=
    (hf.differentiable two_ne_zero) (x + t • d)
  have hgrad : HasFDerivAt f (innerSL ℝ (gradient f (x + t • d))) (x + t • d) :=
    hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt
  exact hgrad.comp_hasDerivAt t (hasDerivAt_line x d t)

private lemma continuous_fderiv_grad_line [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (x d : E) :
    Continuous (fun t : ℝ ↦ fderiv ℝ (gradient f) (x + t • d) d) := by
  have hg : ContDiff ℝ 1 (gradient f) :=
    hf.gradient_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hcont_fderiv : Continuous (fderiv ℝ (gradient f)) :=
    hg.continuous_fderiv one_ne_zero
  have hline : Continuous (fun t : ℝ ↦ x + t • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact (hcont_fderiv.comp hline).clm_apply continuous_const

private lemma line_mem_convex {C : Set E} (hC : Convex ℝ C) {x y : E} (hx : x ∈ C) (hy : y ∈ C)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : x + t • (y - x) ∈ C := by
  have heq : x + t • (y - x) = (1 - t) • x + t • y := by module
  rw [heq]
  exact hC hx hy (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)

/-- Gradient difference norm bound on a convex set `C` where the Hessian operator norm is bounded
by `L`: `‖∇f(y) - ∇f(x)‖ ≤ κ * L * N(y - x)`. -/
theorem grad_sub_norm_le_of_hessian_bound_on_convex [CompleteSpace E] {N : Seminorm ℝ E}
    (hN_zero : ∀ x : E, N x = 0 → x = 0) {κ L : ℝ} (hN : HasNormCompatibility N κ) (hL : 0 ≤ L)
    {C : Set E} (hC : Convex ℝ C) {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hH : ∀ z ∈ C, geomOpNorm N (fderiv ℝ (gradient f) z) ≤ L)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    ‖gradient f y - gradient f x‖ ≤ κ * L * N (y - x) := by
  have hκ0 : 0 ≤ κ := zero_le_one.trans hN.one_le
  set d : E := y - x
  have hdual : dualNorm N (gradient f y - gradient f x) ≤ L * N d := by
    refine dualNorm_le_of_forall fun v hv ↦ ?_
    let ψ : ℝ → ℝ := fun t ↦ inner ℝ (gradient f (x + t • d)) v
    let ψ' : ℝ → ℝ := fun t ↦ inner ℝ (fderiv ℝ (gradient f) (x + t • d) d) v
    have hψ_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t :=
      fun t _ ↦ hasDerivAt_inner_grad_line hf x d v t
    have hψ'_cont : Continuous ψ' :=
      (continuous_fderiv_grad_line hf x d).inner continuous_const
    have hftc : ∫ t in (0 : ℝ)..1, ψ' t = ψ 1 - ψ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv (hψ'_cont.intervalIntegrable 0 1)
    have hmono : ∫ t in (0 : ℝ)..1, ψ' t ≤ ∫ _ in (0 : ℝ)..1, (L * N d) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (hψ'_cont.intervalIntegrable 0 1) intervalIntegrable_const fun t ht ↦ ?_
      have hz : x + t • d ∈ C := line_mem_convex hC hx hy ht.1 ht.2
      calc
        ψ' t ≤ dualNorm N (fderiv ℝ (gradient f) (x + t • d) d) * N v :=
          inner_le_dualNorm_mul hN_zero (hN.bddAbove _)
        _ ≤ (geomOpNorm N (fderiv ℝ (gradient f) (x + t • d)) * N d) * N v :=
          mul_le_mul_of_nonneg_right (dualNorm_apply_le_geomOpNorm hN_zero hN _ d)
            (apply_nonneg N v)
        _ ≤ (L * N d) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hH _ hz) (apply_nonneg N d)) hv
            (apply_nonneg N v) (mul_nonneg hL (apply_nonneg N d))
        _ = L * N d := mul_one _
    have hψ10 : ψ 1 - ψ 0 = inner ℝ (gradient f y - gradient f x) v := by
      simp [ψ, d, inner_sub_left]
    rw [hftc, hψ10, intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  calc
    ‖gradient f y - gradient f x‖ ≤ κ * dualNorm N (gradient f y - gradient f x) :=
      hN.norm_le_mul_dualNorm (gradient f y - gradient f x)
    _ ≤ κ * (L * N d) := mul_le_mul_of_nonneg_left hdual hκ0
    _ = κ * L * N (y - x) := by ring

/-- Global gradient difference norm bound under `HasGlobalHessianBound N L₀ f`. -/
theorem HasGlobalHessianBound.grad_sub_norm_le [CompleteSpace E] {N : Seminorm ℝ E}
    (hN_zero : ∀ x : E, N x = 0 → x = 0) {κ L₀ : ℝ} (hN : HasNormCompatibility N κ)
    {f : E → ℝ} (hf : HasGlobalHessianBound N L₀ f) (x y : E) :
    ‖gradient f y - gradient f x‖ ≤ κ * L₀ * N (y - x) :=
  grad_sub_norm_le_of_hessian_bound_on_convex hN_zero hN hf.1 convex_univ hf.2.1
    (fun z _ ↦ hf.2.2 z) (mem_univ x) (mem_univ y)

/-- Quadratic Taylor upper bound on a convex set `C` where the Hessian operator norm is bounded
by `L`: `f(y) ≤ f(x) + ⟪∇f(x), y - x⟫ + (L / 2) * N(y - x)^2`. -/
theorem quad_bound_of_hessian_bound_on_convex [CompleteSpace E] {N : Seminorm ℝ E}
    (hN_zero : ∀ x : E, N x = 0 → x = 0) {κ L : ℝ} (hN : HasNormCompatibility N κ) (hL : 0 ≤ L)
    {C : Set E} (hC : Convex ℝ C) {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hH : ∀ z ∈ C, geomOpNorm N (fderiv ℝ (gradient f) z) ≤ L)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    f y ≤ f x + inner ℝ (gradient f x) (y - x) + (L / 2) * N (y - x) ^ 2 := by
  set d : E := y - x
  have hquad_nonneg : 0 ≤ (L / 2) * N d ^ 2 :=
    mul_nonneg (div_nonneg hL zero_le_two) (sq_nonneg (N d))
  let φ : ℝ → ℝ := fun t ↦ f (x + t • d)
  let φ' : ℝ → ℝ := fun t ↦ inner ℝ (gradient f (x + t • d)) d
  let φ'' : ℝ → ℝ := fun t ↦ inner ℝ (fderiv ℝ (gradient f) (x + t • d) d) d
  have hφ_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt φ (φ' t) t :=
    fun t _ ↦ hasDerivAt_grad_line_inner hf x d t
  have hφ'_deriv : ∀ a b : ℝ, ∀ t ∈ uIcc a b, HasDerivAt φ' (φ'' t) t :=
    fun _ _ t _ ↦ hasDerivAt_inner_grad_line hf x d d t
  have hg_cont : Continuous (gradient f) :=
    (hf.gradient_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous
  have hφ'_cont : Continuous φ' :=
    (hg_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).inner
      continuous_const
  have hφ''_cont : Continuous φ'' :=
    (continuous_fderiv_grad_line hf x d).inner continuous_const
  have hφ''_le : ∀ t ∈ Icc (0 : ℝ) 1, φ'' t ≤ L * N d ^ 2 := by
    intro t ht
    have hz : x + t • d ∈ C := line_mem_convex hC hx hy ht.1 ht.2
    have h1 : φ'' t ≤ dualNorm N (fderiv ℝ (gradient f) (x + t • d) d) * N d :=
      inner_le_dualNorm_mul hN_zero (hN.bddAbove _)
    have h2 : dualNorm N (fderiv ℝ (gradient f) (x + t • d) d) ≤ L * N d :=
      (dualNorm_apply_le_geomOpNorm hN_zero hN _ d).trans
        (mul_le_mul_of_nonneg_right (hH _ hz) (apply_nonneg N d))
    nlinarith [apply_nonneg N d, hL]
  have hφ'_bound : ∀ t ∈ Icc (0 : ℝ) 1, φ' t ≤ φ' 0 + t * (L * N d ^ 2) := by
    intro t ht
    have hftc : ∫ s in (0 : ℝ)..t, φ'' s = φ' t - φ' 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (hφ'_deriv 0 t)
        (hφ''_cont.intervalIntegrable 0 t)
    have hmono : ∫ s in (0 : ℝ)..t, φ'' s ≤ ∫ _ in (0 : ℝ)..t, (L * N d ^ 2) :=
      intervalIntegral.integral_mono_on ht.1 (hφ''_cont.intervalIntegrable 0 t)
        intervalIntegrable_const fun s hs ↦ hφ''_le s ⟨hs.1, hs.2.trans ht.2⟩
    rw [hftc, intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have hftc1 : ∫ t in (0 : ℝ)..1, φ' t = φ 1 - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv (hφ'_cont.intervalIntegrable 0 1)
  have hrhs_cont : Continuous (fun t : ℝ ↦ φ' 0 + t * (L * N d ^ 2)) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hmono1 : ∫ t in (0 : ℝ)..1, φ' t ≤ ∫ t in (0 : ℝ)..1, (φ' 0 + t * (L * N d ^ 2)) :=
    intervalIntegral.integral_mono_on zero_le_one (hφ'_cont.intervalIntegrable 0 1)
      (hrhs_cont.intervalIntegrable 0 1) hφ'_bound
  have hlin : ∫ t in (0 : ℝ)..1, (φ' 0 + t * (L * N d ^ 2)) =
      φ' 0 + (L / 2) * N d ^ 2 := by
    have hint_lin : IntervalIntegrable (fun t : ℝ ↦ t * (L * N d ^ 2)) volume 0 1 :=
      (continuous_id.mul continuous_const).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add intervalIntegrable_const hint_lin,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const, integral_id]
    norm_num
    ring
  have hφ1 : φ 1 = f y := by simp [φ, d]
  have hφ0 : φ 0 = f x := by simp [φ]
  have hφ'0 : φ' 0 = inner ℝ (gradient f x) (y - x) := by simp [φ', d]
  rw [hftc1, hφ1, hφ0, hlin, hφ'0] at hmono1
  linarith

/-- Global Hessian bound `HasGlobalHessianBound N L₀ f` implies `HasStepQuadraticBound N L₀ 0 f`. -/
theorem HasGlobalHessianBound.hasStepQuadraticBound [CompleteSpace E] {N : Seminorm ℝ E}
    (hN_zero : ∀ x : E, N x = 0 → x = 0) {κ L₀ : ℝ} (hN : HasNormCompatibility N κ)
    {f : E → ℝ} (hf : HasGlobalHessianBound N L₀ f) :
    HasStepQuadraticBound N L₀ 0 f := by
  refine ⟨hf.1, le_rfl, fun x y ↦ ?_⟩
  simpa using quad_bound_of_hessian_bound_on_convex hN_zero hN hf.1 convex_univ hf.2.1
    (fun z _ ↦ hf.2.2 z) (mem_univ x) (mem_univ y)

private lemma lipschitzWith_dualNorm {N : Seminorm ℝ E} {κ : ℝ} (hN : HasNormCompatibility N κ) :
    LipschitzWith (Real.toNNReal κ) (dualNorm N) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro g₁ g₂
  rw [Real.coe_toNNReal κ (zero_le_one.trans hN.one_le), Real.dist_eq, dist_eq_norm, abs_le]
  have h12 : dualNorm N g₁ - dualNorm N g₂ ≤ κ * ‖g₁ - g₂‖ :=
    (sub_dualNorm_le (hN.bddAbove g₂) (hN.bddAbove (g₁ - g₂))).trans (hN.dualNorm_le (g₁ - g₂))
  have h21 : dualNorm N g₂ - dualNorm N g₁ ≤ κ * ‖g₁ - g₂‖ := by
    rw [← norm_neg, neg_sub]
    exact (sub_dualNorm_le (hN.bddAbove g₁) (hN.bddAbove (g₂ - g₁))).trans
      (hN.dualNorm_le (g₂ - g₁))
  exact ⟨by linarith, h12⟩

/-- Effective smoothness on a compact set `C` under local `(L₀, L₁)` smoothness
(Appendix D.2, lines 985–993). -/
theorem HasLocalL0L1HessianBound.exists_effective_smoothness_on_compact [CompleteSpace E]
    {κ L₀ L₁ : ℝ} {N : Seminorm ℝ E}
    (hN : HasNormCompatibility N κ) {C : Set E} (hC_comp : IsCompact C) (hC_ne : C.Nonempty)
    {f : E → ℝ} (hf : HasLocalL0L1HessianBound N L₀ L₁ f) :
    ∃ G_C : ℝ, 0 ≤ G_C ∧ (∀ x ∈ C, dualNorm N (gradient f x) ≤ G_C) ∧
      (∀ z ∈ C, geomOpNorm N (fderiv ℝ (gradient f) z) ≤ L₀ + L₁ * G_C) := by
  have hcont : Continuous (fun x : E ↦ dualNorm N (gradient f x)) :=
    (lipschitzWith_dualNorm hN).continuous.comp (hf.2.2.1.continuous_gradient two_ne_zero)
  obtain ⟨x₀, _, hmax⟩ := hC_comp.exists_isMaxOn hC_ne hcont.continuousOn
  refine ⟨dualNorm N (gradient f x₀), dualNorm_nonneg (hN.bddAbove _),
    fun x hx ↦ hmax hx, fun z hz ↦ ?_⟩
  exact (hf.2.2.2 z z (by simp)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hmax hz) hf.2.1))

/-- Effective smoothness on a compact set `C` under pointwise `(L₀, L₁)` smoothness
(Appendix C.6, eq. `\label{eq:app:grad-bound}`–
`\label{eq:app:eff-const}`). -/
theorem HasPointwiseL0L1HessianBound.exists_effective_smoothness_on_compact [CompleteSpace E]
    {κ L₀ L₁ : ℝ} {N : Seminorm ℝ E}
    (hN : HasNormCompatibility N κ) {C : Set E} (hC_comp : IsCompact C) (hC_ne : C.Nonempty)
    {f : E → ℝ} (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f) :
    ∃ G_C : ℝ, 0 ≤ G_C ∧ (∀ x ∈ C, dualNorm N (gradient f x) ≤ G_C) ∧
      (∀ z ∈ C, geomOpNorm N (fderiv ℝ (gradient f) z) ≤ L₀ + L₁ * G_C) := by
  have hcont : Continuous (fun x : E ↦ dualNorm N (gradient f x)) :=
    (lipschitzWith_dualNorm hN).continuous.comp (hf.contDiff.continuous_gradient two_ne_zero)
  obtain ⟨x₀, _, hmax⟩ := hC_comp.exists_isMaxOn hC_ne hcont.continuousOn
  refine ⟨dualNorm N (gradient f x₀), dualNorm_nonneg (hN.bddAbove _),
    fun x hx ↦ hmax hx, fun z hz ↦ ?_⟩
  exact (hf.hessian_le z).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hmax hz) hf.L1_nonneg))

private lemma continuous_ray_dualNorm_grad [CompleteSpace E] {N : Seminorm ℝ E} {κ : ℝ}
    (hN : HasNormCompatibility N κ) {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x d : E) :
    Continuous (fun t : ℝ ↦ dualNorm N (gradient f (x + t • d))) :=
  (lipschitzWith_dualNorm hN).continuous.comp
    ((hf.continuous_gradient two_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const)))

/-- Ray gradient increment in `dualNorm` bounded by the integral of `ρ * (L₀ + L₁ ‖∇f(x + t d)‖_*)`
under pointwise `(L₀, L₁)` smoothness (Appendix C.5, Step 1). -/
theorem HasPointwiseL0L1HessianBound.ray_grad_sub_dualNorm_le [CompleteSpace E] {N : Seminorm ℝ E}
    (hN_zero : ∀ x : E, N x = 0 → x = 0) {κ L₀ L₁ ρ : ℝ} (hN : HasNormCompatibility N κ)
    {f : E → ℝ} (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f) {x d : E} (hd : N d ≤ ρ)
    {z₁ z₂ : ℝ} (hz₁₂ : z₁ ≤ z₂) :
    dualNorm N (gradient f (x + z₂ • d) - gradient f (x + z₁ • d)) ≤
      ∫ t in z₁..z₂, ρ * (L₀ + L₁ * dualNorm N (gradient f (x + t • d))) := by
  have hρ : 0 ≤ ρ := (apply_nonneg N d).trans hd
  have hφ_cont : Continuous (fun t : ℝ ↦ ρ * (L₀ + L₁ * dualNorm N (gradient f (x + t • d)))) :=
    continuous_const.mul
      (continuous_const.add
        (continuous_const.mul (continuous_ray_dualNorm_grad hN hf.contDiff x d)))
  refine dualNorm_le_of_forall fun v hv ↦ ?_
  let ψ : ℝ → ℝ := fun t ↦ inner ℝ (gradient f (x + t • d)) v
  let ψ' : ℝ → ℝ := fun t ↦ inner ℝ (fderiv ℝ (gradient f) (x + t • d) d) v
  have hψ_deriv : ∀ t ∈ uIcc z₁ z₂, HasDerivAt ψ (ψ' t) t :=
    fun t _ ↦ hasDerivAt_inner_grad_line hf.contDiff x d v t
  have hψ'_cont : Continuous ψ' :=
    (continuous_fderiv_grad_line hf.contDiff x d).inner continuous_const
  have hftc : ∫ t in z₁..z₂, ψ' t = ψ z₂ - ψ z₁ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv (hψ'_cont.intervalIntegrable z₁ z₂)
  have hmono : ∫ t in z₁..z₂, ψ' t ≤
      ∫ t in z₁..z₂, ρ * (L₀ + L₁ * dualNorm N (gradient f (x + t • d))) := by
    refine intervalIntegral.integral_mono_on hz₁₂ (hψ'_cont.intervalIntegrable z₁ z₂)
      (hφ_cont.intervalIntegrable z₁ z₂) fun t _ ↦ ?_
    have hL_nn : 0 ≤ L₀ + L₁ * dualNorm N (gradient f (x + t • d)) :=
      add_nonneg hf.L0_nonneg
        (mul_nonneg hf.L1_nonneg (dualNorm_nonneg (hN.bddAbove _)))
    calc
      ψ' t ≤ dualNorm N (fderiv ℝ (gradient f) (x + t • d) d) * N v :=
        inner_le_dualNorm_mul hN_zero (hN.bddAbove _)
      _ ≤ (geomOpNorm N (fderiv ℝ (gradient f) (x + t • d)) * N d) * N v :=
        mul_le_mul_of_nonneg_right (dualNorm_apply_le_geomOpNorm hN_zero hN _ d)
          (apply_nonneg N v)
      _ ≤ ((L₀ + L₁ * dualNorm N (gradient f (x + t • d))) * ρ) * 1 := by
        refine mul_le_mul (mul_le_mul (hf.hessian_le _) hd (apply_nonneg N d) hL_nn) hv
          (apply_nonneg N v) (mul_nonneg hL_nn hρ)
      _ = ρ * (L₀ + L₁ * dualNorm N (gradient f (x + t • d))) := by ring
  have hψ_sub : ψ z₂ - ψ z₁ = inner ℝ (gradient f (x + z₂ • d) - gradient f (x + z₁ • d)) v := by
    simp [ψ, inner_sub_left]
  linarith

private lemma ray_integral_envelope_bounds [CompleteSpace E] {N : Seminorm ℝ E}
    (hN_zero : ∀ x : E, N x = 0 → x = 0) {κ L₀ L₁ ρ : ℝ} (hN : HasNormCompatibility N κ)
    {f : E → ℝ} (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f) (x d : E) (hd : N d ≤ ρ) :
    let φ : ℝ → ℝ := fun t ↦ dualNorm N (gradient f (x + t • d))
    let I : ℝ → ℝ := fun z ↦ φ 0 + ∫ t in (0 : ℝ)..z, ρ * (L₀ + L₁ * φ t)
    (∀ z : ℝ, 0 ≤ z → φ z ≤ I z) ∧
      (∀ z : ℝ, 0 ≤ z → L₀ + L₁ * I z ≤ (L₀ + L₁ * φ 0) * Real.exp (L₁ * ρ * z)) ∧
      (∀ z : ℝ, 0 ≤ z → I z ≤ Real.exp (L₁ * ρ * z) * (φ 0 + L₀ * ρ * z)) := by
  intro φ I
  have hρ : 0 ≤ ρ := (apply_nonneg N d).trans hd
  have hφ_cont : Continuous φ := continuous_ray_dualNorm_grad hN hf.contDiff x d
  have hker_cont : Continuous (fun t : ℝ ↦ ρ * (L₀ + L₁ * φ t)) :=
    continuous_const.mul (continuous_const.add (continuous_const.mul hφ_cont))
  have hφ_le_I : ∀ z : ℝ, 0 ≤ z → φ z ≤ I z := by
    intro z hz
    have hsub : φ z - φ 0 ≤ dualNorm N (gradient f (x + z • d) - gradient f x) := by
      have h := sub_dualNorm_le (hN.bddAbove (gradient f x))
        (hN.bddAbove (gradient f (x + z • d) - gradient f x))
      simpa [φ] using h
    have hray := hf.ray_grad_sub_dualNorm_le (x := x) hN_zero hN hd hz
    simp only [zero_smul, add_zero] at hray
    dsimp [I]
    linarith
  have hI_deriv : ∀ z : ℝ, HasDerivAt I (ρ * (L₀ + L₁ * φ z)) z := by
    intro z
    have hint := intervalIntegral.integral_hasDerivAt_right (hker_cont.intervalIntegrable 0 z)
      (hker_cont.stronglyMeasurableAtFilter volume (𝓝 z)) hker_cont.continuousAt
    exact hint.const_add (φ 0)
  have hI_cont : Continuous I := Differentiable.continuous fun z ↦ (hI_deriv z).differentiableAt
  refine ⟨hφ_le_I, ?_, ?_⟩
  · intro z hz
    let J : ℝ → ℝ := fun t ↦ Real.exp (-(L₁ * ρ * t)) * (L₀ + L₁ * I t)
    have hJ_cont : Continuous J :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
        (continuous_const.add (continuous_const.mul hI_cont))
    have hJ_deriv : ∀ t : ℝ, HasDerivAt J
        (L₁ * ρ * Real.exp (-(L₁ * ρ * t)) * L₁ * (φ t - I t)) t := by
      intro t
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(L₁ * ρ * s)))
          (Real.exp (-(L₁ * ρ * t)) * (-(L₁ * ρ))) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ -(L₁ * ρ * s)) (-(L₁ * ρ)) t := by
          convert ((hasDerivAt_id t).const_mul (-(L₁ * ρ))) using 1
          · ext s; dsimp; ring
          · ring
        exact hlin.exp
      have hfac : HasDerivAt (fun s : ℝ ↦ L₀ + L₁ * I s) (L₁ * (ρ * (L₀ + L₁ * φ t))) t :=
        ((hI_deriv t).const_mul L₁).const_add L₀
      have hprod := hexp.mul hfac
      convert hprod using 1
      ring
    have hJ_nonpos : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
        L₁ * ρ * Real.exp (-(L₁ * ρ * t)) * L₁ * (φ t - I t) ≤ 0 := by
      intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      have hcoef : 0 ≤ L₁ * ρ * Real.exp (-(L₁ * ρ * t)) * L₁ :=
        mul_nonneg (mul_nonneg (mul_nonneg hf.L1_nonneg hρ) (Real.exp_pos _).le) hf.L1_nonneg
      exact mul_nonpos_of_nonneg_of_nonpos hcoef (sub_nonpos.2 (hφ_le_I t ht.le))
    have hJ_ant : AntitoneOn J (Set.Ici 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hJ_cont.continuousOn
        (fun t _ ↦ (hJ_deriv t).hasDerivWithinAt) hJ_nonpos
    have hJz : J z ≤ J 0 := hJ_ant self_mem_Ici hz hz
    have hJ0 : J 0 = L₀ + L₁ * φ 0 := by simp [J, I]
    rw [hJ0] at hJz
    have hexp_pos : 0 < Real.exp (L₁ * ρ * z) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right hJz hexp_pos.le
    have hlhs : J z * Real.exp (L₁ * ρ * z) = L₀ + L₁ * I z := by
      dsimp [J]
      rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    linarith
  · intro z hz
    let H : ℝ → ℝ := fun t ↦ Real.exp (-(L₁ * ρ * t)) * I t - L₀ * ρ * t
    have hH_cont : Continuous H :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul hI_cont).sub
        (continuous_const.mul continuous_id)
    have hH_deriv : ∀ t : ℝ, HasDerivAt H
        (Real.exp (-(L₁ * ρ * t)) * L₁ * ρ * (φ t - I t) +
          (Real.exp (-(L₁ * ρ * t)) - 1) * (L₀ * ρ)) t := by
      intro t
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(L₁ * ρ * s)))
          (Real.exp (-(L₁ * ρ * t)) * (-(L₁ * ρ))) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ -(L₁ * ρ * s)) (-(L₁ * ρ)) t := by
          convert ((hasDerivAt_id t).const_mul (-(L₁ * ρ))) using 1
          · ext s; dsimp; ring
          · ring
        exact hlin.exp
      have hlin2 : HasDerivAt (fun s : ℝ ↦ L₀ * ρ * s) (L₀ * ρ) t := by
        simpa using (hasDerivAt_id t).const_mul (L₀ * ρ)
      have hsub := (hexp.mul (hI_deriv t)).sub hlin2
      convert hsub using 1
      ring
    have hH_nonpos : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
        Real.exp (-(L₁ * ρ * t)) * L₁ * ρ * (φ t - I t) +
          (Real.exp (-(L₁ * ρ * t)) - 1) * (L₀ * ρ) ≤ 0 := by
      intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      have h1 : Real.exp (-(L₁ * ρ * t)) * L₁ * ρ * (φ t - I t) ≤ 0 := by
        have hcoef : 0 ≤ Real.exp (-(L₁ * ρ * t)) * L₁ * ρ :=
          mul_nonneg (mul_nonneg (Real.exp_pos _).le hf.L1_nonneg) hρ
        exact mul_nonpos_of_nonneg_of_nonpos hcoef (sub_nonpos.2 (hφ_le_I t ht.le))
      have h2 : (Real.exp (-(L₁ * ρ * t)) - 1) * (L₀ * ρ) ≤ 0 := by
        have hexp_le1 : Real.exp (-(L₁ * ρ * t)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact neg_nonpos.2 (mul_nonneg (mul_nonneg hf.L1_nonneg hρ) ht.le)
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hexp_le1) (mul_nonneg hf.L0_nonneg hρ)
      linarith
    have hH_ant : AntitoneOn H (Set.Ici 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hH_cont.continuousOn
        (fun t _ ↦ (hH_deriv t).hasDerivWithinAt) hH_nonpos
    have hHz : H z ≤ H 0 := hH_ant self_mem_Ici hz hz
    have hH0 : H 0 = φ 0 := by simp [H, I]
    rw [hH0] at hHz
    have hIz : Real.exp (-(L₁ * ρ * z)) * I z ≤ φ 0 + L₀ * ρ * z := by
      dsimp [H] at hHz; linarith
    have hexp_pos : 0 < Real.exp (L₁ * ρ * z) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left hIz hexp_pos.le
    have hlhs : Real.exp (L₁ * ρ * z) * (Real.exp (-(L₁ * ρ * z)) * I z) = I z := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    linarith

/-- Ray Grönwall curvature bound under pointwise `(L₀, L₁)` smoothness:
`L₀ + L₁ ‖∇f(x + z d)‖_* ≤ (L₀ + L₁ ‖∇f(x)‖_*) exp(L₁ ρ z)` for `z ≥ 0` when `N d ≤ ρ`
(Appendix C.7, Proof of Lemma `\label{lem:app:descent}`, Step 1). -/
theorem HasPointwiseL0L1HessianBound.ray_curvature_le [CompleteSpace E] {N : Seminorm ℝ E}
    (hN_zero : ∀ x : E, N x = 0 → x = 0) {κ L₀ L₁ ρ : ℝ} (hN : HasNormCompatibility N κ)
    {f : E → ℝ} (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f) {x d : E} (hd : N d ≤ ρ)
    {z : ℝ} (hz : 0 ≤ z) :
    L₀ + L₁ * dualNorm N (gradient f (x + z • d)) ≤
      (L₀ + L₁ * dualNorm N (gradient f x)) * Real.exp (L₁ * ρ * z) := by
  have ⟨hφ_le, hcurv, _⟩ := ray_integral_envelope_bounds hN_zero hN hf x d hd
  have h1 := mul_le_mul_of_nonneg_left (hφ_le z hz) hf.L1_nonneg
  have h2 := hcurv z hz
  dsimp only at h1 h2
  simp only [zero_smul, add_zero] at h1 h2
  linarith

/-- Ray Hessian operator-norm bound under pointwise `(L₀, L₁)` smoothness:
`‖∇²f(x + z d)‖_{op} ≤ (L₀ + L₁ ‖∇f(x)‖_*) exp(L₁ ρ z)` for `z ≥ 0` when `N d ≤ ρ`. -/
theorem HasPointwiseL0L1HessianBound.ray_geomOpNorm_le [CompleteSpace E] {N : Seminorm ℝ E}
    (hN_zero : ∀ x : E, N x = 0 → x = 0) {κ L₀ L₁ ρ : ℝ} (hN : HasNormCompatibility N κ)
    {f : E → ℝ} (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f) {x d : E} (hd : N d ≤ ρ)
    {z : ℝ} (hz : 0 ≤ z) :
    geomOpNorm N (fderiv ℝ (gradient f) (x + z • d)) ≤
      (L₀ + L₁ * dualNorm N (gradient f x)) * Real.exp (L₁ * ρ * z) :=
  (hf.hessian_le _).trans (hf.ray_curvature_le hN_zero hN hd hz)

/-- Ray Grönwall gradient dual-norm bound under pointwise `(L₀, L₁)` smoothness:
`‖∇f(x + z d)‖_* ≤ exp(L₁ ρ z) * (‖∇f(x)‖_* + L₀ ρ z)` for `z ≥ 0` when `N d ≤ ρ`
(Appendix C.3; Appendix C.5). -/
theorem HasPointwiseL0L1HessianBound.ray_grad_dualNorm_le [CompleteSpace E] {N : Seminorm ℝ E}
    (hN_zero : ∀ x : E, N x = 0 → x = 0) {κ L₀ L₁ ρ : ℝ} (hN : HasNormCompatibility N κ)
    {f : E → ℝ} (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f) {x d : E} (hd : N d ≤ ρ)
    {z : ℝ} (hz : 0 ≤ z) :
    dualNorm N (gradient f (x + z • d)) ≤
      Real.exp (L₁ * ρ * z) * (dualNorm N (gradient f x) + L₀ * ρ * z) := by
  have ⟨hφ_le, _, hgrad⟩ := ray_integral_envelope_bounds hN_zero hN hf x d hd
  simpa using (hφ_le z hz).trans (hgrad z hz)

/-- Taylor-Grönwall ray upper bound under pointwise `(L₀, L₁)` smoothness:
`f(x + s d) ≤ f(x) + s ⟪∇f(x), d⟫ + ρ² (L₀ + L₁ ‖∇f(x)‖_*) ∫_0^s (s - z) exp(L₁ ρ z) dz`
for `s ≥ 0` when `N d ≤ ρ` (Appendix C.7, Proof of `\label{lem:app:descent}`, Step 2). -/
theorem HasPointwiseL0L1HessianBound.taylor_ray_le [CompleteSpace E] {N : Seminorm ℝ E}
    (hN_zero : ∀ x : E, N x = 0 → x = 0) {κ L₀ L₁ ρ : ℝ} (hN : HasNormCompatibility N κ)
    {f : E → ℝ} (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f) {x d : E} (hd : N d ≤ ρ)
    {s : ℝ} (hs : 0 ≤ s) :
    f (x + s • d) ≤ f x + s * inner ℝ (gradient f x) d +
      ρ ^ 2 * (L₀ + L₁ * dualNorm N (gradient f x)) *
        ∫ z in (0 : ℝ)..s, (s - z) * Real.exp (L₁ * ρ * z) := by
  have hρ : 0 ≤ ρ := (apply_nonneg N d).trans hd
  set C : ℝ := ρ ^ 2 * (L₀ + L₁ * dualNorm N (gradient f x))
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg ρ)
    (add_nonneg hf.L0_nonneg (mul_nonneg hf.L1_nonneg (dualNorm_nonneg (hN.bddAbove _))))
  let ψ : ℝ → ℝ := fun t ↦ f (x + t • d)
  let ψ' : ℝ → ℝ := fun t ↦ inner ℝ (gradient f (x + t • d)) d
  let ψ'' : ℝ → ℝ := fun t ↦ inner ℝ (fderiv ℝ (gradient f) (x + t • d) d) d
  have hψ_deriv : ∀ t ∈ uIcc (0 : ℝ) s, HasDerivAt ψ (ψ' t) t :=
    fun t _ ↦ hasDerivAt_grad_line_inner hf.contDiff x d t
  have hψ'_deriv : ∀ a b : ℝ, ∀ t ∈ uIcc a b, HasDerivAt ψ' (ψ'' t) t :=
    fun _ _ t _ ↦ hasDerivAt_inner_grad_line hf.contDiff x d d t
  have hg_cont : Continuous (gradient f) := hf.contDiff.continuous_gradient two_ne_zero
  have hψ'_cont : Continuous ψ' :=
    (hg_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).inner
      continuous_const
  have hψ''_cont : Continuous ψ'' :=
    (continuous_fderiv_grad_line hf.contDiff x d).inner continuous_const
  have hexp_cont : Continuous (fun z : ℝ ↦ Real.exp (L₁ * ρ * z)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  let F₁ : ℝ → ℝ := fun t ↦ ∫ z in (0 : ℝ)..t, Real.exp (L₁ * ρ * z)
  let F₂ : ℝ → ℝ := fun t ↦ ∫ z in (0 : ℝ)..t, z * Real.exp (L₁ * ρ * z)
  have hF₁_deriv : ∀ t : ℝ, HasDerivAt F₁ (Real.exp (L₁ * ρ * t)) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hexp_cont.intervalIntegrable 0 t)
      (hexp_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hexp_cont.continuousAt
  have hF₁_cont : Continuous F₁ := Differentiable.continuous fun t ↦ (hF₁_deriv t).differentiableAt
  have hψ''_le : ∀ z ∈ Icc (0 : ℝ) s, ψ'' z ≤ C * Real.exp (L₁ * ρ * z) := by
    intro z hz
    have hL_nn : 0 ≤ (L₀ + L₁ * dualNorm N (gradient f x)) * Real.exp (L₁ * ρ * z) :=
      mul_nonneg (add_nonneg hf.L0_nonneg
        (mul_nonneg hf.L1_nonneg (dualNorm_nonneg (hN.bddAbove _)))) (Real.exp_pos _).le
    have h1 : ψ'' z ≤ dualNorm N (fderiv ℝ (gradient f) (x + z • d) d) * N d :=
      inner_le_dualNorm_mul hN_zero (hN.bddAbove _)
    have h2 : dualNorm N (fderiv ℝ (gradient f) (x + z • d) d) ≤
        ((L₀ + L₁ * dualNorm N (gradient f x)) * Real.exp (L₁ * ρ * z)) * N d :=
      (dualNorm_apply_le_geomOpNorm hN_zero hN _ d).trans
        (mul_le_mul_of_nonneg_right (hf.ray_geomOpNorm_le hN_zero hN hd hz.1) (apply_nonneg N d))
    have hNd_sq : N d ^ 2 ≤ ρ ^ 2 :=
      pow_le_pow_left₀ (apply_nonneg N d) hd 2
    calc
      ψ'' z ≤ (((L₀ + L₁ * dualNorm N (gradient f x)) * Real.exp (L₁ * ρ * z)) * N d) * N d :=
        h1.trans (mul_le_mul_of_nonneg_right h2 (apply_nonneg N d))
      _ = N d ^ 2 * ((L₀ + L₁ * dualNorm N (gradient f x)) * Real.exp (L₁ * ρ * z)) := by ring
      _ ≤ ρ ^ 2 * ((L₀ + L₁ * dualNorm N (gradient f x)) * Real.exp (L₁ * ρ * z)) :=
        mul_le_mul_of_nonneg_right hNd_sq hL_nn
      _ = C * Real.exp (L₁ * ρ * z) := by dsimp [C]; ring
  have hψ'_bound : ∀ t ∈ Icc (0 : ℝ) s, ψ' t ≤ ψ' 0 + C * F₁ t := by
    intro t ht
    have hftc : ∫ z in (0 : ℝ)..t, ψ'' z = ψ' t - ψ' 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (hψ'_deriv 0 t)
        (hψ''_cont.intervalIntegrable 0 t)
    have hmono : ∫ z in (0 : ℝ)..t, ψ'' z ≤ ∫ z in (0 : ℝ)..t, C * Real.exp (L₁ * ρ * z) :=
      intervalIntegral.integral_mono_on ht.1 (hψ''_cont.intervalIntegrable 0 t)
        ((continuous_const.mul hexp_cont).intervalIntegrable 0 t)
        fun z hz ↦ hψ''_le z ⟨hz.1, hz.2.trans ht.2⟩
    rw [hftc, intervalIntegral.integral_const_mul] at hmono
    dsimp [F₁]; linarith
  have hftc_s : ∫ t in (0 : ℝ)..s, ψ' t = ψ s - ψ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv (hψ'_cont.intervalIntegrable 0 s)
  have hrhs_cont : Continuous (fun t : ℝ ↦ ψ' 0 + C * F₁ t) :=
    continuous_const.add (continuous_const.mul hF₁_cont)
  have hmono_s : ∫ t in (0 : ℝ)..s, ψ' t ≤ ∫ t in (0 : ℝ)..s, (ψ' 0 + C * F₁ t) :=
    intervalIntegral.integral_mono_on hs (hψ'_cont.intervalIntegrable 0 s)
      (hrhs_cont.intervalIntegrable 0 s) hψ'_bound
  have hsplit_rhs : ∫ t in (0 : ℝ)..s, (ψ' 0 + C * F₁ t) =
      s * ψ' 0 + C * ∫ t in (0 : ℝ)..s, F₁ t := by
    have hmul : ∫ t in (0 : ℝ)..s, C * F₁ t = C * ∫ t in (0 : ℝ)..s, F₁ t :=
      intervalIntegral.integral_const_mul C F₁
    have hcf_int : IntervalIntegrable (fun t : ℝ ↦ C * F₁ t) volume 0 s :=
      (continuous_const.mul hF₁_cont).intervalIntegrable 0 s
    rw [intervalIntegral.integral_add intervalIntegrable_const hcf_int,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, hmul]
  let G : ℝ → ℝ := fun t ↦ t * F₁ t - F₂ t
  have hG_deriv : ∀ t ∈ uIcc (0 : ℝ) s, HasDerivAt G (F₁ t) t := by
    intro t _
    have hxexp_cont : Continuous (fun z : ℝ ↦ z * Real.exp (L₁ * ρ * z)) :=
      continuous_id.mul hexp_cont
    have hF₂_deriv : HasDerivAt F₂ (t * Real.exp (L₁ * ρ * t)) t :=
      intervalIntegral.integral_hasDerivAt_right (hxexp_cont.intervalIntegrable 0 t)
        (hxexp_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hxexp_cont.continuousAt
    have hidF₁ : HasDerivAt (fun u : ℝ ↦ u * F₁ u) (1 * F₁ t + t * Real.exp (L₁ * ρ * t)) t := by
      convert (hasDerivAt_id t).mul (hF₁_deriv t) using 1
      · ext u; simp
      · simp
    convert hidF₁.sub hF₂_deriv using 1
    ring
  have hF₁_int : ∫ t in (0 : ℝ)..s, F₁ t = G s - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hF₁_cont.intervalIntegrable 0 s)
  have hG_eq : G s - G 0 = ∫ z in (0 : ℝ)..s, (s - z) * Real.exp (L₁ * ρ * z) := by
    have h1 : ∫ z in (0 : ℝ)..s, (s - z) * Real.exp (L₁ * ρ * z) =
        ∫ z in (0 : ℝ)..s, (s * Real.exp (L₁ * ρ * z) - z * Real.exp (L₁ * ρ * z)) :=
      intervalIntegral.integral_congr fun z _ ↦ by ring
    have h2 : ∫ z in (0 : ℝ)..s, (s * Real.exp (L₁ * ρ * z) - z * Real.exp (L₁ * ρ * z)) =
        (∫ z in (0 : ℝ)..s, s * Real.exp (L₁ * ρ * z)) -
          ∫ z in (0 : ℝ)..s, z * Real.exp (L₁ * ρ * z) :=
      intervalIntegral.integral_sub
        ((continuous_const.mul hexp_cont).intervalIntegrable 0 s)
        ((continuous_id.mul hexp_cont).intervalIntegrable 0 s)
    have h3 : (∫ z in (0 : ℝ)..s, s * Real.exp (L₁ * ρ * z)) = s * F₁ s :=
      intervalIntegral.integral_const_mul s _
    rw [h1, h2, h3]
    simp [G, F₁, F₂]
  have hψ0 : ψ 0 = f x := by simp [ψ]
  have hψs : ψ s = f (x + s • d) := by simp [ψ]
  have hψ'0 : ψ' 0 = inner ℝ (gradient f x) d := by simp [ψ']
  rw [hftc_s, hψs, hψ0, hsplit_rhs, hF₁_int, hG_eq, hψ'0] at hmono_s
  linarith

/-- Absolute ray objective-increment bound under pointwise `(L₀, L₁)` smoothness:
`|f(x + s d) - f(x)| ≤ ρ * (‖∇f(x)‖_* + L₀ ρ s) * s * exp(L₁ ρ s)` for `s ≥ 0` when `N d ≤ ρ`. -/
theorem HasPointwiseL0L1HessianBound.abs_ray_sub_le [CompleteSpace E] {N : Seminorm ℝ E}
    (hN_zero : ∀ x : E, N x = 0 → x = 0) {κ L₀ L₁ ρ : ℝ} (hN : HasNormCompatibility N κ)
    {f : E → ℝ} (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f) {x d : E} (hd : N d ≤ ρ)
    {s : ℝ} (hs : 0 ≤ s) :
    |f (x + s • d) - f x| ≤
      ρ * (dualNorm N (gradient f x) + L₀ * ρ * s) * s * Real.exp (L₁ * ρ * s) := by
  have hρ : 0 ≤ ρ := (apply_nonneg N d).trans hd
  let ψ : ℝ → ℝ := fun t ↦ f (x + t • d)
  let ψ' : ℝ → ℝ := fun t ↦ inner ℝ (gradient f (x + t • d)) d
  have hψ_deriv : ∀ t ∈ uIcc (0 : ℝ) s, HasDerivAt ψ (ψ' t) t :=
    fun t _ ↦ hasDerivAt_grad_line_inner hf.contDiff x d t
  have hg_cont : Continuous (gradient f) := hf.contDiff.continuous_gradient two_ne_zero
  have hψ'_cont : Continuous ψ' :=
    (hg_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).inner
      continuous_const
  have hftc : ∫ t in (0 : ℝ)..s, ψ' t = f (x + s • d) - f x := by
    simpa [ψ] using intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv
      (hψ'_cont.intervalIntegrable 0 s)
  set M : ℝ := ρ * (dualNorm N (gradient f x) + L₀ * ρ * s) * Real.exp (L₁ * ρ * s)
  have hnorm_bd : ∀ t ∈ Icc (0 : ℝ) s, ‖ψ' t‖ ≤ M := by
    intro t ht
    rw [Real.norm_eq_abs]
    have hgrad_bd := hf.ray_grad_dualNorm_le (x := x) hN_zero hN hd ht.1
    have hexp_mono : Real.exp (L₁ * ρ * t) ≤ Real.exp (L₁ * ρ * s) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hf.L1_nonneg hρ))
    have hlin_mono : dualNorm N (gradient f x) + L₀ * ρ * t ≤
        dualNorm N (gradient f x) + L₀ * ρ * s :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hf.L0_nonneg hρ))
    have hlin_nn : 0 ≤ dualNorm N (gradient f x) + L₀ * ρ * t :=
      add_nonneg (dualNorm_nonneg (hN.bddAbove _))
        (mul_nonneg (mul_nonneg hf.L0_nonneg hρ) ht.1)
    calc
      |inner ℝ (gradient f (x + t • d)) d| ≤ dualNorm N (gradient f (x + t • d)) * N d :=
        abs_inner_le_dualNorm_mul hN_zero (hN.bddAbove _)
      _ ≤ (Real.exp (L₁ * ρ * t) * (dualNorm N (gradient f x) + L₀ * ρ * t)) * ρ :=
        mul_le_mul hgrad_bd hd (apply_nonneg N d)
          (mul_nonneg (Real.exp_pos _).le hlin_nn)
      _ ≤ (Real.exp (L₁ * ρ * s) * (dualNorm N (gradient f x) + L₀ * ρ * s)) * ρ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hexp_mono hlin_mono hlin_nn (Real.exp_pos _).le) hρ
      _ = M := by dsimp [M]; ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s) (f := ψ')
    (C := M) fun t ht ↦ hnorm_bd t (Ioc_subset_Icc_self (by rwa [uIoc_of_le hs] at ht))
  rw [hftc, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hs), sub_zero] at hint
  calc
    |f (x + s • d) - f x| ≤ M * s := hint
    _ = ρ * (dualNorm N (gradient f x) + L₀ * ρ * s) * s * Real.exp (L₁ * ρ * s) := by
      dsimp [M]; ring

/-- Pathwise Euclidean gradient-difference bound along a ray under pointwise `(L₀, L₁)`
smoothness when `N d ≤ ρ` and `0 ≤ s`. -/
theorem HasPointwiseL0L1HessianBound.ray_grad_sub_norm_le [CompleteSpace E] {N : Seminorm ℝ E}
    (hN_zero : ∀ x : E, N x = 0 → x = 0) {κ L₀ L₁ ρ : ℝ} (hN : HasNormCompatibility N κ)
    {f : E → ℝ} (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f) {x d : E} (hd : N d ≤ ρ)
    {s : ℝ} (hs : 0 ≤ s) :
    ‖gradient f (x + s • d) - gradient f x‖ ≤
      κ * ρ * (L₀ + L₁ * Real.exp (L₁ * ρ * s) * (dualNorm N (gradient f x) + L₀ * ρ * s)) *
        s := by
  have hρ : 0 ≤ ρ := (apply_nonneg N d).trans hd
  have hκ0 : 0 ≤ κ := zero_le_one.trans hN.one_le
  have hdual : dualNorm N (gradient f (x + s • d) - gradient f x) ≤
      ρ * (L₀ + L₁ * Real.exp (L₁ * ρ * s) * (dualNorm N (gradient f x) + L₀ * ρ * s)) * s := by
    have hray := hf.ray_grad_sub_dualNorm_le (x := x) hN_zero hN hd hs
    simp only [zero_smul, add_zero] at hray
    have hker_cont : Continuous (fun t : ℝ ↦ ρ * (L₀ + L₁ * dualNorm N (gradient f (x + t • d)))) :=
      continuous_const.mul
        (continuous_const.add
          (continuous_const.mul (continuous_ray_dualNorm_grad hN hf.contDiff x d)))
    have hmono : ∫ t in (0 : ℝ)..s, ρ * (L₀ + L₁ * dualNorm N (gradient f (x + t • d))) ≤
        ∫ _ in (0 : ℝ)..s,
          ρ * (L₀ + L₁ * Real.exp (L₁ * ρ * s) * (dualNorm N (gradient f x) + L₀ * ρ * s)) := by
      refine intervalIntegral.integral_mono_on hs (hker_cont.intervalIntegrable 0 s)
        intervalIntegrable_const fun t ht ↦ ?_
      have hgrad_bd := hf.ray_grad_dualNorm_le (x := x) hN_zero hN hd ht.1
      have hexp_mono : Real.exp (L₁ * ρ * t) ≤ Real.exp (L₁ * ρ * s) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hf.L1_nonneg hρ))
      have hlin_mono : dualNorm N (gradient f x) + L₀ * ρ * t ≤
          dualNorm N (gradient f x) + L₀ * ρ * s :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hf.L0_nonneg hρ))
      have hlin_nn : 0 ≤ dualNorm N (gradient f x) + L₀ * ρ * t :=
        add_nonneg (dualNorm_nonneg (hN.bddAbove _))
          (mul_nonneg (mul_nonneg hf.L0_nonneg hρ) ht.1)
      have hbd : dualNorm N (gradient f (x + t • d)) ≤
          Real.exp (L₁ * ρ * s) * (dualNorm N (gradient f x) + L₀ * ρ * s) :=
        hgrad_bd.trans (mul_le_mul hexp_mono hlin_mono hlin_nn (Real.exp_pos _).le)
      have h1 : L₁ * dualNorm N (gradient f (x + t • d)) ≤
          L₁ * Real.exp (L₁ * ρ * s) * (dualNorm N (gradient f x) + L₀ * ρ * s) :=
        (mul_le_mul_of_nonneg_left hbd hf.L1_nonneg).trans_eq (mul_assoc _ _ _).symm
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) hρ
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    linarith
  have hnorm := hN.norm_le_mul_dualNorm (gradient f (x + s • d) - gradient f x)
  calc
    ‖gradient f (x + s • d) - gradient f x‖ ≤
        κ * dualNorm N (gradient f (x + s • d) - gradient f x) := hnorm
    _ ≤ κ * (ρ * (L₀ + L₁ * Real.exp (L₁ * ρ * s) *
          (dualNorm N (gradient f x) + L₀ * ρ * s)) * s) :=
      mul_le_mul_of_nonneg_left hdual hκ0
    _ = κ * ρ * (L₀ + L₁ * Real.exp (L₁ * ρ * s) *
          (dualNorm N (gradient f x) + L₀ * ρ * s)) * s := by ring

end HessianBounds

/-! ### $\ell_\infty$ geometry and SignSGD LMO on `EuclideanSpace ℝ (Fin n)` -/

section LinfGeometry

/-- The $\ell_\infty$ norm on `EuclideanSpace ℝ (Fin n)` packaged as a `Seminorm ℝ`. -/
def linfSeminorm (n : ℕ) : Seminorm ℝ (EuclideanSpace ℝ (Fin n)) :=
  (normSeminorm ℝ (Fin n → ℝ)).comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap

/-- Evaluation of `linfSeminorm n` as the sup norm `‖x.ofLp‖`. -/
@[simp]
theorem linfSeminorm_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    linfSeminorm n x = ‖x.ofLp‖ := by
  simp [linfSeminorm]

/-- `linfSeminorm n` is non-degenerate (`linfSeminorm n x = 0 ↔ x = 0`). -/
theorem linfSeminorm_eq_zero_iff (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    linfSeminorm n x = 0 ↔ x = 0 := by
  rw [linfSeminorm_apply, norm_eq_zero]
  exact ⟨fun h ↦ WithLp.ofLp_injective 2 h, fun h ↦ by simp [h]⟩

private lemma bddAbove_linfDualSet (n : ℕ) (g : EuclideanSpace ℝ (Fin n)) :
    BddAbove {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n),
      linfSeminorm n x ≤ 1 ∧ r = inner ℝ g x} := by
  refine ⟨∑ i : Fin n, |g.ofLp i|, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  rw [linfSeminorm_apply] at hx
  rw [PiLp.inner_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hxi : |x.ofLp i| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm x.ofLp i).trans hx
  calc
    inner ℝ (g.ofLp i) (x.ofLp i) = x.ofLp i * g.ofLp i := by simp [mul_comm]
    _ ≤ |x.ofLp i * g.ofLp i| := le_abs_self _
    _ = |x.ofLp i| * |g.ofLp i| := abs_mul _ _
    _ ≤ 1 * |g.ofLp i| := mul_le_mul_of_nonneg_right hxi (abs_nonneg _)
    _ = |g.ofLp i| := one_mul _

/-- The dual norm of `linfSeminorm n` on `EuclideanSpace ℝ (Fin n)` is the $\ell_1$ norm
`∑ i, |g.ofLp i|`. -/
theorem dualNorm_linfSeminorm (n : ℕ) (g : EuclideanSpace ℝ (Fin n)) :
    dualNorm (linfSeminorm n) g = ∑ i : Fin n, |g.ofLp i| := by
  refine le_antisymm (dualNorm_le_of_forall fun x hx ↦ ?_) ?_
  · rw [linfSeminorm_apply] at hx
    rw [PiLp.inner_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hxi : |x.ofLp i| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm x.ofLp i).trans hx
    calc
      inner ℝ (g.ofLp i) (x.ofLp i) = x.ofLp i * g.ofLp i := by simp [mul_comm]
      _ ≤ |x.ofLp i * g.ofLp i| := le_abs_self _
      _ = |x.ofLp i| * |g.ofLp i| := abs_mul _ _
      _ ≤ 1 * |g.ofLp i| := mul_le_mul_of_nonneg_right hxi (abs_nonneg _)
      _ = |g.ofLp i| := one_mul _
  · let sgn : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i ↦ if 0 ≤ g.ofLp i then (1 : ℝ) else -1
    have hsgn_norm : linfSeminorm n sgn ≤ 1 := by
      rw [linfSeminorm_apply, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      dsimp [sgn]
      split_ifs <;> norm_num
    have hsgn_inner : inner ℝ g sgn = ∑ i : Fin n, |g.ofLp i| := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [sgn]
      split_ifs with hgi
      · simp [abs_of_nonneg hgi]
      · push Not at hgi
        simp [abs_of_neg hgi]
    exact le_csSup (bddAbove_linfDualSet n g) ⟨sgn, hsgn_norm, hsgn_inner.symm⟩

/-- SignSGD direction `linfBallLmo ρ m` solves the $\ell_\infty$-ball LMO for `0 ≤ ρ`
(Algorithm 1, line 7). -/
theorem isBallLmo_linfBallLmo {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (m : EuclideanSpace ℝ (Fin n)) :
    IsBallLmo (linfSeminorm n) ρ m (linfBallLmo ρ m) := by
  refine ⟨?_, ?_⟩
  · rw [linfSeminorm_apply, pi_norm_le_iff_of_nonneg hρ]
    intro i
    rw [linfBallLmo_apply]
    split_ifs <;> simp [abs_of_nonneg hρ]
  · rw [dualNorm_linfSeminorm, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [linfBallLmo_apply]
    split_ifs with hmi
    · simp [abs_of_nonneg hmi]
    · push Not at hmi
      simp [abs_of_neg hmi]

/-- Norm compatibility for `linfSeminorm n` on `EuclideanSpace ℝ (Fin n)` with constant
`κ = Real.sqrt n` when `1 ≤ n`. -/
theorem hasNormCompatibility_linfSeminorm {n : ℕ} (hn : 1 ≤ n) :
    HasNormCompatibility (linfSeminorm n) (Real.sqrt n) := by
  refine ⟨?_, bddAbove_linfDualSet n, fun u ↦ ?_, fun x ↦ ?_⟩
  · have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    simpa using Real.sqrt_le_sqrt hn1
  · rw [dualNorm_linfSeminorm]
    let ones : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ : Fin n ↦ (1 : ℝ)
    let absU : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i : Fin n ↦ |u.ofLp i|
    have hinner : ∑ i : Fin n, |u.ofLp i| = inner ℝ ones absU := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [ones, absU]
    have hones : ‖ones‖ = Real.sqrt n := by
      rw [EuclideanSpace.norm_eq]
      simp [ones]
    have habsU : ‖absU‖ = ‖u‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      simp [absU]
    rw [hinner, ← hones, ← habsU]
    exact real_inner_le_norm ones absU
  · have hlinf_le_l2 : linfSeminorm n x ≤ ‖x‖ := by
      rw [linfSeminorm_apply, pi_norm_le_iff_of_nonneg (norm_nonneg x)]
      intro i
      have hsq : ‖x.ofLp i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x.ofLp j‖) (Finset.mem_univ i)
      nlinarith [norm_nonneg (x.ofLp i), norm_nonneg x]
    have hsqrt1 : 1 ≤ Real.sqrt n := by
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      simpa using Real.sqrt_le_sqrt hn1
    calc
      linfSeminorm n x ≤ ‖x‖ := hlinf_le_l2
      _ = 1 * ‖x‖ := (one_mul _).symm
      _ ≤ Real.sqrt n * ‖x‖ := mul_le_mul_of_nonneg_right hsqrt1 (norm_nonneg x)

end LinfGeometry

/-! ### Spectral geometry and Muon orthogonalized polar LMO on `Matrix m n ℝ` -/

section SpectralGeometry

open scoped Matrix.Norms.Frobenius

/-- `Seminorm ℝ E` carrying the `AddGroup` and `SMul` instances induced by `[NormedAddCommGroup E]`
and `[InnerProductSpace ℝ E]`, avoiding instance mismatches when an `InnerProductSpace` instance is
opaque across modules. -/
abbrev InnerSeminorm (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Seminorm ℝ E

private lemma smul_eq_of_inner_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (smul' : ℝ → E → E) (h : ∀ (c : ℝ) (x y : E), inner ℝ (smul' c x) y = c * inner ℝ x y)
    (c : ℝ) (x : E) : c • x = smul' c x :=
  ext_inner_right ℝ fun y ↦ by rw [inner_smul_left, RCLike.conj_to_real, h]

private def mkInnerSeminorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (toFun : E → ℝ) (map_zero' : toFun 0 = 0)
    (add_le' : ∀ x y, toFun (x + y) ≤ toFun x + toFun y)
    (neg' : ∀ x, toFun (-x) = toFun x)
    (smul' : ∀ (c : ℝ) (x : E), toFun (c • x) = ‖c‖ * toFun x) :
    InnerSeminorm E :=
  { toFun, map_zero', add_le', neg', smul' }

/-- The spectral (operator $2 \to 2$) norm on real matrices `Matrix m n ℝ` packaged as a
`Seminorm ℝ` compatible with the Frobenius inner product space structure. -/
def spectralSeminorm (m n : Type*) [Fintype m] [Fintype n] [DecidableEq n] :
    InnerSeminorm (Matrix m n ℝ) :=
  mkInnerSeminorm (E := Matrix m n ℝ) Matrix.spectralNorm
    Matrix.spectralNorm_zero
    Matrix.spectralNorm_add_le
    Matrix.spectralNorm_neg
    (fun c A ↦ by
      have hsmul : ∀ (r : ℝ) (X Y : Matrix m n ℝ), inner ℝ (r • X) Y = r * inner ℝ X Y :=
        fun r X Y ↦ by
          have h := Matrix.frobenius_inner_smul_left r X Y
          rwa [RCLike.conj_to_real] at h
      rw [smul_eq_of_inner_smul (E := Matrix m n ℝ) (· • ·) hsmul c A,
        Matrix.spectralNorm_smul, Real.norm_eq_abs])

/-- Evaluation of `spectralSeminorm m n` as `Matrix.spectralNorm A`. -/
@[simp]
theorem spectralSeminorm_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : spectralSeminorm m n A = Matrix.spectralNorm A := by
  rfl

/-- `spectralSeminorm m n` is non-degenerate (`spectralSeminorm m n A = 0 ↔ A = 0`). -/
theorem spectralSeminorm_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : spectralSeminorm m n A = 0 ↔ A = 0 := by
  rw [spectralSeminorm_apply, Matrix.spectralNorm_eq_zero_iff]

/-- The nuclear (trace) norm of a real matrix `G : Matrix m n ℝ` via the canonical
`TauCeti.UnitarilyInvariantSeminorm.nuclear` norm on `G.toEuclideanLin`. -/
@[expose]
def matrixNuclearNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (G : Matrix m n ℝ) : ℝ :=
  TauCeti.UnitarilyInvariantSeminorm.nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m)
    G.toEuclideanLin

/-- Definitional unfolding of `matrixNuclearNorm`. -/
theorem matrixNuclearNorm_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (G : Matrix m n ℝ) :
    matrixNuclearNorm G =
      TauCeti.UnitarilyInvariantSeminorm.nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m)
        G.toEuclideanLin := rfl

/-- Nonnegativity of `matrixNuclearNorm`. -/
theorem matrixNuclearNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (G : Matrix m n ℝ) :
    0 ≤ matrixNuclearNorm G :=
  apply_nonneg _ _

/-- The orthogonalized polar factor of a real matrix `M : Matrix m n ℝ` via the canonical
`LinearMap.polarFactor` on `M.toEuclideanLin`. -/
@[expose]
def matrixPolarFactor {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.toEuclideanLin.symm M.toEuclideanLin.polarFactor

/-- Definitional unfolding of `matrixPolarFactor`. -/
theorem matrixPolarFactor_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) :
    matrixPolarFactor M = Matrix.toEuclideanLin.symm M.toEuclideanLin.polarFactor := rfl

/-- Orthogonalized polar-factor (Muon) direction `-ρ • matrixPolarFactor M` for the
spectral-norm ball LMO on real matrices. -/
@[expose]
def spectralBallLmo {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (ρ : ℝ) (M : Matrix m n ℝ) : Matrix m n ℝ :=
  -ρ • matrixPolarFactor M

/-- Definitional unfolding of `spectralBallLmo`. -/
theorem spectralBallLmo_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (ρ : ℝ) (M : Matrix m n ℝ) :
    spectralBallLmo ρ M = -ρ • matrixPolarFactor M := rfl

private lemma spectralNorm_matrixPolarFactor_le_one {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℝ) :
    Matrix.spectralNorm (matrixPolarFactor M) ≤ 1 := by
  rw [Matrix.spectralNorm_def, matrixPolarFactor_def, LinearEquiv.apply_symm_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  let u := M.toEuclideanLin.polarFactor
  have hu : u.IsPartialIsometry := LinearMap.isPartialIsometry_polarFactor M.toEuclideanLin
  have hu_norm := LinearMap.isPartialIsometry_iff_norm_map.mp hu
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := u.ker) x
  change ‖u (y + z)‖ ≤ ‖y + z‖
  have huy : u y = 0 := LinearMap.mem_ker.mp hy
  rw [map_add, huy, zero_add, hu_norm z hz]
  have hperp : inner ℝ y z = 0 := (Submodule.mem_orthogonal u.ker z).mp hz y hy
  have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero y z hperp
  nlinarith [sq_nonneg ‖y‖, norm_nonneg z, norm_nonneg (y + z)]

private lemma trace_eq_sum_orthonormalBasis_inner {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (v : OrthonormalBasis ι ℝ E) (T : E →ₗ[ℝ] E) :
    LinearMap.trace ℝ E T = ∑ i : ι, inner ℝ (v i) (T (v i)) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ v.toBasis T]
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]

private lemma toEuclideanLin_basisFun_apply {m n : Type*} [Finite m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (j : n) (i : m) :
    (A.toEuclideanLin (EuclideanSpace.basisFun n ℝ j)).ofLp i = A i j := by
  classical
  let _ := Fintype.ofFinite m
  have h1 : A.toEuclideanLin (EuclideanSpace.basisFun n ℝ j) =
      ∑ k : m, A k j • EuclideanSpace.basisFun m ℝ k := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_self (EuclideanSpace.basisFun n ℝ).toBasis
      (EuclideanSpace.basisFun m ℝ).toBasis A j
  rw [h1]
  simp [EuclideanSpace.basisFun_apply, Pi.single_apply]

private lemma frobenius_inner_eq_sum_singular {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (X G : Matrix m n ℝ) :
    inner ℝ X G =
      ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)),
        G.toEuclideanLin.singularValues i *
          inner ℝ (X.toEuclideanLin (G.toEuclideanLin.rightSingularBasis i))
            (G.toEuclideanLin.leftSingularVector i) := by
  let T : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n :=
    X.toEuclideanLin.adjoint ∘ₗ G.toEuclideanLin
  have htrace_e : LinearMap.trace ℝ (EuclideanSpace ℝ n) T = inner ℝ X G := by
    rw [trace_eq_sum_orthonormalBasis_inner (EuclideanSpace.basisFun n ℝ) T,
      Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change inner ℝ (EuclideanSpace.basisFun n ℝ j)
      (X.toEuclideanLin.adjoint (G.toEuclideanLin (EuclideanSpace.basisFun n ℝ j))) = _
    rw [LinearMap.adjoint_inner_right, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [toEuclideanLin_basisFun_apply X j i, toEuclideanLin_basisFun_apply G j i]
    simp [RCLike.inner_apply, mul_comm]
  rw [← htrace_e, trace_eq_sum_orthonormalBasis_inner G.toEuclideanLin.rightSingularBasis T]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change inner ℝ (G.toEuclideanLin.rightSingularBasis i)
    (X.toEuclideanLin.adjoint (G.toEuclideanLin (G.toEuclideanLin.rightSingularBasis i))) = _
  rw [LinearMap.adjoint_inner_right, LinearMap.apply_rightSingularBasis G.toEuclideanLin i]
  simp [inner_smul_right]

private lemma inner_le_spectralNorm_mul_matrixNuclearNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (X G : Matrix m n ℝ) :
    inner ℝ X G ≤ Matrix.spectralNorm X * matrixNuclearNorm G := by
  rw [frobenius_inner_eq_sum_singular X G]
  have hsum_eq : ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)),
      G.toEuclideanLin.singularValues i = matrixNuclearNorm G := by
    rw [matrixNuclearNorm_def, TauCeti.UnitarilyInvariantSeminorm.nuclear_apply,
      ← LinearMap.sum_fin_singularValues G.toEuclideanLin (fun s ↦ s) rfl]
  calc
    ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)),
        G.toEuclideanLin.singularValues i *
          inner ℝ (X.toEuclideanLin (G.toEuclideanLin.rightSingularBasis i))
            (G.toEuclideanLin.leftSingularVector i) ≤
        ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)),
          G.toEuclideanLin.singularValues i * Matrix.spectralNorm X := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_
        (LinearMap.singularValues_nonneg G.toEuclideanLin i)
      have hv_norm : ‖G.toEuclideanLin.rightSingularBasis i‖ = 1 :=
        G.toEuclideanLin.rightSingularBasis.orthonormal.1 i
      have hu_norm : ‖G.toEuclideanLin.leftSingularVector i‖ ≤ 1 :=
        LinearMap.norm_leftSingularVector_le_one G.toEuclideanLin i
      calc
        inner ℝ (X.toEuclideanLin (G.toEuclideanLin.rightSingularBasis i))
            (G.toEuclideanLin.leftSingularVector i) ≤
            ‖X.toEuclideanLin (G.toEuclideanLin.rightSingularBasis i)‖ *
              ‖G.toEuclideanLin.leftSingularVector i‖ :=
          real_inner_le_norm _ _
        _ ≤ (Matrix.spectralNorm X * ‖G.toEuclideanLin.rightSingularBasis i‖) * 1 :=
          mul_le_mul (Matrix.norm_toEuclideanLin_le_spectralNorm X _) hu_norm (norm_nonneg _)
            (mul_nonneg (Matrix.spectralNorm_nonneg X) (norm_nonneg _))
        _ = Matrix.spectralNorm X := by rw [hv_norm]; ring
    _ = Matrix.spectralNorm X * matrixNuclearNorm G := by
      rw [← Finset.sum_mul, hsum_eq, mul_comm]

private lemma inner_matrixPolarFactor_eq_matrixNuclearNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (G : Matrix m n ℝ) :
    inner ℝ G (matrixPolarFactor G) = matrixNuclearNorm G := by
  rw [real_inner_comm, frobenius_inner_eq_sum_singular (matrixPolarFactor G) G]
  have hsum_eq : ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)),
      G.toEuclideanLin.singularValues i = matrixNuclearNorm G := by
    rw [matrixNuclearNorm_def, TauCeti.UnitarilyInvariantSeminorm.nuclear_apply,
      ← LinearMap.sum_fin_singularValues G.toEuclideanLin (fun s ↦ s) rfl]
  rw [← hsum_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hσ : G.toEuclideanLin.singularValues i = 0
  · simp [hσ]
  · let A := G.toEuclideanLin
    have hpos : (A.adjoint ∘ₗ A).IsPositive := LinearMap.isPositive_adjoint_comp_self A
    have hsqrt_eq : hpos.sqrt = A.operatorAbs :=
      LinearMap.IsPositive.eq_operatorAbs hpos.sqrt_isPositive hpos.sqrt_sq
    have hsqrt_apply : hpos.sqrt (A.rightSingularBasis i) =
        A.singularValues i • A.rightSingularBasis i := by
      have h1 := LinearMap.IsPositive.sqrt_apply_of_apply_eq_smul hpos
        (A.adjoint_comp_self_rightSingularBasis i)
      simpa [Real.sqrt_sq (LinearMap.singularValues_nonneg A i)] using h1
    have hops : A.operatorAbs (A.rightSingularBasis i) =
        A.singularValues i • A.rightSingularBasis i := by
      simpa [hsqrt_eq] using hsqrt_apply
    have hpol_mul : A.singularValues i • A.polarFactor (A.rightSingularBasis i) =
        A.singularValues i • A.leftSingularVector i := by
      calc
        A.singularValues i • A.polarFactor (A.rightSingularBasis i) =
            A.polarFactor (A.singularValues i • A.rightSingularBasis i) :=
          (map_smul _ _ _).symm
        _ = A.polarFactor (A.operatorAbs (A.rightSingularBasis i)) := by rw [hops]
        _ = A (A.rightSingularBasis i) := LinearMap.polarFactor_operatorAbs_apply A _
        _ = A.singularValues i • A.leftSingularVector i :=
          by simpa using LinearMap.apply_rightSingularBasis A i
    have hpol_eq : A.polarFactor (A.rightSingularBasis i) = A.leftSingularVector i :=
      (smul_right_inj (by simpa [A] using hσ)).mp hpol_mul
    have hlin : (matrixPolarFactor G).toEuclideanLin = A.polarFactor := by
      rw [matrixPolarFactor_def, LinearEquiv.apply_symm_apply]
    have hinner1 : inner ℝ (A.leftSingularVector i) (A.leftSingularVector i) = 1 := by
      rw [A.inner_leftSingularVector i i]
      split_ifs with h
      · rfl
      · exact absurd ⟨rfl, by simpa [A] using hσ⟩ h
    rw [hlin, hpol_eq, hinner1, mul_one]

private lemma bddAbove_spectralDualSet {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (G : Matrix m n ℝ) :
    BddAbove {r : ℝ | ∃ X : Matrix m n ℝ,
      spectralSeminorm m n X ≤ 1 ∧ r = inner ℝ G X} := by
  refine ⟨matrixNuclearNorm G, ?_⟩
  rintro r ⟨X, hX, rfl⟩
  rw [spectralSeminorm_apply] at hX
  calc
    inner ℝ G X = inner ℝ X G := real_inner_comm X G
    _ ≤ Matrix.spectralNorm X * matrixNuclearNorm G :=
      inner_le_spectralNorm_mul_matrixNuclearNorm X G
    _ ≤ 1 * matrixNuclearNorm G :=
      mul_le_mul_of_nonneg_right hX (matrixNuclearNorm_nonneg G)
    _ = matrixNuclearNorm G := one_mul _

/-- The dual norm of `spectralSeminorm m n` on `Matrix m n ℝ` under the Frobenius inner product
is the nuclear norm `matrixNuclearNorm G`. -/
theorem dualNorm_spectralSeminorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (G : Matrix m n ℝ) :
    dualNorm (spectralSeminorm m n) G = matrixNuclearNorm G := by
  refine le_antisymm (dualNorm_le_of_forall fun X hX ↦ ?_) ?_
  · rw [spectralSeminorm_apply] at hX
    calc
      inner ℝ G X = inner ℝ X G := real_inner_comm X G
      _ ≤ Matrix.spectralNorm X * matrixNuclearNorm G :=
        inner_le_spectralNorm_mul_matrixNuclearNorm X G
      _ ≤ 1 * matrixNuclearNorm G :=
        mul_le_mul_of_nonneg_right hX (matrixNuclearNorm_nonneg G)
      _ = matrixNuclearNorm G := one_mul _
  · exact le_csSup (bddAbove_spectralDualSet G)
      ⟨matrixPolarFactor G, by simpa using spectralNorm_matrixPolarFactor_le_one G,
        (inner_matrixPolarFactor_eq_matrixNuclearNorm G).symm⟩

/-- The orthogonalized polar-factor direction `spectralBallLmo ρ M` solves the spectral-norm
ball LMO for `0 ≤ ρ`. -/
theorem isBallLmo_spectralBallLmo {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (M : Matrix m n ℝ) :
    IsBallLmo (spectralSeminorm m n) ρ M (spectralBallLmo ρ M) := by
  refine ⟨?_, ?_⟩
  · rw [spectralBallLmo_def, spectralSeminorm_apply, Matrix.spectralNorm_smul, abs_neg,
      abs_of_nonneg hρ]
    calc
      ρ * Matrix.spectralNorm (matrixPolarFactor M) ≤ ρ * 1 :=
        mul_le_mul_of_nonneg_left (spectralNorm_matrixPolarFactor_le_one M) hρ
      _ = ρ := mul_one ρ
  · rw [spectralBallLmo_def, dualNorm_spectralSeminorm, real_inner_comm]
    have hsmul := Matrix.frobenius_inner_smul_left (-ρ) (matrixPolarFactor M) M
    rw [RCLike.conj_to_real, real_inner_comm M (matrixPolarFactor M),
      inner_matrixPolarFactor_eq_matrixNuclearNorm] at hsmul
    exact hsmul

private lemma matrixNuclearNorm_le_sqrt_rank_mul_frobenius {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (G : Matrix m n ℝ) :
    matrixNuclearNorm G ≤ Real.sqrt (G.rank : ℝ) * ‖G‖ := by
  have h1 :=
    TauCeti.UnitarilyInvariantSeminorm.nuclear_apply_le_sqrt_finrank_range_mul_frobenius_apply
      G.toEuclideanLin
  have hrank : Module.finrank ℝ (LinearMap.range G.toEuclideanLin) = G.rank :=
    (Matrix.rank_eq_finrank_range_toEuclideanLin G).symm
  have hfrob : TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ (EuclideanSpace ℝ n)
      (EuclideanSpace ℝ m) G.toEuclideanLin = ‖G‖ := by
    have hmat := LinearMap.frobenius_norm_toMatrix G.toEuclideanLin
      (EuclideanSpace.basisFun n ℝ) (EuclideanSpace.basisFun m ℝ)
    have htoMat : LinearMap.toMatrix (EuclideanSpace.basisFun n ℝ).toBasis
        (EuclideanSpace.basisFun m ℝ).toBasis G.toEuclideanLin = G := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
      simp [EuclideanSpace.basisFun_toBasis]
    rw [htoMat] at hmat
    exact hmat.symm
  simpa [matrixNuclearNorm_def, hrank, hfrob] using h1

/-- Norm compatibility for `spectralSeminorm m n` on `Matrix m n ℝ` under the Frobenius norm,
with constant `κ = Real.sqrt (min (Fintype.card m) (Fintype.card n))` for nonempty `m` and
`n`. -/
theorem hasNormCompatibility_spectralSeminorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Nonempty m] [Nonempty n] :
    HasNormCompatibility (spectralSeminorm m n)
      (Real.sqrt (min (Fintype.card m) (Fintype.card n))) := by
  have hmin1 : (1 : ℝ) ≤ min (Fintype.card m : ℝ) (Fintype.card n : ℝ) :=
    le_min (Nat.one_le_cast.mpr Fintype.card_pos) (Nat.one_le_cast.mpr Fintype.card_pos)
  have hsqrt1 : 1 ≤ Real.sqrt (min (Fintype.card m) (Fintype.card n)) := by
    simpa using Real.sqrt_le_sqrt hmin1
  refine ⟨hsqrt1, bddAbove_spectralDualSet, fun G ↦ ?_, fun A ↦ ?_⟩
  · rw [dualNorm_spectralSeminorm]
    have hrank : (G.rank : ℝ) ≤ min (Fintype.card m : ℝ) (Fintype.card n : ℝ) :=
      le_min (Nat.cast_le.mpr (Matrix.rank_le_card_height G))
        (Nat.cast_le.mpr (Matrix.rank_le_card_width G))
    calc
      matrixNuclearNorm G ≤ Real.sqrt (G.rank : ℝ) * ‖G‖ :=
        matrixNuclearNorm_le_sqrt_rank_mul_frobenius G
      _ ≤ Real.sqrt (min (Fintype.card m) (Fintype.card n)) * ‖G‖ :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hrank) (norm_nonneg G)
  · calc
      spectralSeminorm m n A = Matrix.spectralNorm A := spectralSeminorm_apply A
      _ ≤ ‖A‖ := Matrix.spectralNorm_le_frobenius_norm A
      _ = 1 * ‖A‖ := (one_mul _).symm
      _ ≤ Real.sqrt (min (Fintype.card m) (Fintype.card n)) * ‖A‖ :=
        mul_le_mul_of_nonneg_right hsqrt1 (norm_nonneg A)

end SpectralGeometry

/-! ### Equivalence with `Convex.dualNorm` on finite-dimensional spaces -/

section OptimizationBridge

open PaperLib

/-- On a complete real inner product space, `dualNorm N g` agrees with
`Convex.dualNorm N (InnerProductSpace.toDual ℝ E g)`. -/
theorem dualNorm_eq_convex_dualNorm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (N : Seminorm ℝ E) (g : E) :
    dualNorm N g = Convex.dualNorm N (InnerProductSpace.toDual ℝ E g) := by
  rw [dualNorm_def, Convex.dualNorm_def]
  congr 1
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩

private lemma exists_dualNorm_le_one_inner_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (N : Seminorm ℝ E) (x : E) :
    ∃ v : E, dualNorm N v ≤ 1 ∧ inner ℝ x v = N x := by
  by_cases hx : x = 0
  · subst hx
    refine ⟨0, dualNorm_le_of_forall fun _ _ ↦ by simp, by simp⟩
  · let S : Submodule ℝ E := Submodule.span ℝ {x}
    let φ₀ : S →ₗ[ℝ] ℝ :=
      { toFun := fun y ↦ Classical.choose (Submodule.mem_span_singleton.mp y.2) * N x
        map_add' := fun y₁ y₂ ↦ by
          have hy₁ := Classical.choose_spec (Submodule.mem_span_singleton.mp y₁.2)
          have hy₂ := Classical.choose_spec (Submodule.mem_span_singleton.mp y₂.2)
          have hy₁₂ := Classical.choose_spec (Submodule.mem_span_singleton.mp (y₁ + y₂).2)
          set c₁ := Classical.choose (Submodule.mem_span_singleton.mp y₁.2)
          set c₂ := Classical.choose (Submodule.mem_span_singleton.mp y₂.2)
          set c₁₂ := Classical.choose (Submodule.mem_span_singleton.mp (y₁ + y₂).2)
          have hlin : (c₁₂ - (c₁ + c₂)) • x = 0 := by
            rw [sub_smul, add_smul, hy₁₂, Submodule.coe_add, ← hy₁, ← hy₂, sub_self]
          rcases smul_eq_zero.mp hlin with hc | hx0
          · rw [sub_eq_zero.mp hc, add_mul]
          · exact (hx hx0).elim
        map_smul' := fun r y ↦ by
          have hy := Classical.choose_spec (Submodule.mem_span_singleton.mp y.2)
          have hry := Classical.choose_spec (Submodule.mem_span_singleton.mp (r • y).2)
          set c := Classical.choose (Submodule.mem_span_singleton.mp y.2)
          set c' := Classical.choose (Submodule.mem_span_singleton.mp (r • y).2)
          have hlin : (c' - r * c) • x = 0 := by
            rw [sub_smul, mul_smul, hry, SetLike.val_smul, ← hy, sub_self]
          rcases smul_eq_zero.mp hlin with hc | hx0
          · rw [sub_eq_zero.mp hc]
            simp [mul_assoc]
          · exact (hx hx0).elim }
    have hdom : ∀ y : S, φ₀ y ≤ N (y : E) := by
      intro y
      have hy := Classical.choose_spec (Submodule.mem_span_singleton.mp y.2)
      set c := Classical.choose (Submodule.mem_span_singleton.mp y.2)
      change c * N x ≤ N (y : E)
      rw [← hy, map_smul_eq_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (le_abs_self c) (apply_nonneg N x)
    obtain ⟨g, hg_ext, hg_le⟩ := exists_extension_of_le_sublinear ⟨S, φ₀⟩ N
      (fun c hc z ↦ by rw [map_smul_eq_mul, Real.norm_of_nonneg hc.le])
      (map_add_le_add N) hdom
    let v : E := (InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap g)
    have hv_eq : ∀ z : E, inner ℝ v z = g z := fun z ↦ by
      change (InnerProductSpace.toDual ℝ E) v z = g z
      simp [v]
    refine ⟨v, dualNorm_le_of_forall fun z hz ↦ (hv_eq z).symm ▸ (hg_le z).trans hz, ?_⟩
    rw [real_inner_comm, hv_eq x]
    have hxS : x ∈ S := Submodule.subset_span (Set.mem_singleton x)
    have hx_spec := Classical.choose_spec (Submodule.mem_span_singleton.mp hxS)
    set c := Classical.choose (Submodule.mem_span_singleton.mp hxS)
    have hlin : (c - 1) • x = 0 := by rw [sub_smul, one_smul, hx_spec, sub_self]
    have hc1 : c = 1 := sub_eq_zero.mp ((smul_eq_zero.mp hlin).resolve_right hx)
    have hext := hg_ext ⟨x, hxS⟩
    change g x = c * N x at hext
    rw [hext, hc1, one_mul]

/-- On a finite-dimensional real inner product space, for a definite seminorm `N`,
`HasNormCompatibility N κ` is equivalent to the symmetric dual-norm bounds
`‖u‖_* ≤ κ ‖u‖_2` and `‖u‖_2 ≤ κ ‖u‖_*` (`1 ≤ κ`, Assumption 4.3). -/
theorem hasNormCompatibility_iff_dual {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {N : Seminorm ℝ E} (hN : Convex.IsDefiniteNorm N) {κ : ℝ} :
    HasNormCompatibility N κ ↔
      1 ≤ κ ∧ (∀ u : E, dualNorm N u ≤ κ * ‖u‖) ∧ (∀ u : E, ‖u‖ ≤ κ * dualNorm N u) := by
  constructor
  · intro hκ
    exact ⟨hκ.one_le, hκ.dualNorm_le, hκ.norm_le_mul_dualNorm⟩
  · rintro ⟨hκ1, hdual, hprimal⟩
    have hbdd : ∀ g : E, BddAbove {r : ℝ | ∃ x : E, N x ≤ 1 ∧ r = inner ℝ g x} := by
      intro g
      have hset : {r : ℝ | ∃ x : E, N x ≤ 1 ∧ r = inner ℝ g x} =
          (fun x : E ↦ inner ℝ g x) '' {x : E | N x ≤ 1} := by
        ext r
        simp [eq_comm]
      rw [hset]
      simpa using Convex.bddAbove_dualNorm_image hN (InnerProductSpace.toDual ℝ E g)
    refine ⟨hκ1, hbdd, hdual, fun x ↦ ?_⟩
    obtain ⟨v, hv_dual, hv_eq⟩ := exists_dualNorm_le_one_inner_eq N x
    have hv_norm : ‖v‖ ≤ κ := (hprimal v).trans (by
      simpa using mul_le_mul_of_nonneg_left hv_dual (zero_le_one.trans hκ1))
    calc
      N x = inner ℝ x v := hv_eq.symm
      _ ≤ ‖x‖ * ‖v‖ := real_inner_le_norm x v
      _ ≤ ‖x‖ * κ := mul_le_mul_of_nonneg_left hv_norm (norm_nonneg x)
      _ = κ * ‖x‖ := mul_comm _ _

end OptimizationBridge

end Papers.arxiv_2602_06824
