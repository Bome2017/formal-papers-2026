/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qin Li, Sixu Li, Eitan Tadmor, Emmanuel
   Trélat, "Optimal drift optimizer for non-convex optimization", arXiv:2605.24485,
   https://arxiv.org/abs/2605.24485v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24485.ThreeForms

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# Barycentric Differential Identities, Factorized One-Sided Lipschitz Bounds, and Semiconcavity

Formalization of Proposition `\ref{barycenter_differential}` (`\eqref{Ceta_factorization}`),
Equation `\eqref{Ceta_terminal_factorized}`, Corollary `\ref{factorized_osl_cor}`
(`\eqref{eq:OSL_directional}`, `\eqref{eq:OSL_variance}`, `\eqref{eq:OSLC}`), and the
semiconcavity barrier of Remark `\ref{terminal_semiconcavity_rem}` from Section 2.3 of Qin Li,
Sixu Li, Eitan Tadmor, and Emmanuel Trélat, *Optimal drift optimizer for non-convex
optimization* (`arXiv:2605.24485`).

## Main declarations

Inside `namespace Papers.arxiv_2605_24485`:

* `fderivMatrix`: coordinate Jacobian matrix `(DF(x) e_j)_i` of a vector field
  `F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)`.
* `contDiff_barycenter`: spatial `C^∞` smoothness of the barycenter `a_λ(t, ·)`.
* `fderivMatrix_barycenter_eq_sub_hessian_phiLambda`, `fderiv_barycenter_eq_cov_integral`,
  `fderivMatrix_barycenter_eq_smul_condTermCov`, `posSemidef_fderivMatrix_barycenter`,
  `isHermitian_fderivMatrix_barycenter`, `barycenter_monotone`: covariance–Hessian factorization,
  symmetry, positive semidefiniteness, and monotonicity of `a_λ(t, ·)`
  (`Prop \ref{barycenter_differential}`).
* `trace_condTermCov_eq_laplacian_phiLambda`, `traceCovSegment_eq_integral_laplacian_phiLambda`:
  exact Laplacian trace factorization (`\eqref{Ceta_terminal_factorized}`).
* `inner_barycenter_sub_eq_hessian_integral`, `inner_barycenter_sub_eq_variance_integral`,
  `inner_barycenter_sub_le_trace_integral`: directional, variance, and trace forms of the
  factorized one-sided Lipschitz bound (`Cor \ref{factorized_osl_cor}`).
* `hessianMatrix_phiLambda_eq_sub_condTermCov`, `semiconcavity_barrier_phiLambda`: the
  Hamilton–Jacobi semiconcavity barrier `D_x^2 Φ_λ(t, x) ≤ (T - t)⁻¹ I_d`
  (`Remark \ref{terminal_semiconcavity_rem}`).

## Source correspondence

Read against `LLTT_optimal_optimizer.tex` (`arXiv:2605.24485`):
* Proposition `\ref{barycenter_differential}` and `\eqref{Ceta_factorization}` (`lines 530–554`):
  `contDiff_barycenter`, `fderivMatrix_barycenter_eq_sub_hessian_phiLambda`,
  `fderiv_barycenter_eq_cov_integral`, `fderivMatrix_barycenter_eq_smul_condTermCov`,
  `posSemidef_fderivMatrix_barycenter`, `isHermitian_fderivMatrix_barycenter`,
  `barycenter_monotone`.
* Equation `\eqref{Ceta_terminal_factorized}` (`lines 563–572`):
  `trace_condTermCov_eq_laplacian_phiLambda`, `traceCovSegment_eq_integral_laplacian_phiLambda`.
* Corollary `\ref{factorized_osl_cor}` (`lines 575–617`):
  `inner_barycenter_sub_eq_hessian_integral`, `inner_barycenter_sub_eq_variance_integral`,
  `inner_barycenter_sub_le_trace_integral`.
* Remark `\ref{terminal_semiconcavity_rem}` (`lines 639–648`):
  `hessianMatrix_phiLambda_eq_sub_condTermCov`, `semiconcavity_barrier_phiLambda`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_24485

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped Convolution ENNReal InnerProductSpace Matrix NNReal ProbabilityTheory
open scoped RealInnerProductSpace

/-! ### 1. Coordinate Jacobian Matrix -/

section Jacobian

variable {d : ℕ}

/-- Coordinate Jacobian matrix of `F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` at `x`:
`(fderivMatrix F x) i j = (DF(x) e_j)_i`. -/
def fderivMatrix (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ F x (EuclideanSpace.single j 1)) i

/-- Definitional unfolding of `fderivMatrix`. -/
theorem fderivMatrix_def (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    fderivMatrix F x = Matrix.of fun i j ↦ (fderiv ℝ F x (EuclideanSpace.single j 1)) i :=
  rfl

/-- Coordinate entry formula for `fderivMatrix`. -/
@[simp]
theorem fderivMatrix_apply (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    fderivMatrix F x i j = (fderiv ℝ F x (EuclideanSpace.single j 1)) i :=
  rfl

end Jacobian

/-! ### 2. Private Smoothness and Differentiation Helpers -/

section Helpers

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

private lemma mulVec_fderivMatrix
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x ξ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (fderivMatrix F x *ᵥ ξ.ofLp) i = (fderiv ℝ F x ξ) i := by
  classical
  have hξ : ξ = ∑ j : Fin d, ξ.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr ξ).symm
  have hlin : fderiv ℝ F x ξ =
      ∑ j : Fin d, ξ.ofLp j • fderiv ℝ F x (EuclideanSpace.single j (1 : ℝ)) := by
    conv_lhs => rw [hξ]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ContinuousLinearMap.map_smul]
  rw [hlin]
  have hsum_apply : ∀ (s : Finset (Fin d)) (g : Fin d → EuclideanSpace ℝ (Fin d)),
      (∑ j ∈ s, g j).ofLp i = ∑ j ∈ s, (g j).ofLp i := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum_apply]
  simp only [Matrix.mulVec, dotProduct, fderivMatrix_apply, PiLp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma dotProduct_mulVec_fderivMatrix
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x u ξ : EuclideanSpace ℝ (Fin d)) :
    u.ofLp ⬝ᵥ (fderivMatrix F x *ᵥ ξ.ofLp) = ⟪u, fderiv ℝ F x ξ⟫_ℝ := by
  simp only [dotProduct, mulVec_fderivMatrix, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma continuous_gibbsDensity_aux (hf : BasicAssumptions f) (T β lam : ℝ) :
    Continuous (gibbsDensity f T β lam) := by
  have hfun : gibbsDensity f T β lam = fun y ↦
      Real.exp (-invTemp T β lam * f y) / partitionFunc f T β lam :=
    funext (gibbsDensity_def f T β lam)
  rw [hfun]
  exact (Real.continuous_exp.comp (continuous_const.mul hf.contDiff.continuous)).div_const _

private lemma continuous_condTermDensity (hf : BasicAssumptions f) (T β lam t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (condTermDensity f T β lam t x) := by
  have hfun : condTermDensity f T β lam t x = fun y ↦
      diffHeatKernel β (T - t) (x - y) * gibbsDensity f T β lam y / hLambda f T β lam t x :=
    funext (condTermDensity_def f T β lam t x)
  rw [hfun]
  exact (((contDiff_diffHeatKernel (d := d) (k := 0) β (T - t)).continuous.comp
    (continuous_const.sub continuous_id)).mul (continuous_gibbsDensity_aux hf T β lam)).div_const _

private lemma contDiff_hLambda_aux (hf : BasicAssumptions f) {T β lam t : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (hLambda f T β lam t) := by
  have hfun : hLambda f T β lam t =
      fun x ↦ Real.exp (-phiLambda f T β lam t x / (2 * β)) := funext fun x ↦ by
    rw [phiLambda_def]
    have hpos := hLambda_pos hf hT hβ hlam ht x
    have harg : -(-2 * β * Real.log (hLambda f T β lam t x)) / (2 * β) =
        Real.log (hLambda f T β lam t x) := by field_simp [hβ.ne']
    rw [harg, Real.exp_log hpos]
  rw [hfun]
  have hdiv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x ↦ -phiLambda f T β lam t x / (2 * β)) :=
    ((contDiff_phiLambda hf hT hβ hlam ht).neg).div_const (2 * β)
  exact Real.contDiff_exp.comp hdiv

private lemma fderiv_diffHeatKernel_apply_aux {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (z v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (diffHeatKernel β r) z v =
      -(1 / (2 * β * r)) * ⟪z, v⟫_ℝ * diffHeatKernel β r z := by
  have hbr : 0 < β * r := mul_pos hβ hr
  have hfun : diffHeatKernel β r = fun w : EuclideanSpace ℝ (Fin d) ↦
      (4 * π * (β * r)) ^ (-(d : ℝ) / 2) * Real.exp (-‖w‖ ^ 2 / (4 * (β * r))) :=
    funext (diffHeatKernel_apply β r)
  have hnorm : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ z) z :=
    ((hasFDerivAt_id z).norm_sq).congr_fderiv (by ext w; simp)
  have harg : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ -‖w‖ ^ 2 / (4 * (β * r)))
      ((-(1 / (2 * β * r))) • innerSL ℝ z) z := by
    have h1 := (hnorm.neg).mul_const ((4 * (β * r))⁻¹)
    refine h1.congr_fderiv ?_
    ext w
    simp only [smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [hβ.ne', hr.ne']
    ring
  have hexp := (Real.hasDerivAt_exp (-‖z‖ ^ 2 / (4 * (β * r)))).comp_hasFDerivAt z harg
  have hfull := hexp.const_mul ((4 * π * (β * r)) ^ (-(d : ℝ) / 2))
  have hfd_eq : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) ↦
      (4 * π * (β * r)) ^ (-(d : ℝ) / 2) * Real.exp (-‖w‖ ^ 2 / (4 * (β * r)))) z =
      (4 * π * (β * r)) ^ (-(d : ℝ) / 2) •
        (Real.exp (-‖z‖ ^ 2 / (4 * (β * r))) • ((-(1 / (2 * β * r))) • innerSL ℝ z)) :=
    hfull.fderiv
  rw [hfun, hfd_eq]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

private lemma hasDerivAt_diffHeatKernel_shift {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (x ξ y : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ diffHeatKernel β r (x + u • ξ - y))
      (-(1 / (2 * β * r)) * ⟪x + s • ξ - y, ξ⟫_ℝ *
        diffHeatKernel β r (x + s • ξ - y)) s := by
  have hline : HasDerivAt (fun u : ℝ ↦ x + u • ξ - y) ξ s := by
    simpa using (((hasDerivAt_id s).smul_const ξ).const_add x).sub_const y
  have hG_d : HasFDerivAt (diffHeatKernel β r)
      (fderiv ℝ (diffHeatKernel β r) (x + s • ξ - y)) (x + s • ξ - y) :=
    ((contDiff_diffHeatKernel (d := d) (k := 1) β r).differentiable one_ne_zero _).hasFDerivAt
  have hcomp : HasDerivAt (fun u : ℝ ↦ diffHeatKernel β r (x + u • ξ - y))
      (fderiv ℝ (diffHeatKernel β r) (x + s • ξ - y) ξ) s :=
    hG_d.comp_hasDerivAt s hline
  rw [fderiv_diffHeatKernel_apply_aux hβ hr] at hcomp
  exact hcomp

private lemma fderiv_hLambda_apply_aux (hf : BasicAssumptions f) {T β lam t : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T)
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (hLambda f T β lam t) x ξ =
      (hLambda f T β lam t x / (2 * β * (T - t))) *
        ⟪barycenter f T β lam t x - x, ξ⟫_ℝ := by
  have hsub : 0 < T - t := sub_pos.2 ht
  have hh_pos : 0 < hLambda f T β lam t x := hLambda_pos hf hT hβ hlam ht x
  have hh_diff : DifferentiableAt ℝ (hLambda f T β lam t) x :=
    (contDiff_hLambda_aux hf hT hβ hlam ht).differentiable (by simp) x
  have hgrad_log : gradient (fun y ↦ Real.log (hLambda f T β lam t y)) x =
      (hLambda f T β lam t x)⁻¹ • gradient (hLambda f T β lam t) x :=
    ((Real.hasDerivAt_log hh_pos.ne').comp_hasGradientAt hh_diff.hasGradientAt).gradient
  have hdrift := (optimalDrift_def f T β lam t x).symm.trans
    (optimalDrift_eq_barycentric hf hT hβ hlam ht x)
  rw [hgrad_log, smul_smul] at hdrift
  have hinner := congrArg (fun w ↦ ⟪w, ξ⟫_ℝ) hdrift
  rw [inner_smul_left, conj_trivial, inner_gradient_left, inner_neg_left, inner_smul_left,
    conj_trivial, show ⟪x - barycenter f T β lam t x, ξ⟫_ℝ =
      -⟪barycenter f T β lam t x - x, ξ⟫_ℝ by rw [← inner_neg_left, neg_sub],
    mul_neg, neg_neg] at hinner
  have hne : (2 * β) * (hLambda f T β lam t x)⁻¹ ≠ 0 := by positivity
  calc fderiv ℝ (hLambda f T β lam t) x ξ
      = ((2 * β) * (hLambda f T β lam t x)⁻¹)⁻¹ *
          (((2 * β) * (hLambda f T β lam t x)⁻¹) * fderiv ℝ (hLambda f T β lam t) x ξ) := by
        rw [inv_mul_cancel_left₀ hne]
    _ = ((2 * β) * (hLambda f T β lam t x)⁻¹)⁻¹ *
          ((1 / (T - t)) * ⟪barycenter f T β lam t x - x, ξ⟫_ℝ) := by rw [hinner]
    _ = (hLambda f T β lam t x / (2 * β * (T - t))) *
          ⟪barycenter f T β lam t x - x, ξ⟫_ℝ := by
        field_simp [hβ.ne', hsub.ne', hh_pos.ne']

private lemma norm_diffHeatKernel_shift_deriv_le {β r B : ℝ}
    (hβ : 0 < β) (hr : 0 < r) (hB : 0 ≤ B)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_nonneg : ∀ y, 0 ≤ g y) (hg_le : ∀ y, g y ≤ B)
    (x ξ y : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : s ∈ Metric.ball (0 : ℝ) 1) :
    ‖(-(1 / (2 * β * r)) * ⟪x + s • ξ - y, ξ⟫_ℝ *
        diffHeatKernel β r (x + s • ξ - y) * g y) • y‖ ≤
      ((1 / (2 * β * r)) * ((1 + ‖ξ‖) * ‖ξ‖) * B *
        (1 + ‖x‖) * (2 ^ ((d : ℝ) / 2) * Real.exp (‖ξ‖ ^ 2 / (4 * (β * r))))) *
        ((1 + ‖x - y‖) ^ 2 * TauCeti.heatKernel (2 * (β * r)) (x - y)) := by
  have hτ : 0 < β * r := mul_pos hβ hr
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  have hs_le : |s| ≤ 1 := hs.le
  have hshift_eq : x + s • ξ - y = (x - y) + s • ξ := by abel
  have hnorm_shift : ‖x + s • ξ - y‖ ≤ (1 + ‖ξ‖) * (1 + ‖x - y‖) := by
    rw [hshift_eq]
    have h1 : ‖(x - y) + s • ξ‖ ≤ ‖x - y‖ + ‖s • ξ‖ := norm_add_le _ _
    rw [norm_smul, Real.norm_eq_abs] at h1
    have h2 : |s| * ‖ξ‖ ≤ 1 * ‖ξ‖ := mul_le_mul_of_nonneg_right hs_le (norm_nonneg ξ)
    nlinarith [norm_nonneg (x - y), norm_nonneg ξ]
  have hinner_le : |⟪x + s • ξ - y, ξ⟫_ℝ| ≤ (1 + ‖ξ‖) * ‖ξ‖ * (1 + ‖x - y‖) :=
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right hnorm_shift (norm_nonneg ξ)).trans (by ring_nf; rfl))
  have hnorm_y : ‖y‖ ≤ (1 + ‖x‖) * (1 + ‖x - y‖) := by
    have h1 : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by simpa [sub_sub_cancel] using norm_sub_le x (x - y)
    nlinarith [norm_nonneg x, norm_nonneg (x - y)]
  have hker_le : diffHeatKernel β r (x + s • ξ - y) ≤
      (2 ^ ((d : ℝ) / 2) * Real.exp (‖ξ‖ ^ 2 / (4 * (β * r)))) *
        TauCeti.heatKernel (2 * (β * r)) (x - y) := by
    rw [diffHeatKernel_def, hshift_eq]
    have hadd := TauCeti.heatKernel_add_le hτ (x - y) (s • ξ)
    rw [finrank_euclideanSpace_fin] at hadd
    have hsq : ‖s • ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow]
      have h1 : |s| ^ 2 ≤ 1 := by nlinarith [abs_nonneg s]
      nlinarith [sq_nonneg ‖ξ‖]
    have hexp : Real.exp (‖s • ξ‖ ^ 2 / (4 * (β * r))) ≤
        Real.exp (‖ξ‖ ^ 2 / (4 * (β * r))) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right hsq (by positivity))
    exact hadd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp (by positivity))
      (TauCeti.heatKernel_pos (by positivity) _).le)
  have hhk2_nonneg : 0 ≤ TauCeti.heatKernel (2 * (β * r)) (x - y) :=
    (TauCeti.heatKernel_pos (by positivity) _).le
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
    abs_of_pos (by positivity : 0 < 1 / (2 * β * r)),
    abs_of_pos (diffHeatKernel_pos hβ hr _),
    abs_of_nonneg (hg_nonneg y)]
  have hc_nonneg : 0 ≤ 1 / (2 * β * r) := by positivity
  have hm1 := mul_le_mul_of_nonneg_left hinner_le hc_nonneg
  have hm2 := mul_le_mul hm1 hker_le
    (diffHeatKernel_pos hβ hr _).le (by positivity)
  have hm3 := mul_le_mul hm2 (hg_le y) (hg_nonneg y) (by positivity)
  have hm4 := mul_le_mul hm3 hnorm_y (norm_nonneg y) (by positivity)
  exact hm4.trans (by ring_nf; rfl)

private lemma hasDerivAt_integral_kernel_shift {β r B : ℝ}
    (hβ : 0 < β) (hr : 0 < r) (hB : 0 ≤ B)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cont : Continuous g) (hg_nonneg : ∀ y, 0 ≤ g y) (hg_le : ∀ y, g y ≤ B)
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt
      (fun s : ℝ ↦ ∫ y, (diffHeatKernel β r (x + s • ξ - y) * g y) • y)
      (∫ y, (-(1 / (2 * β * r)) * ⟪x - y, ξ⟫_ℝ *
        diffHeatKernel β r (x - y) * g y) • y) 0 := by
  have hτ : 0 < β * r := mul_pos hβ hr
  obtain ⟨C₀, _, hC₀_bound⟩ :=
    TauCeti.exists_one_add_norm_pow_mul_heatKernel_le (E := EuclideanSpace ℝ (Fin d)) hτ 1
  obtain ⟨C₂, _, hC₂_bound⟩ :=
    TauCeti.exists_one_add_norm_pow_mul_heatKernel_le (E := EuclideanSpace ℝ (Fin d))
      (by positivity : 0 < 2 * (β * r)) 2
  have hF_cont : ∀ s : ℝ, Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
      (diffHeatKernel β r (x + s • ξ - y) * g y) • y := fun s ↦
    (((contDiff_diffHeatKernel (d := d) (k := 0) β r).continuous.comp
      (continuous_const.sub continuous_id)).mul hg_cont).smul continuous_id
  have hF'_cont : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
      (-(1 / (2 * β * r)) * ⟪x + (0 : ℝ) • ξ - y, ξ⟫_ℝ *
        diffHeatKernel β r (x + (0 : ℝ) • ξ - y) * g y) • y :=
    ((((continuous_const.mul ((continuous_const.sub continuous_id).inner continuous_const)).mul
      ((contDiff_diffHeatKernel (d := d) (k := 0) β r).continuous.comp
        (continuous_const.sub continuous_id))).mul hg_cont).smul continuous_id)
  have hF0_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      (diffHeatKernel β r (x + (0 : ℝ) • ξ - y) * g y) • y) volume := by
    have hdom : Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
        (B * (1 + ‖x‖) * C₀) * TauCeti.heatKernel (2 * (β * r)) (x - y) :=
      ((TauCeti.integrable_heatKernel (by positivity : 0 < 2 * (β * r))).comp_sub_left x
        ).const_mul _
    refine hdom.mono' (hF_cont 0).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [zero_smul, add_zero, norm_smul, Real.norm_of_nonneg
      (mul_nonneg (diffHeatKernel_pos hβ hr _).le (hg_nonneg y))]
    have hnorm_y : ‖y‖ ≤ (1 + ‖x‖) * (1 + ‖x - y‖) := by
      have h1 : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by simpa [sub_sub_cancel] using norm_sub_le x (x - y)
      nlinarith [norm_nonneg x, norm_nonneg (x - y)]
    rw [diffHeatKernel_def]
    have hm1 := mul_le_mul_of_nonneg_left (hg_le y) (TauCeti.heatKernel_pos hτ (x - y)).le
    have hm2 := mul_le_mul hm1 hnorm_y (norm_nonneg y)
      (mul_nonneg (TauCeti.heatKernel_pos hτ (x - y)).le hB)
    have hC := mul_le_mul_of_nonneg_left (hC₀_bound (x - y))
      (mul_nonneg hB (by positivity : 0 ≤ 1 + ‖x‖))
    exact hm2.trans (by simpa only [pow_one, mul_assoc, mul_left_comm, mul_comm] using hC)
  have hbound_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      ((1 / (2 * β * r)) * ((1 + ‖ξ‖) * ‖ξ‖) * B *
        (1 + ‖x‖) * (2 ^ ((d : ℝ) / 2) * Real.exp (‖ξ‖ ^ 2 / (4 * (β * r)))) * C₂) *
        TauCeti.heatKernel (2 * (2 * (β * r))) (x - y)) volume :=
    ((TauCeti.integrable_heatKernel (by positivity : 0 < 2 * (2 * (β * r)))).comp_sub_left x
      ).const_mul _
  have hbound : ∀ᵐ y, ∀ s ∈ Metric.ball (0 : ℝ) 1,
      ‖(-(1 / (2 * β * r)) * ⟪x + s • ξ - y, ξ⟫_ℝ *
          diffHeatKernel β r (x + s • ξ - y) * g y) • y‖ ≤
        ((1 / (2 * β * r)) * ((1 + ‖ξ‖) * ‖ξ‖) * B *
          (1 + ‖x‖) * (2 ^ ((d : ℝ) / 2) * Real.exp (‖ξ‖ ^ 2 / (4 * (β * r)))) * C₂) *
          TauCeti.heatKernel (2 * (2 * (β * r))) (x - y) :=
    ae_of_all _ fun y s hs ↦ by
      refine (norm_diffHeatKernel_shift_deriv_le hβ hr hB hg_nonneg hg_le x ξ y hs).trans ?_
      have hpref : 0 ≤ (1 / (2 * β * r)) * ((1 + ‖ξ‖) * ‖ξ‖) * B *
          (1 + ‖x‖) * (2 ^ ((d : ℝ) / 2) * Real.exp (‖ξ‖ ^ 2 / (4 * (β * r)))) := by
        positivity
      have hC := mul_le_mul_of_nonneg_left (hC₂_bound (x - y)) hpref
      simpa only [mul_assoc] using hC
  have h_diff : ∀ᵐ y, ∀ s ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt
        (fun u : ℝ ↦ (diffHeatKernel β r (x + u • ξ - y) * g y) • y)
        ((-(1 / (2 * β * r)) * ⟪x + s • ξ - y, ξ⟫_ℝ *
          diffHeatKernel β r (x + s • ξ - y) * g y) • y) s :=
    ae_of_all _ fun y s _ ↦
      ((hasDerivAt_diffHeatKernel_shift hβ hr x ξ y s).mul_const (g y)).smul_const y
  have hdom_res := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    (Eventually.of_forall fun s ↦ (hF_cont s).aestronglyMeasurable)
    hF0_int hF'_cont.aestronglyMeasurable hbound hbound_int h_diff
  simpa only [zero_smul, add_zero] using hdom_res.2

private lemma fderiv_integral_diffHeatKernel_smul_id (hf : BasicAssumptions f) {T β lam r : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (hr : 0 < r)
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt
      (fun s : ℝ ↦ ∫ y, (diffHeatKernel β r (x + s • ξ - y) * gibbsDensity f T β lam y) • y)
      (∫ y, (-(1 / (2 * β * r)) * ⟪x - y, ξ⟫_ℝ *
        diffHeatKernel β r (x - y) * gibbsDensity f T β lam y) • y) 0 :=
  hasDerivAt_integral_kernel_shift hβ hr
    (div_nonneg (Real.exp_pos _).le (partitionFunc_pos hf hT hβ hlam).le)
    (continuous_gibbsDensity_aux hf T β lam)
    (fun y ↦ (gibbsDensity_pos hf hT hβ hlam y).le)
    (gibbsDensity_le hf hT hβ hlam) x ξ

private lemma fderiv_hLambda_mul_barycenter (hf : BasicAssumptions f) {T β lam t : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T)
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z ↦ hLambda f T β lam t z • barycenter f T β lam t z) x ξ =
      ∫ y, (-(1 / (2 * β * (T - t))) * ⟪x - y, ξ⟫_ℝ *
        diffHeatKernel β (T - t) (x - y) * gibbsDensity f T β lam y) • y := by
  have hsub : 0 < T - t := sub_pos.2 ht
  have hh_cd := contDiff_hLambda_aux hf hT hβ hlam ht
  have ha_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (barycenter f T β lam t) := by
    have hfun : barycenter f T β lam t =
        fun z ↦ z - (T - t) • gradient (phiLambda f T β lam t) z :=
      funext (barycenter_eq_sub_smul_gradient_phiLambda hf hT hβ hlam ht)
    rw [hfun]
    exact contDiff_id.sub
      (((contDiff_phiLambda hf hT hβ hlam ht).gradient_right (m := (⊤ : ℕ∞)) (by simp)).const_smul
        (T - t))
  have hG_eq : (fun z ↦ hLambda f T β lam t z • barycenter f T β lam t z) =
      fun z ↦ ∫ y, (diffHeatKernel β (T - t) (z - y) * gibbsDensity f T β lam y) • y :=
    funext fun z ↦ by
      rw [barycenter_eq_integral hf hT hβ hlam ht z, ← integral_smul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [smul_smul, condTermDensity_def, mul_div_cancel₀ _ (hLambda_pos hf hT hβ hlam ht z).ne']
  have hLHS_diff : DifferentiableAt ℝ
      (fun z ↦ hLambda f T β lam t z • barycenter f T β lam t z) x :=
    (hh_cd.differentiable (by simp) x).smul (ha_cd.differentiable (by simp) x)
  have hLHS_diff0 : DifferentiableAt ℝ
      (fun z ↦ hLambda f T β lam t z • barycenter f T β lam t z) (x + (0 : ℝ) • ξ) := by
    simpa only [zero_smul, add_zero] using hLHS_diff
  have hline0 : HasDerivAt (fun r : ℝ ↦ x + r • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add x
  have hLHS_deriv : HasDerivAt
      (fun r : ℝ ↦ ∫ y, (diffHeatKernel β (T - t) (x + r • ξ - y) * gibbsDensity f T β lam y) • y)
      (fderiv ℝ (fun z ↦ hLambda f T β lam t z • barycenter f T β lam t z) x ξ) 0 := by
    have hfun : (fun r : ℝ ↦
        ∫ y, (diffHeatKernel β (T - t) (x + r • ξ - y) * gibbsDensity f T β lam y) • y) =
        fun r : ℝ ↦ hLambda f T β lam t (x + r • ξ) • barycenter f T β lam t (x + r • ξ) :=
      funext fun r ↦ (congrFun hG_eq (x + r • ξ)).symm
    rw [hfun]
    have hcomp := hLHS_diff0.hasFDerivAt.comp_hasDerivAt 0 hline0
    rw [zero_smul, add_zero] at hcomp
    exact hcomp
  exact hLHS_deriv.unique (fderiv_integral_diffHeatKernel_smul_id hf hT hβ hlam hsub x ξ)

private lemma integrable_finset_sum_real {ι : Type*} (s : Finset ι)
    (g : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (hg : ∀ i ∈ s, Integrable (g i) volume) :
    Integrable (fun y ↦ ∑ i ∈ s, g i y) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun y ↦ ∑ i ∈ insert a s, g i y) =
        fun y ↦ g a y + ∑ i ∈ s, g i y := funext fun y ↦ Finset.sum_insert ha
    rw [hsum]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {ι : Type*} (s : Finset ι)
    (g : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (hg : ∀ i ∈ s, Integrable (g i) volume) :
    (∑ i ∈ s, ∫ y, g i y) = ∫ y, ∑ i ∈ s, g i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi),
      ← integral_add (hg a (Finset.mem_insert_self a s))
        (integrable_finset_sum_real s _ fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [Finset.sum_insert ha]

private lemma quadraticForm_condTermCov (hf : BasicAssumptions f) {T β lam t : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T)
    (x v : EuclideanSpace ℝ (Fin d)) :
    v.ofLp ⬝ᵥ (condTermCov f T β lam t x *ᵥ v.ofLp) =
      ∫ y, ⟪v, y - barycenter f T β lam t x⟫_ℝ ^ 2 * condTermDensity f T β lam t x y := by
  have hint_prod : ∀ i j : Fin d, Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
      (y i - barycenter f T β lam t x i) * (y j - barycenter f T β lam t x j) *
        condTermDensity f T β lam t x y := fun i j ↦ by
    set a := barycenter f T β lam t x
    have hcont : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
        (y i - a i) * (y j - a j) * condTermDensity f T β lam t x y :=
      ((((EuclideanSpace.proj i).continuous.sub continuous_const).mul
        ((EuclideanSpace.proj j).continuous.sub continuous_const)).mul
        (continuous_condTermDensity hf T β lam t x))
    have hdom : Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
        ‖y‖ ^ 2 * condTermDensity f T β lam t x y +
          (2 * ‖a‖) * (‖y‖ ^ 1 * condTermDensity f T β lam t x y) +
          (‖a‖ ^ 2) * (‖y‖ ^ 0 * condTermDensity f T β lam t x y) :=
      ((integrable_norm_pow_mul_condTermDensity hf hT hβ hlam ht x 2).add
        ((integrable_norm_pow_mul_condTermDensity hf hT hβ hlam ht x 1).const_mul (2 * ‖a‖))).add
        ((integrable_norm_pow_mul_condTermDensity hf hT hβ hlam ht x 0).const_mul (‖a‖ ^ 2))
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_of_nonneg (condTermDensity_pos hf hT hβ hlam ht x y).le]
    have hi : |y i - a i| ≤ ‖y‖ + ‖a‖ := by
      calc |y i - a i| = ‖(y - a) i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖y - a‖ := PiLp.norm_apply_le (y - a) i
        _ ≤ ‖y‖ + ‖a‖ := norm_sub_le y a
    have hj : |y j - a j| ≤ ‖y‖ + ‖a‖ := by
      calc |y j - a j| = ‖(y - a) j‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖y - a‖ := PiLp.norm_apply_le (y - a) j
        _ ≤ ‖y‖ + ‖a‖ := norm_sub_le y a
    have hsq : (‖y‖ + ‖a‖) * (‖y‖ + ‖a‖) * condTermDensity f T β lam t x y =
        ‖y‖ ^ 2 * condTermDensity f T β lam t x y +
          (2 * ‖a‖) * (‖y‖ ^ 1 * condTermDensity f T β lam t x y) +
          (‖a‖ ^ 2) * (‖y‖ ^ 0 * condTermDensity f T β lam t x y) := by ring
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hi hj (abs_nonneg _) (by positivity))
      (condTermDensity_pos hf hT hβ hlam ht x y).le).trans hsq.le
  simp only [dotProduct, Matrix.mulVec, condTermCov_apply_eq_integral hf hT hβ hlam ht x,
    Finset.mul_sum]
  simp_rw [← integral_mul_const, ← integral_const_mul]
  have hinner_sum : ∀ i : Fin d,
      (∑ j : Fin d, ∫ y, v.ofLp i *
        ((y.ofLp i - (barycenter f T β lam t x).ofLp i) *
          (y.ofLp j - (barycenter f T β lam t x).ofLp j) *
          condTermDensity f T β lam t x y * v.ofLp j)) =
      ∫ y, ∑ j : Fin d, v.ofLp i *
        ((y.ofLp i - (barycenter f T β lam t x).ofLp i) *
          (y.ofLp j - (barycenter f T β lam t x).ofLp j) *
          condTermDensity f T β lam t x y * v.ofLp j) := fun i ↦
    integral_finset_sum_real Finset.univ _ fun j _ ↦ ((hint_prod i j).mul_const _).const_mul _
  simp_rw [hinner_sum]
  rw [integral_finset_sum_real Finset.univ _ fun i _ ↦
    integrable_finset_sum_real Finset.univ _ fun j _ ↦ ((hint_prod i j).mul_const _).const_mul _]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial, sq,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end Helpers

/-! ### 3. Barycentric Differential Identities (`Prop \ref{barycenter_differential}`) -/

section BarycenterDifferential

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The barycenter `x ↦ a_λ(t, x)` is `C^∞` in space for `t < T`. -/
theorem contDiff_barycenter (hf : BasicAssumptions f) {T β lam t : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (barycenter f T β lam t) := by
  have hfun : barycenter f T β lam t =
      fun x ↦ x - (T - t) • gradient (phiLambda f T β lam t) x :=
    funext (barycenter_eq_sub_smul_gradient_phiLambda hf hT hβ hlam ht)
  rw [hfun]
  exact contDiff_id.sub
    (((contDiff_phiLambda hf hT hβ hlam ht).gradient_right (m := (⊤ : ℕ∞)) (by simp)).const_smul
      (T - t))

/-- **Proposition 2.6(1) (Hessian identity `\eqref{Ceta_factorization}`).**
`D_x a_λ(t, x) = I_d - (T - t) D_x^2 Φ_λ(t, x)`. -/
theorem fderivMatrix_barycenter_eq_sub_hessian_phiLambda (hf : BasicAssumptions f) {T β lam t : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderivMatrix (barycenter f T β lam t) x =
      1 - (T - t) • hessianMatrix (phiLambda f T β lam t) x := by
  classical
  set g := phiLambda f T β lam t
  have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := contDiff_phiLambda hf hT hβ hlam ht
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by simp)
  have hgrad_cd : ContDiff ℝ 2 (gradient g) := hg.gradient_right (m := 2) (by simp)
  have hgrad_diff : DifferentiableAt ℝ (gradient g) x :=
    hgrad_cd.differentiable (by norm_num) x
  have hfun : barycenter f T β lam t = fun z ↦ z - (T - t) • gradient g z :=
    funext (barycenter_eq_sub_smul_gradient_phiLambda hf hT hβ hlam ht)
  have hfd : fderiv ℝ (barycenter f T β lam t) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (T - t) • fderiv ℝ (gradient g) x := by
    rw [hfun]
    exact ((hasFDerivAt_id x).sub (hgrad_diff.hasFDerivAt.const_smul (T - t))).fderiv
  ext i j
  rw [fderivMatrix_apply, hfd]
  simp only [sub_apply, ContinuousLinearMap.coe_id', id_eq,
    smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.sub_apply, Matrix.smul_apply, hessianMatrix_apply]
  congr 1
  · simp [PiLp.single_apply, Matrix.one_apply]
  · congr 1
    set ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
    set ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
    have hcomp1 : HasFDerivAt (fun z ↦ ⟪ei, gradient g z⟫_ℝ)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) ei).comp (fderiv ℝ (gradient g) x))
        x :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) ei).hasFDerivAt.comp x
        hgrad_diff.hasFDerivAt
    have hfun_eq : (fun z ↦ ⟪ei, gradient g z⟫_ℝ) = fun z ↦ fderiv ℝ g z ei :=
      funext fun z ↦ by rw [real_inner_comm, inner_gradient_left]
    have hcomp2 : HasFDerivAt (fun z ↦ ⟪ei, gradient g z⟫_ℝ)
        ((ContinuousLinearMap.apply ℝ ℝ ei).comp (fderiv ℝ (fderiv ℝ g) x)) x := by
      rw [hfun_eq]
      exact (ContinuousLinearMap.apply ℝ ℝ ei).hasFDerivAt.comp x
        ((hg2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt
    have heq := congrArg (fun L ↦ L ej) (hcomp1.unique hcomp2)
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.apply_apply, ei,
      EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul] at heq
    rw [heq]
    exact ContDiffAt.isSymmSndFDerivAt (hg2.contDiffAt) (by norm_num) ej ei

/-- **Proposition 2.6(2) (Directional covariance derivative).**
`D_x a_λ(t, x) ξ = (1 / (2β(T - t))) ∫ ⟨y - a_λ(t, x), ξ⟩ η_{λ,t,x}(y) (y - a_λ(t, x)) dy`. -/
theorem fderiv_barycenter_eq_cov_integral (hf : BasicAssumptions f) {T β lam t : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T)
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (barycenter f T β lam t) x ξ =
      (1 / (2 * β * (T - t))) •
        ∫ y, (⟪y - barycenter f T β lam t x, ξ⟫_ℝ * condTermDensity f T β lam t x y) •
          (y - barycenter f T β lam t x) := by
  have hsub : 0 < T - t := sub_pos.2 ht
  have hh_pos : 0 < hLambda f T β lam t x := hLambda_pos hf hT hβ hlam ht x
  have hh_diff : DifferentiableAt ℝ (hLambda f T β lam t) x :=
    (contDiff_hLambda_aux hf hT hβ hlam ht).differentiable (by simp) x
  have ha_diff : DifferentiableAt ℝ (barycenter f T β lam t) x :=
    (contDiff_barycenter hf hT hβ hlam ht).differentiable (by simp) x
  have hprod_fd : fderiv ℝ (fun z ↦ hLambda f T β lam t z • barycenter f T β lam t z) x ξ =
      (fderiv ℝ (hLambda f T β lam t) x ξ) • barycenter f T β lam t x +
        hLambda f T β lam t x • fderiv ℝ (barycenter f T β lam t) x ξ := by
    have hsmul := congrArg (fun L ↦ L ξ) (hh_diff.hasFDerivAt.smul ha_diff.hasFDerivAt).fderiv
    change (fderiv ℝ (fun z ↦ hLambda f T β lam t z • barycenter f T β lam t z) x) ξ = _ at hsmul
    simpa [ContinuousLinearMap.smulRight_apply, add_comm] using hsmul
  have htot := hprod_fd.symm.trans (fderiv_hLambda_mul_barycenter hf hT hβ hlam ht x ξ)
  rw [fderiv_hLambda_apply_aux hf hT hβ hlam ht x ξ] at htot
  set a := barycenter f T β lam t x
  set c : ℝ := 1 / (2 * β * (T - t))
  have hint_y : Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
      condTermDensity f T β lam t x y • y := by
    have hcont : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
        condTermDensity f T β lam t x y • y :=
      (continuous_condTermDensity hf T β lam t x).smul continuous_id
    refine (integrable_norm_pow_mul_condTermDensity hf hT hβ hlam ht x 1).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (condTermDensity_pos hf hT hβ hlam ht x y).le, pow_one,
      mul_comm]
  have hint_inner_y : Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
      (⟪y - a, ξ⟫_ℝ * condTermDensity f T β lam t x y) • y := by
    have hcont : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
        (⟪y - a, ξ⟫_ℝ * condTermDensity f T β lam t x y) • y :=
      (((continuous_id.sub continuous_const).inner continuous_const).mul
        (continuous_condTermDensity hf T β lam t x)).smul continuous_id
    have hdom : Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
        ‖ξ‖ * (‖y‖ ^ 2 * condTermDensity f T β lam t x y +
          ‖a‖ * (‖y‖ ^ 1 * condTermDensity f T β lam t x y)) :=
      ((integrable_norm_pow_mul_condTermDensity hf hT hβ hlam ht x 2).add
        ((integrable_norm_pow_mul_condTermDensity hf hT hβ hlam ht x 1).const_mul ‖a‖)
        ).const_mul ‖ξ‖
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [norm_smul, norm_mul, Real.norm_eq_abs,
      Real.norm_of_nonneg (condTermDensity_pos hf hT hβ hlam ht x y).le]
    have h1 : |⟪y - a, ξ⟫_ℝ| ≤ (‖y‖ + ‖a‖) * ‖ξ‖ :=
      (abs_real_inner_le_norm (y - a) ξ).trans
        (mul_le_mul_of_nonneg_right (norm_sub_le y a) (norm_nonneg ξ))
    have h2 : (‖y‖ + ‖a‖) * ‖ξ‖ * condTermDensity f T β lam t x y * ‖y‖ =
        ‖ξ‖ * (‖y‖ ^ 2 * condTermDensity f T β lam t x y +
          ‖a‖ * (‖y‖ ^ 1 * condTermDensity f T β lam t x y)) := by ring
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1
      (condTermDensity_pos hf hT hβ hlam ht x y).le) (norm_nonneg y)).trans h2.le
  have hint_inner_a : Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
      (⟪y - a, ξ⟫_ℝ * condTermDensity f T β lam t x y) • a := by
    have hcont : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
        (⟪y - a, ξ⟫_ℝ * condTermDensity f T β lam t x y) • a :=
      (((continuous_id.sub continuous_const).inner continuous_const).mul
        (continuous_condTermDensity hf T β lam t x)).smul continuous_const
    have hdom : Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
        (‖ξ‖ * ‖a‖) * (‖y‖ ^ 1 * condTermDensity f T β lam t x y +
          ‖a‖ * (‖y‖ ^ 0 * condTermDensity f T β lam t x y)) :=
      ((integrable_norm_pow_mul_condTermDensity hf hT hβ hlam ht x 1).add
        ((integrable_norm_pow_mul_condTermDensity hf hT hβ hlam ht x 0).const_mul ‖a‖)
        ).const_mul (‖ξ‖ * ‖a‖)
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [norm_smul, norm_mul, Real.norm_eq_abs,
      Real.norm_of_nonneg (condTermDensity_pos hf hT hβ hlam ht x y).le]
    have h1 : |⟪y - a, ξ⟫_ℝ| ≤ (‖y‖ + ‖a‖) * ‖ξ‖ :=
      (abs_real_inner_le_norm (y - a) ξ).trans
        (mul_le_mul_of_nonneg_right (norm_sub_le y a) (norm_nonneg ξ))
    have h2 : (‖y‖ + ‖a‖) * ‖ξ‖ * condTermDensity f T β lam t x y * ‖a‖ =
        (‖ξ‖ * ‖a‖) * (‖y‖ ^ 1 * condTermDensity f T β lam t x y +
          ‖a‖ * (‖y‖ ^ 0 * condTermDensity f T β lam t x y)) := by ring
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1
      (condTermDensity_pos hf hT hβ hlam ht x y).le) (norm_nonneg a)).trans h2.le
  have hmean_zero : ∫ y, (⟪y - a, ξ⟫_ℝ * condTermDensity f T β lam t x y) • a = 0 := by
    rw [integral_smul_const]
    have hsc : ∫ y, ⟪y - a, ξ⟫_ℝ * condTermDensity f T β lam t x y = 0 := by
      have hint_pair : Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
          ⟪y, ξ⟫_ℝ * condTermDensity f T β lam t x y :=
        ((innerSL ℝ ξ).integrable_comp hint_y).congr (ae_of_all _ fun y ↦ by
          simp only [innerSL_apply_apply, inner_smul_right, real_inner_comm ξ y, mul_comm])
      have hcomm : ⟪∫ y, condTermDensity f T β lam t x y • y, ξ⟫_ℝ =
          ∫ y, ⟪y, ξ⟫_ℝ * condTermDensity f T β lam t x y := by
        rw [real_inner_comm, ← innerSL_apply_apply, ← (innerSL ℝ ξ).integral_comp_comm hint_y]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        simp only [innerSL_apply_apply, inner_smul_right, real_inner_comm ξ y, mul_comm]
      have hsub_int : ∫ y, ⟪y - a, ξ⟫_ℝ * condTermDensity f T β lam t x y =
          (∫ y, ⟪y, ξ⟫_ℝ * condTermDensity f T β lam t x y) -
            (∫ y, condTermDensity f T β lam t x y) * ⟪a, ξ⟫_ℝ := by
        rw [← integral_mul_const,
          ← integral_sub hint_pair
            ((integrable_condTermDensity hf hT hβ hlam ht x).mul_const ⟪a, ξ⟫_ℝ)]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [inner_sub_left, sub_mul, mul_comm (condTermDensity f T β lam t x y) ⟪a, ξ⟫_ℝ]
      rw [hsub_int, ← hcomm, ← barycenter_eq_integral hf hT hβ hlam ht x,
        integral_condTermDensity hf hT hβ hlam ht x, one_mul, sub_self]
    rw [hsc, zero_smul]
  have hcov_split :
      ∫ y, (⟪y - a, ξ⟫_ℝ * condTermDensity f T β lam t x y) • (y - a) =
        (∫ y, (⟪y - x, ξ⟫_ℝ * condTermDensity f T β lam t x y) • y) - ⟪a - x, ξ⟫_ℝ • a := by
    simp_rw [smul_sub]
    rw [integral_sub hint_inner_y hint_inner_a, hmean_zero, sub_zero]
    have hsub_y : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        (⟪y - x, ξ⟫_ℝ * condTermDensity f T β lam t x y) • y) := by
      refine (hint_inner_y.add (hint_y.smul ⟪a - x, ξ⟫_ℝ)).congr (ae_of_all _ fun y ↦ ?_)
      simp only [Pi.add_apply, Pi.smul_apply]
      rw [← mul_smul, ← add_smul, ← add_mul, ← inner_add_left,
        show y - a + (a - x) = y - x by abel]
    have hdecomp : ∀ y, (⟪y - a, ξ⟫_ℝ * condTermDensity f T β lam t x y) • y =
        (⟪y - x, ξ⟫_ℝ * condTermDensity f T β lam t x y) • y -
          ⟪a - x, ξ⟫_ℝ • (condTermDensity f T β lam t x y • y) := fun y ↦ by
      rw [← mul_smul, ← sub_smul, ← sub_mul, ← inner_sub_left,
        show y - x - (a - x) = y - a by abel]
    simp_rw [hdecomp]
    have hint_scaled : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        ⟪a - x, ξ⟫_ℝ • (condTermDensity f T β lam t x y • y)) :=
      hint_y.smul ⟪a - x, ξ⟫_ℝ
    rw [integral_sub hsub_y hint_scaled, integral_smul,
      ← barycenter_eq_integral hf hT hβ hlam ht x]
  have hrhs_rew :
      ∫ y, (-(1 / (2 * β * (T - t))) * ⟪x - y, ξ⟫_ℝ *
          diffHeatKernel β (T - t) (x - y) * gibbsDensity f T β lam y) • y =
        (hLambda f T β lam t x * c) •
          ∫ y, (⟪y - x, ξ⟫_ℝ * condTermDensity f T β lam t x y) • y := by
    rw [← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have hsc : -(1 / (2 * β * (T - t))) * ⟪x - y, ξ⟫_ℝ *
        diffHeatKernel β (T - t) (x - y) * gibbsDensity f T β lam y =
        (hLambda f T β lam t x * c) *
          (⟪y - x, ξ⟫_ℝ * condTermDensity f T β lam t x y) := by
      rw [condTermDensity_def,
        show ⟪x - y, ξ⟫_ℝ = -⟪y - x, ξ⟫_ℝ by rw [← inner_neg_left, neg_sub]]
      dsimp only [c]
      have hg_ne := (gibbsDensity_pos hf hT hβ hlam y).ne'
      field_simp [hh_pos.ne', hβ.ne', hsub.ne', hg_ne]
    rw [hsc, mul_smul]
  rw [hrhs_rew] at htot
  have hmul := congrArg ((hLambda f T β lam t x)⁻¹ • ·) htot
  have hcoef1 : (hLambda f T β lam t x)⁻¹ *
      (hLambda f T β lam t x / (2 * β * (T - t)) * ⟪a - x, ξ⟫_ℝ) = c * ⟪a - x, ξ⟫_ℝ := by
    dsimp only [c]
    field_simp [hh_pos.ne', hβ.ne', hsub.ne']
  have hcoef2 : (hLambda f T β lam t x)⁻¹ * (hLambda f T β lam t x * c) = c := by
    field_simp [hh_pos.ne']
  rw [smul_add, ← mul_smul, ← mul_smul, ← mul_smul, hcoef1, hcoef2,
    inv_mul_cancel₀ hh_pos.ne', one_smul] at hmul
  rw [hcov_split, smul_sub, ← mul_smul]
  exact eq_sub_of_add_eq' hmul

/-- **Proposition 2.6(3) (Covariance matrix factorization `\eqref{Ceta_factorization}`).**
`D_x a_λ(t, x) = (1 / (2β(T - t))) Cov_{η_{λ,t,x}}(Y)`. -/
theorem fderivMatrix_barycenter_eq_smul_condTermCov (hf : BasicAssumptions f) {T β lam t : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderivMatrix (barycenter f T β lam t) x =
      (1 / (2 * β * (T - t))) • condTermCov f T β lam t x := by
  ext i j
  rw [fderivMatrix_apply, fderiv_barycenter_eq_cov_integral hf hT hβ hlam ht x
    (EuclideanSpace.single j 1), Matrix.smul_apply, smul_eq_mul,
    condTermCov_apply_eq_integral hf hT hβ hlam ht x i j]
  simp only [PiLp.smul_apply, smul_eq_mul]
  congr 1
  set a := barycenter f T β lam t x
  have hint : Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
      (⟪y - a, EuclideanSpace.single j 1⟫_ℝ * condTermDensity f T β lam t x y) • (y - a) := by
    have hcont : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
        (⟪y - a, EuclideanSpace.single j 1⟫_ℝ * condTermDensity f T β lam t x y) • (y - a) :=
      (((continuous_id.sub continuous_const).inner continuous_const).mul
        (continuous_condTermDensity hf T β lam t x)).smul (continuous_id.sub continuous_const)
    set ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
    have hdom : Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
        ‖ej‖ * (‖y‖ ^ 2 * condTermDensity f T β lam t x y +
          (2 * ‖a‖) * (‖y‖ ^ 1 * condTermDensity f T β lam t x y) +
          (‖a‖ ^ 2) * (‖y‖ ^ 0 * condTermDensity f T β lam t x y)) :=
      (((integrable_norm_pow_mul_condTermDensity hf hT hβ hlam ht x 2).add
        ((integrable_norm_pow_mul_condTermDensity hf hT hβ hlam ht x 1).const_mul (2 * ‖a‖))).add
        ((integrable_norm_pow_mul_condTermDensity hf hT hβ hlam ht x 0).const_mul (‖a‖ ^ 2))
        ).const_mul ‖ej‖
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    have hcd_nonneg : 0 ≤ condTermDensity f T β lam t x y :=
      (condTermDensity_pos hf hT hβ hlam ht x y).le
    rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hcd_nonneg]
    have h1 : |⟪y - a, ej⟫_ℝ| ≤ (‖y‖ + ‖a‖) * ‖ej‖ :=
      (abs_real_inner_le_norm (y - a) ej).trans
        (mul_le_mul_of_nonneg_right (norm_sub_le y a) (norm_nonneg ej))
    have h2 : ‖y - a‖ ≤ ‖y‖ + ‖a‖ := norm_sub_le y a
    have h3 : (‖y‖ + ‖a‖) * ‖ej‖ * condTermDensity f T β lam t x y * (‖y‖ + ‖a‖) =
        ‖ej‖ * (‖y‖ ^ 2 * condTermDensity f T β lam t x y +
          (2 * ‖a‖) * (‖y‖ ^ 1 * condTermDensity f T β lam t x y) +
          (‖a‖ ^ 2) * (‖y‖ ^ 0 * condTermDensity f T β lam t x y)) := by ring
    exact (mul_le_mul (mul_le_mul_of_nonneg_right h1 hcd_nonneg) h2 (norm_nonneg _)
      (mul_nonneg (mul_nonneg (by positivity) (norm_nonneg ej)) hcd_nonneg)).trans h3.le
  have hproj : (∫ y, (⟪y - a, EuclideanSpace.single j 1⟫_ℝ *
      condTermDensity f T β lam t x y) • (y - a)) i =
      ∫ y, ((⟪y - a, EuclideanSpace.single j 1⟫_ℝ *
        condTermDensity f T β lam t x y) • (y - a)) i := by
    have hc := (EuclideanSpace.proj i).integral_comp_comm hint
    simpa [PiLp.proj_apply] using hc.symm
  rw [hproj]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [PiLp.smul_apply, PiLp.sub_apply, EuclideanSpace.inner_single_right,
    starRingEnd_apply, star_trivial, smul_eq_mul]
  ring

/-- `D_x a_λ(t, x)` is positive semidefinite for `t < T`. -/
theorem posSemidef_fderivMatrix_barycenter (hf : BasicAssumptions f) {T β lam t : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T)
    (x : EuclideanSpace ℝ (Fin d)) :
    (fderivMatrix (barycenter f T β lam t) x).PosSemidef := by
  have hsub : 0 < T - t := sub_pos.2 ht
  rw [fderivMatrix_barycenter_eq_smul_condTermCov hf hT hβ hlam ht x]
  exact (posSemidef_condTermCov hf hT hβ hlam ht x).smul (by positivity)

/-- `D_x a_λ(t, x)` is Hermitian (symmetric over `ℝ`) for `t < T`. -/
theorem isHermitian_fderivMatrix_barycenter (hf : BasicAssumptions f) {T β lam t : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T)
    (x : EuclideanSpace ℝ (Fin d)) :
    (fderivMatrix (barycenter f T β lam t) x).IsHermitian :=
  (posSemidef_fderivMatrix_barycenter hf hT hβ hlam ht x).isHermitian

end BarycenterDifferential

/-! ### 4. Trace Factorization and Factorized One-Sided Lipschitz Bounds -/

section FactorizedOSL

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- **Pointwise trace identity (`\eqref{Ceta_terminal_factorized}`).**
`tr Cov_{η_{λ,t,x}}(Y) = 2β(T - t)(d - (T - t) Δ Φ_λ(t, x))`. -/
theorem trace_condTermCov_eq_laplacian_phiLambda (hf : BasicAssumptions f) {T β lam t : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T)
    (x : EuclideanSpace ℝ (Fin d)) :
    (condTermCov f T β lam t x).trace =
      (2 * β * (T - t)) * ((d : ℝ) - (T - t) * Δ (phiLambda f T β lam t) x) := by
  have hsub : 0 < T - t := sub_pos.2 ht
  have hmat := (fderivMatrix_barycenter_eq_smul_condTermCov hf hT hβ hlam ht x).symm.trans
    (fderivMatrix_barycenter_eq_sub_hessian_phiLambda hf hT hβ hlam ht x)
  have htr := congrArg Matrix.trace hmat
  simp only [Matrix.trace_smul, smul_eq_mul, Matrix.trace_sub, Matrix.trace_one,
    Fintype.card_fin, trace_hessianMatrix_eq_laplacian] at htr
  calc (condTermCov f T β lam t x).trace
      = (2 * β * (T - t)) *
          ((1 / (2 * β * (T - t))) * (condTermCov f T β lam t x).trace) := by
        field_simp [hβ.ne', hsub.ne']
    _ = (2 * β * (T - t)) * ((d : ℝ) - (T - t) * Δ (phiLambda f T β lam t) x) := by rw [htr]

/-- **Segment trace covariance factorization (`\eqref{Ceta_terminal_factorized}`).**
`C_{η_λ}(t, x₁, x₂) = 2β(T - t) ∫_0^1 (d - (T - t) Δ Φ_λ(t, x(θ))) dθ`. -/
theorem traceCovSegment_eq_integral_laplacian_phiLambda (hf : BasicAssumptions f) {T β lam t : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    traceCovSegment f T β lam t x₁ x₂ =
      (2 * β * (T - t)) *
        ∫ θ in (0 : ℝ)..1,
          ((d : ℝ) - (T - t) * Δ (phiLambda f T β lam t) (x₁ + θ • (x₂ - x₁))) := by
  rw [traceCovSegment_def]
  simp_rw [trace_condTermCov_eq_laplacian_phiLambda hf hT hβ hlam ht]
  rw [intervalIntegral.integral_const_mul]

/-- **Corollary 2.7(1) (Directional one-sided Lipschitz identity `\eqref{eq:OSL_directional}`).**
`⟪a_λ(t, x₂) - a_λ(t, x₁), x₂ - x₁⟫ =
∫_0^1 (x₂ - x₁)ᵀ (I_d - (T - t) D_x^2 Φ_λ(t, x(θ))) (x₂ - x₁) dθ`. -/
theorem inner_barycenter_sub_eq_hessian_integral (hf : BasicAssumptions f) {T β lam t : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    ⟪barycenter f T β lam t x₂ - barycenter f T β lam t x₁, x₂ - x₁⟫_ℝ =
      ∫ θ in (0 : ℝ)..1,
        (x₂ - x₁).ofLp ⬝ᵥ
          ((1 - (T - t) • hessianMatrix (phiLambda f T β lam t) (x₁ + θ • (x₂ - x₁))) *ᵥ
            (x₂ - x₁).ofLp) := by
  have ha_cd := contDiff_barycenter hf hT hβ hlam ht
  have ha_cont_fd : Continuous (fderiv ℝ (barycenter f T β lam t)) :=
    (ha_cd.fderiv_right (m := 0) (by simp)).continuous
  set v : EuclideanSpace ℝ (Fin d) := x₂ - x₁
  set φ : ℝ → ℝ := fun θ ↦ ⟪v, barycenter f T β lam t (x₁ + θ • v)⟫_ℝ
  set φ' : ℝ → ℝ := fun θ ↦
    v.ofLp ⬝ᵥ ((1 - (T - t) • hessianMatrix (phiLambda f T β lam t) (x₁ + θ • v)) *ᵥ v.ofLp)
  have hd : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt φ (φ' θ) θ := fun θ _ ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x₁ + s • v) v θ := by
      simpa using ((hasDerivAt_id θ).smul_const v).const_add x₁
    have hcomp :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v).hasFDerivAt.comp_hasDerivAt
        θ ((ha_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ hline)
    simp only [Function.comp_def, InnerProductSpace.toDual_apply_apply] at hcomp
    have hval : ⟪v, fderiv ℝ (barycenter f T β lam t) (x₁ + θ • v) v⟫_ℝ = φ' θ := by
      rw [← dotProduct_mulVec_fderivMatrix,
        fderivMatrix_barycenter_eq_sub_hessian_phiLambda hf hT hβ hlam ht]
    rw [hval] at hcomp
    exact hcomp
  have hint : IntervalIntegrable φ' volume 0 1 := by
    have hcont : Continuous φ' := by
      have heq : φ' = fun θ ↦ ⟪v, fderiv ℝ (barycenter f T β lam t) (x₁ + θ • v) v⟫_ℝ :=
        funext fun θ ↦ by
          dsimp only [φ']
          rw [← fderivMatrix_barycenter_eq_sub_hessian_phiLambda hf hT hβ hlam ht,
            dotProduct_mulVec_fderivMatrix]
      rw [heq]
      exact continuous_const.inner
        ((ha_cont_fd.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
          continuous_const)
    exact hcont.intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  dsimp only [φ, v] at hftc
  rw [one_smul, add_sub_cancel, zero_smul, add_zero, ← inner_sub_right, real_inner_comm] at hftc
  exact hftc.symm

/-- **Corollary 2.7(2) (Variance form of `\eqref{eq:OSL_variance}`).**
`⟪a_λ(t, x₂) - a_λ(t, x₁), x₂ - x₁⟫` equals the integral of the directional variance
`Var_{η_{λ,t,x(θ)}}((x₂ - x₁) · Y)` divided by `2β(T - t)`. -/
theorem inner_barycenter_sub_eq_variance_integral (hf : BasicAssumptions f) {T β lam t : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    ⟪barycenter f T β lam t x₂ - barycenter f T β lam t x₁, x₂ - x₁⟫_ℝ =
      (1 / (2 * β * (T - t))) *
        ∫ θ in (0 : ℝ)..1,
          ∫ y, ⟪x₂ - x₁, y - barycenter f T β lam t (x₁ + θ • (x₂ - x₁))⟫_ℝ ^ 2 *
            condTermDensity f T β lam t (x₁ + θ • (x₂ - x₁)) y := by
  rw [inner_barycenter_sub_eq_hessian_integral hf hT hβ hlam ht x₁ x₂]
  have hpw : ∀ θ : ℝ,
      (x₂ - x₁).ofLp ⬝ᵥ
          ((1 - (T - t) • hessianMatrix (phiLambda f T β lam t) (x₁ + θ • (x₂ - x₁))) *ᵥ
            (x₂ - x₁).ofLp) =
        (1 / (2 * β * (T - t))) *
          ∫ y, ⟪x₂ - x₁, y - barycenter f T β lam t (x₁ + θ • (x₂ - x₁))⟫_ℝ ^ 2 *
            condTermDensity f T β lam t (x₁ + θ • (x₂ - x₁)) y := fun θ ↦ by
    rw [← fderivMatrix_barycenter_eq_sub_hessian_phiLambda hf hT hβ hlam ht,
      fderivMatrix_barycenter_eq_smul_condTermCov hf hT hβ hlam ht,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      quadraticForm_condTermCov hf hT hβ hlam ht]
  simp_rw [hpw]
  rw [intervalIntegral.integral_const_mul]

/-- **Proposition 2.6(4) (Monotonicity of the barycenter map).**
`0 ≤ ⟪a_λ(t, x₂) - a_λ(t, x₁), x₂ - x₁⟫`. -/
theorem barycenter_monotone (hf : BasicAssumptions f) {T β lam t : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪barycenter f T β lam t x₂ - barycenter f T β lam t x₁, x₂ - x₁⟫_ℝ := by
  have hsub : 0 < T - t := sub_pos.2 ht
  rw [inner_barycenter_sub_eq_variance_integral hf hT hβ hlam ht x₁ x₂]
  have hnonneg : ∀ θ ∈ Icc (0 : ℝ) 1,
      0 ≤ ∫ y, ⟪x₂ - x₁, y - barycenter f T β lam t (x₁ + θ • (x₂ - x₁))⟫_ℝ ^ 2 *
        condTermDensity f T β lam t (x₁ + θ • (x₂ - x₁)) y := fun θ _ ↦
    integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (condTermDensity_pos hf hT hβ hlam ht _ y).le
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (μ := volume) zero_le_one hnonneg)

/-- **Corollary 2.7(3) (Trace form of the one-sided Lipschitz bound `\eqref{eq:OSLC}`).**
`0 ≤ ⟪a_λ(t, x₂) - a_λ(t, x₁), x₂ - x₁⟫ ≤ ‖x₂ - x₁‖² ∫_0^1 (d - (T - t) Δ Φ_λ(t, x(θ))) dθ`. -/
theorem inner_barycenter_sub_le_trace_integral (hf : BasicAssumptions f) {T β lam t : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪barycenter f T β lam t x₂ - barycenter f T β lam t x₁, x₂ - x₁⟫_ℝ ∧
      ⟪barycenter f T β lam t x₂ - barycenter f T β lam t x₁, x₂ - x₁⟫_ℝ ≤
        ‖x₂ - x₁‖ ^ 2 *
          ∫ θ in (0 : ℝ)..1,
            ((d : ℝ) - (T - t) * Δ (phiLambda f T β lam t) (x₁ + θ • (x₂ - x₁))) := by
  refine ⟨barycenter_monotone hf hT hβ hlam ht x₁ x₂, ?_⟩
  have hsub : 0 < T - t := sub_pos.2 ht
  set v : EuclideanSpace ℝ (Fin d) := x₂ - x₁
  have hvar_int : IntervalIntegrable (fun θ : ℝ ↦
      ∫ y, ⟪v, y - barycenter f T β lam t (x₁ + θ • v)⟫_ℝ ^ 2 *
        condTermDensity f T β lam t (x₁ + θ • v) y) volume 0 1 := by
    have heq : (fun θ : ℝ ↦
        ∫ y, ⟪v, y - barycenter f T β lam t (x₁ + θ • v)⟫_ℝ ^ 2 *
          condTermDensity f T β lam t (x₁ + θ • v) y) =
        fun θ : ℝ ↦ (2 * β * (T - t)) *
          (v.ofLp ⬝ᵥ ((1 - (T - t) • hessianMatrix (phiLambda f T β lam t) (x₁ + θ • v)) *ᵥ
            v.ofLp)) := funext fun θ ↦ by
      rw [← quadraticForm_condTermCov hf hT hβ hlam ht,
        ← fderivMatrix_barycenter_eq_sub_hessian_phiLambda hf hT hβ hlam ht,
        fderivMatrix_barycenter_eq_smul_condTermCov hf hT hβ hlam ht,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      field_simp [hβ.ne', hsub.ne']
    rw [heq]
    have ha_cont_fd : Continuous (fderiv ℝ (barycenter f T β lam t)) :=
      ((contDiff_barycenter hf hT hβ hlam ht).fderiv_right (m := 0) (by simp)).continuous
    have hcont : Continuous fun θ : ℝ ↦
        (2 * β * (T - t)) * ⟪v, fderiv ℝ (barycenter f T β lam t) (x₁ + θ • v) v⟫_ℝ :=
      continuous_const.mul (continuous_const.inner
        ((ha_cont_fd.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
          continuous_const))
    have heq2 : (fun θ : ℝ ↦ (2 * β * (T - t)) *
        (v.ofLp ⬝ᵥ ((1 - (T - t) • hessianMatrix (phiLambda f T β lam t) (x₁ + θ • v)) *ᵥ
          v.ofLp))) =
        fun θ : ℝ ↦ (2 * β * (T - t)) * ⟪v, fderiv ℝ (barycenter f T β lam t) (x₁ + θ • v) v⟫_ℝ :=
      funext fun θ ↦ by
        rw [← fderivMatrix_barycenter_eq_sub_hessian_phiLambda hf hT hβ hlam ht,
          dotProduct_mulVec_fderivMatrix]
    rw [heq2]
    exact hcont.intervalIntegrable 0 1
  have htr_int : IntervalIntegrable (fun θ : ℝ ↦
      ‖v‖ ^ 2 * ((2 * β * (T - t)) *
        ((d : ℝ) - (T - t) * Δ (phiLambda f T β lam t) (x₁ + θ • v)))) volume 0 1 := by
    have hphi2 : ContDiff ℝ 2 (phiLambda f T β lam t) :=
      (contDiff_phiLambda hf hT hβ hlam ht).of_le (by simp)
    have hlap_cont : Continuous (Δ (phiLambda f T β lam t)) :=
      hphi2.continuous_laplacian
    have hcont : Continuous fun θ : ℝ ↦
        ‖v‖ ^ 2 * ((2 * β * (T - t)) *
          ((d : ℝ) - (T - t) * Δ (phiLambda f T β lam t) (x₁ + θ • v))) :=
      continuous_const.mul (continuous_const.mul (continuous_const.sub (continuous_const.mul
        (hlap_cont.comp (continuous_const.add (continuous_id.smul continuous_const))))))
    exact hcont.intervalIntegrable 0 1
  have hpw : ∀ θ ∈ Icc (0 : ℝ) 1,
      (∫ y, ⟪v, y - barycenter f T β lam t (x₁ + θ • v)⟫_ℝ ^ 2 *
        condTermDensity f T β lam t (x₁ + θ • v) y) ≤
      ‖v‖ ^ 2 * ((2 * β * (T - t)) *
        ((d : ℝ) - (T - t) * Δ (phiLambda f T β lam t) (x₁ + θ • v))) := fun θ _ ↦ by
    set xθ := x₁ + θ • v
    set a := barycenter f T β lam t xθ
    have hint_lhs : Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
        ⟪v, y - a⟫_ℝ ^ 2 * condTermDensity f T β lam t xθ y := by
      have hcont : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
          ⟪v, y - a⟫_ℝ ^ 2 * condTermDensity f T β lam t xθ y :=
        ((continuous_const.inner (continuous_id.sub continuous_const)).pow 2).mul
          (continuous_condTermDensity hf T β lam t xθ)
      have hdom : Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
          ‖v‖ ^ 2 * (‖y‖ ^ 2 * condTermDensity f T β lam t xθ y +
            (2 * ‖a‖) * (‖y‖ ^ 1 * condTermDensity f T β lam t xθ y) +
            (‖a‖ ^ 2) * (‖y‖ ^ 0 * condTermDensity f T β lam t xθ y)) :=
        (((integrable_norm_pow_mul_condTermDensity hf hT hβ hlam ht xθ 2).add
          ((integrable_norm_pow_mul_condTermDensity hf hT hβ hlam ht xθ 1).const_mul (2 * ‖a‖))).add
          ((integrable_norm_pow_mul_condTermDensity hf hT hβ hlam ht xθ 0).const_mul (‖a‖ ^ 2))
          ).const_mul (‖v‖ ^ 2)
      refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
      rw [norm_mul, Real.norm_eq_abs, abs_sq,
        Real.norm_of_nonneg (condTermDensity_pos hf hT hβ hlam ht xθ y).le]
      have hcs : ⟪v, y - a⟫_ℝ ^ 2 ≤ (‖v‖ * (‖y‖ + ‖a‖)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_real_inner_le_norm v (y - a)).trans
            (mul_le_mul_of_nonneg_left (norm_sub_le y a) (norm_nonneg v))) 2
      have hsq : (‖v‖ * (‖y‖ + ‖a‖)) ^ 2 * condTermDensity f T β lam t xθ y =
          ‖v‖ ^ 2 * (‖y‖ ^ 2 * condTermDensity f T β lam t xθ y +
            (2 * ‖a‖) * (‖y‖ ^ 1 * condTermDensity f T β lam t xθ y) +
            (‖a‖ ^ 2) * (‖y‖ ^ 0 * condTermDensity f T β lam t xθ y)) := by ring
      exact (mul_le_mul_of_nonneg_right hcs (condTermDensity_pos hf hT hβ hlam ht xθ y).le).trans
        hsq.le
    have hint_rhs : Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
        ‖v‖ ^ 2 * (‖y - a‖ ^ 2 * condTermDensity f T β lam t xθ y) := by
      have hcont : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
          ‖y - a‖ ^ 2 * condTermDensity f T β lam t xθ y :=
        ((continuous_id.sub continuous_const).norm.pow 2).mul
          (continuous_condTermDensity hf T β lam t xθ)
      have hdom : Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
          ‖y‖ ^ 2 * condTermDensity f T β lam t xθ y +
            (2 * ‖a‖) * (‖y‖ ^ 1 * condTermDensity f T β lam t xθ y) +
            (‖a‖ ^ 2) * (‖y‖ ^ 0 * condTermDensity f T β lam t xθ y) :=
        ((integrable_norm_pow_mul_condTermDensity hf hT hβ hlam ht xθ 2).add
          ((integrable_norm_pow_mul_condTermDensity hf hT hβ hlam ht xθ 1).const_mul (2 * ‖a‖))).add
          ((integrable_norm_pow_mul_condTermDensity hf hT hβ hlam ht xθ 0).const_mul (‖a‖ ^ 2))
      refine (hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)).const_mul (‖v‖ ^ 2)
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg (condTermDensity_pos hf hT hβ hlam ht xθ y).le]
      have h1 : ‖y - a‖ ^ 2 ≤ (‖y‖ + ‖a‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le y a) 2
      have h2 : (‖y‖ + ‖a‖) ^ 2 * condTermDensity f T β lam t xθ y =
          ‖y‖ ^ 2 * condTermDensity f T β lam t xθ y +
            (2 * ‖a‖) * (‖y‖ ^ 1 * condTermDensity f T β lam t xθ y) +
            (‖a‖ ^ 2) * (‖y‖ ^ 0 * condTermDensity f T β lam t xθ y) := by ring
      exact (mul_le_mul_of_nonneg_right h1 (condTermDensity_pos hf hT hβ hlam ht xθ y).le).trans
        h2.le
    rw [← trace_condTermCov_eq_laplacian_phiLambda hf hT hβ hlam ht xθ,
      trace_condTermCov_eq_integral hf hT hβ hlam ht xθ, ← integral_const_mul]
    refine integral_mono hint_lhs hint_rhs fun y ↦ ?_
    have hcs : ⟪v, y - a⟫_ℝ ^ 2 ≤ ‖v‖ ^ 2 * ‖y - a‖ ^ 2 := by
      have h1 : |⟪v, y - a⟫_ℝ| ^ 2 ≤ (‖v‖ * ‖y - a‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v (y - a)) 2
      simpa only [sq_abs, mul_pow] using h1
    calc ⟪v, y - a⟫_ℝ ^ 2 * condTermDensity f T β lam t xθ y
        ≤ (‖v‖ ^ 2 * ‖y - a‖ ^ 2) * condTermDensity f T β lam t xθ y :=
          mul_le_mul_of_nonneg_right hcs (condTermDensity_pos hf hT hβ hlam ht xθ y).le
      _ = ‖v‖ ^ 2 * (‖y - a‖ ^ 2 * condTermDensity f T β lam t xθ y) := by ring
  rw [inner_barycenter_sub_eq_variance_integral hf hT hβ hlam ht x₁ x₂]
  have hint_mono := intervalIntegral.integral_mono_on zero_le_one hvar_int htr_int hpw
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_mono
  calc (1 / (2 * β * (T - t))) *
        ∫ θ in (0 : ℝ)..1,
          ∫ y, ⟪v, y - barycenter f T β lam t (x₁ + θ • v)⟫_ℝ ^ 2 *
            condTermDensity f T β lam t (x₁ + θ • v) y
      ≤ (1 / (2 * β * (T - t))) *
          (‖v‖ ^ 2 * ((2 * β * (T - t)) *
            ∫ θ in (0 : ℝ)..1,
              ((d : ℝ) - (T - t) * Δ (phiLambda f T β lam t) (x₁ + θ • v)))) :=
        mul_le_mul_of_nonneg_left hint_mono (by positivity)
    _ = ‖v‖ ^ 2 *
          ∫ θ in (0 : ℝ)..1,
            ((d : ℝ) - (T - t) * Δ (phiLambda f T β lam t) (x₁ + θ • v)) := by
        field_simp [hβ.ne', hsub.ne']

end FactorizedOSL

/-! ### 5. Hamilton–Jacobi Semiconcavity Barrier (`Remark \ref{terminal_semiconcavity_rem}`) -/

section Semiconcavity

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- **Remark 2.9(1) (Hessian representation in terms of terminal conditional covariance).**
`D_x^2 Φ_λ(t, x) = (T - t)⁻¹ I_d - (2β(T - t)²)⁻¹ Cov_{η_{λ,t,x}}(Y)`. -/
theorem hessianMatrix_phiLambda_eq_sub_condTermCov (hf : BasicAssumptions f) {T β lam t : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T)
    (x : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix (phiLambda f T β lam t) x =
      (1 / (T - t)) • (1 : Matrix (Fin d) (Fin d) ℝ) -
        (1 / (2 * β * (T - t) ^ 2)) • condTermCov f T β lam t x := by
  have hsub : 0 < T - t := sub_pos.2 ht
  have hmat := (fderivMatrix_barycenter_eq_sub_hessian_phiLambda hf hT hβ hlam ht x).symm.trans
    (fderivMatrix_barycenter_eq_smul_condTermCov hf hT hβ hlam ht x)
  have hsmul : (T - t) • hessianMatrix (phiLambda f T β lam t) x =
      (1 : Matrix (Fin d) (Fin d) ℝ) -
        (1 / (2 * β * (T - t))) • condTermCov f T β lam t x :=
    sub_eq_iff_eq_add.1 hmat |> fun h ↦ by
      rw [add_comm] at h
      exact eq_sub_of_add_eq h.symm
  calc hessianMatrix (phiLambda f T β lam t) x
      = (1 / (T - t)) • ((T - t) • hessianMatrix (phiLambda f T β lam t) x) := by
        rw [smul_smul, one_div_mul_cancel hsub.ne', one_smul]
    _ = (1 / (T - t)) • ((1 : Matrix (Fin d) (Fin d) ℝ) -
          (1 / (2 * β * (T - t))) • condTermCov f T β lam t x) := by rw [hsmul]
    _ = (1 / (T - t)) • (1 : Matrix (Fin d) (Fin d) ℝ) -
          (1 / (2 * β * (T - t) ^ 2)) • condTermCov f T β lam t x := by
        rw [smul_sub, smul_smul]
        congr 2
        field_simp [hβ.ne', hsub.ne']

/-- **Remark 2.9(2) (One-sided Hamilton–Jacobi semiconcavity barrier).**
`I_d - (T - t) D_x^2 Φ_λ(t, x) ≥ 0` and `vᵀ D_x^2 Φ_λ(t, x) v ≤ (T - t)⁻¹ ‖v‖²`. -/
theorem semiconcavity_barrier_phiLambda (hf : BasicAssumptions f) {T β lam t : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T)
    (x v : EuclideanSpace ℝ (Fin d)) :
    ((1 : Matrix (Fin d) (Fin d) ℝ) -
        (T - t) • hessianMatrix (phiLambda f T β lam t) x).PosSemidef ∧
      v.ofLp ⬝ᵥ (hessianMatrix (phiLambda f T β lam t) x *ᵥ v.ofLp) ≤ (1 / (T - t)) * ‖v‖ ^ 2 := by
  have hsub : 0 < T - t := sub_pos.2 ht
  refine ⟨?_, ?_⟩
  · rw [← fderivMatrix_barycenter_eq_sub_hessian_phiLambda hf hT hβ hlam ht x]
    exact posSemidef_fderivMatrix_barycenter hf hT hβ hlam ht x
  · rw [hessianMatrix_phiLambda_eq_sub_condTermCov hf hT hβ hlam ht x,
      Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.one_mulVec,
      quadraticForm_condTermCov hf hT hβ hlam ht x v]
    have hnorm : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
      have hin : ⟪v, v⟫_ℝ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]
        using hin
    rw [hnorm]
    have hvar_nonneg : 0 ≤
        ∫ y, ⟪v, y - barycenter f T β lam t x⟫_ℝ ^ 2 * condTermDensity f T β lam t x y :=
      integral_nonneg fun y ↦
        mul_nonneg (sq_nonneg _) (condTermDensity_pos hf hT hβ hlam ht x y).le
    have hterm_nonneg : 0 ≤ (1 / (2 * β * (T - t) ^ 2)) *
        ∫ y, ⟪v, y - barycenter f T β lam t x⟫_ℝ ^ 2 * condTermDensity f T β lam t x y :=
      mul_nonneg (by positivity) hvar_nonneg
    linarith

end Semiconcavity

end Papers.arxiv_2605_24485

end
