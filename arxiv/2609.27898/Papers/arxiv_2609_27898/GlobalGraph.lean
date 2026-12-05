module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhang Liu, "A Smooth Nonnegatively Curved
   Sphere Whose Zero-Curvature Point Locus Has Hausdorff Dimension 1/2", arXiv:2609.27898,
   https://arxiv.org/abs/2609.27898. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27898.LocalModel

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Insertion of the Local Model into a Round Sphere

This module formalizes the global graph construction on the unit ball $B^m \subset \mathbb{R}^m$
obtained by smoothly taking the regularized maximum of the local model $U$ and the lower unit
hemisphere $f_-$:

1. The lower and upper unit hemisphere functions $f_-(x) = -\sqrt{1 - |x|^2}$ and
   $f_+(x) = \sqrt{1 - |x|^2}$, their continuity on $\mathbb{R}^m$, smoothness on $B^m$, explicit
   first and second Fréchet derivatives, strict positive definiteness of $D^2 f_-$, convexity of
   $f_-$ on $B^m$ and $\overline{B}^m$, and concavity of $f_+$ on $\overline{B}^m$.
2. The global graph function $F(x) = M_\delta(U(x), f_-(x))$ with $\delta = 1/10$, its smoothness
   and convexity on $B^m$ (and convexity on $\overline{B}^m$), exact agreement $F = U$ near the
   singular locus $K$, positive definiteness of $D^2 F$ on $B^m \setminus K$, kernel and Hessian
   rank $m - 1$ on $K$, exact agreement $F = f_-$ on the outer collar $|x| \ge 24/25$ and height
   collar $F(x) > -7/25$, and strict inequality $F < f_+$ on $B^m$.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_27898

open ContinuousLinearMap Filter Set Topology
open scoped ContDiff InnerProductSpace Topology

/-! ### Part 1: Hemisphere Functions `f_-` and `f_+` -/

/-- Lower unit hemisphere graph function $f_-(x) = -\sqrt{1 - |x|^2}$. -/
def hemisphereLower (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  -Real.sqrt (1 - ‖x‖ ^ 2)

/-- Definitional unfolding of `hemisphereLower`. -/
theorem hemisphereLower_def (m : ℕ) :
    hemisphereLower m = fun x ↦ -Real.sqrt (1 - ‖x‖ ^ 2) := by rfl

/-- Pointwise evaluation of `hemisphereLower`. -/
@[simp]
theorem hemisphereLower_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    hemisphereLower m x = -Real.sqrt (1 - ‖x‖ ^ 2) := by rfl

/-- Upper unit hemisphere graph function $f_+(x) = \sqrt{1 - |x|^2}$. -/
def hemisphereUpper (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.sqrt (1 - ‖x‖ ^ 2)

/-- Definitional unfolding of `hemisphereUpper`. -/
theorem hemisphereUpper_def (m : ℕ) :
    hemisphereUpper m = fun x ↦ Real.sqrt (1 - ‖x‖ ^ 2) := by rfl

/-- Pointwise evaluation of `hemisphereUpper`. -/
@[simp]
theorem hemisphereUpper_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    hemisphereUpper m x = Real.sqrt (1 - ‖x‖ ^ 2) := by rfl

/-- `hemisphereLower` is the pointwise negation of `hemisphereUpper`. -/
theorem hemisphereLower_eq_neg_upper {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    hemisphereLower m x = -hemisphereUpper m x := by rfl

/-- `hemisphereLower` is everywhere nonpositive. -/
theorem hemisphereLower_nonpos {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    hemisphereLower m x ≤ 0 :=
  neg_nonpos.mpr (Real.sqrt_nonneg _)

/-- `hemisphereUpper` is everywhere nonnegative. -/
theorem hemisphereUpper_nonneg {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    0 ≤ hemisphereUpper m x :=
  Real.sqrt_nonneg _

private lemma one_sub_norm_sq_pos_of_mem_ball {m : ℕ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ Metric.ball 0 1) : 0 < 1 - ‖x‖ ^ 2 := by
  have hnorm : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  nlinarith [norm_nonneg x]

/-- `hemisphereUpper` is strictly positive on the open unit ball $B^m$. -/
theorem hemisphereUpper_pos_of_mem_ball {m : ℕ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ Metric.ball 0 1) : 0 < hemisphereUpper m x :=
  Real.sqrt_pos.mpr (one_sub_norm_sq_pos_of_mem_ball hx)

/-- `hemisphereLower` is strictly negative on the open unit ball $B^m$. -/
theorem hemisphereLower_neg_of_mem_ball {m : ℕ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ Metric.ball 0 1) : hemisphereLower m x < 0 :=
  neg_lt_zero.mpr (hemisphereUpper_pos_of_mem_ball hx)

/-- `hemisphereUpper` vanishes on the unit sphere $|x| = 1$. -/
theorem hemisphereUpper_eq_zero_of_norm_eq_one {m : ℕ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : ‖x‖ = 1) : hemisphereUpper m x = 0 := by
  rw [hemisphereUpper_apply, hx, one_pow, sub_self, Real.sqrt_zero]

/-- `hemisphereLower` vanishes on the unit sphere $|x| = 1$. -/
theorem hemisphereLower_eq_zero_of_norm_eq_one {m : ℕ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : ‖x‖ = 1) : hemisphereLower m x = 0 := by
  rw [hemisphereLower_eq_neg_upper, hemisphereUpper_eq_zero_of_norm_eq_one hx, neg_zero]

/-- `hemisphereUpper` is continuous on $\mathbb{R}^m$. -/
theorem continuous_hemisphereUpper (m : ℕ) : Continuous (hemisphereUpper m) := by
  have hfun : hemisphereUpper m = fun x ↦ Real.sqrt (1 - ‖x‖ ^ 2) := rfl
  rw [hfun]
  exact Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))

/-- `hemisphereLower` is continuous on $\mathbb{R}^m$. -/
theorem continuous_hemisphereLower (m : ℕ) : Continuous (hemisphereLower m) := by
  have hfun : hemisphereLower m = fun x ↦ -hemisphereUpper m x := rfl
  rw [hfun]
  exact (continuous_hemisphereUpper m).neg

private lemma contDiff_one_sub_norm_sq (m : ℕ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin m) ↦ 1 - ‖x‖ ^ 2) :=
  contDiff_const.sub (contDiff_norm_sq ℝ)

private lemma contDiffAt_hemisphereUpper_of_mem_ball {m : ℕ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ Metric.ball 0 1) : ContDiffAt ℝ ∞ (hemisphereUpper m) x := by
  have hpos := one_sub_norm_sq_pos_of_mem_ball hx
  have hfun : hemisphereUpper m = Real.sqrt ∘ fun z : EuclideanSpace ℝ (Fin m) ↦ 1 - ‖z‖ ^ 2 := rfl
  rw [hfun]
  exact (Real.contDiffAt_sqrt hpos.ne').comp x (contDiff_one_sub_norm_sq m).contDiffAt

private lemma contDiffAt_hemisphereLower_of_mem_ball {m : ℕ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ Metric.ball 0 1) : ContDiffAt ℝ ∞ (hemisphereLower m) x := by
  have hfun : hemisphereLower m = fun z ↦ -hemisphereUpper m z := rfl
  rw [hfun]
  exact (contDiffAt_hemisphereUpper_of_mem_ball hx).neg

/-- `hemisphereUpper` is $C^\infty$ on the open unit ball $B^m$. -/
theorem contDiffOn_hemisphereUpper (m : ℕ) :
    ContDiffOn ℝ ∞ (hemisphereUpper m) (Metric.ball 0 1) :=
  fun _ hx ↦ (contDiffAt_hemisphereUpper_of_mem_ball hx).contDiffWithinAt

/-- `hemisphereLower` is $C^\infty$ on the open unit ball $B^m$. -/
theorem contDiffOn_hemisphereLower (m : ℕ) :
    ContDiffOn ℝ ∞ (hemisphereLower m) (Metric.ball 0 1) :=
  fun _ hx ↦ (contDiffAt_hemisphereLower_of_mem_ball hx).contDiffWithinAt

private lemma hasFDerivAt_one_sub_norm_sq {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ 1 - ‖z‖ ^ 2)
      ((-2 : ℝ) • innerSL ℝ x) x := by
  have hnorm : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ ‖z‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    have hfun : (fun z : EuclideanSpace ℝ (Fin m) ↦ ‖z‖ ^ 2) = fun z ↦ inner ℝ z z :=
      funext fun z ↦ (real_inner_self_eq_norm_sq z).symm
    rw [hfun]
    have h := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    have hlin : fderivInnerCLM ℝ (x, x) ∘L
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) =
        (2 : ℝ) • innerSL ℝ x := by
      ext v
      simp only [smul_apply, comp_apply, ContinuousLinearMap.prod_apply,
        fderivInnerCLM_apply, innerSL_apply_apply, coe_id', id_eq, smul_eq_mul]
      rw [real_inner_comm x v]
      ring
    rwa [← hlin]
  have hsub := hnorm.const_sub (1 : ℝ)
  have hlin2 : -((2 : ℝ) • innerSL ℝ x) = (-2 : ℝ) • innerSL ℝ x := by
    ext v
    simp only [smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  rwa [← hlin2]

private lemma hasFDerivAt_hemisphereLower {m : ℕ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ Metric.ball 0 1) :
    HasFDerivAt (hemisphereLower m) ((Real.sqrt (1 - ‖x‖ ^ 2))⁻¹ • innerSL ℝ x) x := by
  have hpos := one_sub_norm_sq_pos_of_mem_ball hx
  have hsqrt_pos : 0 < Real.sqrt (1 - ‖x‖ ^ 2) := Real.sqrt_pos.mpr hpos
  have hcomp := ((Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt x
    (hasFDerivAt_one_sub_norm_sq x)).neg
  change HasFDerivAt (hemisphereLower m) _ x at hcomp
  convert hcomp using 1
  ext v
  simp only [smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul]
  field_simp [hsqrt_pos.ne']

/-- First Fréchet derivative of `hemisphereLower` on the open unit ball $B^m$. -/
theorem fderiv_hemisphereLower_apply {m : ℕ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ Metric.ball 0 1) (v : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (hemisphereLower m) x v = inner ℝ x v / Real.sqrt (1 - ‖x‖ ^ 2) := by
  rw [(hasFDerivAt_hemisphereLower hx).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

/-- Algebraic identity $(1 - |x|^2)^{3/2} = (1 - |x|^2)\sqrt{1 - |x|^2}$ on $B^m$. -/
theorem one_sub_norm_sq_rpow_three_halves {m : ℕ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ Metric.ball 0 1) :
    (1 - ‖x‖ ^ 2) ^ (3 / 2 : ℝ) = (1 - ‖x‖ ^ 2) * Real.sqrt (1 - ‖x‖ ^ 2) := by
  have hpos := one_sub_norm_sq_pos_of_mem_ball hx
  have h32 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
  rw [h32, Real.rpow_add hpos, Real.rpow_one, Real.sqrt_eq_rpow]

private lemma hasFDerivAt_inv_sqrt_one_sub_norm_sq {m : ℕ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ Metric.ball 0 1) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹)
      (((1 - ‖x‖ ^ 2) ^ (3 / 2 : ℝ))⁻¹ • innerSL ℝ x) x := by
  have hpos := one_sub_norm_sq_pos_of_mem_ball hx
  have hsqrt_pos : 0 < Real.sqrt (1 - ‖x‖ ^ 2) := Real.sqrt_pos.mpr hpos
  have hd_inv_sqrt : HasDerivAt (fun s : ℝ ↦ (Real.sqrt s)⁻¹)
      (-(1 / (2 * Real.sqrt (1 - ‖x‖ ^ 2))) / (Real.sqrt (1 - ‖x‖ ^ 2)) ^ 2)
      (1 - ‖x‖ ^ 2) :=
    (Real.hasDerivAt_sqrt hpos.ne').inv hsqrt_pos.ne'
  have hcomp := hd_inv_sqrt.comp_hasFDerivAt x (hasFDerivAt_one_sub_norm_sq x)
  change HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹) _ x at hcomp
  convert hcomp using 1
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [one_sub_norm_sq_rpow_three_halves hx, Real.sq_sqrt hpos.le]
  field_simp [hsqrt_pos.ne', hpos.ne']

/-- Second Fréchet derivative (Hessian) of `hemisphereLower` on the open unit ball $B^m$, matching
$D^2 f_-(x) = (1 - |x|^2)^{-1/2} I_m + (1 - |x|^2)^{-3/2} x \otimes x$. -/
theorem fderiv_fderiv_hemisphereLower_apply {m : ℕ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ Metric.ball 0 1) (v w : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fderiv ℝ (hemisphereLower m)) x v w =
      inner ℝ v w / Real.sqrt (1 - ‖x‖ ^ 2) +
        inner ℝ x v * inner ℝ x w / (1 - ‖x‖ ^ 2) ^ (3 / 2 : ℝ) := by
  have heq : fderiv ℝ (hemisphereLower m) =ᶠ[𝓝 x]
      fun z ↦ (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ • innerSL ℝ z := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
    exact (hasFDerivAt_hemisphereLower hz).fderiv
  have hprod := (hasFDerivAt_inv_sqrt_one_sub_norm_sq hx).smul (innerSL ℝ).hasFDerivAt
  rw [(hprod.congr_of_eventuallyEq heq).fderiv]
  simp only [add_apply, smulRight_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  change (Real.sqrt (1 - ‖x‖ ^ 2))⁻¹ * inner ℝ v w +
      ((1 - ‖x‖ ^ 2) ^ (3 / 2 : ℝ))⁻¹ * inner ℝ x v * inner ℝ x w = _
  ring

/-- Equivalent form of `fderiv_fderiv_hemisphereLower_apply` with denominator
$(1 - |x|^2)\sqrt{1 - |x|^2}$. -/
theorem fderiv_fderiv_hemisphereLower_apply_mul_sqrt {m : ℕ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ Metric.ball 0 1) (v w : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fderiv ℝ (hemisphereLower m)) x v w =
      inner ℝ v w / Real.sqrt (1 - ‖x‖ ^ 2) +
        inner ℝ x v * inner ℝ x w / ((1 - ‖x‖ ^ 2) * Real.sqrt (1 - ‖x‖ ^ 2)) := by
  rw [fderiv_fderiv_hemisphereLower_apply hx, one_sub_norm_sq_rpow_three_halves hx]

/-- On the open unit ball $B^m$, the Hessian of `hemisphereLower` is strictly positive definite. -/
theorem hessian_hemisphereLower_posDef {m : ℕ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ Metric.ball 0 1) {v : EuclideanSpace ℝ (Fin m)} (hv : v ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ (hemisphereLower m)) x v v := by
  rw [fderiv_fderiv_hemisphereLower_apply hx]
  have hpos := one_sub_norm_sq_pos_of_mem_ball hx
  have hsqrt_pos : 0 < Real.sqrt (1 - ‖x‖ ^ 2) := Real.sqrt_pos.mpr hpos
  have hrpow_pos : 0 < (1 - ‖x‖ ^ 2) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hpos _
  have h1 : 0 < inner ℝ v v / Real.sqrt (1 - ‖x‖ ^ 2) := by
    rw [real_inner_self_eq_norm_sq]
    exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hv)) hsqrt_pos
  have h2 : 0 ≤ inner ℝ x v * inner ℝ x v / (1 - ‖x‖ ^ 2) ^ (3 / 2 : ℝ) :=
    div_nonneg (mul_self_nonneg _) hrpow_pos.le
  linarith

/-- On the open unit ball $B^m$, the Hessian of `hemisphereLower` is positive semidefinite. -/
theorem hessian_hemisphereLower_posSemidef {m : ℕ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ Metric.ball 0 1) (v : EuclideanSpace ℝ (Fin m)) :
    0 ≤ fderiv ℝ (fderiv ℝ (hemisphereLower m)) x v v := by
  by_cases hv : v = 0
  · subst hv
    simp
  · exact (hessian_hemisphereLower_posDef hx hv).le

/-- `hemisphereLower` is convex on the open unit ball $B^m$. -/
theorem convexOn_hemisphereLower_ball (m : ℕ) :
    ConvexOn ℝ (Metric.ball 0 1) (hemisphereLower m) :=
  convexOn_of_hessian_nonneg Metric.isOpen_ball (convex_ball 0 1)
    ((contDiffOn_hemisphereLower m).of_le (by norm_num))
    fun _ hx v ↦ hessian_hemisphereLower_posSemidef hx v

private lemma convexOn_closedBall_of_ball {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hball : ConvexOn ℝ (Metric.ball 0 1) f)
    (hcont : ContinuousOn f (Metric.closedBall 0 1)) :
    ConvexOn ℝ (Metric.closedBall 0 1) f := by
  refine ⟨convex_closedBall 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hseq_mem : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1,
      ∀ n : ℕ, ((n : ℝ) / ((n : ℝ) + 1)) • z ∈ Metric.ball 0 1 := by
    intro z hz n
    have hz_le : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hcoef_nonneg : 0 ≤ (n : ℝ) / ((n : ℝ) + 1) := by positivity
    have hcoef_lt : (n : ℝ) / ((n : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hcoef_nonneg]
    calc
      (n : ℝ) / ((n : ℝ) + 1) * ‖z‖ ≤ (n : ℝ) / ((n : ℝ) + 1) * 1 :=
        mul_le_mul_of_nonneg_left hz_le hcoef_nonneg
      _ < 1 := by linarith
  have hlim_coef : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
    have hfun : (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) = fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1) := by
      ext n
      have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hpos]
      ring
    rw [hfun]
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim_x : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) • x) atTop (𝓝 x) := by
    simpa [one_smul] using hlim_coef.smul_const x
  have hlim_y : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) • y) atTop (𝓝 y) := by
    simpa [one_smul] using hlim_coef.smul_const y
  have hcomb_mem : a • x + b • y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 :=
    (convex_closedBall 0 1) hx hy ha hb hab
  have hlim_comb : Tendsto (fun n : ℕ ↦
      a • (((n : ℝ) / ((n : ℝ) + 1)) • x) + b • (((n : ℝ) / ((n : ℝ) + 1)) • y))
      atTop (𝓝 (a • x + b • y)) :=
    (hlim_x.const_smul a).add (hlim_y.const_smul b)
  have hlim_comb_within : Tendsto (fun n : ℕ ↦
      a • (((n : ℝ) / ((n : ℝ) + 1)) • x) + b • (((n : ℝ) / ((n : ℝ) + 1)) • y))
      atTop (𝓝[Metric.closedBall 0 1] (a • x + b • y)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_comb
      (Filter.Eventually.of_forall fun n ↦
        (convex_closedBall 0 1) (Metric.ball_subset_closedBall (hseq_mem x hx n))
          (Metric.ball_subset_closedBall (hseq_mem y hy n)) ha hb hab)
  have hlim_x_within : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) • x)
      atTop (𝓝[Metric.closedBall 0 1] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_x
      (Filter.Eventually.of_forall fun n ↦ Metric.ball_subset_closedBall (hseq_mem x hx n))
  have hlim_y_within : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) • y)
      atTop (𝓝[Metric.closedBall 0 1] y) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_y
      (Filter.Eventually.of_forall fun n ↦ Metric.ball_subset_closedBall (hseq_mem y hy n))
  have hflhs : Tendsto (fun n : ℕ ↦
      f (a • (((n : ℝ) / ((n : ℝ) + 1)) • x) + b • (((n : ℝ) / ((n : ℝ) + 1)) • y)))
      atTop (𝓝 (f (a • x + b • y))) :=
    (hcont _ hcomb_mem).tendsto.comp hlim_comb_within
  have hfrhs : Tendsto (fun n : ℕ ↦
      a • f (((n : ℝ) / ((n : ℝ) + 1)) • x) + b • f (((n : ℝ) / ((n : ℝ) + 1)) • y))
      atTop (𝓝 (a • f x + b • f y)) :=
    (((hcont _ hx).tendsto.comp hlim_x_within).const_smul a).add
      (((hcont _ hy).tendsto.comp hlim_y_within).const_smul b)
  exact le_of_tendsto_of_tendsto hflhs hfrhs
    (Filter.Eventually.of_forall fun n ↦
      hball.2 (hseq_mem x hx n) (hseq_mem y hy n) ha hb hab)

/-- `hemisphereLower` is convex on the closed unit ball $\overline{B}^m$. -/
theorem convexOn_hemisphereLower_closedBall (m : ℕ) :
    ConvexOn ℝ (Metric.closedBall 0 1) (hemisphereLower m) :=
  convexOn_closedBall_of_ball (convexOn_hemisphereLower_ball m)
    (continuous_hemisphereLower m).continuousOn

/-- `hemisphereUpper` is concave on the closed unit ball $\overline{B}^m$. -/
theorem concaveOn_hemisphereUpper_closedBall (m : ℕ) :
    ConcaveOn ℝ (Metric.closedBall 0 1) (hemisphereUpper m) := by
  have hfun : hemisphereUpper m = fun x ↦ -hemisphereLower m x :=
    funext fun _ ↦ by simp
  rw [hfun]
  exact (convexOn_hemisphereLower_closedBall m).neg

/-! ### Part 2: Global Graph Function `F` and Its Properties -/

/-- Regularization parameter $\delta = 1/10$ for the global graph function. -/
def globalDelta : ℝ := 1 / 10

/-- Definitional unfolding of `globalDelta`. -/
theorem globalDelta_def : globalDelta = 1 / 10 := by rfl

/-- `globalDelta` is strictly positive. -/
theorem globalDelta_pos : 0 < globalDelta := by
  rw [globalDelta_def]
  norm_num

/-- Global graph function $F(x) = M_\delta(U(x), f_-(x))$ on $\mathbb{R}^m$. -/
def globalF {m : ℕ} (hm : 1 ≤ m) (q : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  regMax globalDelta (localU hm q x, hemisphereLower m x)

/-- Definitional unfolding of `globalF`. -/
theorem globalF_def {m : ℕ} (hm : 1 ≤ m) (q : ℝ → ℝ) :
    globalF hm q = fun x ↦ regMax globalDelta (localU hm q x, hemisphereLower m x) := by rfl

/-- Pointwise evaluation of `globalF`. -/
@[simp]
theorem globalF_apply {m : ℕ} (hm : 1 ≤ m) (q : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    globalF hm q x = regMax globalDelta (localU hm q x, hemisphereLower m x) := by rfl

/-- `globalF hm q` is $C^\infty$ on the open unit ball $B^m$. -/
theorem contDiffOn_globalF {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ} (hq_smooth : ContDiff ℝ ∞ q) :
    ContDiffOn ℝ ∞ (globalF hm q) (Metric.ball 0 1) := by
  rw [globalF_def]
  exact (contDiff_regMax globalDelta_pos).comp_contDiffOn
    ((contDiff_localU hm hq_smooth).contDiffOn.prodMk (contDiffOn_hemisphereLower m))

/-- `globalF hm q` is continuous on $\mathbb{R}^m$. -/
theorem continuous_globalF {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ} (hq_smooth : ContDiff ℝ ∞ q) :
    Continuous (globalF hm q) := by
  rw [globalF_def]
  exact (contDiff_regMax globalDelta_pos).continuous.comp
    ((contDiff_localU hm hq_smooth).continuous.prodMk (continuous_hemisphereLower m))

/-- `globalF hm q` is convex on the open unit ball $B^m$. -/
theorem convexOn_globalF_ball {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ} (hq_smooth : ContDiff ℝ ∞ q)
    (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    ConvexOn ℝ (Metric.ball 0 1) (globalF hm q) := by
  rw [globalF_def]
  exact convexOn_regMax_comp globalDelta_pos
    (convexOn_localU hm hq_smooth hq_bounds) (convexOn_hemisphereLower_ball m)

/-- `localU hm q` is convex on the closed unit ball $\overline{B}^m$. -/
theorem convexOn_localU_closedBall {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ} (hq_smooth : ContDiff ℝ ∞ q)
    (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    ConvexOn ℝ (Metric.closedBall 0 1) (localU hm q) :=
  convexOn_closedBall_of_ball (convexOn_localU hm hq_smooth hq_bounds)
    (contDiff_localU hm hq_smooth).continuous.continuousOn

/-- `globalF hm q` is convex on the closed unit ball $\overline{B}^m$. -/
theorem convexOn_globalF_closedBall {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ} (hq_smooth : ContDiff ℝ ∞ q)
    (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    ConvexOn ℝ (Metric.closedBall 0 1) (globalF hm q) := by
  rw [globalF_def]
  exact convexOn_regMax_comp globalDelta_pos
    (convexOn_localU_closedBall hm hq_smooth hq_bounds) (convexOn_hemisphereLower_closedBall m)

/-- Gap estimate $U(x) - f_-(x) > 49/100$ whenever $|x| \le 1/16$. -/
theorem globalGap_gt_of_norm_le {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ} (hq_smooth : ContDiff ℝ ∞ q)
    (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) {x : EuclideanSpace ℝ (Fin m)}
    (hx : ‖x‖ ≤ 1 / 16) :
    49 / 100 < localU hm q x - hemisphereLower m x := by
  have hx_closed : x ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  have hU0 := (localU₀_bounds hm hq_smooth hq_bounds hx_closed).1
  have hsq : ‖x‖ ^ 2 ≤ 1 / 256 := by
    nlinarith [norm_nonneg x]
  have hsqrt_gt : (99 / 100 : ℝ) < Real.sqrt (1 - ‖x‖ ^ 2) := by
    have hlt : (99 / 100 : ℝ) ^ 2 < 1 - ‖x‖ ^ 2 := by linarith
    exact (Real.lt_sqrt (by norm_num)).mpr hlt
  rw [localU_eq, hemisphereLower_apply]
  linarith

/-- Pointwise agreement `globalF = localU` whenever $|x| \le 1/16$. -/
theorem globalF_eq_localU_of_norm_le {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    {x : EuclideanSpace ℝ (Fin m)} (hx : ‖x‖ ≤ 1 / 16) :
    globalF hm q x = localU hm q x := by
  have hgap := globalGap_gt_of_norm_le hm hq_smooth hq_bounds hx
  have hδ : globalDelta ≤ |localU hm q x - hemisphereLower m x| := by
    rw [globalDelta_def, abs_of_pos (by linarith)]
    linarith
  rw [globalF_apply, regMax_eq_max_of_le_abs_sub globalDelta_pos hδ]
  exact max_eq_left (by linarith)

/-- `globalF` agrees with `localU` on a neighborhood of any point with $|x| \le 1/16$. -/
theorem globalF_eventuallyEq_localU_of_norm_le {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    {x : EuclideanSpace ℝ (Fin m)} (hx : ‖x‖ ≤ 1 / 16) :
    globalF hm q =ᶠ[𝓝 x] localU hm q := by
  have hgap := globalGap_gt_of_norm_le hm hq_smooth hq_bounds hx
  have hcont : Continuous fun z ↦ localU hm q z - hemisphereLower m z :=
    (contDiff_localU hm hq_smooth).continuous.sub (continuous_hemisphereLower m)
  have hev : ∀ᶠ z in 𝓝 x, globalDelta < localU hm q z - hemisphereLower m z := by
    have hlt : globalDelta < localU hm q x - hemisphereLower m x := by
      rw [globalDelta_def]
      linarith
    exact (isOpen_lt continuous_const hcont).mem_nhds hlt
  filter_upwards [hev] with z hz
  have habs : globalDelta ≤ |localU hm q z - hemisphereLower m z| := by
    rw [abs_of_pos (globalDelta_pos.trans hz)]
    exact hz.le
  rw [globalF_apply, regMax_eq_max_of_le_abs_sub globalDelta_pos habs]
  exact max_eq_left (sub_nonneg.mp (globalDelta_pos.trans hz).le)

/-- When $E \subseteq [-1/16, 1/16]$, `globalF` agrees with `localU` on a neighborhood of every
point of `singularLocus hm E`. -/
theorem globalF_eventuallyEq_localU_of_mem_singularLocus {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    {E : Set ℝ} (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (hE_sub : E ⊆ Set.Icc (-1 / 16 : ℝ) (1 / 16)) {x : EuclideanSpace ℝ (Fin m)}
    (hxK : x ∈ singularLocus hm E) :
    globalF hm q =ᶠ[𝓝 x] localU hm q := by
  obtain ⟨t, htE, rfl⟩ := (mem_singularLocus_iff_exists hm).mp hxK
  have htIcc := hE_sub htE
  have hnorm : ‖t • axisVec hm‖ ≤ 1 / 16 := by
    rw [norm_smul, norm_axisVec, mul_one, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [htIcc.1], htIcc.2⟩
  exact globalF_eventuallyEq_localU_of_norm_le hm hq_smooth hq_bounds hnorm

/-- Along the axis segment $|t| \le 1/16$, `globalF` evaluates to `localU1D q t - 1 / 2`. -/
theorem globalF_smul_axisVec {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    {t : ℝ} (ht : |t| ≤ 1 / 16) :
    globalF hm q (t • axisVec hm) = localU1D q t - 1 / 2 := by
  have hnorm : ‖t • axisVec hm‖ ≤ 1 / 16 := by
    rw [norm_smul, norm_axisVec, mul_one, Real.norm_eq_abs]
    exact ht
  rw [globalF_eq_localU_of_norm_le hm hq_smooth hq_bounds hnorm, localU_smul_axisVec]

/-- On the open unit ball $B^m$, the Hessian of `globalF hm q` is everywhere positive semidefinite.
-/
theorem hessian_globalF_posSemidef {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ Metric.ball 0 1) (v : EuclideanSpace ℝ (Fin m)) :
    0 ≤ fderiv ℝ (fderiv ℝ (globalF hm q)) x v v := by
  have hA : ContDiffAt ℝ 2 (localU hm q) x :=
    ((contDiff_localU hm hq_smooth).contDiffAt).of_le (by norm_num)
  have hB : ContDiffAt ℝ 2 (hemisphereLower m) x :=
    (contDiffAt_hemisphereLower_of_mem_ball hx).of_le (by norm_num)
  rw [globalF_def, fderiv_fderiv_regMax_comp globalDelta_pos hA hB v v,
    deriv_deriv_regAbs globalDelta_pos]
  set d := localU hm q x - hemisphereLower m x
  have hderiv_le : |deriv (regAbs globalDelta) d| ≤ 1 :=
    abs_deriv_regAbs_le_one globalDelta_pos d
  have hw1 : 0 ≤ (1 + deriv (regAbs globalDelta) d) / 2 := by
    linarith [(abs_le.mp hderiv_le).1]
  have hw2 : 0 ≤ (1 - deriv (regAbs globalDelta) d) / 2 := by
    linarith [(abs_le.mp hderiv_le).2]
  have h1 : 0 ≤ ((1 + deriv (regAbs globalDelta) d) / 2) *
      fderiv ℝ (fderiv ℝ (localU hm q)) x v v :=
    mul_nonneg hw1 (hessian_localU_posSemidef hm hq_smooth hq_bounds hx v)
  have h2 : 0 ≤ ((1 - deriv (regAbs globalDelta) d) / 2) *
      fderiv ℝ (fderiv ℝ (hemisphereLower m)) x v v :=
    mul_nonneg hw2 (hessian_hemisphereLower_posSemidef hx v)
  have h3 : 0 ≤ (1 / 2) * (2 * mollifier globalDelta d) *
      (fderiv ℝ (localU hm q) x v - fderiv ℝ (hemisphereLower m) x v) *
      (fderiv ℝ (localU hm q) x v - fderiv ℝ (hemisphereLower m) x v) := by
    have hsq : 0 ≤ (fderiv ℝ (localU hm q) x v - fderiv ℝ (hemisphereLower m) x v) *
        (fderiv ℝ (localU hm q) x v - fderiv ℝ (hemisphereLower m) x v) :=
      mul_self_nonneg _
    have hm_nonneg : 0 ≤ (1 / 2 : ℝ) * (2 * mollifier globalDelta d) := by
      linarith [mollifier_nonneg globalDelta d]
    exact mul_nonneg hm_nonneg hsq |> fun h ↦ by
      simpa [mul_assoc] using h
  linarith

/-- Away from `singularLocus hm E`, the Hessian of `globalF hm q` on $B^m$ is strictly positive
definite. -/
theorem hessian_globalF_posDef_of_notMem_singularLocus {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    {E : Set ℝ} (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (hq_zero : q ⁻¹' {0} = E) {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ Metric.ball 0 1)
    (hxK : x ∉ singularLocus hm E) {v : EuclideanSpace ℝ (Fin m)} (hv : v ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ (globalF hm q)) x v v := by
  have hA : ContDiffAt ℝ 2 (localU hm q) x :=
    ((contDiff_localU hm hq_smooth).contDiffAt).of_le (by norm_num)
  have hB : ContDiffAt ℝ 2 (hemisphereLower m) x :=
    (contDiffAt_hemisphereLower_of_mem_ball hx).of_le (by norm_num)
  set d := localU hm q x - hemisphereLower m x
  by_cases hlt : |d| < globalDelta
  · rw [globalF_def]
    exact hessian_regMax_comp_posDef hA hB
      (hessian_localU_posSemidef hm hq_smooth hq_bounds hx)
      (hessian_hemisphereLower_posSemidef hx) hlt
      (Or.inr fun w hw ↦ hessian_hemisphereLower_posDef hx hw) v hv
  · push Not at hlt
    rw [globalF_def, fderiv_fderiv_regMax_comp globalDelta_pos hA hB v v,
      deriv_deriv_regAbs globalDelta_pos, mollifier_eq_zero_of_le_abs globalDelta_pos hlt]
    rcases le_abs.mp hlt with hd_ge | hd_le
    · rw [deriv_regAbs_eq_one_of_le globalDelta_pos hd_ge]
      have hpos := hessian_localU_posDef_of_notMem_singularLocus hm hq_smooth hq_bounds hq_zero
        hx hxK v hv
      linarith
    · have hd_le' : d ≤ -globalDelta := by linarith
      rw [deriv_regAbs_eq_neg_one_of_le globalDelta_pos hd_le']
      have hpos := hessian_hemisphereLower_posDef hx hv
      linarith

/-- At every point of `singularLocus hm E`, the second Fréchet derivative of `globalF hm q` equals
that of `localU hm q`. -/
theorem fderiv_fderiv_globalF_eq_localU_of_mem_singularLocus {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    {E : Set ℝ} (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (hE_sub : E ⊆ Set.Icc (-1 / 16 : ℝ) (1 / 16)) {x : EuclideanSpace ℝ (Fin m)}
    (hxK : x ∈ singularLocus hm E) :
    fderiv ℝ (fderiv ℝ (globalF hm q)) x = fderiv ℝ (fderiv ℝ (localU hm q)) x := by
  have heq := globalF_eventuallyEq_localU_of_mem_singularLocus hm hq_smooth hq_bounds hE_sub hxK
  have heq1 : fderiv ℝ (globalF hm q) =ᶠ[𝓝 x] fderiv ℝ (localU hm q) := heq.fderiv
  exact heq1.fderiv_eq

/-- At a point of `singularLocus hm E`, the Hessian of `globalF hm q` vanishes on `axisVec hm`. -/
theorem hessian_globalF_axisVec_eq_zero {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ} {E : Set ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (hq_zero : q ⁻¹' {0} = E) (hE_sub : E ⊆ Set.Icc (-1 / 16 : ℝ) (1 / 16))
    {x : EuclideanSpace ℝ (Fin m)} (hxK : x ∈ singularLocus hm E)
    (w : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fderiv ℝ (globalF hm q)) x (axisVec hm) w = 0 := by
  rw [fderiv_fderiv_globalF_eq_localU_of_mem_singularLocus hm hq_smooth hq_bounds hE_sub hxK]
  exact hessian_localU_axisVec_eq_zero hm hq_smooth hq_zero hxK w

/-- At a point of `singularLocus hm E`, the kernel of the Hessian of `globalF hm q` is the line
spanned by `axisVec hm`. -/
theorem ker_hessian_globalF_on_singularLocus {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ} {E : Set ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (hq_zero : q ⁻¹' {0} = E) (hE_sub : E ⊆ Set.Icc (-1 / 16 : ℝ) (1 / 16))
    {x : EuclideanSpace ℝ (Fin m)} (hxK : x ∈ singularLocus hm E) :
    LinearMap.ker (fderiv ℝ (fderiv ℝ (globalF hm q)) x).toLinearMap = ℝ ∙ axisVec hm := by
  rw [fderiv_fderiv_globalF_eq_localU_of_mem_singularLocus hm hq_smooth hq_bounds hE_sub hxK]
  exact ker_hessian_localU_on_singularLocus hm hq_smooth hq_zero hxK

/-- At a point of `singularLocus hm E`, the range of the Hessian linear map of `globalF hm q` has
dimension $m - 1$. -/
theorem finrank_range_hessian_globalF_on_singularLocus {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    {E : Set ℝ} (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (hq_zero : q ⁻¹' {0} = E) (hE_sub : E ⊆ Set.Icc (-1 / 16 : ℝ) (1 / 16))
    {x : EuclideanSpace ℝ (Fin m)} (hxK : x ∈ singularLocus hm E) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (fderiv ℝ (globalF hm q)) x).toLinearMap) =
      m - 1 := by
  rw [fderiv_fderiv_globalF_eq_localU_of_mem_singularLocus hm hq_smooth hq_bounds hE_sub hxK]
  exact finrank_range_hessian_localU_on_singularLocus hm hq_smooth hq_zero hxK

/-- At a point of `singularLocus hm E`, the Hessian matrix of `globalF hm q` has rank $m - 1$. -/
theorem rank_hessianMatrix_globalF_on_singularLocus {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    {E : Set ℝ} (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (hq_zero : q ⁻¹' {0} = E) (hE_sub : E ⊆ Set.Icc (-1 / 16 : ℝ) (1 / 16))
    {x : EuclideanSpace ℝ (Fin m)} (hxK : x ∈ singularLocus hm E) :
    (hessianMatrix (globalF hm q) x).rank = m - 1 := by
  have hmat : hessianMatrix (globalF hm q) x = hessianMatrix (localU hm q) x := by
    ext i j
    simp only [hessianMatrix_apply,
      fderiv_fderiv_globalF_eq_localU_of_mem_singularLocus hm hq_smooth hq_bounds hE_sub hxK]
  rw [hmat]
  exact rank_hessianMatrix_localU_on_singularLocus hm hq_smooth hq_zero hxK

/-- On the outer collar $24/25 \le |x| \le 1$, `globalF hm q` equals `hemisphereLower m`. -/
theorem globalF_eq_hemisphereLower_of_ge {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ Metric.closedBall 0 1) (hge : 24 / 25 ≤ ‖x‖) :
    globalF hm q x = hemisphereLower m x := by
  have hU0_le : localU₀ hm q x ≤ 3 * localEps :=
    (localU₀_bounds hm hq_smooth hq_bounds hx).2
  have hsq : (24 / 25 : ℝ) ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith
  have hsqrt_le : Real.sqrt (1 - ‖x‖ ^ 2) ≤ 7 / 25 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith⟩
  have hdiff_le : localU hm q x - hemisphereLower m x ≤ -19 / 100 := by
    rw [localU_eq, hemisphereLower_apply, localEps_def] at *
    linarith
  have habs : globalDelta ≤ |localU hm q x - hemisphereLower m x| := by
    rw [globalDelta_def, abs_of_neg (by linarith)]
    linarith
  rw [globalF_apply, regMax_eq_max_of_le_abs_sub globalDelta_pos habs]
  exact max_eq_right (by linarith)

/-- On the unit sphere $|x| = 1$, `globalF hm q` vanishes. -/
theorem globalF_eq_zero_of_norm_eq_one {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    {x : EuclideanSpace ℝ (Fin m)} (hx : ‖x‖ = 1) :
    globalF hm q x = 0 := by
  have hclosed : x ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, hx]
  have hge : (24 / 25 : ℝ) ≤ ‖x‖ := by linarith
  rw [globalF_eq_hemisphereLower_of_ge hm hq_smooth hq_bounds hclosed hge,
    hemisphereLower_eq_zero_of_norm_eq_one hx]

/-- On the open unit ball $B^m$, `globalF hm q` lies strictly below `hemisphereUpper m`. -/
theorem globalF_lt_hemisphereUpper {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ Metric.ball 0 1) :
    globalF hm q x < hemisphereUpper m x := by
  have hclosed : x ∈ Metric.closedBall 0 1 := Metric.ball_subset_closedBall hx
  by_cases hle : ‖x‖ ≤ 24 / 25
  · have hsq : ‖x‖ ^ 2 ≤ (24 / 25 : ℝ) ^ 2 := by nlinarith [norm_nonneg x]
    have hupper_ge : (7 / 25 : ℝ) ≤ hemisphereUpper m x := by
      rw [hemisphereUpper_apply, Real.le_sqrt (by norm_num) (by linarith)]
      linarith
    have hU_le : localU hm q x ≤ -47 / 100 := by
      have hU0 := (localU₀_bounds hm hq_smooth hq_bounds hclosed).2
      rw [localU_eq]
      rw [localEps_def] at hU0
      linarith
    have hlow_le : hemisphereLower m x ≤ 0 := hemisphereLower_nonpos x
    have hmax_le : max (localU hm q x) (hemisphereLower m x) ≤ 0 :=
      max_le (by linarith) hlow_le
    have hF_le : globalF hm q x ≤ 1 / 20 := by
      have hrm := regMax_le_max_add globalDelta_pos (localU hm q x) (hemisphereLower m x)
      rw [← globalF_apply, globalDelta_def] at hrm
      linarith
    linarith
  · push Not at hle
    rw [globalF_eq_hemisphereLower_of_ge hm hq_smooth hq_bounds hclosed hle.le]
    exact (hemisphereLower_neg_of_mem_ball hx).trans (hemisphereUpper_pos_of_mem_ball hx)

/-- On the closed unit ball $\overline{B}^m$, `globalF hm q` is bounded above by
`hemisphereUpper m`. -/
theorem globalF_le_hemisphereUpper {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ Metric.closedBall 0 1) :
    globalF hm q x ≤ hemisphereUpper m x := by
  have hnorm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  rcases lt_or_eq_of_le hnorm with hlt | heq
  · have hball : x ∈ Metric.ball 0 1 := by simpa [Metric.mem_ball, dist_zero_right] using hlt
    exact (globalF_lt_hemisphereUpper hm hq_smooth hq_bounds hball).le
  · rw [globalF_eq_zero_of_norm_eq_one hm hq_smooth hq_bounds heq,
      hemisphereUpper_eq_zero_of_norm_eq_one heq]

/-- Height-collar characterization: any point $x \in B^m$ with $F(x) > -7/25$ lies in the outer
collar $|x| > 24/25$, where $F(x) = f_-(x)$. -/
theorem globalF_eq_hemisphereLower_of_gt_collar {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ Metric.ball 0 1)
    (hgt : -7 / 25 < globalF hm q x) :
    globalF hm q x = hemisphereLower m x := by
  have hclosed : x ∈ Metric.closedBall 0 1 := Metric.ball_subset_closedBall hx
  by_cases hge : 24 / 25 ≤ ‖x‖
  · exact globalF_eq_hemisphereLower_of_ge hm hq_smooth hq_bounds hclosed hge
  · push Not at hge
    have hsq : ‖x‖ ^ 2 ≤ (24 / 25 : ℝ) ^ 2 := by nlinarith [norm_nonneg x]
    have hlow_le : hemisphereLower m x ≤ -7 / 25 := by
      have hsqrt_ge : (7 / 25 : ℝ) ≤ Real.sqrt (1 - ‖x‖ ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]
        linarith
      rw [hemisphereLower_apply]
      linarith
    have hU_le : localU hm q x ≤ -47 / 100 := by
      have hU0 := (localU₀_bounds hm hq_smooth hq_bounds hclosed).2
      rw [localU_eq]
      rw [localEps_def] at hU0
      linarith
    by_cases hlt : |localU hm q x - hemisphereLower m x| < globalDelta
    · have habs := abs_lt.mp hlt
      rw [globalDelta_def] at habs
      have hlow_le' : hemisphereLower m x ≤ -37 / 100 := by linarith
      have hmax_le : max (localU hm q x) (hemisphereLower m x) ≤ -37 / 100 :=
        max_le (by linarith) hlow_le'
      have hrm := regMax_le_max_add globalDelta_pos (localU hm q x) (hemisphereLower m x)
      rw [← globalF_apply, globalDelta_def] at hrm
      linarith
    · push Not at hlt
      have heq_max : globalF hm q x = max (localU hm q x) (hemisphereLower m x) := by
        rw [globalF_apply]
        exact regMax_eq_max_of_le_abs_sub globalDelta_pos hlt
      have hmax_le : max (localU hm q x) (hemisphereLower m x) ≤ -7 / 25 :=
        max_le (by linarith) hlow_le
      linarith

/-- On the open outer collar $24/25 < |x|$, `globalF hm q` eventually equals `hemisphereLower m`
at `x` when $x \in B^m$. -/
theorem globalF_eventuallyEq_hemisphereLower_of_gt {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ Metric.ball 0 1) (hgt : 24 / 25 < ‖x‖) :
    globalF hm q =ᶠ[𝓝 x] hemisphereLower m := by
  have hopen : IsOpen { z : EuclideanSpace ℝ (Fin m) | z ∈ Metric.ball 0 1 ∧ 24 / 25 < ‖z‖ } :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_norm)
  filter_upwards [hopen.mem_nhds ⟨hx, hgt⟩] with z hz
  exact globalF_eq_hemisphereLower_of_ge hm hq_smooth hq_bounds
    (Metric.ball_subset_closedBall hz.1) hz.2.le

/-- Any point $x \in B^m$ with $F(x) > -7/25$ has $|x| > 24/25$ and a neighborhood on which
`globalF hm q` equals `hemisphereLower m`. -/
theorem globalF_eventuallyEq_hemisphereLower_of_gt_collar {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ Metric.ball 0 1)
    (hgt : -7 / 25 < globalF hm q x) :
    24 / 25 < ‖x‖ ∧ globalF hm q =ᶠ[𝓝 x] hemisphereLower m := by
  have hnorm_gt : 24 / 25 < ‖x‖ := by
    by_contra hle
    push Not at hle
    have hsq : ‖x‖ ^ 2 ≤ (24 / 25 : ℝ) ^ 2 := by nlinarith [norm_nonneg x]
    have hlow_le : hemisphereLower m x ≤ -7 / 25 := by
      have hsqrt_ge : (7 / 25 : ℝ) ≤ Real.sqrt (1 - ‖x‖ ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]
        linarith
      rw [hemisphereLower_apply]
      linarith
    have heq := globalF_eq_hemisphereLower_of_gt_collar hm hq_smooth hq_bounds hx hgt
    linarith
  exact ⟨hnorm_gt, globalF_eventuallyEq_hemisphereLower_of_gt hm hq_smooth hq_bounds hx hnorm_gt⟩

/-- Bundled statement of the global graph properties on $B^m$: smoothness and convexity of $F$,
strict positive definiteness of $D^2 F$ on $B^m \setminus K$ and Hessian rank $m - 1$ on $K$,
agreement $F = f_-$ on the outer collar $|x| \ge 24/25$ within $\overline{B}^m$, and strict
inequality $F(x) < f_+(x)$ on $B^m$. -/
theorem proposition_global_graph {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ} {E : Set ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (hq_zero : q ⁻¹' {0} = E) (hE_sub : E ⊆ Set.Icc (-1 / 16 : ℝ) (1 / 16)) :
    (ContDiffOn ℝ ∞ (globalF hm q) (Metric.ball 0 1) ∧
      ConvexOn ℝ (Metric.ball 0 1) (globalF hm q)) ∧
      ((∀ x ∈ Metric.ball 0 1, x ∉ singularLocus hm E →
          ∀ v ≠ 0, 0 < fderiv ℝ (fderiv ℝ (globalF hm q)) x v v) ∧
        (∀ x ∈ singularLocus hm E, (hessianMatrix (globalF hm q) x).rank = m - 1)) ∧
      (∀ x ∈ Metric.closedBall 0 1, 24 / 25 ≤ ‖x‖ → globalF hm q x = hemisphereLower m x) ∧
      (∀ x ∈ Metric.ball 0 1, globalF hm q x < hemisphereUpper m x) :=
  ⟨⟨contDiffOn_globalF hm hq_smooth, convexOn_globalF_ball hm hq_smooth hq_bounds⟩,
    ⟨fun _ hx hxK _ hv ↦
        hessian_globalF_posDef_of_notMem_singularLocus hm hq_smooth hq_bounds hq_zero hx hxK hv,
      fun _ hxK ↦
        rank_hessianMatrix_globalF_on_singularLocus hm hq_smooth hq_bounds hq_zero hE_sub hxK⟩,
    fun _ hx hge ↦ globalF_eq_hemisphereLower_of_ge hm hq_smooth hq_bounds hx hge,
    fun _ hx ↦ globalF_lt_hemisphereUpper hm hq_smooth hq_bounds hx⟩

end Papers.arxiv_2609_27898
