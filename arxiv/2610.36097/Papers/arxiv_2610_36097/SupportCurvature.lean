module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack J. Mayo, "Minimax-Optimal Small-Loss
   Bounds for Online Linear Optimisation on $\ell_p$ Balls", arXiv:2610.36097 (v1),
   https://arxiv.org/abs/2610.36097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2610_36097.SupportGeometry

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Local Curvature and Taylor Expansion of the Support Function

Formalization of `lem:support-curvature` part (b) from Jack J. Mayo,
*Minimax-Optimal Small-Loss Bounds for Online Linear Optimisation on $\ell_p$ Balls*
(`arXiv:2610.36097v1`, `olo_paper_lp_proofs.tex:58-156`): second-order differentiability of
`supportFun`, Hessian formula `supportHessianCLM`, positive semidefiniteness and kernel
characterization, scaling/reflection/transverse invariance, and the locally uniform cubic Taylor
expansion of `supportBregman`.
-/

public section

noncomputable section

open Filter Finset Set Topology
open scoped BigOperators ContDiff ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2610_36097

section CurvatureHelpers

private def ofLpCLM (d : ℕ) : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap.toContinuousLinearMap

private def toLpCLM (d : ℕ) : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.toContinuousLinearMap

private def coordCLM {d : ℕ} (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp (ofLpCLM d)

@[simp] private lemma ofLpCLM_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ofLpCLM d x = x.ofLp := rfl
@[simp] private lemma toLpCLM_apply {d : ℕ} (x : Fin d → ℝ) :
    toLpCLM d x = WithLp.toLp 2 x := rfl
@[simp] private lemma coordCLM_apply {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordCLM i x = x.ofLp i := rfl

private lemma eq_sign_mul_abs (x : ℝ) : x = Real.sign x * |x| := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [Real.sign_of_neg h, abs_of_neg h]
  · simp
  · simp [Real.sign_of_pos h, abs_of_pos h]

private lemma real_sign_sq_of_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.sign x ^ 2 = 1 := by
  rcases lt_or_gt_of_ne hx with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]

private lemma abs_real_sign_of_ne_zero {x : ℝ} (hx : x ≠ 0) : |Real.sign x| = 1 := by
  rcases lt_or_gt_of_ne hx with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]

private lemma mulVec_vecMulVec_apply {d : ℕ} (u v w : Fin d → ℝ) (i : Fin d) :
    (Matrix.vecMulVec u v *ᵥ w) i = u i * (v ⬝ᵥ w) := by
  simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_assoc]

private lemma lpPowerDeriv_two (t : ℝ) : Convex.lpPowerDeriv 2 t = t := by
  rw [Convex.lpPowerDeriv_apply]; split_ifs with h1 <;> norm_num [h1]

private lemma ftlSelect_two_eq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ftlSelect 2 x = (supportFun 2 x)⁻¹ • x := by
  ext i
  simp [ftlSelect_apply, Convex.lpVecNormGrad_apply, dualExp_two, lpPowerDeriv_two,
    supportFun_apply, show (2 : ℝ) - 1 = 1 by norm_num, div_eq_mul_inv, mul_comm]

private lemma ftlSelect_coord_eq {d : ℕ} {p : ℝ} (hp : 1 < p) {a : EuclideanSpace ℝ (Fin d)}
    (ha : a ≠ 0) (i : Fin d) :
    (ftlSelect p a).ofLp i =
      Real.sign (a.ofLp i) * |a.ofLp i / supportFun p a| ^ (dualExp p - 1) := by
  have hha : 0 < supportFun p a := (supportFun_pos_iff hp a).mpr ha
  rw [ftlSelect_apply, WithLp.ofLp_toLp, Convex.lpVecNormGrad_apply,
    Convex.lpPowerDeriv_eq_sign_mul, ← supportFun_apply, mul_div_assoc, abs_div, abs_of_pos hha,
    Real.div_rpow (abs_nonneg _) hha.le]

end CurvatureHelpers

section HessianAndDifferentiability

/-- The support-function Hessian `supportHessian p a` as a continuous linear map on
`EuclideanSpace ℝ (Fin d)`. -/
def supportHessianCLM {d : ℕ} (p : ℝ) (a : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (supportHessian p a *ᵥ v.ofLp)
      map_add' := fun u v ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c v ↦ by ext i; simp [Matrix.mulVec_smul] }

/-- Function-level unfolding of `supportHessianCLM`. -/
theorem supportHessianCLM_def {d : ℕ} (p : ℝ) (a : EuclideanSpace ℝ (Fin d)) :
    (supportHessianCLM p a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      fun v ↦ WithLp.toLp 2 (supportHessian p a *ᵥ v.ofLp) := by
  ext v i; simp [supportHessianCLM]

/-- Pointwise evaluation of `supportHessianCLM`. -/
@[simp]
theorem supportHessianCLM_apply {d : ℕ} (p : ℝ) (a v : EuclideanSpace ℝ (Fin d)) :
    supportHessianCLM p a v = WithLp.toLp 2 (supportHessian p a *ᵥ v.ofLp) := by
  simp [supportHessianCLM]

/-- First derivative `HasFDerivAt (supportFun p) (innerSL ℝ (ftlSelect p a)) a` away from `0`. -/
theorem hasFDerivAt_supportFun {d : ℕ} {p : ℝ} (hp : 1 < p)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) :
    HasFDerivAt (supportFun p) (innerSL ℝ (ftlSelect p a)) a := by
  have hr : 1 < dualExp p := (dualExp_holderConjugate hp).symm.lt
  have h := (Convex.hasFDerivAt_lpVecNorm hr (v := a.ofLp)
    (fun h ↦ ha (WithLp.ofLp_injective 2 h))).comp a (ofLpCLM d).hasFDerivAt
  rw [supportFun_def]
  refine h.congr_fderiv ?_
  ext v; simp [PiLp.inner_apply, ftlSelect_apply, mul_comm]

/-- Gradient `HasGradientAt (supportFun p) (ftlSelect p a) a` for `a ≠ 0` and `1 < p`. -/
theorem hasGradientAt_supportFun {d : ℕ} {p : ℝ} (hp : 1 < p)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) :
    HasGradientAt (supportFun p) (ftlSelect p a) a :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_supportFun hp ha)

private lemma hasDerivAt_lpPowerDeriv_of_ne {r x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (Convex.lpPowerDeriv r) ((r - 1) * |x| ^ (r - 2)) x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hev : Convex.lpPowerDeriv r =ᶠ[𝓝 x] fun t ↦ -((-t) ^ (r - 1)) := by
      filter_upwards [Iio_mem_nhds hlt] with t ht; exact Convex.lpPowerDeriv_of_neg ht
    have h1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
    have hneg := (h1.rpow_const (p := r - 1) (Or.inl (neg_pos.mpr hlt).ne')).neg
    rw [abs_of_neg hlt]
    exact (hneg.congr_deriv (by rw [show r - 1 - 1 = r - 2 by ring]; ring)
      ).congr_of_eventuallyEq hev
  · have hev : Convex.lpPowerDeriv r =ᶠ[𝓝 x] fun t ↦ t ^ (r - 1) := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht; exact Convex.lpPowerDeriv_of_pos ht
    have hpos := (hasDerivAt_id x).rpow_const (p := r - 1) (Or.inl hgt.ne')
    rw [abs_of_pos hgt]
    exact (hpos.congr_deriv (by rw [id_eq, one_mul, show r - 1 - 1 = r - 2 by ring])
      ).congr_of_eventuallyEq hev

/-- Derivative `HasFDerivAt (ftlSelect p) (supportHessianCLM p a) a` for `2 ≤ p`, `a ≠ 0`, and
`p = 2 ∨ ∀ i, a.ofLp i ≠ 0`. -/
theorem hasFDerivAt_ftlSelect_supportHessian {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) (hp2 : p = 2 ∨ ∀ i, a.ofLp i ≠ 0) :
    HasFDerivAt (ftlSelect p) (supportHessianCLM p a) a := by
  rcases hp2 with rfl | hnz
  · have hfa : supportFun 2 a ≠ 0 := ((supportFun_pos_iff (by norm_num) a).mpr ha).ne'
    have hinv := (hasDerivAt_inv hfa).comp_hasFDerivAt a
      (hasFDerivAt_supportFun (by norm_num : (1 : ℝ) < 2) ha)
    have hsmul := hinv.smul (hasFDerivAt_id a)
    rw [show ftlSelect (d := d) 2 = fun x ↦ (supportFun 2 x)⁻¹ • x from funext ftlSelect_two_eq]
    refine hsmul.congr_fderiv ?_
    ext v i
    have hi : (ftlSelect 2 a).ofLp i = a.ofLp i / supportFun 2 a := by
      simp [ftlSelect_two_eq, div_eq_mul_inv, mul_comm]
    have hinner : (ftlSelect 2 a).ofLp ⬝ᵥ v.ofLp = ⟪ftlSelect 2 a, v⟫_ℝ := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    simp only [FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, ContinuousLinearMap.id_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, supportHessianCLM_apply, WithLp.ofLp_toLp,
      supportHessian_def, dualExp_two, Matrix.smul_mulVec, Matrix.sub_mulVec,
      mulVec_vecMulVec_apply, Pi.sub_apply, Matrix.mulVec_diagonal, sub_self, Real.rpow_zero]
    dsimp only [Function.comp_apply, id_eq]; rw [hinner, hi]; field_simp [hfa]; ring
  · have hp1 : 1 < p := by linarith
    have hha : 0 < supportFun p a := (supportFun_pos_iff hp1 a).mpr ha
    have hcoord : ∀ i : Fin d,
        HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ Convex.lpPowerDeriv (dualExp p) (x.ofLp i))
          (((dualExp p - 1) * |a.ofLp i| ^ (dualExp p - 2)) • coordCLM i) a := fun i ↦
      (hasDerivAt_lpPowerDeriv_of_ne (hnz i)).comp_hasFDerivAt a (coordCLM i).hasFDerivAt
    have hpow := ((hasDerivAt_id (supportFun p a)).rpow_const (p := -(dualExp p - 1))
      (Or.inl hha.ne')).comp_hasFDerivAt a (hasFDerivAt_supportFun hp1 ha)
    have hpi := hasFDerivAt_pi.mpr fun i ↦ (hcoord i).mul hpow
    have hcomp := (toLpCLM d).hasFDerivAt.comp a hpi
    rw [show ftlSelect (d := d) p = fun x ↦ toLpCLM d (fun i ↦
        Convex.lpPowerDeriv (dualExp p) (x.ofLp i) * (supportFun p x) ^ (-(dualExp p - 1))) by
      ext x i
      rw [toLpCLM_apply, ftlSelect_apply, WithLp.ofLp_toLp, Convex.lpVecNormGrad_apply,
        ← supportFun_apply, div_eq_mul_inv, ← Real.rpow_neg (supportFun_nonneg p x)]]
    refine hcomp.congr_fderiv ?_
    ext v i
    have hr1 : |a.ofLp i / supportFun p a| ^ (dualExp p - 2) =
        |a.ofLp i| ^ (dualExp p - 2) * supportFun p a ^ (-(dualExp p - 2)) := by
      rw [abs_div, abs_of_pos hha, Real.div_rpow (abs_nonneg _) hha.le, div_eq_mul_inv,
        Real.rpow_neg hha.le]
    have hr2 : (supportFun p a)⁻¹ * supportFun p a ^ (-(dualExp p - 2)) =
        supportFun p a ^ (-(dualExp p - 1)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hha]; congr 1; ring
    have hr3 : supportFun p a ^ (-(dualExp p - 1) - 1) =
        (supportFun p a)⁻¹ * supportFun p a ^ (-(dualExp p - 1)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hha]; congr 1; ring
    have hg : (ftlSelect p a).ofLp i =
        Convex.lpPowerDeriv (dualExp p) (a.ofLp i) * supportFun p a ^ (-(dualExp p - 1)) := by
      rw [ftlSelect_apply, WithLp.ofLp_toLp, Convex.lpVecNormGrad_apply, ← supportFun_apply,
        div_eq_mul_inv, ← Real.rpow_neg (supportFun_nonneg p a)]
    have hinner : (ftlSelect p a).ofLp ⬝ᵥ v.ofLp = ⟪ftlSelect p a, v⟫_ℝ := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    simp only [ContinuousLinearMap.comp_apply, toLpCLM_apply, ContinuousLinearMap.pi_apply,
      FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      innerSL_apply_apply, coordCLM_apply, supportHessianCLM_apply, WithLp.ofLp_toLp,
      supportHessian_def, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.mulVec_diagonal,
      mulVec_vecMulVec_apply, Pi.sub_apply, Function.comp_apply, id_eq]
    rw [hr1, hr3, hinner, hg, ← hr2]; field_simp [hha.ne']; ring

private lemma contDiffAt_coord_rpow {d : ℕ} {n : WithTop ℕ∞} {a : EuclideanSpace ℝ (Fin d)}
    {i : Fin d} (ha : a.ofLp i ≠ 0) (q : ℝ) :
    ContDiffAt ℝ n (fun x : EuclideanSpace ℝ (Fin d) ↦ |x.ofLp i| ^ q) a := by
  rcases lt_or_gt_of_ne ha with hlt | hgt
  · have hev : (fun x : EuclideanSpace ℝ (Fin d) ↦ |x.ofLp i| ^ q) =ᶠ[𝓝 a]
        fun x ↦ (-coordCLM i x) ^ q := by
      filter_upwards [(isOpen_Iio.preimage (coordCLM i).continuous).mem_nhds hlt] with x hx
      simp only [Set.mem_preimage, Set.mem_Iio, coordCLM_apply] at hx
      rw [abs_of_neg hx, coordCLM_apply]
    have hc : ContDiffAt ℝ n (fun x : EuclideanSpace ℝ (Fin d) ↦ (-coordCLM i x) ^ q) a :=
      (Real.contDiffAt_rpow_const_of_ne (p := q) (neg_pos.mpr hlt).ne').comp a
        (coordCLM i).contDiff.neg.contDiffAt
    exact hc.congr_of_eventuallyEq hev
  · have hev : (fun x : EuclideanSpace ℝ (Fin d) ↦ |x.ofLp i| ^ q) =ᶠ[𝓝 a]
        fun x ↦ (coordCLM i x) ^ q := by
      filter_upwards [(isOpen_Ioi.preimage (coordCLM i).continuous).mem_nhds hgt] with x hx
      simp only [Set.mem_preimage, Set.mem_Ioi, coordCLM_apply] at hx
      rw [abs_of_pos hx, coordCLM_apply]
    have hc : ContDiffAt ℝ n (fun x : EuclideanSpace ℝ (Fin d) ↦ (coordCLM i x) ^ q) a :=
      (Real.contDiffAt_rpow_const_of_ne (p := q) hgt.ne').comp a (coordCLM i).contDiff.contDiffAt
    exact hc.congr_of_eventuallyEq hev

private lemma contDiffAt_coord_lpPowerDeriv {d : ℕ} {n : WithTop ℕ∞}
    {a : EuclideanSpace ℝ (Fin d)} {i : Fin d} (ha : a.ofLp i ≠ 0) (r : ℝ) :
    ContDiffAt ℝ n (fun x : EuclideanSpace ℝ (Fin d) ↦ Convex.lpPowerDeriv r (x.ofLp i)) a := by
  rcases lt_or_gt_of_ne ha with hlt | hgt
  · have hev : (fun x : EuclideanSpace ℝ (Fin d) ↦ Convex.lpPowerDeriv r (x.ofLp i)) =ᶠ[𝓝 a]
        fun x ↦ -((-coordCLM i x) ^ (r - 1)) := by
      filter_upwards [(isOpen_Iio.preimage (coordCLM i).continuous).mem_nhds hlt] with x hx
      exact Convex.lpPowerDeriv_of_neg hx
    have hc : ContDiffAt ℝ n (fun x : EuclideanSpace ℝ (Fin d) ↦ -((-coordCLM i x) ^ (r - 1))) a :=
      ((Real.contDiffAt_rpow_const_of_ne (p := r - 1) (neg_pos.mpr hlt).ne').comp a
        (coordCLM i).contDiff.neg.contDiffAt).neg
    exact hc.congr_of_eventuallyEq hev
  · have hev : (fun x : EuclideanSpace ℝ (Fin d) ↦ Convex.lpPowerDeriv r (x.ofLp i)) =ᶠ[𝓝 a]
        fun x ↦ (coordCLM i x) ^ (r - 1) := by
      filter_upwards [(isOpen_Ioi.preimage (coordCLM i).continuous).mem_nhds hgt] with x hx
      exact Convex.lpPowerDeriv_of_pos hx
    have hc : ContDiffAt ℝ n (fun x : EuclideanSpace ℝ (Fin d) ↦ (coordCLM i x) ^ (r - 1)) a :=
      (Real.contDiffAt_rpow_const_of_ne (p := r - 1) hgt.ne').comp a
        (coordCLM i).contDiff.contDiffAt
    exact hc.congr_of_eventuallyEq hev

/-- Smoothness (`ContDiffAt ℝ n`) of `supportFun p` on `{a | a ≠ 0 ∧ (p = 2 ∨ ∀ i, a_i ≠ 0)}`. -/
theorem contDiffAt_supportFun {d : ℕ} {p : ℝ} (hp : 2 ≤ p) {n : WithTop ℕ∞}
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) (hp2 : p = 2 ∨ ∀ i, a.ofLp i ≠ 0) :
    ContDiffAt ℝ n (supportFun p) a := by
  rcases hp2 with rfl | hnz
  · have hsum : ContDiffAt ℝ n (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, x.ofLp i ^ 2) a :=
      ContDiffAt.sum fun i _ ↦ ((coordCLM i).contDiff.contDiffAt).pow 2
    have hne : (∑ i : Fin d, a.ofLp i ^ 2) ≠ 0 := by
      rw [← EuclideanSpace.real_norm_sq_eq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
    have hpow : ContDiffAt ℝ n (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (∑ i : Fin d, a.ofLp i ^ 2) :=
      Real.contDiffAt_rpow_const_of_ne hne
    convert hpow.comp a hsum using 1
    ext x; rw [supportFun_two, EuclideanSpace.norm_eq, Real.sqrt_eq_rpow]
    simp [Real.norm_eq_abs, sq_abs]
  · have hp1 : 1 < p := by linarith
    have hr : 0 < dualExp p := (dualExp_holderConjugate hp1).symm.pos
    have hsum : ContDiffAt ℝ n
        (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, |x.ofLp i| ^ dualExp p) a :=
      ContDiffAt.sum fun i _ ↦ contDiffAt_coord_rpow (hnz i) (dualExp p)
    have hne : (∑ i : Fin d, |a.ofLp i| ^ dualExp p) ≠ 0 := by
      rw [← Convex.lpVecNorm_rpow hr.ne' a.ofLp, ← supportFun_apply]
      exact (Real.rpow_pos_of_pos ((supportFun_pos_iff hp1 a).mpr ha) _).ne'
    have hpow : ContDiffAt ℝ n (fun t : ℝ ↦ t ^ (1 / dualExp p))
        (∑ i : Fin d, |a.ofLp i| ^ dualExp p) := Real.contDiffAt_rpow_const_of_ne hne
    convert hpow.comp a hsum using 1
    ext x; rw [supportFun_apply, Convex.lpVecNorm_apply]; rfl

/-- Smoothness (`ContDiffAt ℝ n`) of `ftlSelect p` on `{a | a ≠ 0 ∧ (p = 2 ∨ ∀ i, a_i ≠ 0)}`. -/
theorem contDiffAt_ftlSelect {d : ℕ} {p : ℝ} (hp : 2 ≤ p) {n : WithTop ℕ∞}
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) (hp2 : p = 2 ∨ ∀ i, a.ofLp i ≠ 0) :
    ContDiffAt ℝ n (ftlSelect p) a := by
  rcases hp2 with rfl | hnz
  · have hha : supportFun 2 a ≠ 0 := ((supportFun_pos_iff (by norm_num) a).mpr ha).ne'
    rw [show ftlSelect (d := d) 2 = fun x ↦ (supportFun 2 x)⁻¹ • x from funext ftlSelect_two_eq]
    exact ((contDiffAt_supportFun hp ha (Or.inl rfl)).inv hha).smul contDiffAt_id
  · have hp1 : 1 < p := by linarith
    have hha : 0 < supportFun p a := (supportFun_pos_iff hp1 a).mpr ha
    have hpow : ContDiffAt ℝ n (fun x : EuclideanSpace ℝ (Fin d) ↦
        (supportFun p x) ^ (-(dualExp p - 1))) a :=
      (Real.contDiffAt_rpow_const_of_ne (n := n) hha.ne' (p := -(dualExp p - 1))).comp a
        (contDiffAt_supportFun hp ha (Or.inr hnz))
    have hpi := contDiffAt_pi.mpr fun i ↦
      (contDiffAt_coord_lpPowerDeriv (hnz i) (dualExp p)).mul hpow
    convert (toLpCLM d).contDiff.contDiffAt.comp a hpi using 1
    ext x i
    rw [Function.comp_apply, toLpCLM_apply, ftlSelect_apply, WithLp.ofLp_toLp,
      Convex.lpVecNormGrad_apply, ← supportFun_apply, div_eq_mul_inv,
      ← Real.rpow_neg (supportFun_nonneg p x)]

private lemma isOpen_smoothSet (d : ℕ) (p : ℝ) :
    IsOpen {x : EuclideanSpace ℝ (Fin d) | x ≠ 0 ∧ (p = 2 ∨ ∀ i, x.ofLp i ≠ 0)} := by
  have hne : IsOpen {x : EuclideanSpace ℝ (Fin d) | x ≠ 0} := isOpen_ne
  change IsOpen ({x : EuclideanSpace ℝ (Fin d) | x ≠ 0} ∩
    {x : EuclideanSpace ℝ (Fin d) | p = 2 ∨ ∀ i, x.ofLp i ≠ 0})
  refine hne.inter ?_
  by_cases hp : p = 2
  · simp [hp]
  · simp only [hp, false_or, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_ne.preimage (coordCLM i).continuous

/-- Smoothness (`ContDiffAt ℝ n`) of `supportHessianCLM p`. -/
theorem contDiffAt_supportHessianCLM {d : ℕ} {p : ℝ} (hp : 2 ≤ p) {n : WithTop ℕ∞}
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) (hp2 : p = 2 ∨ ∀ i, a.ofLp i ≠ 0) :
    ContDiffAt ℝ n (supportHessianCLM p) a := by
  have hev : supportHessianCLM p =ᶠ[𝓝 a] fderiv ℝ (ftlSelect p) := by
    filter_upwards [(isOpen_smoothSet d p).mem_nhds ⟨ha, hp2⟩] with x ⟨hx, hxp⟩
    exact (hasFDerivAt_ftlSelect_supportHessian hp hx hxp).fderiv.symm
  exact ((contDiffAt_ftlSelect hp ha hp2 (n := n + 1)).fderiv_right_succ).congr_of_eventuallyEq hev

/-- Twice differentiability of `supportFun` and differentiability of `supportHessianCLM` at any
nonzero `a` satisfying `p = 2 ∨ ∀ i, a_i ≠ 0`. -/
theorem supportHessian_twice_differentiable {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) (hp2 : p = 2 ∨ ∀ i, a.ofLp i ≠ 0) :
    ContDiffAt ℝ 2 (supportFun p) a ∧
      HasFDerivAt (gradient (supportFun p)) (supportHessianCLM p a) a ∧
      DifferentiableAt ℝ (supportHessianCLM p) a := by
  have hp1 : 1 < p := by linarith
  have hev : gradient (supportFun p) =ᶠ[𝓝 a] ftlSelect p := by
    filter_upwards [isOpen_ne.mem_nhds ha] with x hx
    exact (hasGradientAt_supportFun hp1 hx).gradient
  exact ⟨contDiffAt_supportFun hp ha hp2,
    (hasFDerivAt_ftlSelect_supportHessian hp ha hp2).congr_of_eventuallyEq hev,
    (contDiffAt_supportHessianCLM hp ha hp2 (n := 1)).differentiableAt (by simp)⟩

end HessianAndDifferentiability

section HessianAlgebraAndTaylor

/-- Symmetry of `supportHessian p a`. -/
theorem supportHessian_isSymm {d : ℕ} (p : ℝ) (a : EuclideanSpace ℝ (Fin d)) :
    (supportHessian p a).IsSymm := by
  rw [supportHessian_def]
  exact ((Matrix.isSymm_diagonal _).sub
    (by ext i j; simp [Matrix.vecMulVec_apply, mul_comm])).smul _

private lemma supportHessian_quadForm_formula {d : ℕ} (p : ℝ) (a z : EuclideanSpace ℝ (Fin d)) :
    z.ofLp ⬝ᵥ (supportHessian p a *ᵥ z.ofLp) =
      ((dualExp p - 1) / supportFun p a) *
        (∑ i : Fin d, |a.ofLp i / supportFun p a| ^ (dualExp p - 2) * z.ofLp i ^ 2 -
          (∑ i : Fin d, (ftlSelect p a).ofLp i * z.ofLp i) ^ 2) := by
  rw [supportHessian_def]
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sub_mulVec, dotProduct_sub]
  simp only [dotProduct, Matrix.mulVec_diagonal, mulVec_vecMulVec_apply]
  congr 1; congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma sum_sq_sub_dot_sq {d : ℕ} {u w : Fin d → ℝ} (hu : ∑ i : Fin d, u i ^ 2 = 1) :
    ∑ i : Fin d, w i ^ 2 - (∑ i : Fin d, u i * w i) ^ 2 =
      ∑ i : Fin d, (w i - (∑ j : Fin d, u j * w j) * u i) ^ 2 := by
  set s := ∑ j : Fin d, u j * w j
  have hexp : ∑ i : Fin d, (w i - s * u i) ^ 2 =
      ∑ i : Fin d, w i ^ 2 - 2 * s * ∑ i : Fin d, u i * w i + s ^ 2 * ∑ i : Fin d, u i ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1 <;> [congr 1; skip] <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hexp, hu, mul_one]; change _ = ∑ i : Fin d, w i ^ 2 - 2 * s * s + s ^ 2; ring

private lemma supportHessian_quadForm_eq_sum_sq {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) (hp2 : p = 2 ∨ ∀ i, a.ofLp i ≠ 0)
    (z : EuclideanSpace ℝ (Fin d)) :
    ∃ u w : Fin d → ℝ, (∑ i : Fin d, u i ^ 2 = 1) ∧
      z.ofLp ⬝ᵥ (supportHessian p a *ᵥ z.ofLp) =
        ((dualExp p - 1) / supportFun p a) *
          ∑ i : Fin d, (w i - (∑ j : Fin d, u j * w j) * u i) ^ 2 ∧
      ((∀ i, w i = (∑ j : Fin d, u j * w j) * u i) ↔ ∃ c : ℝ, z = c • a) := by
  have hp1 : 1 < p := by linarith
  have hha : 0 < supportFun p a := (supportFun_pos_iff hp1 a).mpr ha
  rcases hp2 with rfl | hnz
  · have hu1 : ∑ i : Fin d, (ftlSelect 2 a).ofLp i ^ 2 = 1 := by
      have h1 : Convex.lpVecNorm 2 (ftlSelect 2 a).ofLp ^ (2 : ℝ) = 1 := by
        rw [← primalNorm_apply, primalNorm_ftlSelect_eq_one (by norm_num : (1 : ℝ) < 2) ha,
          Real.one_rpow]
      rw [Convex.lpVecNorm_rpow two_ne_zero] at h1
      simpa only [Real.rpow_two, sq_abs] using h1
    refine ⟨(ftlSelect 2 a).ofLp, z.ofLp, hu1, ?_, ?_⟩
    · rw [supportHessian_quadForm_formula, dualExp_two, sub_self]
      simp only [Real.rpow_zero, one_mul]
      rw [sum_sq_sub_dot_sq hu1]
    · constructor
      · intro hw; refine ⟨(∑ j, (ftlSelect 2 a).ofLp j * z.ofLp j) / supportFun 2 a, ?_⟩
        ext i; rw [hw i, show (ftlSelect 2 a).ofLp i = a.ofLp i / supportFun 2 a by
          simp [ftlSelect_two_eq, div_eq_mul_inv, mul_comm]]
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; ring
      · rintro ⟨c, rfl⟩ i
        have hsum : ∑ j : Fin d, (ftlSelect 2 a).ofLp j * (c * a.ofLp j) = c * supportFun 2 a := by
          have h := inner_ftlSelect_self (by norm_num : (1 : ℝ) < 2) a
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h
          rw [← h, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [show (ftlSelect 2 a).ofLp i = a.ofLp i / supportFun 2 a by
          simp [ftlSelect_two_eq, div_eq_mul_inv, mul_comm]]
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hsum]; field_simp [hha.ne']
  · set r := dualExp p
    have hr : 0 < r := (dualExp_holderConjugate hp1).symm.pos
    let u : Fin d → ℝ := fun i ↦ Real.sign (a.ofLp i) * |a.ofLp i / supportFun p a| ^ (r / 2)
    let w : Fin d → ℝ := fun i ↦ |a.ofLp i / supportFun p a| ^ ((r - 2) / 2) * z.ofLp i
    have hu_sq : ∑ i : Fin d, u i ^ 2 = 1 := by
      have ht : ∀ i : Fin d, u i ^ 2 = |a.ofLp i| ^ r / supportFun p a ^ r := fun i ↦ by
        dsimp only [u]
        rw [mul_pow, real_sign_sq_of_ne_zero (hnz i), one_mul, ← Real.rpow_natCast _ 2,
          Nat.cast_ofNat, ← Real.rpow_mul (abs_nonneg _), div_mul_cancel₀ _ two_ne_zero,
          abs_div, abs_of_pos hha, Real.div_rpow (abs_nonneg _) hha.le]
      simp_rw [ht, ← Finset.sum_div]
      rw [← Convex.lpVecNorm_rpow hr.ne' a.ofLp, ← supportFun_apply,
        div_self (Real.rpow_pos_of_pos hha r).ne']
    have huw : ∀ i : Fin d, u i * w i = (ftlSelect p a).ofLp i * z.ofLp i := fun i ↦ by
      have hpi : 0 < |a.ofLp i / supportFun p a| := abs_pos.mpr (div_ne_zero (hnz i) hha.ne')
      rw [ftlSelect_coord_eq hp1 ha i]
      calc u i * w i = Real.sign (a.ofLp i) * (|a.ofLp i / supportFun p a| ^ (r / 2) *
            |a.ofLp i / supportFun p a| ^ ((r - 2) / 2)) * z.ofLp i := by dsimp only [u, w]; ring
        _ = Real.sign (a.ofLp i) * |a.ofLp i / supportFun p a| ^ (r - 1) * z.ofLp i := by
            rw [← Real.rpow_add hpi, show r / 2 + (r - 2) / 2 = r - 1 by ring]
    have hw_sq : ∀ i : Fin d, w i ^ 2 = |a.ofLp i / supportFun p a| ^ (r - 2) * z.ofLp i ^ 2 :=
      fun i ↦ by
        dsimp only [w]
        rw [mul_pow, ← Real.rpow_natCast _ 2, Nat.cast_ofNat, ← Real.rpow_mul (abs_nonneg _),
          div_mul_cancel₀ _ two_ne_zero]
    refine ⟨u, w, hu_sq, ?_, ?_⟩
    · rw [supportHessian_quadForm_formula]; dsimp only [r] at hw_sq huw ⊢
      have hq : ∑ i : Fin d, |a.ofLp i / supportFun p a| ^ (dualExp p - 2) * z.ofLp i ^ 2 -
          (∑ i : Fin d, (ftlSelect p a).ofLp i * z.ofLp i) ^ 2 =
          ∑ i : Fin d, (w i - (∑ j : Fin d, u j * w j) * u i) ^ 2 := by
        simp_rw [← hw_sq, ← huw]; exact sum_sq_sub_dot_sq hu_sq
      rw [hq]
    · constructor
      · intro hw; refine ⟨(∑ j, u j * w j) / supportFun p a, ?_⟩; ext i
        have hpi : 0 < |a.ofLp i / supportFun p a| := abs_pos.mpr (div_ne_zero (hnz i) hha.ne')
        have hcancel : |a.ofLp i / supportFun p a| ^ ((r - 2) / 2) ≠ 0 :=
          (Real.rpow_pos_of_pos hpi _).ne'
        have hdiv : z.ofLp i = (∑ j, u j * w j) * Real.sign (a.ofLp i) *
            (|a.ofLp i / supportFun p a| ^ (r / 2) /
              |a.ofLp i / supportFun p a| ^ ((r - 2) / 2)) := by
          rw [← mul_left_inj' hcancel]
          calc z.ofLp i * |a.ofLp i / supportFun p a| ^ ((r - 2) / 2)
              = |a.ofLp i / supportFun p a| ^ ((r - 2) / 2) * z.ofLp i := mul_comm _ _
            _ = (∑ j, u j * w j) * (Real.sign (a.ofLp i) * |a.ofLp i / supportFun p a| ^ (r / 2)) :=
                hw i
            _ = _ := by field_simp [hcancel]
        have hpow1 : |a.ofLp i / supportFun p a| ^ (r / 2) /
            |a.ofLp i / supportFun p a| ^ ((r - 2) / 2) = |a.ofLp i / supportFun p a| := by
          rw [← Real.rpow_sub hpi, show r / 2 - (r - 2) / 2 = 1 by ring, Real.rpow_one]
        rw [hdiv, hpow1, abs_div, abs_of_pos hha]
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        conv_rhs => rw [eq_sign_mul_abs (a.ofLp i)]
        ring
      · rintro ⟨c, rfl⟩ i
        have hsum : ∑ j : Fin d, u j * w j = c * supportFun p a := by
          have h := inner_ftlSelect_self hp1 a
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h
          calc ∑ j : Fin d, u j * w j = ∑ j : Fin d, (ftlSelect p a).ofLp j * (c * a.ofLp j) :=
                Finset.sum_congr rfl fun j _ ↦ by simpa using huw j
            _ = c * ∑ j : Fin d, a.ofLp j * (ftlSelect p a).ofLp j := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
            _ = c * supportFun p a := by rw [h]
        have hpi : 0 < |a.ofLp i / supportFun p a| := abs_pos.mpr (div_ne_zero (hnz i) hha.ne')
        dsimp only [w, u]; rw [hsum]; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        calc |a.ofLp i / supportFun p a| ^ ((r - 2) / 2) * (c * a.ofLp i)
            = |a.ofLp i / supportFun p a| ^ ((r - 2) / 2) *
                (c * (Real.sign (a.ofLp i) * |a.ofLp i|)) := by rw [← eq_sign_mul_abs]
          _ = c * supportFun p a * (Real.sign (a.ofLp i) *
                (|a.ofLp i / supportFun p a| ^ ((r - 2) / 2) *
                  |a.ofLp i / supportFun p a| ^ (1 : ℝ))) := by
              rw [Real.rpow_one, abs_div, abs_of_pos hha]; field_simp [hha.ne']
          _ = c * supportFun p a *
                (Real.sign (a.ofLp i) * |a.ofLp i / supportFun p a| ^ (r / 2)) := by
              rw [← Real.rpow_add hpi, show (r - 2) / 2 + 1 = r / 2 by ring]

/-- Positive semidefiniteness of `supportHessian p a`. -/
theorem supportHessian_posSemidef {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) (hp2 : p = 2 ∨ ∀ i, a.ofLp i ≠ 0)
    (z : EuclideanSpace ℝ (Fin d)) : 0 ≤ z.ofLp ⬝ᵥ (supportHessian p a *ᵥ z.ofLp) := by
  obtain ⟨_, _, _, hquad, _⟩ := supportHessian_quadForm_eq_sum_sq hp ha hp2 z
  rw [hquad]
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr (one_lt_dualExp_le_two hp).1.le)
    (supportFun_nonneg p a)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Kernel characterization `zᵀ (∇²h(a)) z = 0 ↔ ∃ c, z = c • a`. -/
theorem supportHessian_quadForm_eq_zero_iff {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) (hp2 : p = 2 ∨ ∀ i, a.ofLp i ≠ 0)
    (z : EuclideanSpace ℝ (Fin d)) :
    z.ofLp ⬝ᵥ (supportHessian p a *ᵥ z.ofLp) = 0 ↔ ∃ c : ℝ, z = c • a := by
  have hp1 : 1 < p := by linarith
  have hcoeff : 0 < (dualExp p - 1) / supportFun p a :=
    div_pos (sub_pos.mpr (one_lt_dualExp_le_two hp).1) ((supportFun_pos_iff hp1 a).mpr ha)
  obtain ⟨_, _, _, hquad, hker⟩ := supportHessian_quadForm_eq_sum_sq hp ha hp2 z
  rw [hquad, mul_eq_zero, or_iff_right hcoeff.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h ↦ hker.mp fun i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i))),
    fun h i _ ↦ by rw [hker.mpr h i, sub_self, zero_pow two_ne_zero]⟩

/-- Characterization of when `f(a)ᵀ ∇²h(a) f(a) = 0`. -/
theorem ftlSelect_quadForm_supportHessian_eq_zero_iff {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) (hp2 : p = 2 ∨ ∀ i, a.ofLp i ≠ 0) :
    (ftlSelect p a).ofLp ⬝ᵥ (supportHessian p a *ᵥ (ftlSelect p a).ofLp) = 0 ↔
      p = 2 ∨ ∀ i j : Fin d, |a.ofLp i| = |a.ofLp j| := by
  rw [supportHessian_quadForm_eq_zero_iff hp ha hp2]
  rcases eq_or_lt_of_le hp with rfl | hp2_lt
  · simp only [true_or, iff_true]; exact ⟨(supportFun 2 a)⁻¹, ftlSelect_two_eq a⟩
  · have hne2 : p ≠ 2 := hp2_lt.ne'
    have hnz : ∀ i, a.ofLp i ≠ 0 := hp2.resolve_left hne2
    have hp1 : 1 < p := by linarith
    have hha : 0 < supportFun p a := (supportFun_pos_iff hp1 a).mpr ha
    have hr2 : dualExp p < 2 := by
      have hp1pos : 0 < p - 1 := by linarith
      rw [dualExp_apply, div_lt_iff₀ hp1pos]; linarith
    simp only [hne2, false_or]; constructor
    · rintro ⟨c, hc⟩ i j
      have hcoord : ∀ k : Fin d, |a.ofLp k| ^ (2 - dualExp p) =
          (|c| * supportFun p a ^ (dualExp p - 1))⁻¹ := fun k ↦ by
        have hk := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp k) hc
        rw [ftlSelect_coord_eq hp1 ha k, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hk
        have habs : |a.ofLp k| ^ (dualExp p - 1) / supportFun p a ^ (dualExp p - 1) =
            |c| * |a.ofLp k| := by
          have h := congrArg abs hk
          rwa [abs_mul, abs_real_sign_of_ne_zero (hnz k), one_mul, abs_mul,
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_div, abs_of_pos hha,
            Real.div_rpow (abs_nonneg _) hha.le] at h
        have hpos_k : 0 < |a.ofLp k| := abs_pos.mpr (hnz k)
        have habs' : |a.ofLp k| ^ (dualExp p - 1) =
            (|c| * supportFun p a ^ (dualExp p - 1)) * |a.ofLp k| := by
          rw [div_eq_iff (Real.rpow_pos_of_pos hha _).ne'] at habs; linarith
        refine eq_inv_of_mul_eq_one_left ?_
        calc |a.ofLp k| ^ (2 - dualExp p) * (|c| * supportFun p a ^ (dualExp p - 1))
            = |a.ofLp k| ^ (2 - dualExp p) * (|a.ofLp k| ^ (dualExp p - 1) / |a.ofLp k|) := by
              rw [habs', mul_div_cancel_right₀ _ hpos_k.ne']
          _ = |a.ofLp k| ^ (2 - dualExp p) * |a.ofLp k| ^ (dualExp p - 2) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hpos_k]; ring_nf
          _ = 1 := by
              rw [← Real.rpow_add hpos_k, show 2 - dualExp p + (dualExp p - 2) = 0 by ring,
                Real.rpow_zero]
      have hpow : |a.ofLp i| ^ (2 - dualExp p) = |a.ofLp j| ^ (2 - dualExp p) := by
        rw [hcoord i, hcoord j]
      have h2r : 0 < 2 - dualExp p := sub_pos.mpr hr2
      have hfin := congrArg (fun t : ℝ ↦ t ^ (1 / (2 - dualExp p))) hpow
      dsimp only at hfin
      rwa [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
        mul_one_div_cancel h2r.ne', Real.rpow_one, Real.rpow_one] at hfin
    · intro heq
      have hne_idx : Nonempty (Fin d) := by
        by_contra h; rw [not_nonempty_iff] at h
        exact ha (by ext i; exact False.elim (IsEmpty.false i))
      let i₀ : Fin d := Classical.arbitrary (Fin d)
      let m : ℝ := |a.ofLp i₀|
      have hm : 0 < m := abs_pos.mpr (hnz i₀)
      refine ⟨m ^ (dualExp p - 2) / supportFun p a ^ (dualExp p - 1), ?_⟩
      ext i
      rw [ftlSelect_coord_eq hp1 ha i, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        abs_div, abs_of_pos hha, Real.div_rpow (abs_nonneg _) hha.le]
      have hai : |a.ofLp i| = m := heq i i₀
      have hmul : m ^ (dualExp p - 2) * m = m ^ (dualExp p - 1) := by
        nth_rw 2 [← Real.rpow_one m]; rw [← Real.rpow_add hm]; ring_nf
      rw [hai]
      conv_rhs => rw [eq_sign_mul_abs (a.ofLp i), hai]
      calc Real.sign (a.ofLp i) * (m ^ (dualExp p - 1) / supportFun p a ^ (dualExp p - 1))
          = Real.sign (a.ofLp i) * ((m ^ (dualExp p - 2) * m) / supportFun p a ^ (dualExp p - 1)) :=
            by rw [hmul]
        _ = m ^ (dualExp p - 2) / supportFun p a ^ (dualExp p - 1) * (Real.sign (a.ofLp i) * m) :=
            by ring

/-- Scaling identity `∇²h(ca) = c⁻¹ ∇²h(a)` for `c > 0` and `1 < p`. -/
theorem supportHessian_smul_pos {d : ℕ} {p : ℝ} (hp : 1 < p) {c : ℝ} (hc : 0 < c)
    (a : EuclideanSpace ℝ (Fin d)) : supportHessian p (c • a) = c⁻¹ • supportHessian p a := by
  rw [supportHessian_def, supportHessian_def, supportFun_smul hp, abs_of_pos hc,
    ftlSelect_smul_pos hp hc]
  have hdiag : (fun i : Fin d ↦ |(c • a).ofLp i / (c * supportFun p a)| ^ (dualExp p - 2)) =
      fun i : Fin d ↦ |a.ofLp i / supportFun p a| ^ (dualExp p - 2) := by
    ext i; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [mul_div_mul_left _ _ hc.ne']
  rw [hdiag, smul_smul]; congr 1; field_simp [hc.ne']

/-- Reflection invariance `∇²h(-a) = ∇²h(a)`. -/
@[simp]
theorem supportHessian_neg {d : ℕ} (p : ℝ) (a : EuclideanSpace ℝ (Fin d)) :
    supportHessian p (-a) = supportHessian p a := by
  rw [supportHessian_def, supportHessian_def, supportFun_neg, ftlSelect_neg]
  have hdiag : (fun i : Fin d ↦ |(-a).ofLp i / supportFun p a| ^ (dualExp p - 2)) =
      fun i : Fin d ↦ |a.ofLp i / supportFun p a| ^ (dualExp p - 2) := by
    ext i; simp [neg_div, abs_neg]
  have hvec : Matrix.vecMulVec (-ftlSelect p a).ofLp (-ftlSelect p a).ofLp =
      Matrix.vecMulVec (ftlSelect p a).ofLp (ftlSelect p a).ofLp := by
    ext i j; simp [Matrix.vecMulVec_apply]
  rw [hdiag, hvec]

/-- Annihilation along the ray: `supportHessian p a *ᵥ a.ofLp = 0`. -/
theorem supportHessian_mulVec_self {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) (hp2 : p = 2 ∨ ∀ i, a.ofLp i ≠ 0) :
    supportHessian p a *ᵥ a.ofLp = 0 := by
  have hp1 : 1 < p := by linarith
  have hha : 0 < supportFun p a := (supportFun_pos_iff hp1 a).mpr ha
  ext i
  have hinner : (ftlSelect p a).ofLp ⬝ᵥ a.ofLp = supportFun p a := by
    simpa [PiLp.inner_apply, dotProduct, mul_comm] using inner_ftlSelect_self hp1 a
  simp only [supportHessian_def, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.mulVec_diagonal,
    mulVec_vecMulVec_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply]
  rw [hinner]
  rcases hp2 with rfl | hnz
  · rw [dualExp_two, show (ftlSelect 2 a).ofLp i = a.ofLp i / supportFun 2 a by
      simp [ftlSelect_two_eq, div_eq_mul_inv, mul_comm]]
    simp only [sub_self, Real.rpow_zero, one_mul]; field_simp [hha.ne']; ring
  · have hpi : 0 < |a.ofLp i / supportFun p a| := abs_pos.mpr (div_ne_zero (hnz i) hha.ne')
    rw [ftlSelect_coord_eq hp1 ha i]
    have hmul : |a.ofLp i / supportFun p a| ^ (dualExp p - 2) * |a.ofLp i| =
        |a.ofLp i / supportFun p a| ^ (dualExp p - 1) * supportFun p a := by
      calc |a.ofLp i / supportFun p a| ^ (dualExp p - 2) * |a.ofLp i|
          = (|a.ofLp i / supportFun p a| ^ (dualExp p - 2) *
              |a.ofLp i / supportFun p a| ^ (1 : ℝ)) * supportFun p a := by
            rw [Real.rpow_one, abs_div, abs_of_pos hha]; field_simp [hha.ne']
        _ = |a.ofLp i / supportFun p a| ^ (dualExp p - 1) * supportFun p a := by
            rw [← Real.rpow_add hpi, show dualExp p - 2 + 1 = dualExp p - 1 by ring]
    have hzero : |a.ofLp i / supportFun p a| ^ (dualExp p - 2) * a.ofLp i -
        Real.sign (a.ofLp i) * |a.ofLp i / supportFun p a| ^ (dualExp p - 1) *
          supportFun p a = 0 := by
      have h1 : |a.ofLp i / supportFun p a| ^ (dualExp p - 2) * a.ofLp i =
          Real.sign (a.ofLp i) * (|a.ofLp i / supportFun p a| ^ (dualExp p - 2) * |a.ofLp i|) := by
        conv_lhs => arg 2; rw [eq_sign_mul_abs (a.ofLp i)]
        ring
      rw [h1, hmul]; ring
    rw [hzero, mul_zero]

/-- Transverse invariance `(Π_a u)ᵀ (∇²h(a)) (Π_a v) = uᵀ (∇²h(a)) v`. -/
theorem transverseProj_quadForm_supportHessian {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) (hp2 : p = 2 ∨ ∀ i, a.ofLp i ≠ 0)
    (u v : EuclideanSpace ℝ (Fin d)) :
    (transverseProj p a u).ofLp ⬝ᵥ (supportHessian p a *ᵥ (transverseProj p a v).ofLp) =
      u.ofLp ⬝ᵥ (supportHessian p a *ᵥ v.ofLp) := by
  have hmul : ∀ w : EuclideanSpace ℝ (Fin d),
      supportHessian p a *ᵥ (transverseProj p a w).ofLp = supportHessian p a *ᵥ w.ofLp := fun w ↦ by
    rw [transverseProj_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, Matrix.mulVec_sub,
      Matrix.mulVec_smul, supportHessian_mulVec_self hp ha hp2, smul_zero, sub_zero]
  have hsym : (supportHessian p a)ᵀ = supportHessian p a := supportHessian_isSymm p a
  have hswap : ∀ x y : Fin d → ℝ,
      x ⬝ᵥ (supportHessian p a *ᵥ y) = y ⬝ᵥ (supportHessian p a *ᵥ x) := fun x y ↦ by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym]
  rw [hmul v, hswap _ v, hmul u, hswap]

private lemma abs_le_of_second_deriv_01 {f f' f'' : ℝ → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hf0 : f 0 = 0) (hf'0 : f' 0 = 0)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hf' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f' (f'' t) (Icc 0 1) t)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, |f'' t| ≤ M) : |f 1| ≤ M := by
  have h1 : ∀ t ∈ Ico (0 : ℝ) 1, ‖f' t‖ ≤ M := fun t ht ↦ by
    have hm := norm_image_sub_le_of_norm_deriv_le_segment' hf'
      (fun s hs ↦ by simpa [Real.norm_eq_abs] using hM s (Ico_subset_Icc_self hs))
      t (Ico_subset_Icc_self ht)
    rw [hf'0, sub_zero, sub_zero] at hm
    exact hm.trans (mul_le_of_le_one_right hM0 ht.2.le)
  simpa [hf0, Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment_01' hf h1

/-- Locally uniform cubic Taylor expansion of `supportBregman` around `a` (`lem:support-curvature`
part (b)). -/
theorem supportBregman_taylor_locallyUniform {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) (hp2 : p = 2 ∨ ∀ i, a.ofLp i ≠ 0) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ a' ∈ Metric.closedBall a δ, ∀ u : EuclideanSpace ℝ (Fin d),
      ‖u‖ ≤ δ →
        |supportBregman p (a' + u) a' -
            (1 / 2 : ℝ) * (u.ofLp ⬝ᵥ (supportHessian p a' *ᵥ u.ofLp))| ≤ C * ‖u‖ ^ 3 ∧
          |supportBregman p a' (a' + u) -
            (1 / 2 : ℝ) * (u.ofLp ⬝ᵥ (supportHessian p a' *ᵥ u.ofLp))| ≤ C * ‖u‖ ^ 3 := by
  have hp1 : 1 < p := by linarith
  obtain ⟨L, s, hs, hLip⟩ :=
    (contDiffAt_supportHessianCLM hp ha hp2 (n := 1)).exists_lipschitzOnWith
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem ((isOpen_smoothSet d p).mem_nhds ⟨ha, hp2⟩) hs)
  refine ⟨r / 3, by positivity, (L : ℝ), NNReal.coe_nonneg L, fun a' ha' u hu ↦ ?_⟩
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, a' + t • u ∈ Metric.ball a r := fun t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : ‖a' - a‖ ≤ r / 3 := by simpa [Metric.mem_closedBall, dist_eq_norm] using ha'
    have h2 : ‖t • u‖ ≤ r / 3 := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg u) ht.2).trans hu
    calc ‖a' + t • u - a‖ = ‖(a' - a) + t • u‖ := by congr 1; abel
      _ ≤ ‖a' - a‖ + ‖t • u‖ := norm_add_le _ _
      _ < r := by linarith
  let φ : ℝ → ℝ := fun t ↦ supportFun p (a' + t • u)
  let φ' : ℝ → ℝ := fun t ↦ ⟪ftlSelect p (a' + t • u), u⟫_ℝ
  let φ'' : ℝ → ℝ := fun t ↦ u.ofLp ⬝ᵥ (supportHessian p (a' + t • u) *ᵥ u.ofLp)
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ a' + s • u) u t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const u).const_add a'
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    simpa [φ, φ', Function.comp_def] using
      (hasFDerivAt_supportFun hp1 (hr_sub (hseg t ht)).1.1).comp_hasDerivAt t (hline t)
  have hφ' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t := fun t ht ↦ by
    have hx := (hr_sub (hseg t ht)).1
    have hcomp := (innerSL ℝ u).hasFDerivAt.comp_hasDerivAt t
      ((hasFDerivAt_ftlSelect_supportHessian hp hx.1 hx.2).comp_hasDerivAt t (hline t))
    convert hcomp using 1
    · ext s; simp [φ', real_inner_comm]
    · simp [φ'', PiLp.inner_apply, dotProduct, mul_comm]
  have hM : ∀ t ∈ Icc (0 : ℝ) 1, |φ'' t - φ'' 0| ≤ (L : ℝ) * ‖u‖ ^ 3 := fun t ht ↦ by
    have hdist := hLip.norm_sub_le (hr_sub (hseg t ht)).2 (by
      simpa using (hr_sub (hseg 0 (left_mem_Icc.mpr zero_le_one))).2)
    rw [show a' + t • u - a' = t • u by abel] at hdist
    have hquad : |φ'' t - φ'' 0| =
        |⟪(supportHessianCLM p (a' + t • u) - supportHessianCLM p a') u, u⟫_ℝ| := by
      simp [φ'', PiLp.inner_apply, dotProduct, mul_sub, Finset.sum_sub_distrib, mul_comm]
    rw [hquad]
    calc |⟪(supportHessianCLM p (a' + t • u) - supportHessianCLM p a') u, u⟫_ℝ|
        ≤ ‖(supportHessianCLM p (a' + t • u) - supportHessianCLM p a') u‖ * ‖u‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (‖supportHessianCLM p (a' + t • u) - supportHessianCLM p a'‖ * ‖u‖) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg u)
      _ ≤ ((L : ℝ) * ‖t • u‖ * ‖u‖) * ‖u‖ := by gcongr
      _ = (L : ℝ) * t * ‖u‖ ^ 3 := by rw [norm_smul, Real.norm_of_nonneg ht.1]; ring
      _ ≤ (L : ℝ) * 1 * ‖u‖ ^ 3 := by gcongr; exact ht.2
      _ = (L : ℝ) * ‖u‖ ^ 3 := by ring
  let g : ℝ → ℝ := fun t ↦ φ t - φ 0 - t * φ' 0 - t ^ 2 / 2 * φ'' 0
  let g' : ℝ → ℝ := fun t ↦ φ' t - φ' 0 - t * φ'' 0
  have hf1 : |φ 1 - φ 0 - φ' 0 - (1 / 2 : ℝ) * φ'' 0| ≤ (L : ℝ) * ‖u‖ ^ 3 := by
    have h := abs_le_of_second_deriv_01 (f := g) (f' := g') (f'' := fun t ↦ φ'' t - φ'' 0)
      (by positivity) (by simp [g]) (by simp [g'])
      (fun t ht ↦ by
        have hd := (((hφ t ht).sub_const (φ 0)).sub ((hasDerivAt_id t).mul_const (φ' 0))).sub
          (((hasDerivAt_id t).pow 2).div_const 2 |>.mul_const (φ'' 0))
        convert hd.hasDerivWithinAt using 1
        · funext s; simp only [g, Pi.sub_apply, Pi.pow_apply, id_eq]
        · simp only [g', id_eq]; norm_num)
      (fun t ht ↦ by
        have hd := ((hφ' t ht).sub_const (φ' 0)).sub ((hasDerivAt_id t).mul_const (φ'' 0))
        convert hd.hasDerivWithinAt using 1
        · funext s; simp only [g', Pi.sub_apply, id_eq]
        · ring)
      hM
    simpa [g, show (1 : ℝ) ^ 2 / 2 = 1 / 2 by norm_num] using h
  let k : ℝ → ℝ := fun t ↦ t * φ' 1 - (φ 1 - φ (1 - t)) - t ^ 2 / 2 * φ'' 0
  let k' : ℝ → ℝ := fun t ↦ φ' 1 - φ' (1 - t) - t * φ'' 0
  have hf2 : |φ' 1 - (φ 1 - φ 0) - (1 / 2 : ℝ) * φ'' 0| ≤ (L : ℝ) * ‖u‖ ^ 3 := by
    have hline' : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := fun t ↦ by
      simpa using (hasDerivAt_id t).const_sub 1
    have h := abs_le_of_second_deriv_01 (f := k) (f' := k') (f'' := fun t ↦ φ'' (1 - t) - φ'' 0)
      (by positivity) (by simp [k]) (by simp [k'])
      (fun t ht ↦ by
        have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have hrev : HasDerivAt (fun s : ℝ ↦ φ (1 - s)) (-φ' (1 - t)) t := by
          convert (hφ (1 - t) h1t).comp t (hline' t) using 1 <;> [skip; ring]
          funext s; rfl
        have hd := (((hasDerivAt_id t).mul_const (φ' 1)).sub (hrev.const_sub (φ 1))).sub
          (((hasDerivAt_id t).pow 2).div_const 2 |>.mul_const (φ'' 0))
        convert hd.hasDerivWithinAt using 1
        · funext s; simp only [k, Pi.sub_apply, Pi.pow_apply, id_eq]
        · simp only [k', id_eq]; norm_num)
      (fun t ht ↦ by
        have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have hrev : HasDerivAt (fun s : ℝ ↦ φ' (1 - s)) (-φ'' (1 - t)) t := by
          convert (hφ' (1 - t) h1t).comp t (hline' t) using 1 <;> [skip; ring]
          funext s; rfl
        have hd := (hrev.const_sub (φ' 1)).sub ((hasDerivAt_id t).mul_const (φ'' 0))
        convert hd.hasDerivWithinAt using 1
        · funext s; simp only [k', Pi.sub_apply, id_eq]
        · ring)
      (fun t ht ↦ hM (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    simpa [k, show (1 : ℝ) ^ 2 / 2 = 1 / 2 by norm_num] using h
  have heq1 : supportBregman p (a' + u) a' -
      (1 / 2 : ℝ) * (u.ofLp ⬝ᵥ (supportHessian p a' *ᵥ u.ofLp)) =
      φ 1 - φ 0 - φ' 0 - (1 / 2 : ℝ) * φ'' 0 := by
    rw [supportBregman_eq_sub hp1]; simp [φ, φ', φ'']
  have heq2 : supportBregman p a' (a' + u) -
      (1 / 2 : ℝ) * (u.ofLp ⬝ᵥ (supportHessian p a' *ᵥ u.ofLp)) =
      φ' 1 - (φ 1 - φ 0) - (1 / 2 : ℝ) * φ'' 0 := by
    rw [supportBregman_eq_sub hp1]
    simp only [φ, φ', φ'', one_smul, zero_smul, add_zero, sub_add_cancel_left, inner_neg_right]
    ring
  rw [heq1, heq2]; exact ⟨hf1, hf2⟩

end HessianAlgebraAndTaylor

end Papers.arxiv_2610_36097
