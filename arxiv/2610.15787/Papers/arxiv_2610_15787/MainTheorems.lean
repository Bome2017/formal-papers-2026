/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Bieganowski, Jarosław Mederski,
   "Explicit counterexamples to Frank-Loss optimizer conjectures for critical Dirac and vector
   Sobolev inequalities", arXiv:2610.15787, https://arxiv.org/abs/2610.15787. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15787.AzimuthalThreeD
public import Papers.arxiv_2610_15787.SpinorAllDim

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Main 3D Disproof and Loss--Yau Product Threshold (`thm:main` and Section 7)

This module synthesizes the full 3D disproof of the Frank--Loss optimizer conjectures from
`arXiv:2610.15787` (`Frank_Loss_conjectures17.tex`):
1. Explicit `SO(3)` rotation `rotFromE0 w` mapping `e_0` to an arbitrary unit direction
   `w ∈ S^2`, identifying every 3D Loss--Yau potential `lossYauPot3D w` with an orthogonal
   pullback of `lydmPotD 1`.
2. Main 3D theorem `thm_main`: strict upper bounds `C_s ≤ (18π)^{1/3} < C_s^{LY}` and
   `C_v ≤ C_v^T ≤ ((8√10 / 7)π)^{2/3} < C_v^{LY}`, non-optimality of every Loss--Yau spinor
   `psiLY η` (`‖η‖ = 1`), and non-optimality of the entire conformal/gauge orbit of every
   Loss--Yau potential `lossYauPot3D w` (`‖w‖ = 1`).
3. Section 7 product threshold
   `sharpDiracConst3D_mul_sharpCurlConst3D_lt_four_sharpScalarSobolev3D`: while
   `C_s^{LY} C_v^{LY} = 4 S_3`, the true sharp constants satisfy the strict gap
   `C_s C_v ≤ (18π)^{1/3} ((8√10 / 7)π)^{2/3} < 4 S_3`.

## Source correspondence

* `Frank_Loss_conjectures17.tex`:
  - Section 1 (`\label{thm:main}`, `\label{eq:main-Cs}`, `\label{eq:main-Cv}`).
  - Section 7 (product-threshold remark comparing `C_s C_v` with `4 S_3`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_15787

open Filter MeasureTheory Module Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace Real

/-! ### 1. `SO(3)` conjugation of `lossYauPot3D w` for arbitrary unit `w ∈ S^2` -/

section ArbitraryDirectionLY

private lemma roundSphereVolume_three : TauCeti.roundSphereVolume 3 = 2 * Real.pi ^ 2 := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma 3]
  have h2 : (((3 : ℕ) : ℝ) + 1) / 2 = 2 := by norm_num
  rw [h2, Real.Gamma_two, div_one]
  norm_cast

private def e0_3D : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

private lemma e0_3D_norm : ‖e0_3D‖ = 1 := by
  simp [e0_3D]

private lemma cross3_e0_eq_sigmaEndo (y : EuclideanSpace ℝ (Fin 3)) :
    cross3 e0_3D y = sigmaEndo 1 y := by
  ext i
  fin_cases i <;>
    simp [cross3_apply, crossProduct, e0_3D, sigmaEndo_apply]

private def flipZAxis3D : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearEquiv :=
    { toFun := fun x ↦ WithLp.toLp 2 ![-x 0, -x 1, x 2]
      invFun := fun x ↦ WithLp.toLp 2 ![-x 0, -x 1, x 2]
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  norm_map' := fun x ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_three]
    change ‖(WithLp.toLp 2 ![-x 0, -x 1, x 2]).ofLp 0‖ ^ 2 +
        ‖(WithLp.toLp 2 ![-x 0, -x 1, x 2]).ofLp 1‖ ^ 2 +
        ‖(WithLp.toLp 2 ![-x 0, -x 1, x 2]).ofLp 2‖ ^ 2 =
      ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 + ‖x.ofLp 2‖ ^ 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.norm_eq_abs, sq_abs]
    ring

private lemma flipZAxis3D_apply (x : EuclideanSpace ℝ (Fin 3)) :
    flipZAxis3D x = WithLp.toLp 2 ![-x 0, -x 1, x 2] := rfl

private lemma flipZAxis3D_symm : flipZAxis3D.symm = flipZAxis3D := rfl

private lemma flipZAxis3D_e0 : flipZAxis3D e0_3D = -e0_3D := by
  ext i; fin_cases i <;> simp [flipZAxis3D_apply, e0_3D]

private lemma flipZAxis3D_cross3 (a b : EuclideanSpace ℝ (Fin 3)) :
    flipZAxis3D (cross3 a b) = cross3 (flipZAxis3D a) (flipZAxis3D b) := by
  ext i
  fin_cases i <;> simp [flipZAxis3D_apply, cross3_apply, crossProduct] <;> ring

private lemma halfTurnAxis3D_invol (u : EuclideanSpace ℝ (Fin 3)) (hu : u ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (2 * ⟪u, (2 * ⟪u, x⟫_ℝ / ‖u‖ ^ 2) • u - x⟫_ℝ / ‖u‖ ^ 2) • u -
      ((2 * ⟪u, x⟫_ℝ / ‖u‖ ^ 2) • u - x) = x := by
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hinner : ⟪u, (2 * ⟪u, x⟫_ℝ / ‖u‖ ^ 2) • u - x⟫_ℝ = ⟪u, x⟫_ℝ := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hu2]
    ring
  rw [hinner]
  abel

private lemma halfTurnAxis3D_norm (u : EuclideanSpace ℝ (Fin 3)) (hu : u ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ‖(2 * ⟪u, x⟫_ℝ / ‖u‖ ^ 2) • u - x‖ = ‖x‖ := by
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq ((2 * ⟪u, x⟫_ℝ / ‖u‖ ^ 2) • u - x),
    ← real_inner_self_eq_norm_sq x,
    inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq u, real_inner_comm x u]
  field_simp [hu2]
  ring

private def halfTurnAxis3D (u : EuclideanSpace ℝ (Fin 3)) (hu : u ≠ 0) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearEquiv :=
    { toFun := fun x ↦ (2 * ⟪u, x⟫_ℝ / ‖u‖ ^ 2) • u - x
      invFun := fun x ↦ (2 * ⟪u, x⟫_ℝ / ‖u‖ ^ 2) • u - x
      left_inv := fun x ↦ halfTurnAxis3D_invol u hu x
      right_inv := fun x ↦ halfTurnAxis3D_invol u hu x
      map_add' := fun x y ↦ by
        rw [inner_add_right]
        have heq : 2 * (⟪u, x⟫_ℝ + ⟪u, y⟫_ℝ) / ‖u‖ ^ 2 =
            2 * ⟪u, x⟫_ℝ / ‖u‖ ^ 2 + 2 * ⟪u, y⟫_ℝ / ‖u‖ ^ 2 := by ring
        rw [heq, add_smul]
        abel
      map_smul' := fun c x ↦ by
        rw [real_inner_smul_right]
        have heq : 2 * (c * ⟪u, x⟫_ℝ) / ‖u‖ ^ 2 = c * (2 * ⟪u, x⟫_ℝ / ‖u‖ ^ 2) := by ring
        rw [heq, mul_smul, smul_sub]
        rfl }
  norm_map' := fun x ↦ halfTurnAxis3D_norm u hu x

private lemma halfTurnAxis3D_apply (u : EuclideanSpace ℝ (Fin 3)) (hu : u ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    halfTurnAxis3D u hu x = (2 * ⟪u, x⟫_ℝ / ‖u‖ ^ 2) • u - x := rfl

private lemma halfTurnAxis3D_symm (u : EuclideanSpace ℝ (Fin 3)) (hu : u ≠ 0) :
    (halfTurnAxis3D u hu).symm = halfTurnAxis3D u hu := rfl

private lemma halfTurnAxis3D_e0 {w : EuclideanSpace ℝ (Fin 3)} (hw : ‖w‖ = 1)
    (hne : e0_3D + w ≠ 0) :
    halfTurnAxis3D (e0_3D + w) hne e0_3D = w := by
  have hu2_ne : ‖e0_3D + w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  have hu2_eq : ‖e0_3D + w‖ ^ 2 = 2 * (1 + ⟪e0_3D, w⟫_ℝ) := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq e0_3D, real_inner_self_eq_norm_sq w, e0_3D_norm, hw,
      real_inner_comm w e0_3D]
    ring
  have hin : ⟪e0_3D + w, e0_3D⟫_ℝ = 1 + ⟪e0_3D, w⟫_ℝ := by
    rw [inner_add_left, real_inner_self_eq_norm_sq, e0_3D_norm, real_inner_comm w e0_3D]
    ring
  have hc : 2 * ⟪e0_3D + w, e0_3D⟫_ℝ / ‖e0_3D + w‖ ^ 2 = 1 := by
    rw [hin, hu2_eq]
    exact div_self (hu2_eq ▸ hu2_ne)
  rw [halfTurnAxis3D_apply, hc, one_smul, add_sub_cancel_left]

private lemma halfTurnAxis3D_cross3 (u : EuclideanSpace ℝ (Fin 3)) (hu : u ≠ 0)
    (a b : EuclideanSpace ℝ (Fin 3)) :
    halfTurnAxis3D u hu (cross3 a b) =
      cross3 (halfTurnAxis3D u hu a) (halfTurnAxis3D u hu b) := by
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hns : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  have hu2_sum : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 ≠ 0 := hns ▸ hu2
  ext i
  fin_cases i <;>
    · simp only [halfTurnAxis3D_apply, cross3_apply, crossProduct, LinearMap.mk₂_apply,
        PiLp.sub_apply, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, hns]
      simp only [Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hu2_sum]
      ring

/-- Explicit involution in `SO(3)` mapping `e_0` to an arbitrary unit direction `w ∈ S^2`. -/
def rotFromE0 (w : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  if h : w = -e0_3D then flipZAxis3D
  else halfTurnAxis3D (e0_3D + w) fun h0 ↦ h (eq_neg_of_add_eq_zero_right h0)

private lemma rotFromE0_e0 (w : EuclideanSpace ℝ (Fin 3)) (hw : ‖w‖ = 1) :
    rotFromE0 w e0_3D = w := by
  dsimp only [rotFromE0]
  split_ifs with h
  · rw [flipZAxis3D_e0, h]
  · exact halfTurnAxis3D_e0 hw _

private lemma rotFromE0_symm (w : EuclideanSpace ℝ (Fin 3)) :
    (rotFromE0 w).symm = rotFromE0 w := by
  dsimp only [rotFromE0]
  split_ifs
  · exact flipZAxis3D_symm
  · exact halfTurnAxis3D_symm _ _

private lemma rotFromE0_cross3 (w a b : EuclideanSpace ℝ (Fin 3)) :
    rotFromE0 w (cross3 a b) = cross3 (rotFromE0 w a) (rotFromE0 w b) := by
  dsimp only [rotFromE0]
  split_ifs
  · exact flipZAxis3D_cross3 a b
  · exact halfTurnAxis3D_cross3 _ _ a b

private lemma adjoint_orth_eq_symm {d : ℕ}
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    ContinuousLinearMap.adjoint O.toContinuousLinearEquiv.toContinuousLinearMap =
      O.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [← O.inner_map_map u (O.symm v), O.apply_symm_apply]

/-- For every unit vector `w ∈ S^2`, the 3D Loss--Yau potential `lossYauPot3D w` is an
orthogonal pullback of `lydmPotD 1` along `rotFromE0 w`. -/
theorem lossYauPot3D_eq_pullback (w : EuclideanSpace ℝ (Fin 3)) (hw : ‖w‖ = 1) :
    lossYauPot3D w =
      (MobiusTransform.orth (rotFromE0 w).symm).pullbackOneForm (lydmPotD 1) := by
  let O := rotFromE0 w
  have hO_symm : O.symm = O := rotFromE0_symm w
  have hO_e0 : O e0_3D = w := rotFromE0_e0 w hw
  have hO_w : O w = e0_3D := by
    calc
      O w = O (O e0_3D) := by rw [hO_e0]
      _ = O.symm (O e0_3D) := by rw [hO_symm]
      _ = e0_3D := O.symm_apply_apply e0_3D
  ext1 x
  have hfd : fderiv ℝ (MobiusTransform.orth O.symm).eval x =
      O.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    have hev : (MobiusTransform.orth O.symm).eval =
        O.symm.toContinuousLinearEquiv.toContinuousLinearMap := funext (eval_orth _)
    rw [hev, ContinuousLinearMap.fderiv]
  rw [pullbackOneForm_apply, hfd, adjoint_orth_eq_symm, O.symm_symm, eval_orth, hO_symm]
  change lossYauPot3D w x = O (lydmPotD 1 (O x))
  have hnm : ‖O x‖ = ‖x‖ := O.norm_map x
  have hc0 : O x 0 = ⟪x, w⟫_ℝ := by
    have h0 : O x 0 = ⟪O x, e0_3D⟫_ℝ := by
      rw [e0_3D, EuclideanSpace.inner_single_right]; simp
    rw [h0, ← hO_w, O.inner_map_map]
  have hOO : O (O x) = x := by
    calc
      O (O x) = O.symm (O x) := by rw [hO_symm]
      _ = x := O.symm_apply_apply x
  have hcross : O (sigmaEndo 1 (O x)) = cross3 w x := by
    rw [← cross3_e0_eq_sigmaEndo, rotFromE0_cross3, hO_e0, hOO]
  have he0 : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) = e0_3D := rfl
  rw [lossYauPot3D_apply, lydmPotD_def, lydmB_def, hnm, hc0,
    map_smul, map_add, map_add, map_smul, map_smul, map_smul,
    show (((2 * 1 + 1 : ℕ) : ℝ)) = 3 by norm_num, he0, hO_e0, hOO, hcross]

end ArbitraryDirectionLY

/-! ### 2. Main 3D theorem (`thm:main`) and Section 7 product threshold -/

section MainTheoremAndThreshold

/-- **Theorem `thm:main`**: in dimension `d = 3`,
1. For the Dirac Sobolev inequality, `C_s ≤ (18π)^{1/3} < C_s^{LY}` and every Loss--Yau zero-mode
   spinor `psiLY η` (`‖η‖ = 1`) fails to attain `C_s`.
2. For the vector Sobolev inequality, `S ≤ S^T ≤ (8√10 / 7)π < 4π` and
   `C_v ≤ C_v^T ≤ ((8√10 / 7)π)^{2/3} < C_v^{LY}`, with strict Wang--Zhang comparison
   `J_2(A_T) = (40/49)^{2/3} J_2(A_{LY}^+) < J_2(A_{LY}^+)`.
3. For every unit direction `w ∈ S^2`, the entire conformal/gauge orbit
   `{c F^* (lossYauPot3D w) + ∇φ : c ≠ 0, F ∈ Möb(ℝ^3), φ ∈ Ẇ^{1,3}}` attains the constant
   rayleigh quotient `(4π)^{2/3} = C_v^{LY} > C_v`, so no element of any Loss--Yau orbit attains
   `S` or `C_v`. -/
theorem thm_main :
    (sharpDiracConst3D ≤ (18 * Real.pi) ^ (1 / 3 : ℝ) ∧
      (18 * Real.pi) ^ (1 / 3 : ℝ) =
        (8 / (3 * Real.pi)) ^ (1 / 3 : ℝ) * sharpDiracConstLY ∧
      (18 * Real.pi) ^ (1 / 3 : ℝ) < sharpDiracConstLY ∧
      sharpDiracConst3D < sharpDiracConstLY) ∧
    (∀ {η : EuclideanSpace ℂ (Fin 2)}, ‖η‖ = 1 →
      ∀ {Dψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 2)},
        HasWeakDiracDeriv3D (psiLY η) Dψ →
          sharpDiracConst3D < diracQuotient3D (psiLY η) Dψ) ∧
    (sharpCurlS3D ≤ sharpCurlAzimS3D ∧
      sharpCurlAzimS3D ≤ (8 * Real.sqrt 10 / 7) * Real.pi ∧
      (8 * Real.sqrt 10 / 7) * Real.pi < 4 * Real.pi ∧
      sharpCurlConst3D ≤ sharpCurlAzimConst3D ∧
      sharpCurlAzimConst3D ≤ ((8 * Real.sqrt 10 / 7) * Real.pi) ^ (2 / 3 : ℝ) ∧
      ((8 * Real.sqrt 10 / 7) * Real.pi) ^ (2 / 3 : ℝ) =
        2 * (80 * Real.pi ^ 2 / 49) ^ (1 / 3 : ℝ) ∧
      2 * (80 * Real.pi ^ 2 / 49) ^ (1 / 3 : ℝ) =
        2 * (40 / 49 : ℝ) ^ (1 / 3 : ℝ) * TauCeti.roundSphereVolume 3 ^ (1 / 3 : ℝ) ∧
      ((8 * Real.sqrt 10 / 7) * Real.pi) ^ (2 / 3 : ℝ) < sharpCurlConstLY ∧
      InSymmCurlClass3D (trialAzimD 3) ∧
      InSymmCurlClass3D lossYauTwinPlus ∧
      wangZhangJ2 (trialAzimD 3) curlAT3D =
        (40 / 49 : ℝ) ^ (2 / 3 : ℝ) * wangZhangJ2 lossYauTwinPlus curlLYTwinPlus ∧
      wangZhangJ2 (trialAzimD 3) curlAT3D < wangZhangJ2 lossYauTwinPlus curlLYTwinPlus) ∧
    (∀ (w : EuclideanSpace ℝ (Fin 3)), ‖w‖ = 1 →
      ∀ (c : ℝ), c ≠ 0 → ∀ (F : MobiusTransform 3)
        (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
        (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        HasWeakFDerivOn volume ⊤ φ (fun x ↦ innerSL ℝ (G x)) →
        MemLp G 3 volume →
        let A := c • F.pullbackOneForm (lossYauPot3D w) + G
        MemCurlSpace3D A ∧
        (∀ C, HasWeakCurl3D A C →
          MemLp C (ENNReal.ofReal (3 / 2 : ℝ)) volume ∧
          ¬ (C =ᵐ[volume] 0) ∧
          sobolevCurlQuotient3D A C = 4 * Real.pi ∧
          sobolevCurlQuotient3D A C ^ (2 / 3 : ℝ) = sharpCurlConstLY ∧
          sharpCurlS3D < sobolevCurlQuotient3D A C ∧
          sharpCurlConst3D < sobolevCurlQuotient3D A C ^ (2 / 3 : ℝ))) := by
  rcases sharpDiracConst3D_lt_sharpDiracConstLY with ⟨hCs_le, h18_lt, hCs_lt⟩
  rcases sharpCurl3D_bounds_and_wangZhangJ2 with
    ⟨hS_le, hST_le, hlt4pi, hCv_le, hCvT_le, hltCvLY, hWZeq, hWZlt⟩
  rcases curlAzim3D_bound_eq_forms with ⟨hCv_f1, hCv_f2⟩
  refine ⟨⟨hCs_le, eighteen_pi_eq_sharpDiracConstLY, h18_lt, hCs_lt⟩,
    fun hη _ hD ↦ psiLY_nonoptimal hη hD,
    ⟨hS_le, hST_le, hlt4pi, hCv_le, hCvT_le, hCv_f1, hCv_f2, hltCvLY,
      trialAzimD3_exact_values.2.2.2.2.2.2.2.2.2, lossYauTwinPlus_exact_values.2.2.2.2.2.2,
      hWZeq, hWZlt⟩, ?_⟩
  intro w hw c hc F φ G hφ hG A
  let F' : MobiusTransform 3 := (MobiusTransform.orth (rotFromE0 w).symm).comp F
  let A' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    c • F'.pullbackOneForm (lydmPotD 1) + G
  let B' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (AntisymPair 3) :=
    c • F'.pullbackTwoForm (lydmCurl 1)
  have hG3 : MemLp G (ENNReal.ofReal ((2 * 1 + 1 : ℕ) : ℝ)) volume := by
    simpa using hG
  have hvec := (thm_FL_vector_odd (by decide : 1 ≤ 1)).2.2.2.2 c hc F' φ G hφ hG3
  rcases hvec with ⟨hB'_ext, hA'_mem, hB'_mem, hB'_ne, hQ'_eq, hQ'_gt⟩
  have hA_eq_ae : A =ᵐ[volume] A' := by
    dsimp only [A, A']
    rw [lossYauPot3D_eq_pullback w hw]
    have hcomp := pullbackOneForm_comp_ae (by decide : 1 ≤ 3)
      (MobiusTransform.orth (rotFromE0 w).symm) F (lydmPotD 1)
    filter_upwards [hcomp] with x hx
    simp only [F', Pi.add_apply, Pi.smul_apply, hx]
  have hA_mem : MemLp A 3 volume := by
    simpa using hA'_mem.ae_eq hA_eq_ae.symm
  have hC'_mem : MemLp (fun x ↦ curl3DEquiv (B' x)) (ENNReal.ofReal (3 / 2 : ℝ)) volume :=
    (curl3DEquiv.toContinuousLinearEquiv.toContinuousLinearMap).comp_memLp'
      (by simpa using hB'_mem)
  have hC'_weak : HasWeakCurl3D A (fun x ↦ curl3DEquiv (B' x)) := by
    rw [hasWeakCurl3D_def]
    have heq : (fun x ↦ curl3DEquiv.symm (curl3DEquiv (B' x))) = B' := by
      funext x; exact LinearIsometryEquiv.symm_apply_apply _ _
    rw [heq]
    exact hB'_ext.congr_ae hA_eq_ae.symm .rfl
  have hmemCurl : MemCurlSpace3D A :=
    (memCurlSpace3D_def A).mpr ⟨hA_mem, fun x ↦ curl3DEquiv (B' x), hC'_weak, hC'_mem⟩
  refine ⟨hmemCurl, fun C hC ↦ ?_⟩
  have hC_ae : C =ᵐ[volume] (fun x ↦ curl3DEquiv (B' x)) := hC.ae_eq hC'_weak
  have hC_mem : MemLp C (ENNReal.ofReal (3 / 2 : ℝ)) volume := hC'_mem.ae_eq hC_ae.symm
  have hC_ne : ¬ (C =ᵐ[volume] 0) := by
    intro h0
    apply hB'_ne
    filter_upwards [hC_ae, h0] with x hx1 hx2
    have h1 : curl3DEquiv (B' x) = 0 := hx1.symm.trans hx2
    exact curl3DEquiv.injective (by rw [h1, Pi.zero_apply, map_zero])
  have hQ'_4pi : Q_d_v 3 A' B' = 4 * Real.pi := by
    rw [hQ'_eq, (lydm_exact_quotients (by decide : 1 ≤ 1)).2.2.2.2,
      show 2 * 1 + 1 = 3 by norm_num, roundSphereVolume_three]
    have h4 : (2 * ((3 : ℝ) - 1)) ^ ((3 : ℝ) / 4) = (8 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show 2 * ((3 : ℝ) - 1) = 4 by norm_num, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
        show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast 2 2,
        ← Real.rpow_natCast 2 3, ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
      congr 1; norm_num
    rw [Nat.cast_ofNat, h4, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num),
      show (8 : ℝ) * (2 * Real.pi ^ 2) = (4 * Real.pi) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hnorm_C : lpNorm (3 / 2) C = curlNormD 3 B' := by
    have heq : B' =ᵐ[volume] fun x ↦ curl3DEquiv.symm (C x) := by
      filter_upwards [hC_ae] with x hx
      rw [hx, LinearIsometryEquiv.symm_apply_apply]
    rw [curlNormD_def, Nat.cast_ofNat, lpNorm_congr_ae heq,
      lpNorm_curl3DEquiv_symm (3 / 2 : ℝ) hC_mem.aestronglyMeasurable]
  have hgauge_A : gaugeSeminorm 3 3 A = gaugeSeminormD 3 A' := by
    simpa [gaugeSeminormD_def] using gaugeSeminorm_congr_ae hA_eq_ae
  have hQ_4pi : sobolevCurlQuotient3D A C = 4 * Real.pi := by
    rw [sobolevCurlQuotient3D_def, hnorm_C, hgauge_A,
      ← Real.div_rpow (curlNormD_def 3 B' ▸ lpNorm_nonneg _ _)
        (gaugeSeminormD_def 3 A' ▸ gaugeSeminorm_nonneg _ _ _),
      show (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) / 2 by norm_num, ← R_d_v_def, ← Q_d_v_def, hQ'_4pi]
  have hCvLY_eq : (4 * Real.pi) ^ (2 / 3 : ℝ) = sharpCurlConstLY := by
    rw [sharpCurlConstLY_def, roundSphereVolume_three]
    have h2 : (2 : ℝ) = (8 : ℝ) ^ (1 / 3 : ℝ) := by
      have hsq : (2 : ℝ) ^ (3 : ℕ) = 8 := by norm_num
      rw [← hsq, ← Real.rpow_natCast (2 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    nth_rw 2 [h2]
    rw [← Real.mul_rpow (by norm_num) (by positivity),
      show (8 : ℝ) * (2 * Real.pi ^ 2) = (4 * Real.pi) ^ 2 by ring,
      ← Real.rpow_natCast (4 * Real.pi) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  have hS_lt : sharpCurlS3D < sobolevCurlQuotient3D A C := by
    rcases sharpCurl3D_bounds_and_wangZhangJ2 with ⟨h1, h2, h3, _⟩
    rw [hQ_4pi]
    exact (h1.trans h2).trans_lt h3
  have hCv_lt : sharpCurlConst3D < sobolevCurlQuotient3D A C ^ (2 / 3 : ℝ) := by
    rcases sharpCurl3D_bounds_and_wangZhangJ2 with ⟨_, _, _, h1, h2, h3, _⟩
    rw [hQ_4pi, hCvLY_eq]
    exact (h1.trans h2).trans_lt h3
  exact ⟨hC_mem, hC_ne, hQ_4pi, by rw [hQ_4pi, hCvLY_eq], hS_lt, hCv_lt⟩

/-- Negative answer to Wang--Zhang's Question 1.2 (`question:WZ-symmetric`): both `A_T` and
`A_{LY}^+` lie in the `SO(2)`-symmetric class `Y^G` (`InSymmCurlClass3D`), and
`J_2(A_T) = (40/49)^{2/3} J_2(A_{LY}^+) < J_2(A_{LY}^+)`. -/
theorem question_WZ_symmetric_neg :
    InSymmCurlClass3D (trialAzimD 3) ∧
    InSymmCurlClass3D lossYauTwinPlus ∧
    HasWeakCurl3D (trialAzimD 3) curlAT3D ∧
    HasWeakCurl3D lossYauTwinPlus curlLYTwinPlus ∧
    wangZhangJ2 (trialAzimD 3) curlAT3D =
      (40 / 49 : ℝ) ^ (2 / 3 : ℝ) * wangZhangJ2 lossYauTwinPlus curlLYTwinPlus ∧
    wangZhangJ2 (trialAzimD 3) curlAT3D < wangZhangJ2 lossYauTwinPlus curlLYTwinPlus :=
  ⟨trialAzimD3_exact_values.2.2.2.2.2.2.2.2.2, lossYauTwinPlus_exact_values.2.2.2.2.2.2,
    trialAzimD3_exact_values.2.2.1, lossYauTwinPlus_exact_values.2.2.1,
    sharpCurl3D_bounds_and_wangZhangJ2.2.2.2.2.2.2.1,
    sharpCurl3D_bounds_and_wangZhangJ2.2.2.2.2.2.2.2⟩

/-- **Section 7 product threshold**: while the Loss--Yau candidates match the scalar threshold
`C_s^{LY} C_v^{LY} = 4 S_3`, the true sharp constants satisfy the strict gap
`C_s C_v ≤ (18π)^{1/3} ((8√10 / 7) π)^{2/3} = 2 (1440 π^3 / 49)^{1/3} =`
`(320 / (147 π))^{1/3} (3 |S^3|^{2/3}) < 4 S_3`. -/
theorem sharpDiracConst3D_mul_sharpCurlConst3D_lt_four_sharpScalarSobolev3D :
    sharpDiracConstLY * sharpCurlConstLY = 4 * sharpScalarSobolev3D ∧
    (18 * Real.pi) ^ (1 / 3 : ℝ) * ((8 * Real.sqrt 10 / 7) * Real.pi) ^ (2 / 3 : ℝ) =
      2 * (1440 * Real.pi ^ 3 / 49) ^ (1 / 3 : ℝ) ∧
    2 * (1440 * Real.pi ^ 3 / 49) ^ (1 / 3 : ℝ) =
      (320 / (147 * Real.pi)) ^ (1 / 3 : ℝ) * (3 * TauCeti.roundSphereVolume 3 ^ (2 / 3 : ℝ)) ∧
    sharpDiracConst3D * sharpCurlConst3D ≤
      (18 * Real.pi) ^ (1 / 3 : ℝ) * ((8 * Real.sqrt 10 / 7) * Real.pi) ^ (2 / 3 : ℝ) ∧
    (18 * Real.pi) ^ (1 / 3 : ℝ) * ((8 * Real.sqrt 10 / 7) * Real.pi) ^ (2 / 3 : ℝ) <
      4 * sharpScalarSobolev3D ∧
    sharpDiracConst3D * sharpCurlConst3D < 4 * sharpScalarSobolev3D := by
  have hLY : sharpDiracConstLY * sharpCurlConstLY = 4 * sharpScalarSobolev3D := by
    rw [sharpDiracConstLY_def, sharpCurlConstLY_def, sharpScalarSobolev3D_def,
      show (3 / 2 : ℝ) * TauCeti.roundSphereVolume 3 ^ (1 / 3 : ℝ) *
        (2 * TauCeti.roundSphereVolume 3 ^ (1 / 3 : ℝ)) =
        3 * (TauCeti.roundSphereVolume 3 ^ (1 / 3 : ℝ) *
          TauCeti.roundSphereVolume 3 ^ (1 / 3 : ℝ)) by ring,
      ← Real.rpow_add (TauCeti.roundSphereVolume_pos 3),
      show (1 / 3 : ℝ) + (1 / 3 : ℝ) = 2 / 3 by norm_num]
    ring
  have hCs_nn : 0 ≤ sharpDiracConst3D := by
    rw [sharpDiracConst3D_def]
    refine Real.sInf_nonneg fun r ⟨_, _, _, _, _, _, hr⟩ ↦ ?_
    rw [hr, diracQuotient3D_def]
    exact div_nonneg (lpNorm_nonneg _ _) (lpNorm_nonneg _ _)
  have hCv_nn : 0 ≤ sharpCurlConst3D := by
    rw [sharpCurlConst3D_def, sharpCurlS3D_def]
    refine Real.rpow_nonneg (Real.sInf_nonneg ?_) _
    rintro r ⟨_, _, _, _, _, _, hr⟩
    rw [hr, sobolevCurlQuotient3D_def]
    exact div_nonneg (Real.rpow_nonneg (lpNorm_nonneg _ _) _)
      (Real.rpow_nonneg (gaugeSeminorm_nonneg _ _ _) _)
  have hCs_le : sharpDiracConst3D ≤ (18 * Real.pi) ^ (1 / 3 : ℝ) :=
    sharpDiracConst3D_lt_sharpDiracConstLY.1
  have hCv_le : sharpCurlConst3D ≤ ((8 * Real.sqrt 10 / 7) * Real.pi) ^ (2 / 3 : ℝ) := by
    rcases sharpCurl3D_bounds_and_wangZhangJ2 with ⟨_, _, _, h1, h2, _⟩
    exact h1.trans h2
  have hle : sharpDiracConst3D * sharpCurlConst3D ≤
      (18 * Real.pi) ^ (1 / 3 : ℝ) * ((8 * Real.sqrt 10 / 7) * Real.pi) ^ (2 / 3 : ℝ) :=
    mul_le_mul hCs_le hCv_le hCv_nn (by positivity)
  have hcube1 : ((18 * Real.pi) ^ (1 / 3 : ℝ) *
      ((8 * Real.sqrt 10 / 7) * Real.pi) ^ (2 / 3 : ℝ)) ^ 3 =
      (11520 / 49 : ℝ) * Real.pi ^ 3 := by
    rw [mul_pow, ← Real.rpow_natCast ((18 * Real.pi) ^ (1 / 3 : ℝ)) 3,
      ← Real.rpow_mul (by positivity),
      show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one,
      ← Real.rpow_natCast (((8 * Real.sqrt 10 / 7) * Real.pi) ^ (2 / 3 : ℝ)) 3,
      ← Real.rpow_mul (by positivity),
      show (2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hcube_mid : (2 * (1440 * Real.pi ^ 3 / 49) ^ (1 / 3 : ℝ)) ^ 3 =
      (11520 / 49 : ℝ) * Real.pi ^ 3 := by
    rw [mul_pow, ← Real.rpow_natCast ((1440 * Real.pi ^ 3 / 49) ^ (1 / 3 : ℝ)) 3,
      ← Real.rpow_mul (by positivity),
      show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    ring
  have hform1 : (18 * Real.pi) ^ (1 / 3 : ℝ) * ((8 * Real.sqrt 10 / 7) * Real.pi) ^ (2 / 3 : ℝ) =
      2 * (1440 * Real.pi ^ 3 / 49) ^ (1 / 3 : ℝ) :=
    (pow_left_inj₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).1
      (hcube1.trans hcube_mid.symm)
  have hform2 : 2 * (1440 * Real.pi ^ 3 / 49) ^ (1 / 3 : ℝ) =
      (320 / (147 * Real.pi)) ^ (1 / 3 : ℝ) * (3 * TauCeti.roundSphereVolume 3 ^ (2 / 3 : ℝ)) := by
    have hcube_rhs : ((320 / (147 * Real.pi)) ^ (1 / 3 : ℝ) *
        (3 * TauCeti.roundSphereVolume 3 ^ (2 / 3 : ℝ))) ^ 3 =
        (11520 / 49 : ℝ) * Real.pi ^ 3 := by
      rw [roundSphereVolume_three, mul_pow,
        ← Real.rpow_natCast ((320 / (147 * Real.pi)) ^ (1 / 3 : ℝ)) 3,
        ← Real.rpow_mul (by positivity),
        show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one,
        mul_pow, ← Real.rpow_natCast ((2 * Real.pi ^ 2) ^ (2 / 3 : ℝ)) 3,
        ← Real.rpow_mul (by positivity),
        show (2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      have hpine : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpine]; ring
    exact (pow_left_inj₀ (by positivity)
      (by rw [roundSphereVolume_three]; positivity) (by decide : 3 ≠ 0)).1
      (hcube_mid.trans hcube_rhs.symm)
  have hlt : (18 * Real.pi) ^ (1 / 3 : ℝ) * ((8 * Real.sqrt 10 / 7) * Real.pi) ^ (2 / 3 : ℝ) <
      4 * sharpScalarSobolev3D := by
    have h4S : 4 * sharpScalarSobolev3D = 3 * (2 * Real.pi ^ 2) ^ (2 / 3 : ℝ) := by
      rw [sharpScalarSobolev3D_def, roundSphereVolume_three]
      ring
    have hcube2 : (4 * sharpScalarSobolev3D) ^ 3 = 108 * Real.pi ^ 4 := by
      rw [h4S, mul_pow, ← Real.rpow_natCast ((2 * Real.pi ^ 2) ^ (2 / 3 : ℝ)) 3,
        ← Real.rpow_mul (by positivity),
        show (2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      ring
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi3_pos : 0 < Real.pi ^ 3 := pow_pos Real.pi_pos 3
    have hcube_lt : (11520 / 49 : ℝ) * Real.pi ^ 3 < 108 * Real.pi ^ 4 := by
      calc
        (11520 / 49 : ℝ) * Real.pi ^ 3
          < 324 * Real.pi ^ 3 := by nlinarith
        _ < 108 * Real.pi * Real.pi ^ 3 := by
            nlinarith
        _ = 108 * Real.pi ^ 4 := by ring
    rw [← hcube1, ← hcube2] at hcube_lt
    exact lt_of_pow_lt_pow_left₀ 3 (h4S ▸ by positivity) hcube_lt
  exact ⟨hLY, hform1, hform2, hle, hlt, hle.trans_lt hlt⟩

end MainTheoremAndThreshold

end Papers.arxiv_2610_15787
