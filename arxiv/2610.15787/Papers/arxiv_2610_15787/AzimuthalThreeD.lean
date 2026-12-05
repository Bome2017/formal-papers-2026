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

public import Papers.arxiv_2610_15787.VectorAllDim

import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# 3D Azimuthal Trial Field, Reflected Twin Loss--Yau Potentials, and Symmetry Comparisons

This module formalizes Sections 2 and 6 of `arXiv:2610.15787` (`Frank_Loss_conjectures17.tex`) for
the 3D vector Sobolev inequality:
1. Reflected twin Loss--Yau potentials `lossYauTwinPlus` and `lossYauTwinMinus` (`A_{LY}^±`)
   along `e_3` (`e2_3D`), the reflection pullback `A_{LY}^- = -P^* A_{LY}^+`, and the algebraic
   superposition `trialAzimD 3 = (1/4) (A_{LY}^+ - A_{LY}^-)` (`eq:AT-reflected-twin`).
2. `SO(2)` axis-rotation equivariance (`rotAct_cross3`, `IsAxisInvariant3D`), azimuthal
   membership (`IsAzimuthal3D`), and membership of both `trialAzimD 3` and `lossYauTwinPlus` in
   the Wang--Zhang symmetric class `InSymmCurlClass3D`.
3. Exact 3D norms, sharp curl quotient `Q(A_T) = (8√10 / 7)π < 4π`, and Wang--Zhang gauge
   quotient comparison `J_2(A_T) = (40 / 49)^{2/3} J_2(A_{LY}^+) < J_2(A_{LY}^+)`
   (`question:WZ-symmetric`).

## Source correspondence

* `Frank_Loss_conjectures17.tex`:
  - Section 2 (lines 322--560): `lossYauTwinPlus`, `lossYauTwinMinus`, `eq:AT-reflected-twin`,
    `curlAT3D`, `lpNorm 3 (trialAzimD 3) ^ 3 = 27 π^2 / 80`,
    `lpNorm (3/2) curlAT3D = 6 (π^2 / 7)^{2/3}`, `sobolevCurlQuotient3D (trialAzimD 3) curlAT3D`.
  - Section 6 (lines 1385--1450): `IsAxisInvariant3D`, `InSymmCurlClass3D`,
    `wangZhangJ2` comparison, and `question:WZ-symmetric`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_15787

open Filter MeasureTheory Module Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix Real

/-! ### 1. Reflected twin Loss--Yau potentials `A_{LY}^±` and `A_T` decomposition -/

section ReflectedTwin

private lemma roundSphereVolume_three : TauCeti.roundSphereVolume 3 = 2 * Real.pi ^ 2 := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma 3]
  have h2 : (((3 : ℕ) : ℝ) + 1) / 2 = 2 := by norm_num
  rw [h2, Real.Gamma_two, div_one]
  norm_cast

/-- The third standard unit vector `e_3` in `ℝ^3` (`0`-indexed coordinate `2`). -/
def e2_3D : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-- Unfolding of `e2_3D`. -/
@[simp] theorem e2_3D_apply :
    e2_3D = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  rw [e2_3D]

/-- The positive `e_3`-oriented Loss--Yau potential `A_{LY}^+(x) = lossYauPot3D e_3 x`. -/
def lossYauTwinPlus (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  lossYauPot3D e2_3D x

/-- Unfolding of `lossYauTwinPlus`. -/
@[simp] theorem lossYauTwinPlus_apply (x : EuclideanSpace ℝ (Fin 3)) :
    lossYauTwinPlus x = lossYauPot3D e2_3D x := by
  rw [lossYauTwinPlus]

/-- The antipodal/reflected twin Loss--Yau potential `A_{LY}^-(x) = lossYauPot3D e_3 (-x)`. -/
def lossYauTwinMinus (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  lossYauPot3D e2_3D (-x)

/-- Unfolding of `lossYauTwinMinus`. -/
@[simp] theorem lossYauTwinMinus_apply (x : EuclideanSpace ℝ (Fin 3)) :
    lossYauTwinMinus x = lossYauPot3D e2_3D (-x) := by
  rw [lossYauTwinMinus]

/-- The reflection `P(x_0, x_1, x_2) = (x_0, x_1, -x_2)` across the equatorial plane `{x_2 = 0}`. -/
def reflectZ3D : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearEquiv :=
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0, x 1, -x 2]
      invFun := fun x ↦ WithLp.toLp 2 ![x 0, x 1, -x 2]
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  norm_map' := fun x ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]

@[simp] theorem reflectZ3D_apply (x : EuclideanSpace ℝ (Fin 3)) :
    reflectZ3D x = WithLp.toLp 2 ![x 0, x 1, -x 2] := by
  rw [reflectZ3D]; rfl

@[simp] theorem reflectZ3D_symm : reflectZ3D.symm = reflectZ3D := by
  ext1 x
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext i
  fin_cases i <;> simp [reflectZ3D_apply]

private lemma adjoint_orth_eq {d : ℕ}
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    ContinuousLinearMap.adjoint O.toContinuousLinearEquiv.toContinuousLinearMap =
      O.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [← O.inner_map_map u (O.symm v), O.apply_symm_apply]

/-- Reflection pullback identity `A_{LY}^- = -(P^* A_{LY}^+)` (`eq:AT-reflected-twin`). -/
theorem lossYauTwinMinus_eq_neg_pullback (x : EuclideanSpace ℝ (Fin 3)) :
    lossYauTwinMinus x =
      -((MobiusTransform.orth reflectZ3D).pullbackOneForm lossYauTwinPlus x) := by
  have hfd : fderiv ℝ (MobiusTransform.orth reflectZ3D).eval x =
      reflectZ3D.toContinuousLinearEquiv.toContinuousLinearMap := by
    have hev : (MobiusTransform.orth reflectZ3D).eval =
        reflectZ3D.toContinuousLinearEquiv.toContinuousLinearMap := funext (eval_orth reflectZ3D)
    rw [hev, ContinuousLinearMap.fderiv]
  rw [pullbackOneForm_apply, hfd, adjoint_orth_eq, eval_orth, reflectZ3D_symm]
  change lossYauPot3D e2_3D (-x) = -(reflectZ3D (lossYauPot3D e2_3D (reflectZ3D x)))
  have hnorm : ‖reflectZ3D x‖ = ‖x‖ := reflectZ3D.norm_map x
  rw [lossYauPot3D_apply, lossYauPot3D_apply, norm_neg, hnorm]
  ext i
  fin_cases i <;>
    simp [reflectZ3D_apply, cross3_apply, crossProduct, e2_3D_apply, PiLp.inner_apply] <;> ring

/-- Algebraic reflected-twin decomposition `A_T = (1 / 4) (A_{LY}^+ - A_{LY}^-)`
(`eq:AT-reflected-twin`). -/
theorem trialAzimD3_eq_quarter_sub_twin (x : EuclideanSpace ℝ (Fin 3)) :
    trialAzimD 3 x = (1 / 4 : ℝ) • (lossYauTwinPlus x - lossYauTwinMinus x) := by
  ext i
  fin_cases i <;>
    simp [trialAzimD_def, azimBasisVec_apply, lossYauTwinPlus_apply, lossYauTwinMinus_apply,
      lossYauPot3D_apply, cross3_apply, crossProduct, e2_3D_apply, PiLp.inner_apply] <;> ring

/-- Direct relationship `azimBasisVec 3 x = azimVec x`. -/
theorem azimBasisVec3_eq_azimVec (x : EuclideanSpace ℝ (Fin 3)) :
    azimBasisVec 3 x = azimVec x := by
  ext i; fin_cases i <;> simp [azimBasisVec_apply, azimVec_apply]

/-- Direct relationship `trialAzimD 3 x = (3 / (1 + ‖x‖^2)^2) • azimVec x`. -/
theorem trialAzimD3_eq_azimVec (x : EuclideanSpace ℝ (Fin 3)) :
    trialAzimD 3 x = (3 / (1 + ‖x‖ ^ 2) ^ 2) • azimVec x := by
  rw [trialAzimD_def, azimBasisVec3_eq_azimVec]
  norm_num

end ReflectedTwin

/-! ### 2. Curl `∇ × A_T`, `SO(2)` symmetry, and Wang--Zhang `J_2` comparison -/

section SymmetryAndCurl3D

/-- Explicit 3D curl field `curlAT3D = ∇ × A_T = curl3DEquiv (trialAzimExtDeriv 3)`. -/
def curlAT3D (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  curl3DEquiv (trialAzimExtDeriv 3 x)

/-- Unfolding of `curlAT3D`. -/
theorem curlAT3D_def (x : EuclideanSpace ℝ (Fin 3)) :
    curlAT3D x = curl3DEquiv (trialAzimExtDeriv 3 x) := by
  rw [curlAT3D]

/-- Explicit coordinate formula for `curlAT3D`:
`(12 x_0 x_2 / s^3, 12 x_1 x_2 / s^3, 6 (1 + x_2^2 - x_0^2 - x_1^2) / s^3)`. -/
theorem curlAT3D_formula (x : EuclideanSpace ℝ (Fin 3)) :
    curlAT3D x = WithLp.toLp 2
      ![(12 * x 0 * x 2) / (1 + ‖x‖ ^ 2) ^ 3,
        (12 * x 1 * x 2) / (1 + ‖x‖ ^ 2) ^ 3,
        (6 * (1 + x 2 ^ 2 - x 0 ^ 2 - x 1 ^ 2)) / (1 + ‖x‖ ^ 2) ^ 3] := by
  have hns : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
  rw [curlAT3D_def, curl3DEquiv_apply]
  ext i
  fin_cases i <;>
    simp [trialAzimExtDeriv_apply, rhoSq_of_two_le, hns] <;> ring

/-- Weak 3D curl relation `HasWeakCurl3D (trialAzimD 3) curlAT3D`. -/
theorem hasWeakCurl3D_trialAzimD :
    HasWeakCurl3D (trialAzimD 3) curlAT3D := by
  rw [hasWeakCurl3D_def]
  have heq : (fun x ↦ curl3DEquiv.symm (curlAT3D x)) = trialAzimExtDeriv 3 := by
    funext x; rw [curlAT3D_def, LinearIsometryEquiv.symm_apply_apply]
  rw [heq]
  exact hasWeakExtDeriv_trialAzimD (by decide : 2 ≤ 3)

/-- Membership `trialAzimD 3 ∈ IsAzimuthal3D` (`T`). -/
theorem isAzimuthal3D_trialAzimD : IsAzimuthal3D (trialAzimD 3) := by
  rw [isAzimuthal3D_def]
  refine ⟨fun p ↦ 3 * p.1 / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 2, ae_of_all _ fun x hρ ↦ ?_⟩
  have hns : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
  have hsq : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ^ 2 = x 0 ^ 2 + x 1 ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [trialAzimD3_eq_azimVec, hns]
  dsimp only
  rw [hsq]
  congr 1
  field_simp [hρ]
  ring

private lemma rotAct_inv_matrix (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ((R⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
  have h1 : ((R⁻¹ : _) : Matrix (Fin 3) (Fin 3) ℝ) * (R : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    congrArg Subtype.val (inv_mul_cancel R)
  have h2 : (R : Matrix (Fin 3) (Fin 3) ℝ) * (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1
      (Matrix.mem_specialOrthogonalGroup_iff.1 R.2).1
  calc
    ((R⁻¹ : _) : Matrix (Fin 3) (Fin 3) ℝ)
      = ((R⁻¹ : _) : Matrix (Fin 3) (Fin 3) ℝ) *
          ((R : Matrix (Fin 3) (Fin 3) ℝ) * (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) := by
          rw [h2, Matrix.mul_one]
    _ = (((R⁻¹ : _) : Matrix (Fin 3) (Fin 3) ℝ) * (R : Matrix (Fin 3) (Fin 3) ℝ)) *
          (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := (Matrix.mul_assoc _ _ _).symm
    _ = (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by rw [h1, Matrix.one_mul]

/-- `rotAct R` is orthogonal: preserves inner products and norms, and `R⁻¹` is its inverse. -/
theorem rotAct_mul_inv (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    rotAct R (rotAct R⁻¹ x) = x := by
  have h1 : (R : Matrix (Fin 3) (Fin 3) ℝ) *
      ((R⁻¹ : _) : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    congrArg Subtype.val (mul_inv_cancel R)
  ext i
  simp only [rotAct_apply, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]

theorem rotAct_inv_mul (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    rotAct R⁻¹ (rotAct R x) = x := by
  have h1 : ((R⁻¹ : _) : Matrix (Fin 3) (Fin 3) ℝ) *
      (R : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    congrArg Subtype.val (inv_mul_cancel R)
  ext i
  simp only [rotAct_apply, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]

theorem rotAct_inner (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪rotAct R u, rotAct R v⟫_ℝ = ⟪u, v⟫_ℝ := by
  have h1 : (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (R : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    rw [← rotAct_inv_matrix R]
    exact congrArg Subtype.val (inv_mul_cancel R)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, rotAct_apply]
  change ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v.ofLp) ⬝ᵥ
      ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u.ofLp) = v.ofLp ⬝ᵥ u.ofLp
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, h1, Matrix.vecMul_one]

theorem rotAct_norm (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ‖rotAct R x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, rotAct_inner]

private lemma inner_cross3_eq_det (w u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪w, cross3 u v⟫_ℝ = (Matrix.of ![w.ofLp, u.ofLp, v.ofLp]).det := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, cross3_apply,
    crossProduct, LinearMap.mk₂_apply, Matrix.det_fin_three, Fin.sum_univ_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Orientation-preserving equivariance of the 3D cross product under `SO(3)`. -/
theorem rotAct_cross3 (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    rotAct R (cross3 u v) = cross3 (rotAct R u) (rotAct R v) := by
  refine ext_inner_left ℝ fun w ↦ ?_
  let z := rotAct R⁻¹ w
  have hw : w = rotAct R z := (rotAct_mul_inv R w).symm
  have hdetR : (R : Matrix (Fin 3) (Fin 3) ℝ).det = 1 :=
    (Matrix.mem_specialOrthogonalGroup_iff.1 R.2).2
  have hmat : Matrix.of ![w.ofLp, (rotAct R u).ofLp, (rotAct R v).ofLp] =
      Matrix.of ![z.ofLp, u.ofLp, v.ofLp] * (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
    ext i j
    rw [hw]
    fin_cases i <;>
      simp [Matrix.mul_apply, rotAct_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        mul_comm]
  rw [hw, rotAct_inner, inner_cross3_eq_det, ← hw, inner_cross3_eq_det, hmat, Matrix.det_mul,
    Matrix.det_transpose, hdetR, mul_one]

private lemma rotAct_e2_of_mem_axisRotGroup {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hR : R ∈ axisRotGroup) : rotAct R e2_3D = e2_3D := by
  ext i
  have h := congrFun ((mem_axisRotGroup_iff R).1 hR) i
  simpa [rotAct_apply, e2_3D_apply, Pi.single_apply] using h

private lemma rotAct_smul (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (s : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    rotAct R (s • v) = s • rotAct R v := by
  ext i; simp [rotAct_apply, Matrix.mulVec_smul]

private lemma rotAct_neg (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    rotAct R (-v) = -rotAct R v := by
  ext i; simp [rotAct_apply, Matrix.mulVec_neg]

private lemma rotAct_add3 (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (a b c : ℝ) (u v w : EuclideanSpace ℝ (Fin 3)) :
    rotAct R (a • u + b • v + c • w) =
      a • rotAct R u + b • rotAct R v + c • rotAct R w := by
  ext i; simp [rotAct_apply, Matrix.mulVec_add, Matrix.mulVec_smul]

/-- Axisymmetry (`eq:AT-equivariance`): `trialAzimD 3` is `G`-invariant (`IsAxisInvariant3D`). -/
theorem isAxisInvariant3D_trialAzimD : IsAxisInvariant3D (trialAzimD 3) := by
  rw [isAxisInvariant3D_def]
  intro R hR
  refine ae_of_all _ fun x ↦ ?_
  have hRe2 := rotAct_e2_of_mem_axisRotGroup hR
  have haz : ∀ y : EuclideanSpace ℝ (Fin 3), azimVec y = cross3 e2_3D y := fun y ↦ by
    ext i; fin_cases i <;> simp [azimVec_apply, cross3_apply, crossProduct, e2_3D_apply]
  rw [rotActField_apply, trialAzimD3_eq_azimVec, trialAzimD3_eq_azimVec, rotAct_smul,
    rotAct_norm R⁻¹ x, haz (rotAct R⁻¹ x), rotAct_cross3, hRe2, rotAct_mul_inv, haz x]

/-- Axisymmetry (`eq:LY-equivariance`): `lossYauTwinPlus` is `G`-invariant. -/
theorem isAxisInvariant3D_lossYauTwinPlus : IsAxisInvariant3D lossYauTwinPlus := by
  rw [isAxisInvariant3D_def]
  intro R hR
  refine ae_of_all _ fun x ↦ ?_
  have hRe2 := rotAct_e2_of_mem_axisRotGroup hR
  have hin : ⟪rotAct R⁻¹ x, e2_3D⟫_ℝ = ⟪x, e2_3D⟫_ℝ := by
    rw [← rotAct_inner R (rotAct R⁻¹ x) e2_3D, rotAct_mul_inv, hRe2]
  rw [rotActField_apply, lossYauTwinPlus_apply, lossYauTwinPlus_apply, lossYauPot3D_apply,
    lossYauPot3D_apply, rotAct_smul, rotAct_norm R⁻¹ x, hin, rotAct_add3, hRe2,
    rotAct_mul_inv, rotAct_cross3, hRe2, rotAct_mul_inv]

/-- `lossYauTwinMinus` is also `G`-invariant (`IsAxisInvariant3D`). -/
theorem isAxisInvariant3D_lossYauTwinMinus : IsAxisInvariant3D lossYauTwinMinus := by
  rw [isAxisInvariant3D_def]
  intro R hR
  refine ae_of_all _ fun x ↦ ?_
  have hRe2 := rotAct_e2_of_mem_axisRotGroup hR
  have hnm : ‖-(rotAct R⁻¹ x)‖ = ‖-x‖ := by rw [norm_neg, norm_neg, rotAct_norm]
  have hin : ⟪-(rotAct R⁻¹ x), e2_3D⟫_ℝ = ⟪-x, e2_3D⟫_ℝ := by
    rw [inner_neg_left, inner_neg_left, ← rotAct_inner R (rotAct R⁻¹ x) e2_3D,
      rotAct_mul_inv, hRe2]
  rw [rotActField_apply, lossYauTwinMinus_apply, lossYauTwinMinus_apply, lossYauPot3D_apply,
    lossYauPot3D_apply, rotAct_smul, hnm, hin, rotAct_add3, hRe2, rotAct_neg, rotAct_mul_inv,
    rotAct_cross3, hRe2, rotAct_neg, rotAct_mul_inv]

/-- Cyclic coordinate rotation `e_0 ↦ e_2, e_1 ↦ e_0, e_2 ↦ e_1`
(`(x_0, x_1, x_2) ↦ (x_1, x_2, x_0)`). -/
def cycRot3D : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearEquiv :=
    { toFun := fun x ↦ WithLp.toLp 2 ![x 1, x 2, x 0]
      invFun := fun x ↦ WithLp.toLp 2 ![x 2, x 0, x 1]
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  norm_map' := fun x ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_three]
    change ‖(WithLp.toLp 2 ![x 1, x 2, x 0]).ofLp 0‖ ^ 2 +
        ‖(WithLp.toLp 2 ![x 1, x 2, x 0]).ofLp 1‖ ^ 2 +
        ‖(WithLp.toLp 2 ![x 1, x 2, x 0]).ofLp 2‖ ^ 2 =
      ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 + ‖x.ofLp 2‖ ^ 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.norm_eq_abs, sq_abs]
    ring

@[simp] theorem cycRot3D_apply (x : EuclideanSpace ℝ (Fin 3)) :
    cycRot3D x = WithLp.toLp 2 ![x 1, x 2, x 0] := by
  rw [cycRot3D]; rfl

@[simp] theorem cycRot3D_symm_apply (x : EuclideanSpace ℝ (Fin 3)) :
    cycRot3D.symm x = WithLp.toLp 2 ![x 2, x 0, x 1] := by
  rw [cycRot3D]; rfl

/-- `lossYauTwinPlus` is the orthogonal pullback `(cycRot3D.symm)^* (lydmPotD 1)`. -/
theorem lossYauTwinPlus_eq_pullback :
    lossYauTwinPlus = (MobiusTransform.orth cycRot3D.symm).pullbackOneForm (lydmPotD 1) := by
  ext x i
  have hfd : fderiv ℝ (MobiusTransform.orth cycRot3D.symm).eval x =
      cycRot3D.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    have hev : (MobiusTransform.orth cycRot3D.symm).eval =
        cycRot3D.symm.toContinuousLinearEquiv.toContinuousLinearMap := funext (eval_orth _)
    rw [hev, ContinuousLinearMap.fderiv]
  rw [pullbackOneForm_apply, hfd, adjoint_orth_eq, cycRot3D.symm_symm, eval_orth]
  change lossYauPot3D e2_3D x i = (cycRot3D (lydmPotD 1 (cycRot3D.symm x))) i
  have hnm : ‖cycRot3D.symm x‖ = ‖x‖ := cycRot3D.symm.norm_map x
  rw [lossYauPot3D_apply, lydmPotD_def, lydmB_def, hnm]
  fin_cases i <;>
    simp [sigmaEndo_apply, cycRot3D_apply, cycRot3D_symm_apply, cross3_apply, crossProduct,
      e2_3D_apply, PiLp.inner_apply]

/-- The 3D curl of `lossYauTwinPlus`, defined via `cycRot3D.symm` pullback of `lydmCurl 1`. -/
def curlLYTwinPlus (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  curl3DEquiv ((MobiusTransform.orth cycRot3D.symm).pullbackTwoForm (lydmCurl 1) x)

theorem curlLYTwinPlus_def (x : EuclideanSpace ℝ (Fin 3)) :
    curlLYTwinPlus x =
      curl3DEquiv ((MobiusTransform.orth cycRot3D.symm).pullbackTwoForm (lydmCurl 1) x) := by
  rw [curlLYTwinPlus]

/-- Exact 3D norms and Rayleigh quotient of `trialAzimD 3` and `curlAT3D`. -/
theorem trialAzimD3_exact_values :
    MemLp (trialAzimD 3) 3 volume ∧
      MemLp curlAT3D (ENNReal.ofReal (3 / 2 : ℝ)) volume ∧
      HasWeakCurl3D (trialAzimD 3) curlAT3D ∧
      ¬ (curlAT3D =ᵐ[volume] 0) ∧
      lpNorm 3 (trialAzimD 3) ^ 3 = 27 * Real.pi ^ 2 / 80 ∧
      gaugeSeminorm 3 3 (trialAzimD 3) = lpNorm 3 (trialAzimD 3) ∧
      lpNorm (3 / 2) curlAT3D ^ (3 / 2 : ℝ) = 6 * Real.sqrt 6 * Real.pi ^ 2 / 7 ∧
      lpNorm (3 / 2) curlAT3D = 6 * (Real.pi ^ 2 / 7) ^ (2 / 3 : ℝ) ∧
      sobolevCurlQuotient3D (trialAzimD 3) curlAT3D = (8 * Real.sqrt 10 / 7) * Real.pi ∧
      InSymmCurlClass3D (trialAzimD 3) := by
  have hA3 : MemLp (trialAzimD 3) 3 volume := by
    simpa only [show ((3 : ℕ) : ℝ) = (3 : ℝ) from rfl, ENNReal.ofReal_ofNat] using
      memLp_trialAzimD (by decide : 3 ≤ 3)
  have hB_mem : MemLp (trialAzimExtDeriv 3) (ENNReal.ofReal ((3 : ℕ) / 2 : ℝ)) volume :=
    memLp_trialAzimExtDeriv (by decide : 3 ≤ 3)
  have hC_mem : MemLp curlAT3D (ENNReal.ofReal (3 / 2 : ℝ)) volume := by
    have heq : curlAT3D = fun x ↦ curl3DEquiv (trialAzimExtDeriv 3 x) := funext curlAT3D_def
    rw [heq]
    exact (curl3DEquiv.toContinuousLinearEquiv.toContinuousLinearMap).comp_memLp'
      (by simpa using hB_mem)
  have hweak := hasWeakCurl3D_trialAzimD
  have hne : ¬ (curlAT3D =ᵐ[volume] 0) := by
    intro h0
    apply trialAzimExtDeriv_not_ae_zero (by decide : 3 ≤ 3)
    filter_upwards [h0] with x hx
    exact curl3DEquiv.injective (by simpa [curlAT3D_def] using hx)
  have hS3 : TauCeti.roundSphereVolume 3 = 2 * Real.pi ^ 2 := roundSphereVolume_three
  have hG3 : G_d 3 = 2 / 5 := by
    rw [G_d_def]; norm_num [show (2 * 3).choose 3 = 20 by decide]
  have hb3 : b_d 3 = 4 / 7 := by rw [b_d_def]; norm_num
  have hlp3 : lpNorm 3 (trialAzimD 3) ^ 3 = 27 * Real.pi ^ 2 / 80 := by
    have hr := lpNorm_trialAzimD_rpow (by decide : 3 ≤ 3)
    rw [Real.rpow_natCast, Real.rpow_natCast, Nat.cast_ofNat, hS3, hG3] at hr
    linarith
  have hgauge : gaugeSeminorm 3 3 (trialAzimD 3) = lpNorm 3 (trialAzimD 3) := by
    simpa [gaugeSeminormD_def] using gaugeSeminormD_trialAzimD (by decide : 3 ≤ 3)
  have hcurl_norm : lpNorm (3 / 2) curlAT3D = lpNorm (3 / 2) (trialAzimExtDeriv 3) := by
    have heq : trialAzimExtDeriv 3 = fun x ↦ curl3DEquiv.symm (curlAT3D x) := by
      funext x; rw [curlAT3D_def, LinearIsometryEquiv.symm_apply_apply]
    rw [heq]
    exact (lpNorm_curl3DEquiv_symm (3 / 2 : ℝ) hC_mem.aestronglyMeasurable).symm
  have hlp32_rpow : lpNorm (3 / 2) curlAT3D ^ (3 / 2 : ℝ) =
      6 * Real.sqrt 6 * Real.pi ^ 2 / 7 := by
    have hr := lpNorm_trialAzimExtDeriv_rpow (by decide : 3 ≤ 3)
    rw [Nat.cast_ofNat, ← hcurl_norm, hS3, hb3] at hr
    have hpow : (3 / 2 : ℝ) ^ (3 / 2 : ℝ) = 3 * Real.sqrt 6 / 4 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
        ← Real.sqrt_eq_rpow, show (1 + 1 / 2 : ℝ) = 3 / 2 by norm_num,
        Real.sqrt_div (by norm_num)]
      have hsq : (Real.sqrt 3 / Real.sqrt 2) ^ 2 = (Real.sqrt 6 / 2) ^ 2 := by
        rw [div_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
          Real.sq_sqrt (by norm_num)]
        norm_num
      have hroot : Real.sqrt 3 / Real.sqrt 2 = Real.sqrt 6 / 2 :=
        (sq_eq_sq₀ (by positivity) (by positivity)).1 hsq
      rw [hroot]; ring
    rw [hr, hpow]; ring
  have hlp32 : lpNorm (3 / 2) curlAT3D = 6 * (Real.pi ^ 2 / 7) ^ (2 / 3 : ℝ) := by
    have hpow := congrArg (fun t ↦ t ^ (2 / 3 : ℝ)) hlp32_rpow
    rw [← Real.rpow_mul (lpNorm_nonneg _ _),
      show (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
    have h6 : 6 * Real.sqrt 6 * Real.pi ^ 2 / 7 =
        (6 ^ 3 * (Real.pi ^ 2 / 7) ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have hsq : (6 * Real.sqrt 6 * Real.pi ^ 2 / 7) ^ 2 =
          6 ^ 3 * (Real.pi ^ 2 / 7) ^ 2 := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), div_pow]
        ring
      exact ((Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2 hsq.symm).symm
    rw [h6, ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * (2 / 3 : ℝ) = 1 / 3 by norm_num,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (6 : ℝ) 3,
      ← Real.rpow_mul (by norm_num), show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num,
      Real.rpow_one, ← Real.rpow_natCast (Real.pi ^ 2 / 7) 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * (1 / 3 : ℝ) = 2 / 3 by norm_num] at hpow
    exact hpow
  have hQ : sobolevCurlQuotient3D (trialAzimD 3) curlAT3D = (8 * Real.sqrt 10 / 7) * Real.pi := by
    rw [sobolevCurlQuotient3D_def, hgauge, hlp32_rpow]
    have hg32 : lpNorm 3 (trialAzimD 3) ^ (3 / 2 : ℝ) =
        3 * Real.sqrt 3 * Real.pi / (4 * Real.sqrt 5) := by
      have hsq : (3 * Real.sqrt 3 * Real.pi / (4 * Real.sqrt 5)) ^ 2 =
          27 * Real.pi ^ 2 / 80 := by
        rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
          Real.sq_sqrt (by norm_num)]
        ring
      have h1 : lpNorm 3 (trialAzimD 3) ^ (3 / 2 : ℝ) =
          Real.sqrt (lpNorm 3 (trialAzimD 3) ^ 3) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (lpNorm 3 (trialAzimD 3)) 3,
          ← Real.rpow_mul (lpNorm_nonneg _ _)]
        norm_num
      rw [h1, hlp3, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
      exact hsq.symm
    rw [hg32]
    have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have h10 : Real.sqrt 10 = Real.sqrt 2 * Real.sqrt 5 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have h5ne : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have hpine : Real.pi ≠ 0 := Real.pi_pos.ne'
    rw [h6, h10]; field_simp [h3ne, h5ne, hpine]; ring
  have hsymm : InSymmCurlClass3D (trialAzimD 3) := by
    rw [inSymmCurlClass3D_def]
    exact ⟨hA3, ⟨curlAT3D, hweak, hC_mem, hne⟩, isAxisInvariant3D_trialAzimD⟩
  exact ⟨hA3, hC_mem, hweak, hne, hlp3, hgauge, hlp32_rpow, hlp32, hQ, hsymm⟩

/-- Exact values and symmetric-class membership for `lossYauTwinPlus`. -/
theorem lossYauTwinPlus_exact_values :
    MemLp lossYauTwinPlus 3 volume ∧
      MemLp curlLYTwinPlus (ENNReal.ofReal (3 / 2 : ℝ)) volume ∧
      HasWeakCurl3D lossYauTwinPlus curlLYTwinPlus ∧
      ¬ (curlLYTwinPlus =ᵐ[volume] 0) ∧
      gaugeSeminorm 3 3 lossYauTwinPlus = lpNorm 3 lossYauTwinPlus ∧
      sobolevCurlQuotient3D lossYauTwinPlus curlLYTwinPlus = 4 * Real.pi ∧
      InSymmCurlClass3D lossYauTwinPlus := by
  have hd3 : 3 ≤ 3 := by decide
  let F := MobiusTransform.orth cycRot3D.symm
  have hinv := (lem_vector_conformal_invariance hd3 F).2.2
    (hasWeakExtDeriv_lydmPotD 1) (memLp_lydmPotD 1) (memLp_lydmCurl 1)
  rcases hinv with ⟨hFB_ext, hFA_mem, hFB_mem, _, hcurlF, hgaugeF, _, hQF⟩
  have hlydm := lydm_exact_quotients (by decide : 1 ≤ 1)
  dsimp only at hlydm
  rw [lossYauTwinPlus_eq_pullback]
  have hA3 : MemLp (F.pullbackOneForm (lydmPotD 1)) 3 volume := by
    simpa only [show ((3 : ℕ) : ℝ) = (3 : ℝ) from rfl, ENNReal.ofReal_ofNat] using hFA_mem
  have hC_mem : MemLp curlLYTwinPlus (ENNReal.ofReal (3 / 2 : ℝ)) volume := by
    have heq : curlLYTwinPlus = fun x ↦ curl3DEquiv (F.pullbackTwoForm (lydmCurl 1) x) :=
      funext curlLYTwinPlus_def
    rw [heq]
    exact (curl3DEquiv.toContinuousLinearEquiv.toContinuousLinearMap).comp_memLp'
      (by simpa using hFB_mem)
  have hweak : HasWeakCurl3D (F.pullbackOneForm (lydmPotD 1)) curlLYTwinPlus := by
    rw [hasWeakCurl3D_def]
    have heq : (fun x ↦ curl3DEquiv.symm (curlLYTwinPlus x)) = F.pullbackTwoForm (lydmCurl 1) := by
      funext x; rw [curlLYTwinPlus_def, LinearIsometryEquiv.symm_apply_apply]
    rw [heq]
    exact hFB_ext
  have hlp : lpNorm (3 / 2) curlLYTwinPlus =
      lpNorm (3 / 2) (F.pullbackTwoForm (lydmCurl 1)) := by
    have heq : F.pullbackTwoForm (lydmCurl 1) = fun x ↦ curl3DEquiv.symm (curlLYTwinPlus x) := by
      funext x; rw [curlLYTwinPlus_def, LinearIsometryEquiv.symm_apply_apply]
    rw [heq, lpNorm_curl3DEquiv_symm (3 / 2) hC_mem.aestronglyMeasurable]
  have hne : ¬ (curlLYTwinPlus =ᵐ[volume] 0) := by
    intro h0
    have hpos : 0 < lpNorm (3 / 2) curlLYTwinPlus := by
      have hc : lpNorm (3 / 2) curlLYTwinPlus = curlNormD (2 * 1 + 1) (lydmCurl 1) := by
        rw [hlp]
        simpa [curlNormD_def] using hcurlF
      rw [hc, hlydm.2.2.1, roundSphereVolume_three]
      positivity
    have hz : lpNorm (3 / 2) curlLYTwinPlus = 0 := by
      rw [lpNorm_congr_ae h0, lpNorm_zero]
    exact hpos.ne' hz
  have hgauge : gaugeSeminorm 3 3 (F.pullbackOneForm (lydmPotD 1)) =
      lpNorm 3 (F.pullbackOneForm (lydmPotD 1)) := by
    have h2 : gaugeSeminormD 3 (lydmPotD 1) = lpNorm 3 (lydmPotD 1) := by
      simpa [gaugeSeminormD_def] using
        lem_gauge (by decide : 2 ≤ 3) (by norm_num) (memLp_lydmPotD 1) (hasWeakDivZero_lydmPotD 1)
    have h3 : lpNorm (3 : ℝ) (F.pullbackOneForm (lydmPotD 1)) = lpNorm 3 (lydmPotD 1) :=
      lpNorm_pullbackOneForm (by decide : 1 ≤ 3) F (memLp_lydmPotD 1).aestronglyMeasurable
    simpa [gaugeSeminormD_def] using hgaugeF.trans (h2.trans h3.symm)
  have hQ : sobolevCurlQuotient3D (F.pullbackOneForm (lydmPotD 1)) curlLYTwinPlus =
      4 * Real.pi := by
    rw [sobolevCurlQuotient3D_def, hlp, ← Real.div_rpow (lpNorm_nonneg _ _)
      (gaugeSeminorm_nonneg _ _ _), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      ← gaugeSeminormD_def 3, ← curlNormD_def 3, ← R_d_v_def, ← Q_d_v_def, hQF,
      hlydm.2.2.2.2, roundSphereVolume_three]
    have h1 : (2 * (((2 * 1 + 1 : ℕ) : ℝ) - 1)) ^ (((2 * 1 + 1 : ℕ) : ℝ) / 4) =
        2 * Real.sqrt 2 := by
      have hsq : (2 * Real.sqrt 2) ^ 4 = (4 : ℝ) ^ 3 := by
        rw [mul_pow, show (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 by ring,
          Real.sq_sqrt (by norm_num)]
        norm_num
      have hrp : (2 * (((2 * 1 + 1 : ℕ) : ℝ) - 1)) ^ (((2 * 1 + 1 : ℕ) : ℝ) / 4) =
          ((4 : ℝ) ^ 3) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast (4 : ℝ) 3, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [hrp, ← hsq, ← Real.rpow_natCast (2 * Real.sqrt 2) 4, ← Real.rpow_mul (by positivity)]
      norm_num
    have h2 : Real.sqrt (2 * Real.pi ^ 2) = Real.sqrt 2 * Real.pi := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq Real.pi_pos.le]
    rw [h1, h2]
    calc
      2 * Real.sqrt 2 * (Real.sqrt 2 * Real.pi)
        = 2 * (Real.sqrt 2 * Real.sqrt 2) * Real.pi := by ring
      _ = 4 * Real.pi := by rw [Real.mul_self_sqrt (by norm_num)]; ring
  have hsymm : InSymmCurlClass3D (F.pullbackOneForm (lydmPotD 1)) := by
    rw [← lossYauTwinPlus_eq_pullback, inSymmCurlClass3D_def]
    refine ⟨?_, ⟨curlLYTwinPlus, ?_, hC_mem, hne⟩, isAxisInvariant3D_lossYauTwinPlus⟩
    · simpa [lossYauTwinPlus_eq_pullback] using hA3
    · simpa [lossYauTwinPlus_eq_pullback] using hweak
  exact ⟨hA3, hC_mem, hweak, hne, hgauge, hQ, hsymm⟩

/-- Algebraic closed forms of the 3D azimuthal bound `((8√10 / 7) π)^{2/3}` (`eq:main-Cv`). -/
theorem curlAzim3D_bound_eq_forms :
    ((8 * Real.sqrt 10 / 7) * Real.pi) ^ (2 / 3 : ℝ) =
      2 * (80 * Real.pi ^ 2 / 49) ^ (1 / 3 : ℝ) ∧
    2 * (80 * Real.pi ^ 2 / 49) ^ (1 / 3 : ℝ) =
      2 * (40 / 49 : ℝ) ^ (1 / 3 : ℝ) * TauCeti.roundSphereVolume 3 ^ (1 / 3 : ℝ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : ((8 * Real.sqrt 10 / 7) * Real.pi) ^ (2 / 3 : ℝ) =
      2 * (80 * Real.pi ^ 2 / 49) ^ (1 / 3 : ℝ) := by
    have hsq : ((8 * Real.sqrt 10 / 7) * Real.pi) ^ 2 = 8 * (80 * Real.pi ^ 2 / 49) := by
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    have h2eq : (2 : ℝ) = (8 : ℝ) ^ (1 / 3 : ℝ) := by
      have h8 : (2 : ℝ) ^ (3 : ℕ) = 8 := by norm_num
      rw [← h8, ← Real.rpow_natCast (2 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [show (2 / 3 : ℝ) = (2 : ℕ) * (1 / 3 : ℝ) by norm_num, Real.rpow_mul (by positivity),
      Real.rpow_natCast, hsq, Real.mul_rpow (by norm_num) (by positivity), ← h2eq]
  have h2 : 2 * (80 * Real.pi ^ 2 / 49) ^ (1 / 3 : ℝ) =
      2 * (40 / 49 : ℝ) ^ (1 / 3 : ℝ) * TauCeti.roundSphereVolume 3 ^ (1 / 3 : ℝ) := by
    rw [roundSphereVolume_three, mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 2; ring
  exact ⟨h1, h2⟩

/-- Sharp 3D curl inequalities `S ≤ S^T ≤ (8√10 / 7)π < 4π` and `C_v ≤ C_v^T < C_v^{LY}`,
together with the Wang--Zhang symmetric comparison `J_2(A_T) = (40/49)^{2/3} J_2(A_{LY}^+)`
(`question:WZ-symmetric`). -/
theorem sharpCurl3D_bounds_and_wangZhangJ2 :
    sharpCurlS3D ≤ sharpCurlAzimS3D ∧
      sharpCurlAzimS3D ≤ (8 * Real.sqrt 10 / 7) * Real.pi ∧
      (8 * Real.sqrt 10 / 7) * Real.pi < 4 * Real.pi ∧
      sharpCurlConst3D ≤ sharpCurlAzimConst3D ∧
      sharpCurlAzimConst3D ≤ ((8 * Real.sqrt 10 / 7) * Real.pi) ^ (2 / 3 : ℝ) ∧
      ((8 * Real.sqrt 10 / 7) * Real.pi) ^ (2 / 3 : ℝ) < sharpCurlConstLY ∧
      wangZhangJ2 (trialAzimD 3) curlAT3D =
        (40 / 49 : ℝ) ^ (2 / 3 : ℝ) * wangZhangJ2 lossYauTwinPlus curlLYTwinPlus ∧
      wangZhangJ2 (trialAzimD 3) curlAT3D < wangZhangJ2 lossYauTwinPlus curlLYTwinPlus := by
  rcases trialAzimD3_exact_values with ⟨hA3, hC_mem, hweak, hne, _, _, _, _, hQT, _⟩
  rcases lossYauTwinPlus_exact_values with ⟨_, _, _, _, _, hQLY, _⟩
  have hne_set : {r : ℝ | ∃ A C, HasWeakCurl3D A C ∧
      MemLp A 3 volume ∧ MemLp C (ENNReal.ofReal (3 / 2 : ℝ)) volume ∧
      IsAzimuthal3D A ∧ ¬ (C =ᵐ[volume] 0) ∧ r = sobolevCurlQuotient3D A C}.Nonempty :=
    ⟨sobolevCurlQuotient3D (trialAzimD 3) curlAT3D, trialAzimD 3, curlAT3D,
      hweak, hA3, hC_mem, isAzimuthal3D_trialAzimD, hne, rfl⟩
  have hS_le_ST : sharpCurlS3D ≤ sharpCurlAzimS3D := sharpCurlS3D_le_sharpCurlAzimS3D hne_set
  have hST_le : sharpCurlAzimS3D ≤ (8 * Real.sqrt 10 / 7) * Real.pi := by
    rw [sharpCurlAzimS3D_def, ← hQT]
    refine csInf_le ⟨0, fun r ⟨_, _, _, _, _, _, _, hr⟩ ↦ ?_⟩
      ⟨trialAzimD 3, curlAT3D, hweak, hA3, hC_mem, isAzimuthal3D_trialAzimD, hne, rfl⟩
    rw [hr, sobolevCurlQuotient3D_def]
    exact div_nonneg (Real.rpow_nonneg (lpNorm_nonneg _ _) _)
      (Real.rpow_nonneg (gaugeSeminorm_nonneg _ _ _) _)
  have hlt_4pi : (8 * Real.sqrt 10 / 7) * Real.pi < 4 * Real.pi := by
    refine mul_lt_mul_of_pos_right ?_ Real.pi_pos
    rw [div_lt_iff₀ (by norm_num)]
    have hsq : (8 * Real.sqrt 10) ^ 2 < (28 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith [lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq]
  have hS_nn : 0 ≤ sharpCurlS3D := by
    rw [sharpCurlS3D_def]
    refine Real.sInf_nonneg fun r ⟨_, _, _, _, _, _, hr⟩ ↦ ?_
    rw [hr, sobolevCurlQuotient3D_def]
    exact div_nonneg (Real.rpow_nonneg (lpNorm_nonneg _ _) _)
      (Real.rpow_nonneg (gaugeSeminorm_nonneg _ _ _) _)
  have hST_nn : 0 ≤ sharpCurlAzimS3D := hS_nn.trans hS_le_ST
  have hCv_le_CvT : sharpCurlConst3D ≤ sharpCurlAzimConst3D := by
    rw [sharpCurlConst3D_def, sharpCurlAzimConst3D_def]
    exact Real.rpow_le_rpow hS_nn hS_le_ST (by norm_num)
  have hCvT_le : sharpCurlAzimConst3D ≤ ((8 * Real.sqrt 10 / 7) * Real.pi) ^ (2 / 3 : ℝ) := by
    rw [sharpCurlAzimConst3D_def]
    exact Real.rpow_le_rpow hST_nn hST_le (by norm_num)
  have hLY_eq : sharpCurlConstLY = (4 * Real.pi) ^ (2 / 3 : ℝ) := by
    rw [sharpCurlConstLY_def, roundSphereVolume_three]
    have h2 : (2 : ℝ) = (8 : ℝ) ^ (1 / 3 : ℝ) := by
      have hsq : (2 : ℝ) ^ (3 : ℕ) = 8 := by norm_num
      rw [← hsq, ← Real.rpow_natCast (2 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    nth_rw 1 [h2]
    rw [← Real.mul_rpow (by norm_num) (by positivity),
      show (8 : ℝ) * (2 * Real.pi ^ 2) = (4 * Real.pi) ^ 2 by ring,
      ← Real.rpow_natCast (4 * Real.pi) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  have hlt_CvLY : ((8 * Real.sqrt 10 / 7) * Real.pi) ^ (2 / 3 : ℝ) < sharpCurlConstLY := by
    rw [hLY_eq]
    exact Real.rpow_lt_rpow (by positivity) hlt_4pi (by norm_num)
  have hJ2_eq : ∀ (A C : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      wangZhangJ2 A C = sobolevCurlQuotient3D A C ^ (4 / 3 : ℝ) := fun A C ↦ by
    rw [wangZhangJ2_def, sobolevCurlQuotient3D_def,
      Real.div_rpow (Real.rpow_nonneg (lpNorm_nonneg _ _) _)
        (Real.rpow_nonneg (gaugeSeminorm_nonneg _ _ _) _),
      ← Real.rpow_mul (lpNorm_nonneg _ _), ← Real.rpow_mul (gaugeSeminorm_nonneg _ _ _),
      show (3 / 2 : ℝ) * (4 / 3 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast]
  have h8sqrt : (8 * Real.sqrt 10 / 7) * Real.pi = Real.sqrt (40 / 49) * (4 * Real.pi) := by
    have hsq : (8 * Real.sqrt 10 / 7) ^ 2 = (Real.sqrt (40 / 49) * 4) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    have h1 : 8 * Real.sqrt 10 / 7 = Real.sqrt (40 / 49) * 4 :=
      (sq_eq_sq₀ (by positivity) (by positivity)).1 hsq
    rw [h1]; ring
  have hWZ_eq : wangZhangJ2 (trialAzimD 3) curlAT3D =
      (40 / 49 : ℝ) ^ (2 / 3 : ℝ) * wangZhangJ2 lossYauTwinPlus curlLYTwinPlus := by
    rw [hJ2_eq, hJ2_eq, hQT, hQLY, h8sqrt,
      Real.mul_rpow (Real.sqrt_nonneg _) (by positivity),
      Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num),
      show (1 / 2 : ℝ) * (4 / 3 : ℝ) = 2 / 3 by norm_num]
  have hWZ_lt : wangZhangJ2 (trialAzimD 3) curlAT3D <
      wangZhangJ2 lossYauTwinPlus curlLYTwinPlus := by
    rw [hWZ_eq]
    have hpos : 0 < wangZhangJ2 lossYauTwinPlus curlLYTwinPlus := by
      rw [hJ2_eq, hQLY]; positivity
    have hlt1 : (40 / 49 : ℝ) ^ (2 / 3 : ℝ) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
    exact mul_lt_of_lt_one_left hpos hlt1
  exact ⟨hS_le_ST, hST_le, hlt_4pi, hCv_le_CvT, hCvT_le, hlt_CvLY, hWZ_eq, hWZ_lt⟩

end SymmetryAndCurl3D

end Papers.arxiv_2610_15787
