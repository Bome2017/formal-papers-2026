module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaowei Liu, Long Jin, Andrew McBride,
   Weicheng Huang, Tiantang Yu, Peiliang Bian, Paul Steinmann, "Unveiling the Multiphysics
   Complexity: An Isogeometric Framework for Inducing Bifurcation and Tracing Post-Buckling
   Paths in Electroelastic Thin Shells", arXiv:2606.30674 (arXiv:2606.30674v1),
   https://arxiv.org/abs/2606.30674v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30674.Electroelasticity
public import Papers.arxiv_2606_30674.ShellKinematics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Calculus.FDeriv.Matrix

/-!
# Multiplicative Prestretch, Curvilinear Mooney–Rivlin Derivatives, and Prestretched Shell Stress

Formalizes the multiplicative prestretch theory for electroelastic thin shells from
`arXiv:2606.30674` (`arXiv:2606.30674v1`) under standard Lean axioms: multiplicative
deformation-gradient and right Cauchy–Green decomposition, isotropic volume-preserving prestretch,
block-diagonal total Cauchy–Green tensor, curvilinear Mooney–Rivlin invariants and energy,
rigorous first and second Fréchet derivatives, active in-plane stress with prestretch, reference-
state tensile prestress, and a genuine-carrier counterexample documenting the sign omission in
Eq. (909).

## Main declarations

- `Papers.arxiv_2606_30674.totalDeformGrad`, `Papers.arxiv_2606_30674.totalCauchyGreen`,
  `Papers.arxiv_2606_30674.rightCauchyGreen_totalDeformGrad`,
  `Papers.arxiv_2606_30674.det_totalDeformGrad`,
  `Papers.arxiv_2606_30674.det_totalCauchyGreen`,
  `Papers.arxiv_2606_30674.isSymm_totalCauchyGreen`.
- `Papers.arxiv_2606_30674.isotropicPrestretchGrad`,
  `Papers.arxiv_2606_30674.det_isotropicPrestretchGrad`,
  `Papers.arxiv_2606_30674.isSymm_isotropicPrestretchGrad`,
  `Papers.arxiv_2606_30674.totalCauchyGreen_shellBlock`,
  `Papers.arxiv_2606_30674.det_totalDeformGrad_isotropicPrestretchGrad`.
- `Papers.arxiv_2606_30674.curvilinearI1Pre`,
  `Papers.arxiv_2606_30674.curvilinearTrSqPre`,
  `Papers.arxiv_2606_30674.curvilinearI2Pre`,
  `Papers.arxiv_2606_30674.mooneyRivlinPreEnergy`,
  `Papers.arxiv_2606_30674.prestretchDWDC2D`,
  `Papers.arxiv_2606_30674.prestretchDWDC33`,
  `Papers.arxiv_2606_30674.frobInnerCLM2`,
  `Papers.arxiv_2606_30674.hasFDerivAt_mooneyRivlinPreEnergy_C2D`,
  `Papers.arxiv_2606_30674.hasDerivAt_mooneyRivlinPreEnergy_C33`,
  `Papers.arxiv_2606_30674.prestretchActiveInPlaneStress`,
  `Papers.arxiv_2606_30674.prestretchActiveInPlaneStress_eq_planeStress`,
  `Papers.arxiv_2606_30674.inplaneStress_prestretched_reference_state`.
- `Papers.arxiv_2606_30674.prestretchD2WDC2D`,
  `Papers.arxiv_2606_30674.prestretchD2WDC2DPrinted`,
  `Papers.arxiv_2606_30674.prestretchD2WDC2DC33`,
  `Papers.arxiv_2606_30674.prestretchDWDC2DLinear`,
  `Papers.arxiv_2606_30674.hasFDerivAt_prestretchDWDC2D_C2D`,
  `Papers.arxiv_2606_30674.hasDerivAt_prestretchDWDC2D_C33`,
  `Papers.arxiv_2606_30674.hasDerivAt_prestretchDWDC33_C33`,
  `Papers.arxiv_2606_30674.second_fderiv_mooneyRivlinPreEnergy_C2D`,
  `Papers.arxiv_2606_30674.erratum_eq909_prestretchD2WDC2D_counterexample`.

## Source correspondence

Corresponds to `dielectric_shells.tex`, Section 2.7
(`\label{sec:prestrain_theory}`, lines 836–926):
- Multiplicative prestretch,
- Section 2.7.1 isotropic prestretch,
- Section 2.7.2 stress resultants with prestretch,
- Section 2.7.3 tangent moduli derivatives with prestretch,
- Section 2.7.4 implementation remark on the prestretched Jacobian determinant.

## Formalization Notes

In Eq. (909), the compiled source writes
`c_2 \lambda_p^4 [\bar{g}^{\alpha\beta}\bar{g}^{\gamma\delta}`
`\frac{1}{2}[\bar{g}^{\alpha\gamma}\bar{g}^{\beta\delta} +`
`\bar{g}^{\alpha\delta}\bar{g}^{\beta\gamma}]]`, omitting the subtraction operator `-` between
the first product and the symmetrized second term. `prestretchD2WDC2D` carries the exact minus
sign verified by `second_fderiv_mooneyRivlinPreEnergy_C2D`, and
`erratum_eq909_prestretchD2WDC2D_counterexample` proves that `prestretchD2WDC2DPrinted` disagrees
(`1 ≠ 0`) on the natural isotropic unit reference state.
-/

public section

namespace Papers.arxiv_2606_30674

open scoped Matrix Matrix.Norms.Elementwise

noncomputable section

/-! ### Multiplicative prestretch decomposition -/

/-- Total deformation gradient `F_total = F * F_p` composing incremental deformation `F` from the
prestretched reference configuration with prestretch gradient `F_p`. -/
def totalDeformGrad (F Fp : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ := F * Fp
theorem totalDeformGrad_def (F Fp : Matrix (Fin 3) (Fin 3) ℝ) :
    totalDeformGrad F Fp = F * Fp := by rfl
@[simp, grind =] theorem totalDeformGrad_apply (F Fp : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    totalDeformGrad F Fp i j = ∑ k : Fin 3, F i k * Fp k j := by
  rw [totalDeformGrad_def, Matrix.mul_apply]
@[simp] theorem totalDeformGrad_one_right (F : Matrix (Fin 3) (Fin 3) ℝ) :
    totalDeformGrad F 1 = F := by rw [totalDeformGrad_def, Matrix.mul_one]
@[simp] theorem totalDeformGrad_one_left (Fp : Matrix (Fin 3) (Fin 3) ℝ) :
    totalDeformGrad 1 Fp = Fp := by rw [totalDeformGrad_def, Matrix.one_mul]

/-- Determinant factorization `det(F_total) = det(F) * det(F_p)`. -/
theorem det_totalDeformGrad (F Fp : Matrix (Fin 3) (Fin 3) ℝ) :
    (totalDeformGrad F Fp).det = F.det * Fp.det := by rw [totalDeformGrad_def, Matrix.det_mul]

/-- Total right Cauchy–Green tensor `C_total = F_pᵀ * C * F_p` pulled back to the natural
stress-free configuration. -/
def totalCauchyGreen (C Fp : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Fpᵀ * C * Fp
theorem totalCauchyGreen_def (C Fp : Matrix (Fin 3) (Fin 3) ℝ) :
    totalCauchyGreen C Fp = Fpᵀ * C * Fp := by rfl
@[simp, grind =] theorem totalCauchyGreen_apply (C Fp : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    totalCauchyGreen C Fp i j = ∑ k : Fin 3, ∑ l : Fin 3, Fp k i * C k l * Fp l j := by
  rw [totalCauchyGreen_def, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_comm
@[simp] theorem totalCauchyGreen_one_right (C : Matrix (Fin 3) (Fin 3) ℝ) :
    totalCauchyGreen C 1 = C := by
  rw [totalCauchyGreen_def, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- Kinematic compatibility `rightCauchyGreen (F * F_p) = F_pᵀ * rightCauchyGreen F * F_p`. -/
theorem rightCauchyGreen_totalDeformGrad (F Fp : Matrix (Fin 3) (Fin 3) ℝ) :
    rightCauchyGreen (totalDeformGrad F Fp) = totalCauchyGreen (rightCauchyGreen F) Fp := by
  rw [totalDeformGrad_def, totalCauchyGreen_def, rightCauchyGreen_def, rightCauchyGreen_def,
    Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Determinant identity `det(C_total) = det(C) * det(F_p) ^ 2`. -/
theorem det_totalCauchyGreen (C Fp : Matrix (Fin 3) (Fin 3) ℝ) :
    (totalCauchyGreen C Fp).det = C.det * Fp.det ^ 2 := by
  rw [totalCauchyGreen_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring

/-- Symmetry preservation of `totalCauchyGreen` when `C` is symmetric. -/
theorem isSymm_totalCauchyGreen {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : C.IsSymm)
    (Fp : Matrix (Fin 3) (Fin 3) ℝ) : (totalCauchyGreen C Fp).IsSymm := by
  rw [Matrix.IsSymm, totalCauchyGreen_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hC.eq, Matrix.mul_assoc]

/-- Positive definiteness preservation of `totalCauchyGreen` when `C.PosDef` and `det(F_p) ≠ 0`. -/
theorem posDef_totalCauchyGreen {C Fp : Matrix (Fin 3) (Fin 3) ℝ} (hC : C.PosDef)
    (hFp : Fp.det ≠ 0) : (totalCauchyGreen C Fp).PosDef := by
  rw [totalCauchyGreen_def]
  have hT : Fpᵀ = Fpᴴ := by simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hT]
  exact hC.conjTranspose_mul_mul_same (by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det Fp).mpr (isUnit_iff_ne_zero.mpr hFp)))

/-! ### Isotropic volume-preserving prestretch -/

/-- Isotropic volume-preserving prestretch gradient `F_p = diag(λ_p, λ_p, λ_p⁻²)`. -/
def isotropicPrestretchGrad (lamP : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![lamP, lamP, lamP ^ (-2 : ℤ)]
theorem isotropicPrestretchGrad_def (lamP : ℝ) :
    isotropicPrestretchGrad lamP = Matrix.diagonal ![lamP, lamP, lamP ^ (-2 : ℤ)] := by rfl
@[simp, grind =] theorem isotropicPrestretchGrad_apply (lamP : ℝ) (i j : Fin 3) :
    isotropicPrestretchGrad lamP i j =
      if i = j then ![lamP, lamP, lamP ^ (-2 : ℤ)] i else 0 := by
  rw [isotropicPrestretchGrad_def, Matrix.diagonal_apply]
@[simp] theorem isotropicPrestretchGrad_one : isotropicPrestretchGrad 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Symmetry of the diagonal prestretch gradient `isotropicPrestretchGrad`. -/
theorem isSymm_isotropicPrestretchGrad (lamP : ℝ) :
    (isotropicPrestretchGrad lamP).IsSymm := by
  rw [isotropicPrestretchGrad_def]; exact Matrix.isSymm_diagonal _

private lemma zpow_neg_two (x : ℝ) : x ^ (-2 : ℤ) = (x ^ 2)⁻¹ := by
  rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, _root_.zpow_neg, zpow_natCast]

private lemma zpow_neg_four (x : ℝ) : x ^ (-4 : ℤ) = (x ^ 4)⁻¹ := by
  rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) from rfl, _root_.zpow_neg, zpow_natCast]

private lemma zpow_neg_two_sq (x : ℝ) : (x ^ (-2 : ℤ)) ^ 2 = x ^ (-4 : ℤ) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [← zpow_natCast (x ^ (-2 : ℤ)) 2, ← _root_.zpow_mul]; norm_num

private lemma mul_sq_zpow_neg_four (x : ℝ) : x ^ 2 * x ^ (-4 : ℤ) = x ^ (-2 : ℤ) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [← zpow_natCast x 2, ← zpow_add₀ hx]; norm_num

private lemma zpow_neg_four_sq (x : ℝ) : (x ^ (-4 : ℤ)) ^ 2 = x ^ (-8 : ℤ) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [← zpow_natCast (x ^ (-4 : ℤ)) 2, ← _root_.zpow_mul]; norm_num

/-- Unimodularity `det(F_p) = 1` of the isotropic prestretch gradient for `λ_p ≠ 0`. -/
@[simp] theorem det_isotropicPrestretchGrad {lamP : ℝ} (hlam : lamP ≠ 0) :
    (isotropicPrestretchGrad lamP).det = 1 := by
  rw [isotropicPrestretchGrad_def, Matrix.det_diagonal, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [zpow_neg_two]; field_simp [hlam]

/-- Total Jacobian determinant conservation `det(F_total) = det(F)` under isotropic prestretch. -/
theorem det_totalDeformGrad_isotropicPrestretchGrad (F : Matrix (Fin 3) (Fin 3) ℝ)
    {lamP : ℝ} (hlam : lamP ≠ 0) :
    (totalDeformGrad F (isotropicPrestretchGrad lamP)).det = F.det := by
  rw [det_totalDeformGrad, det_isotropicPrestretchGrad hlam, mul_one]

/-- Total Cauchy–Green determinant conservation `det(C_total) = det(C)` under isotropic
prestretch. -/
theorem det_totalCauchyGreen_isotropicPrestretchGrad (C : Matrix (Fin 3) (Fin 3) ℝ)
    {lamP : ℝ} (hlam : lamP ≠ 0) :
    (totalCauchyGreen C (isotropicPrestretchGrad lamP)).det = C.det := by
  rw [det_totalCauchyGreen, det_isotropicPrestretchGrad hlam, one_pow, mul_one]

/-- Block-diagonal transformation of the shell right Cauchy–Green tensor under isotropic
prestretch: in-plane entries scale by `λ_p²` and the normal stretch scales by `λ_p⁻²`. -/
theorem totalCauchyGreen_shellBlock (C2D : Matrix (Fin 2) (Fin 2) ℝ) (lam3 lamP : ℝ) :
    totalCauchyGreen (shellBlockCauchyGreen C2D lam3) (isotropicPrestretchGrad lamP) =
      shellBlockCauchyGreen ((lamP ^ 2) • C2D) (lamP ^ (-2 : ℤ) * lam3) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [totalCauchyGreen_apply, shellBlockCauchyGreen_def] <;> ring

/-- Explicit matrix representation matching Eq. (873) for symmetric `C2D`. -/
theorem totalCauchyGreen_shellBlock_eq_of_isSymm {C2D : Matrix (Fin 2) (Fin 2) ℝ}
    (hC : C2D.IsSymm) (lam3 lamP : ℝ) :
    totalCauchyGreen (shellBlockCauchyGreen C2D lam3) (isotropicPrestretchGrad lamP) =
      Matrix.of
        ![![lamP ^ 2 * C2D 0 0, lamP ^ 2 * C2D 0 1, 0],
          ![lamP ^ 2 * C2D 0 1, lamP ^ 2 * C2D 1 1, 0],
          ![0, 0, lamP ^ (-4 : ℤ) * lam3 ^ 2]] := by
  rw [totalCauchyGreen_shellBlock]
  have h10 : C2D 1 0 = C2D 0 1 := hC.apply 0 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [shellBlockCauchyGreen_def, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      h10, mul_pow, zpow_neg_two_sq]

/-! ### Curvilinear Mooney–Rivlin energy, invariants, and first derivatives with prestretch -/

/-- Curvilinear first invariant `I₁(C_total) = λ_p² tr(C_2D ḡ⁻¹_2D) + λ_p⁻⁴ C₃₃`. -/
def curvilinearI1Pre (gbarInv2D C2D : Matrix (Fin 2) (Fin 2) ℝ) (C33 lamP : ℝ) : ℝ :=
  lamP ^ 2 * (C2D * gbarInv2D).trace + lamP ^ (-4 : ℤ) * C33
theorem curvilinearI1Pre_def :
    curvilinearI1Pre = fun gbarInv2D C2D C33 lamP ↦
      lamP ^ 2 * (C2D * gbarInv2D).trace + lamP ^ (-4 : ℤ) * C33 := by rfl
@[simp, grind =] theorem curvilinearI1Pre_apply
    (gbarInv2D C2D : Matrix (Fin 2) (Fin 2) ℝ) (C33 lamP : ℝ) :
    curvilinearI1Pre gbarInv2D C2D C33 lamP =
      lamP ^ 2 * (C2D * gbarInv2D).trace + lamP ^ (-4 : ℤ) * C33 := by rfl

/-- Curvilinear squared-trace invariant `tr((C_total ḡ⁻¹)²)`. -/
def curvilinearTrSqPre (gbarInv2D C2D : Matrix (Fin 2) (Fin 2) ℝ) (C33 lamP : ℝ) : ℝ :=
  lamP ^ 4 * (C2D * gbarInv2D * C2D * gbarInv2D).trace + lamP ^ (-8 : ℤ) * C33 ^ 2
theorem curvilinearTrSqPre_def :
    curvilinearTrSqPre = fun gbarInv2D C2D C33 lamP ↦
      lamP ^ 4 * (C2D * gbarInv2D * C2D * gbarInv2D).trace + lamP ^ (-8 : ℤ) * C33 ^ 2 := by rfl
@[simp, grind =] theorem curvilinearTrSqPre_apply
    (gbarInv2D C2D : Matrix (Fin 2) (Fin 2) ℝ) (C33 lamP : ℝ) :
    curvilinearTrSqPre gbarInv2D C2D C33 lamP =
      lamP ^ 4 * (C2D * gbarInv2D * C2D * gbarInv2D).trace + lamP ^ (-8 : ℤ) * C33 ^ 2 := by rfl

/-- Curvilinear second invariant `I₂ = (1/2) (I₁² - tr((C_total ḡ⁻¹)²))`. -/
def curvilinearI2Pre (gbarInv2D C2D : Matrix (Fin 2) (Fin 2) ℝ) (C33 lamP : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (curvilinearI1Pre gbarInv2D C2D C33 lamP ^ 2 - curvilinearTrSqPre gbarInv2D C2D C33 lamP)
theorem curvilinearI2Pre_def :
    curvilinearI2Pre = fun gbarInv2D C2D C33 lamP ↦
      (1 / 2 : ℝ) *
        (curvilinearI1Pre gbarInv2D C2D C33 lamP ^ 2 -
          curvilinearTrSqPre gbarInv2D C2D C33 lamP) := by rfl
@[simp, grind =] theorem curvilinearI2Pre_apply
    (gbarInv2D C2D : Matrix (Fin 2) (Fin 2) ℝ) (C33 lamP : ℝ) :
    curvilinearI2Pre gbarInv2D C2D C33 lamP =
      (1 / 2 : ℝ) *
        (curvilinearI1Pre gbarInv2D C2D C33 lamP ^ 2 -
          curvilinearTrSqPre gbarInv2D C2D C33 lamP) := by rfl

/-- Affine-in-`C33` expansion of `curvilinearI2Pre` showing exact cancellation of `C33 ^ 2`. -/
theorem curvilinearI2Pre_eq_add_mul_C33
    (gbarInv2D C2D : Matrix (Fin 2) (Fin 2) ℝ) (C33 lamP : ℝ) :
    curvilinearI2Pre gbarInv2D C2D C33 lamP =
      (1 / 2 : ℝ) * lamP ^ 4 *
          ((C2D * gbarInv2D).trace ^ 2 - (C2D * gbarInv2D * C2D * gbarInv2D).trace) +
        lamP ^ (-2 : ℤ) * (C2D * gbarInv2D).trace * C33 := by
  rw [curvilinearI2Pre_apply, curvilinearI1Pre_apply, curvilinearTrSqPre_apply]
  have h8 : (lamP ^ (-4 : ℤ)) ^ 2 = lamP ^ (-8 : ℤ) := zpow_neg_four_sq lamP
  have h2 : lamP ^ 2 * lamP ^ (-4 : ℤ) = lamP ^ (-2 : ℤ) := mul_sq_zpow_neg_four lamP
  calc (1 / 2 : ℝ) *
        ((lamP ^ 2 * (C2D * gbarInv2D).trace + lamP ^ (-4 : ℤ) * C33) ^ 2 -
          (lamP ^ 4 * (C2D * gbarInv2D * C2D * gbarInv2D).trace + lamP ^ (-8 : ℤ) * C33 ^ 2))
      = (1 / 2 : ℝ) * lamP ^ 4 *
            ((C2D * gbarInv2D).trace ^ 2 - (C2D * gbarInv2D * C2D * gbarInv2D).trace) +
          (lamP ^ 2 * lamP ^ (-4 : ℤ)) * (C2D * gbarInv2D).trace * C33 +
          (1 / 2 : ℝ) * ((lamP ^ (-4 : ℤ)) ^ 2 - lamP ^ (-8 : ℤ)) * C33 ^ 2 := by ring
    _ = _ := by rw [h8, h2, sub_self, mul_zero, zero_mul, add_zero]

/-- Curvilinear Mooney–Rivlin strain energy density `W_mech = c₁ (I₁ - 3) + c₂ (I₂ - 3)` with
isotropic prestretch `λ_p`. -/
def mooneyRivlinPreEnergy (c1 c2 : ℝ) (gbarInv2D C2D : Matrix (Fin 2) (Fin 2) ℝ)
    (C33 lamP : ℝ) : ℝ :=
  c1 * (curvilinearI1Pre gbarInv2D C2D C33 lamP - 3) +
    c2 * (curvilinearI2Pre gbarInv2D C2D C33 lamP - 3)
theorem mooneyRivlinPreEnergy_def :
    mooneyRivlinPreEnergy = fun c1 c2 gbarInv2D C2D C33 lamP ↦
      c1 * (curvilinearI1Pre gbarInv2D C2D C33 lamP - 3) +
        c2 * (curvilinearI2Pre gbarInv2D C2D C33 lamP - 3) := by rfl
@[simp, grind =] theorem mooneyRivlinPreEnergy_apply
    (c1 c2 : ℝ) (gbarInv2D C2D : Matrix (Fin 2) (Fin 2) ℝ) (C33 lamP : ℝ) :
    mooneyRivlinPreEnergy c1 c2 gbarInv2D C2D C33 lamP =
      c1 * (curvilinearI1Pre gbarInv2D C2D C33 lamP - 3) +
        c2 * (curvilinearI2Pre gbarInv2D C2D C33 lamP - 3) := by rfl

/-- Vanishing of `mooneyRivlinPreEnergy` in the natural unprestretched Euclidean state. -/
theorem mooneyRivlinPreEnergy_natural_one (c1 c2 : ℝ) :
    mooneyRivlinPreEnergy c1 c2 1 1 1 1 = 0 := by
  simp; norm_num

/-- Consistency between `curvilinearI1Pre` at `ḡ⁻¹ = I` and 3D `mechInvariant1`. -/
theorem mechInvariant1_totalCauchyGreen_shellBlock (C2D : Matrix (Fin 2) (Fin 2) ℝ)
    (lam3 lamP : ℝ) :
    mechInvariant1 (totalCauchyGreen (shellBlockCauchyGreen C2D lam3)
        (isotropicPrestretchGrad lamP)) =
      curvilinearI1Pre 1 C2D (lam3 ^ 2) lamP := by
  rw [mechInvariant1_def, totalCauchyGreen_shellBlock, curvilinearI1Pre_apply, Matrix.mul_one]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Fin.sum_univ_two,
    shellBlockCauchyGreen_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.smul_apply, smul_eq_mul, mul_pow, zpow_neg_two_sq]
  ring

/-- Consistency between `curvilinearTrSqPre` at `ḡ⁻¹ = I` and the 3D squared trace. -/
theorem trace_sq_totalCauchyGreen_shellBlock (C2D : Matrix (Fin 2) (Fin 2) ℝ) (lam3 lamP : ℝ) :
    (totalCauchyGreen (shellBlockCauchyGreen C2D lam3) (isotropicPrestretchGrad lamP) *
        totalCauchyGreen (shellBlockCauchyGreen C2D lam3) (isotropicPrestretchGrad lamP)).trace =
      curvilinearTrSqPre 1 C2D (lam3 ^ 2) lamP := by
  rw [totalCauchyGreen_shellBlock, curvilinearTrSqPre_apply, Matrix.mul_one, Matrix.mul_one]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three,
    Fin.sum_univ_two, shellBlockCauchyGreen_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Matrix.smul_apply, smul_eq_mul, mul_pow, zpow_neg_two_sq]
  have h8 : lamP ^ (-4 : ℤ) * lamP ^ (-4 : ℤ) = lamP ^ (-8 : ℤ) := by
    rw [← sq, zpow_neg_four_sq]
  calc lamP ^ 2 * C2D 0 0 * (lamP ^ 2 * C2D 0 0) +
        lamP ^ 2 * C2D 0 1 * (lamP ^ 2 * C2D 1 0) + 0 * 0 +
        (lamP ^ 2 * C2D 1 0 * (lamP ^ 2 * C2D 0 1) +
          lamP ^ 2 * C2D 1 1 * (lamP ^ 2 * C2D 1 1) + 0 * 0) +
        (0 * 0 + 0 * 0 + lamP ^ (-4 : ℤ) * lam3 ^ 2 * (lamP ^ (-4 : ℤ) * lam3 ^ 2))
      = lamP ^ 4 * (C2D 0 0 * C2D 0 0 + C2D 0 1 * C2D 1 0 +
          (C2D 1 0 * C2D 0 1 + C2D 1 1 * C2D 1 1)) +
        (lamP ^ (-4 : ℤ) * lamP ^ (-4 : ℤ)) * (lam3 ^ 2) ^ 2 := by ring
    _ = _ := by rw [h8]

/-- Consistency between `curvilinearI2Pre` at `ḡ⁻¹ = I` and 3D `mechInvariant2`. -/
theorem mechInvariant2_totalCauchyGreen_shellBlock (C2D : Matrix (Fin 2) (Fin 2) ℝ)
    (lam3 lamP : ℝ) :
    mechInvariant2 (totalCauchyGreen (shellBlockCauchyGreen C2D lam3)
        (isotropicPrestretchGrad lamP)) =
      curvilinearI2Pre 1 C2D (lam3 ^ 2) lamP := by
  rw [mechInvariant2_def, curvilinearI2Pre_apply, ← mechInvariant1_def,
    mechInvariant1_totalCauchyGreen_shellBlock, trace_sq_totalCauchyGreen_shellBlock]

/-- Exact consistency of `mooneyRivlinPreEnergy` at `ḡ⁻¹ = I` with the 3D Mooney–Rivlin energy
evaluated on `totalCauchyGreen`. -/
theorem mooneyRivlinPreEnergy_one_eq (c1 c2 : ℝ) (C2D : Matrix (Fin 2) (Fin 2) ℝ)
    (lam3 lamP : ℝ) :
    let Ctot := totalCauchyGreen (shellBlockCauchyGreen C2D lam3) (isotropicPrestretchGrad lamP)
    mooneyRivlinPreEnergy c1 c2 1 C2D (lam3 ^ 2) lamP =
      c1 * (mechInvariant1 Ctot - 3) + c2 * (mechInvariant2 Ctot - 3) := by
  dsimp only
  rw [mooneyRivlinPreEnergy_apply, mechInvariant1_totalCauchyGreen_shellBlock,
    mechInvariant2_totalCauchyGreen_shellBlock]

/-- First derivative `∂W_mech/∂C_{αβ}` with prestretch from Eq. (890). -/
def prestretchDWDC2D (c1 c2 : ℝ) (gbarInv2D C2D : Matrix (Fin 2) (Fin 2) ℝ)
    (C33 lamP : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun α β ↦
    c1 * lamP ^ 2 * gbarInv2D α β +
      c2 * (lamP ^ 4 * ((C2D * gbarInv2D).trace * gbarInv2D α β -
        (gbarInv2D * C2D * gbarInv2D) α β) + lamP ^ (-2 : ℤ) * gbarInv2D α β * C33)
theorem prestretchDWDC2D_def (c1 c2 : ℝ) (gbarInv2D C2D : Matrix (Fin 2) (Fin 2) ℝ)
    (C33 lamP : ℝ) :
    prestretchDWDC2D c1 c2 gbarInv2D C2D C33 lamP =
      Matrix.of fun α β ↦
        c1 * lamP ^ 2 * gbarInv2D α β +
          c2 * (lamP ^ 4 * ((C2D * gbarInv2D).trace * gbarInv2D α β -
            (gbarInv2D * C2D * gbarInv2D) α β) + lamP ^ (-2 : ℤ) * gbarInv2D α β * C33) := by
  rfl
@[simp, grind =] theorem prestretchDWDC2D_apply (c1 c2 : ℝ)
    (gbarInv2D C2D : Matrix (Fin 2) (Fin 2) ℝ) (C33 lamP : ℝ) (α β : Fin 2) :
    prestretchDWDC2D c1 c2 gbarInv2D C2D C33 lamP α β =
      c1 * lamP ^ 2 * gbarInv2D α β +
        c2 * (lamP ^ 4 * ((C2D * gbarInv2D).trace * gbarInv2D α β -
          (gbarInv2D * C2D * gbarInv2D) α β) + lamP ^ (-2 : ℤ) * gbarInv2D α β * C33) := by
  rfl

/-- Symmetry of `prestretchDWDC2D` when both `gbarInv2D` and `C2D` are symmetric. -/
theorem isSymm_prestretchDWDC2D (c1 c2 : ℝ) {gbarInv2D C2D : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : gbarInv2D.IsSymm) (hC : C2D.IsSymm) (C33 lamP : ℝ) :
    (prestretchDWDC2D c1 c2 gbarInv2D C2D C33 lamP).IsSymm := by
  have hprod : (gbarInv2D * C2D * gbarInv2D).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hg.eq, hC.eq, Matrix.mul_assoc]
  ext α β
  simp only [Matrix.transpose_apply, prestretchDWDC2D_apply, hg.apply α β, hprod.apply α β]

/-- First derivative `∂W_mech/∂C₃₃` with prestretch from Eq. (893). -/
def prestretchDWDC33 (c1 c2 : ℝ) (gbarInv2D C2D : Matrix (Fin 2) (Fin 2) ℝ) (lamP : ℝ) : ℝ :=
  c1 * lamP ^ (-4 : ℤ) + c2 * lamP ^ (-2 : ℤ) * (C2D * gbarInv2D).trace
theorem prestretchDWDC33_def :
    prestretchDWDC33 = fun c1 c2 gbarInv2D C2D lamP ↦
      c1 * lamP ^ (-4 : ℤ) + c2 * lamP ^ (-2 : ℤ) * (C2D * gbarInv2D).trace := by rfl
@[simp, grind =] theorem prestretchDWDC33_apply (c1 c2 : ℝ)
    (gbarInv2D C2D : Matrix (Fin 2) (Fin 2) ℝ) (lamP : ℝ) :
    prestretchDWDC33 c1 c2 gbarInv2D C2D lamP =
      c1 * lamP ^ (-4 : ℤ) + c2 * lamP ^ (-2 : ℤ) * (C2D * gbarInv2D).trace := by rfl

/-- Continuous linear Frobenius pairing `H ↦ Matrix.frobInner A H` on `2 × 2` real matrices. -/
def frobInnerCLM2 (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  { toLinearMap :=
      { toFun := fun H ↦ Matrix.frobInner A H
        map_add' := fun H₁ H₂ ↦ Matrix.frobInner_add_right A H₁ H₂
        map_smul' := fun r H ↦ Matrix.frobInner_smul_right r A H }
    cont := by
      let e (i j : Fin 2) : Continuous fun H : Matrix (Fin 2) (Fin 2) ℝ ↦ H i j :=
        (continuous_apply j).comp (continuous_apply i)
      have hc : Continuous fun H : Matrix (Fin 2) (Fin 2) ℝ ↦
          A 0 0 * H 0 0 + A 0 1 * H 0 1 + A 1 0 * H 1 0 + A 1 1 * H 1 1 :=
        (((continuous_const.fun_mul (e 0 0)).fun_add (continuous_const.fun_mul (e 0 1))).fun_add
          (continuous_const.fun_mul (e 1 0))).fun_add (continuous_const.fun_mul (e 1 1))
      simpa only [← Matrix.frobInner_fin_two] using hc }
theorem frobInnerCLM2_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ⇑(frobInnerCLM2 A) = Matrix.frobInner A := by rfl
@[simp, grind =] theorem frobInnerCLM2_apply (A H : Matrix (Fin 2) (Fin 2) ℝ) :
    frobInnerCLM2 A H = Matrix.frobInner A H := by rfl

private noncomputable def entryCLM2 (α β : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  { toLinearMap :=
      { toFun := fun M ↦ M α β
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    cont := (continuous_apply β).comp (continuous_apply α) }

private lemma entryCLM2_apply (α β : Fin 2) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    entryCLM2 α β M = M α β := rfl

private noncomputable def traceMulRightCLM2 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  ∑ α : Fin 2, ∑ β : Fin 2, (A β α) • entryCLM2 α β

private lemma traceMulRightCLM2_apply (A H : Matrix (Fin 2) (Fin 2) ℝ) :
    traceMulRightCLM2 A H = (H * A).trace := by
  simp only [traceMulRightCLM2, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, entryCLM2_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply]
  exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring

private lemma traceMulRightCLM2_eq_frobInner {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm)
    (H : Matrix (Fin 2) (Fin 2) ℝ) :
    traceMulRightCLM2 A H = Matrix.frobInner A H := by
  rw [traceMulRightCLM2_apply, Matrix.frobInner_eq_sum]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by
    rw [hA.apply β α, mul_comm]

private noncomputable def mooneyRivlinPreFDerivCLM (c1 c2 : ℝ)
    (gbarInv2D X : Matrix (Fin 2) (Fin 2) ℝ) (C33 lamP : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  (c1 * lamP ^ 2) • traceMulRightCLM2 gbarInv2D +
    c2 • ((lamP ^ 4 * (X * gbarInv2D).trace + lamP ^ (-2 : ℤ) * C33) •
        traceMulRightCLM2 gbarInv2D -
      lamP ^ 4 • traceMulRightCLM2 (gbarInv2D * X * gbarInv2D))

private lemma hasFDerivAt_traceQuad_aux (gbarInv2D X : Matrix (Fin 2) (Fin 2) ℝ) :
    HasFDerivAt (fun Y : Matrix (Fin 2) (Fin 2) ℝ ↦ (Y * gbarInv2D * Y * gbarInv2D).trace)
      ((2 : ℝ) • traceMulRightCLM2 (gbarInv2D * X * gbarInv2D)) X := by
  have hfun : (fun Y : Matrix (Fin 2) (Fin 2) ℝ ↦ (Y * gbarInv2D * Y * gbarInv2D).trace) =
      fun Y ↦ ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
        (gbarInv2D j k * gbarInv2D l i) * (entryCLM2 i j Y * entryCLM2 k l Y) := by
    funext Y
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, entryCLM2_apply,
      Fin.sum_univ_two]
    ring
  rw [hfun]
  refine (HasFDerivAt.fun_sum (u := Finset.univ) (x := X) fun i _ ↦
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
        HasFDerivAt.fun_sum (u := Finset.univ) fun l _ ↦
          ((entryCLM2 i j).hasFDerivAt.fun_mul (entryCLM2 k l).hasFDerivAt).const_mul
            (gbarInv2D j k * gbarInv2D l i)).congr_fderiv ?_
  ext H
  change (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
      (gbarInv2D j k * gbarInv2D l i) *
        (entryCLM2 i j X * entryCLM2 k l H + entryCLM2 k l X * entryCLM2 i j H)) =
    (2 : ℝ) * traceMulRightCLM2 (gbarInv2D * X * gbarInv2D) H
  simp only [entryCLM2_apply, traceMulRightCLM2_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma hasFDerivAt_mooneyRivlinPreEnergy_general
    (c1 c2 : ℝ) (gbarInv2D X : Matrix (Fin 2) (Fin 2) ℝ) (C33 lamP : ℝ) :
    HasFDerivAt
      (fun Y : Matrix (Fin 2) (Fin 2) ℝ ↦ mooneyRivlinPreEnergy c1 c2 gbarInv2D Y C33 lamP)
      (mooneyRivlinPreFDerivCLM c1 c2 gbarInv2D X C33 lamP) X := by
  have hI1 : HasFDerivAt (fun Y : Matrix (Fin 2) (Fin 2) ℝ ↦ curvilinearI1Pre gbarInv2D Y C33 lamP)
      (lamP ^ 2 • traceMulRightCLM2 gbarInv2D) X := by
    have hfun : (fun Y : Matrix (Fin 2) (Fin 2) ℝ ↦ curvilinearI1Pre gbarInv2D Y C33 lamP) =
        fun Y ↦ lamP ^ 2 * traceMulRightCLM2 gbarInv2D Y + lamP ^ (-4 : ℤ) * C33 := by
      funext Y; rw [curvilinearI1Pre_apply, traceMulRightCLM2_apply]
    rw [hfun]
    exact ((traceMulRightCLM2 gbarInv2D).hasFDerivAt.const_mul (lamP ^ 2)).add_const _
  have hTrSq : HasFDerivAt
      (fun Y : Matrix (Fin 2) (Fin 2) ℝ ↦ curvilinearTrSqPre gbarInv2D Y C33 lamP)
      ((2 * lamP ^ 4) • traceMulRightCLM2 (gbarInv2D * X * gbarInv2D)) X := by
    have hfun : (fun Y : Matrix (Fin 2) (Fin 2) ℝ ↦ curvilinearTrSqPre gbarInv2D Y C33 lamP) =
        fun Y ↦ lamP ^ 4 * (Y * gbarInv2D * Y * gbarInv2D).trace + lamP ^ (-8 : ℤ) * C33 ^ 2 :=
      rfl
    rw [hfun]
    refine (((hasFDerivAt_traceQuad_aux gbarInv2D X).const_mul (lamP ^ 4)).add_const
      (lamP ^ (-8 : ℤ) * C33 ^ 2)).congr_fderiv ?_
    ext H
    change lamP ^ 4 * (2 * traceMulRightCLM2 (gbarInv2D * X * gbarInv2D) H) =
      (2 * lamP ^ 4) * traceMulRightCLM2 (gbarInv2D * X * gbarInv2D) H
    ring
  have hI2 : HasFDerivAt
      (fun Y : Matrix (Fin 2) (Fin 2) ℝ ↦ curvilinearI2Pre gbarInv2D Y C33 lamP)
      ((lamP ^ 4 * (X * gbarInv2D).trace + lamP ^ (-2 : ℤ) * C33) •
          traceMulRightCLM2 gbarInv2D -
        lamP ^ 4 • traceMulRightCLM2 (gbarInv2D * X * gbarInv2D)) X := by
    have hfun : (fun Y : Matrix (Fin 2) (Fin 2) ℝ ↦ curvilinearI2Pre gbarInv2D Y C33 lamP) =
        fun Y ↦ (1 / 2 : ℝ) * (curvilinearI1Pre gbarInv2D Y C33 lamP ^ 2 -
          curvilinearTrSqPre gbarInv2D Y C33 lamP) := rfl
    rw [hfun]
    have hsq0 := hI1.fun_mul hI1
    have hsq : HasFDerivAt
        (fun Y : Matrix (Fin 2) (Fin 2) ℝ ↦ curvilinearI1Pre gbarInv2D Y C33 lamP ^ 2)
        (curvilinearI1Pre gbarInv2D X C33 lamP • (lamP ^ 2 • traceMulRightCLM2 gbarInv2D) +
          curvilinearI1Pre gbarInv2D X C33 lamP • (lamP ^ 2 • traceMulRightCLM2 gbarInv2D)) X := by
      rw [show (fun Y : Matrix (Fin 2) (Fin 2) ℝ ↦ curvilinearI1Pre gbarInv2D Y C33 lamP ^ 2) =
          fun Y ↦ curvilinearI1Pre gbarInv2D Y C33 lamP *
            curvilinearI1Pre gbarInv2D Y C33 lamP from funext fun Y ↦ sq _]
      exact hsq0
    refine ((hsq.sub hTrSq).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext H
    change (1 / 2 : ℝ) *
        ((curvilinearI1Pre gbarInv2D X C33 lamP * (lamP ^ 2 * traceMulRightCLM2 gbarInv2D H) +
          curvilinearI1Pre gbarInv2D X C33 lamP * (lamP ^ 2 * traceMulRightCLM2 gbarInv2D H)) -
          (2 * lamP ^ 4) * traceMulRightCLM2 (gbarInv2D * X * gbarInv2D) H) =
      (lamP ^ 4 * (X * gbarInv2D).trace + lamP ^ (-2 : ℤ) * C33) *
          traceMulRightCLM2 gbarInv2D H -
        lamP ^ 4 * traceMulRightCLM2 (gbarInv2D * X * gbarInv2D) H
    rw [curvilinearI1Pre_apply, traceMulRightCLM2_apply, traceMulRightCLM2_apply]
    have h2 : lamP ^ 2 * lamP ^ (-4 : ℤ) = lamP ^ (-2 : ℤ) := mul_sq_zpow_neg_four lamP
    rw [← h2]
    ring
  have hW : (fun Y : Matrix (Fin 2) (Fin 2) ℝ ↦ mooneyRivlinPreEnergy c1 c2 gbarInv2D Y C33 lamP) =
      fun Y ↦ c1 * (curvilinearI1Pre gbarInv2D Y C33 lamP - 3) +
        c2 * (curvilinearI2Pre gbarInv2D Y C33 lamP - 3) := rfl
  rw [hW]
  refine (((hI1.sub_const 3).const_mul c1).add ((hI2.sub_const 3).const_mul c2)).congr_fderiv ?_
  ext H
  change c1 * (lamP ^ 2 * traceMulRightCLM2 gbarInv2D H) +
      c2 * ((lamP ^ 4 * (X * gbarInv2D).trace + lamP ^ (-2 : ℤ) * C33) *
          traceMulRightCLM2 gbarInv2D H -
        lamP ^ 4 * traceMulRightCLM2 (gbarInv2D * X * gbarInv2D) H) =
    (c1 * lamP ^ 2) * traceMulRightCLM2 gbarInv2D H +
      c2 * ((lamP ^ 4 * (X * gbarInv2D).trace + lamP ^ (-2 : ℤ) * C33) *
          traceMulRightCLM2 gbarInv2D H -
        lamP ^ 4 * traceMulRightCLM2 (gbarInv2D * X * gbarInv2D) H)
  ring

/-- Rigorous Fréchet derivative of `mooneyRivlinPreEnergy` with respect to `C2D`: equals the
Frobenius inner product with `prestretchDWDC2D` for symmetric `gbarInv2D` and `C2D`. -/
theorem hasFDerivAt_mooneyRivlinPreEnergy_C2D
    (c1 c2 : ℝ) {gbarInv2D C2D : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : gbarInv2D.IsSymm) (hC : C2D.IsSymm) (C33 lamP : ℝ) :
    HasFDerivAt
      (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦
        mooneyRivlinPreEnergy c1 c2 gbarInv2D X C33 lamP)
      (frobInnerCLM2 (prestretchDWDC2D c1 c2 gbarInv2D C2D C33 lamP)) C2D := by
  refine (hasFDerivAt_mooneyRivlinPreEnergy_general c1 c2 gbarInv2D C2D C33 lamP).congr_fderiv ?_
  have hprod : (gbarInv2D * C2D * gbarInv2D).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hg.eq, hC.eq, Matrix.mul_assoc]
  ext H
  simp only [frobInnerCLM2_apply, mooneyRivlinPreFDerivCLM, add_apply, sub_apply, smul_apply,
    smul_eq_mul, traceMulRightCLM2_eq_frobInner hg, traceMulRightCLM2_eq_frobInner hprod,
    Matrix.frobInner_eq_sum, prestretchDWDC2D_apply, Fin.sum_univ_two]
  ring

/-- `fderiv` evaluation corollary for `hasFDerivAt_mooneyRivlinPreEnergy_C2D`. -/
theorem fderiv_mooneyRivlinPreEnergy_C2D_apply
    (c1 c2 : ℝ) {gbarInv2D C2D : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : gbarInv2D.IsSymm) (hC : C2D.IsSymm) (C33 lamP : ℝ)
    (H : Matrix (Fin 2) (Fin 2) ℝ) :
    fderiv ℝ (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦
        mooneyRivlinPreEnergy c1 c2 gbarInv2D X C33 lamP) C2D H =
      Matrix.frobInner (prestretchDWDC2D c1 c2 gbarInv2D C2D C33 lamP) H := by
  rw [(hasFDerivAt_mooneyRivlinPreEnergy_C2D c1 c2 hg hC C33 lamP).fderiv, frobInnerCLM2_apply]

/-- Rigorous derivative of `mooneyRivlinPreEnergy` with respect to `C₃₃`, matching Eq. (893). -/
theorem hasDerivAt_mooneyRivlinPreEnergy_C33
    (c1 c2 : ℝ) (gbarInv2D C2D : Matrix (Fin 2) (Fin 2) ℝ) (C33 lamP : ℝ) :
    HasDerivAt (fun t : ℝ ↦ mooneyRivlinPreEnergy c1 c2 gbarInv2D C2D t lamP)
      (prestretchDWDC33 c1 c2 gbarInv2D C2D lamP) C33 := by
  let a := c1 * (lamP ^ 2 * (C2D * gbarInv2D).trace - 3) +
    c2 * ((1 / 2 : ℝ) * lamP ^ 4 *
        ((C2D * gbarInv2D).trace ^ 2 - (C2D * gbarInv2D * C2D * gbarInv2D).trace) - 3)
  have hfun : (fun t : ℝ ↦ mooneyRivlinPreEnergy c1 c2 gbarInv2D C2D t lamP) =
      fun t ↦ a + prestretchDWDC33 c1 c2 gbarInv2D C2D lamP * t := by
    funext t
    rw [mooneyRivlinPreEnergy_apply, curvilinearI1Pre_apply, curvilinearI2Pre_eq_add_mul_C33,
      prestretchDWDC33_apply]
    dsimp only [a]; ring
  rw [hfun]
  have hd := ((hasDerivAt_id C33).const_mul (prestretchDWDC33 c1 c2 gbarInv2D C2D lamP)).const_add a
  exact hd.congr_deriv (mul_one _)

/-- `deriv` evaluation corollary for `hasDerivAt_mooneyRivlinPreEnergy_C33`. -/
theorem deriv_mooneyRivlinPreEnergy_C33
    (c1 c2 : ℝ) (gbarInv2D C2D : Matrix (Fin 2) (Fin 2) ℝ) (C33 lamP : ℝ) :
    deriv (fun t : ℝ ↦ mooneyRivlinPreEnergy c1 c2 gbarInv2D C2D t lamP) C33 =
      prestretchDWDC33 c1 c2 gbarInv2D C2D lamP :=
  (hasDerivAt_mooneyRivlinPreEnergy_C33 c1 c2 gbarInv2D C2D C33 lamP).deriv

/-! ### Active in-plane stress with prestretch and reference-state residual stress -/

/-- Explicit Mooney–Rivlin active in-plane second Piola–Kirchhoff stress tensor with isotropic
prestretch from Eq. (901). -/
def prestretchActiveInPlaneStress (c1 c2 : ℝ) (gbarInv2D C2D CInv2D : Matrix (Fin 2) (Fin 2) ℝ)
    (C33 lam3 lamP eps ΔΦ hbar : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun α β ↦
    2 * (c1 * lamP ^ 2 * gbarInv2D α β +
      c2 * (lamP ^ 4 * ((C2D * gbarInv2D).trace * gbarInv2D α β -
        (gbarInv2D * C2D * gbarInv2D) α β) + lamP ^ (-2 : ℤ) * gbarInv2D α β * C33) -
      lam3 ^ 2 * (c1 * lamP ^ (-4 : ℤ) + c2 * lamP ^ (-2 : ℤ) * (C2D * gbarInv2D).trace) *
        CInv2D α β) -
      lam3 ^ (-2 : ℤ) * eps * (ΔΦ / hbar) ^ 2 * CInv2D α β
theorem prestretchActiveInPlaneStress_def (c1 c2 : ℝ)
    (gbarInv2D C2D CInv2D : Matrix (Fin 2) (Fin 2) ℝ) (C33 lam3 lamP eps ΔΦ hbar : ℝ) :
    prestretchActiveInPlaneStress c1 c2 gbarInv2D C2D CInv2D C33 lam3 lamP eps ΔΦ hbar =
      Matrix.of fun α β ↦
        2 * (c1 * lamP ^ 2 * gbarInv2D α β +
          c2 * (lamP ^ 4 * ((C2D * gbarInv2D).trace * gbarInv2D α β -
            (gbarInv2D * C2D * gbarInv2D) α β) + lamP ^ (-2 : ℤ) * gbarInv2D α β * C33) -
          lam3 ^ 2 * (c1 * lamP ^ (-4 : ℤ) + c2 * lamP ^ (-2 : ℤ) * (C2D * gbarInv2D).trace) *
            CInv2D α β) -
          lam3 ^ (-2 : ℤ) * eps * (ΔΦ / hbar) ^ 2 * CInv2D α β := by rfl
@[simp, grind =] theorem prestretchActiveInPlaneStress_apply (c1 c2 : ℝ)
    (gbarInv2D C2D CInv2D : Matrix (Fin 2) (Fin 2) ℝ)
    (C33 lam3 lamP eps ΔΦ hbar : ℝ) (α β : Fin 2) :
    prestretchActiveInPlaneStress c1 c2 gbarInv2D C2D CInv2D C33 lam3 lamP eps ΔΦ hbar α β =
      2 * (c1 * lamP ^ 2 * gbarInv2D α β +
        c2 * (lamP ^ 4 * ((C2D * gbarInv2D).trace * gbarInv2D α β -
          (gbarInv2D * C2D * gbarInv2D) α β) + lamP ^ (-2 : ℤ) * gbarInv2D α β * C33) -
        lam3 ^ 2 * (c1 * lamP ^ (-4 : ℤ) + c2 * lamP ^ (-2 : ℤ) * (C2D * gbarInv2D).trace) *
          CInv2D α β) -
        lam3 ^ (-2 : ℤ) * eps * (ΔΦ / hbar) ^ 2 * CInv2D α β := by rfl

/-- Substitution of `prestretchDWDC2D` and `prestretchDWDC33` into the plane-stress formula
`2 (∂W/∂C_{αβ} - λ₃² (∂W/∂C₃₃) C^{αβ}) - λ₃⁻² ε (ΔΦ/h̄)² C^{αβ}` yields Eq. (901). -/
theorem prestretchActiveInPlaneStress_eq_planeStress (c1 c2 : ℝ)
    (gbarInv2D C2D CInv2D : Matrix (Fin 2) (Fin 2) ℝ) (C33 lam3 lamP eps ΔΦ hbar : ℝ) :
    prestretchActiveInPlaneStress c1 c2 gbarInv2D C2D CInv2D C33 lam3 lamP eps ΔΦ hbar =
      (2 : ℝ) • (prestretchDWDC2D c1 c2 gbarInv2D C2D C33 lamP -
        (lam3 ^ 2 * prestretchDWDC33 c1 c2 gbarInv2D C2D lamP) • CInv2D) -
        (lam3 ^ (-2 : ℤ) * eps * (ΔΦ / hbar) ^ 2) • CInv2D := by
  ext α β
  simp only [prestretchActiveInPlaneStress_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, prestretchDWDC2D_apply, prestretchDWDC33_apply]

/-- Consistency with `ShellKinematics.inv_shellBlockCauchyGreen`: the in-plane contravariant block
`CInv2D` of `(shellBlockCauchyGreen C2D lam3)⁻¹` equals `C2D⁻¹`. -/
theorem inv_shellBlockCauchyGreen_submatrix {C2D : Matrix (Fin 2) (Fin 2) ℝ} {lam3 : ℝ}
    (hC : C2D.det ≠ 0) (hlam : lam3 ≠ 0) :
    (shellBlockCauchyGreen C2D lam3)⁻¹.submatrix Fin.castSucc Fin.castSucc = C2D⁻¹ := by
  rw [inv_shellBlockCauchyGreen hC hlam]; ext α β; simp

/-- Exact residual in-plane stress in the prestretched reference state (`C2D = gbar2D`,
`gbar2D * gbarInv2D = 1`, `CInv2D = gbarInv2D`, `C33 = 1`, `λ₃ = 1`, `ΔΦ = 0`). -/
theorem prestretchActiveInPlaneStress_reference_state (c1 c2 : ℝ)
    {gbar2D gbarInv2D : Matrix (Fin 2) (Fin 2) ℝ} (hinv : gbar2D * gbarInv2D = 1)
    (lamP eps hbar : ℝ) :
    prestretchActiveInPlaneStress c1 c2 gbarInv2D gbar2D gbarInv2D 1 1 lamP eps 0 hbar =
      (2 * (c1 * (lamP ^ 2 - lamP ^ (-4 : ℤ)) + c2 * (lamP ^ 4 - lamP ^ (-2 : ℤ)))) •
        gbarInv2D := by
  have htr : (gbar2D * gbarInv2D).trace = 2 := by
    rw [hinv, Matrix.trace_one, Fintype.card_fin]; norm_num
  have hmul : gbarInv2D * gbar2D * gbarInv2D = gbarInv2D := by
    rw [Matrix.mul_assoc, hinv, Matrix.mul_one]
  ext α β
  simp only [prestretchActiveInPlaneStress_apply, htr, hmul, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Factored scalar prestress coefficient in the prestretched reference state for `λ_p ≠ 0`,
and positivity / zero-at-unity properties in the unit-metric reference state (`ḡ_2D = I`). -/
theorem inplaneStress_prestretched_reference_state (c1 c2 lamP eps hbar : ℝ) :
    (lamP ≠ 0 →
      prestretchActiveInPlaneStress c1 c2 1 1 1 1 1 lamP eps 0 hbar =
        (2 * (lamP ^ 2 - lamP ^ (-4 : ℤ)) * (c1 + c2 * lamP ^ 2)) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    prestretchActiveInPlaneStress c1 c2 1 1 1 1 1 1 eps 0 hbar = 0 ∧
    (1 < lamP → 0 < c1 → 0 ≤ c2 → ∀ α : Fin 2,
      0 < prestretchActiveInPlaneStress c1 c2 1 1 1 1 1 lamP eps 0 hbar α α) := by
  have href := prestretchActiveInPlaneStress_reference_state c1 c2
    (Matrix.mul_one (1 : Matrix (Fin 2) (Fin 2) ℝ)) lamP eps hbar
  have hfac : lamP ≠ 0 →
      prestretchActiveInPlaneStress c1 c2 1 1 1 1 1 lamP eps 0 hbar =
        (2 * (lamP ^ 2 - lamP ^ (-4 : ℤ)) * (c1 + c2 * lamP ^ 2)) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun hlam ↦ by
    rw [href]; congr 1
    rw [zpow_neg_four, zpow_neg_two]; field_simp [hlam]
  refine ⟨hfac, ?_, ?_⟩
  · rw [prestretchActiveInPlaneStress_reference_state c1 c2
      (Matrix.mul_one (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 eps hbar]
    simp
  · intro hlam hc1 hc2 α
    have hne : lamP ≠ 0 := by linarith
    rw [hfac hne, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have hpow4 : 1 < lamP ^ 4 := one_lt_pow₀ hlam (by norm_num)
    have hinv4 : lamP ^ (-4 : ℤ) < 1 := by rw [zpow_neg_four]; exact inv_lt_one_of_one_lt₀ hpow4
    have hpow2 : 1 < lamP ^ 2 := one_lt_pow₀ hlam (by norm_num)
    have hdiff : 0 < lamP ^ 2 - lamP ^ (-4 : ℤ) := by linarith
    have hmod : 0 < c1 + c2 * lamP ^ 2 := by positivity
    positivity

/-! ### Second derivatives with prestretch and Eq. (909) erratum -/

/-- Mathematically exact second derivative `∂²W_mech / (∂C_{αβ} ∂C_{γδ})` for Mooney–Rivlin
with isotropic prestretch (Eq. 909 with the omitted minus sign restored). -/
def prestretchD2WDC2D (c2 : ℝ) (gbarInv2D : Matrix (Fin 2) (Fin 2) ℝ) (lamP : ℝ)
    (α β γ δ : Fin 2) : ℝ :=
  c2 * lamP ^ 4 *
    (gbarInv2D α β * gbarInv2D γ δ -
      (1 / 2 : ℝ) * (gbarInv2D α γ * gbarInv2D β δ + gbarInv2D α δ * gbarInv2D β γ))
theorem prestretchD2WDC2D_def :
    prestretchD2WDC2D = fun c2 gbarInv2D lamP α β γ δ ↦
      c2 * lamP ^ 4 *
        (gbarInv2D α β * gbarInv2D γ δ -
          (1 / 2 : ℝ) * (gbarInv2D α γ * gbarInv2D β δ + gbarInv2D α δ * gbarInv2D β γ)) := by
  rfl
@[simp, grind =] theorem prestretchD2WDC2D_apply
    (c2 : ℝ) (gbarInv2D : Matrix (Fin 2) (Fin 2) ℝ) (lamP : ℝ) (α β γ δ : Fin 2) :
    prestretchD2WDC2D c2 gbarInv2D lamP α β γ δ =
      c2 * lamP ^ 4 *
        (gbarInv2D α β * gbarInv2D γ δ -
          (1 / 2 : ℝ) * (gbarInv2D α γ * gbarInv2D β δ + gbarInv2D α δ * gbarInv2D β γ)) := by
  rfl

/-- Minor left-pair symmetry of `prestretchD2WDC2D` when `gbarInv2D` is symmetric. -/
theorem prestretchD2WDC2D_symm_left (c2 : ℝ) {gbarInv2D : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : gbarInv2D.IsSymm) (lamP : ℝ) (α β γ δ : Fin 2) :
    prestretchD2WDC2D c2 gbarInv2D lamP β α γ δ =
      prestretchD2WDC2D c2 gbarInv2D lamP α β γ δ := by
  simp only [prestretchD2WDC2D_apply, hg.apply β α]; ring

/-- Minor right-pair symmetry of `prestretchD2WDC2D` when `gbarInv2D` is symmetric. -/
theorem prestretchD2WDC2D_symm_right (c2 : ℝ) {gbarInv2D : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : gbarInv2D.IsSymm) (lamP : ℝ) (α β γ δ : Fin 2) :
    prestretchD2WDC2D c2 gbarInv2D lamP α β δ γ =
      prestretchD2WDC2D c2 gbarInv2D lamP α β γ δ := by
  simp only [prestretchD2WDC2D_apply, hg.apply δ γ]; ring

/-- Major pair symmetry `(α, β) ↔ (γ, δ)` of `prestretchD2WDC2D` when `gbarInv2D` is
symmetric. -/
theorem prestretchD2WDC2D_symm_major (c2 : ℝ) {gbarInv2D : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : gbarInv2D.IsSymm) (lamP : ℝ) (α β γ δ : Fin 2) :
    prestretchD2WDC2D c2 gbarInv2D lamP γ δ α β =
      prestretchD2WDC2D c2 gbarInv2D lamP α β γ δ := by
  simp only [prestretchD2WDC2D_apply, hg.apply γ α, hg.apply δ β, hg.apply γ β, hg.apply δ α]
  ring

/-- Literally printed (erroneous) expression in Eq. (909), where the minus sign between
`ḡ^{αβ} ḡ^{γδ}` and `(1/2)(ḡ^{αγ} ḡ^{βδ} + ḡ^{αδ} ḡ^{βγ})` was omitted. -/
def prestretchD2WDC2DPrinted (c2 : ℝ) (gbarInv2D : Matrix (Fin 2) (Fin 2) ℝ) (lamP : ℝ)
    (α β γ δ : Fin 2) : ℝ :=
  c2 * lamP ^ 4 *
    (gbarInv2D α β * gbarInv2D γ δ *
      ((1 / 2 : ℝ) * (gbarInv2D α γ * gbarInv2D β δ + gbarInv2D α δ * gbarInv2D β γ)))
theorem prestretchD2WDC2DPrinted_def :
    prestretchD2WDC2DPrinted = fun c2 gbarInv2D lamP α β γ δ ↦
      c2 * lamP ^ 4 *
        (gbarInv2D α β * gbarInv2D γ δ *
          ((1 / 2 : ℝ) * (gbarInv2D α γ * gbarInv2D β δ + gbarInv2D α δ * gbarInv2D β γ))) := by
  rfl
@[simp, grind =] theorem prestretchD2WDC2DPrinted_apply
    (c2 : ℝ) (gbarInv2D : Matrix (Fin 2) (Fin 2) ℝ) (lamP : ℝ) (α β γ δ : Fin 2) :
    prestretchD2WDC2DPrinted c2 gbarInv2D lamP α β γ δ =
      c2 * lamP ^ 4 *
        (gbarInv2D α β * gbarInv2D γ δ *
          ((1 / 2 : ℝ) * (gbarInv2D α γ * gbarInv2D β δ + gbarInv2D α δ * gbarInv2D β γ))) := by
  rfl

/-- Mixed second derivative `∂²W_mech / (∂C_{αβ} ∂C₃₃) = c₂ λ_p⁻² ḡ^{αβ}` from Eq. (910). -/
def prestretchD2WDC2DC33 (c2 : ℝ) (gbarInv2D : Matrix (Fin 2) (Fin 2) ℝ) (lamP : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (c2 * lamP ^ (-2 : ℤ)) • gbarInv2D
theorem prestretchD2WDC2DC33_def (c2 : ℝ) (gbarInv2D : Matrix (Fin 2) (Fin 2) ℝ) (lamP : ℝ) :
    prestretchD2WDC2DC33 c2 gbarInv2D lamP = (c2 * lamP ^ (-2 : ℤ)) • gbarInv2D := by rfl
@[simp, grind =] theorem prestretchD2WDC2DC33_apply
    (c2 : ℝ) (gbarInv2D : Matrix (Fin 2) (Fin 2) ℝ) (lamP : ℝ) (α β : Fin 2) :
    prestretchD2WDC2DC33 c2 gbarInv2D lamP α β = c2 * lamP ^ (-2 : ℤ) * gbarInv2D α β := by rfl

/-- Continuous linear Fréchet derivative map of `prestretchDWDC2D` with respect to `C2D`. -/
def prestretchDWDC2DLinear (c2 : ℝ) (gbarInv2D : Matrix (Fin 2) (Fin 2) ℝ) (lamP : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  { toLinearMap :=
      { toFun := fun H ↦ Matrix.of fun α β ↦
          c2 * lamP ^ 4 * ((H * gbarInv2D).trace * gbarInv2D α β - (gbarInv2D * H * gbarInv2D) α β)
        map_add' := fun H₁ H₂ ↦ by
          ext α β
          simp only [Matrix.of_apply, Matrix.add_apply, Matrix.add_mul, Matrix.mul_add,
            Matrix.trace_add]
          ring
        map_smul' := fun r H ↦ by
          ext α β
          simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.trace_smul, smul_eq_mul, RingHom.id_apply]
          ring }
    cont := by
      refine continuous_pi fun α ↦ continuous_pi fun β ↦ ?_
      let e (i j : Fin 2) : Continuous fun H : Matrix (Fin 2) (Fin 2) ℝ ↦ H i j :=
        (continuous_apply j).comp (continuous_apply i)
      have htr : Continuous fun H : Matrix (Fin 2) (Fin 2) ℝ ↦ (H * gbarInv2D).trace := by
        have hc : Continuous fun H : Matrix (Fin 2) (Fin 2) ℝ ↦
            (H 0 0 * gbarInv2D 0 0 + H 0 1 * gbarInv2D 1 0) +
              (H 1 0 * gbarInv2D 0 1 + H 1 1 * gbarInv2D 1 1) :=
          (((e 0 0).fun_mul continuous_const).fun_add
            ((e 0 1).fun_mul continuous_const)).fun_add
            (((e 1 0).fun_mul continuous_const).fun_add ((e 1 1).fun_mul continuous_const))
        simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two] using hc
      have hmul : Continuous fun H : Matrix (Fin 2) (Fin 2) ℝ ↦
          (gbarInv2D * H * gbarInv2D) α β := by
        have hc : Continuous fun H : Matrix (Fin 2) (Fin 2) ℝ ↦
            (gbarInv2D α 0 * H 0 0 + gbarInv2D α 1 * H 1 0) * gbarInv2D 0 β +
              (gbarInv2D α 0 * H 0 1 + gbarInv2D α 1 * H 1 1) * gbarInv2D 1 β :=
          (((continuous_const.fun_mul (e 0 0)).fun_add
            (continuous_const.fun_mul (e 1 0))).fun_mul continuous_const).fun_add
            (((continuous_const.fun_mul (e 0 1)).fun_add
              (continuous_const.fun_mul (e 1 1))).fun_mul continuous_const)
        simpa only [Matrix.mul_apply, Fin.sum_univ_two] using hc
      exact continuous_const.fun_mul ((htr.fun_mul continuous_const).fun_sub hmul) }
theorem prestretchDWDC2DLinear_def (c2 : ℝ) (gbarInv2D : Matrix (Fin 2) (Fin 2) ℝ) (lamP : ℝ) :
    ⇑(prestretchDWDC2DLinear c2 gbarInv2D lamP) = fun H ↦
      Matrix.of fun α β ↦
        c2 * lamP ^ 4 *
          ((H * gbarInv2D).trace * gbarInv2D α β - (gbarInv2D * H * gbarInv2D) α β) := by rfl
@[simp, grind =] theorem prestretchDWDC2DLinear_apply
    (c2 : ℝ) (gbarInv2D : Matrix (Fin 2) (Fin 2) ℝ) (lamP : ℝ)
    (H : Matrix (Fin 2) (Fin 2) ℝ) (α β : Fin 2) :
    prestretchDWDC2DLinear c2 gbarInv2D lamP H α β =
      c2 * lamP ^ 4 *
        ((H * gbarInv2D).trace * gbarInv2D α β - (gbarInv2D * H * gbarInv2D) α β) := by rfl

/-- Exact contraction of `prestretchD2WDC2D` with a symmetric matrix variation `H` agrees with
`prestretchDWDC2DLinear`. -/
theorem prestretchDWDC2DLinear_eq_sum_of_isSymm (c2 : ℝ) {gbarInv2D H : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : gbarInv2D.IsSymm) (hH : H.IsSymm) (lamP : ℝ) (α β : Fin 2) :
    prestretchDWDC2DLinear c2 gbarInv2D lamP H α β =
      ∑ γ : Fin 2, ∑ δ : Fin 2, prestretchD2WDC2D c2 gbarInv2D lamP α β γ δ * H γ δ := by
  have h1 : ∑ γ : Fin 2, ∑ δ : Fin 2, gbarInv2D γ δ * H γ δ = (H * gbarInv2D).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ by
      rw [hg.apply δ γ, mul_comm]
  have h2 : ∑ γ : Fin 2, ∑ δ : Fin 2, gbarInv2D α γ * gbarInv2D β δ * H γ δ =
      (gbarInv2D * H * gbarInv2D) α β := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun δ _ ↦ Finset.sum_congr rfl fun γ _ ↦ by
      rw [hg.apply β δ]; ring
  have h3 : ∑ γ : Fin 2, ∑ δ : Fin 2, gbarInv2D α δ * gbarInv2D β γ * H γ δ =
      (gbarInv2D * H * gbarInv2D) α β := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ by
      rw [hg.apply β γ, hH.apply δ γ]; ring
  have hsplit : (∑ γ : Fin 2, ∑ δ : Fin 2,
      prestretchD2WDC2D c2 gbarInv2D lamP α β γ δ * H γ δ) =
      c2 * lamP ^ 4 * (gbarInv2D α β * (∑ γ : Fin 2, ∑ δ : Fin 2, gbarInv2D γ δ * H γ δ) -
        (1 / 2 : ℝ) * ((∑ γ : Fin 2, ∑ δ : Fin 2, gbarInv2D α γ * gbarInv2D β δ * H γ δ) +
          (∑ γ : Fin 2, ∑ δ : Fin 2, gbarInv2D α δ * gbarInv2D β γ * H γ δ))) := by
    simp only [prestretchD2WDC2D_apply]
    simp_rw [mul_sub, sub_mul, mul_add, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
  rw [hsplit, h1, h2, h3, prestretchDWDC2DLinear_apply]
  ring

/-- Exact Fréchet derivative of `prestretchDWDC2D` with respect to `C2D`. -/
theorem hasFDerivAt_prestretchDWDC2D_C2D
    (c1 c2 : ℝ) (gbarInv2D C2D : Matrix (Fin 2) (Fin 2) ℝ) (C33 lamP : ℝ) :
    HasFDerivAt
      (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ prestretchDWDC2D c1 c2 gbarInv2D X C33 lamP)
      (prestretchDWDC2DLinear c2 gbarInv2D lamP) C2D := by
  have hfun : (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ prestretchDWDC2D c1 c2 gbarInv2D X C33 lamP) =
      fun X ↦ prestretchDWDC2DLinear c2 gbarInv2D lamP X +
        (c1 * lamP ^ 2 + c2 * lamP ^ (-2 : ℤ) * C33) • gbarInv2D := by
    funext X; ext α β
    simp only [prestretchDWDC2D_apply, Matrix.add_apply, prestretchDWDC2DLinear_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hfun]
  exact (prestretchDWDC2DLinear c2 gbarInv2D lamP).hasFDerivAt.add_const _

/-- For symmetric `gbarInv2D` and `H`, the directional derivative of `prestretchDWDC2D` wrt `C2D`
contracts `prestretchD2WDC2D` against `H`. -/
theorem fderiv_prestretchDWDC2D_C2D_eq_sum_of_isSymm
    (c1 c2 : ℝ) {gbarInv2D C2D H : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : gbarInv2D.IsSymm) (hH : H.IsSymm) (C33 lamP : ℝ) (α β : Fin 2) :
    fderiv ℝ (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦
        prestretchDWDC2D c1 c2 gbarInv2D X C33 lamP) C2D H α β =
      ∑ γ : Fin 2, ∑ δ : Fin 2, prestretchD2WDC2D c2 gbarInv2D lamP α β γ δ * H γ δ := by
  rw [(hasFDerivAt_prestretchDWDC2D_C2D c1 c2 gbarInv2D C2D C33 lamP).fderiv,
    prestretchDWDC2DLinear_eq_sum_of_isSymm c2 hg hH]

/-- Second Fréchet derivative of `mooneyRivlinPreEnergy` itself with respect to `C2D` along
symmetric variations `(H₁, H₂)` equals the fourth-order contraction with `prestretchD2WDC2D`. -/
theorem second_fderiv_mooneyRivlinPreEnergy_C2D
    (c1 c2 : ℝ) {gbarInv2D H₁ H₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : gbarInv2D.IsSymm) (hH₁ : H₁.IsSymm) (hH₂ : H₂.IsSymm)
    (C2D : Matrix (Fin 2) (Fin 2) ℝ) (C33 lamP : ℝ) :
    fderiv ℝ (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦
        fderiv ℝ (fun Y : Matrix (Fin 2) (Fin 2) ℝ ↦
          mooneyRivlinPreEnergy c1 c2 gbarInv2D Y C33 lamP) X H₁) C2D H₂ =
      ∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2, ∑ δ : Fin 2,
        prestretchD2WDC2D c2 gbarInv2D lamP α β γ δ * H₁ α β * H₂ γ δ := by
  have hcyc (X : Matrix (Fin 2) (Fin 2) ℝ) :
      (H₁ * (gbarInv2D * X * gbarInv2D)).trace = (X * (gbarInv2D * H₁ * gbarInv2D)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hf1 : (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦
      fderiv ℝ (fun Y : Matrix (Fin 2) (Fin 2) ℝ ↦
        mooneyRivlinPreEnergy c1 c2 gbarInv2D Y C33 lamP) X H₁) =
      fun X ↦ ((c2 * lamP ^ 4 * (H₁ * gbarInv2D).trace) * traceMulRightCLM2 gbarInv2D X -
        (c2 * lamP ^ 4) * traceMulRightCLM2 (gbarInv2D * H₁ * gbarInv2D) X) +
        (c1 * lamP ^ 2 + c2 * lamP ^ (-2 : ℤ) * C33) * (H₁ * gbarInv2D).trace := by
    funext X
    rw [(hasFDerivAt_mooneyRivlinPreEnergy_general c1 c2 gbarInv2D X C33 lamP).fderiv]
    simp only [mooneyRivlinPreFDerivCLM, add_apply, sub_apply, smul_apply, smul_eq_mul,
      traceMulRightCLM2_apply, hcyc]
    ring
  have hd1 := ((traceMulRightCLM2 gbarInv2D).hasFDerivAt (x := C2D)).const_mul
    (c2 * lamP ^ 4 * (H₁ * gbarInv2D).trace)
  have hd2 :=
    ((traceMulRightCLM2 (gbarInv2D * H₁ * gbarInv2D)).hasFDerivAt (x := C2D)).const_mul
      (c2 * lamP ^ 4)
  have hd := (hd1.fun_sub hd2).add_const
    ((c1 * lamP ^ 2 + c2 * lamP ^ (-2 : ℤ) * C33) * (H₁ * gbarInv2D).trace)
  have hcongr := congrArg (· H₂) hd.fderiv
  change fderiv ℝ _ C2D H₂ =
      (c2 * lamP ^ 4 * (H₁ * gbarInv2D).trace) * traceMulRightCLM2 gbarInv2D H₂ -
        (c2 * lamP ^ 4) * traceMulRightCLM2 (gbarInv2D * H₁ * gbarInv2D) H₂ at hcongr
  rw [traceMulRightCLM2_apply, traceMulRightCLM2_apply] at hcongr
  rw [hf1, hcongr]
  have hg01 : gbarInv2D 1 0 = gbarInv2D 0 1 := hg.apply 0 1
  have h10 : H₁ 1 0 = H₁ 0 1 := hH₁.apply 0 1
  have h20 : H₂ 1 0 = H₂ 0 1 := hH₂.apply 0 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
    prestretchD2WDC2D_apply, hg01, h10, h20]
  ring

/-- Mixed second derivative `∂/∂C₃₃ (∂W_mech/∂C_{αβ}) = c₂ λ_p⁻² ḡ^{αβ}` from Eq. (910). -/
theorem hasDerivAt_prestretchDWDC2D_C33
    (c1 c2 : ℝ) (gbarInv2D C2D : Matrix (Fin 2) (Fin 2) ℝ) (C33 lamP : ℝ) (α β : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ prestretchDWDC2D c1 c2 gbarInv2D C2D t lamP α β)
      (prestretchD2WDC2DC33 c2 gbarInv2D lamP α β) C33 := by
  let a := c1 * lamP ^ 2 * gbarInv2D α β +
    c2 * lamP ^ 4 * ((C2D * gbarInv2D).trace * gbarInv2D α β -
      (gbarInv2D * C2D * gbarInv2D) α β)
  have hfun : (fun t : ℝ ↦ prestretchDWDC2D c1 c2 gbarInv2D C2D t lamP α β) =
      fun t ↦ a + prestretchD2WDC2DC33 c2 gbarInv2D lamP α β * t := by
    funext t
    simp only [prestretchDWDC2D_apply, prestretchD2WDC2DC33_apply, a]; ring
  rw [hfun]
  have hd :=
    ((hasDerivAt_id C33).const_mul (prestretchD2WDC2DC33 c2 gbarInv2D lamP α β)).const_add a
  exact hd.congr_deriv (mul_one _)

/-- Mixed Maxwell symmetry: Fréchet derivative of `∂W_mech/∂C₃₃` with respect to `C2D`. -/
theorem hasFDerivAt_prestretchDWDC33_C2D
    (c1 c2 : ℝ) {gbarInv2D : Matrix (Fin 2) (Fin 2) ℝ} (hg : gbarInv2D.IsSymm)
    (C2D : Matrix (Fin 2) (Fin 2) ℝ) (lamP : ℝ) :
    HasFDerivAt (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ prestretchDWDC33 c1 c2 gbarInv2D X lamP)
      (frobInnerCLM2 (prestretchD2WDC2DC33 c2 gbarInv2D lamP)) C2D := by
  have hfun : (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ prestretchDWDC33 c1 c2 gbarInv2D X lamP) =
      fun X ↦ (c2 * lamP ^ (-2 : ℤ)) * traceMulRightCLM2 gbarInv2D X +
        c1 * lamP ^ (-4 : ℤ) := by
    funext X; rw [prestretchDWDC33_apply, traceMulRightCLM2_apply]; ring
  rw [hfun]
  refine ((((traceMulRightCLM2 gbarInv2D).hasFDerivAt (x := C2D)).const_mul
    (c2 * lamP ^ (-2 : ℤ))).add_const (c1 * lamP ^ (-4 : ℤ))).congr_fderiv ?_
  ext H
  change (c2 * lamP ^ (-2 : ℤ)) * traceMulRightCLM2 gbarInv2D H =
    frobInnerCLM2 (prestretchD2WDC2DC33 c2 gbarInv2D lamP) H
  rw [traceMulRightCLM2_eq_frobInner hg, frobInnerCLM2_apply, prestretchD2WDC2DC33_def,
    Matrix.frobInner_smul_left]

/-- Second derivative `∂²W_mech / ∂C₃₃² = 0` from Eq. (911). -/
theorem hasDerivAt_prestretchDWDC33_C33
    (c1 c2 : ℝ) (gbarInv2D C2D : Matrix (Fin 2) (Fin 2) ℝ) (C33 lamP : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ prestretchDWDC33 c1 c2 gbarInv2D C2D lamP) 0 C33 :=
  hasDerivAt_const C33 _

/-- Direct second derivative `∂²W_mech / ∂C₃₃² = 0` on `mooneyRivlinPreEnergy` itself. -/
theorem hasDerivAt_deriv_mooneyRivlinPreEnergy_C33
    (c1 c2 : ℝ) (gbarInv2D C2D : Matrix (Fin 2) (Fin 2) ℝ) (C33 lamP : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ deriv (fun t : ℝ ↦ mooneyRivlinPreEnergy c1 c2 gbarInv2D C2D t lamP) s)
      0 C33 := by
  have hfun :
      (fun s : ℝ ↦ deriv (fun t : ℝ ↦ mooneyRivlinPreEnergy c1 c2 gbarInv2D C2D t lamP) s) =
        fun _ ↦ prestretchDWDC33 c1 c2 gbarInv2D C2D lamP :=
    funext fun s ↦ deriv_mooneyRivlinPreEnergy_C33 c1 c2 gbarInv2D C2D s lamP
  rw [hfun]
  exact hasDerivAt_const C33 _

/-- Genuine-carrier counterexample documenting the omission of the `-` sign in printed Eq.
(909): on the unit reference metric `ḡ⁻¹ = I` with `c₂ = 1, λ_p = 1`,
`prestretchD2WDC2D` and the true symmetric second Fréchet derivative of `mooneyRivlinPreEnergy`
at `C₂D = I, C₃₃ = 1` both vanish for `α = β = γ = δ = 0` (`E₀₀`), whereas the literally printed
formula `prestretchD2WDC2DPrinted` equals `1 ≠ 0`. -/
theorem erratum_eq909_prestretchD2WDC2D_counterexample (c1 : ℝ) :
    let E00 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    E00.IsSymm ∧
      prestretchD2WDC2D 1 1 1 0 0 0 0 = 0 ∧
      prestretchD2WDC2DPrinted 1 1 1 0 0 0 0 = 1 ∧
      prestretchD2WDC2D 1 1 1 0 0 0 0 ≠ prestretchD2WDC2DPrinted 1 1 1 0 0 0 0 ∧
      fderiv ℝ (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦
        fderiv ℝ (fun Y : Matrix (Fin 2) (Fin 2) ℝ ↦
          mooneyRivlinPreEnergy c1 1 1 Y 1 1) X E00) 1 E00 = 0 ∧
      (∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2, ∑ δ : Fin 2,
        prestretchD2WDC2DPrinted 1 1 1 α β γ δ * E00 α β * E00 γ δ) = 1 := by
  let E00 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  have hE00 : E00.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [E00]
  have hcorrect : prestretchD2WDC2D 1 1 1 0 0 0 0 = 0 := by
    simp [prestretchD2WDC2D_apply]; norm_num
  have hprinted : prestretchD2WDC2DPrinted 1 1 1 0 0 0 0 = 1 := by
    simp [prestretchD2WDC2DPrinted_apply]; norm_num
  have htrue :
      fderiv ℝ (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦
        fderiv ℝ (fun Y : Matrix (Fin 2) (Fin 2) ℝ ↦
          mooneyRivlinPreEnergy c1 1 1 Y 1 1) X E00) 1 E00 = 0 := by
    rw [second_fderiv_mooneyRivlinPreEnergy_C2D c1 1 Matrix.isSymm_one hE00 hE00]
    simp [E00, Fin.sum_univ_two, prestretchD2WDC2D_apply]; norm_num
  have hcontr :
      (∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2, ∑ δ : Fin 2,
        prestretchD2WDC2DPrinted 1 1 1 α β γ δ * E00 α β * E00 γ δ) = 1 := by
    simp [E00, Fin.sum_univ_two, prestretchD2WDC2DPrinted_apply]; norm_num
  exact ⟨hE00, hcorrect, hprinted, by rw [hcorrect, hprinted]; norm_num, htrue, hcontr⟩

/-- Non-degenerate intended-domain witness: an isochorically prestretched shell configuration
(`λ_p = 2`, `F = diag(3/2, 2/3, 1)`, `c₁ = 1`, `c₂ = 1/2`) jointly satisfying unimodularity of
`F_p` and `F_total`, positive definiteness of `C_total ≠ I`, and strictly positive tensile
prestress in the prestretched reference state. -/
theorem exists_nontrivial_prestretched_shell_state :
    let F : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(3 / 2 : ℝ), 2 / 3, 1]
    let Fp := isotropicPrestretchGrad 2
    let Ctot := totalCauchyGreen (shellBlockCauchyGreen 1 1) Fp
    Fp.det = 1 ∧ (totalDeformGrad F Fp).det = 1 ∧ Ctot ≠ 1 ∧ Ctot.PosDef ∧
      0 < prestretchActiveInPlaneStress 1 (1 / 2) 1 1 1 1 1 2 1 0 1 0 0 := by
  let F : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(3 / 2 : ℝ), 2 / 3, 1]
  let Fp := isotropicPrestretchGrad 2
  let Ctot := totalCauchyGreen (shellBlockCauchyGreen 1 1) Fp
  have hFp : Fp.det = 1 := det_isotropicPrestretchGrad (by norm_num)
  have hFdet : F.det = 1 := by simp [F, Matrix.det_diagonal, Fin.prod_univ_three]
  have htotDet : (totalDeformGrad F Fp).det = 1 := by
    rw [det_totalDeformGrad_isotropicPrestretchGrad F (by norm_num), hFdet]
  have hne : Ctot ≠ 1 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h
    simp [Ctot, Fp, totalCauchyGreen_shellBlock, shellBlockCauchyGreen_def] at h00
    norm_num at h00
  have hpd : Ctot.PosDef := by
    refine posDef_totalCauchyGreen ?_ (by rw [hFp]; norm_num)
    have h1 : shellBlockCauchyGreen (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [shellBlockCauchyGreen_def]
    rw [h1, ← Matrix.rightCauchyGreen_one]
    exact posDef_rightCauchyGreen (by norm_num)
  have hstress :
      0 < prestretchActiveInPlaneStress 1 (1 / 2) 1 1 1 1 1 2 1 0 1 0 0 :=
    (inplaneStress_prestretched_reference_state 1 (1 / 2) 2 1 1).2.2
      (by norm_num) (by norm_num) (by norm_num) 0
  exact ⟨hFp, htotDet, hne, hpd, hstress⟩

end

end Papers.arxiv_2606_30674

end
