module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosper Rosaire Mama Assandje, Frédéric
   Barbaresco, Romain Nimpa Pefoukeu, Michel Bertrand Djiadeu Ngaha, Nozah Mba Frankel,
   "Geometric Dissipation Structures and the Koszul Form", arXiv:2609.30976,
   https://arxiv.org/abs/2609.30976. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2609.30976/README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2609_30976.UpperHalfPlaneMomentMap

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Koszul Thermodynamic Potentials, Legendre Diffeomorphism, and Fisher–Souriau Metric

Under standard Lean axioms, this module formalizes the algebraic and differential core of the
Koszul thermodynamic potential, Legendre duality, and Fisher–Souriau Hessian metric on
`sl(2, ℝ)` and `sl(2, ℝ)*` from Section 3 (`\label{tho1}`, lines 756–845), Section 6 (lines
1250–1269), and Appendices A1–A2 (`\label{secA1}`, `\label{secA2}`, lines 1812–1854) of Prosper
Rosaire Mama Assandje, Frédéric Barbaresco, Romain Nimpa Pefoukeu, Michel Bertrand Djiadeu Ngaha,
and Nozah Mba Frankel, *"Geometric Dissipation Structures and the Koszul Form"*
(`arXiv:2609.30976v1`), directly on `LieAlgebra.SpecialLinear.sl (Fin 2) ℝ` and its dual.

## Main declarations

* Lorentzian cones & `SL(2, ℝ)` invariance: `sl2ConeQuad`, `sl2ConeQuad_eq_det`,
  `sl2ConeQuad_sl2Adjoint`, `koszulCone`, `koszulLowerCone`, `koszulUpperCone`,
  `convex_koszulLowerCone`, `convex_koszulUpperCone`, `sl2Adjoint_mem_koszulLowerCone`,
  `sl2Adjoint_mem_koszulUpperCone`, `sl2DualConeQuad`, `koszulDualCone`, `koszulDualLowerCone`,
  `koszulDualUpperCone`, `trueKoszulDualLowerCone`.
* Potentials & Appendix A1 Koszul 1-form: `koszulPotential`, `partitionKoszulPotential`,
  `contDiffOn_koszulPotential`, `koszulLegendreMap`, `koszulLegendreMap_coord_zero`–`two`,
  `koszulLegendreMap_self_apply`, `partitionKoszulLegendreMap`.
* Global Legendre diffeomorphisms, conjugate potential & errata counterexamples (Appendix A2):
  `koszulLegendreInv`, `koszulLegendreConeEquiv`, `koszulLegendreLowerEquiv`,
  `koszulLegendreUpperEquiv`, `partitionKoszulLegendreInv`, `partitionKoszulLegendreLowerEquiv`,
  `koszulConjugatePotential`, `fderiv_koszulConjugatePotential_apply`, `appendixA2ClaimedInv`,
  `appendixA2ClaimedInv_koszulLegendreMap_neg_ne`, `printedLegendreRelation_neg_ne`.
* Exact `3 × 3` Hessian / Fisher–Souriau matrix & `IsHessianMetric`: `koszulHessianMatrix`,
  `fisherSouriauMatrix`, `hessianBilinForm_koszulPotential_basis`, `koszulHessianMatrix_det`,
  `fisherSouriauMatrix_det`, `not_posDef_koszulPotential`, `isHessianMetric_neg_koszulPotential`,
  `isHessianMetric_neg_koszulPotential_lowerCone`.

## Source correspondence & errata

`Manuscript1.tex` (`arXiv:2609.30976v1`, Section 3 `\label{tho1}`, Appendices `\label{secA1}` and
`\label{secA2}`). Compiling counterexamples verify and repair: (1) the Appendix A2 inverse
expression (`appendixA2ClaimedInv` vs `koszulLegendreInv`), (2) the printed coordinate relation
`β_i = (Q_i - 1) ∂_{Q_i}(Φ ∘ Θ⁻¹)` vs `β = dΦ*(Q)`, and (3) negative definiteness of `Hess(Φ)`
vs positive definiteness of `fisherSouriauMatrix = -Hess(Φ)`.
-/

public section
noncomputable section
namespace Papers.arxiv_2609_30976

open Filter Function Matrix Module Set Topology
open scoped ContDiff Matrix Matrix.Norms.Operator MatrixGroups Topology

attribute [local instance] Matrix.linftyOpTopologicalSpace
local notation "sl2R" => LieAlgebra.SpecialLinear.sl (Fin 2) ℝ

/-- Scoped `NormedAddCommGroup` on `Dual ℝ sl(2, ℝ)` induced by `sl2DualCoordEquiv`. -/
scoped instance instNormedAddCommGroupSl2Dual : NormedAddCommGroup (Dual ℝ sl2R) :=
  NormedAddCommGroup.induced (Dual ℝ sl2R) (Fin 3 → ℝ) sl2DualCoordEquiv
    sl2DualCoordEquiv.injective

/-- Scoped `NormedSpace ℝ` on `Dual ℝ sl(2, ℝ)` induced by `sl2DualCoordEquiv`. -/
scoped instance instNormedSpaceSl2Dual : NormedSpace ℝ (Dual ℝ sl2R) :=
  NormedSpace.induced ℝ (Dual ℝ sl2R) (Fin 3 → ℝ) sl2DualCoordEquiv

private instance instFiniteDimensionalSl2R : FiniteDimensional ℝ sl2R :=
  Module.Finite.equiv sl2CoordEquiv.symm
private instance instFiniteDimensionalSl2Dual : FiniteDimensional ℝ (Dual ℝ sl2R) :=
  Module.Finite.equiv sl2DualCoordEquiv.symm
private def sl2CoordCLE : sl2R ≃L[ℝ] (Fin 3 → ℝ) := sl2CoordEquiv.toContinuousLinearEquiv
private def sl2DualCoordCLE : Dual ℝ sl2R ≃L[ℝ] (Fin 3 → ℝ) :=
  sl2DualCoordEquiv.toContinuousLinearEquiv
private def sl2CoordCLM (i : Fin 3) : sl2R →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp sl2CoordCLE.toContinuousLinearMap
private def sl2DualCoordCLM (i : Fin 3) : Dual ℝ sl2R →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp sl2DualCoordCLE.toContinuousLinearMap
@[simp] private theorem sl2CoordCLM_apply (i : Fin 3) (β : sl2R) :
    sl2CoordCLM i β = sl2CoordEquiv β i := (rfl)
@[simp] private theorem sl2DualCoordCLM_apply (i : Fin 3) (Q : Dual ℝ sl2R) :
    sl2DualCoordCLM i Q = sl2DualCoordEquiv Q i := (rfl)
private theorem sl2CoordEquiv_basis (i j : Fin 3) :
    sl2CoordEquiv (sl2BasisVec i) j = if i = j then 1 else 0 := by
  rw [sl2CoordEquiv_apply, slTracePairing_sl2BasisVec_sl2DualBasisVec]
@[simp] private theorem slTracePairing_neg_left (A B : sl2R) :
    slTracePairing (-A) B = -slTracePairing A B := by
  rw [← slTracePairingBilin_apply, map_neg, LinearMap.neg_apply, slTracePairingBilin_apply]

/-! ### 1. Lorentzian quadratic forms and open thermodynamic cones -/

/-- Lorentzian quadratic form `q(β) = β₁² - β₂² - β₃²` on `sl(2, ℝ)`. -/
def sl2ConeQuad (β : sl2R) : ℝ :=
  (sl2CoordEquiv β 0) ^ 2 - (sl2CoordEquiv β 1) ^ 2 - (sl2CoordEquiv β 2) ^ 2
@[simp] theorem sl2ConeQuad_apply (β : sl2R) :
    sl2ConeQuad β = (sl2CoordEquiv β 0) ^ 2 - (sl2CoordEquiv β 1) ^ 2 - (sl2CoordEquiv β 2) ^ 2 :=
  (rfl)

/-- On `sl(2, ℝ)`, `β₁² - β₂² - β₃²` equals the `2 × 2` matrix determinant `det β`. -/
theorem sl2ConeQuad_eq_det (β : sl2R) : sl2ConeQuad β = β.1.det := by
  have h11 : β.1 1 1 = -β.1 0 0 := by
    linarith [show β.1 0 0 + β.1 1 1 = 0 by
      simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using
        LieAlgebra.SpecialLinear.mem_sl_iff.mp β.2]
  rw [sl2ConeQuad_apply, sl2CoordEquiv_apply, sl2CoordEquiv_apply, sl2CoordEquiv_apply,
    slTracePairing_def, slTracePairing_def, slTracePairing_def, Matrix.det_fin_two]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
    coe_sl2DualBasisVec, sl2DualBasisMat_zero, sl2DualBasisMat_one, sl2DualBasisMat_two,
    mat2_apply_00, mat2_apply_01, mat2_apply_10, mat2_apply_11, h11]; ring

theorem sl2ConeQuad_neg (β : sl2R) : sl2ConeQuad (-β) = sl2ConeQuad β := by
  simp only [sl2ConeQuad_apply, map_neg, Pi.neg_apply]; ring
theorem sl2ConeQuad_smul (c : ℝ) (β : sl2R) : sl2ConeQuad (c • β) = c ^ 2 * sl2ConeQuad β := by
  simp only [sl2ConeQuad_apply, map_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- `SL(2, ℝ)` Ad-invariance of the Lorentzian quadratic form `sl2ConeQuad`. -/
theorem sl2ConeQuad_sl2Adjoint (g : SL(2, ℝ)) (β : sl2R) :
    sl2ConeQuad (sl2Adjoint g β) = sl2ConeQuad β := by
  rw [sl2ConeQuad_eq_det, sl2ConeQuad_eq_det, coe_sl2Adjoint, Matrix.det_mul, Matrix.det_mul,
    Matrix.SpecialLinearGroup.det_coe g, Matrix.SpecialLinearGroup.det_coe g⁻¹]; ring

/-- Full two-nappe open Lorentzian cone `Ω = {β ∈ sl(2, ℝ) | β₁² - β₂² - β₃² > 0}`. -/
def koszulCone : Set sl2R := {β | 0 < sl2ConeQuad β}
theorem koszulCone_def : koszulCone = {β | 0 < sl2ConeQuad β} := (rfl)
@[simp] theorem mem_koszulCone_iff {β : sl2R} : β ∈ koszulCone ↔ 0 < sl2ConeQuad β := Iff.rfl

/-- Lower open nappe `Ω₋ = {β ∈ sl(2, ℝ) | β₁² - β₂² - β₃² > 0 ∧ β₁ < 0}`. -/
def koszulLowerCone : Set sl2R := {β | 0 < sl2ConeQuad β ∧ sl2CoordEquiv β 0 < 0}
theorem koszulLowerCone_def :
    koszulLowerCone = {β | 0 < sl2ConeQuad β ∧ sl2CoordEquiv β 0 < 0} := (rfl)
@[simp] theorem mem_koszulLowerCone_iff {β : sl2R} :
    β ∈ koszulLowerCone ↔ 0 < sl2ConeQuad β ∧ sl2CoordEquiv β 0 < 0 := Iff.rfl

/-- Upper open nappe `Ω₊ = {β ∈ sl(2, ℝ) | β₁² - β₂² - β₃² > 0 ∧ 0 < β₁}`. -/
def koszulUpperCone : Set sl2R := {β | 0 < sl2ConeQuad β ∧ 0 < sl2CoordEquiv β 0}
theorem koszulUpperCone_def :
    koszulUpperCone = {β | 0 < sl2ConeQuad β ∧ 0 < sl2CoordEquiv β 0} := (rfl)
@[simp] theorem mem_koszulUpperCone_iff {β : sl2R} :
    β ∈ koszulUpperCone ↔ 0 < sl2ConeQuad β ∧ 0 < sl2CoordEquiv β 0 := Iff.rfl

theorem sl2BasisVec_zero_mem_koszulUpperCone : sl2BasisVec 0 ∈ koszulUpperCone := by simp
theorem sl2BasisVec_zero_mem_koszulCone : sl2BasisVec 0 ∈ koszulCone :=
  sl2BasisVec_zero_mem_koszulUpperCone.1
theorem neg_sl2BasisVec_zero_mem_koszulLowerCone : -sl2BasisVec 0 ∈ koszulLowerCone := by simp
theorem neg_sl2BasisVec_zero_mem_koszulCone : -sl2BasisVec 0 ∈ koszulCone :=
  neg_sl2BasisVec_zero_mem_koszulLowerCone.1

theorem contDiff_sl2ConeQuad {n : ℕ∞ω} : ContDiff ℝ n sl2ConeQuad := by
  change ContDiff ℝ n (fun β ↦ (sl2CoordCLM 0 β) ^ 2 - (sl2CoordCLM 1 β) ^ 2 -
    (sl2CoordCLM 2 β) ^ 2)
  exact (((sl2CoordCLM 0).contDiff.pow 2).sub ((sl2CoordCLM 1).contDiff.pow 2)).sub
    ((sl2CoordCLM 2).contDiff.pow 2)

theorem isOpen_koszulCone : IsOpen koszulCone :=
  isOpen_lt continuous_const (contDiff_sl2ConeQuad (n := ∞)).continuous
theorem isOpen_koszulLowerCone : IsOpen koszulLowerCone :=
  isOpen_koszulCone.inter (isOpen_lt (sl2CoordCLM 0).continuous continuous_const)
theorem isOpen_koszulUpperCone : IsOpen koszulUpperCone :=
  isOpen_koszulCone.inter (isOpen_lt continuous_const (sl2CoordCLM 0).continuous)

theorem koszulCone_eq_union : koszulCone = koszulLowerCone ∪ koszulUpperCone := by
  ext β; simp only [mem_koszulCone_iff, Set.mem_union, mem_koszulLowerCone_iff,
    mem_koszulUpperCone_iff]
  refine ⟨fun hq ↦ ?_, fun h ↦ h.elim And.left And.left⟩
  have hne : sl2CoordEquiv β 0 ≠ 0 := fun h0 ↦ by
    rw [sl2ConeQuad_apply, h0] at hq
    nlinarith [sq_nonneg (sl2CoordEquiv β 1), sq_nonneg (sl2CoordEquiv β 2)]
  exact (lt_or_gt_of_ne hne).imp (fun h ↦ ⟨hq, h⟩) (fun h ↦ ⟨hq, h⟩)

theorem disjoint_koszulLowerCone_koszulUpperCone : Disjoint koszulLowerCone koszulUpperCone :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ lt_asymm h₁.2 h₂.2

private theorem lorentz_inner_pos {x₀ x₁ x₂ y₀ y₁ y₂ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hqx : 0 < x₀ ^ 2 - x₁ ^ 2 - x₂ ^ 2) (hqy : 0 < y₀ ^ 2 - y₁ ^ 2 - y₂ ^ 2) :
    0 < x₀ * y₀ - x₁ * y₁ - x₂ * y₂ := by
  have hlag : (x₀ * y₀) ^ 2 - (x₁ * y₁ + x₂ * y₂) ^ 2 =
      (x₀ ^ 2 - x₁ ^ 2 - x₂ ^ 2) * y₀ ^ 2 + (x₁ ^ 2 + x₂ ^ 2) * (y₀ ^ 2 - y₁ ^ 2 - y₂ ^ 2) +
        (x₁ * y₂ - x₂ * y₁) ^ 2 := by ring
  nlinarith [mul_pos hx₀ hy₀, mul_pos hqx (sq_pos_of_pos hy₀),
    mul_nonneg (add_nonneg (sq_nonneg x₁) (sq_nonneg x₂)) hqy.le, sq_nonneg (x₁ * y₂ - x₂ * y₁)]

/-- Convexity of the upper Lorentzian cone `koszulUpperCone`. -/
theorem convex_koszulUpperCone : Convex ℝ koszulUpperCone := by
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; rw [zero_smul, zero_add, one_smul]; exact hy
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [add_zero] at hab; subst hab; rw [zero_smul, add_zero, one_smul]; exact hx
  refine ⟨?_, ?_⟩
  · have hinn := lorentz_inner_pos hx.2 hy.2 hx.1 hy.1
    have hcalc : sl2ConeQuad (a • x + b • y) = a ^ 2 * sl2ConeQuad x + b ^ 2 * sl2ConeQuad y +
        2 * (a * b) * (sl2CoordEquiv x 0 * sl2CoordEquiv y 0 -
          sl2CoordEquiv x 1 * sl2CoordEquiv y 1 - sl2CoordEquiv x 2 * sl2CoordEquiv y 2) := by
      simp only [sl2ConeQuad_apply, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hcalc]; linarith [mul_pos (sq_pos_of_pos ha_pos) hx.1, mul_pos (sq_pos_of_pos hb_pos) hy.1,
      mul_pos (mul_pos ha_pos hb_pos) hinn]
  · simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hx.2, hy.2]

/-- Convexity of the lower Lorentzian cone `koszulLowerCone`. -/
theorem convex_koszulLowerCone : Convex ℝ koszulLowerCone := by
  have heq : koszulLowerCone = Neg.neg ⁻¹' koszulUpperCone := by
    ext β; simp only [Set.mem_preimage, mem_koszulLowerCone_iff, mem_koszulUpperCone_iff,
      sl2ConeQuad_neg, map_neg, Pi.neg_apply, Left.neg_pos_iff]
  rw [heq]; exact convex_koszulUpperCone.is_linear_preimage IsLinearMap.isLinearMap_neg

private theorem sl2CoordEquiv_sl2Adjoint_zero (g : SL(2, ℝ)) (β : sl2R) :
    2 * sl2CoordEquiv (sl2Adjoint g β) 0 =
      (g 0 0 ^ 2 + g 0 1 ^ 2 + g 1 0 ^ 2 + g 1 1 ^ 2) * sl2CoordEquiv β 0 -
        (2 * (g 0 0 * g 0 1 + g 1 0 * g 1 1)) * sl2CoordEquiv β 1 +
        (g 0 0 ^ 2 + g 1 0 ^ 2 - g 0 1 ^ 2 - g 1 1 ^ 2) * sl2CoordEquiv β 2 := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := Matrix.SpecialLinearGroup.det_coe g; rwa [Matrix.det_fin_two] at h
  have hinv : g⁻¹.1 = mat2 (g 1 1) (-g 0 1) (-g 1 0) (g 0 0) := by
    have hmul : g.1 * mat2 (g 1 1) (-g 0 1) (-g 1 0) (g 0 0) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
    calc g⁻¹.1 = g⁻¹.1 * (g.1 * mat2 (g 1 1) (-g 0 1) (-g 1 0) (g 0 0)) := by rw [hmul, mul_one]
      _ = (g⁻¹ * g).1 * mat2 (g 1 1) (-g 0 1) (-g 1 0) (g 0 0) := by rw [← Matrix.mul_assoc]; rfl
      _ = mat2 (g 1 1) (-g 0 1) (-g 1 0) (g 0 0) := by simp
  have h11 : β.1 1 1 = -β.1 0 0 := by
    linarith [show β.1 0 0 + β.1 1 1 = 0 by
      simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using
        LieAlgebra.SpecialLinear.mem_sl_iff.mp β.2]
  simp only [sl2CoordEquiv_apply, slTracePairing_def, coe_sl2Adjoint, hinv, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, coe_sl2DualBasisVec,
    sl2DualBasisMat_zero, sl2DualBasisMat_one, sl2DualBasisMat_two, mat2_apply_00, mat2_apply_01,
    mat2_apply_10, mat2_apply_11, h11]; ring

/-- `SL(2, ℝ)` Ad-invariance of `koszulCone`. -/
theorem sl2Adjoint_mem_koszulCone (g : SL(2, ℝ)) {β : sl2R} (hβ : β ∈ koszulCone) :
    sl2Adjoint g β ∈ koszulCone := by
  rw [mem_koszulCone_iff, sl2ConeQuad_sl2Adjoint]; exact hβ

/-- `SL(2, ℝ)` Ad-invariance of the upper nappe `koszulUpperCone`. -/
theorem sl2Adjoint_mem_koszulUpperCone (g : SL(2, ℝ)) {β : sl2R} (hβ : β ∈ koszulUpperCone) :
    sl2Adjoint g β ∈ koszulUpperCone := by
  refine ⟨sl2Adjoint_mem_koszulCone g hβ.1, ?_⟩
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := Matrix.SpecialLinearGroup.det_coe g; rwa [Matrix.det_fin_two] at h
  set U := g 0 0 ^ 2 + g 0 1 ^ 2 + g 1 0 ^ 2 + g 1 1 ^ 2
  set V := 2 * (g 0 0 * g 0 1 + g 1 0 * g 1 1)
  set W := -(g 0 0 ^ 2 + g 1 0 ^ 2 - g 0 1 ^ 2 - g 1 1 ^ 2)
  have hU_sq : U ^ 2 - V ^ 2 - W ^ 2 = 4 := by
    calc U ^ 2 - V ^ 2 - W ^ 2 = 4 * (g 0 0 * g 1 1 - g 0 1 * g 1 0) ^ 2 := by
          simp only [U, V, W]; ring
      _ = 4 := by rw [hdet]; norm_num
  have hU_pos : 0 < U := by nlinarith [show 0 ≤ U by positivity, sq_nonneg V, sq_nonneg W]
  have hinn := lorentz_inner_pos hU_pos hβ.2 (by linarith : 0 < U ^ 2 - V ^ 2 - W ^ 2) hβ.1
  linarith [sl2CoordEquiv_sl2Adjoint_zero g β]

/-- `SL(2, ℝ)` Ad-invariance of the lower nappe `koszulLowerCone`. -/
theorem sl2Adjoint_mem_koszulLowerCone (g : SL(2, ℝ)) {β : sl2R} (hβ : β ∈ koszulLowerCone) :
    sl2Adjoint g β ∈ koszulLowerCone := by
  have hneg : -β ∈ koszulUpperCone := by
    rw [mem_koszulUpperCone_iff, sl2ConeQuad_neg, map_neg, Pi.neg_apply, Left.neg_pos_iff]
    exact ⟨hβ.1, hβ.2⟩
  have hadj := sl2Adjoint_mem_koszulUpperCone g hneg
  have hlin : sl2Adjoint g (-β) = -sl2Adjoint g β := Subtype.ext (by simp [coe_sl2Adjoint])
  rwa [hlin, mem_koszulUpperCone_iff, sl2ConeQuad_neg, map_neg, Pi.neg_apply, Left.neg_pos_iff]
    at hadj

/-- Dual Lorentzian quadratic form `Q₁² - Q₂² - Q₃²` on `Dual ℝ sl(2, ℝ)`. -/
def sl2DualConeQuad (Q : Dual ℝ sl2R) : ℝ :=
  (sl2DualCoordEquiv Q 0) ^ 2 - (sl2DualCoordEquiv Q 1) ^ 2 - (sl2DualCoordEquiv Q 2) ^ 2
@[simp] theorem sl2DualConeQuad_apply (Q : Dual ℝ sl2R) :
    sl2DualConeQuad Q =
      (sl2DualCoordEquiv Q 0) ^ 2 - (sl2DualCoordEquiv Q 1) ^ 2 - (sl2DualCoordEquiv Q 2) ^ 2 :=
  (rfl)

/-- Dual cone `Ω* = {Q ∈ sl(2, ℝ)* | Q₁² - Q₂² - Q₃² > 1}` for `koszulPotential`. -/
def koszulDualCone : Set (Dual ℝ sl2R) := {Q | 1 < sl2DualConeQuad Q}
theorem koszulDualCone_def : koszulDualCone = {Q | 1 < sl2DualConeQuad Q} := (rfl)
@[simp] theorem mem_koszulDualCone_iff {Q : Dual ℝ sl2R} :
    Q ∈ koszulDualCone ↔ 1 < sl2DualConeQuad Q := Iff.rfl

/-- Lower dual nappe `Ω₋* = {Q ∈ sl(2, ℝ)* | Q₁² - Q₂² - Q₃² > 1 ∧ Q₁ < 0}`. -/
def koszulDualLowerCone : Set (Dual ℝ sl2R) :=
  {Q | 1 < sl2DualConeQuad Q ∧ sl2DualCoordEquiv Q 0 < 0}
theorem koszulDualLowerCone_def :
    koszulDualLowerCone = {Q | 1 < sl2DualConeQuad Q ∧ sl2DualCoordEquiv Q 0 < 0} := (rfl)
@[simp] theorem mem_koszulDualLowerCone_iff {Q : Dual ℝ sl2R} :
    Q ∈ koszulDualLowerCone ↔ 1 < sl2DualConeQuad Q ∧ sl2DualCoordEquiv Q 0 < 0 := Iff.rfl

/-- Upper dual nappe `Ω₊* = {Q ∈ sl(2, ℝ)* | Q₁² - Q₂² - Q₃² > 1 ∧ 0 < Q₁}`. -/
def koszulDualUpperCone : Set (Dual ℝ sl2R) :=
  {Q | 1 < sl2DualConeQuad Q ∧ 0 < sl2DualCoordEquiv Q 0}
theorem koszulDualUpperCone_def :
    koszulDualUpperCone = {Q | 1 < sl2DualConeQuad Q ∧ 0 < sl2DualCoordEquiv Q 0} := (rfl)
@[simp] theorem mem_koszulDualUpperCone_iff {Q : Dual ℝ sl2R} :
    Q ∈ koszulDualUpperCone ↔ 1 < sl2DualConeQuad Q ∧ 0 < sl2DualCoordEquiv Q 0 := Iff.rfl

/-- Unscaled partition dual lower cone `{Q ∈ sl(2, ℝ)* | Q₁² - Q₂² - Q₃² > 4 ∧ Q₁ < 0}`. -/
def trueKoszulDualLowerCone : Set (Dual ℝ sl2R) :=
  {Q | 4 < sl2DualConeQuad Q ∧ sl2DualCoordEquiv Q 0 < 0}
theorem trueKoszulDualLowerCone_def :
    trueKoszulDualLowerCone = {Q | 4 < sl2DualConeQuad Q ∧ sl2DualCoordEquiv Q 0 < 0} := (rfl)
@[simp] theorem mem_trueKoszulDualLowerCone_iff {Q : Dual ℝ sl2R} :
    Q ∈ trueKoszulDualLowerCone ↔ 4 < sl2DualConeQuad Q ∧ sl2DualCoordEquiv Q 0 < 0 := Iff.rfl

theorem contDiff_sl2DualConeQuad {n : ℕ∞ω} : ContDiff ℝ n sl2DualConeQuad := by
  change ContDiff ℝ n (fun Q ↦ (sl2DualCoordCLM 0 Q) ^ 2 - (sl2DualCoordCLM 1 Q) ^ 2 -
    (sl2DualCoordCLM 2 Q) ^ 2)
  exact (((sl2DualCoordCLM 0).contDiff.pow 2).sub ((sl2DualCoordCLM 1).contDiff.pow 2)).sub
    ((sl2DualCoordCLM 2).contDiff.pow 2)

theorem isOpen_koszulDualCone : IsOpen koszulDualCone :=
  isOpen_lt continuous_const (contDiff_sl2DualConeQuad (n := ∞)).continuous
theorem isOpen_koszulDualLowerCone : IsOpen koszulDualLowerCone :=
  isOpen_koszulDualCone.inter (isOpen_lt (sl2DualCoordCLM 0).continuous continuous_const)
theorem isOpen_koszulDualUpperCone : IsOpen koszulDualUpperCone :=
  isOpen_koszulDualCone.inter (isOpen_lt continuous_const (sl2DualCoordCLM 0).continuous)
theorem isOpen_trueKoszulDualLowerCone : IsOpen trueKoszulDualLowerCone :=
  (isOpen_lt continuous_const (contDiff_sl2DualConeQuad (n := ∞)).continuous).inter
    (isOpen_lt (sl2DualCoordCLM 0).continuous continuous_const)

theorem koszulDualCone_eq_union : koszulDualCone = koszulDualLowerCone ∪ koszulDualUpperCone := by
  ext Q; simp only [mem_koszulDualCone_iff, Set.mem_union, mem_koszulDualLowerCone_iff,
    mem_koszulDualUpperCone_iff]
  refine ⟨fun hQ ↦ ?_, fun h ↦ h.elim And.left And.left⟩
  have hne : sl2DualCoordEquiv Q 0 ≠ 0 := fun h0 ↦ by
    rw [sl2DualConeQuad_apply, h0] at hQ
    nlinarith [sq_nonneg (sl2DualCoordEquiv Q 1), sq_nonneg (sl2DualCoordEquiv Q 2)]
  exact (lt_or_gt_of_ne hne).imp (fun h ↦ ⟨hQ, h⟩) (fun h ↦ ⟨hQ, h⟩)

theorem disjoint_koszulDualLowerCone_koszulDualUpperCone :
    Disjoint koszulDualLowerCone koszulDualUpperCone :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ lt_asymm h₁.2 h₂.2

/-! ### 2. Thermodynamic potentials and Koszul first derivatives (Appendix A1) -/

/-- Thermodynamic potential `Φ(β) = -ln(2π) + √q + (1/2) ln q + C` (`tho1`). -/
def koszulPotential (C : ℝ) (β : sl2R) : ℝ :=
  -Real.log (2 * Real.pi) + Real.sqrt (sl2ConeQuad β) + (1 / 2 : ℝ) * Real.log (sl2ConeQuad β) + C
@[simp] theorem koszulPotential_apply (C : ℝ) (β : sl2R) :
    koszulPotential C β = -Real.log (2 * Real.pi) + Real.sqrt (sl2ConeQuad β) +
      (1 / 2 : ℝ) * Real.log (sl2ConeQuad β) + C := (rfl)

/-- Unscaled partition thermodynamic potential `-ln π + 2 √q + (1/2) ln q` on `Ω₋`. -/
def partitionKoszulPotential (β : sl2R) : ℝ :=
  -Real.log Real.pi + 2 * Real.sqrt (sl2ConeQuad β) + (1 / 2 : ℝ) * Real.log (sl2ConeQuad β)
@[simp] theorem partitionKoszulPotential_apply (β : sl2R) :
    partitionKoszulPotential β =
      -Real.log Real.pi + 2 * Real.sqrt (sl2ConeQuad β) + (1 / 2 : ℝ) * Real.log (sl2ConeQuad β) :=
  (rfl)

/-- Smoothness (`C^∞`) of `koszulPotential C` on `koszulCone`. -/
theorem contDiffOn_koszulPotential (C : ℝ) : ContDiffOn ℝ ∞ (koszulPotential C) koszulCone := by
  have hq : ContDiffOn ℝ ∞ sl2ConeQuad koszulCone := contDiff_sl2ConeQuad.contDiffOn
  have hne : ∀ β ∈ koszulCone, sl2ConeQuad β ≠ 0 := fun _ hβ ↦ ne_of_gt hβ
  exact (((contDiffOn_const.add (hq.sqrt hne)).add
    (contDiffOn_const.mul (hq.log hne))).add contDiffOn_const)

/-- Smoothness (`C^∞`) of `partitionKoszulPotential` on `koszulCone`. -/
theorem contDiffOn_partitionKoszulPotential :
    ContDiffOn ℝ ∞ partitionKoszulPotential koszulCone := by
  have hq : ContDiffOn ℝ ∞ sl2ConeQuad koszulCone := contDiff_sl2ConeQuad.contDiffOn
  have hne : ∀ β ∈ koszulCone, sl2ConeQuad β ≠ 0 := fun _ hβ ↦ ne_of_gt hβ
  exact ((contDiffOn_const.add (contDiffOn_const.mul (hq.sqrt hne))).add
    (contDiffOn_const.mul (hq.log hne)))

private def sl2ConeQuadFDeriv (β : sl2R) : sl2R →L[ℝ] ℝ :=
  (2 * sl2CoordEquiv β 0) • sl2CoordCLM 0 - (2 * sl2CoordEquiv β 1) • sl2CoordCLM 1 -
    (2 * sl2CoordEquiv β 2) • sl2CoordCLM 2

private theorem hasFDerivAt_sl2ConeQuad (β : sl2R) :
    HasFDerivAt sl2ConeQuad (sl2ConeQuadFDeriv β) β := by
  have hc (i : Fin 3) : HasFDerivAt (fun x ↦ (sl2CoordCLM i x) ^ 2)
      ((2 * sl2CoordEquiv β i) • sl2CoordCLM i) β := by
    simpa [pow_one, mul_comm, smul_smul] using (sl2CoordCLM i).hasFDerivAt.pow 2
  exact ((hc 0).sub (hc 1)).sub (hc 2)

private def scaledKoszulFDerivCLM (a : ℝ) (β : sl2R) : sl2R →L[ℝ] ℝ :=
  (((a / Real.sqrt (sl2ConeQuad β) + 1 / sl2ConeQuad β) * sl2CoordEquiv β 0) • sl2CoordCLM 0) -
    (((a / Real.sqrt (sl2ConeQuad β) + 1 / sl2ConeQuad β) * sl2CoordEquiv β 1) • sl2CoordCLM 1) -
    (((a / Real.sqrt (sl2ConeQuad β) + 1 / sl2ConeQuad β) * sl2CoordEquiv β 2) • sl2CoordCLM 2)

private theorem hasFDerivAt_scaledPotential (c a d : ℝ) {β : sl2R} (hβ : β ∈ koszulCone) :
    HasFDerivAt
      (fun x : sl2R ↦ c + a * Real.sqrt (sl2ConeQuad x) + (1 / 2 : ℝ) * Real.log (sl2ConeQuad x) +
        d) (scaledKoszulFDerivCLM a β) β := by
  have hq : 0 < sl2ConeQuad β := hβ
  have hsq : Real.sqrt (sl2ConeQuad β) ≠ 0 := Real.sqrt_ne_zero'.mpr hq
  have h1d : HasDerivAt (fun t : ℝ ↦ c + a * Real.sqrt t + (1 / 2 : ℝ) * Real.log t + d)
      (a * (1 / (2 * Real.sqrt (sl2ConeQuad β))) + (1 / 2 : ℝ) * (sl2ConeQuad β)⁻¹)
      (sl2ConeQuad β) := by
    simpa using (((hasDerivAt_const (sl2ConeQuad β) c).add
      ((Real.hasDerivAt_sqrt hq.ne').const_mul a)).add
      ((Real.hasDerivAt_log hq.ne').const_mul (1 / 2 : ℝ))).add_const d
  refine (h1d.comp_hasFDerivAt β (hasFDerivAt_sl2ConeQuad β)).congr_fderiv ?_
  ext u; simp only [_root_.sub_apply, _root_.smul_apply, sl2ConeQuadFDeriv, scaledKoszulFDerivCLM,
    sl2CoordCLM_apply, smul_eq_mul]
  field_simp [hq.ne', hsq]

private theorem hasFDerivAt_koszulPotential_priv (C : ℝ) {β : sl2R} (hβ : β ∈ koszulCone) :
    HasFDerivAt (koszulPotential C) (scaledKoszulFDerivCLM 1 β) β :=
  (hasFDerivAt_scaledPotential (-Real.log (2 * Real.pi)) 1 C hβ).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by rw [koszulPotential_apply]; ring)

private theorem hasFDerivAt_partitionKoszulPotential_priv {β : sl2R} (hβ : β ∈ koszulCone) :
    HasFDerivAt partitionKoszulPotential (scaledKoszulFDerivCLM 2 β) β :=
  (hasFDerivAt_scaledPotential (-Real.log Real.pi) 2 0 hβ).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by rw [partitionKoszulPotential_apply]; ring)

/-- Independence of `fderiv ℝ (koszulPotential C)` from the additive constant `C`. -/
theorem fderiv_koszulPotential_eq (C : ℝ) (β : sl2R) :
    fderiv ℝ (koszulPotential C) β = fderiv ℝ (koszulPotential 0) β := by
  have heq : koszulPotential C = fun x ↦ koszulPotential 0 x + C := by
    ext x; simp [koszulPotential_apply]
  rw [heq, fderiv_add_const]

/-- Koszul Legendre map `Θ(β) = dΦ(β) ∈ Dual ℝ sl(2, ℝ)` (`tho1`, `secA1`). -/
def koszulLegendreMap (β : sl2R) : Dual ℝ sl2R :=
  (fderiv ℝ (koszulPotential 0) β).toLinearMap
@[simp] theorem koszulLegendreMap_apply (β u : sl2R) :
    koszulLegendreMap β u = fderiv ℝ (koszulPotential 0) β u := (rfl)

theorem fderiv_koszulPotential_apply (C : ℝ) (β u : sl2R) :
    fderiv ℝ (koszulPotential C) β u = koszulLegendreMap β u := by
  rw [fderiv_koszulPotential_eq, koszulLegendreMap_apply]

/-- Unscaled partition Legendre map `dΦ_true(β) ∈ Dual ℝ sl(2, ℝ)`. -/
def partitionKoszulLegendreMap (β : sl2R) : Dual ℝ sl2R :=
  (fderiv ℝ partitionKoszulPotential β).toLinearMap
@[simp] theorem partitionKoszulLegendreMap_apply (β u : sl2R) :
    partitionKoszulLegendreMap β u = fderiv ℝ partitionKoszulPotential β u := (rfl)

private theorem scaledKoszulFDerivCLM_basis (a : ℝ) (β : sl2R) :
    scaledKoszulFDerivCLM a β (sl2BasisVec 0) =
        a * sl2CoordEquiv β 0 / Real.sqrt (sl2ConeQuad β) + sl2CoordEquiv β 0 / sl2ConeQuad β ∧
      scaledKoszulFDerivCLM a β (sl2BasisVec 1) =
        -(a * sl2CoordEquiv β 1) / Real.sqrt (sl2ConeQuad β) - sl2CoordEquiv β 1 / sl2ConeQuad β ∧
      scaledKoszulFDerivCLM a β (sl2BasisVec 2) =
        -(a * sl2CoordEquiv β 2) / Real.sqrt (sl2ConeQuad β) -
          sl2CoordEquiv β 2 / sl2ConeQuad β := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [scaledKoszulFDerivCLM, _root_.sub_apply, _root_.smul_apply, sl2CoordCLM_apply,
      sl2CoordEquiv_basis, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq,
      div_eq_mul_inv, smul_eq_mul]; ring)

/-- First coordinate `Q₁ = β₁ / √q + β₁ / q` of `koszulLegendreMap` (Appendix A1). -/
theorem koszulLegendreMap_coord_zero {β : sl2R} (hβ : β ∈ koszulCone) :
    sl2DualCoordEquiv (koszulLegendreMap β) 0 =
      sl2CoordEquiv β 0 / Real.sqrt (sl2ConeQuad β) + sl2CoordEquiv β 0 / sl2ConeQuad β := by
  rw [sl2DualCoordEquiv_apply, koszulLegendreMap_apply,
    (hasFDerivAt_koszulPotential_priv 0 hβ).fderiv]
  simpa [one_mul] using (scaledKoszulFDerivCLM_basis 1 β).1

/-- Second coordinate `Q₂ = -β₂ / √q - β₂ / q` of `koszulLegendreMap` (Appendix A1). -/
theorem koszulLegendreMap_coord_one {β : sl2R} (hβ : β ∈ koszulCone) :
    sl2DualCoordEquiv (koszulLegendreMap β) 1 =
      -sl2CoordEquiv β 1 / Real.sqrt (sl2ConeQuad β) - sl2CoordEquiv β 1 / sl2ConeQuad β := by
  rw [sl2DualCoordEquiv_apply, koszulLegendreMap_apply,
    (hasFDerivAt_koszulPotential_priv 0 hβ).fderiv]
  simpa [one_mul] using (scaledKoszulFDerivCLM_basis 1 β).2.1

/-- Third coordinate `Q₃ = -β₃ / √q - β₃ / q` of `koszulLegendreMap` (Appendix A1). -/
theorem koszulLegendreMap_coord_two {β : sl2R} (hβ : β ∈ koszulCone) :
    sl2DualCoordEquiv (koszulLegendreMap β) 2 =
      -sl2CoordEquiv β 2 / Real.sqrt (sl2ConeQuad β) - sl2CoordEquiv β 2 / sl2ConeQuad β := by
  rw [sl2DualCoordEquiv_apply, koszulLegendreMap_apply,
    (hasFDerivAt_koszulPotential_priv 0 hβ).fderiv]
  simpa [one_mul] using (scaledKoszulFDerivCLM_basis 1 β).2.2

private theorem div_sqrt_add_div_self (a x : ℝ) {q : ℝ} (hq : 0 < q) :
    a * x / Real.sqrt q + x / q = x * (a * Real.sqrt q + 1) / q := by
  have hs : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  calc a * x / Real.sqrt q + x / q
      = a * x * Real.sqrt q / (Real.sqrt q ^ 2) + x / q := by field_simp [hs]
    _ = x * (a * Real.sqrt q + 1) / q := by rw [Real.sq_sqrt hq.le]; ring

private theorem scaledKoszulFDerivCLM_self_apply (a : ℝ) {β : sl2R} (hβ : β ∈ koszulCone) :
    scaledKoszulFDerivCLM a β β = a * Real.sqrt (sl2ConeQuad β) + 1 := by
  have hq : 0 < sl2ConeQuad β := hβ
  have hw : a / Real.sqrt (sl2ConeQuad β) + 1 / sl2ConeQuad β =
      (a * Real.sqrt (sl2ConeQuad β) + 1) / sl2ConeQuad β := by
    simpa [mul_one] using div_sqrt_add_div_self a 1 hq
  simp only [scaledKoszulFDerivCLM, _root_.sub_apply, _root_.smul_apply, sl2CoordCLM_apply,
    smul_eq_mul, hw]
  have hsub : (sl2CoordEquiv β 0) ^ 2 - (sl2CoordEquiv β 1) ^ 2 - (sl2CoordEquiv β 2) ^ 2 =
      sl2ConeQuad β := rfl
  set c := (a * Real.sqrt (sl2ConeQuad β) + 1) / sl2ConeQuad β
  calc c * sl2CoordEquiv β 0 * sl2CoordEquiv β 0 -
        c * sl2CoordEquiv β 1 * sl2CoordEquiv β 1 -
        c * sl2CoordEquiv β 2 * sl2CoordEquiv β 2
      = c * ((sl2CoordEquiv β 0) ^ 2 - (sl2CoordEquiv β 1) ^ 2 - (sl2CoordEquiv β 2) ^ 2) := by
          ring
    _ = a * Real.sqrt (sl2ConeQuad β) + 1 := by rw [hsub, div_mul_cancel₀ _ hq.ne']

/-- Exact duality pairing identity `⟨Θ(β), β⟩ = √q + 1` on `koszulCone`. -/
theorem koszulLegendreMap_self_apply {β : sl2R} (hβ : β ∈ koszulCone) :
    koszulLegendreMap β β = Real.sqrt (sl2ConeQuad β) + 1 := by
  rw [koszulLegendreMap_apply, (hasFDerivAt_koszulPotential_priv 0 hβ).fderiv]
  simpa [one_mul] using scaledKoszulFDerivCLM_self_apply 1 hβ

theorem partitionKoszulLegendreMap_coord_zero {β : sl2R} (hβ : β ∈ koszulCone) :
    sl2DualCoordEquiv (partitionKoszulLegendreMap β) 0 =
      2 * sl2CoordEquiv β 0 / Real.sqrt (sl2ConeQuad β) + sl2CoordEquiv β 0 / sl2ConeQuad β := by
  rw [sl2DualCoordEquiv_apply, partitionKoszulLegendreMap_apply,
    (hasFDerivAt_partitionKoszulPotential_priv hβ).fderiv]
  exact (scaledKoszulFDerivCLM_basis 2 β).1

theorem partitionKoszulLegendreMap_coord_one {β : sl2R} (hβ : β ∈ koszulCone) :
    sl2DualCoordEquiv (partitionKoszulLegendreMap β) 1 =
      -2 * sl2CoordEquiv β 1 / Real.sqrt (sl2ConeQuad β) - sl2CoordEquiv β 1 / sl2ConeQuad β := by
  rw [sl2DualCoordEquiv_apply, partitionKoszulLegendreMap_apply,
    (hasFDerivAt_partitionKoszulPotential_priv hβ).fderiv]
  simpa [neg_mul] using (scaledKoszulFDerivCLM_basis 2 β).2.1

theorem partitionKoszulLegendreMap_coord_two {β : sl2R} (hβ : β ∈ koszulCone) :
    sl2DualCoordEquiv (partitionKoszulLegendreMap β) 2 =
      -2 * sl2CoordEquiv β 2 / Real.sqrt (sl2ConeQuad β) - sl2CoordEquiv β 2 / sl2ConeQuad β := by
  rw [sl2DualCoordEquiv_apply, partitionKoszulLegendreMap_apply,
    (hasFDerivAt_partitionKoszulPotential_priv hβ).fderiv]
  simpa [neg_mul] using (scaledKoszulFDerivCLM_basis 2 β).2.2

theorem partitionKoszulLegendreMap_self_apply {β : sl2R} (hβ : β ∈ koszulCone) :
    partitionKoszulLegendreMap β β = 2 * Real.sqrt (sl2ConeQuad β) + 1 := by
  rw [partitionKoszulLegendreMap_apply, (hasFDerivAt_partitionKoszulPotential_priv hβ).fderiv]
  exact scaledKoszulFDerivCLM_self_apply 2 hβ

/-! ### 3. Global Legendre diffeomorphism, conjugate potential & errata counterexamples -/

private def scaledMap (a : ℝ) (β : sl2R) : Dual ℝ sl2R := (scaledKoszulFDerivCLM a β).toLinearMap
private theorem sl2DualCoordEquiv_scaledMap (a : ℝ) (β : sl2R) (i : Fin 3) :
    sl2DualCoordEquiv (scaledMap a β) i = scaledKoszulFDerivCLM a β (sl2BasisVec i) := by
  rw [sl2DualCoordEquiv_apply]; rfl
private def scaledLegendreInvCoords (a : ℝ) (Q : Dual ℝ sl2R) : Fin 3 → ℝ :=
  let R := Real.sqrt (sl2DualConeQuad Q)
  ![sl2DualCoordEquiv Q 0 / (R * (R - a)), -sl2DualCoordEquiv Q 1 / (R * (R - a)),
    -sl2DualCoordEquiv Q 2 / (R * (R - a))]
private def scaledLegendreInv (a : ℝ) (Q : Dual ℝ sl2R) : sl2R :=
  sl2CoordEquiv.symm (scaledLegendreInvCoords a Q)

private theorem koszulLegendreMap_eq_scaledMap {β : sl2R} (hβ : β ∈ koszulCone) :
    koszulLegendreMap β = scaledMap 1 β := by
  ext u; rw [koszulLegendreMap_apply, (hasFDerivAt_koszulPotential_priv 0 hβ).fderiv]; rfl

private theorem partitionKoszulLegendreMap_eq_scaledMap {β : sl2R} (hβ : β ∈ koszulCone) :
    partitionKoszulLegendreMap β = scaledMap 2 β := by
  ext u
  rw [partitionKoszulLegendreMap_apply, (hasFDerivAt_partitionKoszulPotential_priv hβ).fderiv]
  rfl

/-- Exact inverse Legendre map `Θ⁻¹ : Ω* → Ω` with denominator `R (R - 1)` where
`R = √(Q₁² - Q₂² - Q₃²)` (repairing Appendix A2). -/
def koszulLegendreInv (Q : Dual ℝ sl2R) : sl2R := scaledLegendreInv 1 Q

theorem koszulLegendreInv_coord_zero (Q : Dual ℝ sl2R) :
    sl2CoordEquiv (koszulLegendreInv Q) 0 =
      sl2DualCoordEquiv Q 0 /
        (Real.sqrt (sl2DualConeQuad Q) * (Real.sqrt (sl2DualConeQuad Q) - 1)) := by
  rw [koszulLegendreInv, scaledLegendreInv, LinearEquiv.apply_symm_apply]; rfl
theorem koszulLegendreInv_coord_one (Q : Dual ℝ sl2R) :
    sl2CoordEquiv (koszulLegendreInv Q) 1 =
      -sl2DualCoordEquiv Q 1 /
        (Real.sqrt (sl2DualConeQuad Q) * (Real.sqrt (sl2DualConeQuad Q) - 1)) := by
  rw [koszulLegendreInv, scaledLegendreInv, LinearEquiv.apply_symm_apply]; rfl
theorem koszulLegendreInv_coord_two (Q : Dual ℝ sl2R) :
    sl2CoordEquiv (koszulLegendreInv Q) 2 =
      -sl2DualCoordEquiv Q 2 /
        (Real.sqrt (sl2DualConeQuad Q) * (Real.sqrt (sl2DualConeQuad Q) - 1)) := by
  rw [koszulLegendreInv, scaledLegendreInv, LinearEquiv.apply_symm_apply]; rfl

/-- Inverse Legendre map for `partitionKoszulPotential` on `trueKoszulDualLowerCone`. -/
def partitionKoszulLegendreInv (Q : Dual ℝ sl2R) : sl2R := scaledLegendreInv 2 Q

private theorem contDiffOn_scaledMap (a : ℝ) : ContDiffOn ℝ ∞ (scaledMap a) koszulCone := by
  have hq : ContDiffOn ℝ ∞ sl2ConeQuad koszulCone := contDiff_sl2ConeQuad.contDiffOn
  have hne : ∀ β ∈ koszulCone, sl2ConeQuad β ≠ 0 := fun _ hβ ↦ ne_of_gt hβ
  have hsq_ne : ∀ β ∈ koszulCone, Real.sqrt (sl2ConeQuad β) ≠ 0 :=
    fun _ hβ ↦ Real.sqrt_ne_zero'.mpr hβ
  have hcoord : ContDiffOn ℝ ∞ (fun β ↦ sl2DualCoordCLE (scaledMap a β)) koszulCone := by
    rw [contDiffOn_pi]; intro i; fin_cases i
    · exact (((((contDiff_const (c := a)).mul (sl2CoordCLM 0).contDiff).contDiffOn.div
        (hq.sqrt hne) hsq_ne).add ((sl2CoordCLM 0).contDiff.contDiffOn.div hq hne))).congr
        fun β _ ↦ by
          change sl2DualCoordEquiv (scaledMap a β) 0 = _
          rw [sl2DualCoordEquiv_scaledMap]; exact (scaledKoszulFDerivCLM_basis a β).1
    · exact (((((contDiff_const (c := a)).mul (sl2CoordCLM 1).contDiff).neg.contDiffOn.div
        (hq.sqrt hne) hsq_ne).sub ((sl2CoordCLM 1).contDiff.contDiffOn.div hq hne))).congr
        fun β _ ↦ by
          change sl2DualCoordEquiv (scaledMap a β) 1 = _
          rw [sl2DualCoordEquiv_scaledMap]; exact (scaledKoszulFDerivCLM_basis a β).2.1
    · exact (((((contDiff_const (c := a)).mul (sl2CoordCLM 2).contDiff).neg.contDiffOn.div
        (hq.sqrt hne) hsq_ne).sub ((sl2CoordCLM 2).contDiff.contDiffOn.div hq hne))).congr
        fun β _ ↦ by
          change sl2DualCoordEquiv (scaledMap a β) 2 = _
          rw [sl2DualCoordEquiv_scaledMap]; exact (scaledKoszulFDerivCLM_basis a β).2.2
  exact (sl2DualCoordCLE.symm.contDiff.comp_contDiffOn hcoord).congr
    fun β _ ↦ (sl2DualCoordCLE.symm_apply_apply (scaledMap a β)).symm

theorem contDiffOn_koszulLegendreMap : ContDiffOn ℝ ∞ koszulLegendreMap koszulCone :=
  (contDiffOn_scaledMap 1).congr fun _ hβ ↦ koszulLegendreMap_eq_scaledMap hβ

theorem contDiffOn_partitionKoszulLegendreMap :
    ContDiffOn ℝ ∞ partitionKoszulLegendreMap koszulCone :=
  (contDiffOn_scaledMap 2).congr fun _ hβ ↦ partitionKoszulLegendreMap_eq_scaledMap hβ

private theorem contDiffOn_scaledLegendreInv {a : ℝ} (ha : 0 ≤ a)
    {S : Set (Dual ℝ sl2R)} (hS : ∀ Q ∈ S, a ^ 2 < sl2DualConeQuad Q) :
    ContDiffOn ℝ ∞ (scaledLegendreInv a) S := by
  have hq : ContDiffOn ℝ ∞ sl2DualConeQuad S := contDiff_sl2DualConeQuad.contDiffOn
  have hne : ∀ Q ∈ S, sl2DualConeQuad Q ≠ 0 := fun Q hQ ↦ by
    have := hS Q hQ; nlinarith [sq_nonneg a]
  have hR : ContDiffOn ℝ ∞ (fun Q ↦ Real.sqrt (sl2DualConeQuad Q)) S := hq.sqrt hne
  have hden : ContDiffOn ℝ ∞
      (fun Q ↦ Real.sqrt (sl2DualConeQuad Q) * (Real.sqrt (sl2DualConeQuad Q) - a)) S :=
    hR.mul (hR.sub contDiffOn_const)
  have hden_ne : ∀ Q ∈ S,
      Real.sqrt (sl2DualConeQuad Q) * (Real.sqrt (sl2DualConeQuad Q) - a) ≠ 0 := fun Q hQ ↦ by
    have hgt : a < Real.sqrt (sl2DualConeQuad Q) := by
      rw [← Real.sqrt_sq ha]; exact Real.sqrt_lt_sqrt (sq_nonneg a) (hS Q hQ)
    exact mul_ne_zero (by linarith) (by linarith)
  have hcoord : ContDiffOn ℝ ∞ (scaledLegendreInvCoords a) S := by
    rw [contDiffOn_pi]; intro i; fin_cases i
    · exact ((sl2DualCoordCLM 0).contDiff.contDiffOn.div hden hden_ne).congr fun _ _ ↦ rfl
    · exact (((sl2DualCoordCLM 1).contDiff.neg).contDiffOn.div hden hden_ne).congr fun _ _ ↦ rfl
    · exact (((sl2DualCoordCLM 2).contDiff.neg).contDiffOn.div hden hden_ne).congr fun _ _ ↦ rfl
  exact sl2CoordCLE.symm.contDiff.comp_contDiffOn hcoord

theorem contDiffOn_koszulLegendreInv : ContDiffOn ℝ ∞ koszulLegendreInv koszulDualCone :=
  contDiffOn_scaledLegendreInv zero_le_one fun _ hQ ↦ by linarith [mem_koszulDualCone_iff.mp hQ]

theorem contDiffOn_partitionKoszulLegendreInv :
    ContDiffOn ℝ ∞ partitionKoszulLegendreInv trueKoszulDualLowerCone :=
  contDiffOn_scaledLegendreInv (by norm_num) fun _ hQ ↦ by linarith [hQ.1]

private theorem sl2DualConeQuad_scaledMap (a : ℝ) {β : sl2R} (hβ : β ∈ koszulCone) :
    sl2DualConeQuad (scaledMap a β) = (a + 1 / Real.sqrt (sl2ConeQuad β)) ^ 2 := by
  have hq : 0 < sl2ConeQuad β := hβ
  have hs : Real.sqrt (sl2ConeQuad β) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  obtain ⟨h0, h1, h2⟩ := scaledKoszulFDerivCLM_basis a β
  have hc0 : sl2DualCoordEquiv (scaledMap a β) 0 =
      sl2CoordEquiv β 0 * (a * Real.sqrt (sl2ConeQuad β) + 1) / sl2ConeQuad β :=
    (sl2DualCoordEquiv_scaledMap a β 0).trans (h0.trans (div_sqrt_add_div_self a _ hq))
  have hc1 : sl2DualCoordEquiv (scaledMap a β) 1 =
      -(sl2CoordEquiv β 1 * (a * Real.sqrt (sl2ConeQuad β) + 1) / sl2ConeQuad β) := by
    have ht := div_sqrt_add_div_self a (sl2CoordEquiv β 1) hq
    rw [sl2DualCoordEquiv_scaledMap, h1, neg_div]; linarith
  have hc2 : sl2DualCoordEquiv (scaledMap a β) 2 =
      -(sl2CoordEquiv β 2 * (a * Real.sqrt (sl2ConeQuad β) + 1) / sl2ConeQuad β) := by
    have ht := div_sqrt_add_div_self a (sl2CoordEquiv β 2) hq
    rw [sl2DualCoordEquiv_scaledMap, h2, neg_div]; linarith
  have hsub : (sl2CoordEquiv β 0) ^ 2 - (sl2CoordEquiv β 1) ^ 2 - (sl2CoordEquiv β 2) ^ 2 =
      sl2ConeQuad β := rfl
  rw [sl2DualConeQuad_apply, hc0, hc1, hc2]
  calc (sl2CoordEquiv β 0 * (a * Real.sqrt (sl2ConeQuad β) + 1) / sl2ConeQuad β) ^ 2 -
        (-(sl2CoordEquiv β 1 * (a * Real.sqrt (sl2ConeQuad β) + 1) / sl2ConeQuad β)) ^ 2 -
        (-(sl2CoordEquiv β 2 * (a * Real.sqrt (sl2ConeQuad β) + 1) / sl2ConeQuad β)) ^ 2
      = ((sl2CoordEquiv β 0) ^ 2 - (sl2CoordEquiv β 1) ^ 2 - (sl2CoordEquiv β 2) ^ 2) *
          (a * Real.sqrt (sl2ConeQuad β) + 1) ^ 2 / (sl2ConeQuad β) ^ 2 := by ring
    _ = (a * Real.sqrt (sl2ConeQuad β) + 1) ^ 2 / Real.sqrt (sl2ConeQuad β) ^ 2 := by
        rw [hsub, Real.sq_sqrt hq.le]; field_simp [hq.ne']
    _ = (a + 1 / Real.sqrt (sl2ConeQuad β)) ^ 2 := by field_simp [hs]

private theorem sl2ConeQuad_scaledLegendreInv {a : ℝ} (ha : 0 ≤ a) {Q : Dual ℝ sl2R}
    (hQ : a ^ 2 < sl2DualConeQuad Q) :
    sl2ConeQuad (scaledLegendreInv a Q) = 1 / (Real.sqrt (sl2DualConeQuad Q) - a) ^ 2 := by
  have hq_pos : 0 < sl2DualConeQuad Q := lt_of_le_of_lt (sq_nonneg a) hQ
  have hR_gt : a < Real.sqrt (sl2DualConeQuad Q) := by
    rw [← Real.sqrt_sq ha]; exact Real.sqrt_lt_sqrt (sq_nonneg a) hQ
  have hR_ne : Real.sqrt (sl2DualConeQuad Q) ≠ 0 := by linarith
  have hRa_ne : Real.sqrt (sl2DualConeQuad Q) - a ≠ 0 := by linarith
  have hR2 : Real.sqrt (sl2DualConeQuad Q) ^ 2 = sl2DualConeQuad Q := Real.sq_sqrt hq_pos.le
  have hsub : (sl2DualCoordEquiv Q 0) ^ 2 - (sl2DualCoordEquiv Q 1) ^ 2 -
      (sl2DualCoordEquiv Q 2) ^ 2 = sl2DualConeQuad Q := rfl
  have hc (i : Fin 3) : sl2CoordEquiv (scaledLegendreInv a Q) i = scaledLegendreInvCoords a Q i :=
    congrFun (LinearEquiv.apply_symm_apply sl2CoordEquiv _) i
  rw [sl2ConeQuad_apply, hc 0, hc 1, hc 2]
  simp only [scaledLegendreInvCoords, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  field_simp [hR_ne, hRa_ne]; linear_combination hsub - hR2

private theorem scaledLegendreInv_scaledMap {a : ℝ} (ha : 0 ≤ a) {β : sl2R}
    (hβ : β ∈ koszulCone) : scaledLegendreInv a (scaledMap a β) = β := by
  have hq : 0 < sl2ConeQuad β := hβ
  have hs_pos : 0 < Real.sqrt (sl2ConeQuad β) := Real.sqrt_pos.mpr hq
  have hs2 : Real.sqrt (sl2ConeQuad β) ^ 2 = sl2ConeQuad β := Real.sq_sqrt hq.le
  have hR : Real.sqrt (sl2DualConeQuad (scaledMap a β)) = a + 1 / Real.sqrt (sl2ConeQuad β) := by
    rw [sl2DualConeQuad_scaledMap a hβ, Real.sqrt_sq (by positivity)]
  have hden : Real.sqrt (sl2DualConeQuad (scaledMap a β)) *
      (Real.sqrt (sl2DualConeQuad (scaledMap a β)) - a) =
      (a * Real.sqrt (sl2ConeQuad β) + 1) / sl2ConeQuad β := by
    rw [hR]
    calc (a + 1 / Real.sqrt (sl2ConeQuad β)) * (a + 1 / Real.sqrt (sl2ConeQuad β) - a)
        = (a * Real.sqrt (sl2ConeQuad β) + 1) / Real.sqrt (sl2ConeQuad β) ^ 2 := by
            field_simp [hs_pos.ne']; ring
      _ = (a * Real.sqrt (sl2ConeQuad β) + 1) / sl2ConeQuad β := by rw [hs2]
  have hnum_ne : a * Real.sqrt (sl2ConeQuad β) + 1 ≠ 0 := by positivity
  obtain ⟨h0, h1, h2⟩ := scaledKoszulFDerivCLM_basis a β
  apply sl2CoordEquiv.injective
  rw [scaledLegendreInv, LinearEquiv.apply_symm_apply]
  funext i; fin_cases i
  · simp only [Fin.zero_eta, scaledLegendreInvCoords, Matrix.cons_val_zero, hden,
      sl2DualCoordEquiv_scaledMap]
    rw [h0.trans (div_sqrt_add_div_self a _ hq)]; field_simp [hq.ne', hnum_ne]
  · simp only [Fin.mk_one, scaledLegendreInvCoords, Matrix.cons_val_one, Matrix.cons_val_zero,
      hden, sl2DualCoordEquiv_scaledMap]
    have hc1 : -scaledKoszulFDerivCLM a β (sl2BasisVec 1) =
        sl2CoordEquiv β 1 * (a * Real.sqrt (sl2ConeQuad β) + 1) / sl2ConeQuad β := by
      rw [h1, neg_div]; linarith [div_sqrt_add_div_self a (sl2CoordEquiv β 1) hq]
    rw [hc1]; field_simp [hq.ne', hnum_ne]
  · simp only [Fin.reduceFinMk, scaledLegendreInvCoords, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, hden, sl2DualCoordEquiv_scaledMap]
    have hc2 : -scaledKoszulFDerivCLM a β (sl2BasisVec 2) =
        sl2CoordEquiv β 2 * (a * Real.sqrt (sl2ConeQuad β) + 1) / sl2ConeQuad β := by
      rw [h2, neg_div]; linarith [div_sqrt_add_div_self a (sl2CoordEquiv β 2) hq]
    rw [hc2]; field_simp [hq.ne', hnum_ne]

private theorem scaledMap_scaledLegendreInv {a : ℝ} (ha : 0 ≤ a) {Q : Dual ℝ sl2R}
    (hQ : a ^ 2 < sl2DualConeQuad Q) : scaledMap a (scaledLegendreInv a Q) = Q := by
  have hR_gt : a < Real.sqrt (sl2DualConeQuad Q) := by
    rw [← Real.sqrt_sq ha]; exact Real.sqrt_lt_sqrt (sq_nonneg a) hQ
  have hR_ne : Real.sqrt (sl2DualConeQuad Q) ≠ 0 := by linarith
  have hRa_pos : 0 < Real.sqrt (sl2DualConeQuad Q) - a := by linarith
  have hcone := sl2ConeQuad_scaledLegendreInv ha hQ
  have hsq : Real.sqrt (sl2ConeQuad (scaledLegendreInv a Q)) =
      1 / (Real.sqrt (sl2DualConeQuad Q) - a) := by
    rw [hcone, one_div, Real.sqrt_inv, Real.sqrt_sq hRa_pos.le, one_div]
  obtain ⟨h0, h1, h2⟩ := scaledKoszulFDerivCLM_basis a (scaledLegendreInv a Q)
  have hc (i : Fin 3) : sl2CoordEquiv (scaledLegendreInv a Q) i = scaledLegendreInvCoords a Q i :=
    congrFun (LinearEquiv.apply_symm_apply sl2CoordEquiv _) i
  apply sl2DualCoordEquiv.injective; funext i; fin_cases i
  · simp only [Fin.zero_eta, sl2DualCoordEquiv_scaledMap]
    rw [h0, hsq, hcone, hc 0]
    simp only [scaledLegendreInvCoords, Matrix.cons_val_zero]
    field_simp [hR_ne, hRa_pos.ne']; ring
  · simp only [Fin.mk_one, sl2DualCoordEquiv_scaledMap]
    rw [h1, hsq, hcone, hc 1]
    simp only [scaledLegendreInvCoords, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [hR_ne, hRa_pos.ne']; ring
  · simp only [Fin.reduceFinMk, sl2DualCoordEquiv_scaledMap]
    rw [h2, hsq, hcone, hc 2]
    simp only [scaledLegendreInvCoords, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    field_simp [hR_ne, hRa_pos.ne']; ring

theorem sl2DualConeQuad_koszulLegendreMap {β : sl2R} (hβ : β ∈ koszulCone) :
    sl2DualConeQuad (koszulLegendreMap β) = (1 + 1 / Real.sqrt (sl2ConeQuad β)) ^ 2 := by
  rw [koszulLegendreMap_eq_scaledMap hβ, sl2DualConeQuad_scaledMap 1 hβ]

theorem sqrt_sl2DualConeQuad_koszulLegendreMap {β : sl2R} (hβ : β ∈ koszulCone) :
    Real.sqrt (sl2DualConeQuad (koszulLegendreMap β)) = 1 + 1 / Real.sqrt (sl2ConeQuad β) := by
  have hpos : 0 ≤ 1 + 1 / Real.sqrt (sl2ConeQuad β) := by
    have := Real.sqrt_pos.mpr hβ; positivity
  rw [sl2DualConeQuad_koszulLegendreMap hβ, Real.sqrt_sq hpos]

theorem koszulLegendreMap_mem_koszulDualCone {β : sl2R} (hβ : β ∈ koszulCone) :
    koszulLegendreMap β ∈ koszulDualCone := by
  rw [mem_koszulDualCone_iff, sl2DualConeQuad_koszulLegendreMap hβ]
  nlinarith [one_div_pos.mpr (Real.sqrt_pos.mpr hβ)]

theorem koszulLegendreMap_mem_koszulDualLowerCone {β : sl2R} (hβ : β ∈ koszulLowerCone) :
    koszulLegendreMap β ∈ koszulDualLowerCone :=
  ⟨koszulLegendreMap_mem_koszulDualCone hβ.1, by
    rw [koszulLegendreMap_coord_zero hβ.1]
    linarith [div_neg_of_neg_of_pos hβ.2 (Real.sqrt_pos.mpr hβ.1),
      div_neg_of_neg_of_pos hβ.2 hβ.1]⟩

theorem koszulLegendreMap_mem_koszulDualUpperCone {β : sl2R} (hβ : β ∈ koszulUpperCone) :
    koszulLegendreMap β ∈ koszulDualUpperCone :=
  ⟨koszulLegendreMap_mem_koszulDualCone hβ.1, by
    rw [koszulLegendreMap_coord_zero hβ.1]
    linarith [div_pos hβ.2 (Real.sqrt_pos.mpr hβ.1), div_pos hβ.2 hβ.1]⟩

theorem sl2ConeQuad_koszulLegendreInv {Q : Dual ℝ sl2R} (hQ : Q ∈ koszulDualCone) :
    sl2ConeQuad (koszulLegendreInv Q) = 1 / (Real.sqrt (sl2DualConeQuad Q) - 1) ^ 2 :=
  sl2ConeQuad_scaledLegendreInv zero_le_one (by linarith [mem_koszulDualCone_iff.mp hQ])

theorem koszulLegendreInv_mem_koszulCone {Q : Dual ℝ sl2R} (hQ : Q ∈ koszulDualCone) :
    koszulLegendreInv Q ∈ koszulCone := by
  rw [mem_koszulCone_iff, sl2ConeQuad_koszulLegendreInv hQ]
  have hR : 1 < Real.sqrt (sl2DualConeQuad Q) := by simpa using Real.sqrt_lt_sqrt zero_le_one hQ
  exact one_div_pos.mpr (sq_pos_of_pos (by linarith))

theorem koszulLegendreInv_mem_koszulLowerCone {Q : Dual ℝ sl2R} (hQ : Q ∈ koszulDualLowerCone) :
    koszulLegendreInv Q ∈ koszulLowerCone :=
  ⟨koszulLegendreInv_mem_koszulCone hQ.1, by
    rw [koszulLegendreInv_coord_zero]
    have hR : 1 < Real.sqrt (sl2DualConeQuad Q) := by
      simpa using Real.sqrt_lt_sqrt zero_le_one hQ.1
    exact div_neg_of_neg_of_pos hQ.2 (mul_pos (by linarith) (by linarith))⟩

theorem koszulLegendreInv_mem_koszulUpperCone {Q : Dual ℝ sl2R} (hQ : Q ∈ koszulDualUpperCone) :
    koszulLegendreInv Q ∈ koszulUpperCone :=
  ⟨koszulLegendreInv_mem_koszulCone hQ.1, by
    rw [koszulLegendreInv_coord_zero]
    have hR : 1 < Real.sqrt (sl2DualConeQuad Q) := by
      simpa using Real.sqrt_lt_sqrt zero_le_one hQ.1
    exact div_pos hQ.2 (mul_pos (by linarith) (by linarith))⟩

/-- Left inverse identity `Θ⁻¹(Θ(β)) = β` on `koszulCone`. -/
theorem koszulLegendreInv_koszulLegendreMap {β : sl2R} (hβ : β ∈ koszulCone) :
    koszulLegendreInv (koszulLegendreMap β) = β := by
  rw [koszulLegendreMap_eq_scaledMap hβ, koszulLegendreInv]
  exact scaledLegendreInv_scaledMap zero_le_one hβ

/-- Right inverse identity `Θ(Θ⁻¹(Q)) = Q` on `koszulDualCone`. -/
theorem koszulLegendreMap_koszulLegendreInv {Q : Dual ℝ sl2R} (hQ : Q ∈ koszulDualCone) :
    koszulLegendreMap (koszulLegendreInv Q) = Q := by
  rw [koszulLegendreMap_eq_scaledMap (koszulLegendreInv_mem_koszulCone hQ), koszulLegendreInv]
  exact scaledMap_scaledLegendreInv zero_le_one (by linarith [mem_koszulDualCone_iff.mp hQ])

theorem bijOn_koszulLegendreMap_cone : Set.BijOn koszulLegendreMap koszulCone koszulDualCone :=
  ⟨fun _ ↦ koszulLegendreMap_mem_koszulDualCone,
    fun _ h₁ _ h₂ heq ↦ by
      rw [← koszulLegendreInv_koszulLegendreMap h₁, ← koszulLegendreInv_koszulLegendreMap h₂, heq],
    fun Q hQ ↦ ⟨koszulLegendreInv Q, koszulLegendreInv_mem_koszulCone hQ,
      koszulLegendreMap_koszulLegendreInv hQ⟩⟩

theorem bijOn_koszulLegendreMap_lowerCone :
    Set.BijOn koszulLegendreMap koszulLowerCone koszulDualLowerCone :=
  ⟨fun _ ↦ koszulLegendreMap_mem_koszulDualLowerCone,
    fun _ h₁ _ h₂ heq ↦ bijOn_koszulLegendreMap_cone.injOn h₁.1 h₂.1 heq,
    fun Q hQ ↦ ⟨koszulLegendreInv Q, koszulLegendreInv_mem_koszulLowerCone hQ,
      koszulLegendreMap_koszulLegendreInv hQ.1⟩⟩

theorem bijOn_koszulLegendreMap_upperCone :
    Set.BijOn koszulLegendreMap koszulUpperCone koszulDualUpperCone :=
  ⟨fun _ ↦ koszulLegendreMap_mem_koszulDualUpperCone,
    fun _ h₁ _ h₂ heq ↦ bijOn_koszulLegendreMap_cone.injOn h₁.1 h₂.1 heq,
    fun Q hQ ↦ ⟨koszulLegendreInv Q, koszulLegendreInv_mem_koszulUpperCone hQ,
      koszulLegendreMap_koszulLegendreInv hQ.1⟩⟩

/-- Bundled Legendre equivalence `koszulCone ≃ koszulDualCone`. -/
def koszulLegendreConeEquiv : koszulCone ≃ koszulDualCone where
  toFun β := ⟨koszulLegendreMap β.1, koszulLegendreMap_mem_koszulDualCone β.2⟩
  invFun Q := ⟨koszulLegendreInv Q.1, koszulLegendreInv_mem_koszulCone Q.2⟩
  left_inv β := Subtype.ext (koszulLegendreInv_koszulLegendreMap β.2)
  right_inv Q := Subtype.ext (koszulLegendreMap_koszulLegendreInv Q.2)
@[simp] theorem coe_koszulLegendreConeEquiv (β : koszulCone) :
    (koszulLegendreConeEquiv β : Dual ℝ sl2R) = koszulLegendreMap β.1 := (rfl)
@[simp] theorem coe_koszulLegendreConeEquiv_symm (Q : koszulDualCone) :
    (koszulLegendreConeEquiv.symm Q : sl2R) = koszulLegendreInv Q.1 := (rfl)

/-- Bundled Legendre equivalence `koszulLowerCone ≃ koszulDualLowerCone`. -/
def koszulLegendreLowerEquiv : koszulLowerCone ≃ koszulDualLowerCone where
  toFun β := ⟨koszulLegendreMap β.1, koszulLegendreMap_mem_koszulDualLowerCone β.2⟩
  invFun Q := ⟨koszulLegendreInv Q.1, koszulLegendreInv_mem_koszulLowerCone Q.2⟩
  left_inv β := Subtype.ext (koszulLegendreInv_koszulLegendreMap β.2.1)
  right_inv Q := Subtype.ext (koszulLegendreMap_koszulLegendreInv Q.2.1)
@[simp] theorem coe_koszulLegendreLowerEquiv (β : koszulLowerCone) :
    (koszulLegendreLowerEquiv β : Dual ℝ sl2R) = koszulLegendreMap β.1 := (rfl)
@[simp] theorem coe_koszulLegendreLowerEquiv_symm (Q : koszulDualLowerCone) :
    (koszulLegendreLowerEquiv.symm Q : sl2R) = koszulLegendreInv Q.1 := (rfl)

/-- Bundled Legendre equivalence `koszulUpperCone ≃ koszulDualUpperCone`. -/
def koszulLegendreUpperEquiv : koszulUpperCone ≃ koszulDualUpperCone where
  toFun β := ⟨koszulLegendreMap β.1, koszulLegendreMap_mem_koszulDualUpperCone β.2⟩
  invFun Q := ⟨koszulLegendreInv Q.1, koszulLegendreInv_mem_koszulUpperCone Q.2⟩
  left_inv β := Subtype.ext (koszulLegendreInv_koszulLegendreMap β.2.1)
  right_inv Q := Subtype.ext (koszulLegendreMap_koszulLegendreInv Q.2.1)
@[simp] theorem coe_koszulLegendreUpperEquiv (β : koszulUpperCone) :
    (koszulLegendreUpperEquiv β : Dual ℝ sl2R) = koszulLegendreMap β.1 := (rfl)
@[simp] theorem coe_koszulLegendreUpperEquiv_symm (Q : koszulDualUpperCone) :
    (koszulLegendreUpperEquiv.symm Q : sl2R) = koszulLegendreInv Q.1 := (rfl)

theorem partitionKoszulLegendreMap_mem_trueKoszulDualLowerCone {β : sl2R}
    (hβ : β ∈ koszulLowerCone) : partitionKoszulLegendreMap β ∈ trueKoszulDualLowerCone := by
  refine ⟨?_, ?_⟩
  · rw [partitionKoszulLegendreMap_eq_scaledMap hβ.1, sl2DualConeQuad_scaledMap 2 hβ.1]
    nlinarith [one_div_pos.mpr (Real.sqrt_pos.mpr hβ.1)]
  · rw [partitionKoszulLegendreMap_coord_zero hβ.1]
    linarith [div_neg_of_neg_of_pos (by linarith [hβ.2] : 2 * sl2CoordEquiv β 0 < 0)
      (Real.sqrt_pos.mpr hβ.1), div_neg_of_neg_of_pos hβ.2 hβ.1]

theorem partitionKoszulLegendreInv_mem_koszulLowerCone {Q : Dual ℝ sl2R}
    (hQ : Q ∈ trueKoszulDualLowerCone) : partitionKoszulLegendreInv Q ∈ koszulLowerCone := by
  have h4 : (2 : ℝ) ^ 2 < sl2DualConeQuad Q := by linarith [hQ.1]
  have hR : 2 < Real.sqrt (sl2DualConeQuad Q) := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) h4
  refine ⟨?_, ?_⟩
  · rw [partitionKoszulLegendreInv, sl2ConeQuad_scaledLegendreInv (by norm_num) h4]
    exact one_div_pos.mpr (sq_pos_of_pos (by linarith))
  · have hc : sl2CoordEquiv (partitionKoszulLegendreInv Q) 0 = sl2DualCoordEquiv Q 0 /
        (Real.sqrt (sl2DualConeQuad Q) * (Real.sqrt (sl2DualConeQuad Q) - 2)) := by
      rw [partitionKoszulLegendreInv, scaledLegendreInv, LinearEquiv.apply_symm_apply]; rfl
    rw [hc]; exact div_neg_of_neg_of_pos hQ.2 (mul_pos (by linarith) (by linarith))

theorem partitionKoszulLegendreInv_partitionKoszulLegendreMap {β : sl2R}
    (hβ : β ∈ koszulCone) : partitionKoszulLegendreInv (partitionKoszulLegendreMap β) = β := by
  rw [partitionKoszulLegendreMap_eq_scaledMap hβ, partitionKoszulLegendreInv]
  exact scaledLegendreInv_scaledMap (by norm_num) hβ

theorem partitionKoszulLegendreMap_partitionKoszulLegendreInv {Q : Dual ℝ sl2R}
    (hQ : Q ∈ trueKoszulDualLowerCone) :
    partitionKoszulLegendreMap (partitionKoszulLegendreInv Q) = Q := by
  rw [partitionKoszulLegendreMap_eq_scaledMap
    (partitionKoszulLegendreInv_mem_koszulLowerCone hQ).1, partitionKoszulLegendreInv]
  exact scaledMap_scaledLegendreInv (by norm_num) (by linarith [hQ.1])

theorem bijOn_partitionKoszulLegendreMap_lowerCone :
    Set.BijOn partitionKoszulLegendreMap koszulLowerCone trueKoszulDualLowerCone :=
  ⟨fun _ ↦ partitionKoszulLegendreMap_mem_trueKoszulDualLowerCone,
    fun _ h₁ _ h₂ heq ↦ by
      rw [← partitionKoszulLegendreInv_partitionKoszulLegendreMap h₁.1,
        ← partitionKoszulLegendreInv_partitionKoszulLegendreMap h₂.1, heq],
    fun Q hQ ↦ ⟨partitionKoszulLegendreInv Q, partitionKoszulLegendreInv_mem_koszulLowerCone hQ,
      partitionKoszulLegendreMap_partitionKoszulLegendreInv hQ⟩⟩

/-- Bundled Legendre equivalence `koszulLowerCone ≃ trueKoszulDualLowerCone`. -/
def partitionKoszulLegendreLowerEquiv : koszulLowerCone ≃ trueKoszulDualLowerCone where
  toFun β :=
    ⟨partitionKoszulLegendreMap β.1, partitionKoszulLegendreMap_mem_trueKoszulDualLowerCone β.2⟩
  invFun Q :=
    ⟨partitionKoszulLegendreInv Q.1, partitionKoszulLegendreInv_mem_koszulLowerCone Q.2⟩
  left_inv β := Subtype.ext (partitionKoszulLegendreInv_partitionKoszulLegendreMap β.2.1)
  right_inv Q := Subtype.ext (partitionKoszulLegendreMap_partitionKoszulLegendreInv Q.2)

/-- Legendre conjugate potential `Φ*(Q) = ⟨Q, Θ⁻¹(Q)⟩ - Φ(Θ⁻¹(Q))` on `sl(2, ℝ)*`. -/
def koszulConjugatePotential (C : ℝ) (Q : Dual ℝ sl2R) : ℝ :=
  Q (koszulLegendreInv Q) - koszulPotential C (koszulLegendreInv Q)
@[simp] theorem koszulConjugatePotential_apply (C : ℝ) (Q : Dual ℝ sl2R) :
    koszulConjugatePotential C Q =
      Q (koszulLegendreInv Q) - koszulPotential C (koszulLegendreInv Q) := (rfl)

private theorem dual_apply_eq_coords (Q : Dual ℝ sl2R) (β : sl2R) :
    Q β = sl2DualCoordEquiv Q 0 * sl2CoordEquiv β 0 +
      sl2DualCoordEquiv Q 1 * sl2CoordEquiv β 1 + sl2DualCoordEquiv Q 2 * sl2CoordEquiv β 2 := by
  conv_lhs => rw [sl2_eq_sum_dualPairing β]
  rw [map_sum, Fin.sum_univ_three]; simp [mul_comm, add_assoc]

theorem contDiffOn_koszulConjugatePotential (C : ℝ) :
    ContDiffOn ℝ ∞ (koszulConjugatePotential C) koszulDualCone := by
  have hc (i : Fin 3) : ContDiffOn ℝ ∞
      (fun Q ↦ sl2DualCoordCLM i Q * sl2CoordCLM i (koszulLegendreInv Q)) koszulDualCone :=
    (sl2DualCoordCLM i).contDiff.contDiffOn.mul
      ((sl2CoordCLM i).contDiff.comp_contDiffOn contDiffOn_koszulLegendreInv)
  have hpair : ContDiffOn ℝ ∞ (fun Q ↦ Q (koszulLegendreInv Q)) koszulDualCone :=
    (((hc 0).add (hc 1)).add (hc 2)).congr fun Q _ ↦ by
      simpa [add_assoc] using dual_apply_eq_coords Q (koszulLegendreInv Q)
  exact hpair.sub ((contDiffOn_koszulPotential C).comp contDiffOn_koszulLegendreInv
    fun _ ↦ koszulLegendreInv_mem_koszulCone)

/-- True Legendre duality `dΦ*(Q)(V) = ⟨V, Θ⁻¹(Q)⟩` on `koszulDualCone` (repairing
`Manuscript1.tex:773-775`). -/
theorem fderiv_koszulConjugatePotential_apply (C : ℝ) {Q : Dual ℝ sl2R} (hQ : Q ∈ koszulDualCone)
    (V : Dual ℝ sl2R) :
    fderiv ℝ (koszulConjugatePotential C) Q V = V (koszulLegendreInv Q) := by
  have hψ : HasFDerivAt koszulLegendreInv (fderiv ℝ koszulLegendreInv Q) Q :=
    ((contDiffOn_koszulLegendreInv.contDiffAt
      (isOpen_koszulDualCone.mem_nhds hQ)).differentiableAt (by simp)).hasFDerivAt
  have hterm (i : Fin 3) : HasFDerivAt
      (fun U : Dual ℝ sl2R ↦ sl2DualCoordCLM i U * sl2CoordCLM i (koszulLegendreInv U))
      (sl2CoordEquiv (koszulLegendreInv Q) i • sl2DualCoordCLM i +
        sl2DualCoordEquiv Q i • ((sl2CoordCLM i).comp (fderiv ℝ koszulLegendreInv Q))) Q := by
    have hcomp_i : HasFDerivAt (fun U ↦ sl2CoordCLM i (koszulLegendreInv U))
        ((sl2CoordCLM i).comp (fderiv ℝ koszulLegendreInv Q)) Q :=
      (sl2CoordCLM i).hasFDerivAt.comp Q hψ
    exact ((sl2DualCoordCLM i).hasFDerivAt.mul hcomp_i).congr_fderiv
      (by ext W; simp [_root_.add_apply, _root_.smul_apply]; ring)
  have hpair : HasFDerivAt (fun U : Dual ℝ sl2R ↦ U (koszulLegendreInv U))
      ((sl2CoordEquiv (koszulLegendreInv Q) 0 • sl2DualCoordCLM 0 +
          sl2DualCoordEquiv Q 0 • ((sl2CoordCLM 0).comp (fderiv ℝ koszulLegendreInv Q))) +
        (sl2CoordEquiv (koszulLegendreInv Q) 1 • sl2DualCoordCLM 1 +
          sl2DualCoordEquiv Q 1 • ((sl2CoordCLM 1).comp (fderiv ℝ koszulLegendreInv Q))) +
        (sl2CoordEquiv (koszulLegendreInv Q) 2 • sl2DualCoordCLM 2 +
          sl2DualCoordEquiv Q 2 • ((sl2CoordCLM 2).comp (fderiv ℝ koszulLegendreInv Q)))) Q :=
    (((hterm 0).add (hterm 1)).add (hterm 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun U ↦ by
        simpa [add_assoc] using dual_apply_eq_coords U (koszulLegendreInv U))
  have hcomp : HasFDerivAt (fun U : Dual ℝ sl2R ↦ koszulPotential C (koszulLegendreInv U))
      ((scaledKoszulFDerivCLM 1 (koszulLegendreInv Q)).comp (fderiv ℝ koszulLegendreInv Q)) Q :=
    (hasFDerivAt_koszulPotential_priv C (koszulLegendreInv_mem_koszulCone hQ)).comp Q hψ
  have hconj : HasFDerivAt (koszulConjugatePotential C) _ Q :=
    (hpair.sub hcomp).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [hconj.fderiv]
  simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, sl2DualCoordCLM_apply, sl2CoordCLM_apply, smul_eq_mul]
  have hcancel : (scaledKoszulFDerivCLM 1 (koszulLegendreInv Q))
      (fderiv ℝ koszulLegendreInv Q V) = Q (fderiv ℝ koszulLegendreInv Q V) := by
    rw [← (hasFDerivAt_koszulPotential_priv 0 (koszulLegendreInv_mem_koszulCone hQ)).fderiv,
      ← koszulLegendreMap_apply, koszulLegendreMap_koszulLegendreInv hQ]
  rw [hcancel, dual_apply_eq_coords V (koszulLegendreInv Q),
    dual_apply_eq_coords Q (fderiv ℝ koszulLegendreInv Q V)]; ring

/-- Coordinate form `∂Φ*/∂Q_i = β_i` of Legendre duality on `koszulDualCone`. -/
theorem fderiv_koszulConjugatePotential_coord (C : ℝ) {Q : Dual ℝ sl2R} (hQ : Q ∈ koszulDualCone)
    (i : Fin 3) :
    fderiv ℝ (koszulConjugatePotential C) Q (sl2Basis.coord i) =
      sl2CoordEquiv (koszulLegendreInv Q) i := by
  rw [fderiv_koszulConjugatePotential_apply C hQ, Basis.coord_apply, sl2Basis_repr_apply,
    sl2CoordEquiv_apply]

/-- Appendix A2's printed inverse expression `4 Q_i / (√(1 + 8R)(1 + √(1 + 8R)))`
(`Manuscript1.tex:1830-1832`). -/
def appendixA2ClaimedInv (Q : Dual ℝ sl2R) : sl2R :=
  let R := Real.sqrt (sl2DualConeQuad Q)
  let S := Real.sqrt (1 + 8 * R)
  sl2CoordEquiv.symm ![4 * sl2DualCoordEquiv Q 0 / (S * (1 + S)),
    -4 * sl2DualCoordEquiv Q 1 / (S * (1 + S)), -4 * sl2DualCoordEquiv Q 2 / (S * (1 + S))]

private theorem koszulLegendreMap_smul_basis_zero {c : ℝ} (hc : c = 1 ∨ c = -1) :
    sl2DualCoordEquiv (koszulLegendreMap (c • sl2BasisVec 0)) = ![2 * c, 0, 0] ∧
      sl2DualConeQuad (koszulLegendreMap (c • sl2BasisVec 0)) = 4 := by
  have hc2 : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hq : sl2ConeQuad (c • sl2BasisVec 0) = 1 := by rw [sl2ConeQuad_smul, hc2, one_mul]; simp
  have hβ : c • sl2BasisVec 0 ∈ koszulCone := by rw [mem_koszulCone_iff, hq]; norm_num
  have hcoords : sl2DualCoordEquiv (koszulLegendreMap (c • sl2BasisVec 0)) = ![2 * c, 0, 0] := by
    funext i; fin_cases i
    · simp only [Fin.zero_eta, koszulLegendreMap_coord_zero hβ, hq, Real.sqrt_one, map_smul,
        Pi.smul_apply, sl2CoordEquiv_basis, ↓reduceIte, smul_eq_mul, mul_one, div_one,
        Matrix.cons_val_zero]; ring
    · simp only [Fin.mk_one, koszulLegendreMap_coord_one hβ, hq, Real.sqrt_one, map_smul,
        Pi.smul_apply, sl2CoordEquiv_basis, Fin.isValue, zero_ne_one, ↓reduceIte, smul_eq_mul,
        mul_zero, neg_zero, zero_div, sub_self, Matrix.cons_val_one, Matrix.cons_val_zero]
    · simp only [Fin.reduceFinMk, koszulLegendreMap_coord_two hβ, hq, Real.sqrt_one, map_smul,
        Pi.smul_apply, sl2CoordEquiv_basis, Fin.isValue, Fin.reduceEq, ↓reduceIte, smul_eq_mul,
        mul_zero, neg_zero, zero_div, sub_self, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
  exact ⟨hcoords, by rw [sl2DualConeQuad_apply, hcoords]; simp; nlinarith [hc2]⟩

private theorem appendixA2ClaimedInv_smul_ne {c : ℝ} (hc : c = 1 ∨ c = -1) :
    appendixA2ClaimedInv (koszulLegendreMap (c • sl2BasisVec 0)) ≠ c • sl2BasisVec 0 := by
  intro heq
  have hc0 := congrArg (fun x ↦ sl2CoordEquiv x 0) heq
  obtain ⟨hQ, hquad⟩ := koszulLegendreMap_smul_basis_zero hc
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h0 : sl2CoordEquiv (appendixA2ClaimedInv (koszulLegendreMap (c • sl2BasisVec 0))) 0 =
      4 * (2 * c) / (Real.sqrt 17 * (1 + Real.sqrt 17)) := by
    rw [appendixA2ClaimedInv, LinearEquiv.apply_symm_apply]
    dsimp only [Matrix.cons_val_zero]
    rw [hquad, hsqrt4, hQ, show (1 : ℝ) + 8 * 2 = 17 by norm_num]
    simp only [Matrix.cons_val_zero]
  simp only [h0, map_smul, Pi.smul_apply, sl2CoordEquiv_basis, ↓reduceIte, smul_eq_mul,
    mul_one] at hc0
  have hgt4 : (4 : ℝ) < Real.sqrt 17 := by
    rw [show (4 : ℝ) = Real.sqrt (4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hden_pos : 0 < Real.sqrt 17 * (1 + Real.sqrt 17) := by positivity
  have hmul : 8 * c = c * (Real.sqrt 17 * (1 + Real.sqrt 17)) := by
    have := (div_eq_iff hden_pos.ne').mp hc0; linarith
  rcases hc with rfl | rfl <;> nlinarith

/-- Counterexample in `koszulLowerCone`: Appendix A2's `appendixA2ClaimedInv` fails to invert
`koszulLegendreMap` at `-α₁ ∈ koszulLowerCone`. -/
theorem appendixA2ClaimedInv_koszulLegendreMap_neg_ne :
    appendixA2ClaimedInv (koszulLegendreMap (-sl2BasisVec 0)) ≠ -sl2BasisVec 0 := by
  simpa using appendixA2ClaimedInv_smul_ne (Or.inr rfl)

/-- Counterexample in `koszulUpperCone`: Appendix A2's `appendixA2ClaimedInv` fails to invert
`koszulLegendreMap` at `α₁ ∈ koszulUpperCone`. -/
theorem appendixA2ClaimedInv_koszulLegendreMap_pos_ne :
    appendixA2ClaimedInv (koszulLegendreMap (sl2BasisVec 0)) ≠ sl2BasisVec 0 := by
  simpa using appendixA2ClaimedInv_smul_ne (Or.inl rfl)

private theorem fderiv_potential_comp_inv_coord_zero (C : ℝ) {Q : Dual ℝ sl2R}
    (hQ : Q ∈ koszulDualCone) :
    fderiv ℝ (fun U ↦ koszulPotential C (koszulLegendreInv U)) Q (sl2Basis.coord 0) =
      -sl2DualCoordEquiv Q 0 / (Real.sqrt (sl2DualConeQuad Q) - 1) ^ 2 := by
  have hR_gt : 1 < Real.sqrt (sl2DualConeQuad Q) := by
    simpa using Real.sqrt_lt_sqrt zero_le_one hQ
  have hR_pos : 0 < Real.sqrt (sl2DualConeQuad Q) := by linarith
  have hR1_pos : 0 < Real.sqrt (sl2DualConeQuad Q) - 1 := by linarith
  have hev : (fun U ↦ koszulPotential C (koszulLegendreInv U)) =ᶠ[𝓝 Q]
      fun U ↦ -Real.log (2 * Real.pi) + 1 / (Real.sqrt (sl2DualConeQuad U) - 1) -
        Real.log (Real.sqrt (sl2DualConeQuad U) - 1) + C := by
    filter_upwards [isOpen_koszulDualCone.mem_nhds hQ] with U hU
    have hRU : 0 < Real.sqrt (sl2DualConeQuad U) - 1 := by
      have : 1 < Real.sqrt (sl2DualConeQuad U) := by simpa using Real.sqrt_lt_sqrt zero_le_one hU
      linarith
    rw [koszulPotential_apply, sl2ConeQuad_koszulLegendreInv hU, one_div, Real.sqrt_inv,
      Real.sqrt_sq hRU.le, Real.log_inv, Real.log_pow, Nat.cast_ofNat]; ring
  have hc (i : Fin 3) : HasFDerivAt (fun x ↦ (sl2DualCoordCLM i x) ^ 2)
      ((2 * sl2DualCoordEquiv Q i) • sl2DualCoordCLM i) Q := by
    simpa [pow_one, mul_comm, smul_smul] using (sl2DualCoordCLM i).hasFDerivAt.pow 2
  have hq_ne : sl2DualConeQuad Q ≠ 0 := by linarith [mem_koszulDualCone_iff.mp hQ]
  have hR_fd := (Real.hasDerivAt_sqrt hq_ne).comp_hasFDerivAt Q (((hc 0).sub (hc 1)).sub (hc 2))
  have hsub : HasDerivAt (fun r : ℝ ↦ r - 1) 1 (Real.sqrt (sl2DualConeQuad Q)) :=
    (hasDerivAt_id _).sub_const 1
  have h1d : HasDerivAt (fun r : ℝ ↦ -Real.log (2 * Real.pi) + 1 / (r - 1) - Real.log (r - 1) + C)
      (-(1 / (Real.sqrt (sl2DualConeQuad Q) - 1) ^ 2) - 1 / (Real.sqrt (sl2DualConeQuad Q) - 1))
      (Real.sqrt (sl2DualConeQuad Q)) := by
    have hinv := hsub.inv hR1_pos.ne'
    have hlog := (Real.hasDerivAt_log hR1_pos.ne').comp (Real.sqrt (sl2DualConeQuad Q)) hsub
    refine (((((hasDerivAt_const _ (-Real.log (2 * Real.pi))).add hinv).sub hlog).add_const C
      ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by
        simp [one_div])).congr_deriv ?_
    ring
  rw [((h1d.comp_hasFDerivAt Q hR_fd).congr_of_eventuallyEq hev).fderiv]
  simp only [_root_.sub_apply, _root_.smul_apply, sl2DualCoordCLM_apply, sl2DualCoordEquiv_apply,
    Basis.coord_apply, sl2Basis_repr_apply, slTracePairing_sl2BasisVec_sl2DualBasisVec, ↓reduceIte,
    Fin.isValue, Fin.reduceEq, smul_eq_mul]
  field_simp [hR_pos.ne', hR1_pos.ne']; ring

private theorem printedLegendreRelation_smul_ne (C : ℝ) {c : ℝ} (hc : c = 1 ∨ c = -1) :
    let Q := koszulLegendreMap (c • sl2BasisVec 0)
    let d0 := fderiv ℝ (fun U ↦ koszulPotential C (koszulLegendreInv U)) Q (sl2Basis.coord 0)
    sl2CoordEquiv (koszulLegendreInv Q) 0 ≠ sl2DualCoordEquiv Q 0 * d0 - d0 := by
  dsimp only
  have hc2 : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hβ : c • sl2BasisVec 0 ∈ koszulCone := by
    rw [mem_koszulCone_iff, sl2ConeQuad_smul, hc2, one_mul]; exact sl2BasisVec_zero_mem_koszulCone
  rw [koszulLegendreInv_koszulLegendreMap hβ,
    fderiv_potential_comp_inv_coord_zero C (koszulLegendreMap_mem_koszulDualCone hβ)]
  obtain ⟨hQ, hquad⟩ := koszulLegendreMap_smul_basis_zero hc
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hquad, hsqrt4, hQ]; simp only [map_smul, Pi.smul_apply, sl2CoordEquiv_basis, ↓reduceIte,
    smul_eq_mul, mul_one, Matrix.cons_val_zero]
  rcases hc with rfl | rfl <;> norm_num

/-- Counterexample in `koszulDualLowerCone`: the printed relation
`β_1 = Q_1 ∂_{Q_1}(Φ ∘ Θ⁻¹) - ∂_{Q_1}(Φ ∘ Θ⁻¹)` (`Manuscript1.tex:773-775`) fails at
`Q = koszulLegendreMap (-α₁) ∈ koszulDualLowerCone` (`-1 ≠ -6`). -/
theorem printedLegendreRelation_neg_ne (C : ℝ) :
    let Q := koszulLegendreMap (-sl2BasisVec 0)
    let d0 := fderiv ℝ (fun U ↦ koszulPotential C (koszulLegendreInv U)) Q (sl2Basis.coord 0)
    sl2CoordEquiv (koszulLegendreInv Q) 0 ≠ sl2DualCoordEquiv Q 0 * d0 - d0 := by
  simpa using printedLegendreRelation_smul_ne C (Or.inr rfl)

/-- Counterexample in `koszulDualUpperCone`: the printed relation
`β_1 = Q_1 ∂_{Q_1}(Φ ∘ Θ⁻¹) - ∂_{Q_1}(Φ ∘ Θ⁻¹)` (`Manuscript1.tex:773-775`) fails at
`Q = koszulLegendreMap α₁ ∈ koszulDualUpperCone` (`1 ≠ -2`). -/
theorem printedLegendreRelation_pos_ne (C : ℝ) :
    let Q := koszulLegendreMap (sl2BasisVec 0)
    let d0 := fderiv ℝ (fun U ↦ koszulPotential C (koszulLegendreInv U)) Q (sl2Basis.coord 0)
    sl2CoordEquiv (koszulLegendreInv Q) 0 ≠ sl2DualCoordEquiv Q 0 * d0 - d0 := by
  simpa using printedLegendreRelation_smul_ne C (Or.inl rfl)

/-! ### 4. Exact `3 × 3` Hessian / Fisher–Souriau matrix, determinant, and `IsHessianMetric` -/

/-- Explicit `3 × 3` real matrix builder avoiding `!![...]` under `module`. -/
def mat3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02
    | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12
    | 2, 0 => a20 | 2, 1 => a21 | 2, 2 => a22

/-- Exact two-term `3 × 3` Hessian matrix `∂²Φ / ∂β_i ∂β_j` (`Manuscript1.tex:828-843,
1838-1853`). -/
def koszulHessianMatrix (β : sl2R) : Matrix (Fin 3) (Fin 3) ℝ :=
  let b0 := sl2CoordEquiv β 0; let b1 := sl2CoordEquiv β 1; let b2 := sl2CoordEquiv β 2
  let q := sl2ConeQuad β
  (1 / q ^ ((3 : ℝ) / 2)) • mat3 (-b1 ^ 2 - b2 ^ 2) (b0 * b1) (b0 * b2)
      (b0 * b1) (-b0 ^ 2 + b2 ^ 2) (-b1 * b2) (b0 * b2) (-b1 * b2) (-b0 ^ 2 + b1 ^ 2) +
    (1 / q ^ 2) • mat3 (-b0 ^ 2 - b1 ^ 2 - b2 ^ 2) (2 * b0 * b1) (2 * b0 * b2)
      (2 * b0 * b1) (-b0 ^ 2 - b1 ^ 2 + b2 ^ 2) (-2 * b1 * b2)
      (2 * b0 * b2) (-2 * b1 * b2) (-b0 ^ 2 + b1 ^ 2 - b2 ^ 2)

/-- Positive-definite Fisher–Souriau metric matrix `I₊(β) = -Hess(Φ)(β) = Hess(ln χ)(β)`. -/
def fisherSouriauMatrix (β : sl2R) : Matrix (Fin 3) (Fin 3) ℝ := -koszulHessianMatrix β
@[simp] theorem fisherSouriauMatrix_apply (β : sl2R) (i j : Fin 3) :
    fisherSouriauMatrix β i j = -koszulHessianMatrix β i j := (rfl)

private theorem rpow_three_halves_eq_mul_sqrt {q : ℝ} (hq : 0 < q) :
    q ^ ((3 : ℝ) / 2) = q * Real.sqrt q := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hq.le (by norm_num)]; norm_num

private theorem hasFDerivAt_koszulFDerivCLM {β : sl2R} (hβ : β ∈ koszulCone) :
    ∃ L : sl2R →L[ℝ] sl2R →L[ℝ] ℝ, HasFDerivAt (scaledKoszulFDerivCLM 1) L β ∧
      ∀ i j : Fin 3, L (sl2BasisVec i) (sl2BasisVec j) = koszulHessianMatrix β i j := by
  have hq : 0 < sl2ConeQuad β := hβ
  have hs_pos : 0 < Real.sqrt (sl2ConeQuad β) := Real.sqrt_pos.mpr hq
  have hs2 : Real.sqrt (sl2ConeQuad β) ^ 2 = sl2ConeQuad β := Real.sq_sqrt hq.le
  have hweight : HasDerivAt (fun t : ℝ ↦ 1 / Real.sqrt t + 1 / t)
      (-(1 / (2 * sl2ConeQuad β * Real.sqrt (sl2ConeQuad β))) - 1 / (sl2ConeQuad β) ^ 2)
      (sl2ConeQuad β) := by
    have h1 := (Real.hasDerivAt_sqrt hq.ne').inv hs_pos.ne'
    have h2 : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(sl2ConeQuad β ^ 2)⁻¹) (sl2ConeQuad β) :=
      hasDerivAt_inv hq.ne'
    refine (h1.add h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by simp [one_div]) |>.congr_deriv ?_
    rw [hs2]; field_simp [hq.ne', hs_pos.ne']; ring
  set w : sl2R → ℝ := fun y ↦ 1 / Real.sqrt (sl2ConeQuad y) + 1 / sl2ConeQuad y
  set dw : sl2R →L[ℝ] ℝ :=
    (-(1 / (2 * sl2ConeQuad β * Real.sqrt (sl2ConeQuad β))) - 1 / (sl2ConeQuad β) ^ 2) •
      sl2ConeQuadFDeriv β
  have hw : HasFDerivAt w dw β :=
    (hweight.comp_hasFDerivAt β (hasFDerivAt_sl2ConeQuad β)).congr_fderiv
      (by ext u; simp [dw, smul_eq_mul])
  have hc (k : Fin 3) : HasFDerivAt (fun y ↦ w y * sl2CoordCLM k y)
      (sl2CoordEquiv β k • dw + w β • sl2CoordCLM k) β :=
    (hw.mul (sl2CoordCLM k).hasFDerivAt).congr_fderiv
      (by ext u; simp [_root_.add_apply, _root_.smul_apply]; ring)
  have hfd0 := (((hc 0).smul_const (sl2CoordCLM 0)).sub
    ((hc 1).smul_const (sl2CoordCLM 1))).sub ((hc 2).smul_const (sl2CoordCLM 2))
  have hfd : HasFDerivAt (scaledKoszulFDerivCLM 1)
      (((sl2CoordEquiv β 0 • dw + w β • sl2CoordCLM 0).smulRight (sl2CoordCLM 0)) -
        ((sl2CoordEquiv β 1 • dw + w β • sl2CoordCLM 1).smulRight (sl2CoordCLM 1)) -
        ((sl2CoordEquiv β 2 • dw + w β • sl2CoordCLM 2).smulRight (sl2CoordCLM 2))) β :=
    hfd0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      ext u
      simp only [scaledKoszulFDerivCLM, Pi.sub_apply, _root_.sub_apply, _root_.smul_apply,
        sl2CoordCLM_apply, w, smul_eq_mul])
  refine ⟨_, hfd, fun i j ↦ ?_⟩
  simp only [_root_.sub_apply, ContinuousLinearMap.smulRight_apply, _root_.add_apply,
    _root_.smul_apply, sl2CoordCLM_apply, koszulHessianMatrix, rpow_three_halves_eq_mul_sqrt hq,
    w, dw, sl2ConeQuadFDeriv, smul_eq_mul]
  have hsub : (sl2CoordEquiv β 0) ^ 2 - (sl2CoordEquiv β 1) ^ 2 - (sl2CoordEquiv β 2) ^ 2 =
      sl2ConeQuad β := rfl
  fin_cases i <;> fin_cases j <;> (
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mat3, Matrix.of_apply,
      Matrix.add_apply, Matrix.smul_apply]
    simp only [Fin.isValue, sl2CoordEquiv_basis, ↓reduceIte, zero_ne_one, one_ne_zero,
      Fin.reduceEq, smul_eq_mul]
    field_simp [hq.ne', hs_pos.ne']
    generalize Real.sqrt (sl2ConeQuad β) = s
    rw [← hsub]
    ring)

/-- Exact agreement of `hessianBilinForm (koszulPotential C) β` in the basis `(α₁, α₂, α₃)` with
`koszulHessianMatrix β` on `koszulCone`. -/
theorem hessianBilinForm_koszulPotential_basis {β : sl2R} (hβ : β ∈ koszulCone) (C : ℝ)
    (i j : Fin 3) :
    hessianBilinForm (koszulPotential C) β (sl2BasisVec i) (sl2BasisVec j) =
      koszulHessianMatrix β i j := by
  obtain ⟨L, hL, hLij⟩ := hasFDerivAt_koszulFDerivCLM hβ
  have hev : (fun y ↦ fderiv ℝ (koszulPotential C) y) =ᶠ[𝓝 β] scaledKoszulFDerivCLM 1 := by
    filter_upwards [isOpen_koszulCone.mem_nhds hβ] with y hy
    exact (hasFDerivAt_koszulPotential_priv C hy).fderiv
  rw [hessianBilinForm_apply, (hL.congr_of_eventuallyEq hev).fderiv, hLij]

private theorem hessianBilinForm_neg_apply (C : ℝ) {β : sl2R} (hβ : β ∈ koszulCone) (u v : sl2R) :
    hessianBilinForm (fun x ↦ -koszulPotential C x) β u v =
      -hessianBilinForm (koszulPotential C) β u v := by
  obtain ⟨L, hL, _⟩ := hasFDerivAt_koszulFDerivCLM hβ
  have hev_pos : (fun y ↦ fderiv ℝ (koszulPotential C) y) =ᶠ[𝓝 β] scaledKoszulFDerivCLM 1 := by
    filter_upwards [isOpen_koszulCone.mem_nhds hβ] with y hy
    exact (hasFDerivAt_koszulPotential_priv C hy).fderiv
  have hev_neg : (fun y ↦ fderiv ℝ (fun x ↦ -koszulPotential C x) y) =ᶠ[𝓝 β]
      fun y ↦ -scaledKoszulFDerivCLM 1 y := by
    filter_upwards [isOpen_koszulCone.mem_nhds hβ] with y hy
    exact ((hasFDerivAt_koszulPotential_priv C hy).neg).fderiv
  rw [hessianBilinForm_apply, hessianBilinForm_apply, (hL.congr_of_eventuallyEq hev_pos).fderiv,
    ((hL.neg).congr_of_eventuallyEq hev_neg).fderiv, _root_.neg_apply, _root_.neg_apply]

/-- Exact agreement of `hessianBilinForm (fun x ↦ -koszulPotential C x) β` in `(α₁, α₂, α₃)` with
`fisherSouriauMatrix β` on `koszulCone`. -/
theorem hessianBilinForm_neg_koszulPotential_basis {β : sl2R} (hβ : β ∈ koszulCone) (C : ℝ)
    (i j : Fin 3) :
    hessianBilinForm (fun x ↦ -koszulPotential C x) β (sl2BasisVec i) (sl2BasisVec j) =
      fisherSouriauMatrix β i j := by
  rw [hessianBilinForm_neg_apply C hβ, hessianBilinForm_koszulPotential_basis hβ C i j,
    fisherSouriauMatrix_apply]

/-- Exact determinant `(koszulHessianMatrix β).det = -(1 + √q)² / q³` (`< 0`) on `koszulCone`. -/
theorem koszulHessianMatrix_det {β : sl2R} (hβ : β ∈ koszulCone) :
    (koszulHessianMatrix β).det =
      -(1 + Real.sqrt (sl2ConeQuad β)) ^ 2 / (sl2ConeQuad β) ^ 3 := by
  have hq : 0 < sl2ConeQuad β := hβ
  have hs_pos : 0 < Real.sqrt (sl2ConeQuad β) := Real.sqrt_pos.mpr hq
  set b0 := sl2CoordEquiv β 0; set b1 := sl2CoordEquiv β 1; set b2 := sl2CoordEquiv β 2
  set s := Real.sqrt (sl2ConeQuad β)
  have hsc : 1 / (sl2ConeQuad β * s) = (1 / (sl2ConeQuad β) ^ 2) * s := by
    calc 1 / (sl2ConeQuad β * s) = s / (sl2ConeQuad β * s ^ 2) := by
          field_simp [hq.ne', hs_pos.ne']
      _ = (1 / (sl2ConeQuad β) ^ 2) * s := by rw [Real.sq_sqrt hq.le]; ring
  set N : Matrix (Fin 3) (Fin 3) ℝ :=
    s • mat3 (-b1 ^ 2 - b2 ^ 2) (b0 * b1) (b0 * b2) (b0 * b1) (-b0 ^ 2 + b2 ^ 2) (-b1 * b2)
        (b0 * b2) (-b1 * b2) (-b0 ^ 2 + b1 ^ 2) +
      mat3 (-b0 ^ 2 - b1 ^ 2 - b2 ^ 2) (2 * b0 * b1) (2 * b0 * b2)
        (2 * b0 * b1) (-b0 ^ 2 - b1 ^ 2 + b2 ^ 2) (-2 * b1 * b2)
        (2 * b0 * b2) (-2 * b1 * b2) (-b0 ^ 2 + b1 ^ 2 - b2 ^ 2)
  have hmat : koszulHessianMatrix β = (1 / (sl2ConeQuad β) ^ 2) • N := by
    ext i j; simp only [koszulHessianMatrix, rpow_three_halves_eq_mul_sqrt hq, N, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, b0, b1, b2, s]; rw [hsc]; ring
  have hNdet : N.det = -(sl2ConeQuad β) ^ 3 * (1 + s) ^ 2 := by
    rw [Matrix.det_fin_three]
    dsimp only [N, mat3, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply]
    simp only [sl2ConeQuad_apply, smul_eq_mul, b0, b1, b2]; ring
  rw [hmat, Matrix.det_smul, Fintype.card_fin, hNdet]; field_simp [hq.ne']

theorem koszulHessianMatrix_det_lt_zero {β : sl2R} (hβ : β ∈ koszulCone) :
    (koszulHessianMatrix β).det < 0 := by
  rw [koszulHessianMatrix_det hβ]
  have hs : 0 < 1 + Real.sqrt (sl2ConeQuad β) := by linarith [Real.sqrt_pos.mpr hβ]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hs)) (pow_pos hβ 3)

/-- Exact determinant `(fisherSouriauMatrix β).det = (1 + √q)² / q³` (`> 0`) on `koszulCone`. -/
theorem fisherSouriauMatrix_det {β : sl2R} (hβ : β ∈ koszulCone) :
    (fisherSouriauMatrix β).det =
      (1 + Real.sqrt (sl2ConeQuad β)) ^ 2 / (sl2ConeQuad β) ^ 3 := by
  rw [fisherSouriauMatrix, Matrix.det_neg, Fintype.card_fin, koszulHessianMatrix_det hβ]
  norm_num; ring

theorem fisherSouriauMatrix_det_pos {β : sl2R} (hβ : β ∈ koszulCone) :
    0 < (fisherSouriauMatrix β).det := by
  rw [fisherSouriauMatrix_det hβ]
  have hs : 0 < 1 + Real.sqrt (sl2ConeQuad β) := by linarith [Real.sqrt_pos.mpr hβ]
  exact div_pos (sq_pos_of_pos hs) (pow_pos hβ 3)

private theorem hessianBilinForm_neg_koszulPotential_pos (C : ℝ) {β : sl2R} (hβ : β ∈ koszulCone)
    {u : sl2R} (hu : u ≠ 0) :
    0 < hessianBilinForm (fun x ↦ -koszulPotential C x) β u u := by
  have hq : 0 < sl2ConeQuad β := hβ
  have hq32 : 0 < (sl2ConeQuad β) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hq _
  have hq2 : 0 < (sl2ConeQuad β) ^ 2 := sq_pos_of_pos hq
  conv_rhs => rw [sl2_eq_sum_dualPairing u]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    ← sl2CoordEquiv_apply, hessianBilinForm_neg_koszulPotential_basis hβ C]
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, fisherSouriauMatrix_apply, koszulHessianMatrix, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  dsimp only [mat3, Matrix.of_apply]
  set b0 := sl2CoordEquiv β 0; set b1 := sl2CoordEquiv β 1; set b2 := sl2CoordEquiv β 2
  set u0 := sl2CoordEquiv u 0; set u1 := sl2CoordEquiv u 1; set u2 := sl2CoordEquiv u 2
  set Q1 := (b1 ^ 2 + b2 ^ 2) * u0 ^ 2 - 2 * b0 * b1 * u0 * u1 - 2 * b0 * b2 * u0 * u2 +
    (b0 ^ 2 - b2 ^ 2) * u1 ^ 2 + 2 * b1 * b2 * u1 * u2 + (b0 ^ 2 - b1 ^ 2) * u2 ^ 2
  set W := b0 * u0 - b1 * u1 - b2 * u2
  suffices hpos : 0 < Q1 / sl2ConeQuad β ^ ((3 : ℝ) / 2) + (Q1 + W ^ 2) / sl2ConeQuad β ^ 2 by
    convert hpos using 1; simp only [Q1, W]; ring
  have hb0_sq : 0 < b0 ^ 2 := by
    have : 0 < b0 ^ 2 - b1 ^ 2 - b2 ^ 2 := hq; nlinarith [sq_nonneg b1, sq_nonneg b2]
  have hsos : b0 ^ 2 * Q1 = sl2ConeQuad β * ((b0 * u1 - b1 * u0) ^ 2 + (b0 * u2 - b2 * u0) ^ 2) +
      (b1 * (b0 * u1 - b1 * u0) + b2 * (b0 * u2 - b2 * u0)) ^ 2 := by
    simp only [Q1, sl2ConeQuad_apply, b0, b1, b2]; ring
  have hQ1_nonneg : 0 ≤ Q1 := nonneg_of_mul_nonneg_right (by rw [hsos]; positivity) hb0_sq
  have hsum_pos : 0 < Q1 + W ^ 2 := by
    by_contra hle
    have hQ1_zero : Q1 = 0 := by nlinarith [sq_nonneg W]
    have hW_zero : W = 0 := by nlinarith [sq_nonneg W]
    rw [hQ1_zero, mul_zero] at hsos
    have hXY : (b0 * u1 - b1 * u0) ^ 2 + (b0 * u2 - b2 * u0) ^ 2 = 0 := by
      have h1 : 0 ≤ sl2ConeQuad β * ((b0 * u1 - b1 * u0) ^ 2 + (b0 * u2 - b2 * u0) ^ 2) := by
        positivity
      have h2 : 0 ≤ (b1 * (b0 * u1 - b1 * u0) + b2 * (b0 * u2 - b2 * u0)) ^ 2 := sq_nonneg _
      have hmul0 : sl2ConeQuad β * ((b0 * u1 - b1 * u0) ^ 2 + (b0 * u2 - b2 * u0) ^ 2) = 0 := by
        linarith
      exact (mul_eq_zero.mp hmul0).resolve_left hq.ne'
    have hX2 : (b0 * u1 - b1 * u0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (b0 * u1 - b1 * u0), sq_nonneg (b0 * u2 - b2 * u0)]
    have hY2 : (b0 * u2 - b2 * u0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (b0 * u1 - b1 * u0), sq_nonneg (b0 * u2 - b2 * u0)]
    have hX : b0 * u1 - b1 * u0 = 0 := sq_eq_zero_iff.mp hX2
    have hY : b0 * u2 - b2 * u0 = 0 := sq_eq_zero_iff.mp hY2
    have hqu0 : sl2ConeQuad β * u0 = b0 * W + b1 * (b0 * u1 - b1 * u0) +
        b2 * (b0 * u2 - b2 * u0) := by simp only [W, sl2ConeQuad_apply, b0, b1, b2]; ring
    rw [hW_zero, hX, hY] at hqu0
    have hu0 : u0 = 0 := by nlinarith
    have hb0_ne : b0 ≠ 0 := fun h ↦ by rw [h] at hb0_sq; norm_num at hb0_sq
    have hu1 : u1 = 0 := (mul_eq_zero.mp (by rw [hu0] at hX; linarith)).resolve_left hb0_ne
    have hu2 : u2 = 0 := (mul_eq_zero.mp (by rw [hu0] at hY; linarith)).resolve_left hb0_ne
    apply hu; apply sl2CoordEquiv.injective; funext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, map_zero, Pi.zero_apply]
    · exact hu0
    · exact hu1
    · exact hu2
  exact add_pos_of_nonneg_of_pos (div_nonneg hQ1_nonneg hq32.le) (div_pos hsum_pos hq2)

/-- Strict negative definiteness of `hessianBilinForm (koszulPotential C) β` on `koszulCone`. -/
theorem hessianBilinForm_koszulPotential_neg_of_ne_zero (C : ℝ) {β : sl2R} (hβ : β ∈ koszulCone)
    {u : sl2R} (hu : u ≠ 0) :
    hessianBilinForm (koszulPotential C) β u u < 0 := by
  linarith [hessianBilinForm_neg_koszulPotential_pos C hβ hu, hessianBilinForm_neg_apply C hβ u u]

/-- `hessianBilinForm (koszulPotential C) (-α₁)` is not positive definite (`-α₁ ∈ Ω₋`). -/
theorem not_posDef_koszulPotential (C : ℝ) :
    ¬(hessianBilinForm (koszulPotential C) (-sl2BasisVec 0)).toQuadraticMap.PosDef := by
  intro hpos
  have hne : sl2BasisVec 0 ≠ 0 := fun h0 ↦ by
    have := congrArg (fun x ↦ sl2CoordEquiv x 0) h0
    rw [sl2CoordEquiv_basis, map_zero, Pi.zero_apply] at this
    norm_num at this
  have h1 : 0 < hessianBilinForm (koszulPotential C) (-sl2BasisVec 0) (sl2BasisVec 0)
      (sl2BasisVec 0) := hpos (sl2BasisVec 0) hne
  linarith [hessianBilinForm_koszulPotential_neg_of_ne_zero C neg_sl2BasisVec_zero_mem_koszulCone
    hne]

/-- `-koszulPotential C` defines a genuine positive-definite `IsHessianMetric` on `koszulCone`. -/
theorem isHessianMetric_neg_koszulPotential (C : ℝ) :
    IsHessianMetric koszulCone (fun β ↦ -koszulPotential C β) where
  isOpen := isOpen_koszulCone
  contDiffOn := ((contDiffOn_koszulPotential C).neg).of_le (by simp)
  posDef _ hβ _ hu := hessianBilinForm_neg_koszulPotential_pos C hβ hu

/-- `-koszulPotential C` defines a genuine positive-definite `IsHessianMetric` on
`koszulLowerCone`. -/
theorem isHessianMetric_neg_koszulPotential_lowerCone (C : ℝ) :
    IsHessianMetric koszulLowerCone (fun β ↦ -koszulPotential C β) where
  isOpen := isOpen_koszulLowerCone
  contDiffOn :=
    (((contDiffOn_koszulPotential C).mono fun _ (h : _ ∈ koszulLowerCone) ↦ h.1).neg).of_le
      (by simp)
  posDef _ hβ _ hu := hessianBilinForm_neg_koszulPotential_pos C hβ.1 hu

/-- `-koszulPotential C` defines a genuine positive-definite `IsHessianMetric` on
`koszulUpperCone`. -/
theorem isHessianMetric_neg_koszulPotential_upperCone (C : ℝ) :
    IsHessianMetric koszulUpperCone (fun β ↦ -koszulPotential C β) where
  isOpen := isOpen_koszulUpperCone
  contDiffOn :=
    (((contDiffOn_koszulPotential C).mono fun _ (h : _ ∈ koszulUpperCone) ↦ h.1).neg).of_le
      (by simp)
  posDef _ hβ _ hu := hessianBilinForm_neg_koszulPotential_pos C hβ.1 hu

end Papers.arxiv_2609_30976
