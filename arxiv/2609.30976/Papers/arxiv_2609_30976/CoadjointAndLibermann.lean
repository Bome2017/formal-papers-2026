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

public import PaperLib.Geometry.Symplectic.LibermannFoliation
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Papers.arxiv_2609_30976.UpperHalfPlaneMomentMap

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Casimir Invariants, Coadjoint Orbit Duality, and Libermann Foliations on `ℍ`

Under standard Lean axioms, this module formalizes Section 4 (`\label{sec4}`, `\label{tho2}`,
lines 850–893, 910–919) and Section 5 Part 1 (`\label{sec5}`, `\label{tho3}`, lines 944–1053) of
Prosper Rosaire Mama Assandje, Frédéric Barbaresco, Romain Nimpa Pefoukeu, Michel Bertrand Djiadeu
Ngaha, and Nozah Mba Frankel, *"Geometric Dissipation Structures and the Koszul Form"*
(`arXiv:2609.30976v1`), on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Source correspondence & errata
`Manuscript1.tex` (`arXiv:2609.30976v1`, `\label{sec4}` `\label{tho2}`, `\label{sec5}`
`\label{tho3}` Part 1). Errata: `{J₁, J₂} = -2 J₃` vs `2 J₃`
(`poissonBracket_momentCoord₁_momentCoord₂_ne_two_mul`); `x = ξ₂ / (ξ₁ + ξ₃), y = -2 / (ξ₁ + ξ₃)`
vs `ξ₃ - ξ₁` (`inversion_formula_erratum_counterexample`); `J⁻¹({J(i)}) = {i}` vs `H⁻¹({-2}) = ℍ`
(`preimage_upperHalfPlaneMomentMap_I_ne_casimir_preimage`).
-/

public section
noncomputable section
namespace Papers.arxiv_2609_30976
open Bundle Complex Filter Function Matrix Module Set TauCeti Topology UpperHalfPlane
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator MatrixGroups Topology
open scoped UpperHalfPlane
attribute [local instance] Matrix.linftyOpTopologicalSpace
local notation "sl2R" => LieAlgebra.SpecialLinear.sl (Fin 2) ℝ

/-! ### 1. Coadjoint `SL(2, ℝ)` action, quadratic Casimir `H = -2`, and vanishing brackets -/

@[simp] theorem sl2Adjoint_one (A : sl2R) : sl2Adjoint 1 A = A := by ext i j; simp [coe_sl2Adjoint]
theorem sl2Adjoint_mul (g h : SL(2, ℝ)) (A : sl2R) :
    sl2Adjoint (g * h) A = sl2Adjoint g (sl2Adjoint h A) := by
  have hinv : ((g * h)⁻¹ : SL(2, ℝ)).1 = h⁻¹.1 * g⁻¹.1 := by
    rw [_root_.mul_inv_rev, SpecialLinearGroup.coe_mul]
  ext i j; simp only [coe_sl2Adjoint, hinv, SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
/-- Coadjoint action `Ad*_g : Dual ℝ sl(2, ℝ) → Dual ℝ sl(2, ℝ)` given by `ξ ↦ ξ ∘ Ad_{g⁻¹}`. -/
def sl2Coadjoint (g : SL(2, ℝ)) (ξ : Dual ℝ sl2R) : Dual ℝ sl2R where
  toFun A := ξ (sl2Adjoint g⁻¹ A)
  map_add' A B := by
    rw [show sl2Adjoint g⁻¹ (A + B) = sl2Adjoint g⁻¹ A + sl2Adjoint g⁻¹ B by
      ext i j; simp [coe_sl2Adjoint, Matrix.mul_add, Matrix.add_mul], map_add]
  map_smul' c A := by
    rw [show sl2Adjoint g⁻¹ (c • A) = c • sl2Adjoint g⁻¹ A by ext i j; simp [coe_sl2Adjoint],
      map_smul]; rfl
@[simp] theorem sl2Coadjoint_apply (g : SL(2, ℝ)) (ξ : Dual ℝ sl2R) (A : sl2R) :
    sl2Coadjoint g ξ A = ξ (sl2Adjoint g⁻¹ A) := (rfl)
@[simp] theorem sl2Coadjoint_one (ξ : Dual ℝ sl2R) : sl2Coadjoint 1 ξ = ξ := by ext A; simp
theorem sl2Coadjoint_mul (g h : SL(2, ℝ)) (ξ : Dual ℝ sl2R) :
    sl2Coadjoint (g * h) ξ = sl2Coadjoint g (sl2Coadjoint h ξ) := by
  ext A; simp [_root_.mul_inv_rev, sl2Adjoint_mul]
@[simp] theorem sl2MatrixDualEquiv_sl2Coadjoint (g : SL(2, ℝ)) (ξ : Dual ℝ sl2R) :
    sl2MatrixDualEquiv (sl2Coadjoint g ξ) = sl2Adjoint g (sl2MatrixDualEquiv ξ) := by
  apply sl2MatrixDualEquiv.symm.injective; ext A
  rw [sl2MatrixDualEquiv.symm_apply_apply, sl2Coadjoint_apply, sl2MatrixDualEquiv_symm_apply,
    ← slTracePairing_sl2MatrixDualEquiv (sl2Adjoint g⁻¹ A) ξ, slTracePairing_def,
    slTracePairing_def]; congr 1; simp only [coe_sl2Adjoint, inv_inv]
  rw [Matrix.mul_assoc (g⁻¹.1 * A.1) g.1 (sl2MatrixDualEquiv ξ).1,
    Matrix.trace_mul_comm (g⁻¹.1 * A.1) (g.1 * (sl2MatrixDualEquiv ξ).1)]
  simp only [Matrix.mul_assoc]
@[simp] theorem upperHalfPlaneMomentMap_smul (g : SL(2, ℝ)) (z : ℍ) :
    upperHalfPlaneMomentMap (g • z) = sl2Coadjoint g (upperHalfPlaneMomentMap z) := by
  ext A; exact upperHalfPlaneMomentMap_smul_apply g z A
/-- Coadjoint orbit `{Ad*_g ξ | g ∈ SL(2, ℝ)}` of `ξ` in `Dual ℝ sl(2, ℝ)`. -/
def sl2CoadjointOrbit (ξ : Dual ℝ sl2R) : Set (Dual ℝ sl2R) :=
  Set.range fun g : SL(2, ℝ) ↦ sl2Coadjoint g ξ
theorem sl2CoadjointOrbit_def (ξ : Dual ℝ sl2R) :
    sl2CoadjointOrbit ξ = Set.range fun g : SL(2, ℝ) ↦ sl2Coadjoint g ξ := (rfl)
@[simp] theorem mem_sl2CoadjointOrbit_iff {ξ η : Dual ℝ sl2R} :
    η ∈ sl2CoadjointOrbit ξ ↔ ∃ g : SL(2, ℝ), sl2Coadjoint g ξ = η := Iff.rfl
theorem mem_sl2CoadjointOrbit_self (ξ : Dual ℝ sl2R) : ξ ∈ sl2CoadjointOrbit ξ :=
  ⟨1, sl2Coadjoint_one ξ⟩

/-- Quadratic Casimir function `(1 / 2) (ξ₂² + ξ₃² - ξ₁²)` on `Dual ℝ sl(2, ℝ)`. -/
def sl2DualCasimir (ξ : Dual ℝ sl2R) : ℝ :=
  (1 / 2 : ℝ) * (ξ (sl2BasisVec 1) ^ 2 + ξ (sl2BasisVec 2) ^ 2 - ξ (sl2BasisVec 0) ^ 2)
theorem sl2DualCasimir_def (ξ : Dual ℝ sl2R) : sl2DualCasimir ξ =
    (1 / 2 : ℝ) * (ξ (sl2BasisVec 1) ^ 2 + ξ (sl2BasisVec 2) ^ 2 - ξ (sl2BasisVec 0) ^ 2) := (rfl)
theorem sl2DualCasimir_eq_half_slTracePairing (ξ : Dual ℝ sl2R) : sl2DualCasimir ξ =
    (1 / 2 : ℝ) * slTracePairing (sl2MatrixDualEquiv ξ) (sl2MatrixDualEquiv ξ) := by
  rw [sl2DualCasimir_def, sl2MatrixDualEquiv_apply, Fin.sum_univ_three, slTracePairing_def]
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]; ring
@[simp] theorem sl2DualCasimir_sl2Coadjoint (g : SL(2, ℝ)) (ξ : Dual ℝ sl2R) :
    sl2DualCasimir (sl2Coadjoint g ξ) = sl2DualCasimir ξ := by
  rw [sl2DualCasimir_eq_half_slTracePairing, sl2DualCasimir_eq_half_slTracePairing,
    sl2MatrixDualEquiv_sl2Coadjoint, slTracePairing_def, slTracePairing_def]; congr 2
  set M : Matrix (Fin 2) (Fin 2) ℝ := (sl2MatrixDualEquiv ξ).1
  have hgi : g⁻¹.1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
  have h1 : (sl2Adjoint g (sl2MatrixDualEquiv ξ)).1 * (sl2Adjoint g (sl2MatrixDualEquiv ξ)).1 =
      g.1 * (M * M) * g⁻¹.1 := by
    simp only [coe_sl2Adjoint, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc g⁻¹.1 g.1 (M * g⁻¹.1), hgi, one_mul]
  rw [h1, Matrix.trace_mul_comm (g.1 * (M * M)) g⁻¹.1, ← Matrix.mul_assoc g⁻¹.1 g.1 (M * M), hgi,
    one_mul]

/-- Quadratic Casimir Hamiltonian `H(z) = (1 / 2) (J₂(z)² + J₃(z)² - J₁(z)²)` on `ℍ`. -/
def poincareCasimirHamiltonian (z : ℍ) : ℝ :=
  (1 / 2 : ℝ) * (momentCoord₂ z ^ 2 + momentCoord₃ z ^ 2 - momentCoord₁ z ^ 2)
theorem poincareCasimirHamiltonian_def (z : ℍ) : poincareCasimirHamiltonian z =
    (1 / 2 : ℝ) * (momentCoord₂ z ^ 2 + momentCoord₃ z ^ 2 - momentCoord₁ z ^ 2) := (rfl)
theorem poincareCasimirHamiltonian_eq_sl2DualCasimir (z : ℍ) :
    poincareCasimirHamiltonian z = sl2DualCasimir (upperHalfPlaneMomentMap z) := by
  simp [poincareCasimirHamiltonian_def, sl2DualCasimir_def]
@[simp] theorem poincareCasimirHamiltonian_eq_neg_two (z : ℍ) :
    poincareCasimirHamiltonian z = -2 := by
  have h := momentCoord₁_sq_sub_sq z; rw [poincareCasimirHamiltonian_def]; linarith
theorem poincareCasimirHamiltonian_complex (z : ℍ) : (poincareCasimirHamiltonian z : ℂ) =
    (1 / 2 : ℂ) * (-4 / ((z : ℂ) - starRingEnd ℂ (z : ℂ)) ^ 2) *
      (((z : ℂ) + starRingEnd ℂ (z : ℂ)) ^ 2 + (1 - (z : ℂ) * starRingEnd ℂ (z : ℂ)) ^ 2 -
        (1 + (z : ℂ) * starRingEnd ℂ (z : ℂ)) ^ 2) := by
  have hsub : (z : ℂ) - starRingEnd ℂ (z : ℂ) = 2 * Complex.I * (z.im : ℂ) :=
    Complex.ext (by simp) (by simp; ring)
  have hadd : (z : ℂ) + starRingEnd ℂ (z : ℂ) = 2 * (z.re : ℂ) :=
    Complex.ext (by simp; ring) (by simp)
  have hmul : (z : ℂ) * starRingEnd ℂ (z : ℂ) = ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) :=
    Complex.ext (by simp [sq]) (by simp [sq]; ring)
  rw [poincareCasimirHamiltonian_eq_neg_two, hsub, hadd, hmul]; push_cast
  field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr z.im_ne_zero]
  ring_nf; simp [Complex.I_sq]
@[simp] theorem hamiltonianVectorField_poincareCasimirHamiltonian :
    poincareSymplecticForm.hamiltonianVectorField poincareCasimirHamiltonian = 0 :=
  (congrArg poincareSymplecticForm.hamiltonianVectorField
    (funext poincareCasimirHamiltonian_eq_neg_two)).trans
    (poincareSymplecticForm.hamiltonianVectorField_const (-2))
@[simp] theorem poissonBracket_poincareCasimirHamiltonian_right (f : ℍ → ℝ) (z : ℍ) :
    poincareSymplecticForm.poissonBracket f poincareCasimirHamiltonian z = 0 :=
  (congrFun (congrArg (poincareSymplecticForm.poissonBracket f)
    (funext poincareCasimirHamiltonian_eq_neg_two)) z).trans
    (poincareSymplecticForm.poissonBracket_const_right f (-2) z)
@[simp] theorem poissonBracket_poincareCasimirHamiltonian_left (f : ℍ → ℝ) (z : ℍ) :
    poincareSymplecticForm.poissonBracket poincareCasimirHamiltonian f z = 0 :=
  (congrFun (congrArg (poincareSymplecticForm.poissonBracket · f)
    (funext poincareCasimirHamiltonian_eq_neg_two)) z).trans
    (poincareSymplecticForm.poissonBracket_const_left (-2) f z)

/-- Complex coordinate Poisson bracket `{z, g} = {Re z, g} + i {Im z, g}` on `(ℍ, ω_ℍ)`. -/
def poincareComplexCoordBracket (g : ℍ → ℝ) (z : ℍ) : ℂ :=
  (poincareSymplecticForm.poissonBracket (fun w : ℍ ↦ w.re) g z : ℂ) +
    Complex.I * (poincareSymplecticForm.poissonBracket (fun w : ℍ ↦ w.im) g z : ℂ)
theorem poincareComplexCoordBracket_def (g : ℍ → ℝ) (z : ℍ) : poincareComplexCoordBracket g z =
    (poincareSymplecticForm.poissonBracket (fun w : ℍ ↦ w.re) g z : ℂ) +
      Complex.I * (poincareSymplecticForm.poissonBracket (fun w : ℍ ↦ w.im) g z : ℂ) := (rfl)
theorem poincareComplexCoordBracket_eq_hamiltonianVectorField (g : ℍ → ℝ) (z : ℍ) :
    poincareComplexCoordBracket g z = poincareSymplecticForm.hamiltonianVectorField g z := by
  let X : ℂ := poincareSymplecticForm.hamiltonianVectorField g z
  rw [poincareComplexCoordBracket_def,
    isNondegenerate_poincareSymplecticForm.poissonBracket_eq_mvfderiv,
    isNondegenerate_poincareSymplecticForm.poissonBracket_eq_mvfderiv,
    show (fun w : ℍ ↦ w.re) = fun w : ℍ ↦ Complex.reCLM (w : ℂ) from
      funext fun w ↦ (UpperHalfPlane.coe_re w).symm,
    show (fun w : ℍ ↦ w.im) = fun w : ℍ ↦ Complex.imCLM (w : ℂ) from
      funext fun w ↦ (UpperHalfPlane.coe_im w).symm,
    mvfderiv_comp_coe z Complex.reCLM.hasFDerivAt, mvfderiv_comp_coe z Complex.imCLM.hasFDerivAt]
  change (Complex.reCLM X : ℂ) + Complex.I * (Complex.imCLM X : ℂ) = X
  simp only [Complex.reCLM_apply, Complex.imCLM_apply]; exact Complex.ext (by simp) (by simp)
theorem poincareComplexCoordBracket_eq_wirtingerDbarz {g : ℍ → ℝ} {z : ℍ}
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ) g z) : poincareComplexCoordBracket g z =
      (((z : ℂ) - starRingEnd ℂ (z : ℂ)) ^ 2 / (-2 * Complex.I)) *
        wirtingerDbarz (fun w : ℂ ↦ (g (UpperHalfPlane.ofComplex w) : ℂ)) (z : ℂ) := by
  rw [poincareComplexCoordBracket_eq_hamiltonianVectorField]
  let X : ℂ := poincareSymplecticForm.hamiltonianVectorField g z
  let L : ℂ →L[ℝ] ℝ := mvfderiv 𝓘(ℝ, ℂ) g z
  have heval (v : ℂ) : (X.re * v.im - X.im * v.re) / z.im ^ 2 = L v :=
    (poincareSymplecticForm_eval₂ z X v).symm.trans
      (isNondegenerate_poincareSymplecticForm.eval₂_hamiltonianVectorField g z v)
  have h1 := heval 1; have hI := heval Complex.I
  have hsq : z.im ^ 2 ≠ 0 := pow_ne_zero 2 z.im_ne_zero
  have hXim : X.im = -z.im ^ 2 * L 1 := by
    simp only [Complex.one_re, Complex.one_im, mul_zero, mul_one, zero_sub] at h1
    field_simp [hsq] at h1; linarith
  have hXre : X.re = z.im ^ 2 * L Complex.I := by
    simp only [Complex.I_re, Complex.I_im, mul_one, mul_zero, sub_zero] at hI
    field_simp [hsq] at hI; linarith
  have hdiff : DifferentiableAt ℝ (g ∘ UpperHalfPlane.ofComplex) (z : ℂ) :=
    (((UpperHalfPlane.ofComplex_apply z ▸ hg).hasMFDerivAt).comp (z : ℂ)
      ((contMDiffAt_ofComplex_real (n := ∞) z.im_pos).mdifferentiableAt (by simp)).hasMFDerivAt
      ).hasFDerivAt.differentiableAt
  have hL : L = fderiv ℝ (g ∘ UpperHalfPlane.ofComplex) (z : ℂ) :=
    (congrArg (fun k ↦ mvfderiv 𝓘(ℝ, ℂ) k z) (funext fun w ↦ by
      simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply])).trans
      (mvfderiv_comp_coe z hdiff.hasFDerivAt)
  have hFG : fderiv ℝ (fun w : ℂ ↦ (g (UpperHalfPlane.ofComplex w) : ℂ)) (z : ℂ) =
      Complex.ofRealCLM.comp L :=
    hL ▸ (Complex.ofRealCLM.hasFDerivAt.comp (z : ℂ) hdiff.hasFDerivAt).fderiv
  have hsub : (z : ℂ) - starRingEnd ℂ (z : ℂ) = 2 * Complex.I * (z.im : ℂ) :=
    Complex.ext (by simp) (by simp; ring)
  rw [wirtingerDbarz_def, hFG, hsub]
  dsimp only [ContinuousLinearMap.coe_comp, Function.comp_apply, Complex.ofRealCLM_apply]
  change X = _
  rw [← Complex.re_add_im X, hXre, hXim]
  push_cast; field_simp [Complex.I_ne_zero]; ring_nf; simp [Complex.I_sq]
@[simp] theorem poincareComplexCoordBracket_poincareCasimirHamiltonian (z : ℍ) :
    poincareComplexCoordBracket poincareCasimirHamiltonian z = 0 := by
  rw [poincareComplexCoordBracket_eq_hamiltonianVectorField,
    hamiltonianVectorField_poincareCasimirHamiltonian]; rfl

/-! ### 2. Lie–Poisson commutation relations, Wirtinger brackets, and algebra closure -/

@[simp] theorem poincareComplexCoordBracket_momentCoord₁ (z : ℍ) :
    poincareComplexCoordBracket momentCoord₁ z = 1 + (z : ℂ) ^ 2 := by
  rw [poincareComplexCoordBracket_eq_hamiltonianVectorField, hamiltonianVectorField_momentCoord₁,
    sl2FundamentalField_basis_zero]; rfl
@[simp] theorem poincareComplexCoordBracket_momentCoord₂ (z : ℍ) :
    poincareComplexCoordBracket momentCoord₂ z = 2 * (z : ℂ) := by
  rw [poincareComplexCoordBracket_eq_hamiltonianVectorField, hamiltonianVectorField_momentCoord₂,
    sl2FundamentalField_basis_one]
@[simp] theorem poincareComplexCoordBracket_momentCoord₃ (z : ℍ) :
    poincareComplexCoordBracket momentCoord₃ z = 1 - (z : ℂ) ^ 2 := by
  rw [poincareComplexCoordBracket_eq_hamiltonianVectorField, hamiltonianVectorField_momentCoord₃,
    sl2FundamentalField_basis_two]; rfl
@[simp] theorem poissonBracket_momentCoord₁_momentCoord₂ (z : ℍ) :
    poincareSymplecticForm.poissonBracket momentCoord₁ momentCoord₂ z = -2 * momentCoord₃ z := by
  have h := poissonBracket_upperHalfPlaneMomentMap (sl2BasisVec 0) (sl2BasisVec 1) z
  rwa [funext upperHalfPlaneMomentMap_basis_zero, funext upperHalfPlaneMomentMap_basis_one,
    sl2_bracket_zero_one, map_smul, upperHalfPlaneMomentMap_basis_two, smul_eq_mul] at h
@[simp] theorem poissonBracket_momentCoord₂_momentCoord₃ (z : ℍ) :
    poincareSymplecticForm.poissonBracket momentCoord₂ momentCoord₃ z = 2 * momentCoord₁ z := by
  have h := poissonBracket_upperHalfPlaneMomentMap (sl2BasisVec 1) (sl2BasisVec 2) z
  rwa [funext upperHalfPlaneMomentMap_basis_one, funext upperHalfPlaneMomentMap_basis_two,
    sl2_bracket_one_two, map_smul, upperHalfPlaneMomentMap_basis_zero, smul_eq_mul] at h
@[simp] theorem poissonBracket_momentCoord₃_momentCoord₁ (z : ℍ) :
    poincareSymplecticForm.poissonBracket momentCoord₃ momentCoord₁ z = -2 * momentCoord₂ z := by
  have h := poissonBracket_upperHalfPlaneMomentMap (sl2BasisVec 2) (sl2BasisVec 0) z
  rwa [funext upperHalfPlaneMomentMap_basis_two, funext upperHalfPlaneMomentMap_basis_zero,
    sl2_bracket_two_zero, map_smul, upperHalfPlaneMomentMap_basis_one, smul_eq_mul] at h
@[simp] theorem poissonBracket_momentCoord₂_momentCoord₁ (z : ℍ) :
    poincareSymplecticForm.poissonBracket momentCoord₂ momentCoord₁ z = 2 * momentCoord₃ z := by
  rw [← poincareSymplecticForm.neg_poissonBracket momentCoord₂ momentCoord₁ z,
    poissonBracket_momentCoord₁_momentCoord₂]; ring
@[simp] theorem poissonBracket_momentCoord₃_momentCoord₂ (z : ℍ) :
    poincareSymplecticForm.poissonBracket momentCoord₃ momentCoord₂ z = -2 * momentCoord₁ z := by
  rw [← poincareSymplecticForm.neg_poissonBracket momentCoord₃ momentCoord₂ z,
    poissonBracket_momentCoord₂_momentCoord₃]; ring
@[simp] theorem poissonBracket_momentCoord₁_momentCoord₃ (z : ℍ) :
    poincareSymplecticForm.poissonBracket momentCoord₁ momentCoord₃ z = 2 * momentCoord₂ z := by
  rw [← poincareSymplecticForm.neg_poissonBracket momentCoord₁ momentCoord₃ z,
    poissonBracket_momentCoord₃_momentCoord₁]; ring
theorem poissonBracket_momentCoord₁_momentCoord₂_ne_two_mul :
    let z : ℍ := ⟨Complex.I * 2, by norm_num⟩
    poincareSymplecticForm.poissonBracket momentCoord₁ momentCoord₂ z ≠ 2 * momentCoord₃ z := by
  dsimp only; rw [poissonBracket_momentCoord₁_momentCoord₂]; simp [momentCoord₃_apply]; norm_num

/-- Affine linear span of `{1, J₁, J₂, J₃}` inside `ℍ → ℝ`. -/
def momentFirstIntegralSpan : Submodule ℝ (ℍ → ℝ) :=
  Submodule.span ℝ ({1, momentCoord₁, momentCoord₂, momentCoord₃} : Set (ℍ → ℝ))
theorem momentFirstIntegralSpan_def : momentFirstIntegralSpan =
    Submodule.span ℝ ({1, momentCoord₁, momentCoord₂, momentCoord₃} : Set (ℍ → ℝ)) := (rfl)
theorem mem_momentFirstIntegralSpan_iff {f : ℍ → ℝ} : f ∈ momentFirstIntegralSpan ↔
    ∃ (c : ℝ) (A : sl2R), f = fun z ↦ c + upperHalfPlaneMomentMap z A := by
  let S : Submodule ℝ (ℍ → ℝ) :=
    { carrier := {g | ∃ (c : ℝ) (A : sl2R), g = fun z ↦ c + upperHalfPlaneMomentMap z A}
      zero_mem' := ⟨0, 0, funext fun _ ↦ by simp⟩
      add_mem' := fun ⟨c₁, A₁, h₁⟩ ⟨c₂, A₂, h₂⟩ ↦
        ⟨c₁ + c₂, A₁ + A₂, funext fun z ↦ by simp [h₁, h₂, map_add]; ring⟩
      smul_mem' := fun r _ ⟨c, A, h⟩ ↦
        ⟨r * c, r • A, funext fun z ↦ by simp [h, map_smul, smul_eq_mul]; ring⟩ }
  refine ⟨fun hf ↦ (Submodule.span_le (p := S)).mpr ?_ hf, fun ⟨c, A, hf⟩ ↦ ?_⟩
  · rintro g (rfl | rfl | rfl | rfl)
    exacts [⟨1, 0, funext fun _ ↦ by simp⟩, ⟨0, sl2BasisVec 0, funext fun _ ↦ by simp⟩,
      ⟨0, sl2BasisVec 1, funext fun _ ↦ by simp⟩, ⟨0, sl2BasisVec 2, funext fun _ ↦ by simp⟩]
  · rw [hf, show (fun z : ℍ ↦ c + upperHalfPlaneMomentMap z A) = c • (1 : ℍ → ℝ) +
        slTracePairing A (sl2DualBasisVec 0) • momentCoord₁ +
        slTracePairing A (sl2DualBasisVec 1) • momentCoord₂ +
        slTracePairing A (sl2DualBasisVec 2) • momentCoord₃ by
      ext z; simp [upperHalfPlaneMomentMap_apply]; ring]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
      exact momentFirstIntegralSpan.smul_mem _ (Submodule.subset_span (by simp))
theorem poissonBracket_mem_momentFirstIntegralSpan {f g : ℍ → ℝ}
    (hf : f ∈ momentFirstIntegralSpan) (hg : g ∈ momentFirstIntegralSpan) :
    poincareSymplecticForm.poissonBracket f g ∈ momentFirstIntegralSpan := by
  obtain ⟨c₁, A, rfl⟩ := mem_momentFirstIntegralSpan_iff.mp hf
  obtain ⟨c₂, B, rfl⟩ := mem_momentFirstIntegralSpan_iff.mp hg
  refine mem_momentFirstIntegralSpan_iff.mpr ⟨0, ⁅A, B⁆, funext fun z ↦ ?_⟩
  have hdA := (contMDiff_upperHalfPlaneMomentMap A).mdifferentiable (by simp) z
  have hdB := (contMDiff_upperHalfPlaneMomentMap B).mdifferentiable (by simp) z
  change poincareSymplecticForm.poissonBracket
    ((fun _ : ℍ ↦ c₁) + fun w ↦ upperHalfPlaneMomentMap w A)
    ((fun _ : ℍ ↦ c₂) + fun w ↦ upperHalfPlaneMomentMap w B) z =
      0 + upperHalfPlaneMomentMap z ⁅A, B⁆
  rw [poincareSymplecticForm.poissonBracket_add_left mdifferentiableAt_const hdA,
    poincareSymplecticForm.poissonBracket_const_left,
    poincareSymplecticForm.poissonBracket_add_right mdifferentiableAt_const hdB,
    poincareSymplecticForm.poissonBracket_const_right, poissonBracket_upperHalfPlaneMomentMap]
  ring

/-- Coordinate vector `(J₁(z), J₂(z), J₃(z)) : Fin 3 → ℝ` of `upperHalfPlaneMomentMap`. -/
def momentCoordVec (z : ℍ) : Fin 3 → ℝ := sl2DualCoordEquiv (upperHalfPlaneMomentMap z)
@[simp] theorem momentCoordVec_apply (z : ℍ) (i : Fin 3) :
    momentCoordVec z i = upperHalfPlaneMomentMap z (sl2BasisVec i) :=
  sl2DualCoordEquiv_apply (upperHalfPlaneMomentMap z) i
theorem contMDiff_momentCoordVec : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 3 → ℝ) ∞ momentCoordVec := by
  rw [contMDiff_pi_module_iff]; intro i
  have hfun (j : Fin 3) : (fun z : ℍ ↦ momentCoordVec z j) =
      fun z ↦ upperHalfPlaneMomentMap z (sl2BasisVec j) :=
    funext fun z ↦ momentCoordVec_apply z j
  rw [hfun]
  fin_cases i
  · exact (funext upperHalfPlaneMomentMap_basis_zero).symm ▸ contMDiff_momentCoord₁
  · exact (funext upperHalfPlaneMomentMap_basis_one).symm ▸ contMDiff_momentCoord₂
  · exact (funext upperHalfPlaneMomentMap_basis_two).symm ▸ contMDiff_momentCoord₃
/-- Algebra of smooth observables `F(J₁, J₂, J₃)` of the moment map `J` on `ℍ`. -/
def momentSmoothSubalgebra : Subalgebra ℝ (ℍ → ℝ) where
  carrier := {f : ℍ → ℝ | ∃ F : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ F ∧ f = F ∘ momentCoordVec}
  mul_mem' := fun ⟨F, hF, hf⟩ ⟨G, hG, hg⟩ ↦ ⟨F * G, hF.mul hG, hf ▸ hg ▸ rfl⟩
  one_mem' := ⟨fun _ ↦ 1, contDiff_const, rfl⟩
  add_mem' := fun ⟨F, hF, hf⟩ ⟨G, hG, hg⟩ ↦ ⟨F + G, hF.add hG, hf ▸ hg ▸ rfl⟩
  zero_mem' := ⟨fun _ ↦ 0, contDiff_const, rfl⟩
  algebraMap_mem' c := ⟨fun _ ↦ c, contDiff_const, rfl⟩
@[simp] theorem mem_momentSmoothSubalgebra_iff {f : ℍ → ℝ} : f ∈ momentSmoothSubalgebra ↔
    ∃ F : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ F ∧ f = F ∘ momentCoordVec := Iff.rfl
theorem momentCoord_mem_momentSmoothSubalgebra (i : Fin 3) :
    (fun z : ℍ ↦ momentCoordVec z i) ∈ momentSmoothSubalgebra :=
  ⟨fun x ↦ x i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff, rfl⟩
theorem adjoin_momentCoord_le_momentSmoothSubalgebra :
    Algebra.adjoin ℝ ({momentCoord₁, momentCoord₂, momentCoord₃} : Set (ℍ → ℝ)) ≤
      momentSmoothSubalgebra := by
  refine Algebra.adjoin_le fun g hg ↦ ?_
  rcases hg with rfl | rfl | rfl
  · exact (show (fun z ↦ momentCoordVec z 0) = momentCoord₁ by ext z; simp) ▸
      momentCoord_mem_momentSmoothSubalgebra 0
  · exact (show (fun z ↦ momentCoordVec z 1) = momentCoord₂ by ext z; simp) ▸
      momentCoord_mem_momentSmoothSubalgebra 1
  · exact (show (fun z ↦ momentCoordVec z 2) = momentCoord₃ by ext z; simp) ▸
      momentCoord_mem_momentSmoothSubalgebra 2
private theorem mvfderiv_comp_momentCoordVec {F : (Fin 3 → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (z : ℍ) (v : TangentSpace 𝓘(ℝ, ℂ) z) : mvfderiv 𝓘(ℝ, ℂ) (F ∘ momentCoordVec) z v =
      ∑ i : Fin 3, fderiv ℝ F (momentCoordVec z) (Pi.single i 1) *
        mvfderiv 𝓘(ℝ, ℂ) (fun w : ℍ ↦ momentCoordVec w i) z v := by
  let DF : (Fin 3 → ℝ) →L[ℝ] ℝ := fderiv ℝ F (momentCoordVec z)
  have h1 : HasMFDerivAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) F (momentCoordVec z) DF :=
    (hF.differentiable (by simp) (momentCoordVec z)).hasFDerivAt.hasMFDerivAt
  have h2 := (contMDiff_momentCoordVec.mdifferentiable (by simp) z).hasMFDerivAt
  rw [mvfderiv_apply_eq_mfderiv_apply, (h1.comp z h2).mfderiv]
  set w : Fin 3 → ℝ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 3 → ℝ) momentCoordVec z v
  have hw_eq : w = ∑ i : Fin 3, w i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hw_i (i : Fin 3) : w i = mvfderiv 𝓘(ℝ, ℂ) (fun u : ℍ ↦ momentCoordVec u i) z v := by
    have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ)
      i).hasFDerivAt.hasMFDerivAt (x := momentCoordVec z)
    have hcomp := congrArg (fun L : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ ↦ L v) (hproj.comp z h2).mfderiv
    exact (hcomp.trans rfl).symm.trans (mvfderiv_apply_eq_mfderiv_apply ..).symm
  change DF w = _; rw [hw_eq, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, hw_i i, mul_comm]
theorem poissonBracket_mem_momentSmoothSubalgebra {f g : ℍ → ℝ}
    (hf : f ∈ momentSmoothSubalgebra) (hg : g ∈ momentSmoothSubalgebra) :
    poincareSymplecticForm.poissonBracket f g ∈ momentSmoothSubalgebra := by
  rcases hf with ⟨F, hF, rfl⟩; rcases hg with ⟨G, hG, rfl⟩
  let dF (i : Fin 3) (x : Fin 3 → ℝ) : ℝ := fderiv ℝ F x (Pi.single i 1)
  let dG (i : Fin 3) (x : Fin 3 → ℝ) : ℝ := fderiv ℝ G x (Pi.single i 1)
  have hdF (i : Fin 3) : ContDiff ℝ ∞ (dF i) :=
    hF.fderiv_right (m := ∞) (by simp) |>.clm_apply contDiff_const
  have hdG (i : Fin 3) : ContDiff ℝ ∞ (dG i) :=
    hG.fderiv_right (m := ∞) (by simp) |>.clm_apply contDiff_const
  have hpr (i : Fin 3) : ContDiff ℝ ∞ (fun x : Fin 3 → ℝ ↦ x i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff
  refine ⟨fun x ↦ -2 * x 2 * (dF 0 x * dG 1 x - dF 1 x * dG 0 x) +
      2 * x 0 * (dF 1 x * dG 2 x - dF 2 x * dG 1 x) +
      -2 * x 1 * (dF 2 x * dG 0 x - dF 0 x * dG 2 x), ?_, funext fun z ↦ ?_⟩
  · exact ((((contDiff_const.mul (hpr 2)).mul (((hdF 0).mul (hdG 1)).sub ((hdF 1).mul (hdG 0)))).add
      ((contDiff_const.mul (hpr 0)).mul (((hdF 1).mul (hdG 2)).sub ((hdF 2).mul (hdG 1))))).add
      ((contDiff_const.mul (hpr 1)).mul (((hdF 2).mul (hdG 0)).sub ((hdF 0).mul (hdG 2)))))
  · have hisH : poincareSymplecticForm.IsHamiltonianVectorField (G ∘ momentCoordVec)
        (fun y ↦ ∑ j : Fin 3, dG j (momentCoordVec y) •
          poincareSymplecticForm.hamiltonianVectorField (fun w ↦ momentCoordVec w j) y) := by
      rw [TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff]; intro y v
      rw [mvfderiv_comp_momentCoordVec hG y v]
      simp only [Fin.sum_univ_three, SmoothBundleForm.eval₂_add_left,
        SmoothBundleForm.eval₂_smul_left, smul_eq_mul,
        isNondegenerate_poincareSymplecticForm.eval₂_hamiltonianVectorField, dG]
    have hXG := congrFun
      (isNondegenerate_poincareSymplecticForm.isHamiltonianVectorField_iff_eq.mp hisH).symm z
    rw [isNondegenerate_poincareSymplecticForm.poissonBracket_eq_mvfderiv, hXG,
      mvfderiv_comp_momentCoordVec hF z]
    simp only [Fin.sum_univ_three, map_add, map_smul, smul_eq_mul,
      ← isNondegenerate_poincareSymplecticForm.poissonBracket_eq_mvfderiv, momentCoordVec_apply,
      upperHalfPlaneMomentMap_basis_zero, upperHalfPlaneMomentMap_basis_one,
      upperHalfPlaneMomentMap_basis_two, poincareSymplecticForm.poissonBracket_self,
      poissonBracket_momentCoord₁_momentCoord₂, poissonBracket_momentCoord₂_momentCoord₁,
      poissonBracket_momentCoord₂_momentCoord₃, poissonBracket_momentCoord₃_momentCoord₂,
      poissonBracket_momentCoord₃_momentCoord₁, poissonBracket_momentCoord₁_momentCoord₃,
      Function.comp_apply, dF]
    ring

/-! ### 3. Lower hyperboloid sheet, explicit fiber inversion, and coadjoint orbit bijection -/

/-- Lower sheet `{ξ ∈ sl(2, ℝ)* | H(ξ) = -2 ∧ ξ(α₁) < 0}` of the two-sheeted hyperboloid. -/
def lowerHyperboloidSheet : Set (Dual ℝ sl2R) :=
  {ξ | sl2DualCasimir ξ = -2 ∧ ξ (sl2BasisVec 0) < 0}
theorem lowerHyperboloidSheet_def :
    lowerHyperboloidSheet = {ξ | sl2DualCasimir ξ = -2 ∧ ξ (sl2BasisVec 0) < 0} := (rfl)
@[simp] theorem mem_lowerHyperboloidSheet_iff {ξ : Dual ℝ sl2R} :
    ξ ∈ lowerHyperboloidSheet ↔ sl2DualCasimir ξ = -2 ∧ ξ (sl2BasisVec 0) < 0 := Iff.rfl
theorem coord_zero_sq_sub_sq_of_mem_lowerHyperboloidSheet {ξ : Dual ℝ sl2R}
    (hξ : ξ ∈ lowerHyperboloidSheet) :
    ξ (sl2BasisVec 0) ^ 2 - ξ (sl2BasisVec 1) ^ 2 - ξ (sl2BasisVec 2) ^ 2 = 4 := by
  have hcas := hξ.1; rw [sl2DualCasimir_def] at hcas; linarith
theorem add_coord_lt_zero_of_mem_lowerHyperboloidSheet {ξ : Dual ℝ sl2R}
    (hξ : ξ ∈ lowerHyperboloidSheet) : ξ (sl2BasisVec 0) + ξ (sl2BasisVec 2) < 0 := by
  have hsq := coord_zero_sq_sub_sq_of_mem_lowerHyperboloidSheet hξ; have hneg := hξ.2
  have hprod : (ξ (sl2BasisVec 0) + ξ (sl2BasisVec 2)) *
      (ξ (sl2BasisVec 0) - ξ (sl2BasisVec 2)) = 4 + ξ (sl2BasisVec 1) ^ 2 := by linarith
  by_contra hge; push Not at hge
  have hdiff_neg : ξ (sl2BasisVec 0) - ξ (sl2BasisVec 2) < 0 := by linarith
  nlinarith [sq_nonneg (ξ (sl2BasisVec 1))]
theorem upperHalfPlaneMomentMap_mem_lowerHyperboloidSheet (z : ℍ) :
    upperHalfPlaneMomentMap z ∈ lowerHyperboloidSheet :=
  ⟨(poincareCasimirHamiltonian_eq_sl2DualCasimir z).symm.trans
    (poincareCasimirHamiltonian_eq_neg_two z), by simpa using momentCoord₁_lt_zero z⟩

/-- Explicit inverse `lowerHyperboloidSheet → ℍ` with `x = ξ₂ / (ξ₁ + ξ₃)` and
`y = -2 / (ξ₁ + ξ₃) > 0`. -/
def momentSheetInverse (ξ : lowerHyperboloidSheet) : ℍ :=
  ⟨((ξ.1 (sl2BasisVec 1) / (ξ.1 (sl2BasisVec 0) + ξ.1 (sl2BasisVec 2)) : ℝ) : ℂ) +
      Complex.I * ((-2 / (ξ.1 (sl2BasisVec 0) + ξ.1 (sl2BasisVec 2)) : ℝ) : ℂ), by
    have hsum := add_coord_lt_zero_of_mem_lowerHyperboloidSheet ξ.2
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, one_mul, zero_mul, zero_add]
    exact div_pos_of_neg_of_neg (by norm_num) hsum⟩
theorem momentSheetInverse_def (ξ : lowerHyperboloidSheet) : (momentSheetInverse ξ : ℂ) =
    ((ξ.1 (sl2BasisVec 1) / (ξ.1 (sl2BasisVec 0) + ξ.1 (sl2BasisVec 2)) : ℝ) : ℂ) +
      Complex.I * ((-2 / (ξ.1 (sl2BasisVec 0) + ξ.1 (sl2BasisVec 2)) : ℝ) : ℂ) := (rfl)
@[simp] theorem momentSheetInverse_re (ξ : lowerHyperboloidSheet) : (momentSheetInverse ξ).re =
    ξ.1 (sl2BasisVec 1) / (ξ.1 (sl2BasisVec 0) + ξ.1 (sl2BasisVec 2)) := by
  rw [← UpperHalfPlane.coe_re, momentSheetInverse_def]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im]; ring
@[simp] theorem momentSheetInverse_im (ξ : lowerHyperboloidSheet) :
    (momentSheetInverse ξ).im = -2 / (ξ.1 (sl2BasisVec 0) + ξ.1 (sl2BasisVec 2)) := by
  rw [← UpperHalfPlane.coe_im, momentSheetInverse_def]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re]; ring
@[simp] theorem momentSheetInverse_upperHalfPlaneMomentMap (z : ℍ) :
    momentSheetInverse ⟨upperHalfPlaneMomentMap z,
      upperHalfPlaneMomentMap_mem_lowerHyperboloidSheet z⟩ = z := by
  apply UpperHalfPlane.ext; apply Complex.ext
  · simp only [UpperHalfPlane.coe_re, momentSheetInverse_re, upperHalfPlaneMomentMap_basis_zero,
      upperHalfPlaneMomentMap_basis_one, upperHalfPlaneMomentMap_basis_two, momentCoord₁_apply,
      momentCoord₂_apply, momentCoord₃_apply]; field_simp [z.im_ne_zero]; ring
  · simp only [UpperHalfPlane.coe_im, momentSheetInverse_im, upperHalfPlaneMomentMap_basis_zero,
      upperHalfPlaneMomentMap_basis_two, momentCoord₁_apply, momentCoord₃_apply]
    field_simp [z.im_ne_zero]; ring
@[simp] theorem upperHalfPlaneMomentMap_momentSheetInverse (ξ : lowerHyperboloidSheet) :
    upperHalfPlaneMomentMap (momentSheetInverse ξ) = ξ.1 := by
  apply sl2DualCoordEquiv.injective; ext i
  have hsum : ξ.1 (sl2BasisVec 0) + ξ.1 (sl2BasisVec 2) ≠ 0 :=
    (add_coord_lt_zero_of_mem_lowerHyperboloidSheet ξ.2).ne
  have hsq := coord_zero_sq_sub_sq_of_mem_lowerHyperboloidSheet ξ.2
  rw [sl2DualCoordEquiv_apply, sl2DualCoordEquiv_apply]
  fin_cases i
  · change upperHalfPlaneMomentMap (momentSheetInverse ξ) (sl2BasisVec 0) = ξ.1 (sl2BasisVec 0)
    rw [upperHalfPlaneMomentMap_basis_zero, momentCoord₁_apply, momentSheetInverse_re,
      momentSheetInverse_im]
    field_simp [hsum]; linarith
  · change upperHalfPlaneMomentMap (momentSheetInverse ξ) (sl2BasisVec 1) = ξ.1 (sl2BasisVec 1)
    rw [upperHalfPlaneMomentMap_basis_one, momentCoord₂_apply, momentSheetInverse_re,
      momentSheetInverse_im]
    field_simp [hsum]
  · change upperHalfPlaneMomentMap (momentSheetInverse ξ) (sl2BasisVec 2) = ξ.1 (sl2BasisVec 2)
    rw [upperHalfPlaneMomentMap_basis_two, momentCoord₃_apply, momentSheetInverse_re,
      momentSheetInverse_im]
    field_simp [hsum]; linarith

theorem upperHalfPlaneMomentMap_injective : Function.Injective upperHalfPlaneMomentMap :=
  fun z w hzw ↦ by simpa using congrArg momentSheetInverse (Subtype.ext hzw :
    (⟨upperHalfPlaneMomentMap z, upperHalfPlaneMomentMap_mem_lowerHyperboloidSheet z⟩ :
      lowerHyperboloidSheet) =
    ⟨upperHalfPlaneMomentMap w, upperHalfPlaneMomentMap_mem_lowerHyperboloidSheet w⟩)
theorem range_upperHalfPlaneMomentMap_eq_lowerHyperboloidSheet :
    Set.range upperHalfPlaneMomentMap = lowerHyperboloidSheet := by
  ext ξ; refine ⟨fun ⟨z, hz⟩ ↦ hz ▸ upperHalfPlaneMomentMap_mem_lowerHyperboloidSheet z,
    fun hξ ↦ ⟨momentSheetInverse ⟨ξ, hξ⟩, upperHalfPlaneMomentMap_momentSheetInverse _⟩⟩
/-- Bijection `ℍ ≃ lowerHyperboloidSheet` induced by `upperHalfPlaneMomentMap`. -/
def upperHalfPlaneMomentEquiv : ℍ ≃ lowerHyperboloidSheet where
  toFun z := ⟨upperHalfPlaneMomentMap z, upperHalfPlaneMomentMap_mem_lowerHyperboloidSheet z⟩
  invFun := momentSheetInverse
  left_inv := momentSheetInverse_upperHalfPlaneMomentMap
  right_inv ξ := Subtype.ext (upperHalfPlaneMomentMap_momentSheetInverse ξ)
@[simp] theorem coe_upperHalfPlaneMomentEquiv_apply (z : ℍ) :
    (upperHalfPlaneMomentEquiv z : Dual ℝ sl2R) = upperHalfPlaneMomentMap z := (rfl)
@[simp] theorem upperHalfPlaneMomentEquiv_symm_apply (ξ : lowerHyperboloidSheet) :
    upperHalfPlaneMomentEquiv.symm ξ = momentSheetInverse ξ := (rfl)

@[simp] theorem preimage_upperHalfPlaneMomentMap_singleton (z : ℍ) :
    upperHalfPlaneMomentMap ⁻¹' {upperHalfPlaneMomentMap z} = {z} := by
  ext w; simp [upperHalfPlaneMomentMap_injective.eq_iff]
theorem preimage_upperHalfPlaneMomentMap_of_mem {ξ : Dual ℝ sl2R} (hξ : ξ ∈ lowerHyperboloidSheet) :
    upperHalfPlaneMomentMap ⁻¹' {ξ} = {momentSheetInverse ⟨ξ, hξ⟩} := by
  have h : upperHalfPlaneMomentMap (momentSheetInverse ⟨ξ, hξ⟩) = ξ :=
    upperHalfPlaneMomentMap_momentSheetInverse ⟨ξ, hξ⟩
  conv_lhs => rw [← h]
  exact preimage_upperHalfPlaneMomentMap_singleton (momentSheetInverse ⟨ξ, hξ⟩)
theorem preimage_upperHalfPlaneMomentMap_of_not_mem {ξ : Dual ℝ sl2R}
    (hξ : ξ ∉ lowerHyperboloidSheet) : upperHalfPlaneMomentMap ⁻¹' {ξ} = ∅ := by
  ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
  rintro rfl; exact hξ (upperHalfPlaneMomentMap_mem_lowerHyperboloidSheet z)
theorem preimage_upperHalfPlaneMomentMap_eq_ite (ξ : Dual ℝ sl2R)
    [Decidable (ξ ∈ lowerHyperboloidSheet)] :
    upperHalfPlaneMomentMap ⁻¹' {ξ} =
      if hξ : ξ ∈ lowerHyperboloidSheet then {momentSheetInverse ⟨ξ, hξ⟩} else ∅ := by
  split_ifs with hξ
  exacts [preimage_upperHalfPlaneMomentMap_of_mem hξ,
    preimage_upperHalfPlaneMomentMap_of_not_mem hξ]

/-- Upper-triangular `SL(2, ℝ)` element mapping `UpperHalfPlane.I` to `z`. -/
def sl2TransitiveMatrix (z : ℍ) : SL(2, ℝ) :=
  ⟨mat2 (√z.im) (z.re / √z.im) 0 (1 / √z.im), by
    rw [Matrix.det_fin_two]; have hsqrt : √z.im ≠ 0 := (Real.sqrt_pos.mpr z.im_pos).ne'
    simp only [mat2_apply_00, mat2_apply_01, mat2_apply_10, mat2_apply_11, mul_zero, sub_zero]
    field_simp [hsqrt]⟩
@[simp] theorem coe_sl2TransitiveMatrix (z : ℍ) :
    (sl2TransitiveMatrix z : Matrix (Fin 2) (Fin 2) ℝ) =
      mat2 (√z.im) (z.re / √z.im) 0 (1 / √z.im) := (rfl)
@[simp] theorem sl2TransitiveMatrix_smul_I (z : ℍ) :
    sl2TransitiveMatrix z • UpperHalfPlane.I = z := by
  apply UpperHalfPlane.ext
  have hsqrt : (√z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr z.im_pos).ne'
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, coe_sl2TransitiveMatrix, mat2_apply_00,
    mat2_apply_01, mat2_apply_10, mat2_apply_11, UpperHalfPlane.coe_I, Complex.ofReal_zero,
    zero_mul, zero_add]
  have hcalc : ((√z.im : ℂ) * Complex.I + ((z.re / √z.im : ℝ) : ℂ)) / ((1 / √z.im : ℝ) : ℂ) =
      (z.re : ℂ) + ((√z.im ^ 2 : ℝ) : ℂ) * Complex.I := by push_cast; field_simp [hsqrt]; ring
  rw [hcalc, Real.sq_sqrt z.im_pos.le]; exact Complex.ext (by simp) (by simp)
theorem exists_sl2_smul_eq (z w : ℍ) : ∃ g : SL(2, ℝ), g • z = w :=
  ⟨sl2TransitiveMatrix w * (sl2TransitiveMatrix z)⁻¹, by
    have hz : (sl2TransitiveMatrix z)⁻¹ • z = UpperHalfPlane.I := by
      rw [inv_smul_eq_iff, sl2TransitiveMatrix_smul_I]
    rw [mul_smul, hz, sl2TransitiveMatrix_smul_I]⟩
private theorem orbit_sl2_upperHalfPlane (z : ℍ) : MulAction.orbit SL(2, ℝ) z = Set.univ :=
  Set.eq_univ_of_forall fun w ↦ exists_sl2_smul_eq z w
theorem upperHalfPlaneMomentMap_I :
    upperHalfPlaneMomentMap UpperHalfPlane.I = (-2 : ℝ) • sl2Basis.coord 0 := by
  apply sl2DualCoordEquiv.injective; ext i; fin_cases i <;>
    simp [sl2DualCoordEquiv_apply, Basis.coord_apply, momentCoord₁_apply, momentCoord₂_apply,
      momentCoord₃_apply, ← UpperHalfPlane.coe_re, ← UpperHalfPlane.coe_im]; norm_num
theorem sl2Coadjoint_upperHalfPlaneMomentMap_eq_iff (g : SL(2, ℝ)) (z : ℍ) :
    sl2Coadjoint g (upperHalfPlaneMomentMap z) = upperHalfPlaneMomentMap z ↔ g • z = z := by
  rw [← upperHalfPlaneMomentMap_smul, upperHalfPlaneMomentMap_injective.eq_iff]
theorem range_upperHalfPlaneMomentMap_eq_sl2CoadjointOrbit (z₀ : ℍ) :
    Set.range upperHalfPlaneMomentMap = sl2CoadjointOrbit (upperHalfPlaneMomentMap z₀) := by
  ext ξ; simp only [Set.mem_range, mem_sl2CoadjointOrbit_iff]
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ⟨g • z₀, (upperHalfPlaneMomentMap_smul g z₀).trans hg⟩⟩
  obtain ⟨g, rfl⟩ := exists_sl2_smul_eq z₀ z
  exact ⟨g, (upperHalfPlaneMomentMap_smul g z₀).symm.trans hz⟩
theorem range_upperHalfPlaneMomentMap_eq_sl2CoadjointOrbit_I :
    Set.range upperHalfPlaneMomentMap = sl2CoadjointOrbit ((-2 : ℝ) • sl2Basis.coord 0) :=
  upperHalfPlaneMomentMap_I ▸ range_upperHalfPlaneMomentMap_eq_sl2CoadjointOrbit _
theorem lowerHyperboloidSheet_eq_sl2CoadjointOrbit_I :
    lowerHyperboloidSheet = sl2CoadjointOrbit ((-2 : ℝ) • sl2Basis.coord 0) :=
  range_upperHalfPlaneMomentMap_eq_lowerHyperboloidSheet.symm.trans
    range_upperHalfPlaneMomentMap_eq_sl2CoadjointOrbit_I

theorem inversion_formula_erratum_counterexample :
    let z : ℍ := ⟨1 + Complex.I, by norm_num⟩
    let ξ : Dual ℝ sl2R := upperHalfPlaneMomentMap z
    ξ (sl2BasisVec 1) / (ξ (sl2BasisVec 2) - ξ (sl2BasisVec 0)) ≠ z.re ∧
      2 / (ξ (sl2BasisVec 2) - ξ (sl2BasisVec 0)) ≠ z.im := by
  dsimp only; simp [momentCoord₁_apply, momentCoord₂_apply, momentCoord₃_apply]; norm_num
@[simp] theorem preimage_poincareCasimirHamiltonian_neg_two :
    poincareCasimirHamiltonian ⁻¹' {-2} = Set.univ := by ext z; simp
theorem preimage_upperHalfPlaneMomentMap_I_ne_casimir_preimage :
    upperHalfPlaneMomentMap ⁻¹' {upperHalfPlaneMomentMap UpperHalfPlane.I} ≠
      poincareCasimirHamiltonian ⁻¹' {-2} := by
  rw [preimage_upperHalfPlaneMomentMap_singleton, preimage_poincareCasimirHamiltonian_neg_two]
  intro h; have hmem : (⟨Complex.I * 2, by norm_num⟩ : ℍ) ∈ ({UpperHalfPlane.I} : Set ℍ) :=
    h.symm ▸ Set.mem_univ _
  have him := congrArg UpperHalfPlane.im (Set.mem_singleton_iff.mp hmem)
  norm_num [← UpperHalfPlane.coe_im] at him

/-! ### 4. Regular Libermann foliations on `(ℍ, ω_ℍ)` and headline structural theorems -/

private theorem isInvolutiveDistribution_poincare_bot :
    TauCeti.IsInvolutiveDistribution 𝓘(ℝ, ℂ)
      (fun _ : ℍ ↦ (⊥ : Submodule ℝ (TangentSpace 𝓘(ℝ, ℂ) _))) := by
  rw [TauCeti.isInvolutiveDistribution_iff]; intro U hU V W _ _ hVD hWD z hz
  have hV0 : V =ᶠ[𝓝 z] (0 : Π y : ℍ, TangentSpace 𝓘(ℝ, ℂ) y) :=
    Filter.eventually_of_mem (hU.mem_nhds hz) fun y hy ↦ (Submodule.mem_bot ℝ).mp (hVD y hy)
  have hW0 : W =ᶠ[𝓝 z] (0 : Π y : ℍ, TangentSpace 𝓘(ℝ, ℂ) y) :=
    Filter.eventually_of_mem (hU.mem_nhds hz) fun y hy ↦ (Submodule.mem_bot ℝ).mp (hWD y hy)
  rw [hV0.mlieBracket_vectorField_eq hW0]; simp
/-- Rank-`0` regular foliation by points on `ℍ`, whose leaves are the fibers `J⁻¹({ξ})`. -/
def poincarePointFoliation : TauCeti.Foliation 𝓘(ℝ, ℂ) ∞ ℍ 0 where
  one_le := by simp
  distribution _ := ⊥
  isContMDiffDistribution :=
    TauCeti.IsDistributionFrameOn.isContMDiffDistribution (X := Fin.elim0)
      ⟨fun i ↦ Fin.elim0 i, fun {_} _ ↦ linearIndependent_empty_type, fun {_} _ ↦ by simp⟩
  isInvolutiveDistribution := isInvolutiveDistribution_poincare_bot
@[simp] theorem poincarePointFoliation_distribution (z : ℍ) :
    poincarePointFoliation.distribution z = ⊥ := (rfl)
theorem poincarePointFoliation_sameLeaf_iff (z w : ℍ) :
    poincarePointFoliation.SameLeaf z w ↔ z = w := by
  refine ⟨fun hzw ↦ ?_, fun h ↦ h ▸ TauCeti.Foliation.SameLeaf.refl (F := poincarePointFoliation) z⟩
  refine TauCeti.Foliation.sameLeaf_le (F := poincarePointFoliation) (r := Eq) eq_equivalence
    (fun x y hxy ↦ ?_) z w hzw
  rcases TauCeti.Foliation.joinedByTangentCurve_iff.mp hxy with ⟨γ, hγ, htan, rfl, rfl⟩
  apply UpperHalfPlane.ext; let f : ℝ → ℂ := ((↑) : ℍ → ℂ) ∘ γ
  have hf_deriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt f 0 (Icc 0 1) t := by
    have hvel0 : TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, ℂ) γ (Icc 0 1) t = 0 :=
      (Submodule.mem_bot ℝ).mp (htan t ht)
    have hmfd : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ (Icc 0 1) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (0 : TangentSpace 𝓘(ℝ, ℂ) (γ t))) :=
      hvel0 ▸ TauCeti.Manifold.hasMFDerivWithinAt_curveVelocityWithin
        (hγ.mdifferentiableOn (by simp) t ht)
    have hcomp := TauCeti.Manifold.hasDerivWithinAt_comp_curve
      (hasMFDerivAt_coe_real (γ t)).mdifferentiableAt hmfd
    rwa [show mvfderiv 𝓘(ℝ, ℂ) ((↑) : ℍ → ℂ) (γ t) 0 = 0 from map_zero _] at hcomp
  exact (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun t ht ↦ (hf_deriv t ht).differentiableWithinAt)
    (fun t ht ↦ by
      rw [(hf_deriv t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
      ext; simp)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
@[simp] theorem poincarePointFoliation_leaf (z : ℍ) : poincarePointFoliation.leaf z = {z} := by
  ext w; rw [TauCeti.Foliation.mem_leaf, poincarePointFoliation_sameLeaf_iff,
    Set.mem_singleton_iff, eq_comm]
theorem poincarePointFoliation_leaf_eq_momentPreimage (z : ℍ) :
    poincarePointFoliation.leaf z = upperHalfPlaneMomentMap ⁻¹' {upperHalfPlaneMomentMap z} := by
  rw [poincarePointFoliation_leaf, preimage_upperHalfPlaneMomentMap_singleton]
theorem isLibermannFoliation_poincarePointFoliation :
    SymplecticGeometry.IsLibermannFoliation
      isNondegenerate_poincareSymplecticForm poincarePointFoliation :=
  SymplecticGeometry.IsLibermannFoliation.of_rank_zero
    isNondegenerate_poincareSymplecticForm poincarePointFoliation

theorem sl2InfinitesimalAction_surjective (z : ℍ) :
    Function.Surjective fun A : sl2R ↦ sl2InfinitesimalAction A z := by
  intro v; let vc : ℂ := v
  let A : sl2R := ⟨mat2 (vc.im / (2 * z.im)) (vc.re - z.re * vc.im / z.im) 0 (-vc.im / (2 * z.im)),
    by rw [LieAlgebra.SpecialLinear.mem_sl_iff]; simp [Matrix.trace, Fin.sum_univ_two]; ring⟩
  refine ⟨A, ?_⟩; dsimp only; rw [sl2InfinitesimalAction_apply, sl2FundamentalField_def]
  change sl2FundamentalComplex A z = vc
  have him : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_ne_zero
  have hz : (z : ℂ) = (z.re : ℂ) + Complex.I * (z.im : ℂ) := Complex.ext (by simp) (by simp)
  rw [sl2FundamentalComplex_apply, hz]; conv_rhs => rw [← Complex.re_add_im vc]
  simp only [A, mat2_apply_00, mat2_apply_01, mat2_apply_10, mat2_apply_11]
  push_cast; field_simp [him]; ring
@[simp] theorem sl2InfinitesimalAction_orbitTangent_eq_top (z : ℍ) :
    sl2InfinitesimalAction.orbitTangent z = ⊤ := by
  rw [eq_top_iff]; intro v _; obtain ⟨A, rfl⟩ := sl2InfinitesimalAction_surjective z v
  exact sl2InfinitesimalAction.mem_orbitTangent z A
/-- Rank-`2` regular foliation on `ℍ` whose single leaf is `H⁻¹({-2}) = ℍ`. -/
def poincareFullFoliation : TauCeti.Foliation 𝓘(ℝ, ℂ) ∞ ℍ 2 where
  one_le := by simp
  distribution _ := ⊤
  isContMDiffDistribution := by
    simpa [Complex.finrank_real_complex] using
      (TauCeti.isContMDiffDistribution_top (I := 𝓘(ℝ, ℂ)) (M := ℍ) (n := ∞))
  isInvolutiveDistribution := TauCeti.isInvolutiveDistribution_top
@[simp] theorem poincareFullFoliation_distribution (z : ℍ) :
    poincareFullFoliation.distribution z = ⊤ := (rfl)
theorem poincareFullFoliation_distribution_eq_orbitTangent (z : ℍ) :
    poincareFullFoliation.distribution z = sl2InfinitesimalAction.orbitTangent z := by simp
theorem poincareFullFoliation_sameLeaf (z w : ℍ) : poincareFullFoliation.SameLeaf z w := by
  apply TauCeti.Foliation.JoinedByTangentCurve.sameLeaf
  rw [TauCeti.Foliation.joinedByTangentCurve_iff]
  let γC : ℝ → ℂ := fun t ↦ (((1 - t) * z.re + t * w.re : ℝ) : ℂ) +
    Complex.I * ((Real.exp ((1 - t) * Real.log z.im + t * Real.log w.im) : ℝ) : ℂ)
  have hγ_im (t : ℝ) : 0 < (γC t).im := by
    simp only [γC, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, one_mul, zero_mul, zero_add]; exact Real.exp_pos _
  let γ : ℝ → ℍ := fun t ↦ ⟨γC t, hγ_im t⟩
  have hlin (a b : ℝ) : ContDiff ℝ ∞ (fun t : ℝ ↦ (1 - t) * a + t * b) :=
    ((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const)
  have hγ_cd : ContDiff ℝ ∞ γC := (Complex.ofRealCLM.contDiff.comp (hlin z.re w.re)).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_exp.comp (hlin (Real.log z.im) (Real.log w.im)))))
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ := fun t ↦ by
    rw [show γ = UpperHalfPlane.ofComplex ∘ γC from
      funext fun s ↦ (UpperHalfPlane.ofComplex_apply_of_im_pos (hγ_im s)).symm]
    exact (contMDiffAt_ofComplex_real (hγ_im t)).comp t hγ_cd.contMDiff.contMDiffAt
  refine ⟨γ, (hγ_smooth.of_le (by simp)).contMDiffOn, fun _ _ ↦ Submodule.mem_top, ?_, ?_⟩ <;>
    apply UpperHalfPlane.ext <;>
    simp only [γ, γC, sub_zero, sub_self, one_mul, zero_mul, add_zero, zero_add,
      Real.exp_log z.im_pos, Real.exp_log w.im_pos] <;>
    exact Complex.ext (by simp) (by simp)
@[simp] theorem poincareFullFoliation_leaf (z : ℍ) : poincareFullFoliation.leaf z = Set.univ :=
  Set.eq_univ_of_forall fun w ↦ TauCeti.Foliation.mem_leaf.mpr (poincareFullFoliation_sameLeaf z w)
theorem poincareFullFoliation_leaf_eq_casimirPreimage (z : ℍ) :
    poincareFullFoliation.leaf z = poincareCasimirHamiltonian ⁻¹' {-2} := by simp
theorem poincareFullFoliation_leaf_eq_sl2Orbit (z : ℍ) :
    poincareFullFoliation.leaf z = MulAction.orbit SL(2, ℝ) z := by
  simp [orbit_sl2_upperHalfPlane]
theorem isLibermannFoliation_poincareFullFoliation :
    SymplecticGeometry.IsLibermannFoliation
      isNondegenerate_poincareSymplecticForm poincareFullFoliation := by
  rw [SymplecticGeometry.isLibermannFoliation_iff_isInvolutiveDistribution,
    show poincareFullFoliation.distribution = fun _ : ℍ ↦ ⊤ from rfl,
    isNondegenerate_poincareSymplecticForm.distributionOrthogonal_top]
  exact isInvolutiveDistribution_poincare_bot

theorem poincareCasimir_invariance :
    (∀ z : ℍ, poincareCasimirHamiltonian z = -2) ∧
      (∀ (g : SL(2, ℝ)) (ξ : Dual ℝ sl2R), sl2DualCasimir (sl2Coadjoint g ξ) = sl2DualCasimir ξ) ∧
      poincareSymplecticForm.hamiltonianVectorField poincareCasimirHamiltonian = 0 ∧
      (∀ (f : ℍ → ℝ) (z : ℍ),
        poincareSymplecticForm.poissonBracket f poincareCasimirHamiltonian z = 0) ∧
      (∀ z : ℍ, poincareComplexCoordBracket poincareCasimirHamiltonian z = 0) :=
  ⟨poincareCasimirHamiltonian_eq_neg_two, sl2DualCasimir_sl2Coadjoint,
    hamiltonianVectorField_poincareCasimirHamiltonian,
    poissonBracket_poincareCasimirHamiltonian_right,
    poincareComplexCoordBracket_poincareCasimirHamiltonian⟩

theorem poincareHalfPlane_libermann_and_coadjointOrbit :
    (∀ z : ℍ, poincareSymplecticForm.poissonBracket momentCoord₁ momentCoord₂ z =
        -2 * momentCoord₃ z ∧
      poincareSymplecticForm.poissonBracket momentCoord₂ momentCoord₃ z = 2 * momentCoord₁ z ∧
      poincareSymplecticForm.poissonBracket momentCoord₃ momentCoord₁ z = -2 * momentCoord₂ z) ∧
      (∀ {f g : ℍ → ℝ}, f ∈ momentSmoothSubalgebra → g ∈ momentSmoothSubalgebra →
        poincareSymplecticForm.poissonBracket f g ∈ momentSmoothSubalgebra) ∧
      Function.Injective upperHalfPlaneMomentMap ∧
      Set.range upperHalfPlaneMomentMap = lowerHyperboloidSheet ∧
      Set.range upperHalfPlaneMomentMap = sl2CoadjointOrbit ((-2 : ℝ) • sl2Basis.coord 0) ∧
      (SymplecticGeometry.IsLibermannFoliation
          isNondegenerate_poincareSymplecticForm poincarePointFoliation ∧
        ∀ z : ℍ, poincarePointFoliation.leaf z =
          upperHalfPlaneMomentMap ⁻¹' {upperHalfPlaneMomentMap z}) ∧
      (SymplecticGeometry.IsLibermannFoliation
          isNondegenerate_poincareSymplecticForm poincareFullFoliation ∧
        ∀ z : ℍ, poincareFullFoliation.leaf z = poincareCasimirHamiltonian ⁻¹' {-2}) :=
  ⟨fun z ↦ ⟨poissonBracket_momentCoord₁_momentCoord₂ z, poissonBracket_momentCoord₂_momentCoord₃ z,
      poissonBracket_momentCoord₃_momentCoord₁ z⟩,
    poissonBracket_mem_momentSmoothSubalgebra, upperHalfPlaneMomentMap_injective,
    range_upperHalfPlaneMomentMap_eq_lowerHyperboloidSheet,
    range_upperHalfPlaneMomentMap_eq_sl2CoadjointOrbit_I,
    ⟨isLibermannFoliation_poincarePointFoliation, poincarePointFoliation_leaf_eq_momentPreimage⟩,
    ⟨isLibermannFoliation_poincareFullFoliation, poincareFullFoliation_leaf_eq_casimirPreimage⟩⟩

end Papers.arxiv_2609_30976
