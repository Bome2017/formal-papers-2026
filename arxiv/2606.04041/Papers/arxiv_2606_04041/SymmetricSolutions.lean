module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yining Sun, Zeyu Hao, Ziyi Zhang, Liangyun
   Chen, "$A$-Generalized Hessian pre-Lie algebras and $A$-Generalized Yang--Baxter Equations",
   arXiv:2606.04041 (v1), https://arxiv.org/abs/2606.04041. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2606.04041/README.md.
-/

public import Papers.arxiv_2606_04041.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Symmetric Solutions of the $u$-Generalized $S$-Equation

This file formalizes Sections 3.1--3.3 of Y. Sun, Z. Hao, Z. Zhang, and L. Chen,
*$A$-Generalized Hessian pre-Lie algebras and $A$-Generalized Yang--Baxter Equations*
(`arXiv:2606.04041v1`): pre-Lie and coregular representations, relative Rota--Baxter operator
characterizations of symmetric solutions of the classical and $u$-generalized $S$-equations,
the correspondence with $u$-generalized Hessian pre-Lie algebras, the Type 1 / Type 2
classification, the shift construction, and the explicit 3D and 4D examples.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_04041

open TensorProduct LinearMap

/-! ### 1. Pre-Lie Representations and the Coregular Representation (Section 3.1) -/

section PreLieRepresentations

variable {F A V : Type*} [CommRing F] [AddCommGroup A] [Module F A]
  [AddCommGroup V] [Module F V]

/-- A representation `(ρ, μ, V)` of a pre-Lie algebra `(A, mul)`. -/
def IsPreLieRepr (mul : A →ₗ[F] A →ₗ[F] A) (ρ μ : A →ₗ[F] Module.End F V) : Prop :=
  (∀ x y : A, ρ (commBracket mul x y) = (ρ x).comp (ρ y) - (ρ y).comp (ρ x)) ∧
    (∀ x y : A, (ρ x).comp (μ y) - (μ y).comp (ρ x) = μ (mul x y) - (μ y).comp (μ x))

/-- Definitional unfolding of `IsPreLieRepr`. -/
theorem isPreLieRepr_def (mul : A →ₗ[F] A →ₗ[F] A) (ρ μ : A →ₗ[F] Module.End F V) :
    IsPreLieRepr mul ρ μ =
      ((∀ x y : A, ρ (commBracket mul x y) = (ρ x).comp (ρ y) - (ρ y).comp (ρ x)) ∧
        (∀ x y : A, (ρ x).comp (μ y) - (μ y).comp (ρ x) = μ (mul x y) - (μ y).comp (μ x))) := by
  rfl

@[simp]
theorem isPreLieRepr_iff {mul : A →ₗ[F] A →ₗ[F] A} {ρ μ : A →ₗ[F] Module.End F V} :
    IsPreLieRepr mul ρ μ ↔
      (∀ x y : A, ρ (commBracket mul x y) = (ρ x).comp (ρ y) - (ρ y).comp (ρ x)) ∧
        (∀ x y : A, (ρ x).comp (μ y) - (μ y).comp (ρ x) = μ (mul x y) - (μ y).comp (μ x)) := by
  exact Iff.rfl

/-- Left multiplication as a linear map `A →ₗ[F] Module.End F A`. -/
def leftMulHom (mul : A →ₗ[F] A →ₗ[F] A) : A →ₗ[F] Module.End F A := mul

@[simp]
theorem leftMulHom_apply (mul : A →ₗ[F] A →ₗ[F] A) (x : A) :
    leftMulHom mul x = leftMul mul x := by ext y; rfl

/-- Right multiplication as a linear map `A →ₗ[F] Module.End F A`. -/
def rightMulHom (mul : A →ₗ[F] A →ₗ[F] A) : A →ₗ[F] Module.End F A := mul.flip

@[simp]
theorem rightMulHom_apply (mul : A →ₗ[F] A →ₗ[F] A) (x : A) :
    rightMulHom mul x = rightMul mul x := by ext y; rfl

/-- The regular representation `(L, R, A)` of a pre-Lie algebra `(A, mul)`. -/
theorem isPreLieRepr_regular {mul : A →ₗ[F] A →ₗ[F] A} (hLS : IsLeftSymmetric mul) :
    IsPreLieRepr mul (leftMulHom mul) (rightMulHom mul) := by
  rw [isPreLieRepr_iff]
  have h := (isLeftSymmetric_iff (mul := mul)).mp hLS
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · ext z
    have hxyz := h x y z
    simp only [leftMulHom_apply, leftMul_apply, commBracket_apply, map_sub, LinearMap.sub_apply,
      LinearMap.comp_apply]
    have h1 := congrArg (fun t => t + mul x (mul y z) - mul (mul y x) z) hxyz
    have h2 : mul (mul x y) z - mul (mul y x) z =
        (mul (mul x y) z - mul x (mul y z)) - (mul (mul y x) z - mul y (mul x z)) +
          (mul x (mul y z) - mul y (mul x z)) := by abel
    rw [h2, hxyz, sub_self, zero_add]
  · ext z
    have hxzy := h x z y
    simp only [leftMulHom_apply, rightMulHom_apply, leftMul_apply, rightMul_apply,
      LinearMap.sub_apply, LinearMap.comp_apply]
    have h1 : mul x (mul z y) - mul (mul x z) y = -(mul (mul x z) y - mul x (mul z y)) := by abel
    rw [h1, hxzy]; abel

/-- The left dual representation operator `ρ^* - μ^*` on `Module.Dual F V`. -/
def dualReprLeft (ρ μ : A →ₗ[F] Module.End F V) :
    A →ₗ[F] Module.End F (Module.Dual F V) where
  toFun x := -(ρ x).dualMap + (μ x).dualMap
  map_add' x y := by ext ξ v; simp; abel
  map_smul' c x := by ext ξ v; simp

@[simp]
theorem dualReprLeft_apply_apply (ρ μ : A →ₗ[F] Module.End F V) (x : A)
    (ξ : Module.Dual F V) (v : V) :
    dualReprLeft ρ μ x ξ v = -ξ (ρ x v) + ξ (μ x v) := by rfl

/-- The right dual representation operator `-μ^*` on `Module.Dual F V`. -/
def dualReprRight (μ : A →ₗ[F] Module.End F V) :
    A →ₗ[F] Module.End F (Module.Dual F V) where
  toFun x := (μ x).dualMap
  map_add' x y := by ext ξ v; simp
  map_smul' c x := by ext ξ v; simp

@[simp]
theorem dualReprRight_apply_apply (μ : A →ₗ[F] Module.End F V) (x : A)
    (ξ : Module.Dual F V) (v : V) :
    dualReprRight μ x ξ v = ξ (μ x v) := by rfl

/-- The dual representation `(ρ^* - μ^*, -μ^*, V^*)` of a pre-Lie representation `(ρ, μ, V)`. -/
theorem isPreLieRepr_dual {mul : A →ₗ[F] A →ₗ[F] A} {ρ μ : A →ₗ[F] Module.End F V}
    (hrep : IsPreLieRepr mul ρ μ) :
    IsPreLieRepr mul (dualReprLeft ρ μ) (dualReprRight μ) := by
  rcases isPreLieRepr_iff.mp hrep with ⟨hρ, hρμ⟩
  rw [isPreLieRepr_iff]
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · ext ξ v
    have h1 := congrArg (fun f : Module.End F V => ξ (f v)) (hρ x y)
    have h2 := congrArg (fun f : Module.End F V => ξ (f v)) (hρμ x y)
    have h3 := congrArg (fun f : Module.End F V => ξ (f v)) (hρμ y x)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub] at h1 h2 h3
    simp only [dualReprLeft_apply_apply, LinearMap.sub_apply, LinearMap.comp_apply]
    have hμc : ξ (μ (commBracket mul x y) v) = ξ (μ (mul x y) v) - ξ (μ (mul y x) v) := by
      rw [commBracket_apply, map_sub, LinearMap.sub_apply, map_sub]
    rw [hμc]
    linear_combination -h1 - h2 + h3
  · ext ξ v
    have h2 := congrArg (fun f : Module.End F V => ξ (f v)) (hρμ x y)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub] at h2
    simp only [dualReprLeft_apply_apply, dualReprRight_apply_apply, LinearMap.sub_apply,
      LinearMap.comp_apply]
    linear_combination h2

/-- The coadjoint operator `ad_x^* = -ad_x^t` on `Module.Dual F A`. -/
def coadjointOp (mul : A →ₗ[F] A →ₗ[F] A) : A →ₗ[F] Module.End F (Module.Dual F A) where
  toFun x := -adTranspose mul x
  map_add' x y := by ext ξ v; simp; abel
  map_smul' c x := by simp [adTranspose_smul]

@[simp]
theorem coadjointOp_apply_apply (mul : A →ₗ[F] A →ₗ[F] A) (x : A)
    (ξ : Module.Dual F A) (v : A) :
    coadjointOp mul x ξ v = -ξ (commBracket mul x v) := by rfl

/-- The dual right-multiplication operator `R_x^* = -R_x^t` on `Module.Dual F A`. -/
def rightDualOp (mul : A →ₗ[F] A →ₗ[F] A) : A →ₗ[F] Module.End F (Module.Dual F A) where
  toFun x := -rightMulTranspose mul x
  map_add' x y := by ext ξ v; simp; abel
  map_smul' c x := by simp [rightMulTranspose_smul]

@[simp]
theorem rightDualOp_apply_apply (mul : A →ₗ[F] A →ₗ[F] A) (x : A)
    (ξ : Module.Dual F A) (v : A) :
    rightDualOp mul x ξ v = -ξ (mul v x) := by rfl

/-- The coregular representation `(ad^*, -R^*, A^*)` of a pre-Lie algebra `(A, mul)`. -/
theorem isPreLieRepr_coregular {mul : A →ₗ[F] A →ₗ[F] A} (hLS : IsLeftSymmetric mul) :
    IsPreLieRepr mul (coadjointOp mul) (-rightDualOp mul) := by
  have hd := isPreLieRepr_dual (isPreLieRepr_regular hLS)
  have hL : dualReprLeft (leftMulHom mul) (rightMulHom mul) = coadjointOp mul := by
    ext x ξ v; simp [commBracket_apply]; abel
  have hR : dualReprRight (rightMulHom mul) = -rightDualOp mul := by ext x ξ v; simp
  rwa [hL, hR] at hd

end PreLieRepresentations

/-! ### 2. Generalized Relative Rota--Baxter Operators and the $u$-Generalized $S$-Equation -/

section GenRelRotaBaxter

variable {F A : Type*} [CommRing F] [AddCommGroup A] [Module F A]

/-- A `u`-generalized relative Rota--Baxter operator associated with the coregular representation:
`T(ξ) · T(η) = T(ad^*_{T(ξ)} η - R^*_{T(η)} ξ) + ⟨ξ, u⟩ T(η) - ⟨ξ, T(η)⟩ u`. -/
def IsGenRelRotaBaxterCoreg (mul : A →ₗ[F] A →ₗ[F] A) (u : A)
    (T : Module.Dual F A →ₗ[F] A) : Prop :=
  ∀ ξ η : Module.Dual F A,
    mul (T ξ) (T η) =
      T (coadjointOp mul (T ξ) η - rightDualOp mul (T η) ξ) + ξ u • T η - ξ (T η) • u

/-- Definitional unfolding of `IsGenRelRotaBaxterCoreg`. -/
theorem isGenRelRotaBaxterCoreg_def (mul : A →ₗ[F] A →ₗ[F] A) (u : A)
    (T : Module.Dual F A →ₗ[F] A) :
    IsGenRelRotaBaxterCoreg mul u T =
      ∀ ξ η : Module.Dual F A,
        mul (T ξ) (T η) =
          T (coadjointOp mul (T ξ) η - rightDualOp mul (T η) ξ) + ξ u • T η - ξ (T η) • u := by
  rfl

@[simp]
theorem isGenRelRotaBaxterCoreg_iff {mul : A →ₗ[F] A →ₗ[F] A} {u : A}
    {T : Module.Dual F A →ₗ[F] A} :
    IsGenRelRotaBaxterCoreg mul u T ↔
      ∀ ξ η : Module.Dual F A,
        mul (T ξ) (T η) =
          T (coadjointOp mul (T ξ) η - rightDualOp mul (T η) ξ) + ξ u • T η - ξ (T η) • u := by
  exact Iff.rfl

/-- An ordinary relative Rota--Baxter operator associated with the coregular representation. -/
def IsRelRotaBaxterCoreg (mul : A →ₗ[F] A →ₗ[F] A) (T : Module.Dual F A →ₗ[F] A) : Prop :=
  IsGenRelRotaBaxterCoreg mul 0 T

/-- Definitional unfolding of `IsRelRotaBaxterCoreg`. -/
theorem isRelRotaBaxterCoreg_def (mul : A →ₗ[F] A →ₗ[F] A) (T : Module.Dual F A →ₗ[F] A) :
    IsRelRotaBaxterCoreg mul T = IsGenRelRotaBaxterCoreg mul 0 T := by rfl

@[simp]
theorem isRelRotaBaxterCoreg_iff {mul : A →ₗ[F] A →ₗ[F] A} {T : Module.Dual F A →ₗ[F] A} :
    IsRelRotaBaxterCoreg mul T ↔
      ∀ ξ η : Module.Dual F A,
        mul (T ξ) (T η) = T (coadjointOp mul (T ξ) η - rightDualOp mul (T η) ξ) := by
  simp [isRelRotaBaxterCoreg_def, isGenRelRotaBaxterCoreg_iff]

private theorem pair3_classicalSEqBilin (mul : A →ₗ[F] A →ₗ[F] A)
    (ξ η ζ : Module.Dual F A) (r₁ r₂ : A ⊗[F] A) :
    pair3 ξ η ζ (classicalSEqBilin mul r₁ r₂) =
      -ξ (mul (rMinus r₁ η) (rMinus r₂ ζ)) + η (mul (rPlus r₁ ξ) (rMinus r₂ ζ)) +
        ζ (commBracket mul (rPlus r₁ ξ) (rPlus r₂ η)) := by
  induction r₁ using TensorProduct.inductionOn with
  | tmul x₁ y₁ =>
    induction r₂ using TensorProduct.inductionOn with
    | tmul x₂ y₂ =>
      simp only [classicalSEqBilin_tmul, map_add, map_neg, pair3_tmul,
        rMinus_tmul_apply, rPlus_tmul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]; ring
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]; ring

private theorem pair3_uTerm (u : A) (ξ η ζ : Module.Dual F A) (r : A ⊗[F] A) :
    pair3 ξ η ζ (uTerm u r) = ξ u * η (rMinus r ζ) - η u * ξ (rMinus r ζ) := by
  induction r using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [uTerm_tmul, map_sub, pair3_tmul, rMinus_tmul_apply, map_smul, smul_eq_mul]; ring
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]; ring

/-- Dual pairing identity for `genSEq mul u r` on a symmetric 2-tensor `r`. -/
theorem pair3_genSEq_of_symm (mul : A →ₗ[F] A →ₗ[F] A) (u : A) {r : A ⊗[F] A}
    (hr : IsSymmetricTensor r) (ξ η ζ : Module.Dual F A) :
    pair3 ξ η ζ (genSEq mul u r) =
      -ξ (mul (rMinus r η) (rMinus r ζ) -
          rMinus r (coadjointOp mul (rMinus r η) ζ - rightDualOp mul (rMinus r ζ) η) +
          ζ (rMinus r η) • u - η u • rMinus r ζ) := by
  have hp := hr.rPlus_eq_rMinus
  have hsym := hr.apply_rMinus_symm
  rw [genSEq_def, classicalSEq_def, map_sub, pair3_classicalSEqBilin, pair3_uTerm, hp]
  have h1 : ξ (rMinus r (coadjointOp mul (rMinus r η) ζ)) =
      ζ (commBracket mul (rMinus r ξ) (rMinus r η)) := by
    rw [hsym ξ, coadjointOp_apply_apply, commBracket_swap mul (rMinus r η) (rMinus r ξ),
      map_neg, neg_neg]
  have h2 : ξ (rMinus r (rightDualOp mul (rMinus r ζ) η)) =
      -η (mul (rMinus r ξ) (rMinus r ζ)) := by
    rw [hsym ξ, rightDualOp_apply_apply]
  simp only [map_sub, map_add, map_smul, smul_eq_mul, h1, h2, hsym η ζ]
  ring

end GenRelRotaBaxter

section GenRelRotaBaxterField

variable {F A : Type*} [Field F] [AddCommGroup A] [Module F A] [Module.Finite F A]

private theorem eq_zero_of_dual_eq_zero {x : A} (h : ∀ ξ : Module.Dual F A, ξ x = 0) : x = 0 := by
  let b := Module.finBasis F A
  rw [← b.sum_repr x]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi := h (b.dualBasis i)
  simp only [Module.Basis.dualBasis_apply] at hi
  simp [hi]

/-- A symmetric 2-tensor `r` satisfies `genSEq mul u r = 0` iff `rMinus r` is a `u`-generalized
relative Rota--Baxter operator associated with the coregular representation. -/
theorem genSEq_eq_zero_iff_isGenRelRotaBaxterCoreg (mul : A →ₗ[F] A →ₗ[F] A) (u : A)
    {r : A ⊗[F] A} (hr : IsSymmetricTensor r) :
    genSEq mul u r = 0 ↔ IsGenRelRotaBaxterCoreg mul u (rMinus r) := by
  constructor
  · intro hsol η ζ
    have hvec : mul (rMinus r η) (rMinus r ζ) -
        rMinus r (coadjointOp mul (rMinus r η) ζ - rightDualOp mul (rMinus r ζ) η) +
        ζ (rMinus r η) • u - η u • rMinus r ζ = 0 :=
      eq_zero_of_dual_eq_zero fun ξ => by
        have hp := pair3_genSEq_of_symm mul u hr ξ η ζ
        rw [hsol, map_zero] at hp
        exact neg_eq_zero.mp hp.symm
    rw [hr.apply_rMinus_symm η ζ]
    have h1 : mul (rMinus r η) (rMinus r ζ) =
        (mul (rMinus r η) (rMinus r ζ) -
          rMinus r (coadjointOp mul (rMinus r η) ζ - rightDualOp mul (rMinus r ζ) η) +
          ζ (rMinus r η) • u - η u • rMinus r ζ) +
        (rMinus r (coadjointOp mul (rMinus r η) ζ - rightDualOp mul (rMinus r ζ) η) +
          η u • rMinus r ζ - ζ (rMinus r η) • u) := by abel
    rw [h1, hvec, zero_add]
  · intro hRB
    refine tensor3_eq_zero_of_pair3_eq_zero fun ξ η ζ => ?_
    rw [pair3_genSEq_of_symm mul u hr ξ η ζ]
    have h := hRB η ζ
    rw [hr.apply_rMinus_symm η ζ] at h
    have hzero : mul (rMinus r η) (rMinus r ζ) -
        rMinus r (coadjointOp mul (rMinus r η) ζ - rightDualOp mul (rMinus r ζ) η) +
        ζ (rMinus r η) • u - η u • rMinus r ζ = 0 := by rw [h]; abel
    rw [hzero, map_zero, neg_zero]

/-- Operator characterization of symmetric solutions `r = ∑ᵢ T(eⁱ) ⊗ eᵢ` of the `u`-generalized
`S`-equation. -/
theorem genSEq_tensorOfLinearMap_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mul : A →ₗ[F] A →ₗ[F] A) (u : A) (b : Module.Basis ι F A)
    (T : Module.Dual F A →ₗ[F] A) (hT : ∀ ξ η : Module.Dual F A, ξ (T η) = η (T ξ)) :
    genSEq mul u (tensorOfLinearMap b T) = 0 ↔ IsGenRelRotaBaxterCoreg mul u T := by
  have hr := (isSymmetricTensor_tensorOfLinearMap_iff b T).mpr hT
  simpa [rMinus_tensorOfLinearMap] using genSEq_eq_zero_iff_isGenRelRotaBaxterCoreg mul u hr

/-- Operator characterization of symmetric solutions `r = ∑ᵢ T(eⁱ) ⊗ eᵢ` of the classical
`S`-equation. -/
theorem classicalSEq_tensorOfLinearMap_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mul : A →ₗ[F] A →ₗ[F] A) (b : Module.Basis ι F A)
    (T : Module.Dual F A →ₗ[F] A) (hT : ∀ ξ η : Module.Dual F A, ξ (T η) = η (T ξ)) :
    classicalSEq mul (tensorOfLinearMap b T) = 0 ↔ IsRelRotaBaxterCoreg mul T := by
  simpa [genSEq_zero, isRelRotaBaxterCoreg_def] using
    genSEq_tensorOfLinearMap_eq_zero_iff mul 0 b T hT

end GenRelRotaBaxterField

/-! ### 3. $u$-Generalized Hessian Pre-Lie Algebras and Symmetric Solutions (Section 3.2) -/

section GenHessianCorrespondence

variable {F A : Type*} [Field F] [AddCommGroup A] [Module F A]

private theorem nondegenerate_of_symm_injective {B : LinearMap.BilinForm F A}
    (hsym : B.IsSymm) (hinj : Function.Injective B) : B.Nondegenerate := by
  have hL : B.SeparatingLeft :=
    LinearMap.separatingLeft_iff_ker_eq_bot.mpr (LinearMap.ker_eq_bot.mpr hinj)
  exact ⟨hL, fun y hy => hL y fun x => by rw [hsym.eq]; exact hy x⟩

/-- In a `u`-generalized Hessian pre-Lie algebra, the 1-form `x ↦ γ(x, u)` vanishes on
commutators. -/
theorem IsGenHessianPreLie.gamma_commBracket_u_eq_zero {mul : A →ₗ[F] A →ₗ[F] A} {u : A}
    {γ : LinearMap.BilinForm F A} (h : IsGenHessianPreLie mul u γ) (x y : A) :
    γ (commBracket mul x y) u = 0 := by
  rcases isGenHessianPreLie_iff.mp h with ⟨_, hu, _, _, hcoc⟩
  have h0 := (isGenHessianCocycle_iff.mp hcoc) x y u
  rw [(mem_annihilator.mp hu x).2, (mem_annihilator.mp hu y).2] at h0
  simp only [map_zero, sub_zero, add_zero] at h0
  rw [commBracket_apply, map_sub, LinearMap.sub_apply]
  linear_combination h0

variable [Module.Finite F A]

/-- The linear isomorphism `γ^♯ : A ≃ₗ[F] A*` induced by a nondegenerate bilinear form `γ`. -/
noncomputable def bilinToDualEquiv (γ : LinearMap.BilinForm F A) (hnd : γ.Nondegenerate) :
    A ≃ₗ[F] Module.Dual F A :=
  have hinj : Function.Injective γ := LinearMap.ker_eq_bot.mp hnd.ker_eq_bot
  LinearEquiv.ofBijective γ
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := F) (V := A)).symm).mp hinj⟩

@[simp]
theorem bilinToDualEquiv_apply (γ : LinearMap.BilinForm F A) (hnd : γ.Nondegenerate)
    (x y : A) : bilinToDualEquiv γ hnd x y = γ x y := by rfl

@[simp]
theorem gamma_bilinToDualEquiv_symm (γ : LinearMap.BilinForm F A) (hnd : γ.Nondegenerate)
    (ξ : Module.Dual F A) (y : A) :
    γ ((bilinToDualEquiv γ hnd).symm ξ) y = ξ y := by
  change (bilinToDualEquiv γ hnd ((bilinToDualEquiv γ hnd).symm ξ)) y = ξ y
  simp

theorem bilinToDualEquiv_symm_symm {γ : LinearMap.BilinForm F A} (hsym : γ.IsSymm)
    (hnd : γ.Nondegenerate) (ξ η : Module.Dual F A) :
    ξ ((bilinToDualEquiv γ hnd).symm η) = η ((bilinToDualEquiv γ hnd).symm ξ) := by
  rw [← gamma_bilinToDualEquiv_symm γ hnd ξ, ← gamma_bilinToDualEquiv_symm γ hnd η]
  exact hsym.eq _ _

/-- For a `u`-generalized Hessian pre-Lie algebra `(A, mul, γ, u)`, `T_γ = (γ^♯)⁻¹` is a
symmetric `u`-generalized relative Rota--Baxter operator associated with the coregular
representation. -/
theorem genHessian_inv_isGenRelRotaBaxterCoreg {mul : A →ₗ[F] A →ₗ[F] A} {u : A}
    {γ : LinearMap.BilinForm F A} (h : IsGenHessianPreLie mul u γ) :
    let hnd := (isGenHessianPreLie_iff.mp h).2.2.2.1
    let T : Module.Dual F A →ₗ[F] A := (bilinToDualEquiv γ hnd).symm.toLinearMap
    (∀ ξ η : Module.Dual F A, ξ (T η) = η (T ξ)) ∧ IsGenRelRotaBaxterCoreg mul u T := by
  rcases isGenHessianPreLie_iff.mp h with ⟨_, _, hsym, hnd, hcoc⟩
  refine ⟨bilinToDualEquiv_symm_symm hsym hnd, fun ξ η => ?_⟩
  let e := bilinToDualEquiv γ hnd
  let a := e.symm ξ
  let b := e.symm η
  have he : ∀ α y, γ (e.symm α) y = α y := gamma_bilinToDualEquiv_symm γ hnd
  have hξ : ∀ y, ξ y = γ a y := fun y => (he ξ y).symm
  have hη : ∀ y, η y = γ b y := fun y => (he η y).symm
  apply e.injective
  ext z
  change γ (mul a b) z =
    γ (e.symm (coadjointOp mul a η - rightDualOp mul b ξ) + ξ u • b - ξ b • u) z
  simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, he, coadjointOp_apply_apply, rightDualOp_apply_apply,
    commBracket_apply, hξ, hη]
  have hc := (isGenHessianCocycle_iff.mp hcoc) a z b
  rw [hsym.eq (mul a b) z, hsym.eq b (mul a z), hsym.eq b (mul z a), hsym.eq b z, hsym.eq u z]
  linear_combination hc

/-- The inverse tensor `r_γ = ∑ᵢ T_γ(eⁱ) ⊗ eᵢ` of a `u`-generalized Hessian pre-Lie algebra
is a symmetric solution of the `u`-generalized `S`-equation. -/
theorem genHessian_tensor_isSymmGenSEqSol {ι : Type*} [Fintype ι] [DecidableEq ι]
    {mul : A →ₗ[F] A →ₗ[F] A} {u : A} {γ : LinearMap.BilinForm F A}
    (h : IsGenHessianPreLie mul u γ) (b : Module.Basis ι F A) :
    let hnd := (isGenHessianPreLie_iff.mp h).2.2.2.1
    let rγ := tensorOfLinearMap b (bilinToDualEquiv γ hnd).symm.toLinearMap
    IsSymmetricTensor rγ ∧ genSEq mul u rγ = 0 := by
  have ⟨hsym, hRB⟩ := genHessian_inv_isGenRelRotaBaxterCoreg h
  exact ⟨(isSymmetricTensor_tensorOfLinearMap_iff b _).mpr hsym,
    (genSEq_tensorOfLinearMap_eq_zero_iff mul u b _ hsym).mpr hRB⟩

/-- A nondegenerate symmetric solution `r` of `genSEq mul u r = 0` on a pre-Lie algebra
`(A, mul)` with `u ∈ Ann(A)` induces a `u`-generalized Hessian pre-Lie structure
`γ(x, y) = ⟨(r^♯)⁻¹(x), y⟩`. -/
theorem genHessian_of_nondegenerate_symm_genSEqSol {mul : A →ₗ[F] A →ₗ[F] A} {u : A}
    {r : A ⊗[F] A} (hLS : IsLeftSymmetric mul) (hu : u ∈ annihilator mul)
    (hr_symm : IsSymmetricTensor r) (hr_sol : genSEq mul u r = 0)
    (hbij : Function.Bijective (rMinus r)) :
    let e := LinearEquiv.ofBijective (rMinus r) hbij
    let γ : LinearMap.BilinForm F A := e.symm.toLinearMap
    IsGenHessianPreLie mul u γ := by
  let e := LinearEquiv.ofBijective (rMinus r) hbij
  let γ : LinearMap.BilinForm F A := e.symm.toLinearMap
  have hRB := (genSEq_eq_zero_iff_isGenRelRotaBaxterCoreg mul u hr_symm).mp hr_sol
  have hsym : γ.IsSymm := LinearMap.BilinForm.isSymm_def.mpr fun x y => by
    obtain ⟨ξ, rfl⟩ := e.surjective x
    obtain ⟨η, rfl⟩ := e.surjective y
    change e.symm (e ξ) (e η) = e.symm (e η) (e ξ)
    simp only [LinearEquiv.symm_apply_apply]
    exact hr_symm.apply_rMinus_symm ξ η
  have hnd : γ.Nondegenerate := nondegenerate_of_symm_injective hsym e.symm.injective
  have hcoc : IsGenHessianCocycle mul u γ := isGenHessianCocycle_iff.mpr fun x y z => by
    obtain ⟨ξ, rfl⟩ := e.surjective x
    obtain ⟨ζ, rfl⟩ := e.surjective z
    have heval := congrArg (fun v : A => γ v y) (hRB ξ ζ)
    have heT : ∀ α : Module.Dual F A, γ (rMinus r α) y = α y := fun α => by
      change e.symm (e α) y = α y; simp
    have heA : ∀ w : A, ξ w = γ (e ξ) w := fun w => by change ξ w = e.symm (e ξ) w; simp
    have heC : ∀ w : A, ζ w = γ (e ζ) w := fun w => by change ζ w = e.symm (e ζ) w; simp
    have heξ : rMinus r ξ = e ξ := rfl
    have heζ : rMinus r ζ = e ζ := rfl
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, heT, coadjointOp_apply_apply, rightDualOp_apply_apply,
      commBracket_apply, heξ, heζ, heA, heC] at heval
    rw [hsym.eq y (mul (e ξ) (e ζ)), hsym.eq (mul (e ξ) y) (e ζ), hsym.eq (mul y (e ξ)) (e ζ),
      hsym.eq y (e ζ), hsym.eq y u]
    linear_combination heval
  exact isGenHessianPreLie_iff.mpr ⟨hLS, hu, hsym, hnd, hcoc⟩

end GenHessianCorrespondence

/-! ### 4. Two Types of Symmetric Solutions (Section 3.3) -/

section SubspaceHelpers

variable {F A : Type*} [CommRing F] [AddCommGroup A] [Module F A]

/-- Restriction of `mul` to a subspace `H` closed under `mul`. -/
def subalgebraMul (mul : A →ₗ[F] A →ₗ[F] A) (H : Submodule F A)
    (hclosed : ∀ x y : A, x ∈ H → y ∈ H → mul x y ∈ H) : H →ₗ[F] H →ₗ[F] H where
  toFun x :=
    { toFun := fun y => ⟨mul x.1 y.1, hclosed x.1 y.1 x.2 y.2⟩
      map_add' := fun _ _ => Subtype.ext (by simp)
      map_smul' := fun _ _ => Subtype.ext (by simp) }
  map_add' _ _ := by ext y; simp
  map_smul' _ _ := by ext y; simp

@[simp]
theorem subalgebraMul_coe (mul : A →ₗ[F] A →ₗ[F] A) (H : Submodule F A)
    (hclosed : ∀ x y : A, x ∈ H → y ∈ H → mul x y ∈ H) (x y : H) :
    (subalgebraMul mul H hclosed x y : A) = mul x.1 y.1 := by rfl

theorem isLeftSymmetric_subalgebraMul {mul : A →ₗ[F] A →ₗ[F] A} (hLS : IsLeftSymmetric mul)
    (H : Submodule F A) (hclosed : ∀ x y : A, x ∈ H → y ∈ H → mul x y ∈ H) :
    IsLeftSymmetric (subalgebraMul mul H hclosed) :=
  (isLeftSymmetric_iff (mul := subalgebraMul mul H hclosed)).mpr fun x y z =>
    Subtype.ext ((isLeftSymmetric_iff (mul := mul)).mp hLS x.1 y.1 z.1)

/-- The shifted multiplication `x * y = x · y + γ(x, y) u` on `H`. -/
def shiftedMul (mul : A →ₗ[F] A →ₗ[F] A) (u : A) (H : Submodule F A)
    (γ : LinearMap.BilinForm F H) (hmem : ∀ x y : H, mul x.1 y.1 + γ x y • u ∈ H) :
    H →ₗ[F] H →ₗ[F] H where
  toFun x :=
    { toFun := fun y => ⟨mul x.1 y.1 + γ x y • u, hmem x y⟩
      map_add' := fun _ _ => Subtype.ext (by simp [add_smul]; abel)
      map_smul' := fun _ _ => Subtype.ext (by simp [mul_smul, smul_add]) }
  map_add' _ _ := by ext y; simp [add_smul]; abel
  map_smul' _ _ := by ext y; simp [mul_smul, smul_add]

@[simp]
theorem shiftedMul_coe (mul : A →ₗ[F] A →ₗ[F] A) (u : A) (H : Submodule F A)
    (γ : LinearMap.BilinForm F H) (hmem : ∀ x y : H, mul x.1 y.1 + γ x y • u ∈ H) (x y : H) :
    (shiftedMul mul u H γ hmem x y : A) = mul x.1 y.1 + γ x y • u := by rfl

/-- A symmetric solution `r` of `genSEq mul u r = 0` is of *Type 1* if `u ∈ range (rMinus r)`. -/
def IsType1SymmSol (mul : A →ₗ[F] A →ₗ[F] A) (u : A) (r : A ⊗[F] A) : Prop :=
  IsSymmetricTensor r ∧ genSEq mul u r = 0 ∧ u ∈ LinearMap.range (rMinus r)

@[simp]
theorem isType1SymmSol_iff {mul : A →ₗ[F] A →ₗ[F] A} {u : A} {r : A ⊗[F] A} :
    IsType1SymmSol mul u r ↔
      IsSymmetricTensor r ∧ genSEq mul u r = 0 ∧ u ∈ LinearMap.range (rMinus r) := by
  exact Iff.rfl

/-- A symmetric solution `r` of `genSEq mul u r = 0` is of *Type 2* if `u ∉ range (rMinus r)`. -/
def IsType2SymmSol (mul : A →ₗ[F] A →ₗ[F] A) (u : A) (r : A ⊗[F] A) : Prop :=
  IsSymmetricTensor r ∧ genSEq mul u r = 0 ∧ u ∉ LinearMap.range (rMinus r)

@[simp]
theorem isType2SymmSol_iff {mul : A →ₗ[F] A →ₗ[F] A} {u : A} {r : A ⊗[F] A} :
    IsType2SymmSol mul u r ↔
      IsSymmetricTensor r ∧ genSEq mul u r = 0 ∧ u ∉ LinearMap.range (rMinus r) := by
  exact Iff.rfl

/-- Data parametrizing Type 1 symmetric solutions: a `u`-generalized Hessian pre-Lie subalgebra
`(H, mul|_H, γ, u)` of `(A, mul)`. -/
structure Type1Data (mul : A →ₗ[F] A →ₗ[F] A) (u : A) where
  /-- The underlying subalgebra `H ≤ A`. -/
  H : Submodule F A
  /-- Membership of the distinguished annihilator element `u ∈ H`. -/
  u_mem : u ∈ H
  /-- Closure of `H` under the pre-Lie product. -/
  mul_mem : ∀ x y : A, x ∈ H → y ∈ H → mul x y ∈ H
  /-- The nondegenerate symmetric `u`-generalized 2-cocycle `γ` on `H`. -/
  γ : LinearMap.BilinForm F H
  /-- Proof that `(H, mul|_H, γ, u)` is a `u`-generalized Hessian pre-Lie algebra. -/
  isGenHessian : IsGenHessianPreLie (subalgebraMul mul H mul_mem) ⟨u, u_mem⟩ γ

/-- Extensionality for `Type1Data`. -/
theorem Type1Data.ext {mul : A →ₗ[F] A →ₗ[F] A} {u : A} {d₁ d₂ : Type1Data mul u}
    (hH : d₁.H = d₂.H)
    (hγ : ∀ (x y : A) (hx : x ∈ d₁.H) (hy : y ∈ d₁.H),
      d₁.γ ⟨x, hx⟩ ⟨y, hy⟩ = d₂.γ ⟨x, hH ▸ hx⟩ ⟨y, hH ▸ hy⟩) : d₁ = d₂ := by
  cases d₁; cases d₂; dsimp only at hH hγ; subst hH
  congr 1; ext ⟨x, hx⟩ ⟨y, hy⟩; exact hγ x y hx hy

/-- Data parametrizing Type 2 symmetric solutions: a subspace `H ≤ A` not containing `u`
with a form `γ` such that `x * y := x · y + γ(x, y) u ∈ H` makes `(H, *, γ)` Hessian. -/
structure Type2Data (mul : A →ₗ[F] A →ₗ[F] A) (u : A) where
  /-- The underlying subspace `H ≤ A`. -/
  H : Submodule F A
  /-- Non-membership of `u` in `H`. -/
  u_not_mem : u ∉ H
  /-- The bilinear form `γ` on `H`. -/
  γ : LinearMap.BilinForm F H
  /-- Closure condition `x · y + γ(x, y) u ∈ H` for all `x, y ∈ H`. -/
  shifted_mem : ∀ x y : H, mul x.1 y.1 + γ x y • u ∈ H
  /-- Proof that `(H, *, γ)` is an ordinary Hessian pre-Lie algebra. -/
  isHessian : IsHessianPreLie (shiftedMul mul u H γ shifted_mem) γ

/-- Extensionality for `Type2Data`. -/
theorem Type2Data.ext {mul : A →ₗ[F] A →ₗ[F] A} {u : A} {d₁ d₂ : Type2Data mul u}
    (hH : d₁.H = d₂.H)
    (hγ : ∀ (x y : A) (hx : x ∈ d₁.H) (hy : y ∈ d₁.H),
      d₁.γ ⟨x, hx⟩ ⟨y, hy⟩ = d₂.γ ⟨x, hH ▸ hx⟩ ⟨y, hH ▸ hy⟩) : d₁ = d₂ := by
  cases d₁; cases d₂; dsimp only at hH hγ; subst hH
  congr 1; ext ⟨x, hx⟩ ⟨y, hy⟩; exact hγ x y hx hy

/-- Functoriality of `rMinus` under `TensorProduct.map f f`. -/
theorem rMinus_map {B : Type*} [AddCommGroup B] [Module F B] (f : B →ₗ[F] A)
    (r : B ⊗[F] B) (ξ : Module.Dual F A) :
    rMinus (TensorProduct.map f f r) ξ = f (rMinus r (ξ.comp f)) := by
  induction r using TensorProduct.inductionOn with
  | tmul x y => simp
  | add r₁ r₂ h₁ h₂ => simp [map_add, h₁, h₂]

/-- Functoriality of `genSEq` under an algebra homomorphism `f` carrying `uB` to `uA`. -/
theorem genSEq_map {B : Type*} [AddCommGroup B] [Module F B]
    (mulB : B →ₗ[F] B →ₗ[F] B) (mulA : A →ₗ[F] A →ₗ[F] A) (uB : B) (uA : A)
    (f : B →ₗ[F] A) (hmul : ∀ x y : B, f (mulB x y) = mulA (f x) (f y))
    (hu : f uB = uA) (r : B ⊗[F] B) :
    genSEq mulA uA (TensorProduct.map f f r) =
      TensorProduct.map (TensorProduct.map f f) f (genSEq mulB uB r) := by
  have hcl : ∀ r₁ r₂ : B ⊗[F] B,
      classicalSEqBilin mulA (TensorProduct.map f f r₁) (TensorProduct.map f f r₂) =
        TensorProduct.map (TensorProduct.map f f) f (classicalSEqBilin mulB r₁ r₂) := by
    intro r₁ r₂
    induction r₁ using TensorProduct.inductionOn with
    | tmul x₁ y₁ =>
      induction r₂ using TensorProduct.inductionOn with
      | tmul x₂ y₂ =>
        simp only [TensorProduct.map_tmul, classicalSEqBilin_tmul, map_add, map_neg,
          commBracket_apply, map_sub, hmul]
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | add a b ha hb => rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        map_add, ha, hb]
  have hut : uTerm uA (TensorProduct.map f f r) =
      TensorProduct.map (TensorProduct.map f f) f (uTerm uB r) := by
    induction r using TensorProduct.inductionOn with
    | tmul x y => simp [hu]
    | add a b ha hb => simp [map_add, ha, hb]
  rw [genSEq_def, genSEq_def, classicalSEq_def, classicalSEq_def, map_sub, hcl, hut]

/-- Symmetry of a pushed-forward tensor `TensorProduct.map f f r`. -/
theorem isSymmetricTensor_map {B : Type*} [AddCommGroup B] [Module F B] (f : B →ₗ[F] A)
    {r : B ⊗[F] B} (hr : IsSymmetricTensor r) :
    IsSymmetricTensor (TensorProduct.map f f r) := by
  rw [isSymmetricTensor_iff]
  have hcomm : ∀ t : B ⊗[F] B,
      TensorProduct.comm F A A (TensorProduct.map f f t) =
        TensorProduct.map f f (TensorProduct.comm F B B t) := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul x y => rfl
    | add a b ha hb => simp [map_add, ha, hb]
  rw [hcomm, (isSymmetricTensor_iff r).mp hr]

end SubspaceHelpers

section TwoTypes

variable {F A : Type*} [Field F] [AddCommGroup A] [Module F A]

private theorem exists_retraction (H : Submodule F A) :
    ∃ p : A →ₗ[F] H, ∀ x : H, p (H.subtype x) = x := by
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl H
  exact ⟨H.projectionOnto K hK, fun x => Submodule.projectionOnto_apply_left hK x⟩

private theorem dualMap_subtype_surjective (H : Submodule F A) :
    Function.Surjective (H.subtype.dualMap : Module.Dual F A →ₗ[F] Module.Dual F H) := by
  obtain ⟨p, hp⟩ := exists_retraction H
  intro φ; refine ⟨φ.comp p, ?_⟩; ext x; change φ (p (H.subtype x)) = φ x; rw [hp]

private theorem map_subtype_tensor_injective (H : Submodule F A) :
    Function.Injective (TensorProduct.map H.subtype H.subtype) := by
  obtain ⟨p, hp⟩ := exists_retraction H
  have hcomp : (TensorProduct.map p p).comp (TensorProduct.map H.subtype H.subtype) =
      LinearMap.id := by
    apply TensorProduct.ext'; intro x y
    change p (H.subtype x) ⊗ₜ[F] p (H.subtype y) = x ⊗ₜ[F] y; rw [hp, hp]
  intro t₁ t₂ h
  have := congrArg (TensorProduct.map p p) h
  simpa [← LinearMap.comp_apply, hcomp] using this

private theorem map_subtype_tensor3_injective (H : Submodule F A) :
    Function.Injective
      (TensorProduct.map (TensorProduct.map H.subtype H.subtype) H.subtype) := by
  obtain ⟨p, hp⟩ := exists_retraction H
  let leftInv := TensorProduct.map (TensorProduct.map p p) p
  have hcomp : leftInv.comp
      (TensorProduct.map (TensorProduct.map H.subtype H.subtype) H.subtype) = LinearMap.id := by
    apply TensorProduct.ext'; intro t z
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      change (p (H.subtype x) ⊗ₜ[F] p (H.subtype y)) ⊗ₜ[F] p (H.subtype z) = (x ⊗ₜ[F] y) ⊗ₜ[F] z
      rw [hp, hp, hp]
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add] at ha hb ⊢; rw [ha, hb]
  intro t₁ t₂ h
  have := congrArg leftInv h
  simpa [← LinearMap.comp_apply, hcomp] using this

variable [Module.Finite F A]

private theorem rMinus_injective : Function.Injective (rMinus (F := F) (A := A)) := fun r₁ r₂ h =>
  by rw [← tensorOfLinearMap_rMinus (Module.finBasis F A) r₁,
    ← tensorOfLinearMap_rMinus (Module.finBasis F A) r₂, h]

/-- For any symmetric solution `r` of `genSEq mul u r = 0`, `H · H ⊆ H ⊔ ⟨u⟩` where
`H = range (rMinus r)`. -/
theorem mul_mem_range_rMinus_sup_span {mul : A →ₗ[F] A →ₗ[F] A} {u : A} {r : A ⊗[F] A}
    (hr_symm : IsSymmetricTensor r) (hr_sol : genSEq mul u r = 0)
    {x y : A} (hx : x ∈ LinearMap.range (rMinus r)) (hy : y ∈ LinearMap.range (rMinus r)) :
    mul x y ∈ LinearMap.range (rMinus r) ⊔ Submodule.span F ({u} : Set A) := by
  rcases hx with ⟨ξ, rfl⟩; rcases hy with ⟨η, rfl⟩
  rw [(genSEq_eq_zero_iff_isGenRelRotaBaxterCoreg mul u hr_symm).mp hr_sol ξ η]
  exact Submodule.sub_mem _
    (Submodule.add_mem _ (Submodule.mem_sup_left ⟨_, rfl⟩)
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ ⟨η, rfl⟩)))
    (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))

/-- For any symmetric solution `r` of `classicalSEq mul r = 0`, `range (rMinus r)` is closed
under `mul`. -/
theorem mul_mem_range_rMinus_of_classicalSEq {mul : A →ₗ[F] A →ₗ[F] A} {r : A ⊗[F] A}
    (hr_symm : IsSymmetricTensor r) (hr_cl : classicalSEq mul r = 0)
    {x y : A} (hx : x ∈ LinearMap.range (rMinus r)) (hy : y ∈ LinearMap.range (rMinus r)) :
    mul x y ∈ LinearMap.range (rMinus r) := by
  have h := mul_mem_range_rMinus_sup_span hr_symm (by rw [genSEq_zero]; exact hr_cl) hx hy
  have h0 : LinearMap.range (rMinus r) ⊔ Submodule.span F ({(0 : A)} : Set A) =
      LinearMap.range (rMinus r) := by simp
  rwa [h0] at h

/-- For any symmetric solution `r` of `genSEq mul u r = 0` with `u ∈ Ann(A)`, `H ⊔ ⟨u⟩` is
closed under `mul`. -/
theorem mul_mem_range_rMinus_sup_span_closed {mul : A →ₗ[F] A →ₗ[F] A} {u : A} {r : A ⊗[F] A}
    (hu : u ∈ annihilator mul) (hr_symm : IsSymmetricTensor r) (hr_sol : genSEq mul u r = 0)
    {x y : A}
    (hx : x ∈ LinearMap.range (rMinus r) ⊔ Submodule.span F ({u} : Set A))
    (hy : y ∈ LinearMap.range (rMinus r) ⊔ Submodule.span F ({u} : Set A)) :
    mul x y ∈ LinearMap.range (rMinus r) ⊔ Submodule.span F ({u} : Set A) := by
  rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
  rcases Submodule.mem_span_singleton.mp hx₂ with ⟨cx, rfl⟩
  rcases Submodule.mem_span_singleton.mp hy₂ with ⟨cy, rfl⟩
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    (mem_annihilator.mp hu y₁).1, (mem_annihilator.mp hu x₁).2, (mem_annihilator.mp hu u).1,
    smul_zero, add_zero]
  exact mul_mem_range_rMinus_sup_span hr_symm hr_sol hx₁ hy₁

private theorem rMinus_eq_zero_iff_comp_subtype_eq_zero {r : A ⊗[F] A}
    (hr : IsSymmetricTensor r) (ξ : Module.Dual F A) :
    rMinus r ξ = 0 ↔ ξ.comp (LinearMap.range (rMinus r)).subtype = 0 := by
  constructor
  · intro h; ext ⟨_, ⟨α, rfl⟩⟩; change ξ (rMinus r α) = 0
    rw [hr.apply_rMinus_symm ξ α, h, map_zero]
  · intro h
    refine eq_zero_of_dual_eq_zero (F := F) fun α => ?_
    rw [hr.apply_rMinus_symm α ξ]
    exact LinearMap.congr_fun h ⟨rMinus r α, ⟨α, rfl⟩⟩

private noncomputable def rMinusOnRangeEquiv {r : A ⊗[F] A} (hr : IsSymmetricTensor r) :
    Module.Dual F (LinearMap.range (rMinus r)) ≃ₗ[F] LinearMap.range (rMinus r) :=
  let H := LinearMap.range (rMinus r)
  let p := Classical.choose (exists_retraction H)
  let hp : ∀ x : H, p (H.subtype x) = x := Classical.choose_spec (exists_retraction H)
  let f : Module.Dual F H →ₗ[F] H :=
    { toFun := fun φ => ⟨rMinus r (φ.comp p), ⟨φ.comp p, rfl⟩⟩
      map_add' := fun φ₁ φ₂ => Subtype.ext (by
        have hcomp : (φ₁ + φ₂).comp p = φ₁.comp p + φ₂.comp p := by ext x; simp
        simp [hcomp])
      map_smul' := fun c φ => Subtype.ext (by
        have hcomp : (c • φ).comp p = c • (φ.comp p) := by ext x; simp
        simp [hcomp]) }
  LinearEquiv.ofBijective f
    ⟨fun φ₁ φ₂ h => by
      have h0 : rMinus r ((φ₁ - φ₂).comp p) = 0 := by
        have hv : rMinus r (φ₁.comp p) = rMinus r (φ₂.comp p) := congrArg Subtype.val h
        have hcomp : (φ₁ - φ₂).comp p = φ₁.comp p - φ₂.comp p := by ext x; simp
        rw [hcomp, map_sub, hv, sub_self]
      have hsub := (rMinus_eq_zero_iff_comp_subtype_eq_zero hr _).mp h0
      ext x
      have hx : (φ₁ - φ₂) (p (H.subtype x)) = 0 := LinearMap.congr_fun hsub x
      rw [hp x, LinearMap.sub_apply, sub_eq_zero] at hx; exact hx,
     fun y => by
      rcases y with ⟨v, ⟨ξ, hξ⟩⟩
      refine ⟨ξ.comp H.subtype, Subtype.ext ?_⟩
      change rMinus r ((ξ.comp H.subtype).comp p) = v
      rw [← hξ]
      have hdiff : ((ξ.comp H.subtype).comp p - ξ).comp H.subtype = 0 := by
        ext z; change ξ (H.subtype (p (H.subtype z))) - ξ (H.subtype z) = 0; rw [hp z, sub_self]
      exact sub_eq_zero.mp (by
        rw [← map_sub]; exact (rMinus_eq_zero_iff_comp_subtype_eq_zero hr _).mpr hdiff)⟩

private theorem rMinusOnRangeEquiv_comp_subtype {r : A ⊗[F] A} (hr : IsSymmetricTensor r)
    (ξ : Module.Dual F A) :
    (rMinusOnRangeEquiv hr (ξ.comp (LinearMap.range (rMinus r)).subtype) : A) = rMinus r ξ := by
  let H := LinearMap.range (rMinus r)
  let p := Classical.choose (exists_retraction H)
  let hp : ∀ x : H, p (H.subtype x) = x := Classical.choose_spec (exists_retraction H)
  change rMinus r ((ξ.comp H.subtype).comp p) = rMinus r ξ
  have hdiff : ((ξ.comp H.subtype).comp p - ξ).comp H.subtype = 0 := by
    ext z; change ξ (H.subtype (p (H.subtype z))) - ξ (H.subtype z) = 0; rw [hp z, sub_self]
  exact sub_eq_zero.mp (by
    rw [← map_sub]; exact (rMinus_eq_zero_iff_comp_subtype_eq_zero hr _).mpr hdiff)

/-- Canonical symmetric nondegenerate bilinear form `γ_r` on `H = range (rMinus r)` associated
to a symmetric 2-tensor `r`. -/
noncomputable def gammaOfSymmTensor {r : A ⊗[F] A} (hr : IsSymmetricTensor r) :
    LinearMap.BilinForm F (LinearMap.range (rMinus r)) :=
  (rMinusOnRangeEquiv hr).symm.toLinearMap

theorem gammaOfSymmTensor_apply_rMinus {r : A ⊗[F] A} (hr : IsSymmetricTensor r)
    (ξ : Module.Dual F A) (y : LinearMap.range (rMinus r)) :
    gammaOfSymmTensor hr ⟨rMinus r ξ, ⟨ξ, rfl⟩⟩ y = ξ y.1 := by
  have h : (⟨rMinus r ξ, ⟨ξ, rfl⟩⟩ : LinearMap.range (rMinus r)) =
      rMinusOnRangeEquiv hr (ξ.comp (LinearMap.range (rMinus r)).subtype) :=
    Subtype.ext (rMinusOnRangeEquiv_comp_subtype hr ξ).symm
  rw [h]
  change (rMinusOnRangeEquiv hr).symm
    (rMinusOnRangeEquiv hr (ξ.comp (LinearMap.range (rMinus r)).subtype)) y = ξ y.1
  simp

private theorem gammaOfSymmTensor_isSymm {r : A ⊗[F] A} (hr : IsSymmetricTensor r) :
    (gammaOfSymmTensor hr).IsSymm :=
  LinearMap.BilinForm.isSymm_def.mpr fun x y => by
    rcases x with ⟨_, ⟨ξ, rfl⟩⟩; rcases y with ⟨_, ⟨η, rfl⟩⟩
    rw [gammaOfSymmTensor_apply_rMinus, gammaOfSymmTensor_apply_rMinus]
    exact hr.apply_rMinus_symm ξ η

private theorem gammaOfSymmTensor_nondegenerate {r : A ⊗[F] A} (hr : IsSymmetricTensor r) :
    (gammaOfSymmTensor hr).Nondegenerate :=
  nondegenerate_of_symm_injective (gammaOfSymmTensor_isSymm hr)
    (rMinusOnRangeEquiv hr).symm.injective

private noncomputable def restrictedTensor {r : A ⊗[F] A} (hr : IsSymmetricTensor r) :
    LinearMap.range (rMinus r) ⊗[F] LinearMap.range (rMinus r) :=
  tensorOfLinearMap (Module.finBasis F (LinearMap.range (rMinus r)))
    (rMinusOnRangeEquiv hr).toLinearMap

private theorem rMinus_restrictedTensor {r : A ⊗[F] A} (hr : IsSymmetricTensor r) :
    rMinus (restrictedTensor hr) = (rMinusOnRangeEquiv hr).toLinearMap :=
  rMinus_tensorOfLinearMap _ _

private theorem map_restrictedTensor {r : A ⊗[F] A} (hr : IsSymmetricTensor r) :
    TensorProduct.map (LinearMap.range (rMinus r)).subtype
      (LinearMap.range (rMinus r)).subtype (restrictedTensor hr) = r := by
  apply rMinus_injective; ext ξ
  rw [rMinus_map, rMinus_restrictedTensor]
  exact rMinusOnRangeEquiv_comp_subtype hr ξ

private noncomputable def pushforwardInvTensor (H : Submodule F A) (γ : LinearMap.BilinForm F H)
    (hnd : γ.Nondegenerate) : A ⊗[F] A :=
  TensorProduct.map H.subtype H.subtype
    (tensorOfLinearMap (Module.finBasis F H) (bilinToDualEquiv γ hnd).symm.toLinearMap)

private theorem rMinus_pushforwardInvTensor (H : Submodule F A) (γ : LinearMap.BilinForm F H)
    (hnd : γ.Nondegenerate) (ξ : Module.Dual F A) :
    rMinus (pushforwardInvTensor H γ hnd) ξ =
      H.subtype ((bilinToDualEquiv γ hnd).symm (ξ.comp H.subtype)) := by
  change rMinus (TensorProduct.map H.subtype H.subtype _) ξ = _
  rw [rMinus_map, rMinus_tensorOfLinearMap]; rfl

private theorem range_rMinus_pushforwardInvTensor (H : Submodule F A)
    (γ : LinearMap.BilinForm F H) (hnd : γ.Nondegenerate) :
    LinearMap.range (rMinus (pushforwardInvTensor H γ hnd)) = H := by
  ext x
  refine ⟨fun ⟨ξ, hξ⟩ => hξ ▸ (rMinus_pushforwardInvTensor H γ hnd ξ ▸
    ((bilinToDualEquiv γ hnd).symm (ξ.comp H.subtype)).2), fun hx => ?_⟩
  obtain ⟨ξ, hξ⟩ := dualMap_subtype_surjective H (bilinToDualEquiv γ hnd ⟨x, hx⟩)
  refine ⟨ξ, ?_⟩
  rw [rMinus_pushforwardInvTensor]
  change ((bilinToDualEquiv γ hnd).symm (H.subtype.dualMap ξ) : A) = x
  rw [hξ, LinearEquiv.symm_apply_apply]

private theorem isSymmetricTensor_pushforwardInvTensor (H : Submodule F A)
    (γ : LinearMap.BilinForm F H) (hsym : γ.IsSymm) (hnd : γ.Nondegenerate) :
    IsSymmetricTensor (pushforwardInvTensor H γ hnd) :=
  isSymmetricTensor_map H.subtype
    ((isSymmetricTensor_tensorOfLinearMap_iff _ _).mpr (bilinToDualEquiv_symm_symm hsym hnd))

private theorem pushforwardInvTensor_gamma {r : A ⊗[F] A} (hr : IsSymmetricTensor r)
    (hnd : (gammaOfSymmTensor hr).Nondegenerate) :
    pushforwardInvTensor (LinearMap.range (rMinus r)) (gammaOfSymmTensor hr) hnd = r := by
  apply rMinus_injective; ext ξ
  rw [rMinus_pushforwardInvTensor]
  have hEq : bilinToDualEquiv (gammaOfSymmTensor hr) hnd = (rMinusOnRangeEquiv hr).symm := by
    ext x y; rfl
  have hsymm : (bilinToDualEquiv (gammaOfSymmTensor hr) hnd).symm = rMinusOnRangeEquiv hr := by
    rw [hEq, LinearEquiv.symm_symm]
  change ((bilinToDualEquiv (gammaOfSymmTensor hr) hnd).symm
    (ξ.comp (LinearMap.range (rMinus r)).subtype) : A) = rMinus r ξ
  rw [hsymm]
  exact rMinusOnRangeEquiv_comp_subtype hr ξ

private theorem gammaOfSymmTensor_pushforward (H : Submodule F A) (γ : LinearMap.BilinForm F H)
    (hnd : γ.Nondegenerate)
    (hr : IsSymmetricTensor (pushforwardInvTensor H γ hnd))
    (x y : A) (hx : x ∈ LinearMap.range (rMinus (pushforwardInvTensor H γ hnd)))
    (hy : y ∈ LinearMap.range (rMinus (pushforwardInvTensor H γ hnd))) :
    gammaOfSymmTensor hr ⟨x, hx⟩ ⟨y, hy⟩ =
      γ ⟨x, (range_rMinus_pushforwardInvTensor H γ hnd) ▸ hx⟩
        ⟨y, (range_rMinus_pushforwardInvTensor H γ hnd) ▸ hy⟩ := by
  rcases hx with ⟨ξ, hξ⟩
  have hx' : (⟨x, ⟨ξ, hξ⟩⟩ : LinearMap.range (rMinus (pushforwardInvTensor H γ hnd))) =
      ⟨rMinus (pushforwardInvTensor H γ hnd) ξ, ⟨ξ, rfl⟩⟩ := Subtype.ext hξ.symm
  rw [hx', gammaOfSymmTensor_apply_rMinus]
  have hval : (⟨x, (range_rMinus_pushforwardInvTensor H γ hnd) ▸ ⟨ξ, hξ⟩⟩ : H) =
      (bilinToDualEquiv γ hnd).symm (ξ.comp H.subtype) :=
    Subtype.ext (hξ.symm.trans (rMinus_pushforwardInvTensor H γ hnd ξ))
  rw [hval, gamma_bilinToDualEquiv_symm]; rfl

private noncomputable def type1ToData {mul : A →ₗ[F] A →ₗ[F] A} {u : A}
    (hLS : IsLeftSymmetric mul) (hu : u ∈ annihilator mul)
    (r : {r : A ⊗[F] A // IsType1SymmSol mul u r}) : Type1Data mul u :=
  let hr_symm := r.2.1; let hr_sol := r.2.2.1; let huH := r.2.2.2
  let H := LinearMap.range (rMinus r.1)
  let hclosed : ∀ x y : A, x ∈ H → y ∈ H → mul x y ∈ H := fun x y hx hy => by
    have hmem := mul_mem_range_rMinus_sup_span hr_symm hr_sol hx hy
    have hsup : H ⊔ Submodule.span F ({u} : Set A) = H :=
      sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huH))
    rwa [hsup] at hmem
  let mulH := subalgebraMul mul H hclosed
  let rH := restrictedTensor hr_symm
  have hrH_symm : IsSymmetricTensor rH :=
    (isSymmetricTensor_tensorOfLinearMap_iff _ _).mpr fun φ₁ φ₂ => by
      obtain ⟨ξ, rfl⟩ := dualMap_subtype_surjective H φ₁
      obtain ⟨η, rfl⟩ := dualMap_subtype_surjective H φ₂
      change ξ (rMinusOnRangeEquiv hr_symm (η.comp H.subtype) : A) =
        η (rMinusOnRangeEquiv hr_symm (ξ.comp H.subtype) : A)
      rw [rMinusOnRangeEquiv_comp_subtype, rMinusOnRangeEquiv_comp_subtype]
      exact hr_symm.apply_rMinus_symm ξ η
  have hrH_sol : genSEq mulH ⟨u, huH⟩ rH = 0 := by
    apply map_subtype_tensor3_injective H
    rw [map_zero, ← genSEq_map mulH mul ⟨u, huH⟩ u H.subtype (fun _ _ => rfl) rfl rH,
      map_restrictedTensor]
    exact hr_sol
  have hbij : Function.Bijective (rMinus rH) := by
    rw [rMinus_restrictedTensor]; exact (rMinusOnRangeEquiv hr_symm).bijective
  have huH_ann : (⟨u, huH⟩ : H) ∈ annihilator mulH :=
    mem_annihilator.mpr fun x =>
      ⟨Subtype.ext (mem_annihilator.mp hu x.1).1, Subtype.ext (mem_annihilator.mp hu x.1).2⟩
  have hGH := genHessian_of_nondegenerate_symm_genSEqSol
    (isLeftSymmetric_subalgebraMul hLS H hclosed) huH_ann hrH_symm hrH_sol hbij
  have hγeq : (LinearEquiv.ofBijective (rMinus rH) hbij).symm.toLinearMap =
      gammaOfSymmTensor hr_symm := by
    have h1 : LinearEquiv.ofBijective (rMinus rH) hbij = rMinusOnRangeEquiv hr_symm := by
      ext φ
      change (rMinus rH φ : A) = (rMinusOnRangeEquiv hr_symm φ : A)
      rw [rMinus_restrictedTensor]; rfl
    rw [h1]; rfl
  { H := H, u_mem := huH, mul_mem := hclosed, γ := gammaOfSymmTensor hr_symm
    isGenHessian := hγeq ▸ hGH }

private noncomputable def type1OfData {mul : A →ₗ[F] A →ₗ[F] A} {u : A}
    (d : Type1Data mul u) : {r : A ⊗[F] A // IsType1SymmSol mul u r} :=
  let hnd := (isGenHessianPreLie_iff.mp d.isGenHessian).2.2.2.1
  let hsym := (isGenHessianPreLie_iff.mp d.isGenHessian).2.2.1
  let r := pushforwardInvTensor d.H d.γ hnd
  have hsolH := genHessian_tensor_isSymmGenSEqSol d.isGenHessian (Module.finBasis F d.H)
  have hsol : genSEq mul u r = 0 := by
    change genSEq mul u (TensorProduct.map d.H.subtype d.H.subtype _) = 0
    rw [genSEq_map (subalgebraMul mul d.H d.mul_mem) mul ⟨u, d.u_mem⟩ u d.H.subtype
      (fun _ _ => rfl) rfl, hsolH.2, map_zero]
  ⟨r, isSymmetricTensor_pushforwardInvTensor d.H d.γ hsym hnd, hsol,
    by rw [range_rMinus_pushforwardInvTensor]; exact d.u_mem⟩

/-- Bijection between Type 1 symmetric solutions of the `u`-generalized `S`-equation and
`u`-generalized Hessian pre-Lie subalgebras `(H, mul|_H, γ, u)` of `A`. -/
noncomputable def type1Equiv {mul : A →ₗ[F] A →ₗ[F] A} {u : A}
    (hLS : IsLeftSymmetric mul) (hu : u ∈ annihilator mul) :
    {r : A ⊗[F] A // IsType1SymmSol mul u r} ≃ Type1Data mul u where
  toFun := type1ToData hLS hu
  invFun := type1OfData
  left_inv r := Subtype.ext (pushforwardInvTensor_gamma r.2.1 _)
  right_inv d := by
    have hnd := (isGenHessianPreLie_iff.mp d.isGenHessian).2.2.2.1
    exact Type1Data.ext (range_rMinus_pushforwardInvTensor d.H d.γ hnd)
      fun x y hx hy => gammaOfSymmTensor_pushforward d.H d.γ hnd _ x y hx hy

private noncomputable def type2ToData {mul : A →ₗ[F] A →ₗ[F] A} {u : A}
    (hLS : IsLeftSymmetric mul) (hu : u ∈ annihilator mul)
    (r : {r : A ⊗[F] A // IsType2SymmSol mul u r}) : Type2Data mul u :=
  let hr_symm := r.2.1; let hr_sol := r.2.2.1; let huH := r.2.2.2
  let H := LinearMap.range (rMinus r.1)
  let γ := gammaOfSymmTensor hr_symm
  have hshift : ∀ x y : H, mul x.1 y.1 + γ x y • u ∈ H := by
    rintro ⟨_, ⟨ξ, rfl⟩⟩ ⟨_, ⟨η, rfl⟩⟩
    have hRB := (genSEq_eq_zero_iff_isGenRelRotaBaxterCoreg mul u hr_symm).mp hr_sol ξ η
    have hγ := gammaOfSymmTensor_apply_rMinus hr_symm ξ ⟨rMinus r.1 η, ⟨η, rfl⟩⟩
    change mul (rMinus r.1 ξ) (rMinus r.1 η) +
      γ ⟨rMinus r.1 ξ, ⟨ξ, rfl⟩⟩ ⟨rMinus r.1 η, ⟨η, rfl⟩⟩ • u ∈ H
    rw [hγ, hRB, sub_add_cancel]
    exact Submodule.add_mem H ⟨_, rfl⟩ (Submodule.smul_mem H _ ⟨η, rfl⟩)
  let mulStar := shiftedMul mul u H γ hshift
  have hmain : ∀ x y z : H,
      (mulStar (mulStar x y) z - mulStar x (mulStar y z) -
        mulStar (mulStar y x) z + mulStar y (mulStar x z) : H).1 =
      (γ (mulStar x y) z - γ x (mulStar y z) - γ (mulStar y x) z + γ y (mulStar x z)) • u := by
    intro x y z
    have hL : ∀ a, mul u a = 0 := fun a => (mem_annihilator.mp hu a).1
    have hR : ∀ a, mul a u = 0 := fun a => (mem_annihilator.mp hu a).2
    have hls : mul (mul x.1 y.1) z.1 - mul x.1 (mul y.1 z.1) -
        mul (mul y.1 x.1) z.1 + mul y.1 (mul x.1 z.1) = 0 := by
      have h := (isLeftSymmetric_iff (mul := mul)).mp hLS x.1 y.1 z.1
      have h1 : mul (mul x.1 y.1) z.1 - mul x.1 (mul y.1 z.1) -
          mul (mul y.1 x.1) z.1 + mul y.1 (mul x.1 z.1) =
          (mul (mul x.1 y.1) z.1 - mul x.1 (mul y.1 z.1)) -
            (mul (mul y.1 x.1) z.1 - mul y.1 (mul x.1 z.1)) := by abel
      rw [h1, h, sub_self]
    simp only [Submodule.coe_add, Submodule.coe_sub, mulStar, shiftedMul_coe, map_add,
      LinearMap.add_apply, map_smul, LinearMap.smul_apply, hL, hR, smul_zero, add_zero]
    have h2 :
        mul (mul x.1 y.1) z.1 + γ (shiftedMul mul u H γ hshift x y) z • u -
          (mul x.1 (mul y.1 z.1) + γ x (shiftedMul mul u H γ hshift y z) • u) -
          (mul (mul y.1 x.1) z.1 + γ (shiftedMul mul u H γ hshift y x) z • u) +
          (mul y.1 (mul x.1 z.1) + γ y (shiftedMul mul u H γ hshift x z) • u) =
        (mul (mul x.1 y.1) z.1 - mul x.1 (mul y.1 z.1) -
          mul (mul y.1 x.1) z.1 + mul y.1 (mul x.1 z.1)) +
        (γ (shiftedMul mul u H γ hshift x y) z - γ x (shiftedMul mul u H γ hshift y z) -
          γ (shiftedMul mul u H γ hshift y x) z + γ y (shiftedMul mul u H γ hshift x z)) • u := by
      simp only [sub_smul, add_smul]; abel
    rw [h2, hls, zero_add]
  have hcoc : ∀ x y z : H,
      γ (mulStar x y) z - γ x (mulStar y z) - γ (mulStar y x) z + γ y (mulStar x z) = 0 := by
    intro x y z; by_contra hc
    have hmem : (γ (mulStar x y) z - γ x (mulStar y z) -
        γ (mulStar y x) z + γ y (mulStar x z)) • u ∈ H :=
      hmain x y z ▸ (mulStar (mulStar x y) z - mulStar x (mulStar y z) -
        mulStar (mulStar y x) z + mulStar y (mulStar x z)).2
    have hu_in := Submodule.smul_mem H
      (γ (mulStar x y) z - γ x (mulStar y z) - γ (mulStar y x) z + γ y (mulStar x z))⁻¹ hmem
    rw [inv_smul_smul₀ hc] at hu_in; exact huH hu_in
  have hLSStar : IsLeftSymmetric mulStar :=
    (isLeftSymmetric_iff (mul := mulStar)).mpr fun x y z => by
      have hz : mulStar (mulStar x y) z - mulStar x (mulStar y z) -
          mulStar (mulStar y x) z + mulStar y (mulStar x z) = 0 :=
        Subtype.ext (by rw [hmain x y z, hcoc x y z, zero_smul]; rfl)
      have h1 : mulStar (mulStar x y) z - mulStar x (mulStar y z) =
          (mulStar (mulStar x y) z - mulStar x (mulStar y z) -
            mulStar (mulStar y x) z + mulStar y (mulStar x z)) +
          (mulStar (mulStar y x) z - mulStar y (mulStar x z)) := by abel
      rw [h1, hz, zero_add]
  { H := H, u_not_mem := huH, γ := γ, shifted_mem := hshift
    isHessian := isHessianPreLie_iff.mpr
      ⟨hLSStar, gammaOfSymmTensor_isSymm hr_symm, gammaOfSymmTensor_nondegenerate hr_symm, hcoc⟩ }

private noncomputable def type2OfData {mul : A →ₗ[F] A →ₗ[F] A} {u : A}
    (d : Type2Data mul u) : {r : A ⊗[F] A // IsType2SymmSol mul u r} :=
  have hHess := isHessianPreLie_iff.mp d.isHessian
  let hsym := hHess.2.1; let hnd := hHess.2.2.1; let hcoc := hHess.2.2.2
  let mulStar := shiftedMul mul u d.H d.γ d.shifted_mem
  let r := pushforwardInvTensor d.H d.γ hnd
  have hr_symm : IsSymmetricTensor r :=
    isSymmetricTensor_pushforwardInvTensor d.H d.γ hsym hnd
  have hRB : IsGenRelRotaBaxterCoreg mul u (rMinus r) := fun ξ η => by
    let e := bilinToDualEquiv d.γ hnd
    let a : d.H := e.symm (ξ.comp d.H.subtype)
    let b : d.H := e.symm (η.comp d.H.subtype)
    have he : ∀ α z, d.γ (e.symm α) z = α z := gamma_bilinToDualEquiv_symm d.γ hnd
    have hξH : ∀ z : d.H, ξ z.1 = d.γ a z := fun z => (he (ξ.comp d.H.subtype) z).symm
    have hηH : ∀ z : d.H, η z.1 = d.γ b z := fun z => (he (η.comp d.H.subtype) z).symm
    have hmul_eq : ∀ x y : d.H, mul x.1 y.1 = (mulStar x y).1 - d.γ x y • u := fun x y => by
      simp [mulStar]
    have hcomm_eq : ∀ x y : d.H, commBracket mul x.1 y.1 = (commBracket mulStar x y).1 := by
      intro x y; rw [commBracket_apply, commBracket_apply, hmul_eq x y, hmul_eq y x, hsym.eq y x]
      simp only [Submodule.coe_sub]; abel
    rw [rMinus_pushforwardInvTensor, rMinus_pushforwardInvTensor, rMinus_pushforwardInvTensor]
    change mul a.1 b.1 =
      (e.symm ((coadjointOp mul a.1 η - rightDualOp mul b.1 ξ).comp d.H.subtype) : A) +
        ξ u • b.1 - ξ b.1 • u
    rw [hmul_eq a b, hξH b]
    have hH_eq : mulStar a b =
        e.symm ((coadjointOp mul a.1 η - rightDualOp mul b.1 ξ).comp d.H.subtype) +
          ξ u • b := by
      apply e.injective; ext z
      change d.γ (mulStar a b) z =
        d.γ (e.symm ((coadjointOp mul a.1 η - rightDualOp mul b.1 ξ).comp d.H.subtype) +
          ξ u • b) z
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, he,
        LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.sub_apply, coadjointOp_apply_apply,
        rightDualOp_apply_apply, hcomm_eq a z, hηH, hmul_eq z b, map_sub, hξH]
      rw [commBracket_apply, map_sub]
      rw [hsym.eq (mulStar a b) z, hsym.eq b (mulStar a z), hsym.eq b (mulStar z a), hsym.eq z b]
      linear_combination hcoc a z b
    have hcoe := congrArg Subtype.val hH_eq
    simp only [Submodule.coe_add, Submodule.coe_smul] at hcoe
    rw [hcoe]
  ⟨r, hr_symm, (genSEq_eq_zero_iff_isGenRelRotaBaxterCoreg mul u hr_symm).mpr hRB,
    by rw [range_rMinus_pushforwardInvTensor]; exact d.u_not_mem⟩

/-- Bijection between Type 2 symmetric solutions of the `u`-generalized `S`-equation and
`Type2Data mul u`. -/
noncomputable def type2Equiv {mul : A →ₗ[F] A →ₗ[F] A} {u : A}
    (hLS : IsLeftSymmetric mul) (hu : u ∈ annihilator mul) :
    {r : A ⊗[F] A // IsType2SymmSol mul u r} ≃ Type2Data mul u where
  toFun := type2ToData hLS hu
  invFun := type2OfData
  left_inv r := Subtype.ext (pushforwardInvTensor_gamma r.2.1 _)
  right_inv d := by
    have hHess := isHessianPreLie_iff.mp d.isHessian
    exact Type2Data.ext (range_rMinus_pushforwardInvTensor d.H d.γ hHess.2.2.1)
      fun x y hx hy => gammaOfSymmTensor_pushforward d.H d.γ hHess.2.2.1 _ x y hx hy

/-- Shift construction: given a classical symmetric `S`-equation solution `r = ∑ α_{ij} eᵢ ⊗ eⱼ`
with `u ∉ range (rMinus r)` and scalars `λ` solving `∑ₛ κ_{ij}^s λₛ = γ(eᵢ, eⱼ)`, the shifted
tensor `r_λ = ∑ α_{ij} (eᵢ + λᵢ u) ⊗ (eⱼ + λⱼ u)` is a Type 2 symmetric solution of
`genSEq mul u r_λ = 0`. -/
theorem shift_classical_to_type2 {ι : Type*} [Fintype ι]
    {mul : A →ₗ[F] A →ₗ[F] A} {u : A} {r : A ⊗[F] A}
    (hLS : IsLeftSymmetric mul) (hu : u ∈ annihilator mul)
    (hr_symm : IsSymmetricTensor r) (hr_cl : classicalSEq mul r = 0)
    (huH : u ∉ LinearMap.range (rMinus r))
    (e : Module.Basis ι F (LinearMap.range (rMinus r)))
    (α : ι → ι → F)
    (hr_eq : r = ∑ i : ι, ∑ j : ι, α i j • ((e i : A) ⊗ₜ[F] (e j : A)))
    (lam : ι → F)
    (hlam : ∀ i j : ι,
      ∑ s : ι,
        (e.repr ⟨mul (e i : A) (e j : A),
          mul_mem_range_rMinus_of_classicalSEq hr_symm hr_cl (e i).2 (e j).2⟩) s * lam s =
      gammaOfSymmTensor hr_symm (e i) (e j)) :
    IsType2SymmSol mul u
      (∑ i : ι, ∑ j : ι, α i j • (((e i : A) + lam i • u) ⊗ₜ[F] ((e j : A) + lam j • u))) := by
  classical
  let H := LinearMap.range (rMinus r)
  let γ := gammaOfSymmTensor hr_symm
  have hr_sol0 : genSEq mul 0 r = 0 := by rw [genSEq_zero]; exact hr_cl
  have hclosed : ∀ x y : A, x ∈ H → y ∈ H → mul x y ∈ H := fun x y hx hy =>
    mul_mem_range_rMinus_of_classicalSEq hr_symm hr_cl hx hy
  let mulH := subalgebraMul mul H hclosed
  let d1 := type1ToData hLS (Submodule.zero_mem _) ⟨r, hr_symm, hr_sol0, Submodule.zero_mem _⟩
  have hHessH : IsHessianPreLie mulH γ := by
    rcases isGenHessianPreLie_iff.mp d1.isGenHessian with ⟨hLSH, _, hsymH, hndH, hcocH⟩
    refine isHessianPreLie_iff.mpr ⟨hLSH, hsymH, hndH, fun x y z => ?_⟩
    have h0 := (isGenHessianCocycle_iff.mp hcocH) x y z
    change γ (mulH x y) z - γ x (mulH y z) - γ (mulH y x) z + γ y (mulH x z) -
      γ x 0 * γ y z + γ y 0 * γ x z = 0 at h0
    simpa using h0
  let φ : Module.Dual F H := e.constr F lam
  have hφ_e : ∀ i, φ (e i) = lam i := fun i => e.constr_basis F lam i
  have hφ_mul : ∀ x y : H, φ (mulH x y) = γ x y := fun x y => by
    rw [← e.sum_repr x, ← e.sum_repr y]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    conv_lhs => rw [← e.sum_repr (mulH (e i) (e j))]
    simp only [map_sum, map_smul, smul_eq_mul, hφ_e]
    exact hlam i j
  let Φ : H →ₗ[F] A := H.subtype + φ.smulRight u
  have hΦ_apply : ∀ x : H, Φ x = x.1 + φ x • u := fun _ => rfl
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hxu : x.1 = (-φ x) • u := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hx
    have hφ0 : φ x = 0 := by
      by_contra hne
      have hmem := Submodule.smul_mem H (-φ x)⁻¹ (hxu ▸ x.2)
      rw [inv_smul_smul₀ (neg_ne_zero.mpr hne)] at hmem; exact huH hmem
    exact Subtype.ext (by rw [hxu, hφ0, neg_zero, zero_smul]; rfl)
  let H' : Submodule F A := LinearMap.range Φ
  let eΦ : H ≃ₗ[F] H' := LinearEquiv.ofInjective Φ hΦ_inj
  have huH' : u ∉ H' := by
    rintro ⟨x, hx⟩
    have hx' : x.1 + φ x • u = u := hx
    have hsub : (1 - φ x) • u = x.1 := by
      rw [sub_smul, one_smul]; exact (eq_sub_of_add_eq hx').symm
    have h1 : 1 - φ x = 0 := by
      by_contra hne
      have hmem := Submodule.smul_mem H (1 - φ x)⁻¹ (hsub ▸ x.2)
      rw [inv_smul_smul₀ hne] at hmem; exact huH hmem
    have hφ1 : φ x = 1 := (sub_eq_zero.mp h1).symm
    have hx0 : x = 0 := Subtype.ext (by rw [← hsub, h1, zero_smul]; rfl)
    rw [hx0, map_zero] at hφ1; exact zero_ne_one hφ1
  let γ' : LinearMap.BilinForm F H' :=
    LinearMap.mk₂ F (fun a b => γ (eΦ.symm a) (eΦ.symm b))
      (fun _ _ _ => by simp) (fun _ _ _ => by simp)
      (fun _ _ _ => by simp) (fun _ _ _ => by simp)
  have hγ'_apply : ∀ x y : H, γ' (eΦ x) (eΦ y) = γ x y := fun x y => by simp [γ']
  have hΦ_mul : ∀ x y : H, mul (Φ x) (Φ y) + γ x y • u = Φ (mulH x y) := fun x y => by
    rw [hΦ_apply, hΦ_apply, hΦ_apply]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      (mem_annihilator.mp hu y.1).1, (mem_annihilator.mp hu x.1).2, (mem_annihilator.mp hu u).1,
      smul_zero, add_zero, hφ_mul]
    rfl
  have hshift' : ∀ a b : H', mul a.1 b.1 + γ' a b • u ∈ H' := fun a b => by
    obtain ⟨x, rfl⟩ := eΦ.surjective a; obtain ⟨y, rfl⟩ := eΦ.surjective b
    change mul (Φ x) (Φ y) + γ' (eΦ x) (eΦ y) • u ∈ H'
    rw [hγ'_apply, hΦ_mul]; exact ⟨mulH x y, rfl⟩
  let mulStar' := shiftedMul mul u H' γ' hshift'
  have hmulStar'_eq : ∀ x y : H, mulStar' (eΦ x) (eΦ y) = eΦ (mulH x y) := fun x y =>
    Subtype.ext (by change mul (Φ x) (Φ y) + γ' (eΦ x) (eΦ y) • u = Φ (mulH x y)
                    rw [hγ'_apply, hΦ_mul])
  have hHess' : IsHessianPreLie mulStar' γ' := by
    rcases isHessianPreLie_iff.mp hHessH with ⟨hLSH, hsymH, hndH, hcocH⟩
    have hsym' : γ'.IsSymm := LinearMap.BilinForm.isSymm_def.mpr fun a b =>
      hsymH.eq (eΦ.symm a) (eΦ.symm b)
    have hnd' : γ'.Nondegenerate := nondegenerate_of_symm_injective hsym' fun a b hab => by
      have h0 : eΦ.symm a - eΦ.symm b = 0 :=
        hndH.1 (eΦ.symm a - eΦ.symm b) fun y => by
          have := LinearMap.congr_fun hab (eΦ y)
          change γ (eΦ.symm a) (eΦ.symm (eΦ y)) = γ (eΦ.symm b) (eΦ.symm (eΦ y)) at this
          simp only [LinearEquiv.symm_apply_apply] at this
          simp [this]
      exact eΦ.symm.injective (sub_eq_zero.mp h0)
    refine isHessianPreLie_iff.mpr ⟨?_, hsym', hnd', ?_⟩
    · exact (isLeftSymmetric_iff (mul := mulStar')).mpr fun a b c => by
        obtain ⟨x, rfl⟩ := eΦ.surjective a; obtain ⟨y, rfl⟩ := eΦ.surjective b
        obtain ⟨z, rfl⟩ := eΦ.surjective c
        simp only [hmulStar'_eq, ← map_sub]
        exact congrArg eΦ ((isLeftSymmetric_iff (mul := mulH)).mp hLSH x y z)
    · intro a b c
      obtain ⟨x, rfl⟩ := eΦ.surjective a; obtain ⟨y, rfl⟩ := eΦ.surjective b
      obtain ⟨z, rfl⟩ := eΦ.surjective c
      simp only [hmulStar'_eq, hγ'_apply]; exact hcocH x y z
  let d2 : Type2Data mul u :=
    { H := H', u_not_mem := huH', γ := γ', shifted_mem := hshift', isHessian := hHess' }
  have hsol2 := (type2OfData d2).2
  suffices hteq :
      ∑ i : ι, ∑ j : ι, α i j • (((e i : A) + lam i • u) ⊗ₜ[F] ((e j : A) + lam j • u)) =
      (type2OfData d2).1 by rwa [hteq]
  let rH_sum : H ⊗[F] H := ∑ i : ι, ∑ j : ι, α i j • (e i ⊗ₜ[F] e j)
  have hrH_eq : rH_sum = restrictedTensor hr_symm := by
    apply map_subtype_tensor_injective H
    rw [map_restrictedTensor, hr_eq]
    simp only [rH_sum, map_sum, map_smul, TensorProduct.map_tmul, Submodule.coe_subtype]
  have hrLam_eq :
      ∑ i : ι, ∑ j : ι, α i j • (((e i : A) + lam i • u) ⊗ₜ[F] ((e j : A) + lam j • u)) =
      TensorProduct.map Φ Φ (restrictedTensor hr_symm) := by
    rw [← hrH_eq]
    simp only [rH_sum, map_sum, map_smul, TensorProduct.map_tmul, hΦ_apply, hφ_e]
  rw [hrLam_eq]
  apply rMinus_injective; ext ξ
  change rMinus (TensorProduct.map Φ Φ (restrictedTensor hr_symm)) ξ =
    rMinus (pushforwardInvTensor H' γ' (isHessianPreLie_iff.mp hHess').2.2.1) ξ
  rw [rMinus_map, rMinus_restrictedTensor, rMinus_pushforwardInvTensor]
  change (eΦ (rMinusOnRangeEquiv hr_symm (ξ.comp Φ)) : A) =
    (bilinToDualEquiv γ' (isHessianPreLie_iff.mp hHess').2.2.1).symm (ξ.comp H'.subtype)
  congr 1
  apply (bilinToDualEquiv γ' (isHessianPreLie_iff.mp hHess').2.2.1).injective
  rw [LinearEquiv.apply_symm_apply]; ext a
  obtain ⟨y, rfl⟩ := eΦ.surjective a
  change γ' (eΦ (rMinusOnRangeEquiv hr_symm (ξ.comp Φ))) (eΦ y) = ξ (eΦ y : A)
  rw [hγ'_apply]
  change (rMinusOnRangeEquiv hr_symm).symm (rMinusOnRangeEquiv hr_symm (ξ.comp Φ)) y = ξ (Φ y)
  simp

end TwoTypes

/-! ### 5. Explicit Examples (Examples 3.13 and 3.17) -/

section Examples

variable {F : Type*} [Field F]

/-- The 3D pre-Lie multiplication of Example 3.13 with `e₀ · e₁ = e₁ · e₀ = -e₂`. -/
def ex312Mul : (Fin 3 → F) →ₗ[F] (Fin 3 → F) →ₗ[F] (Fin 3 → F) :=
  LinearMap.mk₂ F (fun a b => ![0, 0, -(a 0 * b 1 + a 1 * b 0)])
    (fun _ _ _ => by ext i; fin_cases i <;> simp; ring)
    (fun _ _ _ => by ext i; fin_cases i <;> simp; ring)
    (fun _ _ _ => by ext i; fin_cases i <;> simp; ring)
    (fun _ _ _ => by ext i; fin_cases i <;> simp; ring)

/-- The annihilator element `u = e₂` of Example 3.13. -/
def ex312U : Fin 3 → F := ![0, 0, 1]

/-- The symmetric 2-tensor `r = e₀ ⊗ e₁ + e₁ ⊗ e₀` of Example 3.13. -/
noncomputable def ex312R : (Fin 3 → F) ⊗[F] (Fin 3 → F) :=
  Pi.basisFun F (Fin 3) 0 ⊗ₜ[F] Pi.basisFun F (Fin 3) 1 +
    Pi.basisFun F (Fin 3) 1 ⊗ₜ[F] Pi.basisFun F (Fin 3) 0

theorem ex312Mul_isLeftSymmetric : IsLeftSymmetric (ex312Mul (F := F)) :=
  (isLeftSymmetric_iff (mul := ex312Mul (F := F))).mpr fun x y z => by
    ext i; fin_cases i <;> simp [ex312Mul]

theorem ex312U_mem_annihilator : ex312U ∈ annihilator (ex312Mul (F := F)) :=
  mem_annihilator.mpr fun x =>
    ⟨by ext i; fin_cases i <;> simp [ex312Mul, ex312U],
     by ext i; fin_cases i <;> simp [ex312Mul, ex312U]⟩

/-- Example 3.13: `ex312R` is a Type 2 symmetric solution of `genSEq ex312Mul ex312U r = 0`,
and `range (rMinus ex312R)` is not closed under `ex312Mul`. -/
theorem ex312_isType2SymmSol :
    IsType2SymmSol (ex312Mul (F := F)) ex312U ex312R ∧
      ¬ (∀ x ∈ LinearMap.range (rMinus (ex312R (F := F))),
          ∀ y ∈ LinearMap.range (rMinus (ex312R (F := F))),
          ex312Mul x y ∈ LinearMap.range (rMinus (ex312R (F := F)))) := by
  let b := Pi.basisFun F (Fin 3)
  have hr_def : ex312R (F := F) = b 0 ⊗ₜ[F] b 1 + b 1 ⊗ₜ[F] b 0 := rfl
  have hr_symm : IsSymmetricTensor (ex312R (F := F)) := by
    rw [isSymmetricTensor_iff, hr_def, map_add]; exact add_comm _ _
  have h00 : ex312Mul (b 0) (b 0) = 0 := by ext i; fin_cases i <;> simp [ex312Mul, b]
  have h11 : ex312Mul (b 1) (b 1) = 0 := by ext i; fin_cases i <;> simp [ex312Mul, b]
  have h01 : ex312Mul (b 0) (b 1) = -ex312U := by ext i; fin_cases i <;> simp [ex312Mul, ex312U, b]
  have h10 : ex312Mul (b 1) (b 0) = -ex312U := by ext i; fin_cases i <;> simp [ex312Mul, ex312U, b]
  have hcomm : ∀ x y : Fin 3 → F, commBracket (ex312Mul (F := F)) x y = 0 := fun x y => by
    ext i; fin_cases i <;> simp [commBracket_apply, ex312Mul]; ring
  have hr_sol : genSEq (ex312Mul (F := F)) ex312U ex312R = 0 := by
    rw [genSEq_def, classicalSEq_def, hr_def]
    simp only [map_add, LinearMap.add_apply, classicalSEqBilin_tmul, uTerm_tmul,
      h00, h11, h01, h10, hcomm, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg, neg_zero, add_zero, zero_add]
    abel
  have hu_not_mem : ex312U ∉ LinearMap.range (rMinus (ex312R (F := F))) := by
    rintro ⟨ξ, hξ⟩
    have h2 := congrArg (fun v : Fin 3 → F => v 2) hξ
    simp [ex312R, ex312U] at h2
  refine ⟨⟨hr_symm, hr_sol, hu_not_mem⟩, fun hclosed => ?_⟩
  have hb0 : b 0 ∈ LinearMap.range (rMinus (ex312R (F := F))) :=
    ⟨b.dualBasis 1, by simp [ex312R, b]⟩
  have hb1 : b 1 ∈ LinearMap.range (rMinus (ex312R (F := F))) :=
    ⟨b.dualBasis 0, by simp [ex312R, b]⟩
  have hneg : -ex312U ∈ LinearMap.range (rMinus (ex312R (F := F))) :=
    h01 ▸ hclosed (b 0) hb0 (b 1) hb1
  exact hu_not_mem (by simpa using Submodule.neg_mem _ hneg)

/-- The 4D associative pre-Lie multiplication of Example 3.17. -/
def ex316Mul : (Fin 4 → F) →ₗ[F] (Fin 4 → F) →ₗ[F] (Fin 4 → F) :=
  LinearMap.mk₂ F
    (fun a b => ![a 0 * b 0, a 0 * b 1 + a 1 * b 0, a 0 * b 2 + a 1 * b 1 + a 2 * b 0, 0])
    (fun _ _ _ => by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ => by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ => by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ => by ext i; fin_cases i <;> simp <;> ring)

/-- The annihilator element `u = e₃` of Example 3.17. -/
def ex316U : Fin 4 → F := ![0, 0, 0, 1]

/-- The classical symmetric `S`-equation solution `r = e₀ ⊗ e₂ + e₁ ⊗ e₁ + e₂ ⊗ e₀`. -/
noncomputable def ex316R : (Fin 4 → F) ⊗[F] (Fin 4 → F) :=
  Pi.basisFun F (Fin 4) 0 ⊗ₜ[F] Pi.basisFun F (Fin 4) 2 +
    Pi.basisFun F (Fin 4) 1 ⊗ₜ[F] Pi.basisFun F (Fin 4) 1 +
    Pi.basisFun F (Fin 4) 2 ⊗ₜ[F] Pi.basisFun F (Fin 4) 0

/-- The shifted Type 2 solution `r_λ = e₀ ⊗ (e₂ + e₃) + e₁ ⊗ e₁ + (e₂ + e₃) ⊗ e₀`. -/
noncomputable def ex316RShift : (Fin 4 → F) ⊗[F] (Fin 4 → F) :=
  Pi.basisFun F (Fin 4) 0 ⊗ₜ[F] (Pi.basisFun F (Fin 4) 2 + ex316U) +
    Pi.basisFun F (Fin 4) 1 ⊗ₜ[F] Pi.basisFun F (Fin 4) 1 +
    (Pi.basisFun F (Fin 4) 2 + ex316U) ⊗ₜ[F] Pi.basisFun F (Fin 4) 0

theorem ex316Mul_isLeftSymmetric : IsLeftSymmetric (ex316Mul (F := F)) :=
  (isLeftSymmetric_iff (mul := ex316Mul (F := F))).mpr fun x y z => by
    ext i; fin_cases i <;> simp [ex316Mul] <;> ring

theorem ex316U_mem_annihilator : ex316U ∈ annihilator (ex316Mul (F := F)) :=
  mem_annihilator.mpr fun x =>
    ⟨by ext i; fin_cases i <;> simp [ex316Mul, ex316U],
     by ext i; fin_cases i <;> simp [ex316Mul, ex316U]⟩

/-- Example 3.17: `ex316R` is a classical symmetric `S`-equation solution, and shifting by
`λ = (0, 0, 1)` produces the Type 2 symmetric solution `ex316RShift`. -/
theorem ex316_rShift_isType2SymmSol :
    IsSymmetricTensor (ex316R (F := F)) ∧
      classicalSEq (ex316Mul (F := F)) ex316R = 0 ∧
      IsType2SymmSol (ex316Mul (F := F)) ex316U ex316RShift := by
  let b := Pi.basisFun F (Fin 4)
  have hr_symm : IsSymmetricTensor (ex316R (F := F)) := by
    rw [isSymmetricTensor_iff, ex316R, map_add, map_add]
    change b 2 ⊗ₜ[F] b 0 + b 1 ⊗ₜ[F] b 1 + b 0 ⊗ₜ[F] b 2 =
      b 0 ⊗ₜ[F] b 2 + b 1 ⊗ₜ[F] b 1 + b 2 ⊗ₜ[F] b 0
    abel
  have hcomm : ∀ x y : Fin 4 → F, commBracket (ex316Mul (F := F)) x y = 0 := fun x y => by
    ext i; fin_cases i <;> simp [commBracket_apply, ex316Mul] <;> ring
  have hr_cl : classicalSEq (ex316Mul (F := F)) ex316R = 0 := by
    rw [← genSEq_zero, genSEq_eq_zero_iff_isGenRelRotaBaxterCoreg _ _ hr_symm]
    intro ξ η
    have hT : ∀ α : Module.Dual F (Fin 4 → F),
        rMinus (ex316R (F := F)) α = ![α (b 2), α (b 1), α (b 0), 0] := fun α => by
      ext i; fin_cases i <;> simp [ex316R, b]
    have hξv : ∀ v : Fin 4 → F,
        ξ v = v 0 * ξ (b 0) + v 1 * ξ (b 1) + v 2 * ξ (b 2) + v 3 * ξ (b 3) := fun v => by
      conv_lhs => rw [← b.sum_repr v]
      simp [Fin.sum_univ_four, b]
    rw [hT, hT, hT]
    simp only [map_zero, zero_smul, smul_zero, add_zero, sub_zero, LinearMap.sub_apply,
      coadjointOp_apply_apply, rightDualOp_apply_apply, hcomm, neg_zero, zero_sub, neg_neg]
    ext i; fin_cases i
    · change ξ (b 2) * η (b 2) = ξ (ex316Mul (b 2) ![η (b 2), η (b 1), η (b 0), 0])
      rw [hξv (ex316Mul (b 2) _)]; simp [ex316Mul, b]; ring
    · change ξ (b 2) * η (b 1) + ξ (b 1) * η (b 2) =
        ξ (ex316Mul (b 1) ![η (b 2), η (b 1), η (b 0), 0])
      rw [hξv (ex316Mul (b 1) _)]; simp [ex316Mul, b]; ring
    · change ξ (b 2) * η (b 0) + ξ (b 1) * η (b 1) + ξ (b 0) * η (b 2) =
        ξ (ex316Mul (b 0) ![η (b 2), η (b 1), η (b 0), 0])
      rw [hξv (ex316Mul (b 0) _)]; simp [ex316Mul, b]; ring
    · simp [ex316Mul]
  have hmemH : ∀ x : Fin 4 → F, x ∈ LinearMap.range (rMinus (ex316R (F := F))) ↔ x 3 = 0 := by
    intro x
    refine ⟨fun ⟨ξ, hξ⟩ => hξ ▸ by simp [ex316R], fun hx3 =>
      ⟨x 2 • b.dualBasis 0 + x 1 • b.dualBasis 1 + x 0 • b.dualBasis 2,
        by ext i; fin_cases i <;> simp [ex316R, b, hx3]⟩⟩
  have huH : ex316U ∉ LinearMap.range (rMinus (ex316R (F := F))) := by
    rw [hmemH]; simp [ex316U]
  let H := LinearMap.range (rMinus (ex316R (F := F)))
  let v : Fin 3 → H := fun i => ⟨b i.castSucc, (hmemH _).mpr (by fin_cases i <;> simp [b])⟩
  let eH : Module.Basis (Fin 3) F H := Module.Basis.mk (v := v)
    (by
      rw [Fintype.linearIndependent_iff]; intro g hg i
      have hval := congrArg (fun w : H => w.1 i.castSucc) hg
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at hval
      fin_cases i <;> simpa [Fin.sum_univ_three, v, b] using hval)
    (by
      intro ⟨x, hx⟩ _
      have hcomb : (⟨x, hx⟩ : H) = x 0 • v 0 + x 1 • v 1 + x 2 • v 2 :=
        Subtype.ext (by ext i; fin_cases i <;> simp [v, b, (hmemH x).mp hx])
      rw [hcomb]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))
  have heH : ∀ i : Fin 3, (eH i : Fin 4 → F) = b i.castSucc := fun i => by simp [eH, v]
  let α : Fin 3 → Fin 3 → F := fun i j =>
    if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 0) then 1 else 0
  let lam : Fin 3 → F := ![0, 0, 1]
  have hr_eq : ex316R =
      ∑ i : Fin 3, ∑ j : Fin 3, α i j • ((eH i : Fin 4 → F) ⊗ₜ[F] (eH j : Fin 4 → F)) := by
    simp [Fin.sum_univ_three, α, heH, ex316R, b]
  have hshift_eq :
      ∑ i : Fin 3, ∑ j : Fin 3,
        α i j • (((eH i : Fin 4 → F) + lam i • ex316U) ⊗ₜ[F]
          ((eH j : Fin 4 → F) + lam j • ex316U)) = ex316RShift := by
    simp [Fin.sum_univ_three, α, lam, heH, ex316RShift, b]
  have hrepr : ∀ x : H, ∀ s : Fin 3, eH.repr x s = x.1 s.castSucc := fun x s => by
    have hsum := congrArg (fun w : H => w.1 s.castSucc) (eH.sum_repr x)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, heH] at hsum
    fin_cases s <;> simpa [Fin.sum_univ_three, b] using hsum
  have hγ_eH : ∀ i j : Fin 3, gammaOfSymmTensor hr_symm (eH i) (eH j) = α i j := fun i j => by
    have h1 : ∀ k : Fin 3, eH k =
        ⟨rMinus (ex316R (F := F)) (b.dualBasis (Fin.rev k).castSucc),
          ⟨b.dualBasis (Fin.rev k).castSucc, rfl⟩⟩ := fun k =>
      Subtype.ext (by rw [heH]; fin_cases k <;> (ext m; fin_cases m <;> simp [ex316R, b]))
    rw [h1 i, gammaOfSymmTensor_apply_rMinus, heH]
    fin_cases i <;> fin_cases j <;> simp [α, b]
  have hlam : ∀ i j : Fin 3,
      ∑ s : Fin 3, (eH.repr ⟨ex316Mul (eH i : Fin 4 → F) (eH j : Fin 4 → F),
        mul_mem_range_rMinus_of_classicalSEq hr_symm hr_cl (eH i).2 (eH j).2⟩) s * lam s =
      gammaOfSymmTensor hr_symm (eH i) (eH j) := fun i j => by
    rw [hγ_eH]
    simp only [Fin.sum_univ_three, hrepr, heH, lam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, mul_zero, zero_add]
    fin_cases i <;> fin_cases j <;> simp [ex316Mul, α, b]
  have htype2 := shift_classical_to_type2 ex316Mul_isLeftSymmetric ex316U_mem_annihilator
    hr_symm hr_cl huH eH α hr_eq lam hlam
  rw [hshift_eq] at htype2
  exact ⟨hr_symm, hr_cl, htype2⟩

end Examples

end Papers.arxiv_2606_04041
