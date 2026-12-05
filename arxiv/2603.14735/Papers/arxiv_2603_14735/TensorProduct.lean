module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lamei Yuan, Hao Fang, "On transposed
   Poisson conformal algebras", arXiv:2603.14735 (v1), https://arxiv.org/abs/2603.14735v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14735.Identities
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Tactic.Abel

/-!
# Tensor Product Transposed Poisson Conformal Algebras

This module formalizes the tensor product construction for transposed Poisson conformal algebras
on the `R[∂]`-module tensor product `L₁ ⊗[R[X]] L₂` over any commutative ring `R`, proving
commutativity, associativity, the transposed conformal Leibniz rule unconditionally, skew-symmetry,
and (under `[Invertible (2 : R)]`) the Jacobi identity and full transposed Poisson conformal
algebra theorem, together with a nontrivial rank-`1` Virasoro tensor product witness.

## Main declarations

- `polyModuleTensor`, `polyModuleTensor_def`, `polyModuleTensor_single`, `span_pure_tmul`:
  `R[∂]`-bilinear spectral tensor map `L₁[λ] →ₗ[R[X]] L₂[λ] →ₗ[R[X]] (L₁ ⊗[R[X]] L₂)[λ]` and
  pure-tensor spanning of `L₁ ⊗[R[X]] L₂`.
- `tensorConformalProd`, `tensorConformalBracket`, `tensorConformalProd_op`: tensor product
  conformal `λ`-product and conformal `λ`-bracket on `L₁ ⊗[R[X]] L₂`.
- `isCommutative_tensorConformalProd`, `isSkewSymmetric_tensorConformalBracket`,
  `isAssociative_tensorConformalProd`, `isCommAssociative_tensorConformalProd`,
  `isTransposedConformalLeibniz_tensorProduct`: conformal algebra axioms and transposed conformal
  Leibniz compatibility over an arbitrary commutative ring `R`.
- `isLieConformal_tensorConformalBracket`, `isTPCA_tensorProduct`: Lie conformal Jacobi identity
  and tensor product transposed Poisson conformal algebra theorem over `[CommRing R]` with
  `[Invertible (2 : R)]`.
- `tensorConformalProd_mkRank1_one_ne_zero`, `tensorConformalBracket_mkRank1_virasoro_ne_zero`:
  non-degeneracy witnesses on `R[X] ⊗[R[X]] R[X]` for the rank-`1` Virasoro TPCA over any
  nontrivial commutative ring `R`.

## Source correspondence

* `TpCa.tex` (`arXiv:2603.14735v1`, Section 3.3):
  - Theorem 3.6 (lines 522--654): `polyModuleTensor`, `tensorConformalProd`,
    `tensorConformalBracket`, `isCommutative_tensorConformalProd`,
    `isSkewSymmetric_tensorConformalBracket`, `isAssociative_tensorConformalProd`,
    `isCommAssociative_tensorConformalProd`, `isTransposedConformalLeibniz_tensorProduct`,
    `isLieConformal_tensorConformalBracket`, `isTPCA_tensorProduct`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_14735

open Polynomial ConformalAlgebra
open scoped TensorProduct

/-! ### 1. Bilinear Polynomial-Module Tensor Map on `L₁ ⊗[R[X]] L₂` -/

section TensorProductTPCA

section PolyModuleTensor

variable {R L₁ L₂ : Type*} [CommRing R]
  [AddCommGroup L₁] [Module R[X] L₁] [AddCommGroup L₂] [Module R[X] L₂]

/-- The `R[∂]`-bilinear polynomial-module tensor product
`(L₁[λ]) →ₗ[R[X]] (L₂[λ]) →ₗ[R[X]] (L₁ ⊗[R[X]] L₂)[λ]` sending `λ^m x₁` and `λ^n x₂` to
`λ^{m + n} (x₁ ⊗ₜ x₂)`. -/
def polyModuleTensor :
    PolynomialModule R[X] L₁ →ₗ[R[X]]
      PolynomialModule R[X] L₂ →ₗ[R[X]]
        PolynomialModule R[X] (L₁ ⊗[R[X]] L₂) :=
  (Finsupp.lsum R[X] fun m ↦
    (Finsupp.lsum R[X] fun n ↦
      ((TensorProduct.mk R[X] L₁ L₂).compr₂
        (PolynomialModule.lsingle R[X] (m + n))).flip).flip).compl₁₂
    (PolynomialModule.coeffLinearEquiv R[X] R[X]).toLinearMap
    (PolynomialModule.coeffLinearEquiv R[X] R[X]).toLinearMap

/-- Definitional characterization of `polyModuleTensor` on monomials. -/
theorem polyModuleTensor_def (m n : ℕ) (x₁ : L₁) (x₂ : L₂) :
    polyModuleTensor (PolynomialModule.single R[X] m x₁) (PolynomialModule.single R[X] n x₂) =
      PolynomialModule.single R[X] (m + n) (x₁ ⊗ₜ[R[X]] x₂) := by
  simp [polyModuleTensor, PolynomialModule.lsingle]

/-- Evaluation of `polyModuleTensor` on `single m x₁` and `single n x₂`. -/
@[simp, grind =]
theorem polyModuleTensor_single (m n : ℕ) (x₁ : L₁) (x₂ : L₂) :
    polyModuleTensor (PolynomialModule.single R[X] m x₁) (PolynomialModule.single R[X] n x₂) =
      PolynomialModule.single R[X] (m + n) (x₁ ⊗ₜ[R[X]] x₂) :=
  polyModuleTensor_def m n x₁ x₂

private lemma polyModuleTensor_smul_left (f : R[X][X]) (p₁ : PolynomialModule R[X] L₁)
    (p₂ : PolynomialModule R[X] L₂) :
    polyModuleTensor (f • p₁) p₂ = f • polyModuleTensor p₁ p₂ := by
  refine Polynomial.induction_on' f
    (fun _ _ hf₁ hf₂ ↦ by simp only [add_smul, map_add, LinearMap.add_apply, hf₁, hf₂])
    fun k P ↦ ?_
  refine PolynomialModule.induction_linear p₁ (by simp)
    (fun _ _ hu hv ↦ by simp only [smul_add, map_add, LinearMap.add_apply, hu, hv]) fun m x₁ ↦ ?_
  refine PolynomialModule.induction_linear p₂ (by simp)
    (fun _ _ hu hv ↦ by simp only [map_add, smul_add, hu, hv]) fun n x₂ ↦ ?_
  rw [PolynomialModule.monomial_smul_single, polyModuleTensor_single, polyModuleTensor_single,
    PolynomialModule.monomial_smul_single, add_assoc, TensorProduct.smul_tmul']

private lemma polyModuleTensor_smul_right (f : R[X][X]) (p₁ : PolynomialModule R[X] L₁)
    (p₂ : PolynomialModule R[X] L₂) :
    polyModuleTensor p₁ (f • p₂) = f • polyModuleTensor p₁ p₂ := by
  refine Polynomial.induction_on' f
    (fun _ _ hf₁ hf₂ ↦ by simp only [add_smul, map_add, hf₁, hf₂]) fun k P ↦ ?_
  refine PolynomialModule.induction_linear p₁ (by simp)
    (fun _ _ hu hv ↦ by simp only [map_add, LinearMap.add_apply, smul_add, hu, hv]) fun m x₁ ↦ ?_
  refine PolynomialModule.induction_linear p₂ (by simp)
    (fun _ _ hu hv ↦ by simp only [smul_add, map_add, hu, hv]) fun n x₂ ↦ ?_
  rw [PolynomialModule.monomial_smul_single, polyModuleTensor_single, polyModuleTensor_single,
    PolynomialModule.monomial_smul_single, add_left_comm, ← TensorProduct.smul_tmul,
    TensorProduct.smul_tmul']

private lemma polyModuleTensor_comp (p : R[X][X]) (p₁ : PolynomialModule R[X] L₁)
    (p₂ : PolynomialModule R[X] L₂) :
    polyModuleTensor (PolynomialModule.comp p p₁) (PolynomialModule.comp p p₂) =
      PolynomialModule.comp p (polyModuleTensor p₁ p₂) := by
  refine PolynomialModule.induction_linear p₁ (by simp)
    (fun _ _ hu hv ↦ by simp only [map_add, LinearMap.add_apply, hu, hv]) fun m x₁ ↦ ?_
  refine PolynomialModule.induction_linear p₂ (by simp)
    (fun _ _ hu hv ↦ by simp only [map_add, hu, hv]) fun n x₂ ↦ ?_
  rw [PolynomialModule.comp_single, PolynomialModule.comp_single, polyModuleTensor_smul_left,
    polyModuleTensor_smul_right, polyModuleTensor_single, add_zero, ← mul_smul, ← pow_add,
    polyModuleTensor_single, PolynomialModule.comp_single]

/-- Pure tensors `a₁ ⊗ₜ a₂` span `L₁ ⊗[R[X]] L₂` over `R[X]`. -/
theorem span_pure_tmul :
    Submodule.span R[X] {u : L₁ ⊗[R[X]] L₂ | ∃ (a₁ : L₁) (a₂ : L₂), a₁ ⊗ₜ[R[X]] a₂ = u} = ⊤ :=
  top_unique fun u _ ↦ TensorProduct.inductionOn u
    (fun a₁ a₂ ↦ Submodule.subset_span ⟨a₁, a₂, rfl⟩) (fun _ _ hx hy ↦ add_mem hx hy)

end PolyModuleTensor

/-! ### 2. Tensor Product Conformal Operations and Associativity/Leibniz Axioms -/

section PolyTwistHelper

@[ext]
private structure PolyTwist {R : Type*} [CommRing R] (θ : R[X][X]) (W : Type*) where
  val : W

section PolyTwistInstances

variable {R : Type*} [CommRing R] {θ : R[X][X]} {W : Type*} [AddCommGroup W]

private instance : Zero (PolyTwist θ W) := ⟨⟨0⟩⟩
private instance : Add (PolyTwist θ W) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
private instance : Neg (PolyTwist θ W) := ⟨fun x ↦ ⟨-x.val⟩⟩
private instance : Sub (PolyTwist θ W) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
private instance : SMul ℕ (PolyTwist θ W) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
private instance : SMul ℤ (PolyTwist θ W) := ⟨fun z x ↦ ⟨z • x.val⟩⟩

@[simp] private lemma PolyTwist.val_zero : (0 : PolyTwist θ W).val = 0 := rfl
@[simp] private lemma PolyTwist.val_add (x y : PolyTwist θ W) : (x + y).val = x.val + y.val := rfl
@[simp] private lemma PolyTwist.val_neg (x : PolyTwist θ W) : (-x).val = -x.val := rfl
@[simp] private lemma PolyTwist.val_sub (x y : PolyTwist θ W) : (x - y).val = x.val - y.val := rfl
@[simp] private lemma PolyTwist.val_nsmul (n : ℕ) (x : PolyTwist θ W) : (n • x).val = n • x.val :=
  rfl
@[simp] private lemma PolyTwist.val_zsmul (z : ℤ) (x : PolyTwist θ W) : (z • x).val = z • x.val :=
  rfl

private instance : AddCommGroup (PolyTwist θ W) where
  add_assoc _ _ _ := by ext; simp [add_assoc]
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  nsmul n x := n • x
  nsmul_zero _ := by ext; simp
  nsmul_succ _ _ := by ext; simp [succ_nsmul]
  zsmul z x := z • x
  zsmul_zero' _ := by ext; simp
  zsmul_succ' _ _ := by ext; simp [Nat.cast_add, add_smul]
  zsmul_neg' _ _ := by ext; simp [Nat.succ_eq_add_one, Nat.cast_add, add_smul]
  neg_add_cancel _ := by ext; simp
  sub_eq_add_neg _ _ := by ext; simp [sub_eq_add_neg]
  add_comm _ _ := by ext; simp [add_comm]

private instance [Module R W] : SMul R (PolyTwist θ W) := ⟨fun r x ↦ ⟨r • x.val⟩⟩
@[simp] private lemma PolyTwist.val_smul_base [Module R W] (r : R) (x : PolyTwist θ W) :
    (r • x).val = r • x.val := rfl

private instance [Module R W] : Module R (PolyTwist θ W) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_smul]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp [smul_add]
  add_smul _ _ _ := by ext; simp [add_smul]
  zero_smul _ := by ext; simp

private instance [Module R[X][X] W] : SMul R[X] (PolyTwist θ W) :=
  ⟨fun P x ↦ ⟨(P.aeval θ) • x.val⟩⟩
@[simp] private lemma PolyTwist.val_smul_poly [Module R[X][X] W] (P : R[X]) (x : PolyTwist θ W) :
    (P • x).val = (P.aeval θ) • x.val := rfl

private instance [Module R[X][X] W] : Module R[X] (PolyTwist θ W) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_smul]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp [smul_add]
  add_smul _ _ _ := by ext; simp [add_smul]
  zero_smul _ := by ext; simp

private instance [Module R W] [Module R[X][X] W] [IsScalarTower R R[X][X] W] :
    IsScalarTower R R[X] (PolyTwist θ W) where
  smul_assoc r P x := by
    ext; simp only [PolyTwist.val_smul_poly, PolyTwist.val_smul_base]
    have hr : r • P = C r * P := by rw [Algebra.smul_def]; rfl
    rw [hr, map_mul, Polynomial.aeval_C, mul_smul, IsScalarTower.algebraMap_smul]

end PolyTwistInstances

private def unPolyTwist {R : Type*} [CommRing R] (θ : R[X][X]) (W : Type*) [AddCommGroup W]
    [Module R W] : PolyTwist θ W →ₗ[R] W :=
  ⟨⟨PolyTwist.val, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

end PolyTwistHelper

section TensorConformalDefs

variable {R L₁ L₂ : Type*} [CommRing R]
  [AddCommGroup L₁] [Module R L₁] [Module R[X] L₁] [IsScalarTower R R[X] L₁]
  [AddCommGroup L₂] [Module R L₂] [Module R[X] L₂] [IsScalarTower R R[X] L₂]

private def tensorRightPoly (c₁ : ConformalProd R L₁) (c₂ : ConformalProd R L₂) (a₁ : L₁)
    (a₂ : L₂) :
    (L₁ ⊗[R[X]] L₂) →ₗ[R[X]]
      PolyTwist (C (X : R[X]) + X) (PolynomialModule R[X] (L₁ ⊗[R[X]] L₂)) :=
  TensorProduct.lift <| LinearMap.mk₂ R[X]
    (fun b₁ b₂ ↦ ⟨polyModuleTensor (c₁ a₁ b₁) (c₂ a₂ b₂)⟩)
    (fun _ _ _ ↦ by ext; simp [map_add])
    (fun Q b₁ b₂ ↦ by ext; simp [c₁.map_poly_right, polyModuleTensor_smul_left])
    (fun _ _ _ ↦ by ext; simp [map_add])
    (fun Q b₁ b₂ ↦ by ext; simp [c₂.map_poly_right, polyModuleTensor_smul_right])

private def tensorRightLift (c₁ : ConformalProd R L₁) (c₂ : ConformalProd R L₂) (a₁ : L₁)
    (a₂ : L₂) :
    (L₁ ⊗[R[X]] L₂) →ₗ[R] PolynomialModule R[X] (L₁ ⊗[R[X]] L₂) :=
  (unPolyTwist (C (X : R[X]) + X) _).comp ((tensorRightPoly c₁ c₂ a₁ a₂).restrictScalars R)

@[simp]
private lemma tensorRightLift_tmul (c₁ : ConformalProd R L₁) (c₂ : ConformalProd R L₂)
    (a₁ b₁ : L₁) (a₂ b₂ : L₂) :
    tensorRightLift c₁ c₂ a₁ a₂ (b₁ ⊗ₜ[R[X]] b₂) = polyModuleTensor (c₁ a₁ b₁) (c₂ a₂ b₂) := rfl

private lemma tensorRightLift_partial_right (c₁ : ConformalProd R L₁) (c₂ : ConformalProd R L₂)
    (a₁ : L₁) (a₂ : L₂) (v : L₁ ⊗[R[X]] L₂) :
    tensorRightLift c₁ c₂ a₁ a₂ ((X : R[X]) • v) =
      (C (X : R[X]) + X : R[X][X]) • tensorRightLift c₁ c₂ a₁ a₂ v := by
  have h := congrArg PolyTwist.val ((tensorRightPoly c₁ c₂ a₁ a₂).map_smul (X : R[X]) v)
  dsimp [tensorRightLift, unPolyTwist]
  rwa [PolyTwist.val_smul_poly, Polynomial.aeval_X] at h

private lemma tensorRightLift_add_left₁ (c₁ : ConformalProd R L₁) (c₂ : ConformalProd R L₂)
    (a₁ a₁' : L₁) (a₂ : L₂) (v : L₁ ⊗[R[X]] L₂) :
    tensorRightLift c₁ c₂ (a₁ + a₁') a₂ v =
      tensorRightLift c₁ c₂ a₁ a₂ v + tensorRightLift c₁ c₂ a₁' a₂ v :=
  TensorProduct.inductionOn v
    (fun b₁ b₂ ↦ by
      rw [tensorRightLift_tmul, tensorRightLift_tmul, tensorRightLift_tmul, c₁.map_add_left,
        map_add, LinearMap.add_apply])
    (fun _ _ hx hy ↦ by rw [map_add, map_add, map_add, hx, hy]; abel)

private lemma tensorRightLift_add_left₂ (c₁ : ConformalProd R L₁) (c₂ : ConformalProd R L₂)
    (a₁ : L₁) (a₂ a₂' : L₂) (v : L₁ ⊗[R[X]] L₂) :
    tensorRightLift c₁ c₂ a₁ (a₂ + a₂') v =
      tensorRightLift c₁ c₂ a₁ a₂ v + tensorRightLift c₁ c₂ a₁ a₂' v :=
  TensorProduct.inductionOn v
    (fun b₁ b₂ ↦ by
      rw [tensorRightLift_tmul, tensorRightLift_tmul, tensorRightLift_tmul, c₂.map_add_left,
        map_add])
    (fun _ _ hx hy ↦ by rw [map_add, map_add, map_add, hx, hy]; abel)

private lemma tensorRightLift_poly_left₁ (c₁ : ConformalProd R L₁) (c₂ : ConformalProd R L₂)
    (P : R[X]) (a₁ : L₁) (a₂ : L₂) (v : L₁ ⊗[R[X]] L₂) :
    tensorRightLift c₁ c₂ (P • a₁) a₂ v =
      (P.aeval (-(X : R[X][X]))) • tensorRightLift c₁ c₂ a₁ a₂ v :=
  TensorProduct.inductionOn v
    (fun b₁ b₂ ↦ by rw [tensorRightLift_tmul, tensorRightLift_tmul, c₁.map_poly_left,
      polyModuleTensor_smul_left])
    (fun _ _ hx hy ↦ by simp only [map_add, smul_add, hx, hy])

private lemma tensorRightLift_poly_left₂ (c₁ : ConformalProd R L₁) (c₂ : ConformalProd R L₂)
    (P : R[X]) (a₁ : L₁) (a₂ : L₂) (v : L₁ ⊗[R[X]] L₂) :
    tensorRightLift c₁ c₂ a₁ (P • a₂) v =
      (P.aeval (-(X : R[X][X]))) • tensorRightLift c₁ c₂ a₁ a₂ v :=
  TensorProduct.inductionOn v
    (fun b₁ b₂ ↦ by rw [tensorRightLift_tmul, tensorRightLift_tmul, c₂.map_poly_left,
      polyModuleTensor_smul_right])
    (fun _ _ hx hy ↦ by simp only [map_add, smul_add, hx, hy])

private def tensorLeftPoly (c₁ : ConformalProd R L₁) (c₂ : ConformalProd R L₂)
    (v : L₁ ⊗[R[X]] L₂) :
    (L₁ ⊗[R[X]] L₂) →ₗ[R[X]]
      PolyTwist (-(X : R[X][X])) (PolynomialModule R[X] (L₁ ⊗[R[X]] L₂)) :=
  TensorProduct.lift <| LinearMap.mk₂ R[X]
    (fun a₁ a₂ ↦ ⟨tensorRightLift c₁ c₂ a₁ a₂ v⟩)
    (fun a₁ a₁' a₂ ↦ PolyTwist.ext (tensorRightLift_add_left₁ c₁ c₂ a₁ a₁' a₂ v))
    (fun P a₁ a₂ ↦ PolyTwist.ext (tensorRightLift_poly_left₁ c₁ c₂ P a₁ a₂ v))
    (fun a₁ a₂ a₂' ↦ PolyTwist.ext (tensorRightLift_add_left₂ c₁ c₂ a₁ a₂ a₂' v))
    (fun P a₁ a₂ ↦ PolyTwist.ext (tensorRightLift_poly_left₂ c₁ c₂ P a₁ a₂ v))

private def tensorLeftLift (c₁ : ConformalProd R L₁) (c₂ : ConformalProd R L₂)
    (v : L₁ ⊗[R[X]] L₂) :
    (L₁ ⊗[R[X]] L₂) →ₗ[R] PolynomialModule R[X] (L₁ ⊗[R[X]] L₂) :=
  (unPolyTwist (-(X : R[X][X])) _).comp ((tensorLeftPoly c₁ c₂ v).restrictScalars R)

@[simp]
private lemma tensorLeftLift_tmul (c₁ : ConformalProd R L₁) (c₂ : ConformalProd R L₂)
    (v : L₁ ⊗[R[X]] L₂) (a₁ : L₁) (a₂ : L₂) :
    tensorLeftLift c₁ c₂ v (a₁ ⊗ₜ[R[X]] a₂) = tensorRightLift c₁ c₂ a₁ a₂ v := rfl

private lemma tensorLeftLift_partial_left (c₁ : ConformalProd R L₁) (c₂ : ConformalProd R L₂)
    (v u : L₁ ⊗[R[X]] L₂) :
    tensorLeftLift c₁ c₂ v ((X : R[X]) • u) = -(X : R[X][X]) • tensorLeftLift c₁ c₂ v u := by
  have h := congrArg PolyTwist.val ((tensorLeftPoly c₁ c₂ v).map_smul (X : R[X]) u)
  dsimp [tensorLeftLift, unPolyTwist]
  rwa [PolyTwist.val_smul_poly, Polynomial.aeval_X] at h

private lemma tensorLeftLift_add_right (c₁ : ConformalProd R L₁) (c₂ : ConformalProd R L₂)
    (v₁ v₂ u : L₁ ⊗[R[X]] L₂) :
    tensorLeftLift c₁ c₂ (v₁ + v₂) u =
      tensorLeftLift c₁ c₂ v₁ u + tensorLeftLift c₁ c₂ v₂ u :=
  TensorProduct.inductionOn u
    (fun a₁ a₂ ↦ by
      rw [tensorLeftLift_tmul, tensorLeftLift_tmul, tensorLeftLift_tmul, map_add])
    (fun _ _ hx hy ↦ by rw [map_add, map_add, map_add, hx, hy]; abel)

private lemma tensorLeftLift_smul_right (c₁ : ConformalProd R L₁) (c₂ : ConformalProd R L₂)
    (r : R) (v u : L₁ ⊗[R[X]] L₂) :
    tensorLeftLift c₁ c₂ (r • v) u = r • tensorLeftLift c₁ c₂ v u :=
  TensorProduct.inductionOn u
    (fun a₁ a₂ ↦ by rw [tensorLeftLift_tmul, tensorLeftLift_tmul, map_smul])
    (fun _ _ hx hy ↦ by rw [map_add, map_add, smul_add, hx, hy])

private lemma tensorLeftLift_partial_right (c₁ : ConformalProd R L₁) (c₂ : ConformalProd R L₂)
    (v u : L₁ ⊗[R[X]] L₂) :
    tensorLeftLift c₁ c₂ ((X : R[X]) • v) u =
      (C (X : R[X]) + X : R[X][X]) • tensorLeftLift c₁ c₂ v u :=
  TensorProduct.inductionOn u
    (fun a₁ a₂ ↦ by rw [tensorLeftLift_tmul, tensorLeftLift_tmul, tensorRightLift_partial_right])
    (fun _ _ hx hy ↦ by rw [map_add, map_add, smul_add, hx, hy])

private def tensorBilin (c₁ : ConformalProd R L₁) (c₂ : ConformalProd R L₂) :
    (L₁ ⊗[R[X]] L₂) →ₗ[R] (L₁ ⊗[R[X]] L₂) →ₗ[R] PolynomialModule R[X] (L₁ ⊗[R[X]] L₂) :=
  LinearMap.mk₂ R (fun u v ↦ tensorLeftLift c₁ c₂ v u)
    (fun u₁ u₂ v ↦ (tensorLeftLift c₁ c₂ v).map_add u₁ u₂)
    (fun r u v ↦ (tensorLeftLift c₁ c₂ v).map_smul r u)
    (fun u v₁ v₂ ↦ tensorLeftLift_add_right c₁ c₂ v₁ v₂ u)
    (fun r u v ↦ tensorLeftLift_smul_right c₁ c₂ r v u)

/-- The *tensor product conformal `λ`-product* on `L₁ ⊗[R[X]] L₂` sending pure tensors
`(a₁ ⊗ₜ a₂)` and `(b₁ ⊗ₜ b₂)` to `(a₁ ∘¹_λ b₁) ⊗ (a₂ ∘²_λ b₂)`. -/
def tensorConformalProd (c₁ : ConformalProd R L₁) (c₂ : ConformalProd R L₂) :
    ConformalProd R (L₁ ⊗[R[X]] L₂) where
  toLinearMap := tensorBilin c₁ c₂
  map_partial_left' u v := tensorLeftLift_partial_left c₁ c₂ v u
  map_partial_right' u v := tensorLeftLift_partial_right c₁ c₂ v u

/-- Definitional evaluation of `tensorConformalProd` on pure tensors. -/
theorem tensorConformalProd_def (c₁ : ConformalProd R L₁) (c₂ : ConformalProd R L₂)
    (a₁ b₁ : L₁) (a₂ b₂ : L₂) :
    tensorConformalProd c₁ c₂ (a₁ ⊗ₜ[R[X]] a₂) (b₁ ⊗ₜ[R[X]] b₂) =
      polyModuleTensor (c₁ a₁ b₁) (c₂ a₂ b₂) := by rfl

/-- Evaluation of `tensorConformalProd` on pure tensors `(a₁ ⊗ₜ a₂)` and `(b₁ ⊗ₜ b₂)`. -/
@[simp, grind =]
theorem tensorConformalProd_tmul (c₁ : ConformalProd R L₁) (c₂ : ConformalProd R L₂)
    (a₁ b₁ : L₁) (a₂ b₂ : L₂) :
    tensorConformalProd c₁ c₂ (a₁ ⊗ₜ[R[X]] a₂) (b₁ ⊗ₜ[R[X]] b₂) =
      polyModuleTensor (c₁ a₁ b₁) (c₂ a₂ b₂) := by rfl

/-- The *tensor product conformal `λ`-bracket* on `L₁ ⊗[R[X]] L₂` defined by
`[(a₁ ⊗ a₂)_λ (b₁ ⊗ b₂)] = [a₁_λ b₁]¹ ⊗ (a₂ ∘²_λ b₂) + (a₁ ∘¹_λ b₁) ⊗ [a₂_λ b₂]²`. -/
def tensorConformalBracket (circ₁ br₁ : ConformalProd R L₁) (circ₂ br₂ : ConformalProd R L₂) :
    ConformalProd R (L₁ ⊗[R[X]] L₂) :=
  tensorConformalProd br₁ circ₂ + tensorConformalProd circ₁ br₂

/-- Definitional unfolding of `tensorConformalBracket`. -/
theorem tensorConformalBracket_def (circ₁ br₁ : ConformalProd R L₁)
    (circ₂ br₂ : ConformalProd R L₂) :
    tensorConformalBracket circ₁ br₁ circ₂ br₂ =
      tensorConformalProd br₁ circ₂ + tensorConformalProd circ₁ br₂ := by rfl

/-- Evaluation of `tensorConformalBracket` on pure tensors `(a₁ ⊗ₜ a₂)` and `(b₁ ⊗ₜ b₂)`. -/
@[simp, grind =]
theorem tensorConformalBracket_tmul (circ₁ br₁ : ConformalProd R L₁)
    (circ₂ br₂ : ConformalProd R L₂) (a₁ b₁ : L₁) (a₂ b₂ : L₂) :
    tensorConformalBracket circ₁ br₁ circ₂ br₂ (a₁ ⊗ₜ[R[X]] a₂) (b₁ ⊗ₜ[R[X]] b₂) =
      polyModuleTensor (br₁ a₁ b₁) (circ₂ a₂ b₂) +
        polyModuleTensor (circ₁ a₁ b₁) (br₂ a₂ b₂) := by
  rw [tensorConformalBracket_def, ConformalProd.add_apply, tensorConformalProd_tmul,
    tensorConformalProd_tmul]

/-- Conformal transpose commutes with `tensorConformalProd`. -/
@[simp]
theorem tensorConformalProd_op (c₁ : ConformalProd R L₁) (c₂ : ConformalProd R L₂) :
    (tensorConformalProd c₁ c₂).op = tensorConformalProd c₁.op c₂.op := by
  refine conformalProd_eq_of_span span_pure_tmul ?_
  rintro _ ⟨a₁, a₂, rfl⟩ _ ⟨b₁, b₂, rfl⟩
  rw [ConformalProd.op_def, tensorConformalProd_tmul, tensorConformalProd_tmul,
    ← polyModuleTensor_comp, ConformalProd.op_def, ConformalProd.op_def]

@[simp]
private lemma tensorConformalProd_neg_left (c₁ : ConformalProd R L₁) (c₂ : ConformalProd R L₂) :
    tensorConformalProd (-c₁) c₂ = -tensorConformalProd c₁ c₂ := by
  refine conformalProd_eq_of_span span_pure_tmul ?_
  rintro _ ⟨a₁, a₂, rfl⟩ _ ⟨b₁, b₂, rfl⟩; simp

@[simp]
private lemma tensorConformalProd_neg_right (c₁ : ConformalProd R L₁) (c₂ : ConformalProd R L₂) :
    tensorConformalProd c₁ (-c₂) = -tensorConformalProd c₁ c₂ := by
  refine conformalProd_eq_of_span span_pure_tmul ?_
  rintro _ ⟨a₁, a₂, rfl⟩ _ ⟨b₁, b₂, rfl⟩; simp

/-- Commutativity of `tensorConformalProd` from commutativity of both factors. -/
theorem isCommutative_tensorConformalProd {circ₁ : ConformalProd R L₁}
    {circ₂ : ConformalProd R L₂} (h₁ : circ₁.IsCommutative) (h₂ : circ₂.IsCommutative) :
    (tensorConformalProd circ₁ circ₂).IsCommutative :=
  ConformalProd.isCommutative_iff.mpr fun u v ↦ by
    rw [tensorConformalProd_op, h₁.op_eq, h₂.op_eq]

/-- Skew-symmetry of `tensorConformalBracket` from commutativity of the products and skew-symmetry
of the brackets on both factors. -/
theorem isSkewSymmetric_tensorConformalBracket {circ₁ br₁ : ConformalProd R L₁}
    {circ₂ br₂ : ConformalProd R L₂} (hc₁ : circ₁.IsCommutative) (hb₁ : br₁.IsSkewSymmetric)
    (hc₂ : circ₂.IsCommutative) (hb₂ : br₂.IsSkewSymmetric) :
    (tensorConformalBracket circ₁ br₁ circ₂ br₂).IsSkewSymmetric := by
  refine ConformalProd.isSkewSymmetric_iff.mpr fun u v ↦ ?_
  rw [tensorConformalBracket_def, ConformalProd.op_add, tensorConformalProd_op,
    tensorConformalProd_op, hb₁.op_eq, hc₂.op_eq, hc₁.op_eq, hb₂.op_eq,
    tensorConformalProd_neg_left, tensorConformalProd_neg_right, ConformalProd.add_apply,
    ConformalProd.add_apply, ConformalProd.neg_apply, ConformalProd.neg_apply]
  abel

private def lsingleCS (σ : Type*) (M : Type*) [AddCommGroup M] [Module R M] [Module R[X] M]
    (m : σ →₀ ℕ) : M →ₗ[R[X]] ConformalSpace R σ M :=
  ⟨⟨ConformalSpace.single R m, ConformalSpace.single_add m⟩,
    fun f x ↦ (ConformalSpace.smul_poly_single f m x).symm⟩

private def coeffLinearEquivCS (σ : Type*) (M : Type*) [AddCommGroup M] [Module R M]
    [Module R[X] M] : ConformalSpace R σ M ≃ₗ[R[X]] ((σ →₀ ℕ) →₀ M) where
  toFun := ConformalSpace.coeff
  map_add' := ConformalSpace.coeff_add
  map_smul' := ConformalSpace.coeff_smul_poly
  invFun c := ⟨c⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
private lemma coeffLinearEquivCS_apply (σ : Type*) (M : Type*) [AddCommGroup M] [Module R M]
    [Module R[X] M] (u : ConformalSpace R σ M) :
    coeffLinearEquivCS (R := R) σ M u = u.coeff := rfl

private def tmulSpec {σ : Type*} :
    ConformalSpace R σ L₁ →ₗ[R[X]]
      ConformalSpace R σ L₂ →ₗ[R[X]]
        ConformalSpace R σ (L₁ ⊗[R[X]] L₂) :=
  (Finsupp.lsum R[X] fun m₁ ↦
    (Finsupp.lsum R[X] fun m₂ ↦
      ((TensorProduct.mk R[X] L₁ L₂).compr₂
        (lsingleCS (R := R) σ (L₁ ⊗[R[X]] L₂) (m₁ + m₂))).flip).flip).compl₁₂
    (coeffLinearEquivCS (R := R) σ L₁).toLinearMap
    (coeffLinearEquivCS (R := R) σ L₂).toLinearMap

omit [IsScalarTower R R[X] L₂] in
@[simp]
private lemma tmulSpec_single {σ : Type*} (m₁ m₂ : σ →₀ ℕ) (x₁ : L₁) (x₂ : L₂) :
    tmulSpec (ConformalSpace.single R m₁ x₁) (ConformalSpace.single R m₂ x₂) =
      ConformalSpace.single R (m₁ + m₂) (x₁ ⊗ₜ[R[X]] x₂) := by
  simp [tmulSpec, lsingleCS]

omit [IsScalarTower R R[X] L₂] in
private lemma tmulSpec_nsmul_left {σ : Type*} (n : ℕ) (u₁ : ConformalSpace R σ L₁)
    (u₂ : ConformalSpace R σ L₂) :
    tmulSpec (n • u₁) u₂ = n • tmulSpec u₁ u₂ := by
  simp

omit [IsScalarTower R R[X] L₂] in
@[simp]
private lemma tmulSpec_ofVal {σ : Type*} (x₁ : L₁) (x₂ : L₂) :
    tmulSpec (ConformalSpace.ofVal R σ x₁) (ConformalSpace.ofVal R σ x₂) =
      ConformalSpace.ofVal R σ (x₁ ⊗ₜ[R[X]] x₂) := by
  rw [ConformalSpace.ofVal_def, ConformalSpace.ofVal_def, tmulSpec_single, add_zero,
    ConformalSpace.ofVal_def]

omit [IsScalarTower R R[X] L₂] in
private lemma tmulSpec_specSMul_left {σ : Type*} (s : MvPolynomial σ R)
    (u₁ : ConformalSpace R σ L₁) (u₂ : ConformalSpace R σ L₂) :
    tmulSpec (ConformalSpace.specSMul s u₁) u₂ = ConformalSpace.specSMul s (tmulSpec u₁ u₂) := by
  induction s using MvPolynomial.induction_on' with
  | add _ _ hp hq => simp only [ConformalSpace.specSMul_add, map_add, LinearMap.add_apply, hp, hq]
  | monomial m₀ r =>
    induction u₁ using ConformalSpace.induction_linear with
    | zero => simp
    | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | single m₁ x₁ =>
      induction u₂ using ConformalSpace.induction_linear with
      | zero => simp
      | add _ _ hx hy => simp only [map_add, hx, hy]
      | single m₂ x₂ =>
        rw [ConformalSpace.specSMul_monomial_single, tmulSpec_single, tmulSpec_single,
          ConformalSpace.specSMul_monomial_single, add_assoc]
        rfl

private lemma tmulSpec_specSMul_right {σ : Type*} (s : MvPolynomial σ R)
    (u₁ : ConformalSpace R σ L₁) (u₂ : ConformalSpace R σ L₂) :
    tmulSpec u₁ (ConformalSpace.specSMul s u₂) = ConformalSpace.specSMul s (tmulSpec u₁ u₂) := by
  induction s using MvPolynomial.induction_on' with
  | add _ _ hp hq => simp only [ConformalSpace.specSMul_add, map_add, hp, hq]
  | monomial m₀ r =>
    induction u₁ using ConformalSpace.induction_linear with
    | zero => simp
    | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | single m₁ x₁ =>
      induction u₂ using ConformalSpace.induction_linear with
      | zero => simp
      | add _ _ hx hy => simp only [map_add, hx, hy]
      | single m₂ x₂ =>
        rw [ConformalSpace.specSMul_monomial_single, tmulSpec_single, tmulSpec_single,
          ConformalSpace.specSMul_monomial_single, add_left_comm]
        congr 1
        rw [← IsScalarTower.algebraMap_smul R[X] r x₂, ← TensorProduct.smul_tmul,
          IsScalarTower.algebraMap_smul]
        rfl

omit [IsScalarTower R R[X] L₂] in
private lemma tmulSpec_paramEnd_left {σ : Type*} (Q : (MvPolynomial σ R)[X])
    (u₁ : ConformalSpace R σ L₁) (u₂ : ConformalSpace R σ L₂) :
    tmulSpec (ConformalSpace.paramEnd Q u₁) u₂ = ConformalSpace.paramEnd Q (tmulSpec u₁ u₂) :=
  Polynomial.induction_on' Q
    (fun _ _ hp hq ↦ by simp only [map_add, LinearMap.add_apply, hp, hq]) fun _ _ ↦ by
      rw [ConformalSpace.paramEnd_monomial, ConformalSpace.paramEnd_monomial, LinearMap.map_smul,
        LinearMap.smul_apply, tmulSpec_specSMul_left]

private lemma tmulSpec_paramEnd_right {σ : Type*} (Q : (MvPolynomial σ R)[X])
    (u₁ : ConformalSpace R σ L₁) (u₂ : ConformalSpace R σ L₂) :
    tmulSpec u₁ (ConformalSpace.paramEnd Q u₂) = ConformalSpace.paramEnd Q (tmulSpec u₁ u₂) :=
  Polynomial.induction_on' Q
    (fun _ _ hp hq ↦ by simp only [map_add, LinearMap.add_apply, hp, hq]) fun _ _ ↦ by
      rw [ConformalSpace.paramEnd_monomial, ConformalSpace.paramEnd_monomial, LinearMap.map_smul,
        tmulSpec_specSMul_right]

private lemma evalPolyModuleAt_polyModuleTensor {σ : Type*} (P : (MvPolynomial σ R)[X])
    (p₁ : PolynomialModule R[X] L₁) (p₂ : PolynomialModule R[X] L₂) :
    evalPolyModuleAt P (polyModuleTensor p₁ p₂) =
      tmulSpec (evalPolyModuleAt P p₁) (evalPolyModuleAt P p₂) := by
  refine PolynomialModule.induction_linear p₁ (by simp)
    (fun _ _ hx hy ↦ by simp only [map_add, LinearMap.add_apply, hx, hy]) fun m x₁ ↦ ?_
  refine PolynomialModule.induction_linear p₂ (by simp)
    (fun _ _ hx hy ↦ by simp only [map_add, hx, hy]) fun n x₂ ↦ ?_
  rw [polyModuleTensor_single, evalPolyModuleAt_single, evalPolyModuleAt_single,
    evalPolyModuleAt_single, tmulSpec_paramEnd_left, tmulSpec_paramEnd_right, tmulSpec_ofVal,
    ← mul_apply_eq_comp, ← map_mul, ← pow_add]

private lemma tensorConformalProd_evalAt_tmulSpec {σ : Type*} (c₁ : ConformalProd R L₁)
    (c₂ : ConformalProd R L₂) (P : (MvPolynomial σ R)[X])
    (u₁ v₁ : ConformalSpace R σ L₁) (u₂ v₂ : ConformalSpace R σ L₂) :
    (tensorConformalProd c₁ c₂).evalAt P (tmulSpec u₁ u₂) (tmulSpec v₁ v₂) =
      tmulSpec (c₁.evalAt P u₁ v₁) (c₂.evalAt P u₂ v₂) := by
  induction u₁ using ConformalSpace.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | single m₁ a₁ =>
    induction u₂ using ConformalSpace.induction_linear with
    | zero => simp
    | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | single m₂ a₂ =>
      induction v₁ using ConformalSpace.induction_linear with
      | zero => simp
      | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
      | single n₁ b₁ =>
        induction v₂ using ConformalSpace.induction_linear with
        | zero => simp
        | add _ _ hx hy => simp only [map_add, hx, hy]
        | single n₂ b₂ =>
          rw [tmulSpec_single, tmulSpec_single, (tensorConformalProd c₁ c₂).evalAt_single,
            tensorConformalProd_tmul, evalPolyModuleAt_polyModuleTensor, c₁.evalAt_single,
            c₂.evalAt_single, tmulSpec_specSMul_left, tmulSpec_specSMul_right,
            ← ConformalSpace.specSMul_mul, MvPolynomial.monomial_mul_monomial, one_mul]
          have hidx : (m₁ + n₁) + (m₂ + n₂) = (m₁ + m₂) + (n₁ + n₂) := by abel
          rw [hidx]

private lemma tensorConformalBracket_evalAt_tmulSpec {σ : Type*}
    (circ₁ br₁ : ConformalProd R L₁) (circ₂ br₂ : ConformalProd R L₂)
    (P : (MvPolynomial σ R)[X]) (u₁ v₁ : ConformalSpace R σ L₁)
    (u₂ v₂ : ConformalSpace R σ L₂) :
    (tensorConformalBracket circ₁ br₁ circ₂ br₂).evalAt P (tmulSpec u₁ u₂) (tmulSpec v₁ v₂) =
      tmulSpec (br₁.evalAt P u₁ v₁) (circ₂.evalAt P u₂ v₂) +
        tmulSpec (circ₁.evalAt P u₁ v₁) (br₂.evalAt P u₂ v₂) := by
  rw [tensorConformalBracket_def, ConformalProd.evalAt_add_op,
    tensorConformalProd_evalAt_tmulSpec, tensorConformalProd_evalAt_tmulSpec]

/-- Associativity of `tensorConformalProd` from associativity of both factors. -/
theorem isAssociative_tensorConformalProd {circ₁ : ConformalProd R L₁}
    {circ₂ : ConformalProd R L₂} (h₁ : circ₁.IsAssociative) (h₂ : circ₂.IsAssociative) :
    (tensorConformalProd circ₁ circ₂).IsAssociative := by
  refine isAssociative_of_span span_pure_tmul ?_
  rintro _ ⟨a₁, a₂, rfl⟩ _ ⟨b₁, b₂, rfl⟩ _ ⟨c₁, c₂, rfl⟩
  simp only [← tmulSpec_ofVal, tensorConformalProd_evalAt_tmulSpec,
    ConformalProd.isAssociative_iff.mp h₁ a₁ b₁ c₁,
    ConformalProd.isAssociative_iff.mp h₂ a₂ b₂ c₂]

/-- The tensor product conformal `λ`-product preserves commutative associative conformal algebras.
-/
theorem isCommAssociative_tensorConformalProd {circ₁ : ConformalProd R L₁}
    {circ₂ : ConformalProd R L₂} (h₁ : circ₁.IsCommAssociative) (h₂ : circ₂.IsCommAssociative) :
    (tensorConformalProd circ₁ circ₂).IsCommAssociative :=
  ConformalProd.isCommAssociative_iff.mpr
    ⟨isCommutative_tensorConformalProd (ConformalProd.isCommAssociative_iff.mp h₁).1
        (ConformalProd.isCommAssociative_iff.mp h₂).1,
      isAssociative_tensorConformalProd (ConformalProd.isCommAssociative_iff.mp h₁).2
        (ConformalProd.isCommAssociative_iff.mp h₂).2⟩

/-- Transposed conformal Leibniz rule for `(tensorConformalProd, tensorConformalBracket)` on
`L₁ ⊗[R[X]] L₂` over any commutative ring `R`. -/
theorem isTransposedConformalLeibniz_tensorProduct {circ₁ br₁ : ConformalProd R L₁}
    {circ₂ br₂ : ConformalProd R L₂} (h₁ : IsTPCA circ₁ br₁) (h₂ : IsTPCA circ₂ br₂) :
    IsTransposedConformalLeibniz (tensorConformalProd circ₁ circ₂)
      (tensorConformalBracket circ₁ br₁ circ₂ br₂) := by
  rcases isTPCA_iff.mp h₁ with ⟨hca₁, _, htl₁⟩
  rcases isTPCA_iff.mp h₂ with ⟨hca₂, _, htl₂⟩
  rcases ConformalProd.isCommAssociative_iff.mp hca₁ with ⟨_, ha₁⟩
  rcases ConformalProd.isCommAssociative_iff.mp hca₂ with ⟨_, ha₂⟩
  refine isTransposedConformalLeibniz_of_span span_pure_tmul ?_
  rintro _ ⟨a₁, a₂, rfl⟩ _ ⟨b₁, b₂, rfl⟩ _ ⟨c₁, c₂, rfl⟩
  rw [lam₂_def, mu₂_def, ← Polynomial.C_add]
  simp only [← tmulSpec_ofVal, tensorConformalBracket_evalAt_tmulSpec,
    tensorConformalProd_evalAt_tmulSpec, LinearMap.map_add, smul_add]
  set Λ : MvPolynomial (Fin 2) R := MvPolynomial.X 0
  set M : MvPolynomial (Fin 2) R := MvPolynomial.X 1
  set A₁ := ConformalSpace.ofVal R (Fin 2) a₁; set B₁ := ConformalSpace.ofVal R (Fin 2) b₁
  set C₁ := ConformalSpace.ofVal R (Fin 2) c₁; set A₂ := ConformalSpace.ofVal R (Fin 2) a₂
  set B₂ := ConformalSpace.ofVal R (Fin 2) b₂; set C₂ := ConformalSpace.ofVal R (Fin 2) c₂
  have e₁ : (2 : ℕ) • tmulSpec (circ₁.evalAt (C Λ) A₁ (br₁.evalAt (C M) B₁ C₁))
        (circ₂.evalAt (C Λ) A₂ (circ₂.evalAt (C M) B₂ C₂)) =
      tmulSpec (br₁.evalAt (C (Λ + M)) (circ₁.evalAt (C Λ) A₁ B₁) C₁)
        (circ₂.evalAt (C (Λ + M)) (circ₂.evalAt (C Λ) A₂ B₂) C₂) +
      tmulSpec (br₁.evalAt (C M) B₁ (circ₁.evalAt (C Λ) A₁ C₁))
        (circ₂.evalAt (C M) B₂ (circ₂.evalAt (C Λ) A₂ C₂)) := by
    rw [← ha₂.evalAt_pure Λ M A₂ B₂ C₂, hca₂.left_comm_pure M Λ B₂ A₂ C₂,
      ← LinearMap.add_apply, ← LinearMap.map_add, ← htl₁.evalAt_pure Λ M A₁ B₁ C₁,
      tmulSpec_nsmul_left]
  have e₂ : (2 : ℕ) • tmulSpec (circ₁.evalAt (C Λ) A₁ (circ₁.evalAt (C M) B₁ C₁))
        (circ₂.evalAt (C Λ) A₂ (br₂.evalAt (C M) B₂ C₂)) =
      tmulSpec (circ₁.evalAt (C (Λ + M)) (circ₁.evalAt (C Λ) A₁ B₁) C₁)
        (br₂.evalAt (C (Λ + M)) (circ₂.evalAt (C Λ) A₂ B₂) C₂) +
      tmulSpec (circ₁.evalAt (C M) B₁ (circ₁.evalAt (C Λ) A₁ C₁))
        (br₂.evalAt (C M) B₂ (circ₂.evalAt (C Λ) A₂ C₂)) := by
    rw [← ha₁.evalAt_pure Λ M A₁ B₁ C₁, hca₁.left_comm_pure M Λ B₁ A₁ C₁, ← LinearMap.map_add,
      ← htl₂.evalAt_pure Λ M A₂ B₂ C₂, map_nsmul]
  rw [e₁, e₂]; abel

end TensorConformalDefs

/-! ### 3. Jacobi Identity, Main Tensor Product Theorem, and Non-Degeneracy Witness -/

section TensorProductInvertibleTwo

variable {R L₁ L₂ : Type*} [CommRing R] [Invertible (2 : R)]
  [AddCommGroup L₁] [Module R L₁] [Module R[X] L₁] [IsScalarTower R R[X] L₁]
  [AddCommGroup L₂] [Module R L₂] [Module R[X] L₂] [IsScalarTower R R[X] L₂]

/-- Over a commutative ring `R` with `2` invertible, if `(L₁, circ₁, br₁)` and `(L₂, circ₂, br₂)`
are transposed Poisson conformal algebras, then `tensorConformalBracket circ₁ br₁ circ₂ br₂` is a
Lie conformal bracket on `L₁ ⊗[R[X]] L₂`. -/
theorem isLieConformal_tensorConformalBracket {circ₁ br₁ : ConformalProd R L₁}
    {circ₂ br₂ : ConformalProd R L₂} (h₁ : IsTPCA circ₁ br₁) (h₂ : IsTPCA circ₂ br₂) :
    (tensorConformalBracket circ₁ br₁ circ₂ br₂).IsLieConformal := by
  rcases isTPCA_iff.mp h₁ with ⟨hca₁, hlie₁, htl₁⟩
  rcases isTPCA_iff.mp h₂ with ⟨hca₂, hlie₂, htl₂⟩
  rcases ConformalProd.isCommAssociative_iff.mp hca₁ with ⟨hc₁, ha₁⟩
  rcases ConformalProd.isCommAssociative_iff.mp hca₂ with ⟨hc₂, ha₂⟩
  rcases ConformalProd.isLieConformal_iff.mp hlie₁ with ⟨hsk₁, hj₁⟩
  rcases ConformalProd.isLieConformal_iff.mp hlie₂ with ⟨hsk₂, hj₂⟩
  refine ConformalProd.isLieConformal_iff.mpr
    ⟨isSkewSymmetric_tensorConformalBracket hc₁ hsk₁ hc₂ hsk₂,
      isJacobi_of_span span_pure_tmul ?_⟩
  rintro _ ⟨a₁, a₂, rfl⟩ _ ⟨b₁, b₂, rfl⟩ _ ⟨c₁, c₂, rfl⟩
  rw [lam₂_def, mu₂_def, ← Polynomial.C_add]
  simp only [← tmulSpec_ofVal, tensorConformalBracket_evalAt_tmulSpec, LinearMap.map_add,
    LinearMap.add_apply]
  set Λ : MvPolynomial (Fin 2) R := MvPolynomial.X 0
  set M : MvPolynomial (Fin 2) R := MvPolynomial.X 1
  set A₁ := ConformalSpace.ofVal R (Fin 2) a₁; set B₁ := ConformalSpace.ofVal R (Fin 2) b₁
  set C₁ := ConformalSpace.ofVal R (Fin 2) c₁; set A₂ := ConformalSpace.ofVal R (Fin 2) a₂
  set B₂ := ConformalSpace.ofVal R (Fin 2) b₂; set C₂ := ConformalSpace.ofVal R (Fin 2) c₂
  set Y1 := tmulSpec (br₁.evalAt (C (Λ + M)) (br₁.evalAt (C Λ) A₁ B₁) C₁)
        (circ₂.evalAt (C (Λ + M)) (circ₂.evalAt (C Λ) A₂ B₂) C₂) +
      tmulSpec (br₁.evalAt (C M) B₁ (br₁.evalAt (C Λ) A₁ C₁))
        (circ₂.evalAt (C M) B₂ (circ₂.evalAt (C Λ) A₂ C₂)) -
      tmulSpec (br₁.evalAt (C Λ) A₁ (br₁.evalAt (C M) B₁ C₁))
        (circ₂.evalAt (C Λ) A₂ (circ₂.evalAt (C M) B₂ C₂))
  set Y2 := tmulSpec (circ₁.evalAt (C (Λ + M)) (circ₁.evalAt (C Λ) A₁ B₁) C₁)
        (br₂.evalAt (C (Λ + M)) (br₂.evalAt (C Λ) A₂ B₂) C₂) +
      tmulSpec (circ₁.evalAt (C M) B₁ (circ₁.evalAt (C Λ) A₁ C₁))
        (br₂.evalAt (C M) B₂ (br₂.evalAt (C Λ) A₂ C₂)) -
      tmulSpec (circ₁.evalAt (C Λ) A₁ (circ₁.evalAt (C M) B₁ C₁))
        (br₂.evalAt (C Λ) A₂ (br₂.evalAt (C M) B₂ C₂))
  set Q1 := tmulSpec (circ₁.evalAt (C (Λ + M)) (br₁.evalAt (C Λ) A₁ B₁) C₁)
        (br₂.evalAt (C (Λ + M)) (circ₂.evalAt (C Λ) A₂ B₂) C₂) +
      tmulSpec (circ₁.evalAt (C M) B₁ (br₁.evalAt (C Λ) A₁ C₁))
        (br₂.evalAt (C M) B₂ (circ₂.evalAt (C Λ) A₂ C₂)) -
      tmulSpec (circ₁.evalAt (C Λ) A₁ (br₁.evalAt (C M) B₁ C₁))
        (br₂.evalAt (C Λ) A₂ (circ₂.evalAt (C M) B₂ C₂))
  set Q2 := tmulSpec (br₁.evalAt (C (Λ + M)) (circ₁.evalAt (C Λ) A₁ B₁) C₁)
        (circ₂.evalAt (C (Λ + M)) (br₂.evalAt (C Λ) A₂ B₂) C₂) +
      tmulSpec (br₁.evalAt (C M) B₁ (circ₁.evalAt (C Λ) A₁ C₁))
        (circ₂.evalAt (C M) B₂ (br₂.evalAt (C Λ) A₂ C₂)) -
      tmulSpec (br₁.evalAt (C Λ) A₁ (circ₁.evalAt (C M) B₁ C₁))
        (circ₂.evalAt (C Λ) A₂ (br₂.evalAt (C M) B₂ C₂))
  have hY1 : Y1 = 0 := by
    dsimp only [Y1]
    rw [← ha₂.evalAt_pure Λ M A₂ B₂ C₂, hca₂.left_comm_pure M Λ B₂ A₂ C₂,
      ← LinearMap.add_apply, ← LinearMap.map_add, ← LinearMap.sub_apply, ← LinearMap.map_sub,
      hj₁.evalAt_pure Λ M A₁ B₁ C₁, add_comm (br₁.evalAt _ _ _), sub_self]
    simp
  have hY2 : Y2 = 0 := by
    dsimp only [Y2]
    rw [← ha₁.evalAt_pure Λ M A₁ B₁ C₁, hca₁.left_comm_pure M Λ B₁ A₁ C₁,
      ← LinearMap.map_add, ← LinearMap.map_sub, hj₂.evalAt_pure Λ M A₂ B₂ C₂,
      add_comm (br₂.evalAt _ _ _), sub_self, map_zero]
  have hsub : (Λ + M) - Λ = M := by ring
  have heqh₁ : circ₁.evalAt (C M) B₁ (br₁.evalAt (C Λ) A₁ C₁) =
      circ₁.evalAt (C Λ) A₁ (br₁.evalAt (C M) B₁ C₁) +
        circ₁.evalAt (C (Λ + M)) (br₁.evalAt (C Λ) A₁ B₁) C₁ :=
    (eq_of_sub_eq_zero (by rw [← h₁.eqh_pure Λ M A₁ B₁ C₁]; abel)).symm
  have heqh₂ : circ₂.evalAt (C M) B₂ (br₂.evalAt (C Λ) A₂ C₂) =
      circ₂.evalAt (C Λ) A₂ (br₂.evalAt (C M) B₂ C₂) +
        circ₂.evalAt (C (Λ + M)) (br₂.evalAt (C Λ) A₂ B₂) C₂ :=
    (eq_of_sub_eq_zero (by rw [← h₂.eqh_pure Λ M A₂ B₂ C₂]; abel)).symm
  have hd₁ := h₁.dual_leibniz_pure Λ (Λ + M) A₁ B₁ C₁
  have hd₂ := h₂.dual_leibniz_pure Λ (Λ + M) A₂ B₂ C₂
  rw [hsub] at hd₁ hd₂
  have hQ1 : Q1 =
      -((2 : ℕ) • tmulSpec (circ₁.evalAt (C Λ) A₁ (br₁.evalAt (C M) B₁ C₁))
          (circ₂.evalAt (C (Λ + M)) (br₂.evalAt (C Λ) A₂ B₂) C₂)) +
        (2 : ℕ) • tmulSpec (circ₁.evalAt (C (Λ + M)) (br₁.evalAt (C Λ) A₁ B₁) C₁)
          (circ₂.evalAt (C Λ) A₂ (br₂.evalAt (C M) B₂ C₂)) := by
    dsimp only [Q1]; rw [heqh₁, LinearMap.map_add, LinearMap.add_apply]
    have hd₂' : br₂.evalAt (C M) B₂ (circ₂.evalAt (C Λ) A₂ C₂) -
        br₂.evalAt (C Λ) A₂ (circ₂.evalAt (C M) B₂ C₂) =
        -((2 : ℕ) • circ₂.evalAt (C (Λ + M)) (br₂.evalAt (C Λ) A₂ B₂) C₂) := by rw [hd₂]; abel
    calc _ = tmulSpec (circ₁.evalAt (C Λ) A₁ (br₁.evalAt (C M) B₁ C₁))
            (br₂.evalAt (C M) B₂ (circ₂.evalAt (C Λ) A₂ C₂) -
              br₂.evalAt (C Λ) A₂ (circ₂.evalAt (C M) B₂ C₂)) +
          tmulSpec (circ₁.evalAt (C (Λ + M)) (br₁.evalAt (C Λ) A₁ B₁) C₁)
            (br₂.evalAt (C (Λ + M)) (circ₂.evalAt (C Λ) A₂ B₂) C₂ +
              br₂.evalAt (C M) B₂ (circ₂.evalAt (C Λ) A₂ C₂)) := by
          rw [LinearMap.map_sub, LinearMap.map_add]; abel
      _ = _ := by
          rw [hd₂', ← htl₂.evalAt_pure Λ M A₂ B₂ C₂, LinearMap.map_neg, map_nsmul, map_nsmul]
  have hQ2 : Q2 =
      -((2 : ℕ) • tmulSpec (circ₁.evalAt (C (Λ + M)) (br₁.evalAt (C Λ) A₁ B₁) C₁)
          (circ₂.evalAt (C Λ) A₂ (br₂.evalAt (C M) B₂ C₂))) +
        (2 : ℕ) • tmulSpec (circ₁.evalAt (C Λ) A₁ (br₁.evalAt (C M) B₁ C₁))
          (circ₂.evalAt (C (Λ + M)) (br₂.evalAt (C Λ) A₂ B₂) C₂) := by
    dsimp only [Q2]; rw [heqh₂, LinearMap.map_add]
    have hd₁' : br₁.evalAt (C M) B₁ (circ₁.evalAt (C Λ) A₁ C₁) -
        br₁.evalAt (C Λ) A₁ (circ₁.evalAt (C M) B₁ C₁) =
        -((2 : ℕ) • circ₁.evalAt (C (Λ + M)) (br₁.evalAt (C Λ) A₁ B₁) C₁) := by rw [hd₁]; abel
    calc _ = tmulSpec
            (br₁.evalAt (C M) B₁ (circ₁.evalAt (C Λ) A₁ C₁) -
              br₁.evalAt (C Λ) A₁ (circ₁.evalAt (C M) B₁ C₁))
            (circ₂.evalAt (C Λ) A₂ (br₂.evalAt (C M) B₂ C₂)) +
          tmulSpec
            (br₁.evalAt (C (Λ + M)) (circ₁.evalAt (C Λ) A₁ B₁) C₁ +
              br₁.evalAt (C M) B₁ (circ₁.evalAt (C Λ) A₁ C₁))
            (circ₂.evalAt (C (Λ + M)) (br₂.evalAt (C Λ) A₂ B₂) C₂) := by
          rw [map_sub tmulSpec, LinearMap.sub_apply, map_add tmulSpec, LinearMap.add_apply]; abel
      _ = _ := by
          rw [hd₁', ← htl₁.evalAt_pure Λ M A₁ B₁ C₁, map_neg tmulSpec, LinearMap.neg_apply,
            tmulSpec_nsmul_left, tmulSpec_nsmul_left]
  refine (eq_of_sub_eq_zero ?_).symm
  calc _ = Y1 + Y2 + Q1 + Q2 := by dsimp only [Y1, Y2, Q1, Q2]; abel
    _ = 0 := by rw [hY1, hY2, hQ1, hQ2]; abel

/-- Over a commutative ring `R` with `2` invertible, the `R[∂]`-module tensor product
`(L₁ ⊗[R[X]] L₂, tensorConformalProd circ₁ circ₂)` with bracket
`tensorConformalBracket circ₁ br₁ circ₂ br₂` of two transposed Poisson conformal algebras is a
transposed Poisson conformal algebra. -/
theorem isTPCA_tensorProduct {circ₁ br₁ : ConformalProd R L₁} {circ₂ br₂ : ConformalProd R L₂}
    (h₁ : IsTPCA circ₁ br₁) (h₂ : IsTPCA circ₂ br₂) :
    IsTPCA (tensorConformalProd circ₁ circ₂) (tensorConformalBracket circ₁ br₁ circ₂ br₂) :=
  isTPCA_iff.mpr
    ⟨isCommAssociative_tensorConformalProd (isTPCA_iff.mp h₁).1 (isTPCA_iff.mp h₂).1,
      isLieConformal_tensorConformalBracket h₁ h₂,
      isTransposedConformalLeibniz_tensorProduct h₁ h₂⟩

end TensorProductInvertibleTwo

section TensorNonDegeneracy

private def tensorPolyUnit (R : Type*) [CommRing R] : (R[X] ⊗[R[X]] R[X]) →ₗ[R[X]] R[X] :=
  TensorProduct.lift (LinearMap.mul R[X] R[X])

@[simp]
private lemma tensorPolyUnit_tmul {R : Type*} [CommRing R] (P Q : R[X]) :
    tensorPolyUnit R (P ⊗ₜ[R[X]] Q) = P * Q := rfl

private lemma coeff_tensorPolyUnit_polyModuleTensor {R : Type*} [CommRing R]
    (p₁ p₂ : PolynomialModule R[X] R[X]) :
    PolynomialModule.map R[X] (tensorPolyUnit R) (polyModuleTensor p₁ p₂) =
      PolynomialModule.equivPolynomialSelf.symm
        (PolynomialModule.equivPolynomialSelf p₁ * PolynomialModule.equivPolynomialSelf p₂) := by
  refine PolynomialModule.induction_linear p₁ (by simp)
    (fun _ _ hx hy ↦ by simp only [map_add, LinearMap.add_apply, add_mul, hx, hy]) fun j P ↦ ?_
  refine PolynomialModule.induction_linear p₂ (by simp)
    (fun _ _ hx hy ↦ by simp only [map_add, mul_add, hx, hy]) fun k Q ↦ ?_
  rw [polyModuleTensor_single, PolynomialModule.map_single, tensorPolyUnit_tmul]
  have hs : ∀ m (A : R[X]),
      PolynomialModule.equivPolynomialSelf (PolynomialModule.single R[X] m A) =
        Polynomial.monomial m A := fun _ _ ↦ rfl
  rw [hs, hs, Polynomial.monomial_mul_monomial]
  rfl

/-- Non-degeneracy witness for the tensor product construction: on `R[X] ⊗[R[X]] R[X]` over any
nontrivial commutative ring `R`, the tensor conformal product of two copies of `mkRank1 1` is
nonzero. -/
theorem tensorConformalProd_mkRank1_one_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    tensorConformalProd (mkRank1 (1 : R[X][X])) (mkRank1 (1 : R[X][X])) ≠ 0 := fun h ↦ by
  have hev := congr_arg
    (fun q ↦ (PolynomialModule.equivPolynomialSelf
      (PolynomialModule.map R[X] (tensorPolyUnit R) q)).coeff 0)
    (congr_fun (DFunLike.congr_fun h ((1 : R[X]) ⊗ₜ[R[X]] (1 : R[X])))
      ((1 : R[X]) ⊗ₜ[R[X]] (1 : R[X])))
  rw [tensorConformalProd_tmul, coeff_tensorPolyUnit_polyModuleTensor, mkRank1_one_one,
    one_smul, ConformalProd.zero_apply] at hev
  have h1 : PolynomialModule.equivPolynomialSelf (PolynomialModule.single R[X] 0 (1 : R[X])) = 1 :=
    by simp
  rw [h1, mul_one, LinearEquiv.apply_symm_apply] at hev
  simp at hev

/-- Non-degeneracy witness for the tensor product bracket: on `R[X] ⊗[R[X]] R[X]` over any
commutative ring `R` in which `2` is nonzero, the tensor conformal bracket of two copies of
`(mkRank1 1, virasoroBracket R)` is nonzero. -/
theorem tensorConformalBracket_mkRank1_virasoro_ne_zero (R : Type*) [CommRing R] [NeZero (2 : R)] :
    tensorConformalBracket (mkRank1 (1 : R[X][X])) (virasoroBracket R)
      (mkRank1 (1 : R[X][X])) (virasoroBracket R) ≠ 0 := fun h ↦ by
  have hev := congr_arg
    (fun q ↦ ((PolynomialModule.equivPolynomialSelf
      (PolynomialModule.map R[X] (tensorPolyUnit R) q)).coeff 0).coeff 1)
    (congr_fun (DFunLike.congr_fun h ((1 : R[X]) ⊗ₜ[R[X]] (1 : R[X])))
      ((1 : R[X]) ⊗ₜ[R[X]] (1 : R[X])))
  rw [tensorConformalBracket_tmul, map_add, coeff_tensorPolyUnit_polyModuleTensor,
    coeff_tensorPolyUnit_polyModuleTensor, virasoroBracket_one_one, mkRank1_one_one,
    one_smul, ConformalProd.zero_apply] at hev
  have h1 : PolynomialModule.equivPolynomialSelf (PolynomialModule.single R[X] 0 (1 : R[X])) = 1 :=
    by simp
  have hv : PolynomialModule.equivPolynomialSelf
      ((C (X : R[X]) + 2 * X : R[X][X]) • PolynomialModule.single R[X] 0 (1 : R[X])) =
      C (X : R[X]) + 2 * X := by
    rw [LinearEquiv.map_smul, h1, smul_eq_mul, mul_one]
  rw [h1, hv, mul_one, one_mul, LinearEquiv.map_add, LinearEquiv.apply_symm_apply] at hev
  simp only [map_zero, Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_C_zero,
    Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_zero, mul_zero, add_zero,
    Polynomial.coeff_X_one, one_add_one_eq_two] at hev
  exact NeZero.ne (2 : R) hev

end TensorNonDegeneracy

end TensorProductTPCA

end Papers.arxiv_2603_14735
