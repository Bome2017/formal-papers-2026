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

public import Papers.arxiv_2603_14735.Defs
public import PaperLib.Algebra.TransposedPoisson.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Tactic.Abel

/-!
# Current and Direct Sum Transposed Poisson Conformal Algebras

This module formalizes the current and direct sum constructions for transposed Poisson conformal
algebras over an arbitrary commutative ring `R`, together with nontrivial instantiations on
`R[X] ⊗[R] R[X]` via `Polynomial.derivative'`.

## Main declarations

- `currentConformalProd`, `nonUnitalMulLinearMap`, `span_range_tmul_one`, `isTPCA_current`,
  `isTPCA_current_polynomial_derivative'`, `currentConformalProd_mul_polynomial_ne_zero`,
  `currentConformalProd_transposedBracket_derivative'_ne_zero`: current conformal `λ`-products,
  transposed Poisson conformal algebra structure on `R[X] ⊗[R] A₀`, and polynomial-ring Wronskian
  non-degeneracy witnesses.
- `conformalSpace_prod_eq_iff`, `prodConformalProd`, `prodConformalProd_op`,
  `mapLinear_fst_prodConformalProd_evalAt`, `mapLinear_snd_prodConformalProd_evalAt`,
  `IsNoncommTPCA.prod`, `isTPCA_prod`: componentwise conformal `λ`-products and direct sum closure
  for both noncommutative and commutative transposed Poisson conformal algebras.

## Source correspondence

* `TpCa.tex` (`arXiv:2603.14735v1`, Section 3.1):
  - Example 3.3 (lines 308--312): `currentConformalProd`, `nonUnitalMulLinearMap`,
    `isTPCA_current`, instantiated nontrivially by `isTPCA_current_polynomial_derivative'`,
    `currentConformalProd_mul_polynomial_ne_zero`, and
    `currentConformalProd_transposedBracket_derivative'_ne_zero`.
  - Example 3.4 (lines 314--322): `conformalSpace_prod_eq_iff`, `prodConformalProd`,
    `mapLinear_fst_prodConformalProd_evalAt`, `mapLinear_snd_prodConformalProd_evalAt`,
    `IsNoncommTPCA.prod`, `isTPCA_prod`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_14735

open Polynomial ConformalAlgebra
open scoped TensorProduct

/-! ### 1. Current Transposed Poisson Conformal Algebra on `R[X] ⊗[R] A₀` -/

section CurrentTPCA

private lemma c_c_smul_polyModule {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M] (r : R) (q : PolynomialModule R[X] M) :
    (C (C r) : R[X][X]) • q = r • q := by
  refine PolynomialModule.induction_linear q (by simp)
    (fun _ _ hx hy ↦ by rw [smul_add, smul_add, hx, hy]) fun n m ↦ ?_
  have hmon : (C (C r) : R[X][X]) = Polynomial.monomial 0 (C r) := rfl
  rw [hmon, PolynomialModule.monomial_smul_single, zero_add, Polynomial.C_eq_algebraMap,
    PolynomialModule.single_smul, IsScalarTower.algebraMap_smul]

private lemma r_smul_comm_polyModule {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M] (r : R) (f : R[X][X])
    (q : PolynomialModule R[X] M) : f • (r • q) = r • (f • q) := by
  rw [← c_c_smul_polyModule r q, ← c_c_smul_polyModule r (f • q), ← mul_smul, mul_comm, mul_smul]

private lemma single_zero_smul_base {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M] (r : R) (x : M) :
    PolynomialModule.single R[X] 0 (r • x) = r • PolynomialModule.single R[X] 0 x := by
  rw [← IsScalarTower.algebraMap_smul R[X] r x, PolynomialModule.single_smul,
    IsScalarTower.algebraMap_smul]

private lemma single_neg_polyModule {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R[X] M] (n : ℕ) (x : M) :
    PolynomialModule.single R[X] n (-x) = -PolynomialModule.single R[X] n x :=
  (PolynomialModule.lsingle R[X] n).map_neg x

section CurrentProd

variable {R A₀ : Type*} [CommRing R] [AddCommGroup A₀] [Module R A₀]

private def currentRight (m : A₀ →ₗ[R] A₀ →ₗ[R] A₀) (P : R[X]) (a : A₀) :
    (R[X] ⊗[R] A₀) →ₗ[R] PolynomialModule R[X] (R[X] ⊗[R] A₀) :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun Q b ↦ (P.aeval (-(X : R[X][X])) * Q.aeval (C (X : R[X]) + X)) •
      PolynomialModule.single R[X] 0 ((1 : R[X]) ⊗ₜ[R] m a b))
    (fun _ _ _ ↦ by rw [map_add, mul_add, add_smul])
    (fun r Q _ ↦ by
      have hr : r • Q = C r * Q := by rw [Algebra.smul_def]; rfl
      rw [hr, map_mul, Polynomial.aeval_C, Polynomial.algebraMap_apply,
        ← Polynomial.C_eq_algebraMap, mul_left_comm, mul_smul, c_c_smul_polyModule])
    (fun _ _ _ ↦ by rw [map_add, TensorProduct.tmul_add, PolynomialModule.single_add, smul_add])
    (fun r _ _ ↦ by
      rw [(m a).map_smul, TensorProduct.tmul_smul, single_zero_smul_base, r_smul_comm_polyModule])

private def currentBilin (m : A₀ →ₗ[R] A₀ →ₗ[R] A₀) :
    (R[X] ⊗[R] A₀) →ₗ[R] (R[X] ⊗[R] A₀) →ₗ[R] PolynomialModule R[X] (R[X] ⊗[R] A₀) :=
  TensorProduct.lift <| LinearMap.mk₂ R (currentRight m)
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      dsimp [currentRight]; rw [map_add, add_mul, add_smul])
    (fun r P _ ↦ TensorProduct.ext' fun _ _ ↦ by
      dsimp [currentRight]
      have hr : r • P = C r * P := by rw [Algebra.smul_def]; rfl
      rw [hr, map_mul, Polynomial.aeval_C, Polynomial.algebraMap_apply,
        ← Polynomial.C_eq_algebraMap, mul_assoc, mul_smul, c_c_smul_polyModule])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      dsimp [currentRight]
      rw [m.map_add, LinearMap.add_apply, TensorProduct.tmul_add, PolynomialModule.single_add,
        smul_add])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      dsimp [currentRight]
      rw [m.map_smul, LinearMap.smul_apply, TensorProduct.tmul_smul, single_zero_smul_base,
        r_smul_comm_polyModule])

@[simp]
private lemma currentBilin_tmul (m : A₀ →ₗ[R] A₀ →ₗ[R] A₀) (P Q : R[X]) (a b : A₀) :
    currentBilin m (P ⊗ₜ[R] a) (Q ⊗ₜ[R] b) =
      (P.aeval (-(X : R[X][X])) * Q.aeval (C (X : R[X]) + X)) •
        PolynomialModule.single R[X] 0 ((1 : R[X]) ⊗ₜ[R] m a b) := rfl

/-- The *current conformal `λ`-product* on `R[X] ⊗[R] A₀` induced by an `R`-bilinear operation
`m : A₀ →ₗ[R] A₀ →ₗ[R] A₀`, extending `(1 ⊗ₜ a) ∘_λ (1 ⊗ₜ b) = 1 ⊗ₜ m a b` sesquilinearly. -/
def currentConformalProd (m : A₀ →ₗ[R] A₀ →ₗ[R] A₀) : ConformalProd R (R[X] ⊗[R] A₀) where
  toLinearMap := currentBilin m
  map_partial_left' u v :=
    TensorProduct.inductionOn u
      (fun P a ↦ TensorProduct.inductionOn v
        (fun Q b ↦ by
          change currentBilin m (((X : R[X]) * P) ⊗ₜ[R] a) (Q ⊗ₜ[R] b) = _
          rw [currentBilin_tmul, currentBilin_tmul, map_mul, Polynomial.aeval_X, mul_assoc,
            mul_smul])
        (fun _ _ hx hy ↦ by simp only [map_add, smul_add, hx, hy]))
      (fun _ _ hx hy ↦ by simp only [smul_add, map_add, LinearMap.add_apply, hx, hy])
  map_partial_right' u v :=
    TensorProduct.inductionOn u
      (fun P a ↦ TensorProduct.inductionOn v
        (fun Q b ↦ by
          change currentBilin m (P ⊗ₜ[R] a) (((X : R[X]) * Q) ⊗ₜ[R] b) = _
          rw [currentBilin_tmul, currentBilin_tmul, map_mul, Polynomial.aeval_X, mul_left_comm,
            mul_smul])
        (fun _ _ hx hy ↦ by simp only [smul_add, map_add, hx, hy]))
      (fun _ _ hx hy ↦ by simp only [map_add, LinearMap.add_apply, smul_add, hx, hy])

/-- Definitional evaluation of `currentConformalProd` on pure tensors. -/
theorem currentConformalProd_def (m : A₀ →ₗ[R] A₀ →ₗ[R] A₀) (P Q : R[X]) (a b : A₀) :
    currentConformalProd m (P ⊗ₜ[R] a) (Q ⊗ₜ[R] b) =
      (P.aeval (-(X : R[X][X])) * Q.aeval (C (X : R[X]) + X)) •
        PolynomialModule.single R[X] 0 ((1 : R[X]) ⊗ₜ[R] m a b) := by rfl

/-- Pointwise evaluation of `currentConformalProd` on pure tensors `P ⊗ₜ a` and `Q ⊗ₜ b`. -/
@[simp, grind =]
theorem currentConformalProd_tmul (m : A₀ →ₗ[R] A₀ →ₗ[R] A₀) (P Q : R[X]) (a b : A₀) :
    currentConformalProd m (P ⊗ₜ[R] a) (Q ⊗ₜ[R] b) =
      (P.aeval (-(X : R[X][X])) * Q.aeval (C (X : R[X]) + X)) •
        PolynomialModule.single R[X] 0 ((1 : R[X]) ⊗ₜ[R] m a b) := by rfl

/-- On constant generators `1 ⊗ₜ a` and `1 ⊗ₜ b`, `currentConformalProd` has degree zero in `λ`. -/
theorem currentConformalProd_tmul_one (m : A₀ →ₗ[R] A₀ →ₗ[R] A₀) (a b : A₀) :
    currentConformalProd m ((1 : R[X]) ⊗ₜ[R] a) ((1 : R[X]) ⊗ₜ[R] b) =
      PolynomialModule.single R[X] 0 ((1 : R[X]) ⊗ₜ[R] m a b) := by simp

/-- Operator evaluation of `currentConformalProd` on constant generators `1 ⊗ₜ a` and `1 ⊗ₜ b`. -/
theorem currentConformalProd_evalAt_one {σ : Type*} (m : A₀ →ₗ[R] A₀ →ₗ[R] A₀)
    (P : (MvPolynomial σ R)[X]) (a b : A₀) :
    (currentConformalProd m).evalAt P
        (ConformalSpace.ofVal R σ ((1 : R[X]) ⊗ₜ[R] a))
        (ConformalSpace.ofVal R σ ((1 : R[X]) ⊗ₜ[R] b)) =
      ConformalSpace.ofVal R σ ((1 : R[X]) ⊗ₜ[R] m a b) := by
  rw [ConformalProd.evalAt_ofVal, currentConformalProd_tmul_one, evalPolyModuleAt_single, pow_zero,
    map_one, one_apply_eq_self]

/-- Constant pure tensors `1 ⊗ₜ a` generate `R[X] ⊗[R] A₀` as an `R[∂]`-module. -/
theorem span_range_tmul_one :
    Submodule.span R[X] (Set.range (fun a : A₀ ↦ (1 : R[X]) ⊗ₜ[R] a)) = ⊤ := by
  refine top_unique fun u _ ↦ TensorProduct.inductionOn u (fun P a ↦ ?_)
    (fun _ _ hx hy ↦ add_mem hx hy)
  have hPa : P ⊗ₜ[R] a = P • ((1 : R[X]) ⊗ₜ[R] a) := by
    change P ⊗ₜ[R] a = (P * 1) ⊗ₜ[R] a; rw [mul_one]
  exact hPa ▸ Submodule.smul_mem _ P (Submodule.subset_span ⟨a, rfl⟩)

end CurrentProd

/-- Multiplication `(x, y) ↦ x * y` on a non-unital commutative `R`-algebra `A₀` as an `R`-bilinear
map. -/
def nonUnitalMulLinearMap (R A₀ : Type*) [CommRing R] [NonUnitalCommRing A₀] [Module R A₀]
    [IsScalarTower R A₀ A₀] [SMulCommClass R A₀ A₀] : A₀ →ₗ[R] A₀ →ₗ[R] A₀ :=
  LinearMap.mk₂ R (· * ·) add_mul smul_mul_assoc mul_add mul_smul_comm

/-- Definitional unfolding of `nonUnitalMulLinearMap`. -/
theorem nonUnitalMulLinearMap_def (R A₀ : Type*) [CommRing R] [NonUnitalCommRing A₀] [Module R A₀]
    [IsScalarTower R A₀ A₀] [SMulCommClass R A₀ A₀] :
    nonUnitalMulLinearMap R A₀ =
      LinearMap.mk₂ R (· * ·) add_mul smul_mul_assoc mul_add mul_smul_comm := by rfl

/-- Pointwise evaluation `nonUnitalMulLinearMap R A₀ x y = x * y`. -/
@[simp, grind =]
theorem nonUnitalMulLinearMap_apply {R A₀ : Type*} [CommRing R] [NonUnitalCommRing A₀]
    [Module R A₀] [IsScalarTower R A₀ A₀] [SMulCommClass R A₀ A₀] (x y : A₀) :
    nonUnitalMulLinearMap R A₀ x y = x * y := by rfl

/-- For any non-unital commutative associative `R`-algebra `A₀` equipped with a transposed Poisson
bracket `B`, the current conformal algebra `R[X] ⊗[R] A₀` with
`currentConformalProd (nonUnitalMulLinearMap R A₀)` and `currentConformalProd B` is a transposed
Poisson conformal algebra over any commutative ring `R`. -/
theorem isTPCA_current {R A₀ : Type*} [CommRing R] [NonUnitalCommRing A₀] [Module R A₀]
    [IsScalarTower R A₀ A₀] [SMulCommClass R A₀ A₀] {B : A₀ →ₗ[R] A₀ →ₗ[R] A₀}
    (hB : B.IsTransposedPoissonBracket) :
    IsTPCA (currentConformalProd (nonUnitalMulLinearMap R A₀)) (currentConformalProd B) := by
  refine isTPCA_iff.mpr ⟨ConformalProd.isCommAssociative_iff.mpr ⟨?_, ?_⟩,
    ConformalProd.isLieConformal_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · refine isCommutative_of_span span_range_tmul_one ?_
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [ConformalProd.op_def, currentConformalProd_tmul_one, currentConformalProd_tmul_one,
      PolynomialModule.comp_single, pow_zero, one_smul, nonUnitalMulLinearMap_apply,
      nonUnitalMulLinearMap_apply, mul_comm]
  · refine isAssociative_of_span span_range_tmul_one ?_
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ ⟨c, rfl⟩
    simp only [currentConformalProd_evalAt_one, nonUnitalMulLinearMap_apply, mul_assoc]
  · refine isSkewSymmetric_of_span span_range_tmul_one ?_
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [ConformalProd.op_def, currentConformalProd_tmul_one, currentConformalProd_tmul_one,
      PolynomialModule.comp_single, pow_zero, one_smul, hB.skew a b, TensorProduct.tmul_neg,
      single_neg_polyModule]
  · refine isJacobi_of_span span_range_tmul_one ?_
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ ⟨c, rfl⟩
    simp only [currentConformalProd_evalAt_one, ← map_add, ← TensorProduct.tmul_add]
    congr 2
    have hj := hB.jacobi a b c
    rw [hB.skew c a, map_neg, hB.skew c (B a b)] at hj
    exact eq_of_sub_eq_zero (by rw [← hj]; abel)
  · refine isTransposedConformalLeibniz_of_span span_range_tmul_one ?_
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ ⟨c, rfl⟩
    simp only [currentConformalProd_evalAt_one, nonUnitalMulLinearMap_apply, ← map_nsmul,
      ← map_add, ← TensorProduct.tmul_add]
    rw [two_nsmul, ← TensorProduct.tmul_add, ← two_nsmul, hB.transposedLeibniz b c a]

/-- Concrete instantiation of the current transposed Poisson conformal algebra on `R[X] ⊗[R] R[X]`
using the Wronskian transposed Poisson bracket of `Polynomial.derivative'`. -/
theorem isTPCA_current_polynomial_derivative' (R : Type*) [CommRing R] :
    IsTPCA (currentConformalProd (nonUnitalMulLinearMap R R[X]))
      (currentConformalProd (Polynomial.derivative' (R := R)).transposedBracket) :=
  isTPCA_current (Polynomial.isTransposedPoissonBracket_transposedBracket_derivative' R)

/-- Non-degeneracy witness for the current construction: over a nontrivial commutative ring `R`, the
current commutative associative conformal product on `R[X] ⊗[R] R[X]` is nonzero. -/
theorem currentConformalProd_mul_polynomial_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    currentConformalProd (nonUnitalMulLinearMap R R[X]) ≠ 0 := fun h ↦ by
  have h1 := congr_arg (fun q ↦ TensorProduct.lift (LinearMap.mul R R[X]) (q.coeff 0))
    (congr_fun (DFunLike.congr_fun h ((1 : R[X]) ⊗ₜ[R] (1 : R[X])))
      ((1 : R[X]) ⊗ₜ[R] (1 : R[X])))
  simp at h1

/-- Non-degeneracy witness for the current construction: over a nontrivial commutative ring `R`, the
current Lie conformal bracket induced by `(Polynomial.derivative').transposedBracket` on
`R[X] ⊗[R] R[X]` is nonzero. -/
theorem currentConformalProd_transposedBracket_derivative'_ne_zero (R : Type*) [CommRing R]
    [Nontrivial R] :
    currentConformalProd (Polynomial.derivative' (R := R)).transposedBracket ≠ 0 := fun h ↦ by
  have h1 := congr_arg (fun q ↦ TensorProduct.lift (LinearMap.mul R R[X]) (q.coeff 0))
    (congr_fun (DFunLike.congr_fun h ((1 : R[X]) ⊗ₜ[R] (1 : R[X])))
      ((1 : R[X]) ⊗ₜ[R] (X : R[X])))
  simp at h1

end CurrentTPCA

/-! ### 2. Direct Sum Transposed Poisson Conformal Algebra on `L₁ × L₂` -/

section DirectSumTPCA

section ProdSpaceExt

variable {R L₁ L₂ : Type*} [CommRing R]
  [AddCommGroup L₁] [Module R L₁] [Module R[X] L₁]
  [AddCommGroup L₂] [Module R L₂] [Module R[X] L₂]

private lemma coeff_mapLinear_local {σ A B : Type*} [AddCommGroup A] [Module R A] [Module R[X] A]
    [AddCommGroup B] [Module R B] [Module R[X] B] (f : A →ₗ[R[X]] B)
    (u : ConformalSpace R σ A) (m : σ →₀ ℕ) :
    (ConformalSpace.mapLinear f u).coeff m = f (u.coeff m) := by
  classical
  induction u using ConformalSpace.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp [hx, hy]
  | single k a =>
    rw [ConformalSpace.mapLinear_single, ConformalSpace.coeff_single, ConformalSpace.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp

/-- Two elements of `ConformalSpace R σ (L₁ × L₂)` are equal iff their `fst` and `snd` projections
are equal. -/
theorem conformalSpace_prod_eq_iff {σ : Type*} (u v : ConformalSpace R σ (L₁ × L₂)) :
    u = v ↔
      ConformalSpace.mapLinear (LinearMap.fst R[X] L₁ L₂) u =
        ConformalSpace.mapLinear (LinearMap.fst R[X] L₁ L₂) v ∧
      ConformalSpace.mapLinear (LinearMap.snd R[X] L₁ L₂) u =
        ConformalSpace.mapLinear (LinearMap.snd R[X] L₁ L₂) v := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  ext m
  · simpa [coeff_mapLinear_local] using DFunLike.congr_fun (congr_arg ConformalSpace.coeff h₁) m
  · simpa [coeff_mapLinear_local] using DFunLike.congr_fun (congr_arg ConformalSpace.coeff h₂) m

end ProdSpaceExt

private lemma polyModule_map_smul_poly {R A B : Type*} [CommRing R] [AddCommGroup A]
    [Module R[X] A] [AddCommGroup B] [Module R[X] B] (f : A →ₗ[R[X]] B) (p : R[X][X])
    (q : PolynomialModule R[X] A) :
    PolynomialModule.map R[X] f (p • q) = p • PolynomialModule.map R[X] f q := by
  rw [PolynomialModule.map_smul, Algebra.algebraMap_self, Polynomial.map_id]

private lemma polyModule_map_comp_poly {R A B : Type*} [CommRing R] [AddCommGroup A]
    [Module R[X] A] [AddCommGroup B] [Module R[X] B] (f : A →ₗ[R[X]] B) (p : R[X][X])
    (q : PolynomialModule R[X] A) :
    PolynomialModule.map R[X] f (PolynomialModule.comp p q) =
      PolynomialModule.comp p (PolynomialModule.map R[X] f q) :=
  PolynomialModule.induction_linear q (by simp)
    (fun _ _ hx hy ↦ by rw [map_add, map_add, map_add, map_add, hx, hy]) fun _ _ ↦ by
      rw [PolynomialModule.comp_single, polyModule_map_smul_poly, PolynomialModule.map_single,
        PolynomialModule.map_single, PolynomialModule.comp_single]

variable {R L₁ L₂ : Type*} [CommRing R]
  [AddCommGroup L₁] [Module R L₁] [Module R[X] L₁] [IsScalarTower R R[X] L₁]
  [AddCommGroup L₂] [Module R L₂] [Module R[X] L₂] [IsScalarTower R R[X] L₂]

/-- The *direct sum conformal `λ`-product* on `L₁ × L₂` defined componentwise by
`(x₁, x₂) ∘_λ (y₁, y₂) = (x₁ ∘¹_λ y₁, x₂ ∘²_λ y₂)`. -/
def prodConformalProd (c₁ : ConformalProd R L₁) (c₂ : ConformalProd R L₂) :
    ConformalProd R (L₁ × L₂) where
  toLinearMap :=
    LinearMap.mk₂ R
      (fun x y ↦
        PolynomialModule.map R[X] (LinearMap.inl R[X] L₁ L₂) (c₁ x.1 y.1) +
          PolynomialModule.map R[X] (LinearMap.inr R[X] L₁ L₂) (c₂ x.2 y.2))
      (fun x y z ↦ by
        change _ = (_ + _) + (_ + _)
        rw [Prod.fst_add, Prod.snd_add, c₁.map_add_left, c₂.map_add_left, map_add, map_add]; abel)
      (fun r x y ↦ by
        change _ = r • (_ + _)
        rw [Prod.smul_fst, Prod.smul_snd, c₁.map_smul_left, c₂.map_smul_left,
          LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, smul_add])
      (fun x y z ↦ by
        change _ = (_ + _) + (_ + _)
        rw [Prod.fst_add, Prod.snd_add, c₁.map_add_right, c₂.map_add_right, map_add, map_add]; abel)
      (fun r x y ↦ by
        change _ = r • (_ + _)
        rw [Prod.smul_fst, Prod.smul_snd, c₁.map_smul_right, c₂.map_smul_right,
          LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, smul_add])
  map_partial_left' x y := by
    change PolynomialModule.map R[X] _ (c₁ ((X : R[X]) • x).1 y.1) +
      PolynomialModule.map R[X] _ (c₂ ((X : R[X]) • x).2 y.2) = -(X : R[X][X]) • (_ + _)
    rw [Prod.smul_fst, Prod.smul_snd, c₁.map_partial_left, c₂.map_partial_left,
      polyModule_map_smul_poly, polyModule_map_smul_poly, smul_add]
  map_partial_right' x y := by
    change PolynomialModule.map R[X] _ (c₁ x.1 ((X : R[X]) • y).1) +
      PolynomialModule.map R[X] _ (c₂ x.2 ((X : R[X]) • y).2) = (C (X : R[X]) + X) • (_ + _)
    rw [Prod.smul_fst, Prod.smul_snd, c₁.map_partial_right, c₂.map_partial_right,
      polyModule_map_smul_poly, polyModule_map_smul_poly, smul_add]

/-- Definitional evaluation of `prodConformalProd`. -/
theorem prodConformalProd_def (c₁ : ConformalProd R L₁) (c₂ : ConformalProd R L₂)
    (x y : L₁ × L₂) :
    prodConformalProd c₁ c₂ x y =
      PolynomialModule.map R[X] (LinearMap.inl R[X] L₁ L₂) (c₁ x.1 y.1) +
        PolynomialModule.map R[X] (LinearMap.inr R[X] L₁ L₂) (c₂ x.2 y.2) := by rfl

/-- Pointwise evaluation of `prodConformalProd`. -/
@[simp, grind =]
theorem prodConformalProd_apply (c₁ : ConformalProd R L₁) (c₂ : ConformalProd R L₂)
    (x y : L₁ × L₂) :
    prodConformalProd c₁ c₂ x y =
      PolynomialModule.map R[X] (LinearMap.inl R[X] L₁ L₂) (c₁ x.1 y.1) +
        PolynomialModule.map R[X] (LinearMap.inr R[X] L₁ L₂) (c₂ x.2 y.2) := by rfl

/-- Conformal transpose distributes componentwise over `prodConformalProd`. -/
@[simp]
theorem prodConformalProd_op (c₁ : ConformalProd R L₁) (c₂ : ConformalProd R L₂) :
    (prodConformalProd c₁ c₂).op = prodConformalProd c₁.op c₂.op := by
  refine ConformalProd.ext_apply fun x y ↦ ?_
  rw [ConformalProd.op_def, prodConformalProd_apply, prodConformalProd_apply, map_add,
    ← polyModule_map_comp_poly, ← polyModule_map_comp_poly, ConformalProd.op_def,
    ConformalProd.op_def]

private lemma prodConformalProd_neg (c₁ : ConformalProd R L₁) (c₂ : ConformalProd R L₂) :
    prodConformalProd (-c₁) (-c₂) = -prodConformalProd c₁ c₂ :=
  ConformalProd.ext_apply fun x y ↦ by simp [prodConformalProd_apply, neg_add_rev, add_comm]

private lemma mapLinear_evalAt_of_map {σ A B : Type*} [AddCommGroup A] [Module R A] [Module R[X] A]
    [IsScalarTower R R[X] A] [AddCommGroup B] [Module R B] [Module R[X] B]
    [IsScalarTower R R[X] B] (f : A →ₗ[R[X]] B) (cA : ConformalProd R A) (cB : ConformalProd R B)
    (hf : ∀ x y : A, PolynomialModule.map R[X] f (cA x y) = cB (f x) (f y))
    (P : (MvPolynomial σ R)[X]) (u v : ConformalSpace R σ A) :
    ConformalSpace.mapLinear f (cA.evalAt P u v) =
      cB.evalAt P (ConformalSpace.mapLinear f u) (ConformalSpace.mapLinear f v) := by
  induction u using ConformalSpace.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | single m₁ x =>
    induction v using ConformalSpace.induction_linear with
    | zero => simp
    | add _ _ hy hz => simp only [map_add, hy, hz]
    | single m₂ y =>
      rw [cA.evalAt_single, ConformalSpace.mapLinear_specSMul, ConformalSpace.mapLinear_single,
        ConformalSpace.mapLinear_single, cB.evalAt_single, ← hf x y]
      congr 1
      exact PolynomialModule.induction_linear (cA x y) (by simp)
        (fun _ _ hp hq ↦ by simp only [map_add, hp, hq]) fun n w ↦ by
          rw [evalPolyModuleAt_single, PolynomialModule.map_single, evalPolyModuleAt_single,
            ConformalSpace.mapLinear_paramEnd, ConformalSpace.mapLinear_ofVal]

/-- First projection commutes with operator-valued evaluation of `prodConformalProd`. -/
theorem mapLinear_fst_prodConformalProd_evalAt {σ : Type*} (c₁ : ConformalProd R L₁)
    (c₂ : ConformalProd R L₂) (P : (MvPolynomial σ R)[X]) (u v : ConformalSpace R σ (L₁ × L₂)) :
    ConformalSpace.mapLinear (LinearMap.fst R[X] L₁ L₂) ((prodConformalProd c₁ c₂).evalAt P u v) =
      c₁.evalAt P (ConformalSpace.mapLinear (LinearMap.fst R[X] L₁ L₂) u)
        (ConformalSpace.mapLinear (LinearMap.fst R[X] L₁ L₂) v) :=
  mapLinear_evalAt_of_map _ _ _ (fun x y ↦ by
    rw [prodConformalProd_apply, map_add]
    have h₁ : PolynomialModule.map R[X] (LinearMap.fst R[X] L₁ L₂)
        (PolynomialModule.map R[X] (LinearMap.inl R[X] L₁ L₂) (c₁ x.1 y.1)) = c₁ x.1 y.1 :=
      PolynomialModule.induction_linear (c₁ x.1 y.1) (by simp)
        (fun _ _ hp hq ↦ by simp [hp, hq]) (fun _ _ ↦ by simp)
    have h₂ : PolynomialModule.map R[X] (LinearMap.fst R[X] L₁ L₂)
        (PolynomialModule.map R[X] (LinearMap.inr R[X] L₁ L₂) (c₂ x.2 y.2)) = 0 :=
      PolynomialModule.induction_linear (c₂ x.2 y.2) (by simp)
        (fun _ _ hp hq ↦ by simp [hp, hq]) (fun _ _ ↦ by simp)
    rw [h₁, h₂, add_zero]; rfl) P u v

/-- Second projection commutes with operator-valued evaluation of `prodConformalProd`. -/
theorem mapLinear_snd_prodConformalProd_evalAt {σ : Type*} (c₁ : ConformalProd R L₁)
    (c₂ : ConformalProd R L₂) (P : (MvPolynomial σ R)[X]) (u v : ConformalSpace R σ (L₁ × L₂)) :
    ConformalSpace.mapLinear (LinearMap.snd R[X] L₁ L₂) ((prodConformalProd c₁ c₂).evalAt P u v) =
      c₂.evalAt P (ConformalSpace.mapLinear (LinearMap.snd R[X] L₁ L₂) u)
        (ConformalSpace.mapLinear (LinearMap.snd R[X] L₁ L₂) v) :=
  mapLinear_evalAt_of_map _ _ _ (fun x y ↦ by
    rw [prodConformalProd_apply, map_add]
    have h₁ : PolynomialModule.map R[X] (LinearMap.snd R[X] L₁ L₂)
        (PolynomialModule.map R[X] (LinearMap.inl R[X] L₁ L₂) (c₁ x.1 y.1)) = 0 :=
      PolynomialModule.induction_linear (c₁ x.1 y.1) (by simp)
        (fun _ _ hp hq ↦ by simp [hp, hq]) (fun _ _ ↦ by simp)
    have h₂ : PolynomialModule.map R[X] (LinearMap.snd R[X] L₁ L₂)
        (PolynomialModule.map R[X] (LinearMap.inr R[X] L₁ L₂) (c₂ x.2 y.2)) = c₂ x.2 y.2 :=
      PolynomialModule.induction_linear (c₂ x.2 y.2) (by simp)
        (fun _ _ hp hq ↦ by simp [hp, hq]) (fun _ _ ↦ by simp)
    rw [h₁, h₂, zero_add]; rfl) P u v

/-- Direct sum closure for noncommutative transposed Poisson conformal algebras: the componentwise
product `(L₁ × L₂, prodConformalProd circ₁ circ₂, prodConformalProd br₁ br₂)` of two
noncommutative transposed Poisson conformal algebras over `R` is a noncommutative transposed Poisson
conformal algebra. -/
theorem IsNoncommTPCA.prod {circ₁ br₁ : ConformalProd R L₁} {circ₂ br₂ : ConformalProd R L₂}
    (h₁ : IsNoncommTPCA circ₁ br₁) (h₂ : IsNoncommTPCA circ₂ br₂) :
    IsNoncommTPCA (prodConformalProd circ₁ circ₂) (prodConformalProd br₁ br₂) := by
  rcases isNoncommTPCA_iff.mp h₁ with ⟨ha₁, hlie₁, htl₁⟩
  rcases isNoncommTPCA_iff.mp h₂ with ⟨ha₂, hlie₂, htl₂⟩
  rcases ConformalProd.isLieConformal_iff.mp hlie₁ with ⟨hsk₁, hj₁⟩
  rcases ConformalProd.isLieConformal_iff.mp hlie₂ with ⟨hsk₂, hj₂⟩
  refine isNoncommTPCA_iff.mpr ⟨ConformalProd.isAssociative_iff.mpr fun x y z ↦ ?_,
    ConformalProd.isLieConformal_iff.mpr ⟨ConformalProd.isSkewSymmetric_iff.mpr fun x y ↦ ?_,
      ConformalProd.isJacobi_iff.mpr fun x y z ↦ ?_⟩,
    isTransposedConformalLeibniz_iff.mpr fun x y z ↦ ?_⟩
  · rw [conformalSpace_prod_eq_iff]
    simp only [mapLinear_fst_prodConformalProd_evalAt, mapLinear_snd_prodConformalProd_evalAt,
      ConformalSpace.mapLinear_ofVal, LinearMap.fst_apply, LinearMap.snd_apply]
    exact ⟨ConformalProd.isAssociative_iff.mp ha₁ x.1 y.1 z.1,
      ConformalProd.isAssociative_iff.mp ha₂ x.2 y.2 z.2⟩
  · rw [prodConformalProd_op, hsk₁.op_eq, hsk₂.op_eq, prodConformalProd_neg,
      ConformalProd.neg_apply, neg_neg]
  · rw [conformalSpace_prod_eq_iff]
    simp only [map_add, mapLinear_fst_prodConformalProd_evalAt,
      mapLinear_snd_prodConformalProd_evalAt, ConformalSpace.mapLinear_ofVal, LinearMap.fst_apply,
      LinearMap.snd_apply]
    exact ⟨ConformalProd.isJacobi_iff.mp hj₁ x.1 y.1 z.1,
      ConformalProd.isJacobi_iff.mp hj₂ x.2 y.2 z.2⟩
  · rw [conformalSpace_prod_eq_iff]
    simp only [map_nsmul, map_add, mapLinear_fst_prodConformalProd_evalAt,
      mapLinear_snd_prodConformalProd_evalAt, ConformalSpace.mapLinear_ofVal, LinearMap.fst_apply,
      LinearMap.snd_apply]
    exact ⟨isTransposedConformalLeibniz_iff.mp htl₁ x.1 y.1 z.1,
      isTransposedConformalLeibniz_iff.mp htl₂ x.2 y.2 z.2⟩

/-- Direct sum closure for transposed Poisson conformal algebras: the componentwise product
`(L₁ × L₂, prodConformalProd circ₁ circ₂, prodConformalProd br₁ br₂)` of two transposed Poisson
conformal algebras over any commutative ring `R` is a transposed Poisson conformal algebra. -/
theorem isTPCA_prod {circ₁ br₁ : ConformalProd R L₁} {circ₂ br₂ : ConformalProd R L₂}
    (h₁ : IsTPCA circ₁ br₁) (h₂ : IsTPCA circ₂ br₂) :
    IsTPCA (prodConformalProd circ₁ circ₂) (prodConformalProd br₁ br₂) := by
  rcases isNoncommTPCA_iff.mp (h₁.isNoncommTPCA.prod h₂.isNoncommTPCA) with ⟨ha, hlie, htl⟩
  have hc₁ := (ConformalProd.isCommAssociative_iff.mp (isTPCA_iff.mp h₁).1).1
  have hc₂ := (ConformalProd.isCommAssociative_iff.mp (isTPCA_iff.mp h₂).1).1
  refine isTPCA_iff.mpr ⟨ConformalProd.isCommAssociative_iff.mpr ⟨?_, ha⟩, hlie, htl⟩
  exact ConformalProd.isCommutative_iff.mpr fun x y ↦ by
    rw [prodConformalProd_op, hc₁.op_eq, hc₂.op_eq]

end DirectSumTPCA

end Papers.arxiv_2603_14735
