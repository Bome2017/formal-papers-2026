module

public import PaperLib.RingTheory.RotaBaxter.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# Preliminaries on the Four-Dimensional Grassmann Algebra (`arXiv:2609.07377v2`)

This module formalizes Section 2 (*Preliminaries*) of Kamran Shakoor and Noor-ul-Ain,
*The Classification of the Rota-Baxter Operators on Four-dimensional Grassmann Algebra*
(`arXiv:2609.07377v2`, `The_Classification_of_the_R.-B._Operators_on_4-dim_Grassmann_Algebra.tex`).

Working directly on Mathlib's canonical exterior algebra `ExteriorAlgebra R (Fin 2 → R)`, we
establish:

1. The explicit `R`-algebra isomorphism `ExteriorAlgebra.finTwoQuaternionAlgEquiv` identifying
   `ExteriorAlgebra R (Fin 2 → R)` with the degenerate generalized quaternion algebra
   `QuaternionAlgebra R (0 : R) (0 : R) (0 : R)`.
2. The canonical four-element `R`-basis `ExteriorAlgebra.finTwoBasis` corresponding to
   `{e₀ = 1, e₁, e₂, e₃ = e₁ ∧ e₂}`, its coordinate formulas for addition and multiplication,
   the rank-four identity `ExteriorAlgebra.finrank_finTwo`, and the complete basis multiplication
   table.
3. The `ℤ/2ℤ` even/odd grading (`ExteriorAlgebra.finTwoEvenSubmodule`,
   `ExteriorAlgebra.finTwoOddSubmodule`), graded supercommutativity, non-commutativity over `ℝ`,
   non-invertibility of odd generators, square-zero nilpotency of the augmentation ideal
   `ExteriorAlgebra.finTwoAugIdeal`, the one-dimensional socle/two-sided ideal spanned by `e₃`,
   and the identification of the center over `ℝ` with `ExteriorAlgebra.finTwoEvenSubmodule ℝ`.
4. The basis reduction criterion `ExteriorAlgebra.isRotaBaxterOperator_finTwo_iff_forall_basis`
   for Rota–Baxter operators of arbitrary weight `w` and the four-block diagonal matrix operators
   `Matrix.fourBlockDiag` and `Matrix.fourBlockCol` representing `M(4)` and `η(4)`.

## Main declarations

- `ExteriorAlgebra.finTwoQuaternionAlgEquiv`: canonical `R`-algebra isomorphism
  `ExteriorAlgebra R (Fin 2 → R) ≃ₐ[R] QuaternionAlgebra R (0 : R) (0 : R) (0 : R)`.
- `ExteriorAlgebra.finTwoBasis`: standard `4`-element `R`-basis `{1, e₁, e₂, e₁ * e₂}` of
  `ExteriorAlgebra R (Fin 2 → R)`.
- `ExteriorAlgebra.finTwoEvenSubmodule`, `ExteriorAlgebra.finTwoOddSubmodule`: even and odd
  homogeneous `R`-submodules `span {e₀, e₃}` and `span {e₁, e₂}`.
- `ExteriorAlgebra.finTwoAugAlgHom`, `ExteriorAlgebra.finTwoAugIdeal`: scalar augmentation
  `R`-algebra homomorphism and its square-zero augmentation ideal `A₁ ⊕ span {e₃}`.
- `ExteriorAlgebra.isRotaBaxterOperator_finTwo_iff_forall_basis`: reduction of the weight-`w`
  Rota–Baxter identity on `ExteriorAlgebra R (Fin 2 → R)` to the `16` basis pairs `(eᵢ, eⱼ)`.
- `Matrix.fourBlockDiag`, `Matrix.fourBlockCol`: `4`-fold block-diagonal matrix `M(4)` on
  `Fin 4 × m` by `Fin 4 × n` and its `16 × 4` column-vector specialization `η(4)`.

## Source correspondence

- `The_Classification_of_the_R.-B._Operators_on_4-dim_Grassmann_Algebra.tex`, Section 2.1:
  - Basis `{e₀, e₁, e₂, e₃}` and dimension `4`: `ExteriorAlgebra.finTwoBasis`,
    `ExteriorAlgebra.finTwoBasis_zero`, `ExteriorAlgebra.finTwoBasis_one`,
    `ExteriorAlgebra.finTwoBasis_two`, `ExteriorAlgebra.finTwoBasis_three`,
    `ExteriorAlgebra.finrank_finTwo`.
  - Multiplication table: `ExteriorAlgebra.finTwoBasis_zero_mul`,
    `ExteriorAlgebra.mul_finTwoBasis_zero`, `ExteriorAlgebra.finTwoBasis_zero_sq`,
    `ExteriorAlgebra.finTwoBasis_one_sq`, `ExteriorAlgebra.finTwoBasis_two_sq`,
    `ExteriorAlgebra.finTwoBasis_three_sq`, `ExteriorAlgebra.finTwoBasis_one_mul_self`,
    `ExteriorAlgebra.finTwoBasis_two_mul_self`, `ExteriorAlgebra.finTwoBasis_three_mul_self`,
    `ExteriorAlgebra.finTwoBasis_one_mul_two`, `ExteriorAlgebra.finTwoBasis_two_mul_one`,
    `ExteriorAlgebra.finTwoBasis_one_mul_three`, `ExteriorAlgebra.finTwoBasis_three_mul_one`,
    `ExteriorAlgebra.finTwoBasis_two_mul_three`, `ExteriorAlgebra.finTwoBasis_three_mul_two`.
  - `ℤ/2ℤ`-grading, supercommutativity, non-commutativity, nilpotency, socle, and center:
    `ExteriorAlgebra.finTwoEvenSubmodule`, `ExteriorAlgebra.finTwoOddSubmodule`,
    `ExteriorAlgebra.mem_finTwoEvenSubmodule_iff`, `ExteriorAlgebra.mem_finTwoOddSubmodule_iff`,
    `ExteriorAlgebra.isCompl_finTwoEvenSubmodule_finTwoOddSubmodule`,
    `ExteriorAlgebra.mul_comm_of_mem_finTwoEvenSubmodule`,
    `ExteriorAlgebra.mul_eq_neg_mul_of_mem_finTwoOddSubmodule`,
    `ExteriorAlgebra.not_mul_comm_finTwo_real`, `ExteriorAlgebra.not_isUnit_finTwoBasis_one`,
    `ExteriorAlgebra.finTwoAugAlgHom`, `ExteriorAlgebra.finTwoAugIdeal`,
    `ExteriorAlgebra.finTwoAugIdeal_restrictScalars`,
    `ExteriorAlgebra.mul_self_eq_zero_of_mem_finTwoAugIdeal`,
    `ExteriorAlgebra.isNilpotent_of_mem_finTwoAugIdeal`,
    `ExteriorAlgebra.finrank_span_finTwoBasis_three_real`,
    `ExteriorAlgebra.ideal_span_finTwoBasis_three_restrictScalars`,
    `ExteriorAlgebra.mul_mem_ideal_span_finTwoBasis_three_right`,
    `ExteriorAlgebra.coe_span_finTwoBasis_three_eq_annihilator`,
    `ExteriorAlgebra.coe_span_finTwoBasis_three_real`,
    `ExteriorAlgebra.finTwoEvenSubmodule_le_center`,
    `ExteriorAlgebra.center_finTwo_toSubmodule_real`.
  - Coordinate addition and multiplication:
    `ExteriorAlgebra.finTwoBasis_repr_sum`, `ExteriorAlgebra.finTwoBasis_sum_repr`,
    `ExteriorAlgebra.ext_finTwoBasis`, `ExteriorAlgebra.finTwoBasis_repr_mul_zero`,
    `ExteriorAlgebra.finTwoBasis_repr_mul_one`, `ExteriorAlgebra.finTwoBasis_repr_mul_two`,
    `ExteriorAlgebra.finTwoBasis_repr_mul_three`, `ExteriorAlgebra.sum_smul_finTwoBasis_add`,
    `ExteriorAlgebra.sum_smul_finTwoBasis_mul`.
- `The_Classification_of_the_R.-B._Operators_on_4-dim_Grassmann_Algebra.tex`, Section 2.1,
  Remark 2.1 on degeneration of generalized quaternion algebras:
  `ExteriorAlgebra.finTwoQuaternionAlgEquiv`,
  `ExteriorAlgebra.finTwoQuaternionAlgEquiv_def`,
  `ExteriorAlgebra.finTwoQuaternionAlgEquiv_symm_def`,
  `ExteriorAlgebra.finTwoQuaternionAlgEquiv_ι`,
  `ExteriorAlgebra.finTwoQuaternionAlgEquiv_ι_single_zero`,
  `ExteriorAlgebra.finTwoQuaternionAlgEquiv_ι_single_one`,
  `ExteriorAlgebra.finTwoQuaternionAlgEquiv_symm_mk`.
- `The_Classification_of_the_R.-B._Operators_on_4-dim_Grassmann_Algebra.tex`, Section 2.2:
  - Rota–Baxter operators of weight `w`: `IsRotaBaxterOperator` (re-exported from
    `PaperLib.RingTheory.RotaBaxter.Basic`) and
    `ExteriorAlgebra.isRotaBaxterOperator_finTwo_iff_forall_basis`.
  - Matrix convention `M(4)` and `η(4)`: `Matrix.fourBlockDiag`, `Matrix.fourBlockDiag_def`,
    `Matrix.fourBlockDiag_apply`, `Matrix.fourBlockDiag_transpose`, `Matrix.fourBlockCol`,
    `Matrix.fourBlockCol_def`, `Matrix.fourBlockCol_apply`, `Matrix.fourBlockCol_transpose`,
    `Matrix.fourBlockCol_eq_reindex_fourBlockDiag`,
    `Matrix.fourBlockCol_transpose_eq_reindex_fourBlockDiag`.
-/

public section

namespace Papers.«arxiv_2609_07377»

namespace ExteriorAlgebra

open _root_.ExteriorAlgebra

section QuaternionEquiv

section Helpers

variable {R : Type*} [CommRing R]

private lemma ι_single_one_mul_zero :
    ι R (Pi.single 1 1 : Fin 2 → R) * ι R (Pi.single 0 1 : Fin 2 → R) =
      -(ι R (Pi.single 0 1 : Fin 2 → R) * ι R (Pi.single 1 1 : Fin 2 → R)) :=
  eq_neg_of_add_eq_zero_left
    (ι_add_mul_swap (R := R) (Pi.single 1 1 : Fin 2 → R) (Pi.single 0 1 : Fin 2 → R))

private lemma ι_single_zero_mul_vol :
    ι R (Pi.single 0 1 : Fin 2 → R) *
        (ι R (Pi.single 0 1 : Fin 2 → R) * ι R (Pi.single 1 1 : Fin 2 → R)) = 0 := by
  rw [← mul_assoc, ι_sq_zero, zero_mul]

private lemma vol_mul_ι_single_one :
    (ι R (Pi.single 0 1 : Fin 2 → R) * ι R (Pi.single 1 1 : Fin 2 → R)) *
        ι R (Pi.single 1 1 : Fin 2 → R) = 0 := by
  rw [mul_assoc, ι_sq_zero, mul_zero]

private lemma ι_single_one_mul_vol :
    ι R (Pi.single 1 1 : Fin 2 → R) *
        (ι R (Pi.single 0 1 : Fin 2 → R) * ι R (Pi.single 1 1 : Fin 2 → R)) = 0 := by
  rw [← mul_assoc, ι_single_one_mul_zero, neg_mul, mul_assoc, ι_sq_zero, mul_zero, neg_zero]

private lemma vol_mul_ι_single_zero :
    (ι R (Pi.single 0 1 : Fin 2 → R) * ι R (Pi.single 1 1 : Fin 2 → R)) *
        ι R (Pi.single 0 1 : Fin 2 → R) = 0 := by
  rw [mul_assoc, ι_single_one_mul_zero, mul_neg, ← mul_assoc, ι_sq_zero, zero_mul, neg_zero]

private lemma vol_mul_vol :
    (ι R (Pi.single 0 1 : Fin 2 → R) * ι R (Pi.single 1 1 : Fin 2 → R)) *
        (ι R (Pi.single 0 1 : Fin 2 → R) * ι R (Pi.single 1 1 : Fin 2 → R)) = 0 := by
  rw [← mul_assoc, vol_mul_ι_single_zero, zero_mul]

variable (R) in
private def finTwoToQuaternionLinear :
    (Fin 2 → R) →ₗ[R] QuaternionAlgebra R (0 : R) (0 : R) (0 : R) where
  toFun v := ⟨0, v 0, v 1, 0⟩
  map_add' u v := by ext <;> simp
  map_smul' c v := by ext <;> simp

private lemma finTwoToQuaternionLinear_sq_zero (v : Fin 2 → R) :
    finTwoToQuaternionLinear R v * finTwoToQuaternionLinear R v = 0 := by
  ext <;> simp [finTwoToQuaternionLinear]
  ring

variable (R) in
private def finTwoToQuaternionAlgHom :
    ExteriorAlgebra R (Fin 2 → R) →ₐ[R] QuaternionAlgebra R (0 : R) (0 : R) (0 : R) :=
  ExteriorAlgebra.lift R ⟨finTwoToQuaternionLinear R, finTwoToQuaternionLinear_sq_zero⟩

variable (R) in
private def quaternionToFinTwoAlgHom :
    QuaternionAlgebra R (0 : R) (0 : R) (0 : R) →ₐ[R] ExteriorAlgebra R (Fin 2 → R) where
  toFun q :=
    algebraMap R (ExteriorAlgebra R (Fin 2 → R)) q.re +
      q.imI • ι R (Pi.single 0 1) +
      q.imJ • ι R (Pi.single 1 1) +
      q.imK • (ι R (Pi.single 0 1) * ι R (Pi.single 1 1))
  map_one' := by simp
  map_mul' a b := by
    let u₁ : ExteriorAlgebra R (Fin 2 → R) := ι R (Pi.single 0 1)
    let u₂ : ExteriorAlgebra R (Fin 2 → R) := ι R (Pi.single 1 1)
    change
      (algebraMap R _ (a * b).re + (a * b).imI • u₁ + (a * b).imJ • u₂ +
          (a * b).imK • (u₁ * u₂)) =
        (algebraMap R _ a.re + a.imI • u₁ + a.imJ • u₂ + a.imK • (u₁ * u₂)) *
          (algebraMap R _ b.re + b.imI • u₁ + b.imJ • u₂ + b.imK • (u₁ * u₂))
    have hu11 : u₁ * u₁ = 0 := ι_sq_zero _
    have hu22 : u₂ * u₂ = 0 := ι_sq_zero _
    have hu21 : u₂ * u₁ = -(u₁ * u₂) := ι_single_one_mul_zero
    have hu1v : u₁ * (u₁ * u₂) = 0 := ι_single_zero_mul_vol
    have hvu1 : (u₁ * u₂) * u₁ = 0 := vol_mul_ι_single_zero
    have hu2v : u₂ * (u₁ * u₂) = 0 := ι_single_one_mul_vol
    have hvu2 : (u₁ * u₂) * u₂ = 0 := vol_mul_ι_single_one
    have hvv : (u₁ * u₂) * (u₁ * u₂) = 0 := vol_mul_vol
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one]
    simp only [add_mul, mul_add, smul_mul_assoc]
    simp only [mul_smul_comm, smul_smul, one_mul, mul_one, hu11, hu22, hu21, hu1v, hvu1, hu2v,
      hvu2, hvv, smul_zero, smul_neg, add_zero]
    simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
      QuaternionAlgebra.imK_mul, zero_mul, mul_zero, add_zero, sub_zero]
    rw [sub_eq_add_neg]
    simp only [add_smul, neg_smul]
    abel
  map_zero' := by simp
  map_add' a b := by
    simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
      QuaternionAlgebra.imK_add, map_add, add_smul]
    abel
  commutes' r := by
    simp [QuaternionAlgebra.algebraMap_eq]

private lemma finTwo_eq_sum_single (v : Fin 2 → R) :
    v 0 • (Pi.single 0 1 : Fin 2 → R) + v 1 • (Pi.single 1 1 : Fin 2 → R) = v := by
  ext i
  fin_cases i <;> simp

end Helpers

/-- Canonical `R`-algebra isomorphism identifying the rank-`2` exterior algebra
`ExteriorAlgebra R (Fin 2 → R)` with the degenerate generalized quaternion algebra
`QuaternionAlgebra R (0 : R) (0 : R) (0 : R)`. -/
def finTwoQuaternionAlgEquiv (R : Type*) [CommRing R] :
    ExteriorAlgebra R (Fin 2 → R) ≃ₐ[R] QuaternionAlgebra R (0 : R) (0 : R) (0 : R) :=
  AlgEquiv.ofAlgHom (finTwoToQuaternionAlgHom R) (quaternionToFinTwoAlgHom R)
    (AlgHom.ext fun q ↦ by
      ext <;>
        simp [finTwoToQuaternionAlgHom, finTwoToQuaternionLinear, quaternionToFinTwoAlgHom,
          QuaternionAlgebra.algebraMap_eq])
    (hom_ext <| LinearMap.ext fun v ↦ by
      simp only [AlgHom.comp_toLinearMap, LinearMap.comp_apply, AlgHom.coe_toLinearMap,
        AlgHom.id_apply]
      change quaternionToFinTwoAlgHom R (finTwoToQuaternionAlgHom R (ι R v)) = ι R v
      simp only [finTwoToQuaternionAlgHom, lift_ι_apply, finTwoToQuaternionLinear,
        LinearMap.coe_mk, AddHom.coe_mk, quaternionToFinTwoAlgHom, AlgHom.coe_mk, RingHom.coe_mk,
        MonoidHom.coe_mk, OneHom.coe_mk, map_zero, zero_add, zero_smul, add_zero, ← map_smul,
        ← map_add, finTwo_eq_sum_single])

section QuaternionEquivAPI

variable {R : Type*} [CommRing R]

lemma finTwoQuaternionAlgEquiv_def (x : ExteriorAlgebra R (Fin 2 → R)) :
    finTwoQuaternionAlgEquiv R x =
      ExteriorAlgebra.lift R
        ⟨{ toFun := fun v ↦ ⟨0, v 0, v 1, 0⟩
           map_add' := fun u v ↦ by ext <;> simp
           map_smul' := fun c v ↦ by ext <;> simp },
         fun v ↦ by ext <;> simp; ring⟩ x := by
  rfl

lemma finTwoQuaternionAlgEquiv_symm_def (q : QuaternionAlgebra R (0 : R) (0 : R) (0 : R)) :
    (finTwoQuaternionAlgEquiv R).symm q =
      algebraMap R (ExteriorAlgebra R (Fin 2 → R)) q.re +
        q.imI • ι R (Pi.single 0 1) +
        q.imJ • ι R (Pi.single 1 1) +
        q.imK • (ι R (Pi.single 0 1) * ι R (Pi.single 1 1)) := by
  rfl

@[simp, grind =]
lemma finTwoQuaternionAlgEquiv_ι (v : Fin 2 → R) :
    finTwoQuaternionAlgEquiv R (ι R v) = ⟨0, v 0, v 1, 0⟩ := by
  simp [finTwoQuaternionAlgEquiv_def]

@[grind =]
lemma finTwoQuaternionAlgEquiv_ι_single_zero :
    finTwoQuaternionAlgEquiv R (ι R (Pi.single 0 1)) = ⟨0, 1, 0, 0⟩ := by
  simp

@[grind =]
lemma finTwoQuaternionAlgEquiv_ι_single_one :
    finTwoQuaternionAlgEquiv R (ι R (Pi.single 1 1)) = ⟨0, 0, 1, 0⟩ := by
  simp

@[simp, grind =]
lemma finTwoQuaternionAlgEquiv_symm_mk (x₀ x₁ x₂ x₃ : R) :
    (finTwoQuaternionAlgEquiv R).symm ⟨x₀, x₁, x₂, x₃⟩ =
      algebraMap R (ExteriorAlgebra R (Fin 2 → R)) x₀ +
        x₁ • ι R (Pi.single 0 1) +
        x₂ • ι R (Pi.single 1 1) +
        x₃ • (ι R (Pi.single 0 1) * ι R (Pi.single 1 1)) := by
  rfl

end QuaternionEquivAPI

end QuaternionEquiv

section StandardBasis

/-- Standard `4`-element `R`-basis `{1, e₁, e₂, e₁ * e₂}` of `ExteriorAlgebra R (Fin 2 → R)`,
constructed by transporting `(finTwoQuaternionAlgEquiv R).toLinearEquiv` through
`QuaternionAlgebra.equivTuple` and `Finsupp.equivFunOnFinite.symm`. -/
noncomputable def finTwoBasis (R : Type*) [CommRing R] :
    Module.Basis (Fin 4) R (ExteriorAlgebra R (Fin 2 → R)) :=
  Module.Basis.ofRepr <|
    (finTwoQuaternionAlgEquiv R).toLinearEquiv.trans <|
      (QuaternionAlgebra.linearEquivTuple (0 : R) (0 : R) (0 : R)).trans <|
        (Finsupp.linearEquivFunOnFinite R R (Fin 4)).symm

section BasisAPI

variable {R : Type*} [CommRing R]

lemma finTwoBasis_def :
    finTwoBasis R =
      Module.Basis.ofRepr
        ((finTwoQuaternionAlgEquiv R).toLinearEquiv.trans
          ((QuaternionAlgebra.linearEquivTuple (0 : R) (0 : R) (0 : R)).trans
            (Finsupp.linearEquivFunOnFinite R R (Fin 4)).symm)) := by
  rfl

private lemma finTwoBasis_repr_apply_eq_tuple (x : ExteriorAlgebra R (Fin 2 → R)) (k : Fin 4) :
    (finTwoBasis R).repr x k =
      QuaternionAlgebra.equivTuple (0 : R) (0 : R) (0 : R) (finTwoQuaternionAlgEquiv R x) k := by
  rfl

@[simp, grind =]
lemma finTwoBasis_zero : finTwoBasis R 0 = 1 := by
  apply (finTwoBasis R).repr.injective
  ext k
  rw [Module.Basis.repr_self]
  fin_cases k <;> simp [finTwoBasis_repr_apply_eq_tuple]

@[simp, grind =]
lemma finTwoBasis_one : finTwoBasis R 1 = ι R (Pi.single 0 1) := by
  apply (finTwoBasis R).repr.injective
  ext k
  rw [Module.Basis.repr_self]
  fin_cases k <;> simp [finTwoBasis_repr_apply_eq_tuple]

@[simp, grind =]
lemma finTwoBasis_two : finTwoBasis R 2 = ι R (Pi.single 1 1) := by
  apply (finTwoBasis R).repr.injective
  ext k
  rw [Module.Basis.repr_self]
  fin_cases k <;> simp [finTwoBasis_repr_apply_eq_tuple]

@[simp, grind =]
lemma finTwoBasis_three : finTwoBasis R 3 = ι R (Pi.single 0 1) * ι R (Pi.single 1 1) := by
  apply (finTwoBasis R).repr.injective
  ext k
  rw [Module.Basis.repr_self]
  fin_cases k <;> simp [finTwoBasis_repr_apply_eq_tuple]

@[simp, grind =]
lemma finTwoBasis_repr_one :
    (finTwoBasis R).repr (1 : ExteriorAlgebra R (Fin 2 → R)) = Finsupp.single 0 1 := by
  rw [← finTwoBasis_zero, Module.Basis.repr_self]

@[simp, grind =]
lemma finTwoBasis_repr_algebraMap (r : R) :
    (finTwoBasis R).repr (algebraMap R (ExteriorAlgebra R (Fin 2 → R)) r) = Finsupp.single 0 r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, finTwoBasis_repr_one, Finsupp.smul_single,
    smul_eq_mul, mul_one]

@[simp, grind =]
lemma finTwoBasis_repr_ι_zero (v : Fin 2 → R) :
    (finTwoBasis R).repr (ι R v) 0 = 0 := by
  simp [finTwoBasis_repr_apply_eq_tuple]

@[simp, grind =]
lemma finTwoBasis_repr_ι_one (v : Fin 2 → R) :
    (finTwoBasis R).repr (ι R v) 1 = v 0 := by
  simp [finTwoBasis_repr_apply_eq_tuple]

@[simp, grind =]
lemma finTwoBasis_repr_ι_two (v : Fin 2 → R) :
    (finTwoBasis R).repr (ι R v) 2 = v 1 := by
  simp [finTwoBasis_repr_apply_eq_tuple]

@[simp, grind =]
lemma finTwoBasis_repr_ι_three (v : Fin 2 → R) :
    (finTwoBasis R).repr (ι R v) 3 = 0 := by
  simp [finTwoBasis_repr_apply_eq_tuple]

@[grind =]
lemma finTwoBasis_repr_symm_apply (v : Fin 4 →₀ R) :
    (finTwoBasis R).repr.symm v = ∑ i : Fin 4, v i • finTwoBasis R i := by
  rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  intro i
  exact zero_smul R (finTwoBasis R i)

/-- Coordinate extraction on a `Fin 4`-indexed linear combination along `finTwoBasis R`. -/
theorem finTwoBasis_repr_sum (c : Fin 4 → R) (k : Fin 4) :
    (finTwoBasis R).repr (∑ i : Fin 4, c i • finTwoBasis R i) k = c k :=
  congr_fun ((finTwoBasis R).repr_sum_self c) k

/-- Degree-`0` (`e₀`) coordinate of a product in `ExteriorAlgebra R (Fin 2 → R)`. -/
@[simp, grind =]
theorem finTwoBasis_repr_mul_zero (x y : ExteriorAlgebra R (Fin 2 → R)) :
    (finTwoBasis R).repr (x * y) 0 =
      (finTwoBasis R).repr x 0 * (finTwoBasis R).repr y 0 := by
  simp [finTwoBasis_repr_apply_eq_tuple]

/-- First odd (`e₁`) coordinate of a product in `ExteriorAlgebra R (Fin 2 → R)`. -/
@[simp, grind =]
theorem finTwoBasis_repr_mul_one (x y : ExteriorAlgebra R (Fin 2 → R)) :
    (finTwoBasis R).repr (x * y) 1 =
      (finTwoBasis R).repr x 0 * (finTwoBasis R).repr y 1 +
        (finTwoBasis R).repr x 1 * (finTwoBasis R).repr y 0 := by
  simp [finTwoBasis_repr_apply_eq_tuple]

/-- Second odd (`e₂`) coordinate of a product in `ExteriorAlgebra R (Fin 2 → R)`. -/
@[simp, grind =]
theorem finTwoBasis_repr_mul_two (x y : ExteriorAlgebra R (Fin 2 → R)) :
    (finTwoBasis R).repr (x * y) 2 =
      (finTwoBasis R).repr x 0 * (finTwoBasis R).repr y 2 +
        (finTwoBasis R).repr x 2 * (finTwoBasis R).repr y 0 := by
  simp [finTwoBasis_repr_apply_eq_tuple]

/-- Top-degree (`e₃`) coordinate of a product in `ExteriorAlgebra R (Fin 2 → R)`. -/
@[simp, grind =]
theorem finTwoBasis_repr_mul_three (x y : ExteriorAlgebra R (Fin 2 → R)) :
    (finTwoBasis R).repr (x * y) 3 =
      (finTwoBasis R).repr x 0 * (finTwoBasis R).repr y 3 +
        (finTwoBasis R).repr x 1 * (finTwoBasis R).repr y 2 -
        (finTwoBasis R).repr x 2 * (finTwoBasis R).repr y 1 +
        (finTwoBasis R).repr x 3 * (finTwoBasis R).repr y 0 := by
  simp [finTwoBasis_repr_apply_eq_tuple]

/-- Explicit four-term coordinate decomposition of any element of `ExteriorAlgebra R (Fin 2 → R)`
along `finTwoBasis R`. -/
theorem finTwoBasis_sum_repr (x : ExteriorAlgebra R (Fin 2 → R)) :
    (finTwoBasis R).repr x 0 • finTwoBasis R 0 +
      (finTwoBasis R).repr x 1 • finTwoBasis R 1 +
      (finTwoBasis R).repr x 2 • finTwoBasis R 2 +
      (finTwoBasis R).repr x 3 • finTwoBasis R 3 = x := by
  simpa only [Fin.sum_univ_four, add_assoc] using (finTwoBasis R).sum_repr x

/-- Two elements of `ExteriorAlgebra R (Fin 2 → R)` are equal if their four coordinates with
respect to `finTwoBasis R` agree. -/
theorem ext_finTwoBasis {x y : ExteriorAlgebra R (Fin 2 → R)}
    (h0 : (finTwoBasis R).repr x 0 = (finTwoBasis R).repr y 0)
    (h1 : (finTwoBasis R).repr x 1 = (finTwoBasis R).repr y 1)
    (h2 : (finTwoBasis R).repr x 2 = (finTwoBasis R).repr y 2)
    (h3 : (finTwoBasis R).repr x 3 = (finTwoBasis R).repr y 3) : x = y := by
  apply (finTwoBasis R).repr.injective
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Coordinate addition formula in `ExteriorAlgebra R (Fin 2 → R)` with respect to
`finTwoBasis R`. -/
theorem sum_smul_finTwoBasis_add (x y : Fin 4 → R) :
    (∑ i : Fin 4, x i • finTwoBasis R i) + (∑ i : Fin 4, y i • finTwoBasis R i) =
      ∑ i : Fin 4, (x i + y i) • finTwoBasis R i := by
  simp only [add_smul, Finset.sum_add_distrib]

/-- Coordinate multiplication formula in `ExteriorAlgebra R (Fin 2 → R)` with respect to
`finTwoBasis R`. -/
theorem sum_smul_finTwoBasis_mul (x y : Fin 4 → R) :
    (∑ i : Fin 4, x i • finTwoBasis R i) * (∑ i : Fin 4, y i • finTwoBasis R i) =
      (x 0 * y 0) • finTwoBasis R 0 +
        (x 0 * y 1 + x 1 * y 0) • finTwoBasis R 1 +
        (x 0 * y 2 + x 2 * y 0) • finTwoBasis R 2 +
        (x 0 * y 3 + x 1 * y 2 - x 2 * y 1 + x 3 * y 0) • finTwoBasis R 3 := by
  refine ext_finTwoBasis ?_ ?_ ?_ ?_ <;>
    simp [Fin.sum_univ_four]

/-- Left unit law `e₀ * eᵢ = eᵢ` on `finTwoBasis R`. -/
theorem finTwoBasis_zero_mul (i : Fin 4) :
    finTwoBasis R 0 * finTwoBasis R i = finTwoBasis R i := by
  rw [finTwoBasis_zero, one_mul]

/-- Right unit law `eᵢ * e₀ = eᵢ` on `finTwoBasis R`. -/
theorem mul_finTwoBasis_zero (i : Fin 4) :
    finTwoBasis R i * finTwoBasis R 0 = finTwoBasis R i := by
  rw [finTwoBasis_zero, mul_one]

/-- Idempotence `e₀ ^ 2 = e₀` of the identity basis element in `finTwoBasis R`. -/
theorem finTwoBasis_zero_sq : finTwoBasis R 0 ^ 2 = finTwoBasis R 0 := by
  rw [sq, finTwoBasis_zero_mul]

/-- Square-zero relation `e₁ ^ 2 = 0` in `ExteriorAlgebra R (Fin 2 → R)`. -/
theorem finTwoBasis_one_sq : finTwoBasis R 1 ^ 2 = 0 := by
  rw [sq, finTwoBasis_one, ι_sq_zero]

/-- Square-zero relation `e₂ ^ 2 = 0` in `ExteriorAlgebra R (Fin 2 → R)`. -/
theorem finTwoBasis_two_sq : finTwoBasis R 2 ^ 2 = 0 := by
  rw [sq, finTwoBasis_two, ι_sq_zero]

/-- Square-zero relation `e₃ ^ 2 = 0` for the volume element in `ExteriorAlgebra R (Fin 2 → R)`. -/
theorem finTwoBasis_three_sq : finTwoBasis R 3 ^ 2 = 0 := by
  rw [sq, finTwoBasis_three, vol_mul_vol]

/-- Product form `e₁ * e₁ = 0` in `ExteriorAlgebra R (Fin 2 → R)`. -/
theorem finTwoBasis_one_mul_self : finTwoBasis R 1 * finTwoBasis R 1 = 0 := by
  rw [← sq, finTwoBasis_one_sq]

/-- Product form `e₂ * e₂ = 0` in `ExteriorAlgebra R (Fin 2 → R)`. -/
theorem finTwoBasis_two_mul_self : finTwoBasis R 2 * finTwoBasis R 2 = 0 := by
  rw [← sq, finTwoBasis_two_sq]

/-- Product form `e₃ * e₃ = 0` in `ExteriorAlgebra R (Fin 2 → R)`. -/
theorem finTwoBasis_three_mul_self : finTwoBasis R 3 * finTwoBasis R 3 = 0 := by
  rw [← sq, finTwoBasis_three_sq]

/-- Defining wedge relation `e₁ * e₂ = e₃` in `ExteriorAlgebra R (Fin 2 → R)`. -/
theorem finTwoBasis_one_mul_two : finTwoBasis R 1 * finTwoBasis R 2 = finTwoBasis R 3 := by
  rw [finTwoBasis_one, finTwoBasis_two, finTwoBasis_three]

/-- Anticommutativity relation `e₂ * e₁ = -e₃` in `ExteriorAlgebra R (Fin 2 → R)`. -/
theorem finTwoBasis_two_mul_one : finTwoBasis R 2 * finTwoBasis R 1 = -finTwoBasis R 3 := by
  rw [finTwoBasis_one, finTwoBasis_two, finTwoBasis_three, ι_single_one_mul_zero]

/-- Annihilation relation `e₁ * e₃ = 0` in `ExteriorAlgebra R (Fin 2 → R)`. -/
theorem finTwoBasis_one_mul_three : finTwoBasis R 1 * finTwoBasis R 3 = 0 := by
  rw [finTwoBasis_one, finTwoBasis_three, ι_single_zero_mul_vol]

/-- Annihilation relation `e₃ * e₁ = 0` in `ExteriorAlgebra R (Fin 2 → R)`. -/
theorem finTwoBasis_three_mul_one : finTwoBasis R 3 * finTwoBasis R 1 = 0 := by
  rw [finTwoBasis_one, finTwoBasis_three, vol_mul_ι_single_zero]

/-- Annihilation relation `e₂ * e₃ = 0` in `ExteriorAlgebra R (Fin 2 → R)`. -/
theorem finTwoBasis_two_mul_three : finTwoBasis R 2 * finTwoBasis R 3 = 0 := by
  rw [finTwoBasis_two, finTwoBasis_three, ι_single_one_mul_vol]

/-- Annihilation relation `e₃ * e₂ = 0` in `ExteriorAlgebra R (Fin 2 → R)`. -/
theorem finTwoBasis_three_mul_two : finTwoBasis R 3 * finTwoBasis R 2 = 0 := by
  rw [finTwoBasis_two, finTwoBasis_three, vol_mul_ι_single_one]

/-- `ExteriorAlgebra R (Fin 2 → R)` is a finite `R`-module via `finTwoBasis R`. -/
instance instModuleFiniteFinTwo : Module.Finite R (ExteriorAlgebra R (Fin 2 → R)) :=
  Module.Finite.of_basis (finTwoBasis R)

/-- `ExteriorAlgebra R (Fin 2 → R)` is a free `R`-module via `finTwoBasis R`. -/
instance instModuleFreeFinTwo : Module.Free R (ExteriorAlgebra R (Fin 2 → R)) :=
  Module.Free.of_basis (finTwoBasis R)

end BasisAPI

/-- Over a commutative ring `R` satisfying `StrongRankCondition`, the exterior algebra
`ExteriorAlgebra R (Fin 2 → R)` has `R`-finrank `4`. -/
theorem finrank_finTwo (R : Type*) [CommRing R] [StrongRankCondition R] :
    Module.finrank R (ExteriorAlgebra R (Fin 2 → R)) = 4 := by
  rw [Module.finrank_eq_card_basis (finTwoBasis R), Fintype.card_fin]

end StandardBasis

section GradingAndStructure

/-- Even homogeneous `R`-submodule `A₀ = span_R {e₀, e₃}` of `ExteriorAlgebra R (Fin 2 → R)`. -/
noncomputable def finTwoEvenSubmodule (R : Type*) [CommRing R] :
    Submodule R (ExteriorAlgebra R (Fin 2 → R)) :=
  Submodule.span R {finTwoBasis R 0, finTwoBasis R 3}

/-- Odd homogeneous `R`-submodule `A₁ = span_R {e₁, e₂}` of `ExteriorAlgebra R (Fin 2 → R)`. -/
noncomputable def finTwoOddSubmodule (R : Type*) [CommRing R] :
    Submodule R (ExteriorAlgebra R (Fin 2 → R)) :=
  Submodule.span R {finTwoBasis R 1, finTwoBasis R 2}

/-- Augmentation `R`-algebra homomorphism `ExteriorAlgebra R (Fin 2 → R) →ₐ[R] R` extracting the
degree-`0` (`e₀`) coordinate. -/
noncomputable def finTwoAugAlgHom (R : Type*) [CommRing R] :
    ExteriorAlgebra R (Fin 2 → R) →ₐ[R] R where
  toFun x := (finTwoBasis R).repr x 0
  map_one' := by simp
  map_mul' x y := finTwoBasis_repr_mul_zero x y
  map_zero' := by simp
  map_add' x y := by simp
  commutes' r := by simp

/-- Augmentation ideal of `ExteriorAlgebra R (Fin 2 → R)`, defined as the kernel of the degree-`0`
coordinate `AlgHom` `finTwoAugAlgHom R`. -/
noncomputable def finTwoAugIdeal (R : Type*) [CommRing R] :
    Ideal (ExteriorAlgebra R (Fin 2 → R)) :=
  RingHom.ker (finTwoAugAlgHom R).toRingHom

section StructureOverCommRing

variable {R : Type*} [CommRing R]

lemma finTwoEvenSubmodule_def :
    finTwoEvenSubmodule R = Submodule.span R {finTwoBasis R 0, finTwoBasis R 3} := by
  rfl

lemma finTwoOddSubmodule_def :
    finTwoOddSubmodule R = Submodule.span R {finTwoBasis R 1, finTwoBasis R 2} := by
  rfl

lemma finTwoAugAlgHom_def (x : ExteriorAlgebra R (Fin 2 → R)) :
    finTwoAugAlgHom R x = (finTwoBasis R).repr x 0 := by
  rfl

@[simp, grind =]
lemma finTwoAugAlgHom_apply (x : ExteriorAlgebra R (Fin 2 → R)) :
    finTwoAugAlgHom R x = (finTwoBasis R).repr x 0 := by
  rfl

lemma finTwoAugIdeal_def :
    finTwoAugIdeal R = RingHom.ker (finTwoAugAlgHom R).toRingHom := by
  rfl

@[simp, grind =]
lemma mem_finTwoAugIdeal_iff {x : ExteriorAlgebra R (Fin 2 → R)} :
    x ∈ finTwoAugIdeal R ↔ (finTwoBasis R).repr x 0 = 0 := by
  rfl

/-- An element of `ExteriorAlgebra R (Fin 2 → R)` lies in `finTwoEvenSubmodule R` if and only if
its `e₁`- and `e₂`-coordinates vanish. -/
@[simp, grind =]
theorem mem_finTwoEvenSubmodule_iff {x : ExteriorAlgebra R (Fin 2 → R)} :
    x ∈ finTwoEvenSubmodule R ↔
      (finTwoBasis R).repr x 1 = 0 ∧ (finTwoBasis R).repr x 2 = 0 := by
  rw [finTwoEvenSubmodule_def, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    simp
  · rintro ⟨h1, h2⟩
    refine ⟨(finTwoBasis R).repr x 0, (finTwoBasis R).repr x 3, ?_⟩
    simpa [h1, h2, add_assoc] using finTwoBasis_sum_repr x

/-- An element of `ExteriorAlgebra R (Fin 2 → R)` lies in `finTwoOddSubmodule R` if and only if
its `e₀`- and `e₃`-coordinates vanish. -/
@[simp, grind =]
theorem mem_finTwoOddSubmodule_iff {x : ExteriorAlgebra R (Fin 2 → R)} :
    x ∈ finTwoOddSubmodule R ↔
      (finTwoBasis R).repr x 0 = 0 ∧ (finTwoBasis R).repr x 3 = 0 := by
  rw [finTwoOddSubmodule_def, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    simp
  · rintro ⟨h0, h3⟩
    refine ⟨(finTwoBasis R).repr x 1, (finTwoBasis R).repr x 2, ?_⟩
    simpa [h0, h3, add_assoc] using finTwoBasis_sum_repr x

/-- The even and odd homogeneous submodules decompose `ExteriorAlgebra R (Fin 2 → R)` as an
internal direct sum `A = A₀ ⊕ A₁`. -/
theorem isCompl_finTwoEvenSubmodule_finTwoOddSubmodule :
    IsCompl (finTwoEvenSubmodule R) (finTwoOddSubmodule R) := by
  rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff_le_sup]
  refine ⟨fun x hEven hOdd ↦ ?_, fun x _ ↦ ?_⟩
  · rw [mem_finTwoEvenSubmodule_iff] at hEven
    rw [mem_finTwoOddSubmodule_iff] at hOdd
    exact ext_finTwoBasis (by simp [hOdd.1]) (by simp [hEven.1]) (by simp [hEven.2])
      (by simp [hOdd.2])
  · rw [Submodule.mem_sup]
    refine ⟨(finTwoBasis R).repr x 0 • finTwoBasis R 0 +
        (finTwoBasis R).repr x 3 • finTwoBasis R 3,
      by simp,
      (finTwoBasis R).repr x 1 • finTwoBasis R 1 +
        (finTwoBasis R).repr x 2 • finTwoBasis R 2,
      by simp, ?_⟩
    calc
      ((finTwoBasis R).repr x 0 • finTwoBasis R 0 +
          (finTwoBasis R).repr x 3 • finTwoBasis R 3) +
        ((finTwoBasis R).repr x 1 • finTwoBasis R 1 +
          (finTwoBasis R).repr x 2 • finTwoBasis R 2)
        = (finTwoBasis R).repr x 0 • finTwoBasis R 0 +
            (finTwoBasis R).repr x 1 • finTwoBasis R 1 +
            (finTwoBasis R).repr x 2 • finTwoBasis R 2 +
            (finTwoBasis R).repr x 3 • finTwoBasis R 3 := by abel
      _ = x := finTwoBasis_sum_repr x

/-- Every even element in `finTwoEvenSubmodule R` commutes with every element of
`ExteriorAlgebra R (Fin 2 → R)`. -/
theorem mul_comm_of_mem_finTwoEvenSubmodule {x : ExteriorAlgebra R (Fin 2 → R)}
    (hx : x ∈ finTwoEvenSubmodule R) (y : ExteriorAlgebra R (Fin 2 → R)) :
    x * y = y * x := by
  obtain ⟨hx1, hx2⟩ := mem_finTwoEvenSubmodule_iff.mp hx
  refine ext_finTwoBasis ?_ ?_ ?_ ?_
  · simp only [finTwoBasis_repr_mul_zero]; ring
  · simp only [finTwoBasis_repr_mul_one, hx1, zero_mul, mul_zero, add_zero, zero_add]; ring
  · simp only [finTwoBasis_repr_mul_two, hx2, zero_mul, mul_zero, add_zero, zero_add]; ring
  · simp only [finTwoBasis_repr_mul_three, hx1, hx2, zero_mul, mul_zero]; ring

/-- Odd elements in `finTwoOddSubmodule R` anticommute: `x * y = -(y * x)`. -/
theorem mul_eq_neg_mul_of_mem_finTwoOddSubmodule {x y : ExteriorAlgebra R (Fin 2 → R)}
    (hx : x ∈ finTwoOddSubmodule R) (hy : y ∈ finTwoOddSubmodule R) :
    x * y = -(y * x) := by
  obtain ⟨hx0, hx3⟩ := mem_finTwoOddSubmodule_iff.mp hx
  obtain ⟨hy0, hy3⟩ := mem_finTwoOddSubmodule_iff.mp hy
  refine ext_finTwoBasis (by simp [hx0]) (by simp [hx0, hy0]) (by simp [hx0, hy0]) ?_
  simp only [map_neg, Finsupp.coe_neg, Pi.neg_apply, finTwoBasis_repr_mul_three, hx0, hx3, hy0,
    hy3, mul_zero]
  ring

/-- Over a nontrivial commutative ring `R`, the odd basis element `e₁ = finTwoBasis R 1` is not a
unit in `ExteriorAlgebra R (Fin 2 → R)`. -/
theorem not_isUnit_finTwoBasis_one [Nontrivial R] : ¬ IsUnit (finTwoBasis R 1) := by
  rintro ⟨u, hu⟩
  have h0 : (finTwoBasis R).repr (finTwoBasis R 1 * ↑u⁻¹) 0 = 0 := by simp
  rw [← hu, Units.mul_inv] at h0
  simp at h0

/-- As an `R`-submodule, the augmentation ideal `finTwoAugIdeal R` equals
`finTwoOddSubmodule R ⊔ Submodule.span R {finTwoBasis R 3}`. -/
theorem finTwoAugIdeal_restrictScalars :
    (finTwoAugIdeal R).restrictScalars R =
      finTwoOddSubmodule R ⊔ Submodule.span R {finTwoBasis R 3} := by
  ext x
  simp only [Submodule.restrictScalars_mem, mem_finTwoAugIdeal_iff, Submodule.mem_sup]
  constructor
  · intro hx0
    refine ⟨(finTwoBasis R).repr x 1 • finTwoBasis R 1 +
        (finTwoBasis R).repr x 2 • finTwoBasis R 2,
      by simp,
      (finTwoBasis R).repr x 3 • finTwoBasis R 3,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
    simpa [hx0, add_assoc] using finTwoBasis_sum_repr x
  · rintro ⟨u, hu, v, hv, rfl⟩
    rw [mem_finTwoOddSubmodule_iff] at hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    simp [hu.1]

/-- Every element of the augmentation ideal `finTwoAugIdeal R` squares to zero. -/
theorem mul_self_eq_zero_of_mem_finTwoAugIdeal {x : ExteriorAlgebra R (Fin 2 → R)}
    (hx : x ∈ finTwoAugIdeal R) : x * x = 0 := by
  rw [mem_finTwoAugIdeal_iff] at hx
  refine ext_finTwoBasis (by simp [hx]) (by simp [hx]) (by simp [hx]) ?_
  simp only [finTwoBasis_repr_mul_three, hx, zero_mul, mul_zero, map_zero, Finsupp.coe_zero,
    Pi.zero_apply]
  ring

/-- Every element of the augmentation ideal `finTwoAugIdeal R` is nilpotent. -/
theorem isNilpotent_of_mem_finTwoAugIdeal {x : ExteriorAlgebra R (Fin 2 → R)}
    (hx : x ∈ finTwoAugIdeal R) : IsNilpotent x :=
  ⟨2, by rw [sq, mul_self_eq_zero_of_mem_finTwoAugIdeal hx]⟩

/-- Membership in the `R`-submodule spanned by the volume element `finTwoBasis R 3` holds if and
only if the degree-`0` and degree-`1` coordinates vanish. -/
@[grind =]
lemma mem_span_finTwoBasis_three_iff {x : ExteriorAlgebra R (Fin 2 → R)} :
    x ∈ Submodule.span R {finTwoBasis R 3} ↔
      (finTwoBasis R).repr x 0 = 0 ∧
        (finTwoBasis R).repr x 1 = 0 ∧
        (finTwoBasis R).repr x 2 = 0 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    simp
  · rintro ⟨h0, h1, h2⟩
    refine ⟨(finTwoBasis R).repr x 3, ?_⟩
    simpa [h0, h1, h2] using finTwoBasis_sum_repr x

/-- The left ideal `Ideal.span {finTwoBasis R 3}` generated by the volume element `e₃` has
underlying `R`-submodule `Submodule.span R {finTwoBasis R 3}`. -/
theorem ideal_span_finTwoBasis_three_restrictScalars :
    (Ideal.span ({finTwoBasis R 3} : Set (ExteriorAlgebra R (Fin 2 → R)))).restrictScalars R =
      Submodule.span R {finTwoBasis R 3} := by
  apply le_antisymm
  · intro x hx
    rw [Submodule.restrictScalars_mem] at hx
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ add_mem ha hb)
      (fun a y _ hy ↦ ?_) hx
    · rintro y ⟨rfl⟩
      exact Submodule.mem_span_singleton_self _
    · rw [mem_span_finTwoBasis_three_iff] at hy ⊢
      simp [smul_eq_mul, hy.1, hy.2.1, hy.2.2]
  · rw [Submodule.span_singleton_le_iff_mem, Submodule.restrictScalars_mem]
    exact Ideal.subset_span rfl

/-- Right-ideal absorption for `Ideal.span {finTwoBasis R 3}`, showing that `e₃` generates a
two-sided ideal of `ExteriorAlgebra R (Fin 2 → R)`. -/
theorem mul_mem_ideal_span_finTwoBasis_three_right {x : ExteriorAlgebra R (Fin 2 → R)}
    (hx : x ∈ Ideal.span ({finTwoBasis R 3} : Set (ExteriorAlgebra R (Fin 2 → R))))
    (y : ExteriorAlgebra R (Fin 2 → R)) :
    x * y ∈ Ideal.span ({finTwoBasis R 3} : Set (ExteriorAlgebra R (Fin 2 → R))) := by
  have hx' : x ∈ Submodule.span R {finTwoBasis R 3} := by
    rw [← ideal_span_finTwoBasis_three_restrictScalars]
    exact hx
  have hxEven : x ∈ finTwoEvenSubmodule R := by
    rw [mem_span_finTwoBasis_three_iff] at hx'
    rw [mem_finTwoEvenSubmodule_iff]
    exact ⟨hx'.2.1, hx'.2.2⟩
  rw [mul_comm_of_mem_finTwoEvenSubmodule hxEven y]
  exact Ideal.mul_mem_left _ y hx

/-- Over any commutative ring `R`, the `R`-span of `finTwoBasis R 3` equals the two-sided
annihilator (socle) of the augmentation ideal `finTwoAugIdeal R`. -/
theorem coe_span_finTwoBasis_three_eq_annihilator :
    ((Submodule.span R {finTwoBasis R 3} : Submodule R (ExteriorAlgebra R (Fin 2 → R))) :
        Set (ExteriorAlgebra R (Fin 2 → R))) =
      {x : ExteriorAlgebra R (Fin 2 → R) | ∀ y ∈ finTwoAugIdeal R, y * x = 0 ∧ x * y = 0} := by
  ext x
  simp only [SetLike.mem_coe, mem_span_finTwoBasis_three_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h0, h1, h2⟩ y hy
    rw [mem_finTwoAugIdeal_iff] at hy
    constructor <;>
      (refine ext_finTwoBasis ?_ ?_ ?_ ?_ <;> simp [h0, h1, h2, hy])
  · intro hAnn
    have he1 : (finTwoBasis R 1 * x) = 0 := (hAnn (finTwoBasis R 1) (by simp)).1
    have he2 : (finTwoBasis R 2 * x) = 0 := (hAnn (finTwoBasis R 2) (by simp)).1
    have h0 : (finTwoBasis R).repr x 0 = 0 := by
      simpa using congr_arg (fun z ↦ (finTwoBasis R).repr z 1) he1
    have h2 : (finTwoBasis R).repr x 2 = 0 := by
      simpa using congr_arg (fun z ↦ (finTwoBasis R).repr z 3) he1
    have h1neg : -(finTwoBasis R).repr x 1 = 0 := by
      simpa using congr_arg (fun z ↦ (finTwoBasis R).repr z 3) he2
    exact ⟨h0, neg_eq_zero.mp h1neg, h2⟩

/-- The even homogeneous submodule `finTwoEvenSubmodule R` is contained in the center of
`ExteriorAlgebra R (Fin 2 → R)`. -/
theorem finTwoEvenSubmodule_le_center :
    finTwoEvenSubmodule R ≤ (Subalgebra.center R (ExteriorAlgebra R (Fin 2 → R))).toSubmodule := by
  intro x hx
  rw [Subalgebra.mem_toSubmodule, Subalgebra.mem_center_iff]
  intro y
  exact (mul_comm_of_mem_finTwoEvenSubmodule hx y).symm

end StructureOverCommRing

section RealSpecialization

/-- `ExteriorAlgebra ℝ (Fin 2 → ℝ)` is non-commutative: `e₁ * e₂ ≠ e₂ * e₁`. -/
theorem not_mul_comm_finTwo_real :
    ¬ ∀ x y : ExteriorAlgebra ℝ (Fin 2 → ℝ), x * y = y * x := by
  intro hcomm
  have h := congr_arg (fun z ↦ (finTwoBasis ℝ).repr z 3)
    (hcomm (finTwoBasis ℝ 1) (finTwoBasis ℝ 2))
  simp at h
  norm_num at h

/-- The volume line `Submodule.span ℝ {finTwoBasis ℝ 3}` in `ExteriorAlgebra ℝ (Fin 2 → ℝ)` has
`ℝ`-dimension `1`. -/
theorem finrank_span_finTwoBasis_three_real :
    Module.finrank ℝ (Submodule.span ℝ {finTwoBasis ℝ 3}) = 1 :=
  finrank_span_singleton ((finTwoBasis ℝ).ne_zero 3)

/-- Over `ℝ`, the `ℝ`-span of `finTwoBasis ℝ 3` equals the socle / two-sided annihilator of the
augmentation ideal `finTwoAugIdeal ℝ`. -/
theorem coe_span_finTwoBasis_three_real :
    ((Submodule.span ℝ {finTwoBasis ℝ 3} : Submodule ℝ (ExteriorAlgebra ℝ (Fin 2 → ℝ))) :
        Set (ExteriorAlgebra ℝ (Fin 2 → ℝ))) =
      {x : ExteriorAlgebra ℝ (Fin 2 → ℝ) | ∀ y ∈ finTwoAugIdeal ℝ, y * x = 0 ∧ x * y = 0} :=
  coe_span_finTwoBasis_three_eq_annihilator

/-- Over `ℝ`, the center of `ExteriorAlgebra ℝ (Fin 2 → ℝ)` as an `ℝ`-submodule equals the even
homogeneous submodule `finTwoEvenSubmodule ℝ = span_ℝ {e₀, e₃}`. -/
theorem center_finTwo_toSubmodule_real :
    (Subalgebra.center ℝ (ExteriorAlgebra ℝ (Fin 2 → ℝ))).toSubmodule =
      finTwoEvenSubmodule ℝ := by
  apply le_antisymm _ finTwoEvenSubmodule_le_center
  intro x hx
  rw [Subalgebra.mem_toSubmodule, Subalgebra.mem_center_iff] at hx
  rw [mem_finTwoEvenSubmodule_iff]
  have h1 := congr_arg (fun z ↦ (finTwoBasis ℝ).repr z 3) (hx (finTwoBasis ℝ 1))
  have h2 := congr_arg (fun z ↦ (finTwoBasis ℝ).repr z 3) (hx (finTwoBasis ℝ 2))
  simp at h1 h2
  exact ⟨by linarith, by linarith⟩

end RealSpecialization

end GradingAndStructure

section RotaBaxterBasisCriterion

variable {R : Type*} [CommRing R]

private lemma sum_smul_mul_sum_smul (c₁ c₂ : Fin 4 → R)
    (u v : Fin 4 → ExteriorAlgebra R (Fin 2 → R)) :
    (∑ i : Fin 4, c₁ i • u i) * (∑ j : Fin 4, c₂ j • v j) =
      ∑ i : Fin 4, ∑ j : Fin 4, c₁ i • (c₂ j • (u i * v j)) := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, smul_mul_assoc]
  simp only [mul_smul_comm]

/-- An `R`-linear endomorphism `P` of `ExteriorAlgebra R (Fin 2 → R)` is a Rota–Baxter operator of
weight `w` if and only if it satisfies the weight-`w` Rota–Baxter identity on all `16` pairs of
basis elements `(finTwoBasis R i, finTwoBasis R j)`. -/
theorem isRotaBaxterOperator_finTwo_iff_forall_basis (w : R)
    (P : ExteriorAlgebra R (Fin 2 → R) →ₗ[R] ExteriorAlgebra R (Fin 2 → R)) :
    IsRotaBaxterOperator w P ↔
      ∀ i j : Fin 4,
        P (finTwoBasis R i) * P (finTwoBasis R j) =
          P (P (finTwoBasis R i) * finTwoBasis R j +
            finTwoBasis R i * P (finTwoBasis R j) +
            w • (finTwoBasis R i * finTwoBasis R j)) := by
  rw [isRotaBaxterOperator_iff]
  constructor
  · exact fun hP i j ↦ hP (finTwoBasis R i) (finTwoBasis R j)
  · intro hBasis x y
    let b := finTwoBasis R
    calc
      P x * P y
          = (∑ i : Fin 4, b.repr x i • P (b i)) * (∑ j : Fin 4, b.repr y j • P (b j)) := by
              conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
              simp only [map_sum, map_smul]
      _ = ∑ i : Fin 4, ∑ j : Fin 4,
            b.repr x i • (b.repr y j • (P (b i) * P (b j))) :=
            sum_smul_mul_sum_smul _ _ _ _
      _ = ∑ i : Fin 4, ∑ j : Fin 4,
            b.repr x i • (b.repr y j •
              P (P (b i) * b j + b i * P (b j) + w • (b i * b j))) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hBasis i j]
      _ = P (∑ i : Fin 4, ∑ j : Fin 4,
            (b.repr x i • (b.repr y j • (P (b i) * b j)) +
              b.repr x i • (b.repr y j • (b i * P (b j))) +
              w • (b.repr x i • (b.repr y j • (b i * b j))))) := by
            simp only [map_sum, map_add, map_smul]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [smul_add, smul_add, smul_add, smul_add, smul_comm w (b.repr x i),
              smul_comm w (b.repr y j)]
      _ = P (P x * y + x * P y + w • (x * y)) := by
            congr 1
            conv_rhs =>
              rw [← b.sum_repr x, ← b.sum_repr y]
            simp only [map_sum, map_smul, sum_smul_mul_sum_smul, Finset.smul_sum,
              Finset.sum_add_distrib]

end RotaBaxterBasisCriterion

end ExteriorAlgebra

namespace Matrix

open _root_.Matrix

section FourBlockDiag

/-- Four-block diagonal matrix `M(4)` associated to `M : Matrix m n R`, indexed in block-major
order `(b, r) : Fin 4 × m` and `(b', c) : Fin 4 × n`. -/
def fourBlockDiag {m n R : Type*} [Zero R] (M : Matrix m n R) :
    Matrix (Fin 4 × m) (Fin 4 × n) R :=
  Matrix.of fun br bc ↦ if br.1 = bc.1 then M br.2 bc.2 else 0

section Basic

variable {m n R : Type*} [Zero R]

lemma fourBlockDiag_def (M : Matrix m n R) :
    fourBlockDiag M = Matrix.of fun br bc ↦ if br.1 = bc.1 then M br.2 bc.2 else 0 := by
  rfl

@[simp, grind =]
lemma fourBlockDiag_apply (M : Matrix m n R) (br : Fin 4 × m) (bc : Fin 4 × n) :
    fourBlockDiag M br bc = if br.1 = bc.1 then M br.2 bc.2 else 0 := by
  rfl

@[grind =]
lemma fourBlockDiag_apply_same (M : Matrix m n R) (b : Fin 4) (r : m) (c : n) :
    fourBlockDiag M (b, r) (b, c) = M r c := by
  simp

@[grind =]
lemma fourBlockDiag_apply_of_ne (M : Matrix m n R) {b₁ b₂ : Fin 4} (hb : b₁ ≠ b₂) (r : m)
    (c : n) : fourBlockDiag M (b₁, r) (b₂, c) = 0 := by
  simp [hb]

/-- Transpose commutes with `Matrix.fourBlockDiag`: `(M(4))ᵀ = (Mᵀ)(4)`. -/
@[simp, grind =]
theorem fourBlockDiag_transpose (M : Matrix m n R) :
    (fourBlockDiag M)ᵀ = fourBlockDiag Mᵀ := by
  ext br bc
  simp [eq_comm]

@[simp, grind =]
lemma fourBlockDiag_zero :
    fourBlockDiag (0 : Matrix m n R) = 0 := by
  ext br bc
  simp

end Basic

section Algebraic

@[simp, grind =]
lemma fourBlockDiag_add {m n R : Type*} [AddZeroClass R] (M N : Matrix m n R) :
    fourBlockDiag (M + N) = fourBlockDiag M + fourBlockDiag N := by
  ext br bc
  by_cases h : br.1 = bc.1 <;> simp [h]

@[simp, grind =]
lemma fourBlockDiag_smul {m n S R : Type*} [Zero R] [SMulZeroClass S R] (s : S)
    (M : Matrix m n R) : fourBlockDiag (s • M) = s • fourBlockDiag M := by
  ext br bc
  by_cases h : br.1 = bc.1 <;> simp [h]

@[simp, grind =]
lemma fourBlockDiag_mul {l m n R : Type*} [Fintype m] [NonUnitalNonAssocSemiring R]
    (M : Matrix l m R) (N : Matrix m n R) :
    fourBlockDiag (M * N) = fourBlockDiag M * fourBlockDiag N := by
  ext ⟨b₁, i⟩ ⟨b₂, k⟩
  rw [fourBlockDiag_apply]
  conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hb : b₁ = b₂
  · subst hb
    simp only [↓reduceIte, Matrix.mul_apply]
    symm
    rw [Finset.sum_eq_single b₁]
    · simp
    · intro b _ hb'
      simp [Ne.symm hb']
    · intro h
      exact (h (Finset.mem_univ b₁)).elim
  · simp only [hb, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases h1 : b₁ = b
    · subst h1
      simp [hb]
    · simp [h1]

end Algebraic

end FourBlockDiag

section FourBlockCol

/-- The `16 × 4` block-diagonal column matrix `η(4)` associated to a `4`-vector `η : Fin 4 → R`,
placing `η` in rows `4c, 4c + 1, 4c + 2, 4c + 3` of column `c` (`c : Fin 4`) and `0` elsewhere. -/
def fourBlockCol {R : Type*} [Zero R] (η : Fin 4 → R) : Matrix (Fin 16) (Fin 4) R :=
  Matrix.of fun r c ↦ if r.val / 4 = c.val then η ⟨r.val % 4, Nat.mod_lt _ (by decide)⟩ else 0

variable {R : Type*} [Zero R]

lemma fourBlockCol_def (η : Fin 4 → R) :
    fourBlockCol η =
      Matrix.of fun r c ↦
        if r.val / 4 = c.val then η ⟨r.val % 4, Nat.mod_lt _ (by decide)⟩ else 0 := by
  rfl

@[simp, grind =]
lemma fourBlockCol_apply (η : Fin 4 → R) (r : Fin 16) (c : Fin 4) :
    fourBlockCol η r c =
      if r.val / 4 = c.val then η ⟨r.val % 4, Nat.mod_lt _ (by decide)⟩ else 0 := by
  rfl

/-- Explicit `4 × 16` matrix formula for the transpose `(fourBlockCol η)ᵀ`. -/
@[grind =]
theorem fourBlockCol_transpose (η : Fin 4 → R) :
    (fourBlockCol η)ᵀ =
      Matrix.of fun c r ↦
        if r.val / 4 = c.val then η ⟨r.val % 4, Nat.mod_lt _ (by decide)⟩ else 0 := by
  rfl

/-- Reindexing bridge identifying `Matrix.fourBlockCol η` on `Fin 16 × Fin 4` with
`Matrix.fourBlockDiag` of the `4 × 1` column matrix `Matrix.replicateCol Unit η` via
`finProdFinEquiv` and `Equiv.prodPUnit`. -/
theorem fourBlockCol_eq_reindex_fourBlockDiag (η : Fin 4 → R) :
    fourBlockCol η =
      Matrix.reindex finProdFinEquiv (Equiv.prodPUnit (Fin 4))
        (fourBlockDiag (Matrix.replicateCol Unit η)) := by
  ext r c
  simp only [fourBlockCol_apply, reindex_apply, submatrix_apply, finProdFinEquiv_symm_apply,
    Equiv.prodPUnit_symm_apply, fourBlockDiag_apply, replicateCol_apply, Fin.ext_iff, Fin.modNat]
  rfl

/-- Transpose reindexing bridge identifying `(Matrix.fourBlockCol η)ᵀ` with `Matrix.fourBlockDiag`
of the `1 × 4` row matrix `Matrix.replicateRow Unit η`. -/
theorem fourBlockCol_transpose_eq_reindex_fourBlockDiag (η : Fin 4 → R) :
    (fourBlockCol η)ᵀ =
      Matrix.reindex (Equiv.prodPUnit (Fin 4)) finProdFinEquiv
        (fourBlockDiag (Matrix.replicateRow Unit η)) := by
  rw [fourBlockCol_eq_reindex_fourBlockDiag, transpose_reindex, fourBlockDiag_transpose,
    transpose_replicateCol]

@[grind =]
lemma fourBlockCol_finProdFinEquiv (η : Fin 4 → R) (b i c : Fin 4) :
    fourBlockCol η (finProdFinEquiv (b, i)) c = if b = c then η i else 0 := by
  rw [fourBlockCol_eq_reindex_fourBlockDiag]
  simp

@[simp, grind =]
lemma fourBlockCol_zero : fourBlockCol (0 : Fin 4 → R) = 0 := by
  ext r c
  simp

end FourBlockCol

end Matrix

end Papers.«arxiv_2609_07377»
