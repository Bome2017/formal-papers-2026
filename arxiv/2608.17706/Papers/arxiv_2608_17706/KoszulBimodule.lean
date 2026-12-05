module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Wang, Guodong Zhou, "A Symmetric
   Counterexample to the Snashall--Solberg Conjecture", arXiv:2608.17706,
   https://arxiv.org/abs/2608.17706. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17706.XuSnashallAlgebra

import Mathlib.Algebra.BigOperators.Fin

/-!
# Projective Bimodule Summands for the Xu--Snashall Algebra

This module constructs the projective `A`-`A`-bimodule summands `A eᵢ ⊗_K eⱼ A` for
`A = XuSnashallAlgebra K` over an arbitrary commutative ring `K`, realized explicitly as
`BimodSummand K i j` (`KoszulLeftBasis i → RightIdempSubmodule K j`), together with their
bimodule structure, canonical generators `bimodGen K i j`, bimodule universal lifts `liftBimod`,
and right-`A`-linear lifts `liftRight`.

## Main definitions

* `Papers.arxiv_2608_17706.vertexIdemp`: vertex idempotents `e₁`, `e₂` indexed by
  `XuSnashallVertex`.
* `Papers.arxiv_2608_17706.KoszulLeftOne`, `Papers.arxiv_2608_17706.KoszulLeftTwo`,
  `Papers.arxiv_2608_17706.KoszulLeftBasis`, `Papers.arxiv_2608_17706.leftBasisVal`,
  `Papers.arxiv_2608_17706.leftBasisCoord`: left `K`-basis indices, values, and coordinate
  functionals of `A eᵢ`.
* `Papers.arxiv_2608_17706.RightIdempSubmodule`: right ideal `eⱼ A`.
* `Papers.arxiv_2608_17706.BimodSummand`, `Papers.arxiv_2608_17706.bimodGen`: explicit
  `A`-`A`-bimodule model of `A eᵢ ⊗_K eⱼ A` and its generator `eᵢ ⊗ eⱼ`.
* `Papers.arxiv_2608_17706.liftBimod`, `Papers.arxiv_2608_17706.liftRight`: bimodule and
  right-module universal lifts out of `BimodSummand K i j`.

## Main results

* `Papers.arxiv_2608_17706.mul_vertexIdemp_eq_sum_leftBasis`: basis decomposition of `A eᵢ`.
* `Papers.arxiv_2608_17706.eq_sum_leftBasisVal_smul_op_bimodGen`: generator decomposition of
  elements of `BimodSummand K i j`.
* `Papers.arxiv_2608_17706.liftBimod_smul_left`,
  `Papers.arxiv_2608_17706.liftBimod_smul_right`,
  `Papers.arxiv_2608_17706.liftBimod_bimodGen`: bimodule linearity and normalization of
  `liftBimod`.
* `Papers.arxiv_2608_17706.liftRight_smul_right`,
  `Papers.arxiv_2608_17706.liftRight_leftBasisVal_smul_bimodGen`: right linearity and basis
  evaluation of `liftRight`.

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Supports `thm:xu-snashall` (`Counterexample.tex`, lines 86--100)
by providing the projective bimodule building blocks of the Koszul resolution of `A`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17706

open MulOpposite

/-! ### 1. Vertex idempotents and left bases `A eᵢ` -/

/-- The vertex idempotent `eᵢ` in `XuSnashallAlgebra K` for `i : XuSnashallVertex`. -/
noncomputable def vertexIdemp (K : Type*) [CommRing K] :
    XuSnashallVertex → XuSnashallAlgebra K
  | .one => XuSnashallAlgebra.e₁
  | .two => XuSnashallAlgebra.e₂

@[simp] theorem vertexIdemp_one (K : Type*) [CommRing K] :
    vertexIdemp K .one = XuSnashallAlgebra.e₁ := by rfl

@[simp] theorem vertexIdemp_two (K : Type*) [CommRing K] :
    vertexIdemp K .two = XuSnashallAlgebra.e₂ := by rfl

@[simp] theorem vertexIdemp_mul_self (K : Type*) [CommRing K] (i : XuSnashallVertex) :
    vertexIdemp K i * vertexIdemp K i = vertexIdemp K i := by cases i <;> simp

/-- Distinct vertex idempotents are orthogonal. -/
theorem vertexIdemp_mul_ne (K : Type*) [CommRing K] {i j : XuSnashallVertex} (h : i ≠ j) :
    vertexIdemp K i * vertexIdemp K j = 0 := by
  cases i <;> cases j <;> simp_all

/-- Sum of the two vertex idempotents equals `1`. -/
theorem vertexIdemp_one_add_two (K : Type*) [CommRing K] :
    vertexIdemp K .one + vertexIdemp K .two = 1 := XuSnashallAlgebra.e₁_add_e₂

/-- Basis index type for the left summand `A e₁`. -/
inductive KoszulLeftOne : Type
  | /-- Vertex idempotent `e₁`. -/ e1
  | /-- Loop `a`. -/ a
  | /-- Loop `b`. -/ b
  | /-- Path `ab`. -/ ab
  deriving DecidableEq

/-- Fintype enumeration of `KoszulLeftOne`. -/
instance : Fintype KoszulLeftOne where
  elems := {.e1, .a, .b, .ab}
  complete x := by cases x <;> simp

/-- Basis index type for the left summand `A e₂`. -/
inductive KoszulLeftTwo : Type
  | /-- Vertex idempotent `e₂`. -/ e2
  | /-- Arrow `c`. -/ c
  | /-- Path `bc`. -/ bc
  deriving DecidableEq

/-- Fintype enumeration of `KoszulLeftTwo`. -/
instance : Fintype KoszulLeftTwo where
  elems := {.e2, .c, .bc}
  complete x := by cases x <;> simp

/-- Left-basis index type for `A eᵢ` at vertex `i`. -/
abbrev KoszulLeftBasis : XuSnashallVertex → Type
  | .one => KoszulLeftOne
  | .two => KoszulLeftTwo

/-- Decidable equality on `KoszulLeftBasis i`. -/
instance instDecidableEqKoszulLeftBasis (i : XuSnashallVertex) :
    DecidableEq (KoszulLeftBasis i) :=
  match i with | .one => inferInstance | .two => inferInstance

/-- Fintype enumeration of `KoszulLeftBasis i`. -/
instance instFintypeKoszulLeftBasis (i : XuSnashallVertex) : Fintype (KoszulLeftBasis i) :=
  match i with | .one => inferInstance | .two => inferInstance

/-- The canonical top basis index `eᵢ` in `KoszulLeftBasis i`. -/
def topLeftBasis : (i : XuSnashallVertex) → KoszulLeftBasis i
  | .one => KoszulLeftOne.e1
  | .two => KoszulLeftTwo.e2

@[simp] theorem topLeftBasis_one : topLeftBasis .one = KoszulLeftOne.e1 := by rfl

@[simp] theorem topLeftBasis_two : topLeftBasis .two = KoszulLeftTwo.e2 := by rfl

/-- The basis element of `A eᵢ` corresponding to `b : KoszulLeftBasis i`. -/
noncomputable def leftBasisVal (K : Type*) [CommRing K] :
    (i : XuSnashallVertex) → KoszulLeftBasis i → XuSnashallAlgebra K
  | .one, .e1 => XuSnashallAlgebra.e₁
  | .one, .a => XuSnashallAlgebra.a
  | .one, .b => XuSnashallAlgebra.b
  | .one, .ab => XuSnashallAlgebra.ab
  | .two, .e2 => XuSnashallAlgebra.e₂
  | .two, .c => XuSnashallAlgebra.c
  | .two, .bc => XuSnashallAlgebra.bc

@[simp] theorem leftBasisVal_one_e1 (K : Type*) [CommRing K] :
    leftBasisVal K .one .e1 = XuSnashallAlgebra.e₁ := by rfl

@[simp] theorem leftBasisVal_one_a (K : Type*) [CommRing K] :
    leftBasisVal K .one .a = XuSnashallAlgebra.a := by rfl

@[simp] theorem leftBasisVal_one_b (K : Type*) [CommRing K] :
    leftBasisVal K .one .b = XuSnashallAlgebra.b := by rfl

@[simp] theorem leftBasisVal_one_ab (K : Type*) [CommRing K] :
    leftBasisVal K .one .ab = XuSnashallAlgebra.ab := by rfl

@[simp] theorem leftBasisVal_two_e2 (K : Type*) [CommRing K] :
    leftBasisVal K .two .e2 = XuSnashallAlgebra.e₂ := by rfl

@[simp] theorem leftBasisVal_two_c (K : Type*) [CommRing K] :
    leftBasisVal K .two .c = XuSnashallAlgebra.c := by rfl

@[simp] theorem leftBasisVal_two_bc (K : Type*) [CommRing K] :
    leftBasisVal K .two .bc = XuSnashallAlgebra.bc := by rfl

@[simp] theorem leftBasisVal_topLeftBasis (K : Type*) [CommRing K] (i : XuSnashallVertex) :
    leftBasisVal K i (topLeftBasis i) = vertexIdemp K i := by cases i <;> simp

@[simp] theorem leftBasisVal_mul_vertexIdemp (K : Type*) [CommRing K] (i : XuSnashallVertex)
    (b : KoszulLeftBasis i) : leftBasisVal K i b * vertexIdemp K i = leftBasisVal K i b := by
  cases i <;> cases b <;> simp

private def leftBasisToBasis : (i : XuSnashallVertex) → KoszulLeftBasis i → XuSnashallBasis
  | .one, .e1 => .e1
  | .one, .a => .a
  | .one, .b => .b
  | .one, .ab => .ab
  | .two, .e2 => .e2
  | .two, .c => .c
  | .two, .bc => .bc

/-- Coordinate functional reading off the `b : KoszulLeftBasis i` coefficient in
`XuSnashallAlgebra K`. -/
noncomputable def leftBasisCoord (K : Type*) [CommRing K] (i : XuSnashallVertex)
    (b : KoszulLeftBasis i) : XuSnashallAlgebra K →ₗ[K] K :=
  (Finsupp.lapply (leftBasisToBasis i b)).comp (xuSnashallBasis K).repr.toLinearMap

@[simp] theorem leftBasisCoord_one_e1 (K : Type*) [CommRing K] (x : XuSnashallAlgebra K) :
    leftBasisCoord K .one .e1 x = (xuSnashallModelEquiv K x).e1 := by
  simp [leftBasisCoord, leftBasisToBasis]

@[simp] theorem leftBasisCoord_one_a (K : Type*) [CommRing K] (x : XuSnashallAlgebra K) :
    leftBasisCoord K .one .a x = (xuSnashallModelEquiv K x).a := by
  simp [leftBasisCoord, leftBasisToBasis]

@[simp] theorem leftBasisCoord_one_b (K : Type*) [CommRing K] (x : XuSnashallAlgebra K) :
    leftBasisCoord K .one .b x = (xuSnashallModelEquiv K x).b := by
  simp [leftBasisCoord, leftBasisToBasis]

@[simp] theorem leftBasisCoord_one_ab (K : Type*) [CommRing K] (x : XuSnashallAlgebra K) :
    leftBasisCoord K .one .ab x = (xuSnashallModelEquiv K x).ab := by
  simp [leftBasisCoord, leftBasisToBasis]

@[simp] theorem leftBasisCoord_two_e2 (K : Type*) [CommRing K] (x : XuSnashallAlgebra K) :
    leftBasisCoord K .two .e2 x = (xuSnashallModelEquiv K x).e2 := by
  simp [leftBasisCoord, leftBasisToBasis]

@[simp] theorem leftBasisCoord_two_c (K : Type*) [CommRing K] (x : XuSnashallAlgebra K) :
    leftBasisCoord K .two .c x = (xuSnashallModelEquiv K x).c := by
  simp [leftBasisCoord, leftBasisToBasis]

@[simp] theorem leftBasisCoord_two_bc (K : Type*) [CommRing K] (x : XuSnashallAlgebra K) :
    leftBasisCoord K .two .bc x = (xuSnashallModelEquiv K x).bc := by
  simp [leftBasisCoord, leftBasisToBasis]

/-- Orthogonality of `leftBasisCoord` on `leftBasisVal`. -/
theorem leftBasisCoord_leftBasisVal (K : Type*) [CommRing K] (i : XuSnashallVertex)
    (b b' : KoszulLeftBasis i) :
    leftBasisCoord K i b' (leftBasisVal K i b) = if b = b' then 1 else 0 := by
  cases i <;> cases b <;> cases b' <;> simp

/-- Every element of `A eᵢ` expands in the basis `leftBasisVal K i`. -/
theorem mul_vertexIdemp_eq_sum_leftBasis (K : Type*) [CommRing K] (i : XuSnashallVertex)
    (x : XuSnashallAlgebra K) :
    x * vertexIdemp K i =
      ∑ b : KoszulLeftBasis i, leftBasisCoord K i b x • leftBasisVal K i b := by
  apply (xuSnashallModelEquiv K).injective
  cases i
  · rw [show (Finset.univ : Finset KoszulLeftOne) = {.e1, .a, .b, .ab} from rfl]
    simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, map_mul, map_add, map_smul]
    ext <;> simp
  · rw [show (Finset.univ : Finset KoszulLeftTwo) = {.e2, .c, .bc} from rfl]
    simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, map_mul, map_add, map_smul]
    ext <;> simp

private theorem sum_leftBasisCoord_mul_leftBasisVal (K : Type*) [CommRing K]
    (i : XuSnashallVertex) (x : XuSnashallAlgebra K) (b : KoszulLeftBasis i) :
    ∑ b' : KoszulLeftBasis i, leftBasisCoord K i b' (x * leftBasisVal K i b) •
      leftBasisVal K i b' = x * leftBasisVal K i b := by
  rw [← mul_vertexIdemp_eq_sum_leftBasis, mul_assoc, leftBasisVal_mul_vertexIdemp]

private theorem leftBasisCoord_mul_mul (K : Type*) [CommRing K] (i : XuSnashallVertex)
    (x y : XuSnashallAlgebra K) (b b'' : KoszulLeftBasis i) :
    leftBasisCoord K i b'' ((x * y) * leftBasisVal K i b) =
      ∑ b' : KoszulLeftBasis i, leftBasisCoord K i b'' (x * leftBasisVal K i b') *
        leftBasisCoord K i b' (y * leftBasisVal K i b) := by
  have h : (x * y) * leftBasisVal K i b = x * ∑ b' : KoszulLeftBasis i,
      leftBasisCoord K i b' (y * leftBasisVal K i b) • leftBasisVal K i b' := by
    rw [sum_leftBasisCoord_mul_leftBasisVal, mul_assoc]
  rw [h, Finset.mul_sum]
  simp only [mul_smul_comm, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-! ### 2. Right ideals `eⱼ A` and bimodule summands `A eᵢ ⊗_K eⱼ A` -/

/-- The right-ideal submodule `eⱼ A = { r ∈ A | eⱼ * r = r }`. -/
noncomputable def RightIdempSubmodule (K : Type*) [CommRing K] (j : XuSnashallVertex) :
    Submodule K (XuSnashallAlgebra K) :=
  LinearMap.ker (LinearMap.mulLeft K (vertexIdemp K j) - LinearMap.id)

@[simp] theorem mem_rightIdempSubmodule {K : Type*} [CommRing K] {j : XuSnashallVertex}
    {r : XuSnashallAlgebra K} :
    r ∈ RightIdempSubmodule K j ↔ vertexIdemp K j * r = r := by
  simp [RightIdempSubmodule, sub_eq_zero]

/-- Right action of `XuSnashallAlgebra K` on `RightIdempSubmodule K j`. -/
noncomputable instance instModuleOpRightIdempSubmodule (K : Type*) [CommRing K]
    (j : XuSnashallVertex) : Module (XuSnashallAlgebra K)ᵐᵒᵖ (RightIdempSubmodule K j) where
  smul y r := ⟨r.1 * y.unop, mem_rightIdempSubmodule.2 <| by
    rw [← mul_assoc, mem_rightIdempSubmodule.1 r.2]⟩
  one_smul r := Subtype.ext (mul_one r.1)
  mul_smul x y r := Subtype.ext (by
    change r.1 * (x * y).unop = (r.1 * y.unop) * x.unop; rw [unop_mul, mul_assoc])
  smul_zero _ := Subtype.ext (zero_mul _)
  smul_add _ _ _ := Subtype.ext (add_mul _ _ _)
  add_smul _ _ _ := Subtype.ext (mul_add _ _ _)
  zero_smul _ := Subtype.ext (mul_zero _)

/-- Compatibility between `K`- and `(XuSnashallAlgebra K)ᵐᵒᵖ`-actions on
`RightIdempSubmodule K j`. -/
instance instIsScalarTowerOpRightIdempSubmodule (K : Type*) [CommRing K]
    (j : XuSnashallVertex) :
    IsScalarTower K (XuSnashallAlgebra K)ᵐᵒᵖ (RightIdempSubmodule K j) where
  smul_assoc _ _ _ := Subtype.ext (mul_smul_comm _ _ _)

@[simp] theorem op_smul_rightIdempSubmodule_coe {K : Type*} [CommRing K] {j : XuSnashallVertex}
    (y : XuSnashallAlgebra K) (r : RightIdempSubmodule K j) :
    ((op y • r : RightIdempSubmodule K j) : XuSnashallAlgebra K) = r.1 * y := by rfl

/-- Projective `A`-`A`-bimodule summand `A eᵢ ⊗_K eⱼ A`, realized as maps
`KoszulLeftBasis i → RightIdempSubmodule K j`. -/
structure BimodSummand (K : Type*) [CommRing K] (i j : XuSnashallVertex) where
  /-- Component in `eⱼ A` for each left basis element of `A eᵢ`. -/
  toFun : KoszulLeftBasis i → RightIdempSubmodule K j

namespace BimodSummand

/-- Injectivity of `BimodSummand.toFun`. -/
theorem toFun_injective {K : Type*} [CommRing K] {i j : XuSnashallVertex} :
    Function.Injective (toFun (K := K) (i := i) (j := j)) :=
  fun f g h ↦ by cases f; cases g; congr

@[ext] theorem fun_ext {K : Type*} [CommRing K] {i j : XuSnashallVertex}
    {f g : BimodSummand K i j} (h : ∀ idx, f.toFun idx = g.toFun idx) : f = g :=
  toFun_injective (funext h)

instance {K : Type*} [CommRing K] {i j : XuSnashallVertex} :
    FunLike (BimodSummand K i j) (KoszulLeftBasis i) (RightIdempSubmodule K j) where
  coe := toFun
  coe_injective := toFun_injective

@[simp] theorem coe_mk {K : Type*} [CommRing K] {i j : XuSnashallVertex}
    (f : KoszulLeftBasis i → RightIdempSubmodule K j) :
    ((⟨f⟩ : BimodSummand K i j) : KoszulLeftBasis i → RightIdempSubmodule K j) = f := by rfl

@[simp] theorem toFun_mk {K : Type*} [CommRing K] {i j : XuSnashallVertex}
    (f : KoszulLeftBasis i → RightIdempSubmodule K j) :
    (⟨f⟩ : BimodSummand K i j).toFun = f := by rfl

@[simp] theorem coe_apply {K : Type*} [CommRing K] {i j : XuSnashallVertex}
    (f : BimodSummand K i j) (idx : KoszulLeftBasis i) : f idx = f.toFun idx := by rfl

/-- Equivalence between `BimodSummand K i j` and `KoszulLeftBasis i → RightIdempSubmodule K j`. -/
@[expose] def funEquiv (K : Type*) [CommRing K] (i j : XuSnashallVertex) :
    BimodSummand K i j ≃ (KoszulLeftBasis i → RightIdempSubmodule K j) where
  toFun := toFun
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instAddCommGroup (K : Type*) [CommRing K] (i j : XuSnashallVertex) :
    AddCommGroup (BimodSummand K i j) := (funEquiv K i j).addCommGroup

noncomputable instance instModuleK (K : Type*) [CommRing K] (i j : XuSnashallVertex) :
    Module K (BimodSummand K i j) :=
  ({ funEquiv K i j with map_add' := fun _ _ ↦ rfl } :
    BimodSummand K i j ≃+ (KoszulLeftBasis i → RightIdempSubmodule K j)).module K

noncomputable instance instModuleOp (K : Type*) [CommRing K] (i j : XuSnashallVertex) :
    Module (XuSnashallAlgebra K)ᵐᵒᵖ (BimodSummand K i j) :=
  ({ funEquiv K i j with map_add' := fun _ _ ↦ rfl } :
    BimodSummand K i j ≃+ (KoszulLeftBasis i → RightIdempSubmodule K j)).module
      (XuSnashallAlgebra K)ᵐᵒᵖ

instance instIsScalarTowerOp (K : Type*) [CommRing K] (i j : XuSnashallVertex) :
    IsScalarTower K (XuSnashallAlgebra K)ᵐᵒᵖ (BimodSummand K i j) where
  smul_assoc c y f := fun_ext fun idx ↦ smul_assoc c y (f.toFun idx)

@[simp] theorem toFun_zero {K : Type*} [CommRing K] {i j : XuSnashallVertex}
    (idx : KoszulLeftBasis i) : (0 : BimodSummand K i j).toFun idx = 0 := by rfl

@[simp] theorem toFun_add {K : Type*} [CommRing K] {i j : XuSnashallVertex}
    (f g : BimodSummand K i j) (idx : KoszulLeftBasis i) :
    (f + g).toFun idx = f.toFun idx + g.toFun idx := by rfl

@[simp] theorem toFun_neg {K : Type*} [CommRing K] {i j : XuSnashallVertex}
    (f : BimodSummand K i j) (idx : KoszulLeftBasis i) : (-f).toFun idx = -f.toFun idx := by rfl

@[simp] theorem toFun_sub {K : Type*} [CommRing K] {i j : XuSnashallVertex}
    (f g : BimodSummand K i j) (idx : KoszulLeftBasis i) :
    (f - g).toFun idx = f.toFun idx - g.toFun idx := by rfl

@[simp] theorem toFun_zsmul {K : Type*} [CommRing K] {i j : XuSnashallVertex} (k : ℤ)
    (f : BimodSummand K i j) (idx : KoszulLeftBasis i) :
    (k • f).toFun idx = k • f.toFun idx := by rfl

@[simp] theorem toFun_smul_K {K : Type*} [CommRing K] {i j : XuSnashallVertex} (c : K)
    (f : BimodSummand K i j) (idx : KoszulLeftBasis i) :
    (c • f).toFun idx = c • f.toFun idx := by rfl

@[simp] theorem toFun_op_smul {K : Type*} [CommRing K] {i j : XuSnashallVertex}
    (y : XuSnashallAlgebra K) (f : BimodSummand K i j) (idx : KoszulLeftBasis i) :
    (op y • f).toFun idx = op y • f.toFun idx := by rfl

noncomputable instance instSMulLeft (K : Type*) [CommRing K] (i j : XuSnashallVertex) :
    SMul (XuSnashallAlgebra K) (BimodSummand K i j) where
  smul x f := ⟨fun b' ↦ ∑ idx : KoszulLeftBasis i,
    leftBasisCoord K i b' (x * leftBasisVal K i idx) • f.toFun idx⟩

@[simp] theorem toFun_smul {K : Type*} [CommRing K] {i j : XuSnashallVertex}
    (x : XuSnashallAlgebra K) (f : BimodSummand K i j) (b' : KoszulLeftBasis i) :
    (x • f).toFun b' = ∑ idx : KoszulLeftBasis i,
      leftBasisCoord K i b' (x * leftBasisVal K i idx) • f.toFun idx := by rfl

noncomputable instance instModuleLeft (K : Type*) [CommRing K] (i j : XuSnashallVertex) :
    Module (XuSnashallAlgebra K) (BimodSummand K i j) where
  one_smul f := fun_ext fun b' ↦ by simp [leftBasisCoord_leftBasisVal]
  mul_smul x y f := fun_ext fun b' ↦ by
    simp only [toFun_smul, leftBasisCoord_mul_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  smul_zero x := fun_ext fun b' ↦ by simp
  smul_add x f g := fun_ext fun b' ↦ by simp [smul_add, Finset.sum_add_distrib]
  add_smul x y f := fun_ext fun b' ↦ by simp [add_mul, add_smul, Finset.sum_add_distrib]
  zero_smul f := fun_ext fun b' ↦ by simp

instance instIsScalarTowerLeft (K : Type*) [CommRing K] (i j : XuSnashallVertex) :
    IsScalarTower K (XuSnashallAlgebra K) (BimodSummand K i j) where
  smul_assoc _ _ _ := fun_ext fun _ ↦ by
    simp only [toFun_smul, toFun_smul_K, smul_mul_assoc, map_smul, smul_eq_mul,
      Finset.smul_sum, smul_smul]

instance instSMulCommClass (K : Type*) [CommRing K] (i j : XuSnashallVertex) :
    SMulCommClass (XuSnashallAlgebra K) (XuSnashallAlgebra K)ᵐᵒᵖ (BimodSummand K i j) where
  smul_comm _ y _ := fun_ext fun _ ↦ by
    obtain ⟨y, rfl⟩ := MulOpposite.op_surjective y
    simp only [toFun_smul, toFun_op_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _).symm

private noncomputable def evalLM (K : Type*) [CommRing K] {i j : XuSnashallVertex}
    (idx : KoszulLeftBasis i) : BimodSummand K i j →ₗ[K] RightIdempSubmodule K j where
  toFun f := f.toFun idx
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem toFun_sum {K : Type*} [CommRing K] {i j : XuSnashallVertex} {ι : Type*}
    (s : Finset ι) (g : ι → BimodSummand K i j) (idx : KoszulLeftBasis i) :
    (∑ x ∈ s, g x).toFun idx = ∑ x ∈ s, (g x).toFun idx :=
  map_sum (evalLM K idx) g s

end BimodSummand

/-- Canonical generator `eᵢ ⊗ eⱼ` of `BimodSummand K i j`. -/
noncomputable def bimodGen (K : Type*) [CommRing K] (i j : XuSnashallVertex) :
    BimodSummand K i j :=
  ⟨fun idx ↦ if idx = topLeftBasis i then
    ⟨vertexIdemp K j, mem_rightIdempSubmodule.2 (vertexIdemp_mul_self K j)⟩ else 0⟩

@[simp] theorem bimodGen_toFun_coe {K : Type*} [CommRing K] {i j : XuSnashallVertex}
    (idx : KoszulLeftBasis i) :
    (((bimodGen K i j).toFun idx : RightIdempSubmodule K j) : XuSnashallAlgebra K) =
      if idx = topLeftBasis i then vertexIdemp K j else 0 := by
  by_cases hb : idx = topLeftBasis i <;> simp [bimodGen, hb]

/-- Value of `bimodGen K i j` at the top left basis index. -/
theorem bimodGen_topLeftBasis_coe {K : Type*} [CommRing K] (i j : XuSnashallVertex) :
    (((bimodGen K i j).toFun (topLeftBasis i) : RightIdempSubmodule K j) :
      XuSnashallAlgebra K) = vertexIdemp K j := by simp

/-- Non-top left basis components of `bimodGen K i j` vanish. -/
theorem bimodGen_toFun_ne {K : Type*} [CommRing K] {i j : XuSnashallVertex}
    {idx : KoszulLeftBasis i} (hb : idx ≠ topLeftBasis i) :
    (bimodGen K i j).toFun idx = 0 := Subtype.ext (by simp [hb])

@[simp] theorem vertexIdemp_smul_bimodGen (K : Type*) [CommRing K] (i j : XuSnashallVertex) :
    vertexIdemp K i • bimodGen K i j = bimodGen K i j := by
  ext b'; rw [BimodSummand.toFun_smul, Finset.sum_eq_single (topLeftBasis i)]
  · rw [leftBasisVal_topLeftBasis, vertexIdemp_mul_self, ← leftBasisVal_topLeftBasis K i,
      leftBasisCoord_leftBasisVal]
    by_cases h : topLeftBasis i = b'
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro _ _ hb; simp [bimodGen_toFun_ne hb]
  · intro h; exact absurd (Finset.mem_univ _) h

@[simp] theorem op_vertexIdemp_smul_bimodGen (K : Type*) [CommRing K] (i j : XuSnashallVertex) :
    op (vertexIdemp K j) • bimodGen K i j = bimodGen K i j := by
  ext idx; by_cases hb : idx = topLeftBasis i <;> simp [hb]

@[simp] theorem e₁_smul_bimodGen (K : Type*) [CommRing K] (j : XuSnashallVertex) :
    (XuSnashallAlgebra.e₁ : XuSnashallAlgebra K) • bimodGen K .one j = bimodGen K .one j :=
  vertexIdemp_smul_bimodGen K .one j

@[simp] theorem op_e₁_smul_bimodGen (K : Type*) [CommRing K] (i : XuSnashallVertex) :
    op (XuSnashallAlgebra.e₁ : XuSnashallAlgebra K) • bimodGen K i .one = bimodGen K i .one :=
  op_vertexIdemp_smul_bimodGen K i .one

@[simp] theorem e₂_smul_bimodGen (K : Type*) [CommRing K] (j : XuSnashallVertex) :
    (XuSnashallAlgebra.e₂ : XuSnashallAlgebra K) • bimodGen K .two j = bimodGen K .two j :=
  vertexIdemp_smul_bimodGen K .two j

@[simp] theorem op_e₂_smul_bimodGen (K : Type*) [CommRing K] (i : XuSnashallVertex) :
    op (XuSnashallAlgebra.e₂ : XuSnashallAlgebra K) • bimodGen K i .two = bimodGen K i .two :=
  op_vertexIdemp_smul_bimodGen K i .two

/-- Left-action evaluation on `bimodGen K i j`. -/
theorem leftBasisVal_smul_bimodGen_toFun {K : Type*} [CommRing K] (i j : XuSnashallVertex)
    (b₀ b' : KoszulLeftBasis i) :
    (leftBasisVal K i b₀ • bimodGen K i j).toFun b' =
      if b' = b₀ then (bimodGen K i j).toFun (topLeftBasis i) else 0 := by
  rw [BimodSummand.toFun_smul, Finset.sum_eq_single (topLeftBasis i)]
  · rw [leftBasisVal_topLeftBasis, leftBasisVal_mul_vertexIdemp, leftBasisCoord_leftBasisVal]
    by_cases h : b₀ = b'
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro _ _ hb; simp [bimodGen_toFun_ne hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Every element of `BimodSummand K i j` expands over the generator `bimodGen K i j`. -/
theorem eq_sum_leftBasisVal_smul_op_bimodGen {K : Type*} [CommRing K] {i j : XuSnashallVertex}
    (f : BimodSummand K i j) :
    f = ∑ idx : KoszulLeftBasis i,
      leftBasisVal K i idx • (op (f.toFun idx).1 • bimodGen K i j) := by
  ext b'; rw [BimodSummand.toFun_sum, Finset.sum_eq_single b']
  · rw [smul_comm, BimodSummand.toFun_op_smul, leftBasisVal_smul_bimodGen_toFun,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    simpa using (mem_rightIdempSubmodule.1 (f.toFun b').2).symm
  · intro idx _ hb
    rw [smul_comm, BimodSummand.toFun_op_smul, leftBasisVal_smul_bimodGen_toFun,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hb, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### 3. Bimodule and right-linear lifts out of `BimodSummand K i j` -/

section LiftBimod

variable (K : Type*) [CommRing K] (i j : XuSnashallVertex)
  {M : Type*} [AddCommGroup M] [Module K M] [Module (XuSnashallAlgebra K) M]
  [Module (XuSnashallAlgebra K)ᵐᵒᵖ M] [IsScalarTower K (XuSnashallAlgebra K) M]
  [IsScalarTower K (XuSnashallAlgebra K)ᵐᵒᵖ M]

/-- Universal `A`-`A`-bimodule lift out of `BimodSummand K i j` sending `bimodGen K i j ↦ m`. -/
noncomputable def liftBimod (m : M) : BimodSummand K i j →ₗ[K] M where
  toFun f := ∑ idx : KoszulLeftBasis i, leftBasisVal K i idx • (op (f.toFun idx).1 • m)
  map_add' f g := by simp [op_add, add_smul, smul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [BimodSummand.toFun_smul_K, SetLike.val_smul, op_smul, smul_assoc, Finset.smul_sum,
      RingHom.id_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

/-- Application formula for `liftBimod`. -/
theorem liftBimod_apply (m : M) (f : BimodSummand K i j) :
    liftBimod K i j m f =
      ∑ idx : KoszulLeftBasis i, leftBasisVal K i idx • (op (f.toFun idx).1 • m) := by rfl

/-- Additivity of `liftBimod` in its target generator `m`. -/
theorem liftBimod_add_left (m₁ m₂ : M) (f : BimodSummand K i j) :
    liftBimod K i j (m₁ + m₂) f = liftBimod K i j m₁ f + liftBimod K i j m₂ f := by
  simp only [liftBimod_apply, smul_add, Finset.sum_add_distrib]

/-- `K`-linearity of `liftBimod` in its target generator `m`. -/
theorem liftBimod_smul_K_left (c : K) (m : M) (f : BimodSummand K i j) :
    liftBimod K i j (c • m) f = c • liftBimod K i j m f := by
  simp only [liftBimod_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [smul_comm (op _), smul_comm (leftBasisVal _ _ _)]

/-- Evaluation of `liftBimod K i j m` on the canonical generator `bimodGen K i j`. -/
theorem liftBimod_bimodGen (m : M) (hmL : vertexIdemp K i • m = m)
    (hmR : op (vertexIdemp K j) • m = m) :
    liftBimod K i j m (bimodGen K i j) = m := by
  rw [liftBimod_apply, Finset.sum_eq_single (topLeftBasis i)]
  · rw [bimodGen_topLeftBasis_coe, leftBasisVal_topLeftBasis, hmR, hmL]
  · intro _ _ hb; simp [bimodGen_toFun_ne hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Right `A`-linearity of `liftBimod`. -/
theorem liftBimod_smul_right [SMulCommClass (XuSnashallAlgebra K) (XuSnashallAlgebra K)ᵐᵒᵖ M]
    (m : M) (y : XuSnashallAlgebra K) (f : BimodSummand K i j) :
    liftBimod K i j m (op y • f) = op y • liftBimod K i j m f := by
  simp only [liftBimod_apply, BimodSummand.toFun_op_smul, op_smul_rightIdempSubmodule_coe,
    op_mul, mul_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

/-- Left `A`-linearity of `liftBimod`. -/
theorem liftBimod_smul_left (m : M) (x : XuSnashallAlgebra K) (f : BimodSummand K i j) :
    liftBimod K i j m (x • f) = x • liftBimod K i j m f := by
  simp only [liftBimod_apply, BimodSummand.toFun_smul, Submodule.coe_sum, SetLike.val_smul,
    Finset.op_sum, op_smul, Finset.sum_smul, Finset.smul_sum, smul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp_rw [smul_comm (leftBasisVal K i _), ← smul_assoc, ← Finset.sum_smul,
    sum_leftBasisCoord_mul_leftBasisVal, smul_eq_mul]

/-- Evaluation of `liftBimod` on `leftBasisVal K i idx • bimodGen K i j`. -/
theorem liftBimod_leftBasisVal_smul_bimodGen (m : M) (hmL : vertexIdemp K i • m = m)
    (hmR : op (vertexIdemp K j) • m = m) (idx : KoszulLeftBasis i) :
    liftBimod K i j m (leftBasisVal K i idx • bimodGen K i j) = leftBasisVal K i idx • m := by
  rw [liftBimod_smul_left, liftBimod_bimodGen K i j m hmL hmR]

end LiftBimod

section LiftRight

variable (K : Type*) [CommRing K] (i j : XuSnashallVertex)
  {M : Type*} [AddCommGroup M] [Module K M] [Module (XuSnashallAlgebra K)ᵐᵒᵖ M]
  [IsScalarTower K (XuSnashallAlgebra K)ᵐᵒᵖ M]

/-- Right-`A`-linear lift out of `BimodSummand K i j` sending `val • bimodGen ↦ g idx`. -/
noncomputable def liftRight (g : KoszulLeftBasis i → M) : BimodSummand K i j →ₗ[K] M where
  toFun f := ∑ idx : KoszulLeftBasis i, op (f.toFun idx).1 • g idx
  map_add' _ _ := by simp [op_add, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [op_smul, smul_assoc, Finset.smul_sum]

/-- Application formula for `liftRight`. -/
theorem liftRight_apply (g : KoszulLeftBasis i → M) (f : BimodSummand K i j) :
    liftRight K i j g f = ∑ idx : KoszulLeftBasis i, op (f.toFun idx).1 • g idx := by rfl

/-- Right `A`-linearity of `liftRight`. -/
theorem liftRight_smul_right (g : KoszulLeftBasis i → M) (y : XuSnashallAlgebra K)
    (f : BimodSummand K i j) :
    liftRight K i j g (op y • f) = op y • liftRight K i j g f := by
  simp only [liftRight_apply, BimodSummand.toFun_op_smul, op_smul_rightIdempSubmodule_coe,
    op_mul, mul_smul, Finset.smul_sum]

/-- Evaluation of `liftRight` on `leftBasisVal K i b₀ • bimodGen K i j`. -/
theorem liftRight_leftBasisVal_smul_bimodGen (g : KoszulLeftBasis i → M)
    (b₀ : KoszulLeftBasis i) (hg : op (vertexIdemp K j) • g b₀ = g b₀) :
    liftRight K i j g (leftBasisVal K i b₀ • bimodGen K i j) = g b₀ := by
  rw [liftRight_apply, Finset.sum_eq_single b₀]
  · rw [leftBasisVal_smul_bimodGen_toFun, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      bimodGen_topLeftBasis_coe, hg]
  · intro _ _ hb
    rw [leftBasisVal_smul_bimodGen_toFun, ite_eq_right_iff.mpr fun h ↦ absurd h hb]
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

end LiftRight

end Papers.arxiv_2608_17706
