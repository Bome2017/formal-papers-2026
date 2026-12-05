module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyang Lu, Yanyong Hong, "Jacobi
   algebras and Jacobi Novikov-Poisson algebras", arXiv:2602.12516,
   https://arxiv.org/abs/2602.12516. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_12516/README.md.
-/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Papers.arxiv_2602_12516.Defs

/-!
# Classification of 2-Dimensional (Quadratic) Jacobi Novikov-Poisson Algebras

This module formalizes Study's classification of 2-dimensional complex unital commutative
associative algebras together with the complete classifications of 2-dimensional complex Jacobi
Novikov-Poisson algebras and 2-dimensional complex quadratic Jacobi Novikov-Poisson algebras.

## Main declarations

- `Alg2A1`, `Alg2A2`: concrete 2-dimensional complex unital commutative associative algebras
  representing `(A1)` (`e₂² = 0`) and `(A2)` (`e₂² = e₂`), equipped with `CommRing`, `Algebra ℂ`,
  basis elements `e₁, e₂` (`e₁_eq_one`), and `Module.finrank ℂ _ = 2`.
- `exists_algEquiv_alg2A1_or_alg2A2`: Study's (1890) classification proving that every
  2-dimensional complex unital commutative associative algebra is isomorphic to `Alg2A1` or
  `Alg2A2`.
- `circ2DJ1`, `circ2DJ2`, `circ2DJ3`: the three canonical 2-dimensional Novikov products matching
  characteristic matrices `(J1)`, `(J2)`, and `(J3)`, together with basis-matrix evaluations and
  `IsJacobiNovikovPoisson` proofs.
- `classification_2dim`: Proposition 2.10, showing every 2-dimensional
  complex Jacobi Novikov-Poisson algebra is isomorphic to `(J1)`, `(J2)`, or `(J3)`.
- `bilin2DA1`, `bilin2DA2`: canonical invariant symmetric bilinear forms on `Alg2A1` and `Alg2A2`
  with basis metric-matrix evaluations and nondegeneracy criteria.
- `isQuadraticJNPA_2DJ1_zero`, `isQuadraticJNPA_2DJ1_ne_zero`, `isQuadraticJNPA_2DJ2`,
  `isQuadraticJNPA_2DJ3_zero`: verification of all four quadratic families in the table.
- `classification_2dim_quadratic`: Proposition 3.11, showing every
  2-dimensional complex quadratic Jacobi Novikov-Poisson algebra is isomorphic to one of the four
  canonical families.

## Source correspondence

From `arXiv:2602.12516`
`Jacobi_algebras_and_Jacobi_Novikov_Poisson_algebras_Lu_Hong_Final_add.tex` (`arXiv:2602.12516`):
- Study (1890) 2-dim commutative associative algebra classification (lines 825–830):
  `Alg2A1`, `Alg2A2`, `exists_algEquiv_alg2A1_or_alg2A2`.
- Proposition 2.10 (`\label{2-dim-classi}`, lines 785–857):
  `circ2DJ1`, `circ2DJ2`, `circ2DJ3`, `isJacobiNovikovPoisson_circ2DJ1`,
  `isJacobiNovikovPoisson_circ2DJ2`, `isJacobiNovikovPoisson_circ2DJ3`, `classification_2dim`.
- Proposition 3.11 (`\label{2-dim-quad}`, lines 1505–1536):
  `bilin2DA1`, `bilin2DA2`, `isQuadraticJNPA_2DJ1_zero`, `isQuadraticJNPA_2DJ1_ne_zero`,
  `isQuadraticJNPA_2DJ2`, `isQuadraticJNPA_2DJ3_zero`, `classification_2dim_quadratic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_12516

/-! ### 1. The Concrete 2-Dimensional Complex Commutative Associative Algebras `(A1)` and `(A2)` -/

/-- Type `(A1)` (dual numbers `ℂ[ε]/(ε²)`): 2-dimensional complex unital commutative associative
algebra with basis `e₁ = (1, 0) = 1`, `e₂ = (0, 1)`, and multiplication `e₂² = 0`. -/
@[ext]
structure Alg2A1 where
  /-- Coefficient of the unit `e₁ = 1`. -/
  fst : ℂ
  /-- Coefficient of the nilpotent generator `e₂`. -/
  snd : ℂ

namespace Alg2A1

/-- Commutative ring structure on `Alg2A1` with `(a, b) * (c, d) = (ac, ad + bc)`. -/
instance instCommRingAlg2A1 : CommRing Alg2A1 where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  mul x y := ⟨x.fst * y.fst, x.fst * y.snd + x.snd * y.fst⟩
  nsmul n x := ⟨n * x.fst, n * x.snd⟩
  zsmul z x := ⟨z * x.fst, z * x.snd⟩
  add_assoc x y z := Alg2A1.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := Alg2A1.ext (zero_add _) (zero_add _)
  add_zero x := Alg2A1.ext (add_zero _) (add_zero _)
  nsmul_zero x := Alg2A1.ext
    (by change ((0 : ℕ) : ℂ) * x.fst = 0; ring)
    (by change ((0 : ℕ) : ℂ) * x.snd = 0; ring)
  nsmul_succ n x := Alg2A1.ext
    (by change ((n + 1 : ℕ) : ℂ) * x.fst = (n : ℂ) * x.fst + x.fst; push_cast; ring)
    (by change ((n + 1 : ℕ) : ℂ) * x.snd = (n : ℂ) * x.snd + x.snd; push_cast; ring)
  zsmul_zero' x := Alg2A1.ext
    (by change ((0 : ℤ) : ℂ) * x.fst = 0; ring)
    (by change ((0 : ℤ) : ℂ) * x.snd = 0; ring)
  zsmul_succ' n x := Alg2A1.ext
    (by change ((n.succ : ℤ) : ℂ) * x.fst = ((n : ℤ) : ℂ) * x.fst + x.fst; push_cast; ring)
    (by change ((n.succ : ℤ) : ℂ) * x.snd = ((n : ℤ) : ℂ) * x.snd + x.snd; push_cast; ring)
  zsmul_neg' n x := Alg2A1.ext
    (by change ((Int.negSucc n : ℤ) : ℂ) * x.fst = -(((n.succ : ℤ) : ℂ) * x.fst); push_cast; ring)
    (by change ((Int.negSucc n : ℤ) : ℂ) * x.snd = -(((n.succ : ℤ) : ℂ) * x.snd); push_cast; ring)
  neg_add_cancel x := Alg2A1.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg x y := Alg2A1.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  add_comm x y := Alg2A1.ext (add_comm _ _) (add_comm _ _)
  left_distrib x y z := Alg2A1.ext (mul_add _ _ _) (by
    change x.fst * (y.snd + z.snd) + x.snd * (y.fst + z.fst) =
      (x.fst * y.snd + x.snd * y.fst) + (x.fst * z.snd + x.snd * z.fst)
    ring)
  right_distrib x y z := Alg2A1.ext (add_mul _ _ _) (by
    change (x.fst + y.fst) * z.snd + (x.snd + y.snd) * z.fst =
      (x.fst * z.snd + x.snd * z.fst) + (y.fst * z.snd + y.snd * z.fst)
    ring)
  zero_mul x := Alg2A1.ext (zero_mul _) (by
    change (0 : ℂ) * x.snd + 0 * x.fst = 0
    ring)
  mul_zero x := Alg2A1.ext (mul_zero _) (by
    change x.fst * (0 : ℂ) + x.snd * 0 = 0
    ring)
  mul_assoc x y z := Alg2A1.ext (mul_assoc _ _ _) (by
    change x.fst * y.fst * z.snd + (x.fst * y.snd + x.snd * y.fst) * z.fst =
      x.fst * (y.fst * z.snd + y.snd * z.fst) + x.snd * (y.fst * z.fst)
    ring)
  one_mul x := Alg2A1.ext (one_mul _) (by
    change (1 : ℂ) * x.snd + 0 * x.fst = x.snd
    ring)
  mul_one x := Alg2A1.ext (mul_one _) (by
    change x.fst * (0 : ℂ) + x.snd * 1 = x.snd
    ring)
  mul_comm x y := Alg2A1.ext (mul_comm _ _) (by
    change x.fst * y.snd + x.snd * y.fst = y.fst * x.snd + y.snd * x.fst
    ring)

/-- First coordinate of `0 : Alg2A1`. -/
@[simp] theorem zero_fst : (0 : Alg2A1).fst = 0 := by rfl
/-- Second coordinate of `0 : Alg2A1`. -/
@[simp] theorem zero_snd : (0 : Alg2A1).snd = 0 := by rfl
/-- First coordinate of `1 : Alg2A1`. -/
@[simp] theorem one_fst : (1 : Alg2A1).fst = 1 := by rfl
/-- Second coordinate of `1 : Alg2A1`. -/
@[simp] theorem one_snd : (1 : Alg2A1).snd = 0 := by rfl
/-- First coordinate of addition in `Alg2A1`. -/
@[simp] theorem add_fst (x y : Alg2A1) : (x + y).fst = x.fst + y.fst := by rfl
/-- Second coordinate of addition in `Alg2A1`. -/
@[simp] theorem add_snd (x y : Alg2A1) : (x + y).snd = x.snd + y.snd := by rfl
/-- First coordinate of negation in `Alg2A1`. -/
@[simp] theorem neg_fst (x : Alg2A1) : (-x).fst = -x.fst := by rfl
/-- Second coordinate of negation in `Alg2A1`. -/
@[simp] theorem neg_snd (x : Alg2A1) : (-x).snd = -x.snd := by rfl
/-- First coordinate of subtraction in `Alg2A1`. -/
@[simp] theorem sub_fst (x y : Alg2A1) : (x - y).fst = x.fst - y.fst := by rfl
/-- Second coordinate of subtraction in `Alg2A1`. -/
@[simp] theorem sub_snd (x y : Alg2A1) : (x - y).snd = x.snd - y.snd := by rfl
/-- First coordinate of multiplication in `Alg2A1`. -/
@[simp] theorem mul_fst (x y : Alg2A1) : (x * y).fst = x.fst * y.fst := by rfl
/-- Second coordinate of multiplication in `Alg2A1`. -/
@[simp] theorem mul_snd (x y : Alg2A1) : (x * y).snd = x.fst * y.snd + x.snd * y.fst := by rfl

/-- `ℂ`-algebra structure on `Alg2A1` with `c • (a, b) = (ca, cb)`. -/
instance instAlgebraComplexAlg2A1 : Algebra ℂ Alg2A1 where
  smul c x := ⟨c * x.fst, c * x.snd⟩
  algebraMap :=
    { toFun := fun c ↦ ⟨c, 0⟩
      map_one' := by rfl
      map_mul' := fun a b ↦ by ext <;> simp
      map_zero' := by rfl
      map_add' := fun a b ↦ by ext <;> simp }
  commutes' c x := by ext <;> simp [mul_comm]
  smul_def' c x := Alg2A1.ext rfl (by
    change c * x.snd = c * x.snd + 0 * x.fst
    ring)

/-- First coordinate of `ℂ`-scalar multiplication in `Alg2A1`. -/
@[simp] theorem smul_fst (c : ℂ) (x : Alg2A1) : (c • x).fst = c * x.fst := by rfl
/-- Second coordinate of `ℂ`-scalar multiplication in `Alg2A1`. -/
@[simp] theorem smul_snd (c : ℂ) (x : Alg2A1) : (c • x).snd = c * x.snd := by rfl
/-- First coordinate of `algebraMap ℂ Alg2A1 c`. -/
@[simp] theorem algebraMap_fst (c : ℂ) : (algebraMap ℂ Alg2A1 c).fst = c := by rfl
/-- Second coordinate of `algebraMap ℂ Alg2A1 c`. -/
@[simp] theorem algebraMap_snd (c : ℂ) : (algebraMap ℂ Alg2A1 c).snd = 0 := by rfl

/-- First basis element `e₁ = (1, 0) = 1` of `Alg2A1`. -/
def e₁ : Alg2A1 := ⟨1, 0⟩

/-- Second basis element `e₂ = (0, 1)` of `Alg2A1`. -/
def e₂ : Alg2A1 := ⟨0, 1⟩

/-- First coordinate of `Alg2A1.e₁`. -/
@[simp] theorem e₁_fst : e₁.fst = 1 := by rfl
/-- Second coordinate of `Alg2A1.e₁`. -/
@[simp] theorem e₁_snd : e₁.snd = 0 := by rfl
/-- First coordinate of `Alg2A1.e₂`. -/
@[simp] theorem e₂_fst : e₂.fst = 0 := by rfl
/-- Second coordinate of `Alg2A1.e₂`. -/
@[simp] theorem e₂_snd : e₂.snd = 1 := by rfl

/-- The basis element `e₁` equals `1`. -/
theorem e₁_eq_one : Alg2A1.e₁ = 1 := by rfl

/-- Defining relation `e₂ * e₂ = 0` of `Alg2A1`. -/
@[simp]
theorem e₂_mul_e₂ : e₂ * e₂ = 0 := by
  ext <;> simp

/-- Basis expansion of an element of `Alg2A1`. -/
theorem eq_smul_e₁_add_smul_e₂ (x : Alg2A1) : x = x.fst • e₁ + x.snd • e₂ := by
  ext <;> simp

/-- `ℂ`-linear equivalence between `Alg2A1` and `ℂ × ℂ`. -/
def linearEquivProd : Alg2A1 ≃ₗ[ℂ] ℂ × ℂ where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  left_inv _ := by rfl
  right_inv _ := by rfl

/-- `Alg2A1` has complex dimension `2`. -/
theorem finrank : Module.finrank ℂ Alg2A1 = 2 := by
  rw [linearEquivProd.finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- Scaling automorphism `e₁ ↦ e₁`, `e₂ ↦ a • e₂` (`a ≠ 0`) of `Alg2A1`. -/
noncomputable def scaleEquiv (a : ℂ) (ha : a ≠ 0) : Alg2A1 ≃ₐ[ℂ] Alg2A1 where
  toFun x := ⟨x.fst, a * x.snd⟩
  invFun x := ⟨x.fst, a⁻¹ * x.snd⟩
  left_inv x := by ext <;> simp [inv_mul_cancel_left₀ ha]
  right_inv x := by ext <;> simp [mul_inv_cancel_left₀ ha]
  map_mul' x y := by ext <;> simp; ring
  map_add' x y := by ext <;> simp; ring
  commutes' c := by ext <;> simp

/-- Pointwise formula for `Alg2A1.scaleEquiv`. -/
@[simp]
theorem scaleEquiv_apply (a : ℂ) (ha : a ≠ 0) (x : Alg2A1) :
    scaleEquiv a ha x = ⟨x.fst, a * x.snd⟩ := by
  rfl

end Alg2A1

/-- Type `(A2)` (`ℂ × ℂ` in idempotent basis): 2-dimensional complex unital commutative
associative algebra with basis `e₁ = (1, 0) = 1`, `e₂ = (0, 1)`, and multiplication `e₂² = e₂`. -/
@[ext]
structure Alg2A2 where
  /-- Coefficient of the unit `e₁ = 1`. -/
  fst : ℂ
  /-- Coefficient of the idempotent generator `e₂`. -/
  snd : ℂ

namespace Alg2A2

/-- Commutative ring structure on `Alg2A2` with `(a, b) * (c, d) = (ac, ad + bc + bd)`. -/
instance instCommRingAlg2A2 : CommRing Alg2A2 where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  mul x y := ⟨x.fst * y.fst, x.fst * y.snd + x.snd * y.fst + x.snd * y.snd⟩
  nsmul n x := ⟨n * x.fst, n * x.snd⟩
  zsmul z x := ⟨z * x.fst, z * x.snd⟩
  add_assoc x y z := Alg2A2.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := Alg2A2.ext (zero_add _) (zero_add _)
  add_zero x := Alg2A2.ext (add_zero _) (add_zero _)
  nsmul_zero x := Alg2A2.ext
    (by change ((0 : ℕ) : ℂ) * x.fst = 0; ring)
    (by change ((0 : ℕ) : ℂ) * x.snd = 0; ring)
  nsmul_succ n x := Alg2A2.ext
    (by change ((n + 1 : ℕ) : ℂ) * x.fst = (n : ℂ) * x.fst + x.fst; push_cast; ring)
    (by change ((n + 1 : ℕ) : ℂ) * x.snd = (n : ℂ) * x.snd + x.snd; push_cast; ring)
  zsmul_zero' x := Alg2A2.ext
    (by change ((0 : ℤ) : ℂ) * x.fst = 0; ring)
    (by change ((0 : ℤ) : ℂ) * x.snd = 0; ring)
  zsmul_succ' n x := Alg2A2.ext
    (by change ((n.succ : ℤ) : ℂ) * x.fst = ((n : ℤ) : ℂ) * x.fst + x.fst; push_cast; ring)
    (by change ((n.succ : ℤ) : ℂ) * x.snd = ((n : ℤ) : ℂ) * x.snd + x.snd; push_cast; ring)
  zsmul_neg' n x := Alg2A2.ext
    (by change ((Int.negSucc n : ℤ) : ℂ) * x.fst = -(((n.succ : ℤ) : ℂ) * x.fst); push_cast; ring)
    (by change ((Int.negSucc n : ℤ) : ℂ) * x.snd = -(((n.succ : ℤ) : ℂ) * x.snd); push_cast; ring)
  neg_add_cancel x := Alg2A2.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg x y := Alg2A2.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  add_comm x y := Alg2A2.ext (add_comm _ _) (add_comm _ _)
  left_distrib x y z := Alg2A2.ext (mul_add _ _ _) (by
    change x.fst * (y.snd + z.snd) + x.snd * (y.fst + z.fst) + x.snd * (y.snd + z.snd) =
      (x.fst * y.snd + x.snd * y.fst + x.snd * y.snd) +
      (x.fst * z.snd + x.snd * z.fst + x.snd * z.snd)
    ring)
  right_distrib x y z := Alg2A2.ext (add_mul _ _ _) (by
    change (x.fst + y.fst) * z.snd + (x.snd + y.snd) * z.fst + (x.snd + y.snd) * z.snd =
      (x.fst * z.snd + x.snd * z.fst + x.snd * z.snd) +
      (y.fst * z.snd + y.snd * z.fst + y.snd * z.snd)
    ring)
  zero_mul x := Alg2A2.ext (zero_mul _) (by
    change (0 : ℂ) * x.snd + 0 * x.fst + 0 * x.snd = 0
    ring)
  mul_zero x := Alg2A2.ext (mul_zero _) (by
    change x.fst * (0 : ℂ) + x.snd * 0 + x.snd * 0 = 0
    ring)
  mul_assoc x y z := Alg2A2.ext (mul_assoc _ _ _) (by
    change x.fst * y.fst * z.snd + (x.fst * y.snd + x.snd * y.fst + x.snd * y.snd) * z.fst +
      (x.fst * y.snd + x.snd * y.fst + x.snd * y.snd) * z.snd =
      x.fst * (y.fst * z.snd + y.snd * z.fst + y.snd * z.snd) + x.snd * (y.fst * z.fst) +
      x.snd * (y.fst * z.snd + y.snd * z.fst + y.snd * z.snd)
    ring)
  one_mul x := Alg2A2.ext (one_mul _) (by
    change (1 : ℂ) * x.snd + 0 * x.fst + 0 * x.snd = x.snd
    ring)
  mul_one x := Alg2A2.ext (mul_one _) (by
    change x.fst * (0 : ℂ) + x.snd * 1 + x.snd * 0 = x.snd
    ring)
  mul_comm x y := Alg2A2.ext (mul_comm _ _) (by
    change x.fst * y.snd + x.snd * y.fst + x.snd * y.snd =
      y.fst * x.snd + y.snd * x.fst + y.snd * x.snd
    ring)

/-- First coordinate of `0 : Alg2A2`. -/
@[simp] theorem zero_fst : (0 : Alg2A2).fst = 0 := by rfl
/-- Second coordinate of `0 : Alg2A2`. -/
@[simp] theorem zero_snd : (0 : Alg2A2).snd = 0 := by rfl
/-- First coordinate of `1 : Alg2A2`. -/
@[simp] theorem one_fst : (1 : Alg2A2).fst = 1 := by rfl
/-- Second coordinate of `1 : Alg2A2`. -/
@[simp] theorem one_snd : (1 : Alg2A2).snd = 0 := by rfl
/-- First coordinate of addition in `Alg2A2`. -/
@[simp] theorem add_fst (x y : Alg2A2) : (x + y).fst = x.fst + y.fst := by rfl
/-- Second coordinate of addition in `Alg2A2`. -/
@[simp] theorem add_snd (x y : Alg2A2) : (x + y).snd = x.snd + y.snd := by rfl
/-- First coordinate of negation in `Alg2A2`. -/
@[simp] theorem neg_fst (x : Alg2A2) : (-x).fst = -x.fst := by rfl
/-- Second coordinate of negation in `Alg2A2`. -/
@[simp] theorem neg_snd (x : Alg2A2) : (-x).snd = -x.snd := by rfl
/-- First coordinate of subtraction in `Alg2A2`. -/
@[simp] theorem sub_fst (x y : Alg2A2) : (x - y).fst = x.fst - y.fst := by rfl
/-- Second coordinate of subtraction in `Alg2A2`. -/
@[simp] theorem sub_snd (x y : Alg2A2) : (x - y).snd = x.snd - y.snd := by rfl
/-- First coordinate of multiplication in `Alg2A2`. -/
@[simp] theorem mul_fst (x y : Alg2A2) : (x * y).fst = x.fst * y.fst := by rfl
/-- Second coordinate of multiplication in `Alg2A2`. -/
@[simp] theorem mul_snd (x y : Alg2A2) :
    (x * y).snd = x.fst * y.snd + x.snd * y.fst + x.snd * y.snd := by
  rfl

/-- `ℂ`-algebra structure on `Alg2A2` with `c • (a, b) = (ca, cb)`. -/
instance instAlgebraComplexAlg2A2 : Algebra ℂ Alg2A2 where
  smul c x := ⟨c * x.fst, c * x.snd⟩
  algebraMap :=
    { toFun := fun c ↦ ⟨c, 0⟩
      map_one' := by rfl
      map_mul' := fun a b ↦ by ext <;> simp
      map_zero' := by rfl
      map_add' := fun a b ↦ by ext <;> simp }
  commutes' c x := by ext <;> simp [mul_comm]
  smul_def' c x := Alg2A2.ext rfl (by
    change c * x.snd = c * x.snd + 0 * x.fst + 0 * x.snd
    ring)

/-- First coordinate of `ℂ`-scalar multiplication in `Alg2A2`. -/
@[simp] theorem smul_fst (c : ℂ) (x : Alg2A2) : (c • x).fst = c * x.fst := by rfl
/-- Second coordinate of `ℂ`-scalar multiplication in `Alg2A2`. -/
@[simp] theorem smul_snd (c : ℂ) (x : Alg2A2) : (c • x).snd = c * x.snd := by rfl
/-- First coordinate of `algebraMap ℂ Alg2A2 c`. -/
@[simp] theorem algebraMap_fst (c : ℂ) : (algebraMap ℂ Alg2A2 c).fst = c := by rfl
/-- Second coordinate of `algebraMap ℂ Alg2A2 c`. -/
@[simp] theorem algebraMap_snd (c : ℂ) : (algebraMap ℂ Alg2A2 c).snd = 0 := by rfl

/-- First basis element `e₁ = (1, 0) = 1` of `Alg2A2`. -/
def e₁ : Alg2A2 := ⟨1, 0⟩

/-- Second basis element `e₂ = (0, 1)` of `Alg2A2`. -/
def e₂ : Alg2A2 := ⟨0, 1⟩

/-- First coordinate of `Alg2A2.e₁`. -/
@[simp] theorem e₁_fst : e₁.fst = 1 := by rfl
/-- Second coordinate of `Alg2A2.e₁`. -/
@[simp] theorem e₁_snd : e₁.snd = 0 := by rfl
/-- First coordinate of `Alg2A2.e₂`. -/
@[simp] theorem e₂_fst : e₂.fst = 0 := by rfl
/-- Second coordinate of `Alg2A2.e₂`. -/
@[simp] theorem e₂_snd : e₂.snd = 1 := by rfl

/-- The basis element `e₁` equals `1`. -/
theorem e₁_eq_one : Alg2A2.e₁ = 1 := by rfl

/-- Defining idempotent relation `e₂ * e₂ = e₂` of `Alg2A2`. -/
@[simp]
theorem e₂_mul_e₂ : e₂ * e₂ = e₂ := by
  ext <;> simp

/-- Basis expansion of an element of `Alg2A2`. -/
theorem eq_smul_e₁_add_smul_e₂ (x : Alg2A2) : x = x.fst • e₁ + x.snd • e₂ := by
  ext <;> simp

/-- `ℂ`-linear equivalence between `Alg2A2` and `ℂ × ℂ`. -/
def linearEquivProd : Alg2A2 ≃ₗ[ℂ] ℂ × ℂ where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  left_inv _ := by rfl
  right_inv _ := by rfl

/-- `Alg2A2` has complex dimension `2`. -/
theorem finrank : Module.finrank ℂ Alg2A2 = 2 := by
  rw [linearEquivProd.finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- The nontrivial involution automorphism `e₁ ↦ e₁`, `e₂ ↦ e₁ - e₂` of `Alg2A2`. -/
def swapEquiv : Alg2A2 ≃ₐ[ℂ] Alg2A2 where
  toFun x := ⟨x.fst + x.snd, -x.snd⟩
  invFun x := ⟨x.fst + x.snd, -x.snd⟩
  left_inv x := by ext <;> dsimp <;> ring
  right_inv x := by ext <;> dsimp <;> ring
  map_mul' x y := by ext <;> simp <;> ring
  map_add' x y := by ext <;> simp <;> ring
  commutes' c := by ext <;> simp

/-- Pointwise formula for `Alg2A2.swapEquiv`. -/
@[simp]
theorem swapEquiv_apply (x : Alg2A2) : swapEquiv x = ⟨x.fst + x.snd, -x.snd⟩ := by
  rfl

end Alg2A2

/-! ### 2. Study's Classification of 2-Dimensional Complex Commutative Associative Algebras -/

private theorem smul_one_add_smul_eq_zero_iff {A : Type*} [CommRing A] [Algebra ℂ A]
    (h1ne : (1 : A) ≠ 0) {v : A} (hv : v ∉ Submodule.span ℂ {(1 : A)}) (a b : ℂ) :
    a • (1 : A) + b • v = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun hab ↦ ?_, fun ⟨ha, hb⟩ ↦ by simp [ha, hb]⟩
  have hb : b = 0 := by
    by_contra hbne
    apply hv
    have hv_eq : v = (-b⁻¹ * a) • (1 : A) := by
      have h1 : b • v = (-a) • (1 : A) := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_right hab
      calc v = b⁻¹ • (b • v) := by rw [inv_smul_smul₀ hbne]
        _ = b⁻¹ • ((-a) • (1 : A)) := by rw [h1]
        _ = (-b⁻¹ * a) • (1 : A) := by rw [smul_smul]; ring_nf
    rw [hv_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  subst hb
  simp only [zero_smul, add_zero, smul_eq_zero] at hab
  exact ⟨hab.resolve_right h1ne, rfl⟩

private theorem nonempty_algEquiv_of_injective_finrank {B A : Type*} [CommRing B] [Algebra ℂ B]
    [CommRing A] [Algebra ℂ A] (hB : Module.finrank ℂ B = 2) (hA : Module.finrank ℂ A = 2)
    (ψ : B →ₐ[ℂ] A) (hinj : Function.Injective ψ) : Nonempty (A ≃ₐ[ℂ] B) := by
  have _ : Module.Finite ℂ B := Module.finite_of_finrank_pos (by omega)
  have _ : Module.Finite ℂ A := Module.finite_of_finrank_pos (by omega)
  have hbij : Function.Bijective ψ :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := ψ.toLinearMap) (by omega)).mp hinj⟩
  exact ⟨(AlgEquiv.ofBijective ψ hbij).symm⟩

/-- Study (1890): Every 2-dimensional complex unital commutative associative algebra is isomorphic
as a `ℂ`-algebra to either `Alg2A1` (`e₂² = 0`) or `Alg2A2` (`e₂² = e₂`). -/
theorem exists_algEquiv_alg2A1_or_alg2A2 {A : Type*} [CommRing A] [Algebra ℂ A]
    (hdim : Module.finrank ℂ A = 2) :
    Nonempty (A ≃ₐ[ℂ] Alg2A1) ∨ Nonempty (A ≃ₐ[ℂ] Alg2A2) := by
  have _ : Module.Finite ℂ A := Module.finite_of_finrank_pos (by omega)
  have h1ne : (1 : A) ≠ 0 := by
    intro h10
    have _ : Subsingleton A := subsingleton_of_zero_eq_one h10.symm
    have h0 : Module.finrank ℂ A = 0 := Module.finrank_zero_of_subsingleton
    omega
  have hspan_ne_top : Submodule.span ℂ {(1 : A)} ≠ ⊤ := by
    intro htop
    have h1 := finrank_span_singleton (K := ℂ) h1ne
    rw [htop, finrank_top] at h1
    omega
  have hx_ex : ∃ x : A, x ∉ Submodule.span ℂ {(1 : A)} := by
    by_contra hall
    exact hspan_ne_top (Submodule.eq_top_iff'.mpr fun x ↦ by_contra fun hx ↦ hall ⟨x, hx⟩)
  rcases hx_ex with ⟨x, hx⟩
  let φ : (ℂ × ℂ) →ₗ[ℂ] A :=
    { toFun := fun p ↦ p.1 • (1 : A) + p.2 • x
      map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := fun c p ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_add, smul_smul]; rfl }
  have hφ_inj : Function.Injective φ := by
    intro p q hpq
    have hsub : (p.1 - q.1) • (1 : A) + (p.2 - q.2) • x = 0 := by
      have h0 : φ p - φ q = 0 := sub_eq_zero.mpr hpq
      simpa only [φ, LinearMap.coe_mk, AddHom.coe_mk, sub_smul, add_sub_add_comm] using h0
    rcases (smul_one_add_smul_eq_zero_iff h1ne hx _ _).mp hsub with ⟨h1, h2⟩
    exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
  have hφ_dim : Module.finrank ℂ (ℂ × ℂ) = Module.finrank ℂ A := by
    rw [Module.finrank_prod, Module.finrank_self, hdim]
  have hφ_surj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hφ_dim).mp hφ_inj
  rcases hφ_surj (x * x) with ⟨⟨α, β⟩, hxx⟩
  change α • (1 : A) + β • x = x * x at hxx
  let y : A := x - (β / 2) • (1 : A)
  have hy_not_mem : y ∉ Submodule.span ℂ {(1 : A)} := by
    intro hy
    apply hx
    have hx_eq : x = y + (β / 2) • (1 : A) := by simp [y]
    rw [hx_eq]
    exact Submodule.add_mem _ hy
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
  let c : ℂ := α + β ^ 2 / 4
  have hyy : y * y = c • (1 : A) := by
    have h1 : y * y = x * x - β • x + (β ^ 2 / 4) • (1 : A) := by
      simp only [y, mul_sub, sub_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one,
        one_mul, smul_sub, smul_smul]
      module
    rw [h1, ← hxx]
    simp only [c]
    module
  rcases IsAlgClosed.exists_pow_nat_eq c zero_lt_two with ⟨r, hr⟩
  by_cases hr0 : r = 0
  · left
    have hyy0 : y * y = 0 := by
      rw [hyy, ← hr, hr0]
      simp
    let ψ : Alg2A1 →ₐ[ℂ] A :=
      { toFun := fun p ↦ p.fst • (1 : A) + p.snd • y
        map_one' := by simp
        map_mul' := fun p q ↦ by
          simp only [Alg2A1.mul_fst, Alg2A1.mul_snd, add_mul, mul_add, Algebra.smul_mul_assoc,
            Algebra.mul_smul_comm, mul_one, one_mul, smul_add, smul_smul, hyy0, smul_zero]
          module
        map_zero' := by simp
        map_add' := fun p q ↦ by simp only [Alg2A1.add_fst, Alg2A1.add_snd, add_smul]; abel
        commutes' := fun a ↦ by simp [Algebra.algebraMap_eq_smul_one] }
    have hψ_inj : Function.Injective ψ := by
      intro p q hpq
      have hsub : (p.fst - q.fst) • (1 : A) + (p.snd - q.snd) • y = 0 := by
        have h0 : ψ p - ψ q = 0 := sub_eq_zero.mpr hpq
        simpa only [ψ, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          sub_smul, add_sub_add_comm] using h0
      rcases (smul_one_add_smul_eq_zero_iff h1ne hy_not_mem _ _).mp hsub with ⟨h1, h2⟩
      exact Alg2A1.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
    exact nonempty_algEquiv_of_injective_finrank Alg2A1.finrank hdim ψ hψ_inj
  · right
    have h2r : (2 : ℂ) * r ≠ 0 := mul_ne_zero two_ne_zero hr0
    let u : A := (2 * r)⁻¹ • (y + r • (1 : A))
    have hu_not_mem : u ∉ Submodule.span ℂ {(1 : A)} := by
      intro hu
      apply hy_not_mem
      have hy_eq : y = (2 * r) • u - r • (1 : A) := by
        simp only [u, smul_inv_smul₀ h2r, add_sub_cancel_right]
      rw [hy_eq]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hu)
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
    have huu : u * u = u := by
      have hsq : (y + r • (1 : A)) * (y + r • (1 : A)) = (2 * r) • (y + r • (1 : A)) := by
        simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one,
          one_mul, smul_add, smul_smul, hyy, ← hr, sq]
        module
      calc u * u = ((2 * r)⁻¹ * (2 * r)⁻¹) • ((y + r • (1 : A)) * (y + r • (1 : A))) := by
            simp only [u, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
        _ = ((2 * r)⁻¹ * (2 * r)⁻¹) • ((2 * r) • (y + r • (1 : A))) := by rw [hsq]
        _ = ((2 * r)⁻¹ * ((2 * r)⁻¹ * (2 * r))) • (y + r • (1 : A)) := by
            rw [smul_smul, mul_assoc]
        _ = (2 * r)⁻¹ • (y + r • (1 : A)) := by rw [inv_mul_cancel₀ h2r, mul_one]
    let ψ : Alg2A2 →ₐ[ℂ] A :=
      { toFun := fun p ↦ p.fst • (1 : A) + p.snd • u
        map_one' := by simp
        map_mul' := fun p q ↦ by
          simp only [Alg2A2.mul_fst, Alg2A2.mul_snd, add_mul, mul_add, Algebra.smul_mul_assoc,
            Algebra.mul_smul_comm, mul_one, one_mul, smul_add, smul_smul, huu]
          module
        map_zero' := by simp
        map_add' := fun p q ↦ by simp only [Alg2A2.add_fst, Alg2A2.add_snd, add_smul]; abel
        commutes' := fun a ↦ by simp [Algebra.algebraMap_eq_smul_one] }
    have hψ_inj : Function.Injective ψ := by
      intro p q hpq
      have hsub : (p.fst - q.fst) • (1 : A) + (p.snd - q.snd) • u = 0 := by
        have h0 : ψ p - ψ q = 0 := sub_eq_zero.mpr hpq
        simpa only [ψ, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          sub_smul, add_sub_add_comm] using h0
      rcases (smul_one_add_smul_eq_zero_iff h1ne hu_not_mem _ _).mp hsub with ⟨h1, h2⟩
      exact Alg2A2.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
    exact nonempty_algEquiv_of_injective_finrank Alg2A2.finrank hdim ψ hψ_inj

/-! ### 3. Proposition 2.10: Classification of 2-Dimensional Jacobi Novikov-Poisson Algebras -/

/-- Type `(J1)` Novikov product on `Alg2A1`: `e₁ ∘ e₁ = k₁ e₁`, `e₁ ∘ e₂ = k₂ e₂`,
`e₂ ∘ e₁ = k₁ e₂`, `e₂ ∘ e₂ = 0`. -/
def circ2DJ1 (k₁ k₂ : ℂ) : Alg2A1 →ₗ[ℂ] Alg2A1 →ₗ[ℂ] Alg2A1 :=
  LinearMap.mk₂ ℂ
    (fun x y ↦ ⟨k₁ * x.fst * y.fst, k₂ * x.fst * y.snd + k₁ * x.snd * y.fst⟩)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)

/-- Definitional unfolding of `circ2DJ1`. -/
theorem circ2DJ1_def (k₁ k₂ : ℂ) (x y : Alg2A1) :
    circ2DJ1 k₁ k₂ x y = ⟨k₁ * x.fst * y.fst, k₂ * x.fst * y.snd + k₁ * x.snd * y.fst⟩ := by
  rfl

/-- Pointwise evaluation of `circ2DJ1`. -/
@[simp]
theorem circ2DJ1_apply (k₁ k₂ : ℂ) (x y : Alg2A1) :
    circ2DJ1 k₁ k₂ x y = ⟨k₁ * x.fst * y.fst, k₂ * x.fst * y.snd + k₁ * x.snd * y.fst⟩ := by
  rfl

/-- Characteristic-matrix entry `(1, 1)` of `(J1)`: `e₁ ∘ e₁ = k₁ e₁`. -/
theorem circ2DJ1_e₁_e₁ (k₁ k₂ : ℂ) : circ2DJ1 k₁ k₂ Alg2A1.e₁ Alg2A1.e₁ = k₁ • Alg2A1.e₁ := by
  ext <;> simp

/-- Characteristic-matrix entry `(1, 2)` of `(J1)`: `e₁ ∘ e₂ = k₂ e₂`. -/
theorem circ2DJ1_e₁_e₂ (k₁ k₂ : ℂ) : circ2DJ1 k₁ k₂ Alg2A1.e₁ Alg2A1.e₂ = k₂ • Alg2A1.e₂ := by
  ext <;> simp

/-- Characteristic-matrix entry `(2, 1)` of `(J1)`: `e₂ ∘ e₁ = k₁ e₂`. -/
theorem circ2DJ1_e₂_e₁ (k₁ k₂ : ℂ) : circ2DJ1 k₁ k₂ Alg2A1.e₂ Alg2A1.e₁ = k₁ • Alg2A1.e₂ := by
  ext <;> simp

/-- Characteristic-matrix entry `(2, 2)` of `(J1)`: `e₂ ∘ e₂ = 0`. -/
theorem circ2DJ1_e₂_e₂ (k₁ k₂ : ℂ) : circ2DJ1 k₁ k₂ Alg2A1.e₂ Alg2A1.e₂ = 0 := by
  ext <;> simp

/-- Type `(J1)` defines a Jacobi Novikov-Poisson algebra for all `k₁, k₂ : ℂ`. -/
theorem isJacobiNovikovPoisson_circ2DJ1 (k₁ k₂ : ℂ) :
    IsJacobiNovikovPoisson (circ2DJ1 k₁ k₂) := by
  rw [isJacobiNovikovPoisson_iff, isNovikov_iff]
  refine ⟨⟨fun a b c ↦ ?_, fun a b c ↦ ?_⟩, fun a b c ↦ ?_, fun a b c ↦ ?_⟩ <;>
    ext <;> simp <;> ring

/-- Type `(J2)` Novikov product on `Alg2A1`: `e₁ ∘ e₁ = k₁ e₁ + e₂`, `e₁ ∘ e₂ = k₂ e₂`,
`e₂ ∘ e₁ = k₁ e₂`, `e₂ ∘ e₂ = 0`. -/
def circ2DJ2 (k₁ k₂ : ℂ) : Alg2A1 →ₗ[ℂ] Alg2A1 →ₗ[ℂ] Alg2A1 :=
  LinearMap.mk₂ ℂ
    (fun x y ↦ ⟨k₁ * x.fst * y.fst, x.fst * y.fst + k₂ * x.fst * y.snd + k₁ * x.snd * y.fst⟩)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)

/-- Definitional unfolding of `circ2DJ2`. -/
theorem circ2DJ2_def (k₁ k₂ : ℂ) (x y : Alg2A1) :
    circ2DJ2 k₁ k₂ x y =
      ⟨k₁ * x.fst * y.fst, x.fst * y.fst + k₂ * x.fst * y.snd + k₁ * x.snd * y.fst⟩ := by
  rfl

/-- Pointwise evaluation of `circ2DJ2`. -/
@[simp]
theorem circ2DJ2_apply (k₁ k₂ : ℂ) (x y : Alg2A1) :
    circ2DJ2 k₁ k₂ x y =
      ⟨k₁ * x.fst * y.fst, x.fst * y.fst + k₂ * x.fst * y.snd + k₁ * x.snd * y.fst⟩ := by
  rfl

/-- Characteristic-matrix entry `(1, 1)` of `(J2)`: `e₁ ∘ e₁ = k₁ e₁ + e₂`. -/
theorem circ2DJ2_e₁_e₁ (k₁ k₂ : ℂ) :
    circ2DJ2 k₁ k₂ Alg2A1.e₁ Alg2A1.e₁ = k₁ • Alg2A1.e₁ + Alg2A1.e₂ := by
  ext <;> simp

/-- Characteristic-matrix entry `(1, 2)` of `(J2)`: `e₁ ∘ e₂ = k₂ e₂`. -/
theorem circ2DJ2_e₁_e₂ (k₁ k₂ : ℂ) : circ2DJ2 k₁ k₂ Alg2A1.e₁ Alg2A1.e₂ = k₂ • Alg2A1.e₂ := by
  ext <;> simp

/-- Characteristic-matrix entry `(2, 1)` of `(J2)`: `e₂ ∘ e₁ = k₁ e₂`. -/
theorem circ2DJ2_e₂_e₁ (k₁ k₂ : ℂ) : circ2DJ2 k₁ k₂ Alg2A1.e₂ Alg2A1.e₁ = k₁ • Alg2A1.e₂ := by
  ext <;> simp

/-- Characteristic-matrix entry `(2, 2)` of `(J2)`: `e₂ ∘ e₂ = 0`. -/
theorem circ2DJ2_e₂_e₂ (k₁ k₂ : ℂ) : circ2DJ2 k₁ k₂ Alg2A1.e₂ Alg2A1.e₂ = 0 := by
  ext <;> simp

/-- Type `(J2)` defines a Jacobi Novikov-Poisson algebra for all `k₁, k₂ : ℂ`. -/
theorem isJacobiNovikovPoisson_circ2DJ2 (k₁ k₂ : ℂ) :
    IsJacobiNovikovPoisson (circ2DJ2 k₁ k₂) := by
  rw [isJacobiNovikovPoisson_iff, isNovikov_iff]
  refine ⟨⟨fun a b c ↦ ?_, fun a b c ↦ ?_⟩, fun a b c ↦ ?_, fun a b c ↦ ?_⟩ <;>
    ext <;> simp <;> ring

/-- Type `(J3)` Novikov product on `Alg2A2`: `e₁ ∘ e₁ = k₁ e₁ + k₂ e₂`,
`e₁ ∘ e₂ = e₂ ∘ e₁ = e₂ ∘ e₂ = (k₁ + k₂) e₂`. -/
def circ2DJ3 (k₁ k₂ : ℂ) : Alg2A2 →ₗ[ℂ] Alg2A2 →ₗ[ℂ] Alg2A2 :=
  LinearMap.mk₂ ℂ
    (fun x y ↦
      ⟨k₁ * x.fst * y.fst,
       k₂ * x.fst * y.fst + (k₁ + k₂) * (x.fst * y.snd + x.snd * y.fst + x.snd * y.snd)⟩)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)

/-- Definitional unfolding of `circ2DJ3`. -/
theorem circ2DJ3_def (k₁ k₂ : ℂ) (x y : Alg2A2) :
    circ2DJ3 k₁ k₂ x y =
      ⟨k₁ * x.fst * y.fst,
       k₂ * x.fst * y.fst + (k₁ + k₂) * (x.fst * y.snd + x.snd * y.fst + x.snd * y.snd)⟩ := by
  rfl

/-- Pointwise evaluation of `circ2DJ3`. -/
@[simp]
theorem circ2DJ3_apply (k₁ k₂ : ℂ) (x y : Alg2A2) :
    circ2DJ3 k₁ k₂ x y =
      ⟨k₁ * x.fst * y.fst,
       k₂ * x.fst * y.fst + (k₁ + k₂) * (x.fst * y.snd + x.snd * y.fst + x.snd * y.snd)⟩ := by
  rfl

/-- Characteristic-matrix entry `(1, 1)` of `(J3)`: `e₁ ∘ e₁ = k₁ e₁ + k₂ e₂`. -/
theorem circ2DJ3_e₁_e₁ (k₁ k₂ : ℂ) :
    circ2DJ3 k₁ k₂ Alg2A2.e₁ Alg2A2.e₁ = k₁ • Alg2A2.e₁ + k₂ • Alg2A2.e₂ := by
  ext <;> simp

/-- Characteristic-matrix entry `(1, 2)` of `(J3)`: `e₁ ∘ e₂ = (k₁ + k₂) e₂`. -/
theorem circ2DJ3_e₁_e₂ (k₁ k₂ : ℂ) :
    circ2DJ3 k₁ k₂ Alg2A2.e₁ Alg2A2.e₂ = (k₁ + k₂) • Alg2A2.e₂ := by
  ext <;> simp

/-- Characteristic-matrix entry `(2, 1)` of `(J3)`: `e₂ ∘ e₁ = (k₁ + k₂) e₂`. -/
theorem circ2DJ3_e₂_e₁ (k₁ k₂ : ℂ) :
    circ2DJ3 k₁ k₂ Alg2A2.e₂ Alg2A2.e₁ = (k₁ + k₂) • Alg2A2.e₂ := by
  ext <;> simp

/-- Characteristic-matrix entry `(2, 2)` of `(J3)`: `e₂ ∘ e₂ = (k₁ + k₂) e₂`. -/
theorem circ2DJ3_e₂_e₂ (k₁ k₂ : ℂ) :
    circ2DJ3 k₁ k₂ Alg2A2.e₂ Alg2A2.e₂ = (k₁ + k₂) • Alg2A2.e₂ := by
  ext <;> simp

/-- Type `(J3)` defines a Jacobi Novikov-Poisson algebra for all `k₁, k₂ : ℂ`. -/
theorem isJacobiNovikovPoisson_circ2DJ3 (k₁ k₂ : ℂ) :
    IsJacobiNovikovPoisson (circ2DJ3 k₁ k₂) := by
  rw [isJacobiNovikovPoisson_iff, isNovikov_iff]
  refine ⟨⟨fun a b c ↦ ?_, fun a b c ↦ ?_⟩, fun a b c ↦ ?_, fun a b c ↦ ?_⟩ <;>
    ext <;> simp <;> ring

private def transportCirc {A₁ A₂ : Type*} [CommRing A₁] [Algebra ℂ A₁]
    [CommRing A₂] [Algebra ℂ A₂] (e : A₁ ≃ₐ[ℂ] A₂)
    (circ : A₁ →ₗ[ℂ] A₁ →ₗ[ℂ] A₁) : A₂ →ₗ[ℂ] A₂ →ₗ[ℂ] A₂ :=
  LinearMap.mk₂ ℂ
    (fun x y ↦ e (circ (e.symm x) (e.symm y)))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
    (fun _ _ _ ↦ by simp only [map_add])
    (fun _ _ _ ↦ by simp only [map_smul])

private def transportCircEquiv {A₁ A₂ : Type*} [CommRing A₁] [Algebra ℂ A₁]
    [CommRing A₂] [Algebra ℂ A₂] (e : A₁ ≃ₐ[ℂ] A₂)
    (circ : A₁ →ₗ[ℂ] A₁ →ₗ[ℂ] A₁) : JacobiNovikovPoissonEquiv ℂ circ (transportCirc e circ) where
  toAlgEquiv := e
  map_circ' a b := by
    change e (circ a b) = e (circ (e.symm (e a)) (e.symm (e b)))
    simp

/-- Case 1 of Proposition 2.10: Every Jacobi Novikov-Poisson product on `Alg2A1` is isomorphic to
either `circ2DJ1 k₁ k₂` or `circ2DJ2 k₁ k₂`. -/
theorem classification_2dim_alg2A1 {circ : Alg2A1 →ₗ[ℂ] Alg2A1 →ₗ[ℂ] Alg2A1}
    (h : IsJacobiNovikovPoisson circ) :
    (∃ k₁ k₂ : ℂ, Nonempty (JacobiNovikovPoissonEquiv ℂ circ (circ2DJ1 k₁ k₂))) ∨
    (∃ k₁ k₂ : ℂ, Nonempty (JacobiNovikovPoissonEquiv ℂ circ (circ2DJ2 k₁ k₂))) := by
  let P := derivationOfJNPA h
  set ξ := shiftOfJNPA circ with hξ
  have hP1 : P Alg2A1.e₁ = 0 := P.map_one_eq_zero
  have hP2_fst : (P Alg2A1.e₂).fst = 0 := by
    have h0 : P (Alg2A1.e₂ * Alg2A1.e₂) = 0 := by rw [Alg2A1.e₂_mul_e₂, map_zero]
    rw [Derivation.leibniz] at h0
    simp only [smul_eq_mul] at h0
    have hsnd := congrArg Alg2A1.snd h0
    simp only [Alg2A1.add_snd, Alg2A1.mul_snd, Alg2A1.e₂_fst, Alg2A1.e₂_snd, zero_mul, one_mul,
      zero_add, Alg2A1.zero_snd] at hsnd
    linear_combination (1 / 2 : ℂ) * hsnd
  have hPy : ∀ y : Alg2A1, P y = ⟨0, y.snd * (P Alg2A1.e₂).snd⟩ := fun y ↦ by
    conv_lhs => rw [y.eq_smul_e₁_add_smul_e₂]
    rw [P.map_add, P.map_smul, P.map_smul, hP1, smul_zero, zero_add]
    ext <;> simp [hP2_fst]
  have hcirc : ∀ x y : Alg2A1,
      circ x y =
        ⟨ξ.fst * x.fst * y.fst,
         ξ.snd * x.fst * y.fst + ((P Alg2A1.e₂).snd + ξ.fst) * x.fst * y.snd +
           ξ.fst * x.snd * y.fst⟩ := fun x y ↦ by
    conv_lhs => rw [h.eq_shiftMul_derivationOfJNPA]
    rw [shiftMul_apply, derivationJNPA_apply, ← hξ, hPy y]
    ext
    · simp only [Alg2A1.add_fst, Alg2A1.mul_fst, mul_zero, zero_add]
    · simp only [Alg2A1.add_snd, Alg2A1.mul_fst, Alg2A1.mul_snd]
      ring
  by_cases hξ2 : ξ.snd = 0
  · left
    refine ⟨ξ.fst, (P Alg2A1.e₂).snd + ξ.fst, ⟨{
      toAlgEquiv := AlgEquiv.refl
      map_circ' := fun x y ↦ by
        change circ x y = circ2DJ1 ξ.fst ((P Alg2A1.e₂).snd + ξ.fst) x y
        simp only [hcirc, circ2DJ1_apply, hξ2, zero_mul, zero_add] }⟩⟩
  · right
    refine ⟨ξ.fst, (P Alg2A1.e₂).snd + ξ.fst, ⟨{
      toAlgEquiv := Alg2A1.scaleEquiv ξ.snd⁻¹ (inv_ne_zero hξ2)
      map_circ' := fun x y ↦ by
        simp only [Alg2A1.scaleEquiv_apply, hcirc, circ2DJ2_apply]
        ext
        · rfl
        · dsimp
          have hcancel : ξ.snd⁻¹ * ξ.snd = 1 := inv_mul_cancel₀ hξ2
          linear_combination (x.fst * y.fst) * hcancel }⟩⟩

/-- Case 2 of Proposition 2.10: Every Jacobi Novikov-Poisson product on `Alg2A2` equals
`circ2DJ3 k₁ k₂` for `k₁ = (1 ∘ 1).fst`, `k₂ = (1 ∘ 1).snd`. -/
theorem classification_2dim_alg2A2 {circ : Alg2A2 →ₗ[ℂ] Alg2A2 →ₗ[ℂ] Alg2A2}
    (h : IsJacobiNovikovPoisson circ) :
    ∃ k₁ k₂ : ℂ, circ = circ2DJ3 k₁ k₂ := by
  let P := derivationOfJNPA h
  set ξ := shiftOfJNPA circ with hξ
  have hP1 : P Alg2A2.e₁ = 0 := P.map_one_eq_zero
  have hP2 : P Alg2A2.e₂ = 0 := by
    have heq : P (Alg2A2.e₂ * Alg2A2.e₂) = P Alg2A2.e₂ := by rw [Alg2A2.e₂_mul_e₂]
    rw [Derivation.leibniz] at heq
    simp only [smul_eq_mul] at heq
    have hfst := congrArg Alg2A2.fst heq
    have hsnd := congrArg Alg2A2.snd heq
    simp only [Alg2A2.add_fst, Alg2A2.mul_fst, Alg2A2.e₂_fst, zero_mul, add_zero] at hfst
    simp only [Alg2A2.add_snd, Alg2A2.mul_snd, Alg2A2.e₂_fst, Alg2A2.e₂_snd, zero_mul, one_mul,
      zero_add, ← hfst] at hsnd
    ext
    · simpa only [Alg2A2.zero_fst] using hfst.symm
    · rw [Alg2A2.zero_snd]
      linear_combination hsnd
  have hPy : ∀ y : Alg2A2, P y = 0 := fun y ↦ by
    conv_lhs => rw [y.eq_smul_e₁_add_smul_e₂]
    rw [P.map_add, P.map_smul, P.map_smul, hP1, hP2, smul_zero, smul_zero, add_zero]
  refine ⟨ξ.fst, ξ.snd, ?_⟩
  ext x y
  · conv_lhs => rw [h.eq_shiftMul_derivationOfJNPA]
    rw [shiftMul_apply, derivationJNPA_apply, ← hξ, hPy y]
    simp only [mul_zero, zero_add, circ2DJ3_apply, Alg2A2.mul_fst]
  · conv_lhs => rw [h.eq_shiftMul_derivationOfJNPA]
    rw [shiftMul_apply, derivationJNPA_apply, ← hξ, hPy y]
    simp only [mul_zero, zero_add, circ2DJ3_apply, Alg2A2.mul_fst, Alg2A2.mul_snd]
    ring

/-- Proposition 2.10 (`2-dim-classi`): Every 2-dimensional complex Jacobi Novikov-Poisson algebra
is isomorphic to one of the three canonical families `(J1)`, `(J2)`, or `(J3)`. -/
theorem classification_2dim {A : Type*} [CommRing A] [Algebra ℂ A]
    (hdim : Module.finrank ℂ A = 2) {circ : A →ₗ[ℂ] A →ₗ[ℂ] A}
    (h : IsJacobiNovikovPoisson circ) :
    (∃ k₁ k₂ : ℂ, Nonempty (JacobiNovikovPoissonEquiv ℂ circ (circ2DJ1 k₁ k₂))) ∨
    (∃ k₁ k₂ : ℂ, Nonempty (JacobiNovikovPoissonEquiv ℂ circ (circ2DJ2 k₁ k₂))) ∨
    (∃ k₁ k₂ : ℂ, Nonempty (JacobiNovikovPoissonEquiv ℂ circ (circ2DJ3 k₁ k₂))) := by
  rcases exists_algEquiv_alg2A1_or_alg2A2 hdim with h1 | h2
  · rcases h1 with ⟨e⟩
    let eqv := transportCircEquiv e circ
    have h' : IsJacobiNovikovPoisson (transportCirc e circ) := h.of_equiv eqv
    rcases classification_2dim_alg2A1 h' with ⟨k₁, k₂, ⟨e₂⟩⟩ | ⟨k₁, k₂, ⟨e₂⟩⟩
    · exact Or.inl ⟨k₁, k₂, ⟨eqv.trans e₂⟩⟩
    · exact Or.inr (Or.inl ⟨k₁, k₂, ⟨eqv.trans e₂⟩⟩)
  · rcases h2 with ⟨e⟩
    let eqv := transportCircEquiv e circ
    have h' : IsJacobiNovikovPoisson (transportCirc e circ) := h.of_equiv eqv
    rcases classification_2dim_alg2A2 h' with ⟨k₁, k₂, heq⟩
    rw [heq] at eqv
    exact Or.inr (Or.inr ⟨k₁, k₂, ⟨eqv⟩⟩)

/-! ### 4. Proposition 3.11: Classification of 2-Dimensional Quadratic JNPAs -/

/-- Canonical associative-invariant symmetric bilinear form on `Alg2A1` with metric matrix
`[[g₁₁, g₁₂], [g₁₂, 0]]`. -/
def bilin2DA1 (g₁₁ g₁₂ : ℂ) : LinearMap.BilinForm ℂ Alg2A1 :=
  LinearMap.mk₂ ℂ
    (fun x y ↦ g₁₁ * x.fst * y.fst + g₁₂ * (x.fst * y.snd + x.snd * y.fst))
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)

/-- Definitional unfolding of `bilin2DA1`. -/
theorem bilin2DA1_def (g₁₁ g₁₂ : ℂ) (x y : Alg2A1) :
    bilin2DA1 g₁₁ g₁₂ x y = g₁₁ * x.fst * y.fst + g₁₂ * (x.fst * y.snd + x.snd * y.fst) := by
  rfl

/-- Pointwise evaluation of `bilin2DA1`. -/
@[simp]
theorem bilin2DA1_apply (g₁₁ g₁₂ : ℂ) (x y : Alg2A1) :
    bilin2DA1 g₁₁ g₁₂ x y = g₁₁ * x.fst * y.fst + g₁₂ * (x.fst * y.snd + x.snd * y.fst) := by
  rfl

/-- Metric-matrix entry `(1, 1)` of `bilin2DA1`. -/
theorem bilin2DA1_e₁_e₁ (g₁₁ g₁₂ : ℂ) : bilin2DA1 g₁₁ g₁₂ Alg2A1.e₁ Alg2A1.e₁ = g₁₁ := by
  simp

/-- Metric-matrix entry `(1, 2)` of `bilin2DA1`. -/
theorem bilin2DA1_e₁_e₂ (g₁₁ g₁₂ : ℂ) : bilin2DA1 g₁₁ g₁₂ Alg2A1.e₁ Alg2A1.e₂ = g₁₂ := by
  simp

/-- Metric-matrix entry `(2, 1)` of `bilin2DA1`. -/
theorem bilin2DA1_e₂_e₁ (g₁₁ g₁₂ : ℂ) : bilin2DA1 g₁₁ g₁₂ Alg2A1.e₂ Alg2A1.e₁ = g₁₂ := by
  simp

/-- Metric-matrix entry `(2, 2)` of `bilin2DA1`. -/
theorem bilin2DA1_e₂_e₂ (g₁₁ g₁₂ : ℂ) : bilin2DA1 g₁₁ g₁₂ Alg2A1.e₂ Alg2A1.e₂ = 0 := by
  simp

/-- `bilin2DA1 g₁₁ g₁₂` is symmetric. -/
theorem bilin2DA1_isSymm (g₁₁ g₁₂ : ℂ) : (bilin2DA1 g₁₁ g₁₂).IsSymm := by
  rw [LinearMap.BilinForm.isSymm_def]
  intro x y
  simp only [bilin2DA1_apply]
  ring

/-- `bilin2DA1 g₁₁ g₁₂` is nondegenerate if and only if `g₁₂ ≠ 0`. -/
theorem bilin2DA1_nondegenerate_iff (g₁₁ g₁₂ : ℂ) :
    (bilin2DA1 g₁₁ g₁₂).Nondegenerate ↔ g₁₂ ≠ 0 := by
  refine ⟨fun h hg12 ↦ ?_, fun hg12 ↦ ?_⟩
  · have he2 : Alg2A1.e₂ = 0 := h.1 Alg2A1.e₂ fun y ↦ by simp [hg12]
    have h10 : (1 : ℂ) = 0 := congrArg Alg2A1.snd he2
    exact one_ne_zero h10
  · have hleft : ∀ x : Alg2A1, (∀ y : Alg2A1, bilin2DA1 g₁₁ g₁₂ x y = 0) → x = 0 := by
      intro x hx
      have hx2 := hx Alg2A1.e₂
      simp only [bilin2DA1_apply, Alg2A1.e₂_fst, Alg2A1.e₂_snd, mul_zero, mul_one, add_zero,
        zero_add] at hx2
      have hxfst : x.fst = 0 := (mul_eq_zero.mp hx2).resolve_left hg12
      have hx1 := hx Alg2A1.e₁
      simp only [bilin2DA1_apply, hxfst, Alg2A1.e₁_fst, Alg2A1.e₁_snd, mul_zero,
        mul_one, zero_add] at hx1
      have hxsnd : x.snd = 0 := (mul_eq_zero.mp hx1).resolve_left hg12
      exact Alg2A1.ext hxfst hxsnd
    exact ⟨hleft, fun y hy ↦ hleft y fun x ↦ by rw [(bilin2DA1_isSymm g₁₁ g₁₂).eq]; exact hy x⟩

/-- Canonical associative-invariant symmetric bilinear form on `Alg2A2` with metric matrix
`[[g₁₁, g₁₂], [g₁₂, g₁₂]]`. -/
def bilin2DA2 (g₁₁ g₁₂ : ℂ) : LinearMap.BilinForm ℂ Alg2A2 :=
  LinearMap.mk₂ ℂ
    (fun x y ↦ g₁₁ * x.fst * y.fst + g₁₂ * (x.fst * y.snd + x.snd * y.fst + x.snd * y.snd))
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)

/-- Definitional unfolding of `bilin2DA2`. -/
theorem bilin2DA2_def (g₁₁ g₁₂ : ℂ) (x y : Alg2A2) :
    bilin2DA2 g₁₁ g₁₂ x y =
      g₁₁ * x.fst * y.fst + g₁₂ * (x.fst * y.snd + x.snd * y.fst + x.snd * y.snd) := by
  rfl

/-- Pointwise evaluation of `bilin2DA2`. -/
@[simp]
theorem bilin2DA2_apply (g₁₁ g₁₂ : ℂ) (x y : Alg2A2) :
    bilin2DA2 g₁₁ g₁₂ x y =
      g₁₁ * x.fst * y.fst + g₁₂ * (x.fst * y.snd + x.snd * y.fst + x.snd * y.snd) := by
  rfl

/-- Metric-matrix entry `(1, 1)` of `bilin2DA2`. -/
theorem bilin2DA2_e₁_e₁ (g₁₁ g₁₂ : ℂ) : bilin2DA2 g₁₁ g₁₂ Alg2A2.e₁ Alg2A2.e₁ = g₁₁ := by
  simp

/-- Metric-matrix entry `(1, 2)` of `bilin2DA2`. -/
theorem bilin2DA2_e₁_e₂ (g₁₁ g₁₂ : ℂ) : bilin2DA2 g₁₁ g₁₂ Alg2A2.e₁ Alg2A2.e₂ = g₁₂ := by
  simp

/-- Metric-matrix entry `(2, 1)` of `bilin2DA2`. -/
theorem bilin2DA2_e₂_e₁ (g₁₁ g₁₂ : ℂ) : bilin2DA2 g₁₁ g₁₂ Alg2A2.e₂ Alg2A2.e₁ = g₁₂ := by
  simp

/-- Metric-matrix entry `(2, 2)` of `bilin2DA2`. -/
theorem bilin2DA2_e₂_e₂ (g₁₁ g₁₂ : ℂ) : bilin2DA2 g₁₁ g₁₂ Alg2A2.e₂ Alg2A2.e₂ = g₁₂ := by
  simp

/-- `bilin2DA2 g₁₁ g₁₂` is symmetric. -/
theorem bilin2DA2_isSymm (g₁₁ g₁₂ : ℂ) : (bilin2DA2 g₁₁ g₁₂).IsSymm := by
  rw [LinearMap.BilinForm.isSymm_def]
  intro x y
  simp only [bilin2DA2_apply]
  ring

/-- `bilin2DA2 g₁₁ g₁₂` is nondegenerate if and only if `g₁₂ ≠ 0` and `g₁₁ ≠ g₁₂`. -/
theorem bilin2DA2_nondegenerate_iff (g₁₁ g₁₂ : ℂ) :
    (bilin2DA2 g₁₁ g₁₂).Nondegenerate ↔ g₁₂ ≠ 0 ∧ g₁₁ ≠ g₁₂ := by
  refine ⟨fun h ↦ ⟨fun hg12 ↦ ?_, fun heq ↦ ?_⟩, fun ⟨hg12, hne⟩ ↦ ?_⟩
  · have he2 : Alg2A2.e₂ = 0 := h.1 Alg2A2.e₂ fun y ↦ by simp [hg12]
    exact one_ne_zero (congrArg Alg2A2.snd he2)
  · have hv : (⟨1, -1⟩ : Alg2A2) = 0 := h.1 ⟨1, -1⟩ fun y ↦ by
      simp only [bilin2DA2_apply, heq]
      ring
    exact one_ne_zero (congrArg Alg2A2.fst hv)
  · have hleft : ∀ x : Alg2A2, (∀ y : Alg2A2, bilin2DA2 g₁₁ g₁₂ x y = 0) → x = 0 := by
      intro x hx
      have hx1 := hx Alg2A2.e₁
      have hx2 := hx Alg2A2.e₂
      simp only [bilin2DA2_apply, Alg2A2.e₁_fst, Alg2A2.e₁_snd, Alg2A2.e₂_fst, Alg2A2.e₂_snd,
        mul_one, mul_zero, add_zero, zero_add] at hx1 hx2
      have hdiff : (g₁₁ - g₁₂) * x.fst = 0 := by linear_combination hx1 - hx2
      have hxfst : x.fst = 0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
      rw [hxfst, zero_add] at hx2
      have hxsnd : x.snd = 0 := (mul_eq_zero.mp hx2).resolve_left hg12
      exact Alg2A2.ext hxfst hxsnd
    exact ⟨hleft, fun y hy ↦ hleft y fun x ↦ by rw [(bilin2DA2_isSymm g₁₁ g₁₂).eq]; exact hy x⟩

/-- Family 1 of Proposition 3.11: `(Alg2A1, circ2DJ1 0 0, bilin2DA1 g₁₁ g₁₂)` with `g₁₂ ≠ 0` is a
quadratic Jacobi Novikov-Poisson algebra. -/
theorem isQuadraticJNPA_2DJ1_zero (g₁₁ : ℂ) {g₁₂ : ℂ} (hg₁₂ : g₁₂ ≠ 0) :
    IsQuadraticJNPA (circ2DJ1 0 0) (bilin2DA1 g₁₁ g₁₂) := by
  rw [isQuadraticJNPA_iff, isJNPAInvariantBilinForm_iff]
  refine ⟨isJacobiNovikovPoisson_circ2DJ1 0 0, bilin2DA1_isSymm g₁₁ g₁₂,
    (bilin2DA1_nondegenerate_iff g₁₁ g₁₂).mpr hg₁₂, ⟨fun a b c ↦ ?_, fun a b c ↦ ?_⟩⟩
  · simp; ring
  · simp

/-- Family 2 of Proposition 3.11: `(Alg2A1, circ2DJ1 k₁ (-2 * k₁), bilin2DA1 0 g₁₂)` with
`g₁₂ ≠ 0` is a quadratic Jacobi Novikov-Poisson algebra. -/
theorem isQuadraticJNPA_2DJ1_ne_zero (k₁ : ℂ) {g₁₂ : ℂ} (hg₁₂ : g₁₂ ≠ 0) :
    IsQuadraticJNPA (circ2DJ1 k₁ (-2 * k₁)) (bilin2DA1 0 g₁₂) := by
  rw [isQuadraticJNPA_iff, isJNPAInvariantBilinForm_iff]
  refine ⟨isJacobiNovikovPoisson_circ2DJ1 k₁ (-2 * k₁), bilin2DA1_isSymm 0 g₁₂,
    (bilin2DA1_nondegenerate_iff 0 g₁₂).mpr hg₁₂, ⟨fun a b c ↦ ?_, fun a b c ↦ ?_⟩⟩
  · simp only [bilin2DA1_apply, Alg2A1.mul_fst, Alg2A1.mul_snd]
    ring
  · simp only [bilin2DA1_apply, circ2DJ1_apply, Alg2A1.add_fst, Alg2A1.add_snd]
    ring

/-- Family 3 of Proposition 3.11: `(Alg2A1, circ2DJ2 k₁ (-2 * k₁), bilin2DA1 (-g₁₂ / k₁) g₁₂)`
with `k₁ ≠ 0` and `g₁₂ ≠ 0` is a quadratic Jacobi Novikov-Poisson algebra. -/
theorem isQuadraticJNPA_2DJ2 {k₁ g₁₂ : ℂ} (hk₁ : k₁ ≠ 0) (hg₁₂ : g₁₂ ≠ 0) :
    IsQuadraticJNPA (circ2DJ2 k₁ (-2 * k₁)) (bilin2DA1 (-g₁₂ / k₁) g₁₂) := by
  rw [isQuadraticJNPA_iff, isJNPAInvariantBilinForm_iff]
  refine ⟨isJacobiNovikovPoisson_circ2DJ2 k₁ (-2 * k₁), bilin2DA1_isSymm (-g₁₂ / k₁) g₁₂,
    (bilin2DA1_nondegenerate_iff (-g₁₂ / k₁) g₁₂).mpr hg₁₂, ⟨fun a b c ↦ ?_, fun a b c ↦ ?_⟩⟩
  · simp only [bilin2DA1_apply, Alg2A1.mul_fst, Alg2A1.mul_snd]
    ring
  · simp only [bilin2DA1_apply, circ2DJ2_apply, Alg2A1.add_fst, Alg2A1.add_snd]
    field_simp [hk₁]
    ring

/-- Family 4 of Proposition 3.11: `(Alg2A2, circ2DJ3 0 0, bilin2DA2 g₁₁ g₁₂)` with `g₁₂ ≠ 0` and
`g₁₁ ≠ g₁₂` is a quadratic Jacobi Novikov-Poisson algebra. -/
theorem isQuadraticJNPA_2DJ3_zero {g₁₁ g₁₂ : ℂ} (hg₁₂ : g₁₂ ≠ 0) (hne : g₁₁ ≠ g₁₂) :
    IsQuadraticJNPA (circ2DJ3 0 0) (bilin2DA2 g₁₁ g₁₂) := by
  rw [isQuadraticJNPA_iff, isJNPAInvariantBilinForm_iff]
  refine ⟨isJacobiNovikovPoisson_circ2DJ3 0 0, bilin2DA2_isSymm g₁₁ g₁₂,
    (bilin2DA2_nondegenerate_iff g₁₁ g₁₂).mpr ⟨hg₁₂, hne⟩, ⟨fun a b c ↦ ?_, fun a b c ↦ ?_⟩⟩
  · simp; ring
  · simp

private theorem eq_bilin2DA1_of_symm_assoc {B : LinearMap.BilinForm ℂ Alg2A1}
    (hsymm : B.IsSymm) (hassoc : ∀ a b c : Alg2A1, B (a * b) c = B a (b * c)) :
    B = bilin2DA1 (B Alg2A1.e₁ Alg2A1.e₁) (B Alg2A1.e₁ Alg2A1.e₂) := by
  have hg22 : B Alg2A1.e₂ Alg2A1.e₂ = 0 := by
    have h := hassoc Alg2A1.e₂ Alg2A1.e₂ Alg2A1.e₁
    rw [Alg2A1.e₂_mul_e₂, map_zero, LinearMap.zero_apply, Alg2A1.e₁_eq_one, mul_one] at h
    exact h.symm
  have hg21 : B Alg2A1.e₂ Alg2A1.e₁ = B Alg2A1.e₁ Alg2A1.e₂ := hsymm.eq _ _
  ext x y
  conv_lhs => rw [x.eq_smul_e₁_add_smul_e₂, y.eq_smul_e₁_add_smul_e₂]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hg21, hg22, bilin2DA1_apply]
  ring

private theorem eq_bilin2DA2_of_symm_assoc {B : LinearMap.BilinForm ℂ Alg2A2}
    (hsymm : B.IsSymm) (hassoc : ∀ a b c : Alg2A2, B (a * b) c = B a (b * c)) :
    B = bilin2DA2 (B Alg2A2.e₁ Alg2A2.e₁) (B Alg2A2.e₁ Alg2A2.e₂) := by
  have hg22 : B Alg2A2.e₂ Alg2A2.e₂ = B Alg2A2.e₁ Alg2A2.e₂ := by
    have h := hassoc Alg2A2.e₁ Alg2A2.e₂ Alg2A2.e₂
    rw [Alg2A2.e₁_eq_one, one_mul, Alg2A2.e₂_mul_e₂] at h
    exact h
  have hg21 : B Alg2A2.e₂ Alg2A2.e₁ = B Alg2A2.e₁ Alg2A2.e₂ := hsymm.eq _ _
  ext x y
  conv_lhs => rw [x.eq_smul_e₁_add_smul_e₂, y.eq_smul_e₁_add_smul_e₂]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hg21, hg22, bilin2DA2_apply]
  ring

private def liftQuadraticEquiv {A₁ A₂ : Type*} [CommRing A₁] [Algebra ℂ A₁]
    [CommRing A₂] [Algebra ℂ A₂] {circ₁ : A₁ →ₗ[ℂ] A₁ →ₗ[ℂ] A₁}
    {circ₂ : A₂ →ₗ[ℂ] A₂ →ₗ[ℂ] A₂} (e : JacobiNovikovPoissonEquiv ℂ circ₁ circ₂)
    (B : LinearMap.BilinForm ℂ A₁) :
    QuadraticJacobiNovikovPoissonEquiv ℂ circ₁ B circ₂
      (LinearMap.BilinForm.congr e.toAlgEquiv.toLinearEquiv B) where
  toJacobiNovikovPoissonEquiv := e
  map_bilin' a b := by
    change B (e.toAlgEquiv.symm (e.toAlgEquiv a)) (e.toAlgEquiv.symm (e.toAlgEquiv b)) = B a b
    simp

/-- Proposition 3.11 (`2-dim-quad`): Every 2-dimensional complex quadratic Jacobi Novikov-Poisson
algebra is isomorphic to one of the four canonical families. -/
theorem classification_2dim_quadratic {A : Type*} [CommRing A] [Algebra ℂ A]
    (hdim : Module.finrank ℂ A = 2) {circ : A →ₗ[ℂ] A →ₗ[ℂ] A}
    {B : LinearMap.BilinForm ℂ A} (h : IsQuadraticJNPA circ B) :
    (∃ g₁₁ g₁₂ : ℂ, g₁₂ ≠ 0 ∧
      Nonempty (QuadraticJacobiNovikovPoissonEquiv ℂ circ B
        (circ2DJ1 0 0) (bilin2DA1 g₁₁ g₁₂))) ∨
    (∃ k₁ g₁₂ : ℂ, k₁ ≠ 0 ∧ g₁₂ ≠ 0 ∧
      Nonempty (QuadraticJacobiNovikovPoissonEquiv ℂ circ B
        (circ2DJ1 k₁ (-2 * k₁)) (bilin2DA1 0 g₁₂))) ∨
    (∃ k₁ g₁₂ : ℂ, k₁ ≠ 0 ∧ g₁₂ ≠ 0 ∧
      Nonempty (QuadraticJacobiNovikovPoissonEquiv ℂ circ B
        (circ2DJ2 k₁ (-2 * k₁)) (bilin2DA1 (-g₁₂ / k₁) g₁₂))) ∨
    (∃ g₁₁ g₁₂ : ℂ, g₁₂ ≠ 0 ∧ g₁₁ ≠ g₁₂ ∧
      Nonempty (QuadraticJacobiNovikovPoissonEquiv ℂ circ B
        (circ2DJ3 0 0) (bilin2DA2 g₁₁ g₁₂))) := by
  have hjnpa : IsJacobiNovikovPoisson circ := ((isQuadraticJNPA_iff circ B).mp h).1
  rcases classification_2dim hdim hjnpa with ⟨k₁, k₂, ⟨e⟩⟩ | ⟨k₁, k₂, ⟨e⟩⟩ | ⟨k₁, k₂, ⟨e⟩⟩
  · let qe := liftQuadraticEquiv e B
    let B' := LinearMap.BilinForm.congr e.toAlgEquiv.toLinearEquiv B
    have hq := (isQuadraticJNPA_iff (circ2DJ1 k₁ k₂) B').mp (h.of_equiv qe)
    have hinv := (isJNPAInvariantBilinForm_iff (circ2DJ1 k₁ k₂) B').mp hq.2.2.2
    set g₁₁ := B' Alg2A1.e₁ Alg2A1.e₁
    set g₁₂ := B' Alg2A1.e₁ Alg2A1.e₂
    have hB' : B' = bilin2DA1 g₁₁ g₁₂ := eq_bilin2DA1_of_symm_assoc hq.2.1 hinv.1
    have hg12 : g₁₂ ≠ 0 := (bilin2DA1_nondegenerate_iff g₁₁ g₁₂).mp (hB' ▸ hq.2.2.1)
    have hinv1 := hinv.2 Alg2A1.e₁ Alg2A1.e₁ Alg2A1.e₁
    have hinv2 := hinv.2 Alg2A1.e₁ Alg2A1.e₁ Alg2A1.e₂
    rw [hB'] at hinv1 hinv2
    simp only [circ2DJ1_apply, bilin2DA1_apply, Alg2A1.e₁_fst, Alg2A1.e₁_snd, Alg2A1.e₂_fst,
      Alg2A1.e₂_snd, Alg2A1.add_fst, Alg2A1.add_snd] at hinv1 hinv2
    have hmul : (2 * k₁ + k₂) * g₁₂ = 0 := by linear_combination hinv2
    have hk2 : k₂ = -2 * k₁ := by
      have hsum : 2 * k₁ + k₂ = 0 := (mul_eq_zero.mp hmul).resolve_right hg12
      linear_combination hsum
    have hk1g11 : k₁ * g₁₁ = 0 := by linear_combination (1 / 3 : ℂ) * hinv1
    by_cases hk1 : k₁ = 0
    · left
      subst hk1
      have hk20 : k₂ = 0 := by simpa using hk2
      subst hk20
      refine ⟨g₁₁, g₁₂, hg12, ⟨?_⟩⟩
      rw [← hB']
      exact qe
    · right; left
      have hg11 : g₁₁ = 0 := (mul_eq_zero.mp hk1g11).resolve_left hk1
      subst hk2
      rw [hg11] at hB'
      refine ⟨k₁, g₁₂, hk1, hg12, ⟨?_⟩⟩
      rw [← hB']
      exact qe
  · let qe := liftQuadraticEquiv e B
    let B' := LinearMap.BilinForm.congr e.toAlgEquiv.toLinearEquiv B
    have hq := (isQuadraticJNPA_iff (circ2DJ2 k₁ k₂) B').mp (h.of_equiv qe)
    have hinv := (isJNPAInvariantBilinForm_iff (circ2DJ2 k₁ k₂) B').mp hq.2.2.2
    set g₁₁ := B' Alg2A1.e₁ Alg2A1.e₁
    set g₁₂ := B' Alg2A1.e₁ Alg2A1.e₂
    have hB' : B' = bilin2DA1 g₁₁ g₁₂ := eq_bilin2DA1_of_symm_assoc hq.2.1 hinv.1
    have hg12 : g₁₂ ≠ 0 := (bilin2DA1_nondegenerate_iff g₁₁ g₁₂).mp (hB' ▸ hq.2.2.1)
    have hinv1 := hinv.2 Alg2A1.e₁ Alg2A1.e₁ Alg2A1.e₁
    have hinv2 := hinv.2 Alg2A1.e₁ Alg2A1.e₁ Alg2A1.e₂
    rw [hB'] at hinv1 hinv2
    simp only [circ2DJ2_apply, bilin2DA1_apply, Alg2A1.e₁_fst, Alg2A1.e₁_snd, Alg2A1.e₂_fst,
      Alg2A1.e₂_snd, Alg2A1.add_fst, Alg2A1.add_snd] at hinv1 hinv2
    have hrel1 : k₁ * g₁₁ + g₁₂ = 0 := by linear_combination (1 / 3 : ℂ) * hinv1
    have hk1 : k₁ ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_add] at hrel1
      exact hg12 hrel1
    have hg11 : g₁₁ = -g₁₂ / k₁ := by
      apply (eq_div_iff hk1).mpr
      linear_combination hrel1
    have hmul : (2 * k₁ + k₂) * g₁₂ = 0 := by linear_combination hinv2
    have hk2 : k₂ = -2 * k₁ := by
      have hsum : 2 * k₁ + k₂ = 0 := (mul_eq_zero.mp hmul).resolve_right hg12
      linear_combination hsum
    right; right; left
    subst hk2
    rw [hg11] at hB'
    refine ⟨k₁, g₁₂, hk1, hg12, ⟨?_⟩⟩
    rw [← hB']
    exact qe
  · let qe := liftQuadraticEquiv e B
    let B' := LinearMap.BilinForm.congr e.toAlgEquiv.toLinearEquiv B
    have hq := (isQuadraticJNPA_iff (circ2DJ3 k₁ k₂) B').mp (h.of_equiv qe)
    have hinv := (isJNPAInvariantBilinForm_iff (circ2DJ3 k₁ k₂) B').mp hq.2.2.2
    set g₁₁ := B' Alg2A2.e₁ Alg2A2.e₁
    set g₁₂ := B' Alg2A2.e₁ Alg2A2.e₂
    have hB' : B' = bilin2DA2 g₁₁ g₁₂ := eq_bilin2DA2_of_symm_assoc hq.2.1 hinv.1
    rcases (bilin2DA2_nondegenerate_iff g₁₁ g₁₂).mp (hB' ▸ hq.2.2.1) with ⟨hg12, hne⟩
    have hinv1 := hinv.2 Alg2A2.e₁ Alg2A2.e₁ Alg2A2.e₁
    have hinv2 := hinv.2 Alg2A2.e₂ Alg2A2.e₂ Alg2A2.e₂
    rw [hB'] at hinv1 hinv2
    simp only [circ2DJ3_apply, bilin2DA2_apply, Alg2A2.e₁_fst, Alg2A2.e₁_snd, Alg2A2.e₂_fst,
      Alg2A2.e₂_snd, Alg2A2.add_fst, Alg2A2.add_snd] at hinv1 hinv2
    have hsum : (k₁ + k₂) * g₁₂ = 0 := by linear_combination (1 / 3 : ℂ) * hinv2
    have hk2 : k₂ = -k₁ := by
      have h0 : k₁ + k₂ = 0 := (mul_eq_zero.mp hsum).resolve_right hg12
      linear_combination h0
    have hrel1 : k₁ * g₁₁ + k₂ * g₁₂ = 0 := by linear_combination (1 / 3 : ℂ) * hinv1
    have hk1mul : k₁ * (g₁₁ - g₁₂) = 0 := by
      rw [hk2] at hrel1
      linear_combination hrel1
    have hk1 : k₁ = 0 := (mul_eq_zero.mp hk1mul).resolve_right (sub_ne_zero.mpr hne)
    right; right; right
    subst hk1
    have hk20 : k₂ = 0 := by simpa using hk2
    subst hk20
    refine ⟨g₁₁, g₁₂, hg12, hne, ⟨?_⟩⟩
    rw [← hB']
    exact qe

end Papers.arxiv_2602_12516
