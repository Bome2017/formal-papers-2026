module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarou Jin, Yanyong Hong, "Transposed
   Novikov-Poisson algebras", arXiv:2602.12519, https://arxiv.org/abs/2602.12519. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_12519/README.md.
-/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Papers.arxiv_2602_12519.Defs
public import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists

/-!
# Identities and Classification of Two-Dimensional Transposed Novikov-Poisson Algebras

This module formalizes the fundamental identities in transposed Novikov-Poisson algebras, the
complete classification of two-dimensional transposed Novikov-Poisson algebras with nonzero Novikov
product over algebraically closed fields of characteristic not `2` (in particular over `ℂ`), and
the resulting nontrivial infinite-dimensional transposed Poisson structures on the Laurent
affinization `L(N₃)` from Jiarou Jin and Yanyong Hong, *Transposed Novikov-Poisson algebras*
(`arXiv:2602.12519v1`).

## Main declarations

- `Papers.arxiv_2602_12519.IsTransposedNovikovPoisson.dot_circ_right_comm`,
  `IsTransposedNovikovPoisson.circ_circ_dot_comm`,
  `IsTransposedNovikovPoisson.circ_circ_dot_sub`,
  `IsTransposedNovikovPoisson.circ_circ_dot_symm`,
  `IsTransposedNovikovPoisson.circ_circ_dot_symm_of_ne_zero`: identities in transposed
  Novikov-Poisson algebras.
- `Papers.arxiv_2602_12519.dim2T2Circ`, `dim2T2Dot`, `dim2T3Circ`, `dim2N1Circ`, `dim2N1Dot`,
  `dim2N2Circ`, `dim2N2Dot`, `dim2N3Circ`, `dim2N3Dot`, `dim2N4Circ`, `dim2N5Circ`, `dim2N6Circ`,
  `Dim2CanonicalTNP`: the eight canonical two-dimensional model families `(T2)`–`(T3)` and
  `(N1)`–`(N6)`.
- `Papers.arxiv_2602_12519.Dim2CanonicalTNP.isTransposedNovikovPoisson`,
  `Dim2CanonicalTNP.circ_ne_zero`, `Dim2CanonicalTNP.exists_equiv_of_isAlgClosed`,
  `Dim2CanonicalTNP.exists_equiv_complex`: soundness and complete isomorphism classification of
  two-dimensional transposed Novikov-Poisson algebras with `circ ≠ 0`.
- `Papers.arxiv_2602_12519.isTransposedPoissonPair_laurent_dim2N3`,
  `nontrivial_laurent_dim2N3`, `exists_nontrivial_transposedPoisson_laurent_dim2N3_complex`:
  nontrivial infinite-dimensional transposed Poisson structures on the Laurent affinization `L(N₃)`.

## Source correspondence

- `Transposed_Novikov-Poisson_algebras-Final-new.tex`, Proposition 2.20
  (`\label{Tid1,Tid2,Tid3,Tid4}`, L813–844), Proposition 2.21 (`\label{2-dim}`, L872–900),
  Remark 2.22 (L901–904).

## Formalization Notes

None in this section.
-/

public section

namespace Papers.arxiv_2602_12519

open scoped TensorProduct
open LaurentPolynomial

/-! ### 1. Fundamental identities in transposed Novikov-Poisson algebras -/

section Identities

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- In a transposed Novikov-Poisson algebra with `2` invertible, `(x ∘ y) · z = (x ∘ z) · y`. -/
theorem IsTransposedNovikovPoisson.dot_circ_right_comm [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ) (x y z : A) :
    dot (circ x y) z = dot (circ x z) y := by
  rw [h.commAssoc.comm (circ x y) z, h.commAssoc.comm (circ x z) y,
    h.dot_circ_eq_invOf_two, h.dot_circ_eq_invOf_two, h.commAssoc.comm z x,
    h.commAssoc.comm y x, h.mul_circ_comm x z y, h.commAssoc.comm z y]

private lemma four_nsmul_dot_circ_circ {dot circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsTransposedNovikovPoisson dot circ) (a b c h_el : A) :
    (2 : ℕ) • (2 : ℕ) • dot h_el (circ (circ a b) c) =
      circ (circ (dot h_el a) b) c + circ (circ a (dot h_el b)) c +
        (2 : ℕ) • circ (circ a b) (dot h_el c) := by
  rw [h.two_nsmul_dot_circ (circ a b) c h_el, nsmul_add,
    two_nsmul (circ (dot h_el (circ a b)) c), ← LinearMap.add_apply, ← map_add, ← two_nsmul,
    h.two_nsmul_dot_circ a b h_el, map_add, LinearMap.add_apply]

/-- In any transposed Novikov-Poisson algebra, `(x ∘ y) ∘ (h · z) = (x ∘ z) ∘ (h · y)`. -/
theorem IsTransposedNovikovPoisson.circ_circ_dot_comm {dot circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsTransposedNovikovPoisson dot circ) (x y z h_el : A) :
    circ (circ x y) (dot h_el z) = circ (circ x z) (dot h_el y) := by
  have heq : (2 : ℕ) • (2 : ℕ) • dot h_el (circ (circ x y) z) =
      (2 : ℕ) • (2 : ℕ) • dot h_el (circ (circ x z) y) := by
    rw [h.leftNovikov.mul_right_comm x y z]
  rw [four_nsmul_dot_circ_circ h x y z h_el, four_nsmul_dot_circ_circ h x z y h_el,
    h.leftNovikov.mul_right_comm x (dot h_el y) z,
    h.leftNovikov.mul_right_comm x (dot h_el z) y,
    h.leftNovikov.mul_right_comm (dot h_el x) y z, two_nsmul, two_nsmul] at heq
  apply sub_eq_zero.mp
  calc circ (circ x y) (dot h_el z) - circ (circ x z) (dot h_el y)
      = (circ (circ (dot h_el x) z) y + circ (circ x z) (dot h_el y) +
          (circ (circ x y) (dot h_el z) + circ (circ x y) (dot h_el z))) -
        (circ (circ (dot h_el x) z) y + circ (circ x y) (dot h_el z) +
          (circ (circ x z) (dot h_el y) + circ (circ x z) (dot h_el y))) := by abel
    _ = 0 := sub_eq_zero.mpr heq

/-- In any transposed Novikov-Poisson algebra,
`(x ∘ y) ∘ (h · z) - (y ∘ x) ∘ (h · z) = (h · x) ∘ (y ∘ z) - (h · y) ∘ (x ∘ z)`. -/
theorem IsTransposedNovikovPoisson.circ_circ_dot_sub {dot circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsTransposedNovikovPoisson dot circ) (x y z h_el : A) :
    circ (circ x y) (dot h_el z) - circ (circ y x) (dot h_el z) =
      circ (dot h_el x) (circ y z) - circ (dot h_el y) (circ x z) := by
  have expand_r (a b : A) :
      (2 : ℕ) • (2 : ℕ) • dot h_el (circ a (circ b z)) =
        (2 : ℕ) • circ (dot h_el a) (circ b z) + circ a (circ (dot h_el b) z) +
          circ a (circ b (dot h_el z)) := by
    rw [h.two_nsmul_dot_circ a (circ b z) h_el, nsmul_add,
      two_nsmul (circ a (dot h_el (circ b z))), ← map_add, ← two_nsmul,
      h.two_nsmul_dot_circ b z h_el, map_add, add_assoc]
  have hzero :
      (2 : ℕ) • (2 : ℕ) • dot h_el (circ (circ x y) z) -
        (2 : ℕ) • (2 : ℕ) • dot h_el (circ x (circ y z)) -
        ((2 : ℕ) • (2 : ℕ) • dot h_el (circ (circ y x) z) -
          (2 : ℕ) • (2 : ℕ) • dot h_el (circ y (circ x z))) = 0 := by
    rw [← nsmul_sub, ← nsmul_sub, ← nsmul_sub, ← nsmul_sub, ← nsmul_sub, ← nsmul_sub,
      ← map_sub, ← map_sub, ← map_sub, h.leftNovikov.left_symm x y z, sub_self, map_zero,
      nsmul_zero, nsmul_zero]
  rw [four_nsmul_dot_circ_circ h x y z h_el, expand_r x y,
    four_nsmul_dot_circ_circ h y x z h_el, expand_r y x] at hzero
  simp only [two_nsmul] at hzero
  have hls1 := sub_eq_zero.mpr (h.leftNovikov.left_symm (dot h_el x) y z)
  have hls2 := sub_eq_zero.mpr (h.leftNovikov.left_symm x (dot h_el y) z)
  have hls3 := sub_eq_zero.mpr (h.leftNovikov.left_symm x y (dot h_el z))
  apply sub_eq_zero.mp
  calc circ (circ x y) (dot h_el z) - circ (circ y x) (dot h_el z) -
        (circ (dot h_el x) (circ y z) - circ (dot h_el y) (circ x z))
      = (circ (circ (dot h_el x) y) z + circ (circ x (dot h_el y)) z +
          (circ (circ x y) (dot h_el z) + circ (circ x y) (dot h_el z)) -
          (circ (dot h_el x) (circ y z) + circ (dot h_el x) (circ y z) +
            circ x (circ (dot h_el y) z) + circ x (circ y (dot h_el z))) -
          (circ (circ (dot h_el y) x) z + circ (circ y (dot h_el x)) z +
            (circ (circ y x) (dot h_el z) + circ (circ y x) (dot h_el z)) -
            (circ (dot h_el y) (circ x z) + circ (dot h_el y) (circ x z) +
              circ y (circ (dot h_el x) z) + circ y (circ x (dot h_el z))))) -
        (circ (circ (dot h_el x) y) z - circ (dot h_el x) (circ y z) -
          (circ (circ y (dot h_el x)) z - circ y (circ (dot h_el x) z))) -
        (circ (circ x (dot h_el y)) z - circ x (circ (dot h_el y) z) -
          (circ (circ (dot h_el y) x) z - circ (dot h_el y) (circ x z))) -
        (circ (circ x y) (dot h_el z) - circ x (circ y (dot h_el z)) -
          (circ (circ y x) (dot h_el z) - circ y (circ x (dot h_el z)))) := by abel
    _ = 0 := by rw [hzero, hls1, hls2, hls3]; abel

/-- In a transposed Novikov-Poisson algebra with `3` invertible,
`(x ∘ y) ∘ (h · z) = (y ∘ x) ∘ (h · z)`. -/
theorem IsTransposedNovikovPoisson.circ_circ_dot_symm [Invertible (3 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ) (x y z h_el : A) :
    circ (circ x y) (dot h_el z) = circ (circ y x) (dot h_el z) := by
  have hsub := h.circ_circ_dot_sub x y z h_el
  rw [h.mul_circ_comm h_el x (circ y z), h.mul_circ_comm h_el y (circ x z)] at hsub
  have hyz : (2 : ℕ) • circ (dot h_el (circ y z)) x =
      circ (circ (dot h_el x) y) z + circ (circ y x) (dot h_el z) := by
    rw [two_nsmul, ← LinearMap.add_apply, ← map_add, ← two_nsmul, h.two_nsmul_dot_circ y z h_el,
      map_add, LinearMap.add_apply, h.leftNovikov.mul_right_comm (dot h_el y) z x,
      h.leftNovikov.mul_right_comm y (dot h_el z) x, h.mul_circ_comm h_el y x]
  have hxz : (2 : ℕ) • circ (dot h_el (circ x z)) y =
      circ (circ (dot h_el x) y) z + circ (circ x y) (dot h_el z) := by
    rw [two_nsmul, ← LinearMap.add_apply, ← map_add, ← two_nsmul, h.two_nsmul_dot_circ x z h_el,
      map_add, LinearMap.add_apply, h.leftNovikov.mul_right_comm (dot h_el x) z y,
      h.leftNovikov.mul_right_comm x (dot h_el z) y]
  have htwo := congrArg ((2 : ℕ) • ·) hsub
  rw [nsmul_sub, nsmul_sub, hyz, hxz] at htwo
  set diff := circ (circ x y) (dot h_el z) - circ (circ y x) (dot h_el z)
  have hthree : (3 : R) • diff = 0 := by
    have h3 : (3 : R) • diff = ((3 : ℕ) : R) • diff := by norm_num
    rw [h3, Nat.cast_smul_eq_nsmul]
    simp only [diff, succ_nsmul, zero_nsmul, zero_add] at htwo ⊢
    calc _ = ((circ (circ x y) (dot h_el z) + circ (circ x y) (dot h_el z)) -
          (circ (circ y x) (dot h_el z) + circ (circ y x) (dot h_el z))) -
          ((circ (circ (dot h_el x) y) z + circ (circ y x) (dot h_el z)) -
            (circ (circ (dot h_el x) y) z + circ (circ x y) (dot h_el z))) := by abel
      _ = 0 := sub_eq_zero.mpr htwo
  have hdiff : diff = 0 := by rw [← invOf_smul_smul (3 : R) diff, hthree, smul_zero]
  exact sub_eq_zero.mp hdiff

/-- Over a field of characteristic not `3`, `(x ∘ y) ∘ (h · z) = (y ∘ x) ∘ (h · z)` in any
transposed Novikov-Poisson algebra. -/
theorem IsTransposedNovikovPoisson.circ_circ_dot_symm_of_ne_zero
    {k B : Type*} [Field k] [AddCommGroup B] [Module k B] (h3 : (3 : k) ≠ 0)
    {dot circ : B →ₗ[k] B →ₗ[k] B} (h : IsTransposedNovikovPoisson dot circ) (x y z h_el : B) :
    circ (circ x y) (dot h_el z) = circ (circ y x) (dot h_el z) := by
  let _ : Invertible (3 : k) := invertibleOfNonzero h3
  exact h.circ_circ_dot_symm x y z h_el

end Identities

/-! ### 2. Canonical two-dimensional transposed Novikov-Poisson models -/

section CanonicalModels

variable {R : Type*} [CommRing R]

private def mkDim2Bilin (b00 b01 b10 b11 : Fin 2 → R) :
    (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
  LinearMap.mk₂ R
    (fun x y ↦ (x 0 * y 0) • b00 + (x 0 * y 1) • b01 + (x 1 * y 0) • b10 + (x 1 * y 1) • b11)
    (fun _ _ _ ↦ by ext i; simp; ring) (fun _ _ _ ↦ by ext i; simp; ring)
    (fun _ _ _ ↦ by ext i; simp; ring) (fun _ _ _ ↦ by ext i; simp; ring)

@[simp]
private lemma mkDim2Bilin_apply (b00 b01 b10 b11 x y : Fin 2 → R) :
    mkDim2Bilin b00 b01 b10 b11 x y =
      (x 0 * y 0) • b00 + (x 0 * y 1) • b01 + (x 1 * y 0) • b10 + (x 1 * y 1) • b11 := by rfl

/-- Canonical Novikov multiplication `(T2)` on `Fin 2 → R` with `e₂ ∘ e₂ = e₁`. -/
def dim2T2Circ : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) := mkDim2Bilin 0 0 0 ![1, 0]

/-- Compatible commutative associative multiplication on `(T2)` with `e₁ · e₂ = e₂ · e₁ = m e₁`
and `e₂ · e₂ = n e₁ + m e₂`. -/
def dim2T2Dot (m n : R) : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
  mkDim2Bilin 0 ![m, 0] ![m, 0] ![n, m]

/-- Canonical Novikov multiplication `(T3)` on `Fin 2 → R` with `e₂ ∘ e₁ = -e₁`. -/
def dim2T3Circ : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) := mkDim2Bilin 0 0 ![-1, 0] 0

/-- Canonical Novikov multiplication `(N1)` on `Fin 2 → R` with `e₁ ∘ e₁ = e₁` and
`e₂ ∘ e₂ = e₂`. -/
def dim2N1Circ : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) := mkDim2Bilin ![1, 0] 0 0 ![0, 1]

/-- Compatible commutative associative multiplication on `(N1)` with `e₁ · e₁ = n e₁` and
`e₂ · e₂ = m e₂`. -/
def dim2N1Dot (m n : R) : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
  mkDim2Bilin ![n, 0] 0 0 ![0, m]

/-- Canonical Novikov multiplication `(N2)` on `Fin 2 → R` with `e₂ ∘ e₂ = e₂`. -/
def dim2N2Circ : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) := mkDim2Bilin 0 0 0 ![0, 1]

/-- Compatible commutative associative multiplication on `(N2)` with `e₁ · e₁ = n e₁` and
`e₂ · e₂ = m e₂`. -/
def dim2N2Dot (m n : R) : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
  mkDim2Bilin ![n, 0] 0 0 ![0, m]

/-- Canonical Novikov multiplication `(N3)` on `Fin 2 → R` with `e₁ ∘ e₂ = e₂ ∘ e₁ = e₁` and
`e₂ ∘ e₂ = e₂`. -/
def dim2N3Circ : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
  mkDim2Bilin 0 ![1, 0] ![1, 0] ![0, 1]

/-- Compatible commutative associative multiplication on `(N3)` with `e₁ · e₂ = e₂ · e₁ = n e₁`
and `e₂ · e₂ = m e₁ + n e₂`. -/
def dim2N3Dot (m n : R) : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
  mkDim2Bilin 0 ![n, 0] ![n, 0] ![m, n]

/-- Canonical Novikov multiplication `(N4)` on `Fin 2 → R` with `e₁ ∘ e₂ = e₁` and
`e₂ ∘ e₂ = e₂`. -/
def dim2N4Circ : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) := mkDim2Bilin 0 ![1, 0] 0 ![0, 1]

/-- Canonical Novikov multiplication `(N5)` on `Fin 2 → R` with `e₁ ∘ e₂ = e₁` and
`e₂ ∘ e₂ = e₁ + e₂`. -/
def dim2N5Circ : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
  mkDim2Bilin 0 ![1, 0] 0 ![1, 1]

/-- Canonical Novikov multiplication `(N6)` on `Fin 2 → R` with `e₁ ∘ e₂ = e₁`, `e₂ ∘ e₁ = l e₁`,
and `e₂ ∘ e₂ = e₂`. -/
def dim2N6Circ (l : R) : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
  mkDim2Bilin 0 ![1, 0] ![l, 0] ![0, 1]

@[simp] theorem dim2T2Circ_apply (x y : Fin 2 → R) :
    dim2T2Circ x y = ![x 1 * y 1, 0] := by ext i; fin_cases i <;> simp [dim2T2Circ]

@[simp] theorem dim2T2Dot_apply (m n : R) (x y : Fin 2 → R) :
    dim2T2Dot m n x y = ![m * (x 0 * y 1 + x 1 * y 0) + n * (x 1 * y 1), m * (x 1 * y 1)] := by
  ext i; fin_cases i <;> simp [dim2T2Dot] <;> ring

@[simp] theorem dim2T3Circ_apply (x y : Fin 2 → R) :
    dim2T3Circ x y = ![-(x 1 * y 0), 0] := by ext i; fin_cases i <;> simp [dim2T3Circ]

@[simp] theorem dim2N1Circ_apply (x y : Fin 2 → R) :
    dim2N1Circ x y = ![x 0 * y 0, x 1 * y 1] := by ext i; fin_cases i <;> simp [dim2N1Circ]

@[simp] theorem dim2N1Dot_apply (m n : R) (x y : Fin 2 → R) :
    dim2N1Dot m n x y = ![n * (x 0 * y 0), m * (x 1 * y 1)] := by
  ext i; fin_cases i <;> simp [dim2N1Dot] <;> ring

@[simp] theorem dim2N2Circ_apply (x y : Fin 2 → R) :
    dim2N2Circ x y = ![0, x 1 * y 1] := by ext i; fin_cases i <;> simp [dim2N2Circ]

@[simp] theorem dim2N2Dot_apply (m n : R) (x y : Fin 2 → R) :
    dim2N2Dot m n x y = ![n * (x 0 * y 0), m * (x 1 * y 1)] := by
  ext i; fin_cases i <;> simp [dim2N2Dot] <;> ring

@[simp] theorem dim2N3Circ_apply (x y : Fin 2 → R) :
    dim2N3Circ x y = ![x 0 * y 1 + x 1 * y 0, x 1 * y 1] := by
  ext i; fin_cases i <;> simp [dim2N3Circ]

@[simp] theorem dim2N3Dot_apply (m n : R) (x y : Fin 2 → R) :
    dim2N3Dot m n x y = ![n * (x 0 * y 1 + x 1 * y 0) + m * (x 1 * y 1), n * (x 1 * y 1)] := by
  ext i; fin_cases i <;> simp [dim2N3Dot] <;> ring

@[simp] theorem dim2N4Circ_apply (x y : Fin 2 → R) :
    dim2N4Circ x y = ![x 0 * y 1, x 1 * y 1] := by ext i; fin_cases i <;> simp [dim2N4Circ]

@[simp] theorem dim2N5Circ_apply (x y : Fin 2 → R) :
    dim2N5Circ x y = ![x 0 * y 1 + x 1 * y 1, x 1 * y 1] := by
  ext i; fin_cases i <;> simp [dim2N5Circ]

@[simp] theorem dim2N6Circ_apply (l : R) (x y : Fin 2 → R) :
    dim2N6Circ l x y = ![x 0 * y 1 + l * (x 1 * y 0), x 1 * y 1] := by
  ext i; fin_cases i
  · simp [dim2N6Circ]; ring
  · simp [dim2N6Circ]

/-- Canonical model tag for the eight families `(T2)`–`(T3)` and `(N1)`–`(N6)` of two-dimensional
transposed Novikov-Poisson algebras with nonzero Novikov product. -/
inductive Dim2CanonicalTNP (S : Type*) [Zero S] [One S] : Type _
  | T2 (m n : S)
  | T3
  | N1 (m n : S)
  | N2 (m n : S)
  | N3 (m n : S)
  | N4
  | N5
  | N6 (l : S) (hl0 : l ≠ 0) (hl1 : l ≠ 1)

/-- The commutative associative multiplication `dot` of a canonical two-dimensional model. -/
def Dim2CanonicalTNP.dot : Dim2CanonicalTNP R → (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R)
  | .T2 m n => dim2T2Dot m n
  | .T3 => 0
  | .N1 m n => dim2N1Dot m n
  | .N2 m n => dim2N2Dot m n
  | .N3 m n => dim2N3Dot m n
  | .N4 => 0
  | .N5 => 0
  | .N6 _ _ _ => 0

/-- The Novikov multiplication `circ` of a canonical two-dimensional model. -/
def Dim2CanonicalTNP.circ : Dim2CanonicalTNP R → (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R)
  | .T2 _ _ => dim2T2Circ
  | .T3 => dim2T3Circ
  | .N1 _ _ => dim2N1Circ
  | .N2 _ _ => dim2N2Circ
  | .N3 _ _ => dim2N3Circ
  | .N4 => dim2N4Circ
  | .N5 => dim2N5Circ
  | .N6 l _ _ => dim2N6Circ l

/-- Every canonical model `c : Dim2CanonicalTNP R` defines a transposed Novikov-Poisson algebra on
`Fin 2 → R`. -/
theorem Dim2CanonicalTNP.isTransposedNovikovPoisson (c : Dim2CanonicalTNP R) :
    IsTransposedNovikovPoisson c.dot c.circ := by
  rw [isTransposedNovikovPoisson_iff, isCommAssocBilin_iff, isLeftNovikovBilin_iff]
  refine ⟨⟨fun x y z ↦ ?_, fun x y ↦ ?_⟩, ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩,
    fun x y z ↦ ?_, fun x y z ↦ ?_⟩ <;>
    (cases c <;> (ext i; fin_cases i <;>
      simp [Dim2CanonicalTNP.dot, Dim2CanonicalTNP.circ] <;> ring))

/-- Every canonical model `c : Dim2CanonicalTNP R` over a nontrivial ring has `c.circ ≠ 0`. -/
theorem Dim2CanonicalTNP.circ_ne_zero [Nontrivial R] (c : Dim2CanonicalTNP R) :
    c.circ ≠ 0 := by
  intro h0
  have eval_at (x y : Fin 2 → R) (i : Fin 2) : c.circ x y i = 0 := by
    simpa using congrFun (LinearMap.congr_fun (LinearMap.congr_fun h0 x) y) i
  cases c with
  | T2 _ _ => simpa [Dim2CanonicalTNP.circ] using eval_at ![0, 1] ![0, 1] 0
  | T3 => simpa [Dim2CanonicalTNP.circ] using eval_at ![0, 1] ![1, 0] 0
  | N1 _ _ => simpa [Dim2CanonicalTNP.circ] using eval_at ![1, 0] ![1, 0] 0
  | N2 _ _ => simpa [Dim2CanonicalTNP.circ] using eval_at ![0, 1] ![0, 1] 1
  | N3 _ _ => simpa [Dim2CanonicalTNP.circ] using eval_at ![0, 1] ![0, 1] 1
  | N4 => simpa [Dim2CanonicalTNP.circ] using eval_at ![0, 1] ![0, 1] 1
  | N5 => simpa [Dim2CanonicalTNP.circ] using eval_at ![0, 1] ![0, 1] 1
  | N6 _ _ _ => simpa [Dim2CanonicalTNP.circ] using eval_at ![0, 1] ![0, 1] 1

end CanonicalModels

/-! ### 3. Exhaustiveness of the two-dimensional classification -/

section Classification

private def pullBilin {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (op : M →ₗ[R] M →ₗ[R] M) :
    N →ₗ[R] N →ₗ[R] N :=
  LinearMap.mk₂ R (fun x y ↦ e (op (e.symm x) (e.symm y)))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

@[simp]
private lemma pullBilin_apply {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (op : M →ₗ[R] M →ₗ[R] M) (x y : N) :
    pullBilin e op x y = e (op (e.symm x) (e.symm y)) := by rfl

private def pullTNP {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (dot circ : M →ₗ[R] M →ₗ[R] M) :
    TransposedNovikovPoissonEquiv dot circ (pullBilin e dot) (pullBilin e circ) where
  __ := e
  map_dot' x y := by simp
  map_circ' x y := by simp

private lemma isTransposedNovikovPoisson_pullBilin {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N)
    {dot circ : M →ₗ[R] M →ₗ[R] M} (h : IsTransposedNovikovPoisson dot circ) :
    IsTransposedNovikovPoisson (pullBilin e dot) (pullBilin e circ) := by
  rw [isTransposedNovikovPoisson_iff, isCommAssocBilin_iff, isLeftNovikovBilin_iff]
  refine ⟨⟨fun x y z ↦ ?_, fun x y ↦ ?_⟩, ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩,
    fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp [h.commAssoc.assoc]
  · simp [h.commAssoc.comm (e.symm x) (e.symm y)]
  · simpa [map_sub] using congrArg e (h.leftNovikov.left_symm (e.symm x) (e.symm y) (e.symm z))
  · simp [h.leftNovikov.mul_right_comm]
  · simp [h.mul_circ_comm]
  · simpa [map_add, map_nsmul] using
      congrArg e (h.two_nsmul_dot_circ (e.symm x) (e.symm y) (e.symm z))

private lemma fin2_decomp {R : Type*} [CommRing R] (x : Fin 2 → R) :
    x = x 0 • ![1, 0] + x 1 • ![0, 1] := by
  ext i; fin_cases i <;> simp

private lemma bilin_fin2_expand {R : Type*} [CommRing R]
    (op : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R)) (x y : Fin 2 → R) :
    op x y = (x 0 * y 0) • op ![1, 0] ![1, 0] + (x 0 * y 1) • op ![1, 0] ![0, 1] +
      (x 1 * y 0) • op ![0, 1] ![1, 0] + (x 1 * y 1) • op ![0, 1] ![0, 1] := by
  conv_lhs => rw [fin2_decomp x, fin2_decomp y]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul]
  ext i; fin_cases i <;> simp <;> ring

private lemma bilin_fin2_ext {R : Type*} [CommRing R]
    {op₁ op₂ : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R)}
    (h00 : op₁ ![1, 0] ![1, 0] = op₂ ![1, 0] ![1, 0])
    (h01 : op₁ ![1, 0] ![0, 1] = op₂ ![1, 0] ![0, 1])
    (h10 : op₁ ![0, 1] ![1, 0] = op₂ ![0, 1] ![1, 0])
    (h11 : op₁ ![0, 1] ![0, 1] = op₂ ![0, 1] ![0, 1]) : op₁ = op₂ := by
  apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
  rw [bilin_fin2_expand op₁ x y, bilin_fin2_expand op₂ x y, h00, h01, h10, h11]

private noncomputable def dim2BasisChange {k : Type*} [Field k] (f₁ f₂ : Fin 2 → k)
    (hdet : f₁ 0 * f₂ 1 - f₁ 1 * f₂ 0 ≠ 0) : (Fin 2 → k) ≃ₗ[k] (Fin 2 → k) where
  toFun x := x 0 • f₁ + x 1 • f₂
  map_add' x y := by ext i; simp; ring
  map_smul' r x := by ext i; simp; ring
  invFun y := (f₁ 0 * f₂ 1 - f₁ 1 * f₂ 0)⁻¹ •
    ![f₂ 1 * y 0 - f₂ 0 * y 1, -f₁ 1 * y 0 + f₁ 0 * y 1]
  left_inv x := by ext i; fin_cases i <;> simp <;> field_simp [hdet] <;> ring
  right_inv y := by ext i; fin_cases i <;> simp <;> field_simp [hdet] <;> ring

private lemma exists_pullback_fin2 {k : Type*} [Field k]
    {dot circ targetCirc : (Fin 2 → k) →ₗ[k] (Fin 2 → k) →ₗ[k] (Fin 2 → k)}
    (h : IsTransposedNovikovPoisson dot circ) (f₁ f₂ : Fin 2 → k)
    (hdet : f₁ 0 * f₂ 1 - f₁ 1 * f₂ 0 ≠ 0)
    (h00 : circ f₁ f₁ = targetCirc ![1, 0] ![1, 0] 0 • f₁ + targetCirc ![1, 0] ![1, 0] 1 • f₂)
    (h01 : circ f₁ f₂ = targetCirc ![1, 0] ![0, 1] 0 • f₁ + targetCirc ![1, 0] ![0, 1] 1 • f₂)
    (h10 : circ f₂ f₁ = targetCirc ![0, 1] ![1, 0] 0 • f₁ + targetCirc ![0, 1] ![1, 0] 1 • f₂)
    (h11 : circ f₂ f₂ = targetCirc ![0, 1] ![0, 1] 0 • f₁ + targetCirc ![0, 1] ![0, 1] 1 • f₂) :
    ∃ dot' : (Fin 2 → k) →ₗ[k] (Fin 2 → k) →ₗ[k] (Fin 2 → k),
      IsTransposedNovikovPoisson dot' targetCirc ∧
        Nonempty (TransposedNovikovPoissonEquiv dot circ dot' targetCirc) := by
  let e := (dim2BasisChange f₁ f₂ hdet).symm
  have he0 : e.symm ![1, 0] = f₁ := by ext i; simp [e, dim2BasisChange]
  have he1 : e.symm ![0, 1] = f₂ := by ext i; simp [e, dim2BasisChange]
  have he_apply (v : Fin 2 → k) : e.symm v = v 0 • f₁ + v 1 • f₂ := rfl
  have hcirc_eq : pullBilin e circ = targetCirc :=
    bilin_fin2_ext
      (e.symm.injective (by rw [pullBilin_apply, e.symm_apply_apply, he0, h00, he_apply]))
      (e.symm.injective (by rw [pullBilin_apply, e.symm_apply_apply, he0, he1, h01, he_apply]))
      (e.symm.injective (by rw [pullBilin_apply, e.symm_apply_apply, he1, he0, h10, he_apply]))
      (e.symm.injective (by rw [pullBilin_apply, e.symm_apply_apply, he1, h11, he_apply]))
  exact ⟨pullBilin e dot, hcirc_eq ▸ isTransposedNovikovPoisson_pullBilin e h,
    ⟨hcirc_eq ▸ pullTNP e dot circ⟩⟩

private lemma vec2_eq {R : Type*} (v : Fin 2 → R) : v = ![v 0, v 1] := by
  ext i; fin_cases i <;> rfl

private lemma solve_compatible_dot {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    (c₀ : Dim2CanonicalTNP k) {dot : (Fin 2 → k) →ₗ[k] (Fin 2 → k) →ₗ[k] (Fin 2 → k)}
    (h : IsTransposedNovikovPoisson dot c₀.circ) :
    ∃ c : Dim2CanonicalTNP k, dot = c.dot ∧ c₀.circ = c.circ := by
  set u₀ := dot ![1, 0] ![1, 0] 0; set u₁ := dot ![1, 0] ![1, 0] 1
  set v₀ := dot ![1, 0] ![0, 1] 0; set v₁ := dot ![1, 0] ![0, 1] 1
  set w₀ := dot ![0, 1] ![0, 1] 0; set w₁ := dot ![0, 1] ![0, 1] 1
  have hu : dot ![1, 0] ![1, 0] = ![u₀, u₁] := vec2_eq _
  have hv : dot ![1, 0] ![0, 1] = ![v₀, v₁] := vec2_eq _
  have hv' : dot ![0, 1] ![1, 0] = ![v₀, v₁] := by rw [h.commAssoc.comm, hv]
  have hw : dot ![0, 1] ![0, 1] = ![w₀, w₁] := vec2_eq _
  have dot_val (x y : Fin 2 → k) :
      dot x y = (x 0 * y 0) • ![u₀, u₁] + (x 0 * y 1 + x 1 * y 0) • ![v₀, v₁] +
        (x 1 * y 1) • ![w₀, w₁] := by
    rw [bilin_fin2_expand dot x y, hu, hv, hv', hw]; ext i; fin_cases i <;> simp <;> ring
  have leib (x y z : Fin 2 → k) (i : Fin 2) :
      2 * (dot z (c₀.circ x y) i) = c₀.circ (dot z x) y i + c₀.circ x (dot z y) i := by
    simpa [Pi.smul_apply] using congrFun (h.two_smul_dot_circ x y z) i
  have mcomm (x y z : Fin 2 → k) (i : Fin 2) :
      c₀.circ (dot x y) z i = c₀.circ (dot x z) y i :=
    congrFun (h.mul_circ_comm x y z) i
  cases c₀ with
  | T2 _ _ =>
    have hv1 : v₁ = 0 := (by
      simpa [Dim2CanonicalTNP.circ, dot_val] using leib ![1, 0] ![0, 1] ![0, 1] 0 : 0 = v₁).symm
    have hu1 : u₁ = 0 := (by
      simpa [Dim2CanonicalTNP.circ, dot_val] using leib ![1, 0] ![0, 1] ![1, 0] 0 : 0 = u₁).symm
    have hu0 : u₀ = 0 := (by
      simpa [Dim2CanonicalTNP.circ, dot_val, hv1]
        using leib ![0, 1] ![0, 1] ![1, 0] 0 : (2 : k) = 0 ∨ u₀ = 0).resolve_left h2
    have hw1 : w₁ = v₀ := by
      suffices 2 * (w₁ - v₀) = 0 from sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2)
      have hl := leib ![0, 1] ![0, 1] ![0, 1] 0
      simp [Dim2CanonicalTNP.circ, dot_val] at hl; linear_combination -hl
    refine ⟨.T2 v₀ w₀, bilin_fin2_ext ?_ ?_ ?_ ?_, rfl⟩ <;>
      (ext i; fin_cases i <;> simp [Dim2CanonicalTNP.dot, hu, hv, hv', hw, hu0, hu1, hv1, hw1])
  | T3 =>
    have hu1 : u₁ = 0 := by
      simpa [Dim2CanonicalTNP.circ, dot_val] using leib ![1, 0] ![1, 0] ![1, 0] 0
    have hv1 : v₁ = 0 := by
      simpa [Dim2CanonicalTNP.circ, dot_val] using leib ![1, 0] ![1, 0] ![0, 1] 0
    have hw1 : w₁ = 0 := by
      simpa [Dim2CanonicalTNP.circ, dot_val] using mcomm ![0, 1] ![0, 1] ![1, 0] 0
    have hv0 : v₀ = 0 := by
      have hl := leib ![0, 1] ![1, 0] ![0, 1] 0
      simp [Dim2CanonicalTNP.circ, dot_val, hv1, hw1] at hl; linear_combination hl
    have hu0 : u₀ = 0 := by
      have hl := leib ![0, 1] ![1, 0] ![1, 0] 0
      simp [Dim2CanonicalTNP.circ, dot_val, hu1, hv1] at hl; linear_combination hl
    have hw0 : w₀ = 0 := by
      simpa [Dim2CanonicalTNP.circ, dot_val] using leib ![0, 1] ![0, 1] ![0, 1] 0
    refine ⟨.T3, bilin_fin2_ext ?_ ?_ ?_ ?_, rfl⟩ <;>
      (ext i; fin_cases i <;>
        simp [Dim2CanonicalTNP.dot, hu, hv, hv', hw, hu0, hu1, hv0, hv1, hw0, hw1])
  | N1 _ _ =>
    have hv0 : v₀ = 0 := (by
      simpa [Dim2CanonicalTNP.circ, dot_val] using leib ![1, 0] ![0, 1] ![1, 0] 0 : 0 = v₀).symm
    have hu1 : u₁ = 0 := (by
      simpa [Dim2CanonicalTNP.circ, dot_val] using leib ![1, 0] ![0, 1] ![1, 0] 1 : 0 = u₁).symm
    have hw0 : w₀ = 0 := (by
      simpa [Dim2CanonicalTNP.circ, dot_val] using leib ![1, 0] ![0, 1] ![0, 1] 0 : 0 = w₀).symm
    have hv1 : v₁ = 0 := (by
      simpa [Dim2CanonicalTNP.circ, dot_val] using leib ![1, 0] ![0, 1] ![0, 1] 1 : 0 = v₁).symm
    refine ⟨.N1 w₁ u₀, bilin_fin2_ext ?_ ?_ ?_ ?_, rfl⟩ <;>
      (ext i; fin_cases i <;> simp [Dim2CanonicalTNP.dot, hu, hv, hv', hw, hu1, hv0, hv1, hw0])
  | N2 _ _ =>
    have hu1 : u₁ = 0 := (by
      simpa [Dim2CanonicalTNP.circ, dot_val] using leib ![1, 0] ![0, 1] ![1, 0] 1 : 0 = u₁).symm
    have hv1 : v₁ = 0 := (by
      simpa [Dim2CanonicalTNP.circ, dot_val] using leib ![1, 0] ![0, 1] ![0, 1] 1 : 0 = v₁).symm
    have hv0 : v₀ = 0 := (by
      simpa [Dim2CanonicalTNP.circ, dot_val, hv1]
        using leib ![0, 1] ![0, 1] ![1, 0] 0 : (2 : k) = 0 ∨ v₀ = 0).resolve_left h2
    have hw0 : w₀ = 0 := (by
      simpa [Dim2CanonicalTNP.circ, dot_val]
        using leib ![0, 1] ![0, 1] ![0, 1] 0 : (2 : k) = 0 ∨ w₀ = 0).resolve_left h2
    refine ⟨.N2 w₁ u₀, bilin_fin2_ext ?_ ?_ ?_ ?_, rfl⟩ <;>
      (ext i; fin_cases i <;> simp [Dim2CanonicalTNP.dot, hu, hv, hv', hw, hu1, hv0, hv1, hw0])
  | N3 _ _ =>
    have hu1 : u₁ = 0 := by
      suffices 2 * u₁ = 0 from (mul_eq_zero.mp this).resolve_left h2
      have hl := leib ![1, 0] ![1, 0] ![1, 0] 0
      simp [Dim2CanonicalTNP.circ, dot_val] at hl; linear_combination -hl
    have hv1 : v₁ = 0 := by
      suffices 2 * v₁ = 0 from (mul_eq_zero.mp this).resolve_left h2
      have hl := leib ![1, 0] ![1, 0] ![0, 1] 0
      simp [Dim2CanonicalTNP.circ, dot_val] at hl; linear_combination -hl
    have hu0 : u₀ = 0 := by
      have hl := leib ![1, 0] ![0, 1] ![1, 0] 0
      simp [Dim2CanonicalTNP.circ, dot_val, hu1, hv1] at hl; linear_combination hl
    have hw1 : w₁ = v₀ := by
      have hl := leib ![1, 0] ![0, 1] ![0, 1] 0
      simp [Dim2CanonicalTNP.circ, dot_val, hv1] at hl; linear_combination -hl
    refine ⟨.N3 w₀ v₀, bilin_fin2_ext ?_ ?_ ?_ ?_, rfl⟩ <;>
      (ext i; fin_cases i <;> simp [Dim2CanonicalTNP.dot, hu, hv, hv', hw, hu0, hu1, hv1, hw1])
  | N4 =>
    have hu1 : u₁ = 0 := (by
      simpa [Dim2CanonicalTNP.circ, dot_val] using leib ![1, 0] ![1, 0] ![1, 0] 0 : 0 = u₁).symm
    have hv1 : v₁ = 0 := (by
      simpa [Dim2CanonicalTNP.circ, dot_val] using leib ![1, 0] ![1, 0] ![0, 1] 0 : 0 = v₁).symm
    have hu0 : u₀ = 0 := by
      have hl := leib ![1, 0] ![0, 1] ![1, 0] 0
      simp [Dim2CanonicalTNP.circ, dot_val, hu1, hv1] at hl; linear_combination hl
    have hv0 : v₀ = 0 := (by
      simpa [Dim2CanonicalTNP.circ, dot_val] using mcomm ![0, 1] ![0, 1] ![1, 0] 0 : 0 = v₀).symm
    have hw1 : w₁ = 0 := (by
      simpa [Dim2CanonicalTNP.circ, dot_val, hv0, hv1]
        using leib ![1, 0] ![0, 1] ![0, 1] 0 : 0 = w₁).symm
    have hw0 : w₀ = 0 := by
      have hl := leib ![0, 1] ![0, 1] ![0, 1] 0
      simp [Dim2CanonicalTNP.circ, dot_val, hw1] at hl; linear_combination hl
    refine ⟨.N4, bilin_fin2_ext ?_ ?_ ?_ ?_, rfl⟩ <;>
      (ext i; fin_cases i <;>
        simp [Dim2CanonicalTNP.dot, hu, hv, hv', hw, hu0, hu1, hv0, hv1, hw0, hw1])
  | N5 =>
    have hu1 : u₁ = 0 := (by
      simpa [Dim2CanonicalTNP.circ, dot_val] using leib ![1, 0] ![1, 0] ![1, 0] 0 : 0 = u₁).symm
    have hv1 : v₁ = 0 := (by
      simpa [Dim2CanonicalTNP.circ, dot_val] using leib ![1, 0] ![1, 0] ![0, 1] 0 : 0 = v₁).symm
    have hu0 : u₀ = 0 := by
      have hl := leib ![1, 0] ![0, 1] ![1, 0] 0
      simp [Dim2CanonicalTNP.circ, dot_val, hu1, hv1] at hl; linear_combination hl
    have hv0 : v₀ = 0 := (by
      simpa [Dim2CanonicalTNP.circ, dot_val, hv1]
        using mcomm ![0, 1] ![0, 1] ![1, 0] 0 : 0 = v₀).symm
    have hw1 : w₁ = 0 := (by
      simpa [Dim2CanonicalTNP.circ, dot_val, hv0, hv1]
        using leib ![1, 0] ![0, 1] ![0, 1] 0 : 0 = w₁).symm
    have hw0 : w₀ = 0 := by
      have hl := leib ![0, 1] ![0, 1] ![0, 1] 0
      simp [Dim2CanonicalTNP.circ, dot_val, hv0, hv1, hw1] at hl; linear_combination hl
    refine ⟨.N5, bilin_fin2_ext ?_ ?_ ?_ ?_, rfl⟩ <;>
      (ext i; fin_cases i <;>
        simp [Dim2CanonicalTNP.dot, hu, hv, hv', hw, hu0, hu1, hv0, hv1, hw0, hw1])
  | N6 l hl0 hl1 =>
    have hl1' : 1 - l ≠ 0 := sub_ne_zero.mpr hl1.symm
    have hu1 : u₁ = 0 := by
      simpa [Dim2CanonicalTNP.circ, dot_val] using mcomm ![1, 0] ![1, 0] ![0, 1] 1
    have hv1 : v₁ = 0 := by
      suffices (1 - l) * v₁ = 0 from (mul_eq_zero.mp this).resolve_left hl1'
      have hm := mcomm ![1, 0] ![1, 0] ![0, 1] 0; have hl := leib ![1, 0] ![0, 1] ![1, 0] 0
      simp [Dim2CanonicalTNP.circ, dot_val, hu1] at hm hl; linear_combination hm - hl
    have hu0 : u₀ = 0 := by
      simpa [Dim2CanonicalTNP.circ, dot_val, hv1] using mcomm ![1, 0] ![1, 0] ![0, 1] 0
    have hw1 : w₁ = 0 := by
      suffices (1 - l) * w₁ = 0 from (mul_eq_zero.mp this).resolve_left hl1'
      have hm := mcomm ![0, 1] ![0, 1] ![1, 0] 0; have hl := leib ![1, 0] ![0, 1] ![0, 1] 0
      simp [Dim2CanonicalTNP.circ, dot_val, hv1] at hm hl; linear_combination -hm - hl
    have hv0 : v₀ = 0 := (by
      simpa [Dim2CanonicalTNP.circ, dot_val, hv1, hw1]
        using mcomm ![0, 1] ![0, 1] ![1, 0] 0 : 0 = v₀).symm
    have hw0 : w₀ = 0 := by
      suffices (1 - l) * w₀ = 0 from (mul_eq_zero.mp this).resolve_left hl1'
      have hl := leib ![0, 1] ![0, 1] ![0, 1] 0
      simp [Dim2CanonicalTNP.circ, dot_val, hw1] at hl; linear_combination hl
    refine ⟨.N6 l hl0 hl1, bilin_fin2_ext ?_ ?_ ?_ ?_, rfl⟩ <;>
      (ext i; fin_cases i <;>
        simp [Dim2CanonicalTNP.dot, hu, hv, hv', hw, hu0, hu1, hv0, hv1, hw0, hw1])

private lemma reduce_novikov_fin2 {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    {dot circ : (Fin 2 → k) →ₗ[k] (Fin 2 → k) →ₗ[k] (Fin 2 → k)}
    (h : IsTransposedNovikovPoisson dot circ) (hcirc : circ ≠ 0)
    (a b : k) (ha : circ ![1, 0] ![1, 0] = ![a, 0]) (hb : circ ![1, 0] ![0, 1] = ![b, 0]) :
    ∃ (c₀ : Dim2CanonicalTNP k) (dot' : (Fin 2 → k) →ₗ[k] (Fin 2 → k) →ₗ[k] (Fin 2 → k)),
      IsTransposedNovikovPoisson dot' c₀.circ ∧
        Nonempty (TransposedNovikovPoissonEquiv dot circ dot' c₀.circ) := by
  set c := circ ![0, 1] ![1, 0] 0; set d := circ ![0, 1] ![1, 0] 1
  set p := circ ![0, 1] ![0, 1] 0; set q := circ ![0, 1] ![0, 1] 1
  have hcd : circ ![0, 1] ![1, 0] = ![c, d] := vec2_eq _
  have hpq : circ ![0, 1] ![0, 1] = ![p, q] := vec2_eq _
  have circ_val (x y : Fin 2 → k) :
      circ x y = (x 0 * y 0) • ![a, 0] + (x 0 * y 1) • ![b, 0] +
        (x 1 * y 0) • ![c, d] + (x 1 * y 1) • ![p, q] := by
    rw [bilin_fin2_expand circ x y, ha, hb, hcd, hpq]
  have eq1 : b * c + d * p = a * p + c * q := by
    have := congrFun (h.leftNovikov.mul_right_comm ![0, 1] ![1, 0] ![0, 1]) 0
    rw [hcd, hpq, circ_val ![c, d] ![0, 1], circ_val ![p, q] ![1, 0]] at this
    simp at this; linear_combination this
  have eq2 : d * (d - a) = 0 := by
    have := congrFun (h.leftNovikov.left_symm ![1, 0] ![0, 1] ![1, 0]) 1
    rw [hb, hcd, ha, circ_val ![b, 0] ![1, 0], circ_val ![1, 0] ![c, d],
      circ_val ![c, d] ![1, 0], circ_val ![0, 1] ![a, 0]] at this
    simp at this; linear_combination -this
  have eq3 : (a + d) * c = b * (a - d) := by
    have := congrFun (h.leftNovikov.left_symm ![1, 0] ![0, 1] ![1, 0]) 0
    rw [hb, hcd, ha, circ_val ![b, 0] ![1, 0], circ_val ![1, 0] ![c, d],
      circ_val ![c, d] ![1, 0], circ_val ![0, 1] ![a, 0]] at this
    simp at this; linear_combination -this
  have eq4 : d * (q - b) = 0 := by
    have := congrFun (h.leftNovikov.left_symm ![1, 0] ![0, 1] ![0, 1]) 1
    rw [hb, hpq, hcd, circ_val ![b, 0] ![0, 1], circ_val ![1, 0] ![p, q],
      circ_val ![c, d] ![0, 1], circ_val ![0, 1] ![b, 0]] at this
    simp at this; linear_combination -this
  have eq5 : (a + d) * p = b * (b - q) := by
    have := congrFun (h.leftNovikov.left_symm ![1, 0] ![0, 1] ![0, 1]) 0
    rw [hb, hpq, hcd, circ_val ![b, 0] ![0, 1], circ_val ![1, 0] ![p, q],
      circ_val ![c, d] ![0, 1], circ_val ![0, 1] ![b, 0]] at this
    simp at this; linear_combination -this
  by_cases hd : d ≠ 0
  · have had : a = d := (sub_eq_zero.mp ((mul_eq_zero.mp eq2).resolve_left hd)).symm
    have hqb : q = b := sub_eq_zero.mp ((mul_eq_zero.mp eq4).resolve_left hd)
    have hc0 : c = 0 := by
      have h2dc : 2 * (d * c) = 0 := by rw [had] at eq3; linear_combination eq3
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h2dc).resolve_left h2)).resolve_left hd
    have hp0 : p = 0 := by
      have h2dp : 2 * (d * p) = 0 := by rw [had, hqb] at eq5; linear_combination eq5
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h2dp).resolve_left h2)).resolve_left hd
    have ha0 : a ≠ 0 := had ▸ hd
    refine ⟨.N4, exists_pullback_fin2 h ![-b * a⁻¹, 1] ![a⁻¹, 0] (by simp [ha0]) ?_ ?_ ?_ ?_⟩ <;>
      (ext i; fin_cases i <;>
        simp [Dim2CanonicalTNP.circ, circ_val, had, hqb, hc0, hp0] <;> field_simp [hd] <;> ring)
  · push Not at hd
    rw [hd, zero_mul, add_zero] at eq1
    rw [hd, add_zero, sub_zero] at eq3
    rw [hd, add_zero] at eq5
    by_cases ha0 : a ≠ 0
    · have hcb : c = b := mul_left_cancel₀ ha0 (by linear_combination eq3)
      have hp_eq : p = a⁻¹ * (b * (b - q)) := by field_simp [ha0]; linear_combination eq5
      by_cases hq0 : q = 0
      · refine ⟨.N2 0 0, exists_pullback_fin2 h ![-b * a⁻¹, 1] ![a⁻¹, 0]
          (by simp [ha0]) ?_ ?_ ?_ ?_⟩ <;> ext i <;> fin_cases i <;>
          simp [Dim2CanonicalTNP.circ, circ_val, hd, hcb, hp_eq, hq0] <;>
          field_simp [ha0] <;> ring
      · refine ⟨.N1 0 0, exists_pullback_fin2 h ![a⁻¹, 0] ![-b * a⁻¹ * q⁻¹, q⁻¹]
          (by simp [ha0, hq0]) ?_ ?_ ?_ ?_⟩ <;> ext i <;> fin_cases i <;>
          simp [Dim2CanonicalTNP.circ, circ_val, hd, hcb, hp_eq] <;>
          field_simp [ha0, hq0] <;> ring
    · push Not at ha0
      rw [ha0, zero_mul, zero_add] at eq1
      rw [ha0, zero_mul] at eq5
      by_cases hb0 : b = 0
      · rw [hb0, zero_mul] at eq1
        by_cases hq0 : q = 0
        · by_cases hc0 : c = 0
          · have hp0 : p ≠ 0 := fun hp0 ↦ hcirc (by
              ext x y i; fin_cases i <;> simp [circ_val, ha0, hb0, hc0, hd, hp0, hq0])
            refine ⟨.T2 0 0, exists_pullback_fin2 h ![p, 0] ![0, 1] (by simp [hp0])
              ?_ ?_ ?_ ?_⟩ <;> ext i <;> fin_cases i <;>
              simp [Dim2CanonicalTNP.circ, circ_val, ha0, hb0, hc0, hd, hq0]
          · refine ⟨.T3, exists_pullback_fin2 h ![1, 0] ![c⁻¹ ^ 2 * p, -c⁻¹]
              (by simp [hc0]) ?_ ?_ ?_ ?_⟩ <;> ext i <;> fin_cases i <;>
              simp [Dim2CanonicalTNP.circ, circ_val, ha0, hb0, hd, hq0] <;> field_simp [hc0]; ring
        · have hc0 : c = 0 := (mul_eq_zero.mp eq1.symm).resolve_right hq0
          refine ⟨.N2 0 0, exists_pullback_fin2 h ![1, 0] ![p * q⁻¹ ^ 2, q⁻¹]
            (by simp [hq0]) ?_ ?_ ?_ ?_⟩ <;> ext i <;> fin_cases i <;>
            simp [Dim2CanonicalTNP.circ, circ_val, ha0, hb0, hc0, hd] <;> field_simp [hq0]
      · have hqb : q = b := (sub_eq_zero.mp ((mul_eq_zero.mp eq5.symm).resolve_left hb0)).symm
        set l := c * b⁻¹
        have hcl : c = l * b := by simp [l, mul_assoc, inv_mul_cancel₀ hb0]
        by_cases hl0 : l = 0
        · have hc0 : c = 0 := by simp [hcl, hl0]
          by_cases hp0 : p = 0
          · refine ⟨.N4, exists_pullback_fin2 h ![1, 0] ![0, b⁻¹] (by simp [hb0])
              ?_ ?_ ?_ ?_⟩ <;> ext i <;> fin_cases i <;>
              simp [Dim2CanonicalTNP.circ, circ_val, ha0, hc0, hd, hp0, hqb] <;> field_simp [hb0]
          · refine ⟨.N5, exists_pullback_fin2 h ![p * b⁻¹ ^ 2, 0] ![0, b⁻¹]
              (by simp [hp0, hb0]) ?_ ?_ ?_ ?_⟩ <;> ext i <;> fin_cases i <;>
              simp [Dim2CanonicalTNP.circ, circ_val, ha0, hc0, hd, hqb] <;> field_simp [hb0]
        · by_cases hl1 : l = 1
          · have hcb : c = b := by simp [hcl, hl1]
            refine ⟨.N3 0 0, exists_pullback_fin2 h ![1, 0] ![-p * b⁻¹ ^ 2, b⁻¹]
              (by simp [hb0]) ?_ ?_ ?_ ?_⟩ <;> ext i <;> fin_cases i <;>
              simp [Dim2CanonicalTNP.circ, circ_val, ha0, hcb, hd, hqb] <;> field_simp [hb0]; ring
          · refine ⟨.N6 l hl0 hl1, exists_pullback_fin2 h ![1, 0] ![-p * b⁻¹ ^ 2 * l⁻¹, b⁻¹]
              (by simp [hb0]) ?_ ?_ ?_ ?_⟩ <;> ext i <;> fin_cases i <;>
              simp [Dim2CanonicalTNP.circ, circ_val, ha0, hcl, hd, hqb] <;>
              field_simp [hb0, hl0]; ring

/-- Complete two-dimensional classification over any algebraically closed field `k` of
characteristic not `2`: every two-dimensional transposed Novikov-Poisson algebra `(A, dot, circ)`
with `circ ≠ 0` is isomorphic to one of the canonical models `(T2)`–`(T3)` or `(N1)`–`(N6)`. -/
theorem Dim2CanonicalTNP.exists_equiv_of_isAlgClosed {k A : Type*} [Field k] [IsAlgClosed k]
    [AddCommGroup A] [Module k A] (h2 : (2 : k) ≠ 0) (hdim : Module.finrank k A = 2)
    {dot circ : A →ₗ[k] A →ₗ[k] A} (h : IsTransposedNovikovPoisson dot circ) (hcirc : circ ≠ 0) :
    ∃ c : Dim2CanonicalTNP k, Nonempty (TransposedNovikovPoissonEquiv dot circ c.dot c.circ) := by
  have : FiniteDimensional k A := FiniteDimensional.of_finrank_pos (by omega)
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨χ, v₁, hv₁, heig⟩ :=
    TauCeti.exists_jointEigenvector_of_pairwise_commute_of_isAlgClosed
      (fun y : A ↦ circ.flip y) (fun y z _ ↦ LinearMap.ext fun x ↦ by
        simpa [mul_apply_eq_comp] using (h.leftNovikov.mul_right_comm x y z).symm)
  have hv₁_eig (y : A) : circ v₁ y = χ y • v₁ := Module.End.mem_eigenspace_iff.mp (heig y)
  have hex_v₂ : ∃ v₂ : A, ∀ s : k, s • v₁ ≠ v₂ := by
    by_contra! hspan; have := finrank_le_one v₁ hspan; omega
  obtain ⟨v₂, hv₂⟩ := hex_v₂
  have hli : LinearIndependent k ![v₁, v₂] := (LinearIndependent.pair_iff' hv₁).mpr hv₂
  have hcard : Fintype.card (Fin 2) = Module.finrank k A := by simp [hdim]
  let b : Module.Basis (Fin 2) k A := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hb0 : b 0 = v₁ := by simp [b]
  have hb1 : b 1 = v₂ := by simp [b]
  have he0 : b.equivFun.symm ![1, 0] = v₁ :=
    b.equivFun.injective (by ext i; fin_cases i <;> simp [← hb0])
  have he1 : b.equivFun.symm ![0, 1] = v₂ :=
    b.equivFun.injective (by ext i; fin_cases i <;> simp [← hb1])
  have hb_v₁ : b.equivFun v₁ = ![1, 0] := by rw [← he0, b.equivFun.apply_symm_apply]
  let dot₀ := pullBilin b.equivFun dot
  let circ₀ := pullBilin b.equivFun circ
  have htnp₀ : IsTransposedNovikovPoisson dot₀ circ₀ :=
    isTransposedNovikovPoisson_pullBilin b.equivFun h
  have hcirc₀ : circ₀ ≠ 0 := fun h0 ↦ hcirc <| by
    ext x y
    exact b.equivFun.injective (by
      simpa [circ₀] using
        LinearMap.congr_fun (LinearMap.congr_fun h0 (b.equivFun x)) (b.equivFun y))
  have ha : circ₀ ![1, 0] ![1, 0] = ![χ v₁, 0] := by simp [circ₀, he0, hv₁_eig v₁, hb_v₁]
  have hb : circ₀ ![1, 0] ![0, 1] = ![χ v₂, 0] := by simp [circ₀, he0, he1, hv₁_eig v₂, hb_v₁]
  obtain ⟨c₀, dot', htnp', ⟨e'⟩⟩ := reduce_novikov_fin2 h2 htnp₀ hcirc₀ (χ v₁) (χ v₂) ha hb
  obtain ⟨c, rfl, hcc⟩ := solve_compatible_dot h2 c₀ htnp'
  exact ⟨c, ⟨(pullTNP b.equivFun dot circ).trans (hcc ▸ e')⟩⟩

/-- Complete classification of two-dimensional transposed Novikov-Poisson algebras over `ℂ` with
nonzero Novikov multiplication: every such algebra is isomorphic to one of `(T2)`–`(T3)` or
`(N1)`–`(N6)`. -/
theorem Dim2CanonicalTNP.exists_equiv_complex {A : Type*} [AddCommGroup A] [Module ℂ A]
    (hdim : Module.finrank ℂ A = 2) {dot circ : A →ₗ[ℂ] A →ₗ[ℂ] A}
    (h : IsTransposedNovikovPoisson dot circ) (hcirc : circ ≠ 0) :
    ∃ c : Dim2CanonicalTNP ℂ, Nonempty (TransposedNovikovPoissonEquiv dot circ c.dot c.circ) :=
  Dim2CanonicalTNP.exists_equiv_of_isAlgClosed two_ne_zero hdim h hcirc

end Classification

/-! ### 4. Nontrivial transposed Poisson structures on the Laurent affinization `L(N₃)` -/

section AffinizationN3

variable {R : Type*} [CommRing R]

private lemma laurent_eq_zero_of_tmul₂ {M N P : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P]
    (f : (M ⊗[R] N) → (M ⊗[R] N) → P)
    (ha₁ : ∀ x x' y, f (x + x') y = f x y + f x' y)
    (ha₂ : ∀ x y y', f x (y + y') = f x y + f x y')
    (htmul : ∀ a₁ a₂ b₁ b₂, f (a₁ ⊗ₜ[R] a₂) (b₁ ⊗ₜ[R] b₂) = 0)
    (x y : M ⊗[R] N) : f x y = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul a₁ a₂ =>
    induction y using TensorProduct.inductionOn with
    | tmul b₁ b₂ => exact htmul a₁ a₂ b₁ b₂
    | add y y' hy hy' => rw [ha₂, hy, hy', add_zero]
  | add x x' hx hx' => rw [ha₁, hx, hx', add_zero]

private lemma laurent_eq_zero_of_tmul₃ {M N P : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P]
    (f : (M ⊗[R] N) → (M ⊗[R] N) → (M ⊗[R] N) → P)
    (ha₁ : ∀ x x' y z, f (x + x') y z = f x y z + f x' y z)
    (ha₂ : ∀ x y y' z, f x (y + y') z = f x y z + f x y' z)
    (ha₃ : ∀ x y z z', f x y (z + z') = f x y z + f x y z')
    (htmul : ∀ a₁ a₂ b₁ b₂ c₁ c₂,
      f (a₁ ⊗ₜ[R] a₂) (b₁ ⊗ₜ[R] b₂) (c₁ ⊗ₜ[R] c₂) = 0)
    (x y z : M ⊗[R] N) : f x y z = 0 := by
  refine laurent_eq_zero_of_tmul₂ (R := R) (fun x y ↦ f x y z)
    (fun x x' y ↦ ha₁ x x' y z) (fun x y y' ↦ ha₂ x y y' z)
    (fun a₁ a₂ b₁ b₂ ↦ ?_) x y
  induction z using TensorProduct.inductionOn with
  | tmul c₁ c₂ => exact htmul a₁ a₂ b₁ b₂ c₁ c₂
  | add z z' hz hz' => rw [ha₃, hz, hz', add_zero]

/-- The Laurent affinization `L(N₃)` equipped with `laurentDot (dim2N3Dot m n)` and
`laurentNovikovBracket dim2N3Circ` forms a transposed Poisson algebra for all `m, n : R`. -/
theorem isTransposedPoissonPair_laurent_dim2N3 (m n : R) :
    IsTransposedPoissonPair (laurentDot (dim2N3Dot m n))
      (laurentNovikovBracket (dim2N3Circ (R := R))) := by
  have htnp := (Dim2CanonicalTNP.N3 m n).isTransposedNovikovPoisson
  simp only [Dim2CanonicalTNP.dot, Dim2CanonicalTNP.circ] at htnp
  have hN3_comm (x y : Fin 2 → R) : dim2N3Circ x y = dim2N3Circ y x := by
    ext i; fin_cases i <;> simp <;> ring
  have hN3_assoc (x y z : Fin 2 → R) :
      dim2N3Circ (dim2N3Circ x y) z = dim2N3Circ x (dim2N3Circ y z) := by
    ext i; fin_cases i <;> simp <;> ring
  have hbr (u v : Fin 2 → R) (q₁ q₂ : R[T;T⁻¹]) :
      laurentNovikovBracket (dim2N3Circ (R := R)) (u ⊗ₜ[R] q₁) (v ⊗ₜ[R] q₂) =
        dim2N3Circ u v ⊗ₜ[R]
          (LaurentPolynomial.derivative q₁ * q₂ - LaurentPolynomial.derivative q₂ * q₁) := by
    rw [laurentNovikovBracket_def, tensorLieBracket_tmul, laurentRightDiffMul_apply,
      laurentRightDiffMul_apply, hN3_comm v u, ← TensorProduct.tmul_sub]
  rw [isTransposedPoissonPair_iff, isCommAssocBilin_iff, LinearMap.isLieBracket_iff]
  refine ⟨⟨fun x y z ↦ sub_eq_zero.mp ?_, fun x y ↦ sub_eq_zero.mp ?_⟩,
    ⟨fun u ↦ ?_, fun x y z ↦ ?_⟩, fun x y z ↦ sub_eq_zero.mp ?_⟩
  · refine laurent_eq_zero_of_tmul₃ (R := R)
      (fun x y z ↦ laurentDot (dim2N3Dot m n) (laurentDot (dim2N3Dot m n) x y) z -
        laurentDot (dim2N3Dot m n) x (laurentDot (dim2N3Dot m n) y z))
      (fun _ _ _ _ ↦ by simp; abel) (fun _ _ _ _ ↦ by simp; abel) (fun _ _ _ _ ↦ by simp; abel)
      (fun a₁ f b₁ g c₁ p ↦ by
        simp only [laurentDot_tmul, htnp.commAssoc.assoc, mul_assoc, sub_self]) x y z
  · refine laurent_eq_zero_of_tmul₂ (R := R)
      (fun x y ↦ laurentDot (dim2N3Dot m n) x y - laurentDot (dim2N3Dot m n) y x)
      (fun _ _ _ ↦ by simp; abel) (fun _ _ _ ↦ by simp; abel)
      (fun a₁ f b₁ g ↦ by
        simp only [laurentDot_tmul, htnp.commAssoc.comm a₁ b₁, mul_comm f g, sub_self]) x y
  · have hskew := laurent_eq_zero_of_tmul₂ (R := R)
      (fun v w ↦ laurentNovikovBracket (dim2N3Circ (R := R)) v w +
        laurentNovikovBracket (dim2N3Circ (R := R)) w v)
      (fun _ _ _ ↦ by simp; abel) (fun _ _ _ ↦ by simp; abel)
      (fun a₁ _ b₁ _ ↦ by simp [laurentNovikovBracket_def, hN3_comm a₁ b₁])
    induction u using TensorProduct.inductionOn with
    | tmul a f => simp [laurentNovikovBracket_def]
    | add u₁ u₂ hu₁ hu₂ =>
      simp only [map_add, LinearMap.add_apply]
      calc _ = laurentNovikovBracket (dim2N3Circ (R := R)) u₁ u₁ +
            laurentNovikovBracket (dim2N3Circ (R := R)) u₂ u₂ +
            (laurentNovikovBracket (dim2N3Circ (R := R)) u₁ u₂ +
              laurentNovikovBracket (dim2N3Circ (R := R)) u₂ u₁) := by abel
        _ = 0 := by rw [hu₁, hu₂, hskew u₁ u₂]; abel
  · refine laurent_eq_zero_of_tmul₃ (R := R)
      (fun x y z ↦
        laurentNovikovBracket (dim2N3Circ (R := R)) x
          (laurentNovikovBracket (dim2N3Circ (R := R)) y z) +
        laurentNovikovBracket (dim2N3Circ (R := R)) y
          (laurentNovikovBracket (dim2N3Circ (R := R)) z x) +
        laurentNovikovBracket (dim2N3Circ (R := R)) z
          (laurentNovikovBracket (dim2N3Circ (R := R)) x y))
      (fun _ _ _ _ ↦ by simp; abel) (fun _ _ _ _ ↦ by simp; abel) (fun _ _ _ _ ↦ by simp; abel)
      (fun a f b g c p ↦ ?_) x y z
    rw [hbr b c g p, hbr a _ f _, hbr c a p f, hbr b _ g _, hbr a b f g, hbr c _ p _,
      ← hN3_assoc b c a, hN3_comm (dim2N3Circ b c) a, hN3_comm c (dim2N3Circ a b),
      hN3_assoc a b c, ← TensorProduct.tmul_add, ← TensorProduct.tmul_add]
    refine Eq.trans (congrArg (dim2N3Circ a (dim2N3Circ b c) ⊗ₜ[R] ·) ?_)
      (by rw [TensorProduct.tmul_zero])
    simp only [map_sub, LaurentPolynomial.derivative_mul]; ring
  · refine laurent_eq_zero_of_tmul₃ (R := R)
      (fun x y z ↦
        (2 : ℕ) • laurentDot (dim2N3Dot m n) z (laurentNovikovBracket (dim2N3Circ (R := R)) x y) -
          (laurentNovikovBracket (dim2N3Circ (R := R)) (laurentDot (dim2N3Dot m n) z x) y +
            laurentNovikovBracket (dim2N3Circ (R := R)) x (laurentDot (dim2N3Dot m n) z y)))
      (fun _ _ _ _ ↦ by simp; abel) (fun _ _ _ _ ↦ by simp; abel) (fun _ _ _ _ ↦ by simp; abel)
      (fun a f b g c p ↦ ?_) x y z
    rw [hbr a b f g, laurentDot_tmul, laurentDot_tmul, laurentDot_tmul,
      hbr _ b _ g, hbr a _ f _, ← Nat.cast_smul_eq_nsmul R, TensorProduct.smul_tmul',
      Nat.cast_smul_eq_nsmul, htnp.two_nsmul_dot_circ a b c, hN3_comm a (dim2N3Dot m n c b),
      ← htnp.mul_circ_comm c a b, TensorProduct.add_tmul, ← TensorProduct.tmul_add,
      ← TensorProduct.tmul_add, ← TensorProduct.tmul_sub]
    refine Eq.trans (congrArg (_ ⊗ₜ[R] ·) ?_) (by rw [TensorProduct.tmul_zero])
    simp only [LaurentPolynomial.derivative_mul]; ring

/-- Whenever `m ≠ 0 ∨ n ≠ 0` over a nontrivial ring `R`, both operations of the transposed Poisson
structure `(laurentDot (dim2N3Dot m n), laurentNovikovBracket dim2N3Circ)` on `L(N₃)` are
nonzero. -/
theorem nontrivial_laurent_dim2N3 [Nontrivial R] {m n : R} (hmn : m ≠ 0 ∨ n ≠ 0) :
    laurentDot (dim2N3Dot m n) ≠ 0 ∧ laurentNovikovBracket (dim2N3Circ (R := R)) ≠ 0 := by
  let coeff0 : R[T;T⁻¹] →ₗ[R] R :=
    { toFun := fun f ↦ f.coeff 0, map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
  let proj : ((Fin 2 → R) ⊗[R] R[T;T⁻¹]) →ₗ[R] (Fin 2 → R) :=
    (TensorProduct.rid R (Fin 2 → R)).toLinearMap ∘ₗ TensorProduct.map LinearMap.id coeff0
  have hproj (v : Fin 2 → R) : proj (v ⊗ₜ[R] (1 : R[T;T⁻¹])) = v := by
    have hc0 : coeff0 1 = 1 := by change (1 : R[T;T⁻¹]).coeff 0 = 1; simp
    simp [proj, hc0]
  refine ⟨fun hdot ↦ ?_, fun hbr ↦ ?_⟩
  · have hval := congrArg proj (LinearMap.congr_fun
      (LinearMap.congr_fun hdot (![0, 1] ⊗ₜ[R] (T 0 : R[T;T⁻¹])))
      (![0, 1] ⊗ₜ[R] (T 0 : R[T;T⁻¹])))
    rw [laurentDot_tmul_T, add_zero, LaurentPolynomial.T_zero, hproj] at hval
    simp only [LinearMap.zero_apply, map_zero] at hval
    rcases hmn with hm | hn
    · exact hm (by simpa using congrFun hval 0)
    · exact hn (by simpa using congrFun hval 1)
  · have hval := congrArg proj (LinearMap.congr_fun
      (LinearMap.congr_fun hbr (![0, 1] ⊗ₜ[R] (T 1 : R[T;T⁻¹])))
      (![0, 1] ⊗ₜ[R] (T 0 : R[T;T⁻¹])))
    rw [laurentNovikovBracket_tmul_T, one_zsmul, zero_zsmul, sub_zero, add_zero, sub_self,
      LaurentPolynomial.T_zero, hproj] at hval
    simp only [LinearMap.zero_apply, map_zero] at hval
    exact (one_ne_zero (α := R)) (by simpa using congrFun hval 1)

/-- Over `ℂ`, the Laurent affinization `L(N₃)` admits nontrivial transposed Poisson algebra
structures `(laurentDot (dim2N3Dot m n), laurentNovikovBracket dim2N3Circ)`. -/
theorem exists_nontrivial_transposedPoisson_laurent_dim2N3_complex :
    ∃ dot : ((Fin 2 → ℂ) ⊗[ℂ] ℂ[T;T⁻¹]) →ₗ[ℂ] ((Fin 2 → ℂ) ⊗[ℂ] ℂ[T;T⁻¹]) →ₗ[ℂ]
        ((Fin 2 → ℂ) ⊗[ℂ] ℂ[T;T⁻¹]),
      IsTransposedPoissonPair dot (laurentNovikovBracket (dim2N3Circ (R := ℂ))) ∧
        dot ≠ 0 ∧ laurentNovikovBracket (dim2N3Circ (R := ℂ)) ≠ 0 := by
  refine ⟨laurentDot (dim2N3Dot (1 : ℂ) 0), isTransposedPoissonPair_laurent_dim2N3 1 0, ?_⟩
  exact nontrivial_laurent_dim2N3 (Or.inl one_ne_zero)

end AffinizationN3

end Papers.arxiv_2602_12519
