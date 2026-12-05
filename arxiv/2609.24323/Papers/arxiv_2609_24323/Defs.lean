module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid A. Kurdachenko, Oleksandr O. Pypka,
   Mykola M. Semko, "Derivation Algebras of Three-Dimensional Leibniz Algebras: A Complete
   Description", arXiv:2609.24323, https://arxiv.org/abs/2609.24323. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Leibniz.Derivation
public import PaperLib.Algebra.NonAssociative.Leibniz.DerivationMatrix
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.LinearCombination

/-!
# Canonical Types and Structural Infrastructure for Three-Dimensional Left Leibniz Algebras

This module defines the sixteen refined isomorphism types `L₁` through `L₁₆(β, γ)` of
three-dimensional non-Lie left Leibniz algebras over an arbitrary field `F` (with `L₈(λ)` in
characteristic two), their basis carriers `StdLeibniz3`, explicit `2 × 2` and `3 × 3` matrix
constructors without 2D matrix literals, characteristic and quadratic irreducibility lemmas,
parameterized basis recognition for derivation Lie algebras, and Lie-ideal splitting tools.

## Main declarations

- `Leibniz3D.mat2`, `Leibniz3D.mat3`: explicit `2 × 2` and `3 × 3` matrix constructors with
  entrywise, Lie-bracket, and determinant lemmas.
- `Leibniz3D.LeibnizTable3`, `Leibniz3D.StdLeibniz3`, `Leibniz3D.stdBasis`: left Leibniz
  algebras on `Fin 3 → F` defined by structure constants, with basis-equivalence and derivation
  matrix criteria.
- `Leibniz3D.tableL1` through `Leibniz3D.tableL16`: structure-constant tables for the sixteen
  three-dimensional non-Lie types, with non-Lie witnesses over every field `F`.
- `Leibniz3D.invariant_characteristic_submodules`: invariance of the Leibniz kernel, derived
  submodule, left center, right center, and center under every derivation.
- `Leibniz3D.derivationBasisOfParam`, `Leibniz3D.toMatrixHom_eq_iff`,
  `Leibniz3D.finrank_derivation_eq_of_param`, `Leibniz3D.prodEquivOfIsCompl`,
  `Leibniz3D.isCompl_span_basisSubset`, `Leibniz3D.lieEquivOfBasis`, `Leibniz3D.lieIdealOfSpan`,
  `Leibniz3D.lieSubalgebraOfSpan`: basis, dimension, and direct/semidirect product splitting
  helpers for derivation Lie algebras.

## Source correspondence

- `derivation_algebras_3d_leibniz.tex`,
  `\label{lem:invariant}`: `Leibniz3D.invariant_characteristic_submodules`.
- `derivation_algebras_3d_leibniz.tex`,
  `\label{tab:status}`: `Leibniz3D.tableL1` through `Leibniz3D.tableL16`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_24323.Leibniz3D

open LeftLeibnizAlgebra

/-! ### Explicit `2 × 2` and `3 × 3` matrix helpers -/

section Matrices

variable {R : Type*}

/-- Construct a `2 × 2` matrix over `R` from its four entries. -/
def mat2 (a00 a01 a10 a11 : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a00
    | 0, 1 => a01
    | 1, 0 => a10
    | 1, 1 => a11

@[simp] theorem mat2_00 (a00 a01 a10 a11 : R) : mat2 a00 a01 a10 a11 0 0 = a00 := rfl
@[simp] theorem mat2_01 (a00 a01 a10 a11 : R) : mat2 a00 a01 a10 a11 0 1 = a01 := rfl
@[simp] theorem mat2_10 (a00 a01 a10 a11 : R) : mat2 a00 a01 a10 a11 1 0 = a10 := rfl
@[simp] theorem mat2_11 (a00 a01 a10 a11 : R) : mat2 a00 a01 a10 a11 1 1 = a11 := rfl

/-- Eta expansion for a `2 × 2` matrix in terms of `mat2`. -/
theorem mat2_eta (M : Matrix (Fin 2) (Fin 2) R) :
    mat2 (M 0 0) (M 0 1) (M 1 0) (M 1 1) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Construct a `3 × 3` matrix over `R` from its nine entries. -/
def mat3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a00
    | 0, 1 => a01
    | 0, 2 => a02
    | 1, 0 => a10
    | 1, 1 => a11
    | 1, 2 => a12
    | 2, 0 => a20
    | 2, 1 => a21
    | 2, 2 => a22

@[simp] theorem mat3_00 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 0 0 = a00 := rfl
@[simp] theorem mat3_01 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 0 1 = a01 := rfl
@[simp] theorem mat3_02 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 0 2 = a02 := rfl
@[simp] theorem mat3_10 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 1 0 = a10 := rfl
@[simp] theorem mat3_11 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 1 1 = a11 := rfl
@[simp] theorem mat3_12 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 1 2 = a12 := rfl
@[simp] theorem mat3_20 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 2 0 = a20 := rfl
@[simp] theorem mat3_21 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 2 1 = a21 := rfl
@[simp] theorem mat3_22 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 2 2 = a22 := rfl

/-- Eta expansion for a `3 × 3` matrix in terms of `mat3`. -/
theorem mat3_eta (M : Matrix (Fin 3) (Fin 3) R) :
    mat3 (M 0 0) (M 0 1) (M 0 2)
      (M 1 0) (M 1 1) (M 1 2)
      (M 2 0) (M 2 1) (M 2 2) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Determinant of `mat2`. -/
theorem mat2_det [CommRing R] (a00 a01 a10 a11 : R) :
    (mat2 a00 a01 a10 a11).det = a00 * a11 - a01 * a10 :=
  Matrix.det_fin_two _

/-- Determinant of `mat3`. -/
theorem mat3_det [CommRing R] (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    (mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22).det =
      a00 * a11 * a22 - a00 * a12 * a21 - a01 * a10 * a22 +
        a01 * a12 * a20 + a02 * a10 * a21 - a02 * a11 * a20 := by
  simp [Matrix.det_fin_three]

section Arithmetic

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Addition of two `mat2` matrices. -/
theorem mat2_add [Add R] (a00 a01 a10 a11 b00 b01 b10 b11 : R) :
    mat2 a00 a01 a10 a11 + mat2 b00 b01 b10 b11 =
      mat2 (a00 + b00) (a01 + b01) (a10 + b10) (a11 + b11) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Scalar multiplication of a `mat2` matrix. -/
theorem mat2_smul [SMul R R] (c a00 a01 a10 a11 : R) :
    c • mat2 a00 a01 a10 a11 = mat2 (c • a00) (c • a01) (c • a10) (c • a11) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Zero as a `mat2` matrix. -/
theorem mat2_zero [Zero R] : (0 : Matrix (Fin 2) (Fin 2) R) = mat2 0 0 0 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Multiplication of two `mat2` matrices. -/
theorem mat2_mul [CommRing R] (a00 a01 a10 a11 b00 b01 b10 b11 : R) :
    mat2 a00 a01 a10 a11 * mat2 b00 b01 b10 b11 =
      mat2 (a00 * b00 + a01 * b10) (a00 * b01 + a01 * b11)
        (a10 * b00 + a11 * b10) (a10 * b01 + a11 * b11) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Lie bracket `⁅A, B⁆ = A * B - B * A` of two `mat2` matrices. -/
theorem mat2_lie [Ring R] (a00 a01 a10 a11 b00 b01 b10 b11 : R) :
    ⁅mat2 a00 a01 a10 a11, mat2 b00 b01 b10 b11⁆ =
      mat2
        (a00 * b00 + a01 * b10 - (b00 * a00 + b01 * a10))
        (a00 * b01 + a01 * b11 - (b00 * a01 + b01 * a11))
        (a10 * b00 + a11 * b10 - (b10 * a00 + b11 * a10))
        (a10 * b01 + a11 * b11 - (b10 * a01 + b11 * a11)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_two]

/-- Addition of two `mat3` matrices. -/
theorem mat3_add [Add R] (a00 a01 a02 a10 a11 a12 a20 a21 a22
    b00 b01 b02 b10 b11 b12 b20 b21 b22 : R) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 +
        mat3 b00 b01 b02 b10 b11 b12 b20 b21 b22 =
      mat3 (a00 + b00) (a01 + b01) (a02 + b02)
        (a10 + b10) (a11 + b11) (a12 + b12)
        (a20 + b20) (a21 + b21) (a22 + b22) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Scalar multiplication of a `mat3` matrix. -/
theorem mat3_smul [SMul R R] (c a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    c • mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 =
      mat3 (c • a00) (c • a01) (c • a02)
        (c • a10) (c • a11) (c • a12)
        (c • a20) (c • a21) (c • a22) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Zero as a `mat3` matrix. -/
theorem mat3_zero [Zero R] :
    (0 : Matrix (Fin 3) (Fin 3) R) = mat3 0 0 0 0 0 0 0 0 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Multiplication of two `mat3` matrices. -/
theorem mat3_mul [CommRing R] (a00 a01 a02 a10 a11 a12 a20 a21 a22
    b00 b01 b02 b10 b11 b12 b20 b21 b22 : R) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 *
        mat3 b00 b01 b02 b10 b11 b12 b20 b21 b22 =
      mat3
        (a00 * b00 + a01 * b10 + a02 * b20)
        (a00 * b01 + a01 * b11 + a02 * b21)
        (a00 * b02 + a01 * b12 + a02 * b22)
        (a10 * b00 + a11 * b10 + a12 * b20)
        (a10 * b01 + a11 * b11 + a12 * b21)
        (a10 * b02 + a11 * b12 + a12 * b22)
        (a20 * b00 + a21 * b10 + a22 * b20)
        (a20 * b01 + a21 * b11 + a22 * b21)
        (a20 * b02 + a21 * b12 + a22 * b22) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Lie bracket `⁅A, B⁆ = A * B - B * A` of two `mat3` matrices. -/
theorem mat3_lie [Ring R] (a00 a01 a02 a10 a11 a12 a20 a21 a22
    b00 b01 b02 b10 b11 b12 b20 b21 b22 : R) :
    ⁅mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22,
        mat3 b00 b01 b02 b10 b11 b12 b20 b21 b22⁆ =
      mat3
        (a00 * b00 + a01 * b10 + a02 * b20 - (b00 * a00 + b01 * a10 + b02 * a20))
        (a00 * b01 + a01 * b11 + a02 * b21 - (b00 * a01 + b01 * a11 + b02 * a21))
        (a00 * b02 + a01 * b12 + a02 * b22 - (b00 * a02 + b01 * a12 + b02 * a22))
        (a10 * b00 + a11 * b10 + a12 * b20 - (b10 * a00 + b11 * a10 + b12 * a20))
        (a10 * b01 + a11 * b11 + a12 * b21 - (b10 * a01 + b11 * a11 + b12 * a21))
        (a10 * b02 + a11 * b12 + a12 * b22 - (b10 * a02 + b11 * a12 + b12 * a22))
        (a20 * b00 + a21 * b10 + a22 * b20 - (b20 * a00 + b21 * a10 + b22 * a20))
        (a20 * b01 + a21 * b11 + a22 * b21 - (b20 * a01 + b21 * a11 + b22 * a21))
        (a20 * b02 + a21 * b12 + a22 * b22 - (b20 * a02 + b21 * a12 + b22 * a22)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_three]

end Arithmetic

end Matrices

/-! ### Field characteristic and quadratic irreducibility lemmas -/

section FieldLemmas

variable {F : Type*} [Field F]

/-- In a field, `(2 : F) = 0` holds iff `ringChar F = 2`. -/
theorem two_eq_zero_iff_ringChar_eq_two : (2 : F) = 0 ↔ ringChar F = 2 := by
  constructor
  · intro h2
    have hdvd : ringChar F ∣ 2 := ringChar.dvd (by simpa using h2)
    have hp : (ringChar F).Prime ∨ ringChar F = 0 := CharP.char_is_prime_or_zero F _
    rcases hp with hp | h0
    · exact ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left hp.ne_one
    · rw [h0] at hdvd; exact absurd (Nat.eq_zero_of_zero_dvd hdvd) (by decide)
  · intro h2
    have := ringChar.spec F 2
    rw [h2] at this
    simpa using this.mpr dvd_rfl

/-- In a field, `ringChar F ≠ 2` holds iff `(2 : F) ≠ 0`. -/
theorem ringChar_ne_two_iff : ringChar F ≠ 2 ↔ (2 : F) ≠ 0 :=
  not_congr two_eq_zero_iff_ringChar_eq_two.symm

/-- If `X^2 + β` has no root in `F`, then `β ≠ 0`. -/
theorem ne_zero_of_no_root_X_sq_add {β : F} (h : ∀ x : F, x ^ 2 + β ≠ 0) : β ≠ 0 := by
  intro h0
  exact h 0 (by simp [h0])

/-- If `X^2 + X + δ` has no root in `F`, then `δ ≠ 0`. -/
theorem ne_zero_of_no_root_X_sq_add_X_add {δ : F} (h : ∀ x : F, x ^ 2 + x + δ ≠ 0) : δ ≠ 0 := by
  intro h0
  exact h 0 (by simp [h0])

/-- Over a field `F`, the monic quadratic `X^2 - C γ * X - C β` is irreducible iff it has no root
in `F`. -/
theorem irreducible_quad_iff_no_root (γ β : F) :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C γ * Polynomial.X - Polynomial.C β) ↔
      ∀ x : F, x ^ 2 - γ * x - β ≠ 0 := by
  let p : Polynomial F := Polynomial.X ^ 2 - Polynomial.C γ * Polynomial.X - Polynomial.C β
  have hp_sub : p = Polynomial.X ^ 2 - (Polynomial.C γ * Polynomial.X + Polynomial.C β) := by
    simp only [p, sub_sub]
  have hdeg_lt : (Polynomial.C γ * Polynomial.X + Polynomial.C β).natDegree <
      (Polynomial.X ^ 2 : Polynomial F).natDegree := by
    have h1 : (Polynomial.C γ * Polynomial.X).natDegree ≤ 1 := by
      calc
        (Polynomial.C γ * Polynomial.X).natDegree
            ≤ (Polynomial.C γ).natDegree + (Polynomial.X : Polynomial F).natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ 0 + 1 := by simp
        _ = 1 := rfl
    have h2 : (Polynomial.C β : Polynomial F).natDegree ≤ 0 := by simp
    have hsum := Polynomial.natDegree_add_le (Polynomial.C γ * Polynomial.X) (Polynomial.C β)
    rw [Polynomial.natDegree_X_pow]
    omega
  have hp_monic : p.Monic := by
    rw [hp_sub]
    by_cases hq : Polynomial.C γ * Polynomial.X + Polynomial.C β = 0
    · rw [hq, sub_zero]
      exact Polynomial.monic_X_pow 2
    · refine (Polynomial.monic_X_pow 2).sub_of_left ?_
      rw [Polynomial.degree_X_pow]
      exact (Polynomial.natDegree_lt_iff_degree_lt hq).mp
        (by simpa [Polynomial.natDegree_X_pow] using hdeg_lt)
  have hp_deg : p.natDegree = 2 := by
    rw [hp_sub, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg_lt,
      Polynomial.natDegree_X_pow]
  have hirr := hp_monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by omega) (by omega)
  rw [hirr, Multiset.eq_zero_iff_forall_notMem]
  refine ⟨fun h x hx ↦ h x ?_, fun h x hx ↦ ?_⟩
  · rw [Polynomial.mem_roots hp_monic.ne_zero, Polynomial.IsRoot.def]
    simpa [p] using hx
  · rw [Polynomial.mem_roots hp_monic.ne_zero, Polynomial.IsRoot.def] at hx
    exact h x (by simpa [p] using hx)

/-- If `X^2 - C γ * X - C β` is irreducible over `F`, then `β ≠ 0`. -/
theorem ne_zero_of_irreducible_quad {γ β : F}
    (h : Irreducible (Polynomial.X ^ 2 - Polynomial.C γ * Polynomial.X - Polynomial.C β)) :
    β ≠ 0 := by
  intro h0
  exact (irreducible_quad_iff_no_root γ β).mp h 0 (by simp [h0])

end FieldLemmas

/-! ### Three-dimensional structure-constant carrier `StdLeibniz3` -/

section StructureConstants

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Structure constants for a left Leibniz algebra on `Fin 3 → F` over a commutative ring `F`. -/
@[ext] structure LeibnizTable3 (F : Type*) [CommRing F] where
  /-- Structure constants: `⁅a_i, a_j⁆ = ∑ k, table i j k • a_k`. -/
  table : Fin 3 → Fin 3 → Fin 3 → F
  /-- Left Leibniz identity on structure constants. -/
  leibniz_table : ∀ i j k m : Fin 3,
    ∑ p : Fin 3, table j k p * table i p m =
      ∑ p : Fin 3, table i j p * table p k m + ∑ p : Fin 3, table i k p * table j p m

/-- Concrete three-dimensional left Leibniz algebra carrier associated to `T : LeibnizTable3 F`. -/
@[ext] structure StdLeibniz3 {F : Type*} [CommRing F] (T : LeibnizTable3 F) where
  /-- Coordinate vector in `Fin 3 → F`. -/
  coords : Fin 3 → F

private theorem sum_ipjk_eq_ijkp {α : Type*} [AddCommMonoid α]
    (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → α) :
    (∑ i : Fin 3, ∑ p : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, f i j k p) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ p : Fin 3, f i j k p := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm

private theorem sum_pkij_eq_ijkp {α : Type*} [AddCommMonoid α]
    (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → α) :
    (∑ p : Fin 3, ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, f i j k p) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ p : Fin 3, f i j k p := by
  calc
    (∑ p : Fin 3, ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, f i j k p)
      = ∑ p : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3, f i j k p :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i : Fin 3, ∑ p : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3, f i j k p := Finset.sum_comm
    _ = ∑ i : Fin 3, ∑ k : Fin 3, ∑ p : Fin 3, ∑ j : Fin 3, f i j k p :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, f i j k p :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ p : Fin 3, f i j k p :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private theorem sum_jpik_eq_ijkp {α : Type*} [AddCommMonoid α]
    (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → α) :
    (∑ j : Fin 3, ∑ p : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3, f i j k p) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ p : Fin 3, f i j k p := by
  calc
    (∑ j : Fin 3, ∑ p : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3, f i j k p)
      = ∑ p : Fin 3, ∑ j : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3, f i j k p := Finset.sum_comm
    _ = ∑ p : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, f i j k p :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i : Fin 3, ∑ p : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, f i j k p := Finset.sum_comm
    _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ p : Fin 3, f i j k p := sum_ipjk_eq_ijkp f

namespace StdLeibniz3

variable {F : Type*} [CommRing F] {T : LeibnizTable3 F}

instance : Zero (StdLeibniz3 T) := ⟨⟨0⟩⟩
instance : Add (StdLeibniz3 T) := ⟨fun x y ↦ ⟨x.coords + y.coords⟩⟩
instance : Neg (StdLeibniz3 T) := ⟨fun x ↦ ⟨-x.coords⟩⟩
instance : Sub (StdLeibniz3 T) := ⟨fun x y ↦ ⟨x.coords - y.coords⟩⟩
instance : SMul ℕ (StdLeibniz3 T) := ⟨fun n x ↦ ⟨n • x.coords⟩⟩
instance : SMul ℤ (StdLeibniz3 T) := ⟨fun n x ↦ ⟨n • x.coords⟩⟩
instance : SMul F (StdLeibniz3 T) := ⟨fun r x ↦ ⟨r • x.coords⟩⟩

@[simp] theorem zero_coords : (0 : StdLeibniz3 T).coords = 0 := rfl
@[simp] theorem add_coords (x y : StdLeibniz3 T) : (x + y).coords = x.coords + y.coords := rfl
@[simp] theorem neg_coords (x : StdLeibniz3 T) : (-x).coords = -x.coords := rfl
@[simp] theorem sub_coords (x y : StdLeibniz3 T) : (x - y).coords = x.coords - y.coords := rfl
@[simp] theorem smul_coords (r : F) (x : StdLeibniz3 T) : (r • x).coords = r • x.coords := rfl

instance : AddCommGroup (StdLeibniz3 T) :=
  Function.Injective.addCommGroup StdLeibniz3.coords
    (fun _ _ h ↦ StdLeibniz3.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module F (StdLeibniz3 T) :=
  Function.Injective.module F ⟨⟨StdLeibniz3.coords, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ StdLeibniz3.ext h) (fun _ _ ↦ rfl)

/-- Linear equivalence `StdLeibniz3 T ≃ₗ[F] (Fin 3 → F)`. -/
def equivFun : StdLeibniz3 T ≃ₗ[F] (Fin 3 → F) where
  toFun := StdLeibniz3.coords
  invFun := StdLeibniz3.mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem equivFun_apply (x : StdLeibniz3 T) : equivFun x = x.coords := rfl
@[simp] theorem equivFun_symm_apply (c : Fin 3 → F) :
    (equivFun (T := T)).symm c = ⟨c⟩ := rfl

@[simp] theorem sum_coords {ι : Type*} (s : Finset ι) (f : ι → StdLeibniz3 T) (k : Fin 3) :
    (∑ i ∈ s, f i).coords k = ∑ i ∈ s, (f i).coords k := by
  rw [← equivFun_apply, map_sum, Finset.sum_apply]
  rfl

/-- Canonical basis `(a₁, a₂, a₃)` of `StdLeibniz3 T`, indexed by `Fin 3`. -/
noncomputable def stdBasis (T : LeibnizTable3 F) : Module.Basis (Fin 3) F (StdLeibniz3 T) :=
  Module.Basis.ofEquivFun equivFun

@[simp] theorem stdBasis_apply_coords (T : LeibnizTable3 F) (i j : Fin 3) :
    (stdBasis T i).coords j = if i = j then 1 else 0 := by
  simp [stdBasis, Pi.single_apply, eq_comm]

@[simp] theorem stdBasis_repr (T : LeibnizTable3 F) (x : StdLeibniz3 T) (i : Fin 3) :
    (stdBasis T).repr x i = x.coords i := by
  simp [stdBasis]

theorem sum_smul_stdBasis_coords (T : LeibnizTable3 F) (c : Fin 3 → F) (k : Fin 3) :
    (∑ i : Fin 3, c i • stdBasis T i).coords k = c k := by
  fin_cases k <;> simp [Fin.sum_univ_three]

/-- Expand an arbitrary element of `StdLeibniz3 T` in terms of `stdBasis T`. -/
theorem eq_sum_coords_smul_stdBasis (T : LeibnizTable3 F) (x : StdLeibniz3 T) :
    x = x.coords 0 • stdBasis T 0 + x.coords 1 • stdBasis T 1 + x.coords 2 • stdBasis T 2 := by
  ext k
  fin_cases k <;> simp

/-- Vector space dimension of `StdLeibniz3 T` is `3` over any ring with strong rank condition. -/
@[simp] theorem finrank_eq_three [StrongRankCondition F] (T : LeibnizTable3 F) :
    Module.finrank F (StdLeibniz3 T) = 3 := by
  rw [Module.finrank_eq_card_basis (stdBasis T), Fintype.card_fin]

/-- Bracket on `StdLeibniz3 T` defined bilinearly by the structure constants `T.table`. -/
instance instBracket : Bracket (StdLeibniz3 T) (StdLeibniz3 T) where
  bracket x y := ⟨fun k ↦ ∑ i : Fin 3, ∑ j : Fin 3, x.coords i * y.coords j * T.table i j k⟩

@[simp] theorem lie_coords (x y : StdLeibniz3 T) (k : Fin 3) :
    (⁅x, y⁆ : StdLeibniz3 T).coords k =
      ∑ i : Fin 3, ∑ j : Fin 3, x.coords i * y.coords j * T.table i j k := rfl

instance instLeftLeibnizRing : LeftLeibnizRing (StdLeibniz3 T) where
  add_lie x y z := by
    ext k
    simp only [lie_coords, add_coords, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  lie_add x y z := by
    ext k
    simp only [lie_coords, add_coords, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  leibniz_lie x y z := by
    ext m
    simp only [lie_coords, add_coords, Pi.add_apply]
    have hL : (∑ i : Fin 3, ∑ p : Fin 3,
        x.coords i * (∑ j : Fin 3, ∑ k : Fin 3, y.coords j * z.coords k * T.table j k p) *
          T.table i p m) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          x.coords i * y.coords j * z.coords k * ∑ p : Fin 3, T.table j k p * T.table i p m := by
      conv_lhs => simp only [Finset.mul_sum, Finset.sum_mul]
      calc
        (∑ i, ∑ p, ∑ j, ∑ k,
            x.coords i * (y.coords j * z.coords k * T.table j k p) * T.table i p m)
          = ∑ i, ∑ j, ∑ k, ∑ p,
              x.coords i * (y.coords j * z.coords k * T.table j k p) * T.table i p m :=
            sum_ipjk_eq_ijkp _
        _ = _ := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
              Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun p _ ↦ by ring
    have hR1 : (∑ p : Fin 3, ∑ k : Fin 3,
        (∑ i : Fin 3, ∑ j : Fin 3, x.coords i * y.coords j * T.table i j p) *
          z.coords k * T.table p k m) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          x.coords i * y.coords j * z.coords k * ∑ p : Fin 3, T.table i j p * T.table p k m := by
      conv_lhs => simp only [Finset.sum_mul]
      calc
        (∑ p, ∑ k, ∑ i, ∑ j,
            x.coords i * y.coords j * T.table i j p * z.coords k * T.table p k m)
          = ∑ i, ∑ j, ∑ k, ∑ p,
              x.coords i * y.coords j * T.table i j p * z.coords k * T.table p k m :=
            sum_pkij_eq_ijkp _
        _ = _ := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
              Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun p _ ↦ by ring
    have hR2 : (∑ j : Fin 3, ∑ p : Fin 3,
        y.coords j * (∑ i : Fin 3, ∑ k : Fin 3, x.coords i * z.coords k * T.table i k p) *
          T.table j p m) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          x.coords i * y.coords j * z.coords k * ∑ p : Fin 3, T.table i k p * T.table j p m := by
      conv_lhs => simp only [Finset.mul_sum, Finset.sum_mul]
      calc
        (∑ j, ∑ p, ∑ i, ∑ k,
            y.coords j * (x.coords i * z.coords k * T.table i k p) * T.table j p m)
          = ∑ i, ∑ j, ∑ k, ∑ p,
              y.coords j * (x.coords i * z.coords k * T.table i k p) * T.table j p m :=
            sum_jpik_eq_ijkp _
        _ = _ := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
              Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hL, hR1, hR2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_add, T.leibniz_table i j k m]

instance instLeftLeibnizAlgebra : LeftLeibnizAlgebra F (StdLeibniz3 T) where
  smul_lie r x y := by
    ext k
    simp only [lie_coords, smul_coords, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  lie_smul r x y := by
    ext k
    simp only [lie_coords, smul_coords, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Bracket of canonical basis vectors in `StdLeibniz3 T`. -/
@[simp] theorem lie_stdBasis (T : LeibnizTable3 F) (i j : Fin 3) :
    (⁅stdBasis T i, stdBasis T j⁆ : StdLeibniz3 T) = ∑ k : Fin 3, T.table i j k • stdBasis T k := by
  ext k
  rw [sum_smul_stdBasis_coords, lie_coords]
  fin_cases i <;> fin_cases j <;> simp

/-- Coordinate form of `mem_range_toMatrixHom_iff` for `StdLeibniz3 T`. -/
theorem mem_range_toMatrixHom_iff_table (T : LeibnizTable3 F) (M : Matrix (Fin 3) (Fin 3) F) :
    M ∈ (derivationLieAlgebra.toMatrixHom (stdBasis T)).range ↔
      ∀ i j k : Fin 3,
        ∑ m : Fin 3, M k m * T.table i j m =
          ∑ m : Fin 3, M m i * T.table m j k + ∑ m : Fin 3, M m j * T.table i m k := by
  rw [derivationLieAlgebra.mem_range_toMatrixHom_iff]
  have hcol : ∀ q : Fin 3,
      (Matrix.toLinAlgEquiv (stdBasis T) M) (stdBasis T q) =
        ∑ m : Fin 3, M m q • stdBasis T m :=
    fun q ↦ Matrix.toLin_self (stdBasis T) (stdBasis T) M q
  have hlhs : ∀ i j k : Fin 3,
      ((Matrix.toLinAlgEquiv (stdBasis T) M) ⁅stdBasis T i, stdBasis T j⁆).coords k =
        ∑ m : Fin 3, M k m * T.table i j m := by
    intro i j k
    rw [lie_stdBasis, map_sum]
    simp only [map_smul, hcol, sum_coords, smul_coords, Pi.smul_apply, smul_eq_mul,
      stdBasis_apply_coords, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  have hrhs : ∀ i j k : Fin 3,
      (⁅(Matrix.toLinAlgEquiv (stdBasis T) M) (stdBasis T i), stdBasis T j⁆ +
          ⁅stdBasis T i, (Matrix.toLinAlgEquiv (stdBasis T) M) (stdBasis T j)⁆ :
        StdLeibniz3 T).coords k =
        ∑ m : Fin 3, M m i * T.table m j k + ∑ m : Fin 3, M m j * T.table i m k := by
    intro i j k
    rw [add_coords, Pi.add_apply, hcol i, hcol j]
    have h1 : (⁅∑ m : Fin 3, M m i • stdBasis T m, stdBasis T j⁆ : StdLeibniz3 T) =
        ∑ m : Fin 3, M m i • ⁅stdBasis T m, stdBasis T j⁆ := by
      change (bracketBil F (StdLeibniz3 T)).flip (stdBasis T j)
          (∑ m : Fin 3, M m i • stdBasis T m) =
        ∑ m : Fin 3, M m i • (bracketBil F (StdLeibniz3 T)).flip (stdBasis T j) (stdBasis T m)
      simp only [map_sum, map_smul]
    have h2 : (⁅stdBasis T i, ∑ m : Fin 3, M m j • stdBasis T m⁆ : StdLeibniz3 T) =
        ∑ m : Fin 3, M m j • ⁅stdBasis T i, stdBasis T m⁆ := by
      change bracketBil F (StdLeibniz3 T) (stdBasis T i) (∑ m : Fin 3, M m j • stdBasis T m) =
        ∑ m : Fin 3, M m j • bracketBil F (StdLeibniz3 T) (stdBasis T i) (stdBasis T m)
      simp only [map_sum, map_smul]
    rw [h1, h2]
    simp only [lie_stdBasis, sum_coords, smul_coords, Pi.smul_apply, smul_eq_mul,
      stdBasis_apply_coords, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  refine ⟨fun h i j k ↦ ?_, fun h i j ↦ ?_⟩
  · have hk := congrArg (fun x : StdLeibniz3 T ↦ x.coords k) (h i j)
    rwa [hlhs i j k, hrhs i j k] at hk
  · ext k
    rw [hlhs i j k, hrhs i j k]
    exact h i j k

/-- Construct a `LeibnizEquiv` from `L` to `StdLeibniz3 T` from any `3`-element basis matching the
structure-constant table `T`. -/
noncomputable def equivOfBasis {L : Type*} [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]
    (b : Module.Basis (Fin 3) F L) (T : LeibnizTable3 F)
    (hb : ∀ i j : Fin 3, ⁅b i, b j⁆ = ∑ k : Fin 3, T.table i j k • b k) :
    LeibnizEquiv F L (StdLeibniz3 T) where
  toLinearEquiv := b.equiv (stdBasis T) (Equiv.refl (Fin 3))
  map_lie' x y := by
    let e := (b.equiv (stdBasis T) (Equiv.refl (Fin 3))).toLinearMap
    let lhs : L →ₗ[F] L →ₗ[F] StdLeibniz3 T :=
      (LinearMap.llcomp F L L (StdLeibniz3 T) e).comp (bracketBil F L)
    let rhs : L →ₗ[F] L →ₗ[F] StdLeibniz3 T := ((bracketBil F (StdLeibniz3 T)).comp e).compl₂ e
    have heq : lhs = rhs := by
      refine b.ext fun i ↦ b.ext fun j ↦ ?_
      simp [lhs, rhs, e, hb i j, map_sum, map_smul, lie_stdBasis]
    exact DFunLike.congr_fun (DFunLike.congr_fun heq x) y

@[simp] theorem equivOfBasis_apply_basis {L : Type*} [LeftLeibnizRing L]
    [LeftLeibnizAlgebra F L] (b : Module.Basis (Fin 3) F L) (T : LeibnizTable3 F)
    (hb : ∀ i j : Fin 3, ⁅b i, b j⁆ = ∑ k : Fin 3, T.table i j k • b k) (i : Fin 3) :
    equivOfBasis b T hb (b i) = stdBasis T i := by
  simp [equivOfBasis]

/-- Over a field `F`, three linearly independent vectors matching the multiplication table `T` in a
`3`-dimensional left Leibniz algebra `L` induce a `LeibnizEquiv F L (StdLeibniz3 T)`. -/
noncomputable def equivOfLinearIndependent {K L : Type*} [Field K] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra K L] (hdim : Module.finrank K L = 3) (v : Fin 3 → L)
    (hli : LinearIndependent K v) (T : LeibnizTable3 K)
    (hv : ∀ i j : Fin 3, ⁅v i, v j⁆ = ∑ k : Fin 3, T.table i j k • v k) :
    LeibnizEquiv K L (StdLeibniz3 T) :=
  let b : Module.Basis (Fin 3) K L :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  equivOfBasis b T (fun i j ↦ by
    simpa [b, coe_basisOfLinearIndependentOfCardEqFinrank] using hv i j)

@[simp] theorem equivOfLinearIndependent_apply {K L : Type*} [Field K] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra K L] (hdim : Module.finrank K L = 3) (v : Fin 3 → L)
    (hli : LinearIndependent K v) (T : LeibnizTable3 K)
    (hv : ∀ i j : Fin 3, ⁅v i, v j⁆ = ∑ k : Fin 3, T.table i j k • v k) (i : Fin 3) :
    equivOfLinearIndependent hdim v hli T hv (v i) = stdBasis T i := by
  rw [equivOfLinearIndependent]
  have hv' : v i = basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim]) i := by
    simp [coe_basisOfLinearIndependentOfCardEqFinrank]
  rw [hv', equivOfBasis_apply_basis]

@[simp] theorem equivOfLinearIndependent_symm_stdBasis {K L : Type*} [Field K]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra K L] (hdim : Module.finrank K L = 3) (v : Fin 3 → L)
    (hli : LinearIndependent K v) (T : LeibnizTable3 K)
    (hv : ∀ i j : Fin 3, ⁅v i, v j⁆ = ∑ k : Fin 3, T.table i j k • v k) (i : Fin 3) :
    (equivOfLinearIndependent hdim v hli T hv).symm (stdBasis T i) = v i := by
  rw [← equivOfLinearIndependent_apply hdim v hli T hv i, LeibnizEquiv.symm_apply_apply]

/-- Construct linear independence of three basis-transformed vectors in `StdLeibniz3 T` from a
nonzero `3 × 3` coordinate matrix determinant. -/
theorem linearIndependent_of_det_ne_zero {K : Type*} [Field K] {T : LeibnizTable3 K}
    (v : Fin 3 → StdLeibniz3 T)
    (hdet : (Matrix.of fun i j : Fin 3 ↦ (v j).coords i).det ≠ 0) :
    LinearIndependent K v := by
  let A : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j ↦ (v j).coords i
  have hunit : IsUnit A.det := Ne.isUnit hdet
  let e : StdLeibniz3 T ≃ₗ[K] StdLeibniz3 T := Matrix.toLinearEquiv (stdBasis T) A hunit
  have hv : v = fun j ↦ e (stdBasis T j) := by
    ext j k
    rw [Matrix.toLinearEquiv_apply, Matrix.toLin_self, sum_smul_stdBasis_coords]
    rfl
  rw [hv]
  exact (stdBasis T).linearIndependent.map' e.toLinearMap e.ker

end StdLeibniz3

end StructureConstants

/-! ### Sixteen canonical structure-constant tables `L₁` through `L₁₆` -/

section CanonicalTables

section GenericTables

variable {F : Type*} [CommRing F]

/-- Central-kernel table `[a_i, a_j] = c_{ij} a₃` on `a₁, a₂` (`i, j ∈ {0, 1}`). -/
def nilpTable (c00 c01 c10 c11 : F) : LeibnizTable3 F where
  table i j k :=
    if k = 2 then
      match i, j with
      | 0, 0 => c00
      | 0, 1 => c01
      | 1, 0 => c10
      | 1, 1 => c11
      | _, _ => 0
    else 0
  leibniz_table i j k m := by
    fin_cases i <;> fin_cases j <;> simp

@[simp] theorem nilpTable_table (c00 c01 c10 c11 : F) (i j k : Fin 3) :
    (nilpTable c00 c01 c10 c11).table i j k =
      if k = 2 then
        match i, j with
        | 0, 0 => c00
        | 0, 1 => c01
        | 1, 0 => c10
        | 1, 1 => c11
        | _, _ => 0
      else 0 := rfl

/-- Two-dimensional-kernel table where `a₂, a₃ ∈ leftCenter` and `⁅a₁, a₁⁆ = q₁ a₂ + q₂ a₃`,
`⁅a₁, a₂⁆ = m₁₁ a₂ + m₁₂ a₃`, `⁅a₁, a₃⁆ = m₂₁ a₂ + m₂₂ a₃`. -/
def twoDimKernelTable (q1 q2 m11 m12 m21 m22 : F) : LeibnizTable3 F where
  table i j k :=
    match i, j, k with
    | 0, 0, 1 => q1
    | 0, 0, 2 => q2
    | 0, 1, 1 => m11
    | 0, 1, 2 => m12
    | 0, 2, 1 => m21
    | 0, 2, 2 => m22
    | _, _, _ => 0
  leibniz_table i j k m := by
    fin_cases i <;> fin_cases j <;> fin_cases m <;> simp [Fin.sum_univ_three]

@[simp] theorem twoDimKernelTable_table (q1 q2 m11 m12 m21 m22 : F) (i j k : Fin 3) :
    (twoDimKernelTable q1 q2 m11 m12 m21 m22).table i j k =
      match i, j, k with
      | 0, 0, 1 => q1
      | 0, 0, 2 => q2
      | 0, 1, 1 => m11
      | 0, 1, 2 => m12
      | 0, 2, 1 => m21
      | 0, 2, 2 => m22
      | _, _, _ => 0 := rfl

/-- Structure-constant lookup function for `oneDimKernelTable`. -/
def oneDimKernelFun (u c00 c01 c10 c11 r : F) (i j k : Fin 3) : F :=
  match i, j, k with
  | 0, 0, 2 => c00
  | 0, 1, 1 => u
  | 0, 1, 2 => c01
  | 1, 0, 1 => -u
  | 1, 0, 2 => c10
  | 1, 1, 2 => c11
  | 0, 2, 2 => r
  | _, _, _ => 0

private theorem oneDimKernel_m1 (u c00 c01 c10 c11 r : F) (i j k : Fin 3) :
    ∑ p : Fin 3, oneDimKernelFun u c00 c01 c10 c11 r j k p *
        oneDimKernelFun u c00 c01 c10 c11 r i p 1 =
      ∑ p : Fin 3, oneDimKernelFun u c00 c01 c10 c11 r i j p *
          oneDimKernelFun u c00 c01 c10 c11 r p k 1 +
        ∑ p : Fin 3, oneDimKernelFun u c00 c01 c10 c11 r i k p *
          oneDimKernelFun u c00 c01 c10 c11 r j p 1 := by
  fin_cases i
  · fin_cases j <;> fin_cases k <;> simp [oneDimKernelFun, Fin.sum_univ_three]
  · fin_cases j <;> fin_cases k <;> simp [oneDimKernelFun, Fin.sum_univ_three]
  · simp [oneDimKernelFun]

private theorem oneDimKernel_m2 (u c00 c01 c10 c11 r : F)
    (hmixed : u * (c01 + c10) = r * c10) (hsq : (2 * u - r) * c11 = 0) (i j k : Fin 3) :
    ∑ p : Fin 3, oneDimKernelFun u c00 c01 c10 c11 r j k p *
        oneDimKernelFun u c00 c01 c10 c11 r i p 2 =
      ∑ p : Fin 3, oneDimKernelFun u c00 c01 c10 c11 r i j p *
          oneDimKernelFun u c00 c01 c10 c11 r p k 2 +
        ∑ p : Fin 3, oneDimKernelFun u c00 c01 c10 c11 r i k p *
          oneDimKernelFun u c00 c01 c10 c11 r j p 2 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [oneDimKernelFun, Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add] <;>
    first | linear_combination 1 * hsq | linear_combination -1 * hsq |
      linear_combination 1 * hmixed | linear_combination -1 * hmixed

/-- General one-dimensional-kernel table parameterized by `[a₁, a₁] = c₀₀ a₃`,
`[a₁, a₂] = u a₂ + c₀₁ a₃`, `[a₂, a₁] = -u a₂ + c₁₀ a₃`, `[a₂, a₂] = c₁₁ a₃`,
`[a₁, a₃] = r a₃`, `[a₂, a₃] = 0`, `[a₃, _] = 0`. -/
def oneDimKernelTable (u c00 c01 c10 c11 r : F)
    (hmixed : u * (c01 + c10) = r * c10) (hsq : (2 * u - r) * c11 = 0) :
    LeibnizTable3 F where
  table := oneDimKernelFun u c00 c01 c10 c11 r
  leibniz_table i j k m := by
    fin_cases m
    · simp [oneDimKernelFun]
    · exact oneDimKernel_m1 u c00 c01 c10 c11 r i j k
    · exact oneDimKernel_m2 u c00 c01 c10 c11 r hmixed hsq i j k

@[simp] theorem oneDimKernelTable_table (u c00 c01 c10 c11 r : F)
    (hmixed : u * (c01 + c10) = r * c10) (hsq : (2 * u - r) * c11 = 0) (i j k : Fin 3) :
    (oneDimKernelTable u c00 c01 c10 c11 r hmixed hsq).table i j k =
      match i, j, k with
      | 0, 0, 2 => c00
      | 0, 1, 1 => u
      | 0, 1, 2 => c01
      | 1, 0, 1 => -u
      | 1, 0, 2 => c10
      | 1, 1, 2 => c11
      | 0, 2, 2 => r
      | _, _, _ => 0 := rfl

end GenericTables

/-- Type `L₁`: `[a₁, a₁] = a₃`. -/
def tableL1 (F : Type*) [CommRing F] : LeibnizTable3 F := nilpTable 1 0 0 0

/-- Type `L₂`: `[a₁, a₁] = [a₁, a₂] = a₃`. -/
def tableL2 (F : Type*) [CommRing F] : LeibnizTable3 F := nilpTable 1 1 0 0

/-- Type `L₃(α)`: `[a₁, a₁] = [a₂, a₁] = a₃`, `[a₁, a₂] = α a₃`. -/
def tableL3 {F : Type*} [CommRing F] (α : F) : LeibnizTable3 F := nilpTable 1 α 1 0

/-- Type `L₄`: `[a₁, a₁] = [a₂, a₁] = a₃`, `[a₁, a₂] = -a₃`. -/
def tableL4 (F : Type*) [CommRing F] : LeibnizTable3 F := nilpTable 1 (-1) 1 0

/-- Type `L₅(β)`: `[a₁, a₁] = a₃`, `[a₂, a₂] = β a₃`. -/
def tableL5 {F : Type*} [CommRing F] (β : F) : LeibnizTable3 F := nilpTable 1 0 0 β

/-- Type `L₆(δ)`: `[a₁, a₁] = [a₁, a₂] = a₃`, `[a₂, a₂] = δ a₃`. -/
def tableL6 {F : Type*} [CommRing F] (δ : F) : LeibnizTable3 F := nilpTable 1 1 0 δ

/-- Type `L₇`: `[a₁, a₁] = a₃`, `[a₁, a₂] = a₂`, `[a₂, a₁] = -a₂`. -/
def tableL7 (F : Type*) [CommRing F] : LeibnizTable3 F :=
  oneDimKernelTable 1 1 0 0 0 0 (by simp) (by simp)

/-- Type `L₈(λ)` in characteristic two: `[a₁, a₁] = lam a₃`, `[a₁, a₂] = [a₂, a₁] = a₂`,
`[a₂, a₂] = a₃`. -/
def tableL8 {F : Type*} [Field F] (h2 : ringChar F = 2) (lam : F) : LeibnizTable3 F :=
  oneDimKernelTable 1 lam 0 0 1 0 (by simp) <| by
    have ht : (2 : F) = 0 := two_eq_zero_iff_ringChar_eq_two.mpr h2
    simp [ht]

/-- Type `L₉`: `[a₁, a₁] = [a₁, a₃] = a₃`. -/
def tableL9 (F : Type*) [CommRing F] : LeibnizTable3 F :=
  oneDimKernelTable 0 1 0 0 0 1 (by simp) (by simp)

/-- Type `L₁₀(r)`: `[a₁, a₁] = a₃`, `[a₁, a₂] = a₂`, `[a₂, a₁] = -a₂`, `[a₁, a₃] = r a₃`. -/
def tableL10 {F : Type*} [CommRing F] (r : F) : LeibnizTable3 F :=
  oneDimKernelTable 1 1 0 0 0 r (by simp) (by simp)

/-- Type `L₁₁`: `[a₂, a₂] = a₃`, `[a₁, a₂] = a₂`, `[a₂, a₁] = -a₂`, `[a₁, a₃] = 2 a₃`. -/
def tableL11 (F : Type*) [CommRing F] : LeibnizTable3 F :=
  oneDimKernelTable 1 0 0 0 1 2 (by simp) (by ring)

/-- Type `L₁₂`: `[a₁, a₁] = a₂`, `[a₁, a₂] = a₃`. -/
def tableL12 (F : Type*) [CommRing F] : LeibnizTable3 F :=
  twoDimKernelTable 1 0 0 1 0 0

/-- Type `L₁₃`: `[a₁, a₁] = a₂`, `[a₁, a₂] = a₂ + a₃`. -/
def tableL13 (F : Type*) [CommRing F] : LeibnizTable3 F :=
  twoDimKernelTable 1 0 1 1 0 0

/-- Type `L₁₄(ρ)`: `[a₁, a₁] = [a₁, a₂] = a₂`, `[a₁, a₃] = ρ a₃`. -/
def tableL14 {F : Type*} [CommRing F] (ρ : F) : LeibnizTable3 F :=
  twoDimKernelTable 1 0 1 0 0 ρ

/-- Type `L₁₅`: `[a₁, a₁] = a₂`, `[a₁, a₂] = a₂ + a₃`, `[a₁, a₃] = a₃`. -/
def tableL15 (F : Type*) [CommRing F] : LeibnizTable3 F :=
  twoDimKernelTable 1 0 1 1 0 1

/-- Type `L₁₆(β, γ)`: `[a₁, a₁] = a₂`, `[a₁, a₂] = a₃`, `[a₁, a₃] = β a₂ + γ a₃`. -/
def tableL16 {F : Type*} [CommRing F] (β γ : F) : LeibnizTable3 F :=
  twoDimKernelTable 1 0 0 1 β γ

theorem tableL1_def (F : Type*) [CommRing F] : tableL1 F = nilpTable 1 0 0 0 := rfl
theorem tableL2_def (F : Type*) [CommRing F] : tableL2 F = nilpTable 1 1 0 0 := rfl
theorem tableL3_def {F : Type*} [CommRing F] (α : F) :
    tableL3 α = nilpTable 1 α 1 0 := rfl
theorem tableL4_def (F : Type*) [CommRing F] : tableL4 F = nilpTable 1 (-1) 1 0 := rfl
theorem tableL5_def {F : Type*} [CommRing F] (β : F) :
    tableL5 β = nilpTable 1 0 0 β := rfl
theorem tableL6_def {F : Type*} [CommRing F] (δ : F) :
    tableL6 δ = nilpTable 1 1 0 δ := rfl
theorem tableL7_def (F : Type*) [CommRing F] (i j k : Fin 3) :
    (tableL7 F).table i j k =
      (oneDimKernelTable (1 : F) 1 0 0 0 0 (by simp) (by simp)).table i j k := rfl
theorem tableL8_def {F : Type*} [Field F] (h2 : ringChar F = 2) (lam : F) (i j k : Fin 3) :
    (tableL8 h2 lam).table i j k =
      (oneDimKernelTable 1 lam 0 0 1 0 (by simp) <| by
        have ht : (2 : F) = 0 := two_eq_zero_iff_ringChar_eq_two.mpr h2
        simp [ht]).table i j k := rfl
theorem tableL9_def (F : Type*) [CommRing F] (i j k : Fin 3) :
    (tableL9 F).table i j k =
      (oneDimKernelTable (0 : F) 1 0 0 0 1 (by simp) (by simp)).table i j k := rfl
theorem tableL10_def {F : Type*} [CommRing F] (r : F) (i j k : Fin 3) :
    (tableL10 r).table i j k =
      (oneDimKernelTable 1 1 0 0 0 r (by simp) (by simp)).table i j k := rfl
theorem tableL11_def (F : Type*) [CommRing F] (i j k : Fin 3) :
    (tableL11 F).table i j k =
      (oneDimKernelTable (1 : F) 0 0 0 1 2 (by simp) (by ring)).table i j k := rfl
theorem tableL12_def (F : Type*) [CommRing F] :
    tableL12 F = twoDimKernelTable 1 0 0 1 0 0 := rfl
theorem tableL13_def (F : Type*) [CommRing F] :
    tableL13 F = twoDimKernelTable 1 0 1 1 0 0 := rfl
theorem tableL14_def {F : Type*} [CommRing F] (ρ : F) :
    tableL14 ρ = twoDimKernelTable 1 0 1 0 0 ρ := rfl
theorem tableL15_def (F : Type*) [CommRing F] :
    tableL15 F = twoDimKernelTable 1 0 1 1 0 1 := rfl
theorem tableL16_def {F : Type*} [CommRing F] (β γ : F) :
    tableL16 β γ = twoDimKernelTable 1 0 0 1 β γ := rfl

end CanonicalTables

/-! ### Non-Lie checks and characteristic submodules for `StdLeibniz3` -/

section CharacteristicSubmodules

open StdLeibniz3

variable {F : Type*} [CommRing F]

/-- Every nilpotent type `nilpTable 1 c01 c10 c11` has nonzero Leibniz kernel over any nontrivial
commutative ring `F` (covering `L₁`, `L₂`, `L₃`, `L₄`, `L₅`, `L₆`). -/
theorem leibnizKernel_nilpTable_ne_bot [Nontrivial F] (c01 c10 c11 : F) :
    leibnizKernel F (StdLeibniz3 (nilpTable 1 c01 c10 c11)) ≠ ⊥ := by
  rw [ne_eq, leibnizKernel_eq_bot_iff, not_forall]
  refine ⟨stdBasis (nilpTable 1 c01 c10 c11) 0, fun h ↦ ?_⟩
  have hc := congrArg (fun x : StdLeibniz3 _ ↦ x.coords 2) h
  rw [lie_stdBasis, sum_smul_stdBasis_coords] at hc
  simp at hc

/-- Every `twoDimKernelTable 1 0 m11 m12 m21 m22` has nonzero Leibniz kernel over any nontrivial
commutative ring `F` (covering `L₁₂`, `L₁₃`, `L₁₄`, `L₁₅`, `L₁₆`). -/
theorem leibnizKernel_twoDimKernelTable_ne_bot [Nontrivial F] (m11 m12 m21 m22 : F) :
    leibnizKernel F (StdLeibniz3 (twoDimKernelTable 1 0 m11 m12 m21 m22)) ≠ ⊥ := by
  rw [ne_eq, leibnizKernel_eq_bot_iff, not_forall]
  refine ⟨stdBasis (twoDimKernelTable 1 0 m11 m12 m21 m22) 0, fun h ↦ ?_⟩
  have hc := congrArg (fun x : StdLeibniz3 _ ↦ x.coords 1) h
  rw [lie_stdBasis, sum_smul_stdBasis_coords] at hc
  simp at hc

/-- Every `oneDimKernelTable` with `c00 = 1` or `c11 = 1` has nonzero Leibniz kernel over any
nontrivial commutative ring `F` (covering `L₇`, `L₈`, `L₉`, `L₁₀`, `L₁₁`). -/
theorem leibnizKernel_oneDimKernelTable_ne_bot [Nontrivial F] {u c00 c01 c10 c11 r : F}
    {hm : u * (c01 + c10) = r * c10} {hs : (2 * u - r) * c11 = 0}
    (h01 : c00 = 1 ∨ c11 = 1) :
    leibnizKernel F (StdLeibniz3 (oneDimKernelTable u c00 c01 c10 c11 r hm hs)) ≠ ⊥ := by
  rw [ne_eq, leibnizKernel_eq_bot_iff, not_forall]
  rcases h01 with rfl | rfl
  · refine ⟨stdBasis _ 0, fun h ↦ ?_⟩
    have hc := congrArg (fun x : StdLeibniz3 _ ↦ x.coords 2) h
    rw [lie_stdBasis, sum_smul_stdBasis_coords] at hc
    simp at hc
  · refine ⟨stdBasis _ 1, fun h ↦ ?_⟩
    have hc := congrArg (fun x : StdLeibniz3 _ ↦ x.coords 2) h
    rw [lie_stdBasis, sum_smul_stdBasis_coords] at hc
    simp at hc

/-- **Lemma (`lem:invariant`)**: Every derivation `d` of a left Leibniz algebra `L` preserves the
Leibniz kernel, the derived ideal `[L, L]`, the left center, the right center, and the
two-sided center of `L`. -/
theorem invariant_characteristic_submodules {L : Type*} [LeftLeibnizRing L]
    [LeftLeibnizAlgebra F L] (d : derivationLieAlgebra F L) :
    Submodule.map (d : Module.End F L) (leibnizKernel F L) ≤ leibnizKernel F L ∧
      Submodule.map (d : Module.End F L) (derivedIdeal F L).toSubmodule ≤
        (derivedIdeal F L).toSubmodule ∧
      Submodule.map (d : Module.End F L) (leftCenter F L).toSubmodule ≤
        (leftCenter F L).toSubmodule ∧
      Submodule.map (d : Module.End F L) (rightCenter F L).toSubmodule ≤
        (rightCenter F L).toSubmodule ∧
      Submodule.map (d : Module.End F L) (center F L).toSubmodule ≤
        (center F L).toSubmodule :=
  ⟨derivationLieAlgebra.map_leibnizKernel_le d, derivationLieAlgebra.map_derivedIdeal_le d,
    derivationLieAlgebra.map_leftCenter_le d, derivationLieAlgebra.map_rightCenter_le d,
    derivationLieAlgebra.map_center_le d⟩

end CharacteristicSubmodules

/-! ### Parameterized basis recognition and Lie-algebra splitting helpers -/

section DerivationHelpers

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type*} [CommRing F]

/-- Linear equivalence between `S : LieSubalgebra F (Matrix (Fin 3) (Fin 3) F)` and `Fin k → F`
from a linear parameterization `param` and right-inverse coordinate projection `coord`. -/
def subalgebraLinearEquivOfParam {k : ℕ}
    (S : LieSubalgebra F (Matrix (Fin 3) (Fin 3) F))
    (param : (Fin k → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F)
    (coord : Matrix (Fin 3) (Fin 3) F →ₗ[F] (Fin k → F))
    (hmem : ∀ c : Fin k → F, param c ∈ S)
    (hleft : ∀ c : Fin k → F, coord (param c) = c)
    (hright : ∀ M ∈ S, param (coord M) = M) :
    ↥S ≃ₗ[F] (Fin k → F) where
  toFun M := coord M.1
  invFun c := ⟨param c, hmem c⟩
  map_add' _ _ := map_add coord _ _
  map_smul' _ _ := map_smul coord _ _
  left_inv M := Subtype.ext (hright M.1 M.2)
  right_inv c := hleft c

/-- Explicit basis of `derivationLieAlgebra F (StdLeibniz3 T)` from a parameterized description of
the matrix image `(derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range`. -/
noncomputable def derivationBasisOfParam {k : ℕ} {T : LeibnizTable3 F}
    (param : (Fin k → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F)
    (coord : Matrix (Fin 3) (Fin 3) F →ₗ[F] (Fin k → F))
    (hmem : ∀ c : Fin k → F,
      param c ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range)
    (hleft : ∀ c : Fin k → F, coord (param c) = c)
    (hright : ∀ M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range,
      param (coord M) = M) :
    Module.Basis (Fin k) F (derivationLieAlgebra F (StdLeibniz3 T)) :=
  let eD := derivationLieAlgebra.equivRangeToMatrixHom (StdLeibniz3.stdBasis T)
  let eL : derivationLieAlgebra F (StdLeibniz3 T) ≃ₗ[F] (Fin k → F) :=
    eD.toLinearEquiv.trans (subalgebraLinearEquivOfParam _ param coord hmem hleft hright)
  Module.Basis.ofEquivFun eL

@[simp] theorem toMatrixHom_derivationBasisOfParam {k : ℕ} {T : LeibnizTable3 F}
    (param : (Fin k → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F)
    (coord : Matrix (Fin 3) (Fin 3) F →ₗ[F] (Fin k → F))
    (hmem : ∀ c : Fin k → F,
      param c ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range)
    (hleft : ∀ c : Fin k → F, coord (param c) = c)
    (hright : ∀ M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range,
      param (coord M) = M)
    (i : Fin k) :
    derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)
      (derivationBasisOfParam param coord hmem hleft hright i) = param (Pi.single i 1) := by
  let eD := derivationLieAlgebra.equivRangeToMatrixHom (StdLeibniz3.stdBasis T)
  let eL : derivationLieAlgebra F (StdLeibniz3 T) ≃ₗ[F] (Fin k → F) :=
    eD.toLinearEquiv.trans (subalgebraLinearEquivOfParam _ param coord hmem hleft hright)
  change ((eD (Module.Basis.ofEquivFun eL i) :
      ↥(derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range) :
    Matrix (Fin 3) (Fin 3) F) = param (Pi.single i 1)
  rw [Module.Basis.coe_ofEquivFun]
  have hb := (eD (eL.symm (Pi.single i 1))).2
  rw [← hright _ hb]
  congr 1
  exact eL.apply_symm_apply (Pi.single i 1)

/-- Equality of derivations in `derivationLieAlgebra F (StdLeibniz3 T)` via equality of their
matrices under `toMatrixHom (StdLeibniz3.stdBasis T)`. -/
theorem toMatrixHom_eq_iff (T : LeibnizTable3 F)
    (D E : derivationLieAlgebra F (StdLeibniz3 T)) :
    derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T) D =
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T) E ↔ D = E :=
  (derivationLieAlgebra.toMatrixHom_injective (StdLeibniz3.stdBasis T)).eq_iff

/-- Dimension of `derivationLieAlgebra F (StdLeibniz3 T)` determined by a `k`-parameter linear
matrix realization. -/
theorem finrank_derivation_eq_of_param [StrongRankCondition F] {k : ℕ} {T : LeibnizTable3 F}
    (param : (Fin k → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F)
    (coord : Matrix (Fin 3) (Fin 3) F →ₗ[F] (Fin k → F))
    (hmem : ∀ c : Fin k → F,
      param c ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range)
    (hleft : ∀ c : Fin k → F, coord (param c) = c)
    (hright : ∀ M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range,
      param (coord M) = M) :
    Module.finrank F (derivationLieAlgebra F (StdLeibniz3 T)) = k := by
  rw [Module.finrank_eq_card_basis (derivationBasisOfParam param coord hmem hleft hright),
    Fintype.card_fin]

/-- Complementarity of the spans of two complementary subsets `s, t : Set ι` of a basis `b`. -/
theorem isCompl_span_basisSubset {ι L : Type*} [AddCommGroup L] [Module F L]
    (b : Module.Basis ι F L) {s t : Set ι} (hst : IsCompl s t) :
    IsCompl (Submodule.span F (b '' s)) (Submodule.span F (b '' t)) :=
  b.linearIndependent.isCompl_span_image b.span_eq hst

/-- A Lie algebra decomposed linearly by two complementary Lie ideals is isomorphic to their
direct product `↥I × ↥J`. -/
noncomputable def prodEquivOfIsCompl {L : Type*} [LieRing L] [LieAlgebra F L]
    (I J : LieIdeal F L) (h : IsCompl I.toSubmodule J.toSubmodule) :
    L ≃ₗ⁅F⁆ ↥I × ↥J :=
  LieEquiv.symm
    { toLieHom :=
        { toLinearMap := (Submodule.prodEquivOfIsCompl I.toSubmodule J.toSubmodule h).toLinearMap
          map_lie' := by
            rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
            change (⁅(x₁ : L), (x₂ : L)⁆ + ⁅(y₁ : L), (y₂ : L)⁆ : L) =
              ⁅(x₁ : L) + (y₁ : L), (x₂ : L) + (y₂ : L)⁆
            have h12 : ⁅(x₁ : L), (y₂ : L)⁆ = 0 := by
              have hm : ⁅(x₁ : L), (y₂ : L)⁆ ∈ I.toSubmodule ⊓ J.toSubmodule :=
                ⟨_root_.lie_mem_left F L I x₁ y₂ x₁.2, _root_.lie_mem_right F L J x₁ y₂ y₂.2⟩
              rwa [h.inf_eq_bot, Submodule.mem_bot] at hm
            have h21 : ⁅(y₁ : L), (x₂ : L)⁆ = 0 := by
              have hm : ⁅(y₁ : L), (x₂ : L)⁆ ∈ I.toSubmodule ⊓ J.toSubmodule :=
                ⟨_root_.lie_mem_right F L I y₁ x₂ x₂.2, _root_.lie_mem_left F L J y₁ x₂ y₁.2⟩
              rwa [h.inf_eq_bot, Submodule.mem_bot] at hm
            rw [add_lie, lie_add, lie_add, h12, h21]
            abel }
      invFun := (Submodule.prodEquivOfIsCompl I.toSubmodule J.toSubmodule h).symm
      left_inv := (Submodule.prodEquivOfIsCompl I.toSubmodule J.toSubmodule h).left_inv
      right_inv := (Submodule.prodEquivOfIsCompl I.toSubmodule J.toSubmodule h).right_inv }

@[simp] theorem prodEquivOfIsCompl_symm_apply {L : Type*} [LieRing L] [LieAlgebra F L]
    (I J : LieIdeal F L) (h : IsCompl I.toSubmodule J.toSubmodule) (p : ↥I × ↥J) :
    (prodEquivOfIsCompl I J h).symm p = (p.1 : L) + (p.2 : L) := rfl

@[simp] theorem prodEquivOfIsCompl_apply_add {L : Type*} [LieRing L] [LieAlgebra F L]
    (I J : LieIdeal F L) (h : IsCompl I.toSubmodule J.toSubmodule) (x : ↥I) (y : ↥J) :
    prodEquivOfIsCompl I J h ((x : L) + (y : L)) = (x, y) := by
  rw [← prodEquivOfIsCompl_symm_apply I J h (x, y), LieEquiv.apply_symm_apply]

/-- Construct a `LieEquiv` between two Lie algebras from bases with matching brackets. -/
noncomputable def lieEquivOfBasis {ι L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra F L₁]
    [LieRing L₂] [LieAlgebra F L₂] (b₁ : Module.Basis ι F L₁) (b₂ : Module.Basis ι F L₂)
    (hb : ∀ i j : ι, (b₁.equiv b₂ (Equiv.refl ι)) ⁅b₁ i, b₁ j⁆ = ⁅b₂ i, b₂ j⁆) :
    L₁ ≃ₗ⁅F⁆ L₂ :=
  let e := b₁.equiv b₂ (Equiv.refl ι)
  { toLieHom :=
      { toLinearMap := e.toLinearMap
        map_lie' := fun {x y} ↦ by
          let lhs : L₁ →ₗ[F] L₁ →ₗ[F] L₂ :=
            (LinearMap.llcomp F L₁ L₁ L₂ e.toLinearMap).comp (bracketBil F L₁)
          let rhs : L₁ →ₗ[F] L₁ →ₗ[F] L₂ :=
            ((bracketBil F L₂).comp e.toLinearMap).compl₂ e.toLinearMap
          have heq : lhs = rhs := by
            refine b₁.ext fun i ↦ b₁.ext fun j ↦ ?_
            simpa [lhs, rhs, e] using hb i j
          exact DFunLike.congr_fun (DFunLike.congr_fun heq x) y }
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv }

/-- Construct a `LieIdeal F L` from a submodule `W` once closure under left bracketing with a
basis `b` is verified. -/
def lieIdealOfBasis {ι L : Type*} [LieRing L] [LieAlgebra F L]
    (b : Module.Basis ι F L) (W : Submodule F L)
    (hW : ∀ (i : ι) (y : L), y ∈ W → ⁅b i, y⁆ ∈ W) :
    LieIdeal F L where
  toSubmodule := W
  lie_mem := by
    intro x y hy
    have hx : x ∈ Submodule.span F (Set.range b) := by rw [b.span_eq]; trivial
    refine Submodule.span_induction (p := fun a _ ↦ ⁅a, y⁆ ∈ W) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩; exact hW i y hy
    · simp
    · intro _ _ _ _ ha hb; rw [add_lie]; exact W.add_mem ha hb
    · intro r _ _ ha; rw [smul_lie]; exact W.smul_mem r ha

/-- Construct a `LieIdeal F L` with carrier `Submodule.span F t` from closure under left
bracketing by basis vectors `b i` on generators `y ∈ t`. -/
def lieIdealOfSpan {ι L : Type*} [LieRing L] [LieAlgebra F L]
    (b : Module.Basis ι F L) (t : Set L)
    (ht : ∀ (i : ι), ∀ y ∈ t, ⁅b i, y⁆ ∈ Submodule.span F t) :
    LieIdeal F L :=
  lieIdealOfBasis b (Submodule.span F t) fun i y hy ↦ by
    refine Submodule.span_induction (p := fun z _ ↦ ⁅b i, z⁆ ∈ Submodule.span F t) ?_ ?_ ?_ ?_ hy
    · intro v hv; exact ht i v hv
    · simp
    · intro _ _ _ _ ha hb; rw [lie_add]; exact Submodule.add_mem _ ha hb
    · intro r _ _ ha; rw [lie_smul]; exact Submodule.smul_mem _ r ha

/-- Construct a `LieSubalgebra F L` from a submodule `Submodule.span F s` once closure on `s` is
verified. -/
def lieSubalgebraOfSpan {L : Type*} [LieRing L] [LieAlgebra F L]
    (s : Set L) (h : ∀ x ∈ s, ∀ y ∈ s, ⁅x, y⁆ ∈ Submodule.span F s) :
    LieSubalgebra F L where
  toSubmodule := Submodule.span F s
  lie_mem' := by
    intro x y hx hy
    refine Submodule.span_induction (p := fun a _ ↦ ⁅a, y⁆ ∈ Submodule.span F s) ?_ ?_ ?_ ?_ hx
    · intro u hu
      refine Submodule.span_induction
        (p := fun b _ ↦ ⁅u, b⁆ ∈ Submodule.span F s) ?_ ?_ ?_ ?_ hy
      · intro v hv; exact h u hu v hv
      · simp
      · intro _ _ _ _ hb hc; rw [lie_add]; exact Submodule.add_mem _ hb hc
      · intro r _ _ hb; rw [lie_smul]; exact Submodule.smul_mem _ r hb
    · simp
    · intro _ _ _ _ ha hb; rw [add_lie]; exact Submodule.add_mem _ ha hb
    · intro r _ _ ha; rw [smul_lie]; exact Submodule.smul_mem _ r ha

/-- Check `IsLieAbelian` on a `LieSubalgebra` whose underlying submodule is `Submodule.span F s`
from pairwise vanishing brackets on `s`. -/
theorem isLieAbelian_of_span {L : Type*} [LieRing L] [LieAlgebra F L]
    (H : LieSubalgebra F L) (s : Set L) (hs : H.toSubmodule = Submodule.span F s)
    (hcomm : ∀ x ∈ s, ∀ y ∈ s, ⁅x, y⁆ = 0) :
    IsLieAbelian H := by
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ?_⟩
  have hx' : x ∈ Submodule.span F s := hs ▸ hx
  have hy' : y ∈ Submodule.span F s := hs ▸ hy
  change ⁅x, y⁆ = 0
  refine Submodule.span_induction (p := fun a _ ↦ ⁅a, y⁆ = 0) ?_ (by simp) ?_ ?_ hx'
  · intro u hu
    refine Submodule.span_induction (p := fun b _ ↦ ⁅u, b⁆ = 0) ?_ (by simp) ?_ ?_ hy'
    · intro v hv; exact hcomm u hu v hv
    · intro _ _ _ _ hb hc; rw [lie_add, hb, hc, add_zero]
    · intro r _ _ hb; rw [lie_smul, hb, smul_zero]
  · intro _ _ _ _ ha hb; rw [add_lie, ha, hb, add_zero]
  · intro r _ _ ha; rw [smul_lie, ha, smul_zero]

/-- An element `z` of `L` lies in `LieAlgebra.center F L` iff it commutes with every basis
element `b i`. -/
theorem mem_lieCenter_of_basis {ι L : Type*} [LieRing L] [LieAlgebra F L]
    (b : Module.Basis ι F L) {z : L} (hz : ∀ i : ι, ⁅b i, z⁆ = 0) :
    z ∈ LieAlgebra.center F L := by
  rw [LieModule.mem_maxTrivSubmodule]
  intro x
  have hx : x ∈ Submodule.span F (Set.range b) := by rw [b.span_eq]; trivial
  refine Submodule.span_induction (p := fun a _ ↦ ⁅a, z⁆ = 0) ?_ (by simp) ?_ ?_ hx
  · rintro _ ⟨i, rfl⟩; exact hz i
  · intro _ _ _ _ ha hb; rw [add_lie, ha, hb, add_zero]
  · intro r _ _ ha; rw [smul_lie, ha, smul_zero]

end DerivationHelpers

end Papers.arxiv_2609_24323.Leibniz3D
