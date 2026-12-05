module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Wembe, Usman Ali, Torsten Meier, Sina
   Ober-Blöbaum, "Cayley Commutator-free Methods for Krotov-Type Algorithms in Quantum Optimal
   Control", arXiv:2603.11697, https://arxiv.org/abs/2603.11697. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.Cayley

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.NoncommRing

/-!
# Quadratic Matrix Lie Groups, Cayley Transforms, and the Cayley–Magnus ODE

This module formalizes the geometric Lie-group and Cayley-transform foundations used throughout
Boris Wembe, Usman Ali, Torsten Meier, and Sina Ober-Blöbaum, *Cayley Commutator-free Methods for
Krotov-Type Algorithms in Quantum Optimal Control* (`arXiv:2603.11697`):

- Skew-Hermitian generators (`IsSkewHermitian`), quadratic matrix Lie groups (`quadraticLieGroup`),
  and their associated quadratic Lie algebras (`IsInQuadraticLieAlgebra`), specializing to the
  unitary group `Matrix.unitaryGroup` when `J = 1`.
- Both sign conventions for the matrix Cayley transform:
  `cayleyNeg B = (1 + B / 2)⁻¹ * (1 - B / 2)` (eqs. (7) and (16)) and
  `cayleyPos B = (1 - B / 2)⁻¹ * (1 + B / 2)` (Iserles convention),
  bridged directly to `Matrix.cayley` from `TauCeti.Analysis.Matrix.Cayley`.
- Unitarity, quadratic Lie group invariance, time-reversal symmetry `Cay(-B) = Cay(B)⁻¹`,
  Crank–Nicolson one-step equivalence, and exact 3rd-order Taylor/Padé remainder identities.
- The Cayley–Magnus matrix differential equation (`\label{lemma:1}`, eq. (17)) proved in both
  forward and inverse directions under `cayleyPos` as well as its dual form under `cayleyNeg`.

## Main declarations

- `IsSkewHermitian`, `quadraticLieGroup`, `IsInQuadraticLieAlgebra`: skew-Hermitian matrices,
  quadratic Lie groups `{Y | Yᴴ * J * Y = J}`, and quadratic Lie algebras
  `{A | Aᴴ * J + J * A = 0}`.
- `cayleyNeg`, `cayleyPos`: Cayley transforms `(1 ± B / 2)⁻¹ * (1 ∓ B / 2)`.
- `IsSkewHermitian.cayleyNeg_mem_unitaryGroup`, `cayleyNeg_mem_quadraticLieGroup`: unitarity and
  quadratic Lie group invariance of the Cayley transform.
- `crankNicolson_iff_cayleyPos`, `crankNicolson_iff_cayleyNeg`: equivalence between the
  Crank–Nicolson step and the Cayley transform.
- `cayleyPos_sub_taylor3`, `cayleyNeg_sub_taylor3`: exact 3rd-order Padé expansion remainders.
- `hasDerivAt_cayleyPos_ode`, `eq_cayleyPos_deriv_of_hasDerivAt`, `hasDerivAt_cayleyNeg_ode`:
  the Cayley–Magnus matrix differential equation.

## Source correspondence

- `\label{sec:CFC-linear}`, eq. (6)–(7): `IsSkewHermitian`, `isSkewHermitian_neg_I_smul_iff`,
  `cayleyNeg`, `IsSkewHermitian.cayleyNeg_mem_unitaryGroup`, `cayleyNeg_mul_cayleyNeg_neg`,
  `crankNicolson_iff_cayleyPos`, `crankNicolson_iff_cayleyNeg`.
- `\label{sec:CFC-nonlinear}`, eq. (12): `quadraticLieGroup`, `IsInQuadraticLieAlgebra`,
  `cayleyNeg_mem_quadraticLieGroup`, `cayleyPos_mem_quadraticLieGroup`.
- `\label{sec:Cayley-Magnus}`, eq. (16)–(17): `cayleyPos`,
  `hasDerivAt_cayleyPos_ode`, `eq_cayleyPos_deriv_of_hasDerivAt`,
  `eq_cayleyNeg_deriv_of_hasDerivAt`.

## Formalization Notes

Lemma 1 (`\label{lemma:1}`, eq. (17)) states `Ω' = A - (1/2)[Ω, A] - (1/4) Ω A Ω` for
`ψ(t) = Cay(Ω(t)) ψ₀` solving `ψ' = A ψ`, which holds for `cayleyPos Ω = (1 - Ω/2)⁻¹ (1 + Ω/2)`
(`hasDerivAt_cayleyPos_ode`), whereas eqs. (7) and (16) write `Cay(Ω) = (1 + Ω/2)⁻¹ (1 - Ω/2)`
(`cayleyNeg`), for which `Ω' = -A - (1/2)[Ω, A] + (1/4) Ω A Ω` (`eq_cayleyNeg_deriv_of_hasDerivAt`).
See `Papers/arxiv_2603_11697/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Complex Matrix Filter
open scoped Topology

namespace Papers.arxiv_2603_11697

section SkewHermitianAndQuadraticLie

variable {n : Type*}

/-- A complex square matrix `A` is **skew-Hermitian** if `Aᴴ = -A` (`\label{sec:CFC-linear}`,
eq. (6)). -/
def IsSkewHermitian (A : Matrix n n ℂ) : Prop :=
  Aᴴ = -A

/-- Definitional unfolding of `IsSkewHermitian`. -/
lemma isSkewHermitian_def (A : Matrix n n ℂ) : IsSkewHermitian A = (Aᴴ = -A) :=
  rfl

/-- Characterization of `IsSkewHermitian`. -/
@[simp, grind =]
lemma isSkewHermitian_iff {A : Matrix n n ℂ} : IsSkewHermitian A ↔ Aᴴ = -A :=
  Iff.rfl

/-- The zero matrix is skew-Hermitian. -/
lemma isSkewHermitian_zero : IsSkewHermitian (0 : Matrix n n ℂ) := by
  simp [IsSkewHermitian]

/-- Negation preserves skew-Hermitian matrices. -/
lemma IsSkewHermitian.neg {A : Matrix n n ℂ} (hA : IsSkewHermitian A) : IsSkewHermitian (-A) := by
  rw [isSkewHermitian_iff] at hA ⊢
  rw [conjTranspose_neg, hA]

/-- Addition preserves skew-Hermitian matrices. -/
lemma IsSkewHermitian.add {A B : Matrix n n ℂ}
    (hA : IsSkewHermitian A) (hB : IsSkewHermitian B) : IsSkewHermitian (A + B) := by
  rw [isSkewHermitian_iff] at hA hB ⊢
  rw [conjTranspose_add, hA, hB, neg_add]

/-- Subtraction preserves skew-Hermitian matrices. -/
lemma IsSkewHermitian.sub {A B : Matrix n n ℂ}
    (hA : IsSkewHermitian A) (hB : IsSkewHermitian B) : IsSkewHermitian (A - B) := by
  rw [sub_eq_add_neg]
  exact hA.add hB.neg

/-- Real scalar multiplication preserves skew-Hermitian matrices. -/
lemma IsSkewHermitian.smul_real {A : Matrix n n ℂ} (hA : IsSkewHermitian A) (r : ℝ) :
    IsSkewHermitian ((r : ℂ) • A) := by
  rw [isSkewHermitian_iff] at hA ⊢
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA, smul_neg]

/-- `(-i) • H` is skew-Hermitian if and only if `H` is Hermitian (`\label{sec:CFC-linear}`,
eq. (6): `A(t)† = -A(t) = -i H(t)`). -/
theorem isSkewHermitian_neg_I_smul_iff (H : Matrix n n ℂ) :
    IsSkewHermitian ((-Complex.I) • H) ↔ H.IsHermitian := by
  rw [isSkewHermitian_iff, Matrix.IsHermitian, conjTranspose_smul, Complex.star_def,
    map_neg, Complex.conj_I, neg_neg, neg_smul]
  constructor
  · intro h
    have h1 := congrArg (fun M ↦ Complex.I • M) h
    simp only [smul_smul, I_mul_I, neg_neg, neg_one_smul] at h1
    exact neg_inj.mp h1
  · intro h
    rw [h, neg_neg]

/-- If `A` is skew-Hermitian, then `i • A` is Hermitian. -/
theorem IsSkewHermitian.isHermitian_I_smul {A : Matrix n n ℂ} (hA : IsSkewHermitian A) :
    (Complex.I • A).IsHermitian := by
  rw [isSkewHermitian_iff] at hA
  rw [Matrix.IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_I, hA,
    neg_smul, smul_neg, neg_neg]

/-- If `A` is skew-Hermitian, then `(-i) • A` is Hermitian. -/
theorem IsSkewHermitian.isHermitian_neg_I_smul {A : Matrix n n ℂ} (hA : IsSkewHermitian A) :
    ((-Complex.I) • A).IsHermitian := by
  rw [neg_smul]
  exact hA.isHermitian_I_smul.neg

variable [Fintype n]

/-- The Lie bracket `[A, B] = A * B - B * A` of two skew-Hermitian matrices is skew-Hermitian. -/
lemma IsSkewHermitian.commutator {A B : Matrix n n ℂ}
    (hA : IsSkewHermitian A) (hB : IsSkewHermitian B) :
    IsSkewHermitian (A * B - B * A) := by
  rw [isSkewHermitian_iff] at hA hB ⊢
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hA, hB]
  simp [sub_eq_add_neg]

/-- Symmetrized triple product `X * A * Y + Y * A * X` of skew-Hermitian matrices is
skew-Hermitian. -/
lemma IsSkewHermitian.triple_symm {X Y A : Matrix n n ℂ}
    (hX : IsSkewHermitian X) (hY : IsSkewHermitian Y) (hA : IsSkewHermitian A) :
    IsSkewHermitian (X * A * Y + Y * A * X) := by
  rw [isSkewHermitian_iff] at hX hY hA ⊢
  rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_mul, hX, hY, hA]
  simp only [neg_mul, mul_neg, neg_neg]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, add_comm, neg_add]

/-- The quadratic product `X * A * X` of skew-Hermitian matrices `X` and `A` is skew-Hermitian. -/
lemma IsSkewHermitian.triple_self {X A : Matrix n n ℂ}
    (hX : IsSkewHermitian X) (hA : IsSkewHermitian A) :
    IsSkewHermitian (X * A * X) := by
  rw [isSkewHermitian_iff] at hX hA ⊢
  rw [conjTranspose_mul, conjTranspose_mul, hX, hA]
  simp [Matrix.mul_assoc]

/-- Membership in the **quadratic Lie algebra** `𝔤(J) = {A ∈ Mat_{n×n}(ℂ) | Aᴴ J + J A = 0}`
associated with `quadraticLieGroup J` (`\label{sec:CFC-nonlinear}`, eq. (12)). -/
def IsInQuadraticLieAlgebra (J A : Matrix n n ℂ) : Prop :=
  Aᴴ * J + J * A = 0

/-- Definitional unfolding of `IsInQuadraticLieAlgebra`. -/
lemma isInQuadraticLieAlgebra_def (J A : Matrix n n ℂ) :
    IsInQuadraticLieAlgebra J A = (Aᴴ * J + J * A = 0) :=
  rfl

/-- Characterization of `IsInQuadraticLieAlgebra`. -/
@[simp, grind =]
lemma isInQuadraticLieAlgebra_iff {J A : Matrix n n ℂ} :
    IsInQuadraticLieAlgebra J A ↔ Aᴴ * J + J * A = 0 :=
  Iff.rfl

/-- Zero belongs to `𝔤(J)`. -/
lemma isInQuadraticLieAlgebra_zero (J : Matrix n n ℂ) : IsInQuadraticLieAlgebra J 0 := by
  simp [IsInQuadraticLieAlgebra]

/-- Negation preserves `𝔤(J)`. -/
lemma IsInQuadraticLieAlgebra.neg {J A : Matrix n n ℂ}
    (hA : IsInQuadraticLieAlgebra J A) : IsInQuadraticLieAlgebra J (-A) := by
  simp only [isInQuadraticLieAlgebra_iff, conjTranspose_neg, neg_mul, mul_neg] at hA ⊢
  rw [← neg_add, hA, neg_zero]

/-- Addition preserves `𝔤(J)`. -/
lemma IsInQuadraticLieAlgebra.add {J A B : Matrix n n ℂ}
    (hA : IsInQuadraticLieAlgebra J A) (hB : IsInQuadraticLieAlgebra J B) :
    IsInQuadraticLieAlgebra J (A + B) := by
  simp only [isInQuadraticLieAlgebra_iff, conjTranspose_add, add_mul, mul_add] at hA hB ⊢
  calc Aᴴ * J + Bᴴ * J + (J * A + J * B)
      = (Aᴴ * J + J * A) + (Bᴴ * J + J * B) := by abel
    _ = 0 := by rw [hA, hB, add_zero]

/-- Subtraction preserves `𝔤(J)`. -/
lemma IsInQuadraticLieAlgebra.sub {J A B : Matrix n n ℂ}
    (hA : IsInQuadraticLieAlgebra J A) (hB : IsInQuadraticLieAlgebra J B) :
    IsInQuadraticLieAlgebra J (A - B) := by
  rw [sub_eq_add_neg]
  exact hA.add hB.neg

/-- Real scalar multiplication preserves `𝔤(J)`. -/
lemma IsInQuadraticLieAlgebra.smul_real {J A : Matrix n n ℂ}
    (hA : IsInQuadraticLieAlgebra J A) (r : ℝ) :
    IsInQuadraticLieAlgebra J ((r : ℂ) • A) := by
  simp only [isInQuadraticLieAlgebra_iff, conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm] at hA ⊢
  rw [← smul_add, hA, smul_zero]

/-- The Lie bracket `[A, B] = A * B - B * A` of elements in `𝔤(J)` belongs to `𝔤(J)`. -/
lemma IsInQuadraticLieAlgebra.commutator {J A B : Matrix n n ℂ}
    (hA : IsInQuadraticLieAlgebra J A) (hB : IsInQuadraticLieAlgebra J B) :
    IsInQuadraticLieAlgebra J (A * B - B * A) := by
  have hA' : Aᴴ * J = -(J * A) := eq_neg_of_add_eq_zero_left hA
  have hB' : Bᴴ * J = -(J * B) := eq_neg_of_add_eq_zero_left hB
  rw [isInQuadraticLieAlgebra_iff, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
    sub_mul, mul_sub]
  have h1 : Bᴴ * Aᴴ * J = J * B * A := by
    rw [Matrix.mul_assoc Bᴴ Aᴴ J, hA', mul_neg, ← Matrix.mul_assoc Bᴴ J A, hB', neg_mul, neg_neg]
  have h2 : Aᴴ * Bᴴ * J = J * A * B := by
    rw [Matrix.mul_assoc Aᴴ Bᴴ J, hB', mul_neg, ← Matrix.mul_assoc Aᴴ J B, hA', neg_mul, neg_neg]
  rw [h1, h2]
  noncomm_ring

variable [DecidableEq n]

/-- The cube `X ^ 3` of a skew-Hermitian matrix is skew-Hermitian. -/
lemma IsSkewHermitian.pow_three {X : Matrix n n ℂ} (hX : IsSkewHermitian X) :
    IsSkewHermitian (X ^ 3) := by
  have h3 : X ^ 3 = X * X * X := by
    rw [pow_succ, pow_two, Matrix.mul_assoc]
  rw [h3]
  exact hX.triple_self hX

/-- The **quadratic matrix Lie group** `G(J) = {Y ∈ Mat_{n×n}(ℂ) | Yᴴ J Y = J}` preserving a
sesquilinear form `J` (`\label{sec:CFC-nonlinear}`, eq. (12)). For `J = 1`, this coincides with
`Matrix.unitaryGroup n ℂ`. -/
def quadraticLieGroup (J : Matrix n n ℂ) : Submonoid (Matrix n n ℂ) where
  carrier := {Y | Yᴴ * J * Y = J}
  one_mem' := by simp
  mul_mem' {X Y} hX hY := by
    change (X * Y)ᴴ * J * (X * Y) = J
    calc (X * Y)ᴴ * J * (X * Y)
        = Yᴴ * (Xᴴ * J * X) * Y := by simp [conjTranspose_mul, Matrix.mul_assoc]
      _ = Yᴴ * J * Y := by rw [hX]
      _ = J := hY

/-- Membership characterization for `quadraticLieGroup J`. -/
@[simp, grind =]
lemma mem_quadraticLieGroup_iff {J Y : Matrix n n ℂ} :
    Y ∈ quadraticLieGroup J ↔ Yᴴ * J * Y = J :=
  Iff.rfl

/-- For `J = 1`, `quadraticLieGroup 1` equals `Matrix.unitaryGroup n ℂ`. -/
theorem quadraticLieGroup_one_eq_unitaryGroup :
    quadraticLieGroup (1 : Matrix n n ℂ) = Matrix.unitaryGroup n ℂ := by
  ext Y
  simp [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]

/-- For `J = 1`, `IsInQuadraticLieAlgebra 1 A` is equivalent to `IsSkewHermitian A`. -/
theorem isInQuadraticLieAlgebra_one_iff {A : Matrix n n ℂ} :
    IsInQuadraticLieAlgebra (1 : Matrix n n ℂ) A ↔ IsSkewHermitian A := by
  simp [IsInQuadraticLieAlgebra, IsSkewHermitian, add_eq_zero_iff_eq_neg]

end SkewHermitianAndQuadraticLie

section CayleyTransforms

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The **Cayley transform** `Cay(B) = (I + (1 / 2) B)⁻¹ (I - (1 / 2) B)` as defined in eqs. (7)
and (16). -/
noncomputable def cayleyNeg (B : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 + (1 / 2 : ℂ) • B)⁻¹ * (1 - (1 / 2 : ℂ) • B)

/-- The **positive-sign Cayley transform** `Cay₊(B) = (I - (1 / 2) B)⁻¹ (I + (1 / 2) B)`
(Iserles convention), satisfying the Cayley–Magnus ODE (`\label{lemma:1}`, eq. (17)). -/
noncomputable def cayleyPos (B : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 - (1 / 2 : ℂ) • B)⁻¹ * (1 + (1 / 2 : ℂ) • B)

/-- Definitional unfolding of `cayleyNeg`. -/
lemma cayleyNeg_def (B : Matrix n n ℂ) :
    cayleyNeg B = (1 + (1 / 2 : ℂ) • B)⁻¹ * (1 - (1 / 2 : ℂ) • B) :=
  rfl

/-- Definitional unfolding of `cayleyPos`. -/
lemma cayleyPos_def (B : Matrix n n ℂ) :
    cayleyPos B = (1 - (1 / 2 : ℂ) • B)⁻¹ * (1 + (1 / 2 : ℂ) • B) :=
  rfl

/-- `cayleyNeg 0 = 1`. -/
@[simp]
lemma cayleyNeg_zero : cayleyNeg (0 : Matrix n n ℂ) = 1 := by
  simp [cayleyNeg]

/-- `cayleyPos 0 = 1`. -/
@[simp]
lemma cayleyPos_zero : cayleyPos (0 : Matrix n n ℂ) = 1 := by
  simp [cayleyPos]

/-- Negating the argument exchanges `cayleyNeg` and `cayleyPos`. -/
lemma cayleyNeg_neg (B : Matrix n n ℂ) : cayleyNeg (-B) = cayleyPos B := by
  simp [cayleyNeg, cayleyPos, smul_neg, sub_eq_add_neg]

/-- Negating the argument exchanges `cayleyPos` and `cayleyNeg`. -/
lemma cayleyPos_neg (B : Matrix n n ℂ) : cayleyPos (-B) = cayleyNeg B := by
  simp [cayleyNeg, cayleyPos, smul_neg, sub_eq_add_neg]

/-- The factors `1 + (1 / 2) • B` and `1 - (1 / 2) • B` commute. -/
lemma commute_one_add_half_one_sub_half (B : Matrix n n ℂ) :
    Commute (1 + (1 / 2 : ℂ) • B) (1 - (1 / 2 : ℂ) • B) := by
  unfold Commute SemiconjBy
  simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one,
    smul_mul_assoc, mul_smul_comm]
  module

/-- Right-inverse factorization `(1 - (1 / 2) • B) * (1 + (1 / 2) • B)⁻¹` of `cayleyNeg B`. -/
theorem cayleyNeg_eq_mul_inv {B : Matrix n n ℂ}
    (hB : IsUnit (1 + (1 / 2 : ℂ) • B).det) :
    cayleyNeg B = (1 - (1 / 2 : ℂ) • B) * (1 + (1 / 2 : ℂ) • B)⁻¹ := by
  have hcomm := (commute_one_add_half_one_sub_half B).eq
  calc cayleyNeg B
      = (1 + (1 / 2 : ℂ) • B)⁻¹ *
          ((1 - (1 / 2 : ℂ) • B) * ((1 + (1 / 2 : ℂ) • B) * (1 + (1 / 2 : ℂ) • B)⁻¹)) := by
        rw [cayleyNeg_def, mul_nonsing_inv _ hB, Matrix.mul_one]
    _ = (1 + (1 / 2 : ℂ) • B)⁻¹ *
          (((1 - (1 / 2 : ℂ) • B) * (1 + (1 / 2 : ℂ) • B)) * (1 + (1 / 2 : ℂ) • B)⁻¹) := by
        rw [← Matrix.mul_assoc (1 - (1 / 2 : ℂ) • B)]
    _ = ((1 + (1 / 2 : ℂ) • B)⁻¹ * (1 + (1 / 2 : ℂ) • B)) *
          ((1 - (1 / 2 : ℂ) • B) * (1 + (1 / 2 : ℂ) • B)⁻¹) := by
        rw [← hcomm]
        simp only [Matrix.mul_assoc]
    _ = (1 - (1 / 2 : ℂ) • B) * (1 + (1 / 2 : ℂ) • B)⁻¹ := by
        rw [nonsing_inv_mul _ hB, Matrix.one_mul]

/-- Right-inverse factorization `(1 + (1 / 2) • B) * (1 - (1 / 2) • B)⁻¹` of `cayleyPos B`. -/
theorem cayleyPos_eq_mul_inv {B : Matrix n n ℂ}
    (hB : IsUnit (1 - (1 / 2 : ℂ) • B).det) :
    cayleyPos B = (1 + (1 / 2 : ℂ) • B) * (1 - (1 / 2 : ℂ) • B)⁻¹ := by
  have hB' : IsUnit (1 + (1 / 2 : ℂ) • (-B)).det := by
    simpa [smul_neg, sub_eq_add_neg] using hB
  have h := cayleyNeg_eq_mul_inv (B := -B) hB'
  simpa [cayleyNeg_neg, smul_neg, sub_eq_add_neg] using h

/-- **Time-reversal symmetry** (`\label{sec:CFC-linear}`, eq. (7)):
`cayleyNeg B * cayleyNeg (-B) = 1`. -/
theorem cayleyNeg_mul_cayleyNeg_neg {B : Matrix n n ℂ}
    (hPlus : IsUnit (1 + (1 / 2 : ℂ) • B).det) (hMinus : IsUnit (1 - (1 / 2 : ℂ) • B).det) :
    cayleyNeg B * cayleyNeg (-B) = 1 := by
  rw [cayleyNeg_neg, cayleyNeg_def, cayleyPos_def]
  calc ((1 + (1 / 2 : ℂ) • B)⁻¹ * (1 - (1 / 2 : ℂ) • B)) *
        ((1 - (1 / 2 : ℂ) • B)⁻¹ * (1 + (1 / 2 : ℂ) • B))
      = (1 + (1 / 2 : ℂ) • B)⁻¹ * (((1 - (1 / 2 : ℂ) • B) * (1 - (1 / 2 : ℂ) • B)⁻¹) *
          (1 + (1 / 2 : ℂ) • B)) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [mul_nonsing_inv _ hMinus, Matrix.one_mul, nonsing_inv_mul _ hPlus]

/-- Reverse-order time-reversal symmetry `cayleyNeg (-B) * cayleyNeg B = 1`. -/
theorem cayleyNeg_neg_mul_cayleyNeg {B : Matrix n n ℂ}
    (hPlus : IsUnit (1 + (1 / 2 : ℂ) • B).det) (hMinus : IsUnit (1 - (1 / 2 : ℂ) • B).det) :
    cayleyNeg (-B) * cayleyNeg B = 1 := by
  have h := cayleyNeg_mul_cayleyNeg_neg (B := -B)
    (by simpa [smul_neg, sub_eq_add_neg] using hMinus)
    (by simpa [smul_neg, sub_eq_add_neg] using hPlus)
  simpa using h

/-- **Bridge to `TauCeti`'s `Matrix.cayley`**: for `B = (-i) • H`, `cayleyNeg ((-i) • H)` coincides
with `Matrix.cayley ((1 / 2) • H)`. -/
theorem cayleyNeg_neg_I_smul (H : Matrix n n ℂ) :
    cayleyNeg ((-Complex.I) • H) = Matrix.cayley ((1 / 2 : ℂ) • H) := by
  have h1 : 1 + (1 / 2 : ℂ) • ((-Complex.I) • H) = 1 - Complex.I • ((1 / 2 : ℂ) • H) := by
    rw [smul_smul, smul_smul, mul_comm (1 / 2 : ℂ) (-Complex.I), neg_mul, neg_smul, sub_eq_add_neg]
  have h2 : 1 - (1 / 2 : ℂ) • ((-Complex.I) • H) = 1 + Complex.I • ((1 / 2 : ℂ) • H) := by
    rw [smul_smul, smul_smul, mul_comm (1 / 2 : ℂ) (-Complex.I), neg_mul, neg_smul, sub_neg_eq_add]
  rw [cayleyNeg_def, h1, h2, Matrix.cayley_eq_inv_mul]

/-- **Bridge to `TauCeti`'s `Matrix.cayley`**: for `B = (-i) • H`, `cayleyPos ((-i) • H)` coincides
with `Matrix.cayley ((-1 / 2) • H)`. -/
theorem cayleyPos_neg_I_smul (H : Matrix n n ℂ) :
    cayleyPos ((-Complex.I) • H) = Matrix.cayley ((-1 / 2 : ℂ) • H) := by
  rw [← cayleyNeg_neg, ← smul_neg, cayleyNeg_neg_I_smul, smul_neg, ← neg_smul]
  ring_nf

omit [Fintype n] [DecidableEq n] in
private lemma isHermitian_smul_real_half {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (((1 / 2 : ℝ) : ℂ) • H).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hH]

/-- For a skew-Hermitian matrix `B`, `1 + (1 / 2) • B` has invertible determinant. -/
theorem IsSkewHermitian.isUnit_det_one_add_half {B : Matrix n n ℂ} (hB : IsSkewHermitian B) :
    IsUnit (1 + (1 / 2 : ℂ) • B).det := by
  have hH : ((-Complex.I) • B).IsHermitian := hB.isHermitian_neg_I_smul
  have hc : Complex.I * (((1 / 2 : ℝ) : ℂ) * -Complex.I) = (1 / 2 : ℂ) := by
    calc Complex.I * (((1 / 2 : ℝ) : ℂ) * -Complex.I)
        = ((1 / 2 : ℝ) : ℂ) * -(Complex.I * Complex.I) := by ring
      _ = (1 / 2 : ℂ) := by simp
  have heq : 1 + (1 / 2 : ℂ) • B = 1 + Complex.I • (((1 / 2 : ℝ) : ℂ) • ((-Complex.I) • B)) := by
    rw [smul_smul, smul_smul, mul_assoc]
    congr 2
    exact hc.symm
  rw [heq]
  exact (isHermitian_smul_real_half hH).isUnit_det_one_add_I_smul

/-- For a skew-Hermitian matrix `B`, `1 - (1 / 2) • B` has invertible determinant. -/
theorem IsSkewHermitian.isUnit_det_one_sub_half {B : Matrix n n ℂ} (hB : IsSkewHermitian B) :
    IsUnit (1 - (1 / 2 : ℂ) • B).det := by
  have h := hB.neg.isUnit_det_one_add_half
  simpa [smul_neg, sub_eq_add_neg] using h

/-- **Unitarity of `cayleyNeg`** (`\label{sec:CFC-linear}`, eq. (7)): for any skew-Hermitian matrix
`B`, `cayleyNeg B ∈ Matrix.unitaryGroup n ℂ`. -/
theorem IsSkewHermitian.cayleyNeg_mem_unitaryGroup {B : Matrix n n ℂ} (hB : IsSkewHermitian B) :
    cayleyNeg B ∈ Matrix.unitaryGroup n ℂ := by
  have hB_eq : B = (-Complex.I) • (Complex.I • B) := by
    rw [smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]
  rw [hB_eq, cayleyNeg_neg_I_smul]
  have hH2 : ((1 / 2 : ℂ) • (Complex.I • B)).IsHermitian := by
    have : ((1 / 2 : ℂ) • (Complex.I • B)) = ((1 / 2 : ℝ) : ℂ) • (Complex.I • B) := by norm_num
    rw [this]
    exact isHermitian_smul_real_half hB.isHermitian_I_smul
  exact hH2.cayley_mem_unitaryGroup

/-- **Unitarity of `cayleyPos`**: for any skew-Hermitian matrix `B`,
`cayleyPos B ∈ Matrix.unitaryGroup n ℂ`. -/
theorem IsSkewHermitian.cayleyPos_mem_unitaryGroup {B : Matrix n n ℂ} (hB : IsSkewHermitian B) :
    cayleyPos B ∈ Matrix.unitaryGroup n ℂ := by
  rw [← cayleyNeg_neg]
  exact hB.neg.cayleyNeg_mem_unitaryGroup

/-- **Quadratic Lie group invariance of `cayleyNeg`**: if
`B ∈ 𝔤(J)` (`Bᴴ J + J B = 0`) and `1 + (1 / 2) • B` is invertible, then
`cayleyNeg B ∈ quadraticLieGroup J`. -/
theorem cayleyNeg_mem_quadraticLieGroup {J B : Matrix n n ℂ}
    (hB : IsInQuadraticLieAlgebra J B) (hUnit : IsUnit (1 + (1 / 2 : ℂ) • B).det) :
    cayleyNeg B ∈ quadraticLieGroup J := by
  rw [mem_quadraticLieGroup_iff, cayleyNeg_eq_mul_inv hUnit]
  set P := 1 + (1 / 2 : ℂ) • B
  set M := 1 - (1 / 2 : ℂ) • B
  have hP_star : Pᴴ = 1 + (1 / 2 : ℂ) • Bᴴ := by
    simp [P, conjTranspose_add, conjTranspose_smul]
  have hM_star : Mᴴ = 1 - (1 / 2 : ℂ) • Bᴴ := by
    simp [M, conjTranspose_sub, conjTranspose_smul]
  have hP_star_unit : IsUnit Pᴴ.det := by
    rw [det_conjTranspose]
    exact hUnit.map (starRingEnd ℂ)
  have hquad : Mᴴ * J * M = Pᴴ * J * P := by
    rw [hM_star, hP_star]
    have hdiff_eq : (1 - (1 / 2 : ℂ) • Bᴴ) * J * (1 - (1 / 2 : ℂ) • B) -
        (1 + (1 / 2 : ℂ) • Bᴴ) * J * (1 + (1 / 2 : ℂ) • B) =
        -(Bᴴ * J + J * B) := by
      simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one,
        smul_mul_assoc, mul_smul_comm]
      module
    rw [← sub_eq_zero, hdiff_eq, hB, neg_zero]
  calc (M * P⁻¹)ᴴ * J * (M * P⁻¹)
      = (Pᴴ)⁻¹ * (Mᴴ * J * M) * P⁻¹ := by
        rw [conjTranspose_mul, conjTranspose_nonsing_inv]
        simp only [Matrix.mul_assoc]
    _ = (Pᴴ)⁻¹ * (Pᴴ * J * P) * P⁻¹ := by rw [hquad]
    _ = ((Pᴴ)⁻¹ * Pᴴ) * J * (P * P⁻¹) := by simp only [Matrix.mul_assoc]
    _ = J := by
        rw [nonsing_inv_mul _ hP_star_unit, mul_nonsing_inv _ hUnit, Matrix.one_mul, Matrix.mul_one]

/-- **Quadratic Lie group invariance of `cayleyPos`**: if `B ∈ 𝔤(J)` and `1 - (1 / 2) • B` is
invertible, then `cayleyPos B ∈ quadraticLieGroup J`. -/
theorem cayleyPos_mem_quadraticLieGroup {J B : Matrix n n ℂ}
    (hB : IsInQuadraticLieAlgebra J B) (hUnit : IsUnit (1 - (1 / 2 : ℂ) • B).det) :
    cayleyPos B ∈ quadraticLieGroup J := by
  rw [← cayleyNeg_neg]
  exact cayleyNeg_mem_quadraticLieGroup hB.neg (by simpa [smul_neg, sub_eq_add_neg] using hUnit)

/-- **Crank–Nicolson equivalence (forward-ODE sign)** (`\label{sec:CFC-linear}`, eq. (7)):
`ψ₁ - ψ₀ = ((1 / 2) • B) *ᵥ (ψ₁ + ψ₀)` holds if and only if `ψ₁ = cayleyPos B *ᵥ ψ₀`. -/
theorem crankNicolson_iff_cayleyPos {B : Matrix n n ℂ}
    (hUnit : IsUnit (1 - (1 / 2 : ℂ) • B).det) (ψ₀ ψ₁ : n → ℂ) :
    ψ₁ - ψ₀ = ((1 / 2 : ℂ) • B) *ᵥ (ψ₁ + ψ₀) ↔ ψ₁ = cayleyPos B *ᵥ ψ₀ := by
  have hlin : ψ₁ - ψ₀ = ((1 / 2 : ℂ) • B) *ᵥ (ψ₁ + ψ₀) ↔
      (1 - (1 / 2 : ℂ) • B) *ᵥ ψ₁ = (1 + (1 / 2 : ℂ) • B) *ᵥ ψ₀ := by
    rw [sub_mulVec, one_mulVec, add_mulVec, one_mulVec, mulVec_add]
    constructor
    · intro h
      ext i
      have hi := congrFun h i
      simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
      linear_combination hi
    · intro h
      ext i
      have hi := congrFun h i
      simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
      linear_combination hi
  rw [hlin, cayleyPos_def, ← mulVec_mulVec]
  constructor
  · intro h
    rw [← h, mulVec_mulVec, nonsing_inv_mul _ hUnit, one_mulVec]
  · intro h
    rw [h, mulVec_mulVec, mul_nonsing_inv _ hUnit, one_mulVec]

/-- **Crank–Nicolson equivalence (`cayleyNeg` sign)**:
`ψ₁ - ψ₀ = -(((1 / 2) • B) *ᵥ (ψ₁ + ψ₀))` holds if and only if `ψ₁ = cayleyNeg B *ᵥ ψ₀`. -/
theorem crankNicolson_iff_cayleyNeg {B : Matrix n n ℂ}
    (hUnit : IsUnit (1 + (1 / 2 : ℂ) • B).det) (ψ₀ ψ₁ : n → ℂ) :
    ψ₁ - ψ₀ = -(((1 / 2 : ℂ) • B) *ᵥ (ψ₁ + ψ₀)) ↔ ψ₁ = cayleyNeg B *ᵥ ψ₀ := by
  have hUnit' : IsUnit (1 - (1 / 2 : ℂ) • (-B)).det := by
    simpa [smul_neg, sub_eq_add_neg] using hUnit
  have h := crankNicolson_iff_cayleyPos (B := -B) hUnit' ψ₀ ψ₁
  simpa [cayleyPos_neg, smul_neg, neg_mulVec] using h

/-- **Exact 3rd-order Padé/Taylor expansion of `cayleyPos`**:
`cayleyPos B = 1 + B + (1/2) B² + (1/4) B³ + (1/8) (1 - B/2)⁻¹ B⁴`. -/
theorem cayleyPos_sub_taylor3 {B : Matrix n n ℂ}
    (hUnit : IsUnit (1 - (1 / 2 : ℂ) • B).det) :
    cayleyPos B - (1 + B + (1 / 2 : ℂ) • (B ^ 2) + (1 / 4 : ℂ) • (B ^ 3)) =
      (1 / 8 : ℂ) • ((1 - (1 / 2 : ℂ) • B)⁻¹ * (B ^ 4)) := by
  have hpow2 : B ^ 2 = B * B := pow_two B
  have hpow3 : B ^ 3 = B * (B * B) := by rw [pow_succ', pow_two]
  have hpow4 : B ^ 4 = B * (B * (B * B)) := by rw [pow_succ', pow_succ', pow_two]
  have hid : (1 - (1 / 2 : ℂ) • B) * (1 + B + (1 / 2 : ℂ) • (B ^ 2) + (1 / 4 : ℂ) • (B ^ 3)) =
      (1 + (1 / 2 : ℂ) • B) - (1 / 8 : ℂ) • (B ^ 4) := by
    rw [hpow2, hpow3, hpow4]
    simp only [sub_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub,
      smul_smul]
    module
  calc cayleyPos B - (1 + B + (1 / 2 : ℂ) • (B ^ 2) + (1 / 4 : ℂ) • (B ^ 3))
      = (1 - (1 / 2 : ℂ) • B)⁻¹ * (1 + (1 / 2 : ℂ) • B) -
          (1 - (1 / 2 : ℂ) • B)⁻¹ * ((1 - (1 / 2 : ℂ) • B) *
            (1 + B + (1 / 2 : ℂ) • (B ^ 2) + (1 / 4 : ℂ) • (B ^ 3))) := by
        rw [cayleyPos_def, ← Matrix.mul_assoc (1 - (1 / 2 : ℂ) • B)⁻¹ (1 - (1 / 2 : ℂ) • B),
          nonsing_inv_mul _ hUnit, Matrix.one_mul]
    _ = (1 - (1 / 2 : ℂ) • B)⁻¹ * ((1 + (1 / 2 : ℂ) • B) -
          ((1 + (1 / 2 : ℂ) • B) - (1 / 8 : ℂ) • (B ^ 4))) := by
        rw [hid, ← mul_sub]
    _ = (1 / 8 : ℂ) • ((1 - (1 / 2 : ℂ) • B)⁻¹ * (B ^ 4)) := by
        rw [sub_sub_cancel, mul_smul_comm]

/-- **Exact 3rd-order Padé/Taylor expansion of `cayleyNeg`**:
`cayleyNeg B = 1 - B + (1/2) B² - (1/4) B³ + (1/8) (1 + B/2)⁻¹ B⁴`. -/
theorem cayleyNeg_sub_taylor3 {B : Matrix n n ℂ}
    (hUnit : IsUnit (1 + (1 / 2 : ℂ) • B).det) :
    cayleyNeg B - (1 - B + (1 / 2 : ℂ) • (B ^ 2) - (1 / 4 : ℂ) • (B ^ 3)) =
      (1 / 8 : ℂ) • ((1 + (1 / 2 : ℂ) • B)⁻¹ * (B ^ 4)) := by
  have hUnit' : IsUnit (1 - (1 / 2 : ℂ) • (-B)).det := by
    simpa [smul_neg, sub_eq_add_neg] using hUnit
  have h := cayleyPos_sub_taylor3 (B := -B) hUnit'
  have h2 : (-B) ^ 2 = B ^ 2 := neg_sq B
  have h3 : (-B) ^ 3 = -(B ^ 3) := Odd.neg_pow (by decide) B
  have h4 : (-B) ^ 4 = B ^ 4 := Even.neg_pow (by decide) B
  rw [cayleyPos_neg, h2, h3, h4, smul_neg, smul_neg] at h
  simpa [sub_eq_add_neg, add_assoc] using h

end CayleyTransforms

section CayleyMagnusODE

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private lemma hasDerivAt_matrix_mul
    {A B : ℝ → Matrix n n ℂ} {A' B' : Matrix n n ℂ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s * B s) (A' * B t + A t * B') t := by
  have hA' : ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) t := fun i j ↦
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) j
  have hB' : ∀ i j, HasDerivAt (fun s ↦ B s i j) (B' i j) t := fun i j ↦
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hB i) j
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  simpa [Matrix.mul_apply, add_apply, Finset.sum_add_distrib] using
    HasDerivAt.fun_sum fun k _ ↦ (hA' i k).mul (hB' k j)

private lemma hasDerivAt_cayleyPos_relation
    {Ω Y : ℝ → Matrix n n ℂ} {Ω' Y' : Matrix n n ℂ} {t : ℝ}
    (hΩ : HasDerivAt Ω Ω' t) (hY : HasDerivAt Y Y' t)
    (hrel : ∀ᶠ s in 𝓝 t, Y s = cayleyPos (Ω s))
    (hUnit : IsUnit (1 - (1 / 2 : ℂ) • Ω t).det) :
    (-(1 / 2 : ℂ) • Ω') * Y t + (1 - (1 / 2 : ℂ) • Ω t) * Y' = (1 / 2 : ℂ) • Ω' := by
  have hM_deriv : HasDerivAt (fun s ↦ (1 : Matrix n n ℂ) - (1 / 2 : ℂ) • Ω s)
      (-(1 / 2 : ℂ) • Ω') t := by
    refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
    have hij := (hasDerivAt_pi.mp (hasDerivAt_pi.mp hΩ i) j).const_smul (1 / 2 : ℂ)
    simpa using (hasDerivAt_const t ((1 : Matrix n n ℂ) i j)).fun_sub hij
  have hP_deriv : HasDerivAt (fun s ↦ (1 : Matrix n n ℂ) + (1 / 2 : ℂ) • Ω s)
      ((1 / 2 : ℂ) • Ω') t := by
    refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
    have hij := (hasDerivAt_pi.mp (hasDerivAt_pi.mp hΩ i) j).const_smul (1 / 2 : ℂ)
    simpa using (hasDerivAt_const t ((1 : Matrix n n ℂ) i j)).fun_add hij
  have hdet_ne : (1 - (1 / 2 : ℂ) • Ω t).det ≠ 0 := isUnit_iff_ne_zero.mp hUnit
  have hM_cont : ContinuousAt (fun s ↦ (1 : Matrix n n ℂ) - (1 / 2 : ℂ) • Ω s) t :=
    continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hM_deriv i) j).continuousAt
  have hdet_cont : ContinuousAt (fun s ↦ (1 - (1 / 2 : ℂ) • Ω s).det) t :=
    (Continuous.matrix_det continuous_id).continuousAt.comp hM_cont
  have hUnit_ev : ∀ᶠ s in 𝓝 t, IsUnit (1 - (1 / 2 : ℂ) • Ω s).det := by
    filter_upwards [hdet_cont.eventually_ne hdet_ne] with s hs
    exact isUnit_iff_ne_zero.mpr hs
  have hprod_ev : ∀ᶠ s in 𝓝 t,
      (1 - (1 / 2 : ℂ) • Ω s) * Y s = 1 + (1 / 2 : ℂ) • Ω s := by
    filter_upwards [hrel, hUnit_ev] with s hYs hUs
    rw [hYs, cayleyPos_def, ← Matrix.mul_assoc, mul_nonsing_inv _ hUs, Matrix.one_mul]
  have hLHS : HasDerivAt (fun s ↦ (1 - (1 / 2 : ℂ) • Ω s) * Y s)
      ((-(1 / 2 : ℂ) • Ω') * Y t + (1 - (1 / 2 : ℂ) • Ω t) * Y') t :=
    hasDerivAt_matrix_mul hM_deriv hY
  have heq_entry : ∀ i j,
      HasDerivAt (fun s ↦ ((1 - (1 / 2 : ℂ) • Ω s) * Y s) i j) (((1 / 2 : ℂ) • Ω') i j) t := by
    intro i j
    refine (hasDerivAt_pi.mp (hasDerivAt_pi.mp hP_deriv i) j).congr_of_eventuallyEq ?_
    filter_upwards [hprod_ev] with s hs
    exact congrFun (congrFun hs i) j
  ext i j
  exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp hLHS i) j).unique (heq_entry i j)

private lemma one_sub_half_mul_A_mul_one_add_half (Ω A : Matrix n n ℂ) :
    (1 - (1 / 2 : ℂ) • Ω) * A * (1 + (1 / 2 : ℂ) • Ω) =
      A - (1 / 2 : ℂ) • (Ω * A - A * Ω) - (1 / 4 : ℂ) • (Ω * A * Ω) := by
  simp only [sub_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub,
    smul_smul, Matrix.mul_assoc]
  norm_num
  abel_nf

/-- **Cayley–Magnus differential equation (Lemma 1, eq. (17), inverse form)**:
if `Y(s) = cayleyPos (Ω(s))` near `t` solves `Y'(t) = A * Y(t)` with `1 - (1/2) Ω(t)` invertible,
then `Ω'(t) = A - (1/2)[Ω(t), A] - (1/4) Ω(t) A Ω(t)`. -/
theorem eq_cayleyPos_deriv_of_hasDerivAt
    {Ω Y : ℝ → Matrix n n ℂ} {Ω' A : Matrix n n ℂ} {t : ℝ}
    (hΩ : HasDerivAt Ω Ω' t) (hY : HasDerivAt Y (A * Y t) t)
    (hrel : ∀ᶠ s in 𝓝 t, Y s = cayleyPos (Ω s))
    (hUnit : IsUnit (1 - (1 / 2 : ℂ) • Ω t).det) :
    Ω' = A - (1 / 2 : ℂ) • (Ω t * A - A * Ω t) - (1 / 4 : ℂ) • (Ω t * A * Ω t) := by
  have hdiff := hasDerivAt_cayleyPos_relation hΩ hY hrel hUnit
  have hYt : Y t = cayleyPos (Ω t) := hrel.self_of_nhds
  set M := 1 - (1 / 2 : ℂ) • Ω t
  set P := 1 + (1 / 2 : ℂ) • Ω t
  have hYM : Y t * M = P := by
    rw [hYt, cayleyPos_eq_mul_inv hUnit, Matrix.mul_assoc, nonsing_inv_mul _ hUnit, Matrix.mul_one]
  have hMP : M + P = (2 : ℂ) • (1 : Matrix n n ℂ) := by
    simp only [M, P, sub_eq_add_neg, two_smul]
    abel
  have h1 : (1 / 2 : ℂ) • (Ω' * M + Ω' * P) = M * A * P := by
    calc (1 / 2 : ℂ) • (Ω' * M + Ω' * P)
        = ((1 / 2 : ℂ) • Ω' + ((1 / 2 : ℂ) • Ω') * Y t) * M := by
          rw [add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
            Matrix.mul_assoc Ω' (Y t) M, hYM, smul_add]
      _ = ((-(1 / 2 : ℂ) • Ω') * Y t + M * (A * Y t) + ((1 / 2 : ℂ) • Ω') * Y t) * M := by
          rw [hdiff]
      _ = (M * (A * Y t)) * M := by
          congr 1
          simp only [neg_smul, neg_mul]
          abel
      _ = M * A * (Y t * M) := by simp only [Matrix.mul_assoc]
      _ = M * A * P := by rw [hYM]
  have h2 : (1 / 2 : ℂ) • (Ω' * M + Ω' * P) = Ω' := by
    rw [← mul_add, hMP, mul_smul_comm, Matrix.mul_one, smul_smul]
    norm_num
  rw [← h2, h1, one_sub_half_mul_A_mul_one_add_half]

/-- **Cayley–Magnus differential equation (Lemma 1, eq. (17), forward form)**:
if `Ω'(t) = A - (1/2)[Ω(t), A] - (1/4) Ω(t) A Ω(t)` and `Y(s) = cayleyPos (Ω(s))` is differentiable
at `t` with `1 - (1/2) Ω(t)` invertible, then `Y'(t) = A * Y(t)`. -/
theorem hasDerivAt_cayleyPos_ode
    {Ω Y : ℝ → Matrix n n ℂ} {Ω' Y' A : Matrix n n ℂ} {t : ℝ}
    (hΩ : HasDerivAt Ω Ω' t) (hY : HasDerivAt Y Y' t)
    (hrel : ∀ᶠ s in 𝓝 t, Y s = cayleyPos (Ω s))
    (hUnit : IsUnit (1 - (1 / 2 : ℂ) • Ω t).det)
    (hODE : Ω' = A - (1 / 2 : ℂ) • (Ω t * A - A * Ω t) - (1 / 4 : ℂ) • (Ω t * A * Ω t)) :
    HasDerivAt Y (A * Y t) t := by
  have hdiff := hasDerivAt_cayleyPos_relation hΩ hY hrel hUnit
  have hYt : Y t = cayleyPos (Ω t) := hrel.self_of_nhds
  set M := 1 - (1 / 2 : ℂ) • Ω t
  set P := 1 + (1 / 2 : ℂ) • Ω t
  have hMY : M * Y t = P := by
    rw [hYt, cayleyPos_def, ← Matrix.mul_assoc, mul_nonsing_inv _ hUnit, Matrix.one_mul]
  have hP_eq : P = (2 : ℂ) • (1 : Matrix n n ℂ) - M := by
    simp only [M, P, sub_eq_add_neg, two_smul]
    abel
  have hΩ'_fac : Ω' = M * A * P := by
    rw [hODE, one_sub_half_mul_A_mul_one_add_half]
  have hMY' : M * (Y' - A * Y t) = 0 := by
    have hMY'_eq : M * Y' = (1 / 2 : ℂ) • (M * A * P) + ((1 / 2 : ℂ) • (M * A * P)) * Y t := by
      rw [← hΩ'_fac]
      have h' := congrArg (fun Z ↦ Z + ((1 / 2 : ℂ) • Ω') * Y t) hdiff
      simp only [neg_smul, neg_mul] at h'
      abel_nf at h' ⊢
      exact h'
    calc M * (Y' - A * Y t)
        = M * Y' - M * (A * Y t) := mul_sub M Y' (A * Y t)
      _ = (1 / 2 : ℂ) • (M * A * P) + ((1 / 2 : ℂ) • (M * A * P)) * Y t - M * (A * Y t) := by
          rw [hMY'_eq]
      _ = (1 / 2 : ℂ) • (M * A * (P + P * Y t - (2 : ℂ) • Y t)) := by
          simp only [smul_mul_assoc, mul_add, mul_sub, mul_smul_comm, smul_add, smul_sub,
            smul_smul, Matrix.mul_assoc]
          norm_num
      _ = 0 := by
          have hzero : P + P * Y t - (2 : ℂ) • Y t = 0 := by
            rw [hP_eq, sub_mul, ← hP_eq, ← hMY]
            simp only [smul_mul_assoc, one_mul, sub_eq_add_neg]
            abel
          rw [hzero, mul_zero, smul_zero]
  have hY'_eq : Y' = A * Y t := by
    have h0 := congrArg (fun Z ↦ M⁻¹ * Z) hMY'
    rw [← Matrix.mul_assoc, nonsing_inv_mul _ hUnit, Matrix.one_mul, mul_zero] at h0
    exact sub_eq_zero.mp h0
  rwa [← hY'_eq]

/-- **Dual Cayley–Magnus ODE under `cayleyNeg` (eq. (16))**: when `Y(s) = cayleyNeg (Ω(s))` solves
`Y'(t) = A * Y(t)` with `1 + (1/2) Ω(t)` invertible, `Ω` satisfies
`Ω'(t) = -A - (1/2)[Ω(t), A] + (1/4) Ω(t) A Ω(t)`. -/
theorem eq_cayleyNeg_deriv_of_hasDerivAt
    {Ω Y : ℝ → Matrix n n ℂ} {Ω' A : Matrix n n ℂ} {t : ℝ}
    (hΩ : HasDerivAt Ω Ω' t) (hY : HasDerivAt Y (A * Y t) t)
    (hrel : ∀ᶠ s in 𝓝 t, Y s = cayleyNeg (Ω s))
    (hUnit : IsUnit (1 + (1 / 2 : ℂ) • Ω t).det) :
    Ω' = -A - (1 / 2 : ℂ) • (Ω t * A - A * Ω t) + (1 / 4 : ℂ) • (Ω t * A * Ω t) := by
  have hΩ_neg : HasDerivAt (fun s ↦ -Ω s) (-Ω') t := by
    refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
    simpa using (hasDerivAt_pi.mp (hasDerivAt_pi.mp hΩ i) j).fun_neg
  have hrel' : ∀ᶠ s in 𝓝 t, Y s = cayleyPos (-Ω s) := by
    filter_upwards [hrel] with s hs
    simp [hs, cayleyPos_neg]
  have hUnit' : IsUnit (1 - (1 / 2 : ℂ) • (-Ω t)).det := by
    simpa [smul_neg, sub_eq_add_neg] using hUnit
  have h := eq_cayleyPos_deriv_of_hasDerivAt hΩ_neg hY hrel' hUnit'
  have hneg := congrArg Neg.neg h
  simp only [neg_neg, neg_mul, mul_neg] at hneg
  calc Ω' = -(A - (1 / 2 : ℂ) • (-(Ω t * A) - -(A * Ω t)) - (1 / 4 : ℂ) • (Ω t * A * Ω t)) := hneg
    _ = -A - (1 / 2 : ℂ) • (Ω t * A - A * Ω t) + (1 / 4 : ℂ) • (Ω t * A * Ω t) := by
        simp only [sub_eq_add_neg, neg_add, neg_neg, smul_add, smul_neg]

end CayleyMagnusODE

end Papers.arxiv_2603_11697
