module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sameer Chavan, Md. Ramiz Reza, Shanola S.
   Sequeira, "Sum of self-commutators of commuting operators", arXiv:2609.19287,
   https://arxiv.org/abs/2609.19287. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Calkin
public import PaperLib.Analysis.NormaloidOperator.Basic
public import PaperLib.Analysis.OperatorDilation.BrehmerDilation
public import PaperLib.Analysis.Spectral.JointApproxSpectrum
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import TauCeti.Analysis.InnerProductSpace.Amplification
public import TauCeti.Analysis.InnerProductSpace.InvariantSubspace

import PaperLib.Analysis.KasparovAssembly.IndexPairing.ShiftWitness
import Mathlib.Analysis.CStarAlgebra.Fuglede
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Preliminaries on Operator Commutators, Commuting Tuples, and Sum-Hyponormality

Foundational definitions, algebraic identities, completely positive maps, restriction properties,
and counterexamples for `arXiv:2609.19287` (*Sum of self-commutators of commuting operators* by
Sameer Chavan, Md. Ramiz Reza, and Shanola S. Sequeira), proved under standard Lean axioms on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`realPart`, `imaginaryPart`,
`ContinuousLinearMap.IsCommutingTuple`, `ContinuousLinearMap.tupleShift`,
`ContinuousLinearMap.jointKer`, `ContinuousLinearMap.tupleRestrict`,
`ContinuousLinearMap.tupleAdjoint`, `ContinuousLinearMap.IsEssentiallyNormal`, and
`OperatorDilation.IsDoublyCommuting`).

## Main declarations

- **Single-operator commutators and Cartesian parts**:
  `opCommutator`, `selfCommutator`, helper identities for Mathlib's `realPart` and `imaginaryPart`,
  Cartesian adjoint commutator expansion `opCommutator_add_I_smul_adjoint`, and self-commutator
  characterizations of `ContinuousLinearMap.IsHyponormal` and `IsStarNormal`.
- **Commuting tuples, permutations, powers, invariance, and reducing subspaces**:
  `permAct`, `tuplePow`, `IsTupleInvariant`, `IsTupleReducing`, and second-order commutator
  identities `opCommutator_selfCommutator_eq_of_isCommutingTuple` and
  `opCommutator_imaginaryPart_eq_of_isCommutingTuple`.
- **Tuple classes, induced CP map, joint hyponormality, and sum-hyponormality**:
  `IsNormalTuple`, `IsEssentiallyNormalTuple`, `IsCompletelyNonnormalTuple`, `tupleCPMap`,
  `commutatorBlockOp`, `IsHyponormalTuple`, `IsHyponormalTuple.sq_tupleCPMap_one_le`,
  `tupleCommutator`, `IsSumNormal`, `IsSumHyponormal`.
- **Adjoint symmetry, subspace restrictions, permutation invariance, and erratum witness**:
  `isSumNormal_iff_and_tupleAdjoint`, `IsSumHyponormal.tupleRestrict`,
  `IsSumNormal.tupleRestrict_of_reducing`,
  `exists_isSumNormal_invariant_not_isSumNormal_restrict`, `tupleCommutator_permAct`,
  `isSumHyponormal_permAct_iff`, `isSumNormal_permAct_iff`.
- **Alternating complex-linear polynomial**:
  `altLinearCoeff`, `altLinearPoly`, `altLinearEval`, `altLinearPoly_eq_sum_pairs`,
  `altLinearEval_eq_sum_pairs`, and `surjective_altLinearEval`.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_19287

open scoped CStarAlgebra ComplexOrder InnerProductSpace

/-! ### 1. Single-operator commutators, self-commutators, and Cartesian parts -/

section SingleOperator
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The commutator `[A, B] = A * B - B * A` of two bounded linear operators on `H`. -/
def opCommutator (A B : H →L[ℂ] H) : H →L[ℂ] H := A * B - B * A
/-- Operator-level unfolding of `opCommutator`. -/
theorem opCommutator_def (A B : H →L[ℂ] H) : opCommutator A B = A * B - B * A := by rfl
/-- Pointwise evaluation of `opCommutator`. -/
@[simp, grind =] theorem opCommutator_apply (A B : H →L[ℂ] H) (x : H) :
    opCommutator A B x = A (B x) - B (A x) := by rfl

/-- Every operator commutes with itself. -/
@[simp] theorem opCommutator_self (A : H →L[ℂ] H) : opCommutator A A = 0 := sub_self (A * A)
/-- Left commutator with `0` vanishes. -/
@[simp] theorem opCommutator_zero_left (B : H →L[ℂ] H) : opCommutator 0 B = 0 := by
  simp [opCommutator_def]
/-- Right commutator with `0` vanishes. -/
@[simp] theorem opCommutator_zero_right (A : H →L[ℂ] H) : opCommutator A 0 = 0 := by
  simp [opCommutator_def]
/-- Left commutator with `1` vanishes. -/
@[simp] theorem opCommutator_one_left (B : H →L[ℂ] H) : opCommutator 1 B = 0 := by
  simp [opCommutator_def]
/-- Right commutator with `1` vanishes. -/
@[simp] theorem opCommutator_one_right (A : H →L[ℂ] H) : opCommutator A 1 = 0 := by
  simp [opCommutator_def]

/-- Antisymmetry of the operator commutator. -/
theorem opCommutator_swap (A B : H →L[ℂ] H) : opCommutator B A = -opCommutator A B := by
  rw [opCommutator_def, opCommutator_def, neg_sub]

/-- Additivity of `opCommutator` in the first argument. -/
theorem opCommutator_add_left (A₁ A₂ B : H →L[ℂ] H) :
    opCommutator (A₁ + A₂) B = opCommutator A₁ B + opCommutator A₂ B := by
  simp only [opCommutator_def, add_mul, mul_add]; abel

/-- Additivity of `opCommutator` in the second argument. -/
theorem opCommutator_add_right (A B₁ B₂ : H →L[ℂ] H) :
    opCommutator A (B₁ + B₂) = opCommutator A B₁ + opCommutator A B₂ := by
  simp only [opCommutator_def, mul_add, add_mul]; abel

/-- Subtraction in the first argument of `opCommutator`. -/
theorem opCommutator_sub_left (A₁ A₂ B : H →L[ℂ] H) :
    opCommutator (A₁ - A₂) B = opCommutator A₁ B - opCommutator A₂ B := by
  simp only [opCommutator_def, sub_mul, mul_sub]; abel

/-- Subtraction in the second argument of `opCommutator`. -/
theorem opCommutator_sub_right (A B₁ B₂ : H →L[ℂ] H) :
    opCommutator A (B₁ - B₂) = opCommutator A B₁ - opCommutator A B₂ := by
  simp only [opCommutator_def, mul_sub, sub_mul]; abel

/-- Scalar linearity of `opCommutator` in the first argument. -/
theorem opCommutator_smul_left (c : ℂ) (A B : H →L[ℂ] H) :
    opCommutator (c • A) B = c • opCommutator A B := by
  rw [opCommutator_def, opCommutator_def, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- Scalar linearity of `opCommutator` in the second argument. -/
theorem opCommutator_smul_right (c : ℂ) (A B : H →L[ℂ] H) :
    opCommutator A (c • B) = c • opCommutator A B := by
  rw [opCommutator_def, opCommutator_def, mul_smul_comm, smul_mul_assoc, smul_sub]

/-- Shifting the first argument by `μ • 1` leaves `opCommutator` unchanged. -/
@[simp] theorem opCommutator_sub_smul_one_left (A B : H →L[ℂ] H) (μ : ℂ) :
    opCommutator (A - μ • 1) B = opCommutator A B := by
  rw [opCommutator_sub_left, opCommutator_smul_left, opCommutator_one_left, smul_zero, sub_zero]

/-- Shifting the second argument by `μ • 1` leaves `opCommutator` unchanged. -/
@[simp] theorem opCommutator_sub_smul_one_right (A B : H →L[ℂ] H) (μ : ℂ) :
    opCommutator A (B - μ • 1) = opCommutator A B := by
  rw [opCommutator_sub_right, opCommutator_smul_right, opCommutator_one_right, smul_zero,
    sub_zero]

/-- Vanishing of `[A, B]` is equivalent to `Commute A B`. -/
theorem opCommutator_eq_zero_iff_commute (A B : H →L[ℂ] H) :
    opCommutator A B = 0 ↔ Commute A B := by
  rw [opCommutator_def, sub_eq_zero, commute_iff_eq]

/-- Derivation rule `[A, B * C] = [A, B] * C + B * [A, C]`. -/
theorem opCommutator_mul_right (A B C : H →L[ℂ] H) :
    opCommutator A (B * C) = opCommutator A B * C + B * opCommutator A C := by
  simp only [opCommutator_def, sub_mul, mul_sub, mul_assoc]; abel

/-- Jacobi identity `[A, [B, C]] + [B, [C, A]] + [C, [A, B]] = 0` for bounded operators. -/
theorem opCommutator_jacobi (A B C : H →L[ℂ] H) :
    opCommutator A (opCommutator B C) + opCommutator B (opCommutator C A) +
      opCommutator C (opCommutator A B) = 0 := by
  simp only [opCommutator_def, mul_sub, sub_mul, mul_assoc]; abel

section Complete
variable [CompleteSpace H]

/-- Adjoint of an operator commutator: `[A, B]† = [B†, A†]`. -/
theorem adjoint_opCommutator (A B : H →L[ℂ] H) :
    (opCommutator A B).adjoint = opCommutator B.adjoint A.adjoint := by
  simp [opCommutator_def, ← ContinuousLinearMap.star_eq_adjoint, star_sub, star_mul]

/-- The self-commutator `[A†, A] = A† * A - A * A†` of a bounded linear operator `A`. -/
def selfCommutator (A : H →L[ℂ] H) : H →L[ℂ] H := opCommutator A.adjoint A
/-- Unfolding of `selfCommutator` in terms of `opCommutator`. -/
theorem selfCommutator_def (A : H →L[ℂ] H) : selfCommutator A = opCommutator A.adjoint A := by rfl
/-- Explicit expansion `selfCommutator A = A† * A - A * A†`. -/
theorem selfCommutator_eq_sub (A : H →L[ℂ] H) :
    selfCommutator A = A.adjoint * A - A * A.adjoint := by rfl
/-- Pointwise evaluation of `selfCommutator`. -/
@[simp, grind =] theorem selfCommutator_apply (A : H →L[ℂ] H) (x : H) :
    selfCommutator A x = A.adjoint (A x) - A (A.adjoint x) := by rfl

/-- The self-commutator of `0` is `0`. -/
@[simp] theorem selfCommutator_zero : selfCommutator (0 : H →L[ℂ] H) = 0 := by
  simp [selfCommutator_def]
/-- The self-commutator of `1` is `0`. -/
@[simp] theorem selfCommutator_one : selfCommutator (1 : H →L[ℂ] H) = 0 := by
  simp [selfCommutator_def]

/-- Taking the adjoint negates the self-commutator: `[A, A†] = -[A†, A]`. -/
@[simp] theorem selfCommutator_adjoint (A : H →L[ℂ] H) :
    selfCommutator A.adjoint = -selfCommutator A := by
  rw [selfCommutator_def, ContinuousLinearMap.adjoint_adjoint, opCommutator_swap,
    selfCommutator_def]

/-- Translation invariance `[(A - μ • 1)†, A - μ • 1] = [A†, A]`. -/
@[simp] theorem selfCommutator_sub_smul_one (A : H →L[ℂ] H) (μ : ℂ) :
    selfCommutator (A - μ • 1) = selfCommutator A := by
  have hadj : (A - μ • 1).adjoint = A.adjoint - star μ • 1 := by
    simp [← ContinuousLinearMap.star_eq_adjoint, star_sub, star_smul]
  rw [selfCommutator_def, hadj, opCommutator_sub_smul_one_left, opCommutator_sub_smul_one_right,
    selfCommutator_def]

/-- Every self-commutator `[A†, A]` is self-adjoint. -/
theorem isSelfAdjoint_selfCommutator (A : H →L[ℂ] H) : IsSelfAdjoint (selfCommutator A) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', selfCommutator_def, adjoint_opCommutator,
    ContinuousLinearMap.adjoint_adjoint]

/-- Quadratic form identity `⟪[A†, A] x, x⟫ = ‖A x‖² - ‖A† x‖²` in `ℂ`. -/
theorem inner_selfCommutator_eq (A : H →L[ℂ] H) (x : H) :
    ⟪selfCommutator A x, x⟫_ℂ = (‖A x‖ ^ 2 : ℂ) - (‖A.adjoint x‖ ^ 2 : ℂ) := by
  have h1 : ⟪A.adjoint (A x), x⟫_ℂ = (‖A x‖ ^ 2 : ℂ) := by
    rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]; norm_cast
  have h2 : ⟪A (A.adjoint x), x⟫_ℂ = (‖A.adjoint x‖ ^ 2 : ℂ) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]; norm_cast
  rw [selfCommutator_apply, inner_sub_left, h1, h2]

/-- Real part of the self-commutator quadratic form: `re ⟪[A†, A] x, x⟫ = ‖A x‖² - ‖A† x‖²`. -/
theorem re_inner_selfCommutator_eq (A : H →L[ℂ] H) (x : H) :
    (⟪selfCommutator A x, x⟫_ℂ).re = ‖A x‖ ^ 2 - ‖A.adjoint x‖ ^ 2 := by
  rw [inner_selfCommutator_eq]; norm_cast

/-- An operator `A` is hyponormal if and only if its self-commutator `[A†, A]` is nonnegative. -/
theorem isHyponormal_iff_selfCommutator_nonneg (A : H →L[ℂ] H) :
    A.IsHyponormal ↔ 0 ≤ selfCommutator A := by
  rw [ContinuousLinearMap.isHyponormal_iff, selfCommutator_eq_sub, sub_nonneg]

/-- An operator `A` is normal if and only if its self-commutator `[A†, A]` vanishes. -/
theorem isStarNormal_iff_selfCommutator_eq_zero (A : H →L[ℂ] H) :
    IsStarNormal A ↔ selfCommutator A = 0 := by
  rw [isStarNormal_iff, commute_iff_eq, ContinuousLinearMap.star_eq_adjoint,
    selfCommutator_eq_sub, sub_eq_zero]

/-- Self-adjointness of the real part `(realPart A : H →L[ℂ] H)`. -/
theorem isSelfAdjoint_realPart_coe (A : H →L[ℂ] H) :
    IsSelfAdjoint (realPart A : H →L[ℂ] H) :=
  (realPart A).property

/-- Self-adjointness of the imaginary part `(imaginaryPart A : H →L[ℂ] H)`. -/
theorem isSelfAdjoint_imaginaryPart_coe (A : H →L[ℂ] H) :
    IsSelfAdjoint (imaginaryPart A : H →L[ℂ] H) :=
  (imaginaryPart A).property

/-- Algebraic formula `(realPart A : H →L[ℂ] H) = (2⁻¹ : ℂ) • (A + A†)`. -/
theorem realPart_coe_eq_half_add (A : H →L[ℂ] H) :
    (realPart A : H →L[ℂ] H) = (2⁻¹ : ℂ) • (A + A.adjoint) := by
  rw [realPart_apply_coe, ContinuousLinearMap.star_eq_adjoint, ← Complex.coe_smul]
  norm_num

/-- Algebraic formula `(imaginaryPart A : H →L[ℂ] H) = ((2 * I)⁻¹ : ℂ) • (A - A†)`. -/
theorem imaginaryPart_coe_eq_inv_two_mul_I_sub (A : H →L[ℂ] H) :
    (imaginaryPart A : H →L[ℂ] H) = ((2 * Complex.I)⁻¹ : ℂ) • (A - A.adjoint) := by
  rw [imaginaryPart_apply_coe, ContinuousLinearMap.star_eq_adjoint]
  simp only [← Complex.coe_smul, smul_smul]
  have hcoeff : -Complex.I * ((2⁻¹ : ℝ) : ℂ) = ((2 * Complex.I)⁻¹ : ℂ) := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    push_cast
    field_simp
    simp [Complex.I_sq]
  rw [hcoeff]

/-- Adjoint Cartesian decomposition `realPart A - i • imaginaryPart A = A†`. -/
theorem realPart_sub_I_smul_imaginaryPart (A : H →L[ℂ] H) :
    (realPart A : H →L[ℂ] H) - Complex.I • (imaginaryPart A : H →L[ℂ] H) = A.adjoint := by
  have h := congrArg ContinuousLinearMap.adjoint (realPart_add_I_smul_imaginaryPart A)
  rw [map_add] at h
  have hadj_smul : (Complex.I • (imaginaryPart A : H →L[ℂ] H)).adjoint =
      -Complex.I • (imaginaryPart A : H →L[ℂ] H) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, Complex.star_def, Complex.conj_I,
      ContinuousLinearMap.star_eq_adjoint, (isSelfAdjoint_imaginaryPart_coe A).adjoint_eq]
  rw [(isSelfAdjoint_realPart_coe A).adjoint_eq, hadj_smul, neg_smul, ← sub_eq_add_neg] at h
  exact h

/-- Taking the adjoint leaves `realPart` invariant. -/
@[simp] theorem realPart_adjoint (A : H →L[ℂ] H) : realPart A.adjoint = realPart A := by
  ext1
  rw [realPart_coe_eq_half_add, realPart_coe_eq_half_add,
    ContinuousLinearMap.adjoint_adjoint, add_comm]

/-- Taking the adjoint negates `imaginaryPart`. -/
@[simp] theorem imaginaryPart_adjoint (A : H →L[ℂ] H) :
    imaginaryPart A.adjoint = -imaginaryPart A := by
  ext1
  change (imaginaryPart A.adjoint : H →L[ℂ] H) = -(imaginaryPart A : H →L[ℂ] H)
  rw [imaginaryPart_coe_eq_inv_two_mul_I_sub, imaginaryPart_coe_eq_inv_two_mul_I_sub,
    ContinuousLinearMap.adjoint_adjoint, ← smul_neg, neg_sub]

/-- Bilinear expansion of `[(A + i B)†, C + i D]` into real and imaginary commutator parts. -/
theorem opCommutator_add_I_smul_adjoint (A B C D : H →L[ℂ] H) :
    opCommutator (A + Complex.I • B).adjoint (C + Complex.I • D) =
      opCommutator A.adjoint C + opCommutator B.adjoint D +
        Complex.I • (opCommutator A.adjoint D - opCommutator B.adjoint C) := by
  have hstar : (A + Complex.I • B).adjoint = A.adjoint - Complex.I • B.adjoint := by
    simp [← ContinuousLinearMap.star_eq_adjoint, star_add, star_smul, sub_eq_add_neg]
  rw [hstar, opCommutator_sub_left, opCommutator_add_right, opCommutator_add_right,
    opCommutator_smul_left, opCommutator_smul_left, opCommutator_smul_right,
    opCommutator_smul_right, smul_smul, Complex.I_mul_I, neg_one_smul, smul_sub]
  abel

end Complete
end SingleOperator

/-! ### 2. Commuting tuples, permutations, powers, invariance, and reducing subspaces -/

section Tuples

/-- Left action of `Equiv.Perm (Fin d)` on `d`-tuples via `(η • x)_j = x_{η⁻¹(j)}`. -/
def permAct {X : Type*} {d : ℕ} (η : Equiv.Perm (Fin d)) (x : Fin d → X) : Fin d → X :=
  fun j ↦ x (η⁻¹ j)
/-- Function-level unfolding of `permAct`. -/
theorem permAct_def {X : Type*} {d : ℕ} (η : Equiv.Perm (Fin d)) (x : Fin d → X) :
    permAct η x = fun j ↦ x (η⁻¹ j) := by rfl
/-- Coordinate evaluation of `permAct`. -/
@[simp, grind =] theorem permAct_apply {X : Type*} {d : ℕ} (η : Equiv.Perm (Fin d))
    (x : Fin d → X) (j : Fin d) : permAct η x j = x (η⁻¹ j) := by rfl
/-- Identity law `permAct 1 x = x` for the permutation action on `d`-tuples. -/
@[simp] theorem permAct_one {X : Type*} {d : ℕ} (x : Fin d → X) : permAct 1 x = x := by rfl
/-- Associativity law `permAct (η₁ * η₂) x = permAct η₁ (permAct η₂ x)`. -/
theorem permAct_mul {X : Type*} {d : ℕ} (η₁ η₂ : Equiv.Perm (Fin d)) (x : Fin d → X) :
    permAct (η₁ * η₂) x = permAct η₁ (permAct η₂ x) := by ext j; simp [mul_inv_rev]
/-- Cancellation `permAct η⁻¹ (permAct η x) = x`. -/
@[simp] theorem permAct_inv_self {X : Type*} {d : ℕ} (η : Equiv.Perm (Fin d)) (x : Fin d → X) :
    permAct η⁻¹ (permAct η x) = x := by rw [← permAct_mul, inv_mul_cancel, permAct_one]
/-- Cancellation `permAct η (permAct η⁻¹ x) = x`. -/
@[simp] theorem permAct_self_inv {X : Type*} {d : ℕ} (η : Equiv.Perm (Fin d)) (x : Fin d → X) :
    permAct η (permAct η⁻¹ x) = x := by rw [← permAct_mul, mul_inv_cancel, permAct_one]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Commutator characterization of `ContinuousLinearMap.IsCommutingTuple`. -/
theorem isCommutingTuple_iff_opCommutator_eq_zero {ι : Type*} {T : ι → H →L[ℂ] H} :
    ContinuousLinearMap.IsCommutingTuple T ↔ ∀ j k, opCommutator (T j) (T k) = 0 := by
  simp_rw [ContinuousLinearMap.isCommutingTuple_iff, ← opCommutator_eq_zero_iff_commute]

/-- Pairwise commutators of a commuting tuple vanish. -/
theorem opCommutator_eq_zero_of_isCommutingTuple {ι : Type*} {T : ι → H →L[ℂ] H}
    (hT : ContinuousLinearMap.IsCommutingTuple T) (j k : ι) : opCommutator (T j) (T k) = 0 :=
  (opCommutator_eq_zero_iff_commute _ _).mpr (hT.apply j k)

/-- Permuting coordinates preserves `ContinuousLinearMap.IsCommutingTuple`. -/
theorem isCommutingTuple_permAct_iff {d : ℕ} (η : Equiv.Perm (Fin d)) (T : Fin d → H →L[ℂ] H) :
    ContinuousLinearMap.IsCommutingTuple (permAct η T) ↔
      ContinuousLinearMap.IsCommutingTuple T := by
  simp only [ContinuousLinearMap.isCommutingTuple_iff, permAct_apply]
  exact ⟨fun h j k ↦ by simpa using h (η j) (η k), fun h j k ↦ h (η⁻¹ j) (η⁻¹ k)⟩

private lemma list_prod_const_one {M : Type*} [Monoid M] {α : Type*} :
    ∀ l : List α, (l.map fun _ ↦ (1 : M)).prod = 1
  | [] => rfl
  | _ :: tl => by rw [List.map_cons, List.prod_cons, one_mul, list_prod_const_one tl]

private lemma list_prod_ite_eq {M : Type*} [Monoid M] {α : Type*} [DecidableEq α] (j : α)
    (a : M) :
    ∀ {l : List α}, l.Nodup → j ∈ l → (l.map fun k ↦ if k = j then a else 1).prod = a
  | [], _, hj => nomatch hj
  | hd :: tl, hnd, hj => by
      rcases List.nodup_cons.mp hnd with ⟨hnot, htl⟩
      rcases List.mem_cons.mp hj with rfl | hmem
      · have h1 : (tl.map fun k ↦ if k = j then a else 1) = tl.map fun _ ↦ 1 :=
          List.map_congr_left fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hk) hnot
        simp only [List.map_cons, List.prod_cons, ↓reduceIte, h1, list_prod_const_one, mul_one]
      · have hne : hd ≠ j := fun h ↦ hnot (h ▸ hmem)
        simp [hne, list_prod_ite_eq j a htl hmem]

private lemma list_prod_mul_of_commute {M : Type*} [Monoid M] {α : Type*} (f g : α → M)
    (hcomm : ∀ j k, Commute (f j) (g k)) :
    ∀ l : List α, (l.map fun j ↦ f j * g j).prod = (l.map f).prod * (l.map g).prod
  | [] => by simp
  | hd :: tl => by
      simp only [List.map_cons, List.prod_cons, list_prod_mul_of_commute f g hcomm tl]
      have hc : Commute (g hd) (tl.map f).prod :=
        Commute.list_prod_right _ _ fun _ hx ↦ by
          rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
          exact (hcomm k hd).symm
      rw [mul_assoc, ← mul_assoc (g hd), hc.eq, mul_assoc, ← mul_assoc]

/-- Ordered multi-index power `∏_{j=1}^d T_j^{α_j}` of a `d`-tuple `T`. -/
def tuplePow {d : ℕ} (T : Fin d → H →L[ℂ] H) (α : Fin d → ℕ) : H →L[ℂ] H :=
  ((List.finRange d).map fun j ↦ T j ^ α j).prod
/-- Unfolding of `tuplePow`. -/
theorem tuplePow_def {d : ℕ} (T : Fin d → H →L[ℂ] H) (α : Fin d → ℕ) :
    tuplePow T α = ((List.finRange d).map fun j ↦ T j ^ α j).prod := by rfl

/-- Zero multi-index power equals `1`. -/
@[simp] theorem tuplePow_zero {d : ℕ} (T : Fin d → H →L[ℂ] H) : tuplePow T 0 = 1 := by
  simp [tuplePow_def]

/-- Multi-index power along `Pi.single j n` equals `T j ^ n`. -/
@[simp] theorem tuplePow_single {d : ℕ} (T : Fin d → H →L[ℂ] H) (j : Fin d) (n : ℕ) :
    tuplePow T (Pi.single j n) = T j ^ n := by
  have hmap : ((List.finRange d).map fun k ↦ T k ^ Pi.single j n k) =
      (List.finRange d).map fun k ↦ if k = j then T j ^ n else 1 := by
    refine List.map_congr_left fun k _ ↦ ?_
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  rw [tuplePow_def, hmap]
  exact list_prod_ite_eq j (T j ^ n) (List.nodup_finRange d) (List.mem_finRange j)

/-- For a commuting `d`-tuple `T`, multi-index powers convert addition into multiplication. -/
theorem tuplePow_add_of_isCommutingTuple {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : ContinuousLinearMap.IsCommutingTuple T) (α β : Fin d → ℕ) :
    tuplePow T (α + β) = tuplePow T α * tuplePow T β := by
  have hpow : ((List.finRange d).map fun j ↦ T j ^ (α + β) j) =
      (List.finRange d).map fun j ↦ T j ^ α j * T j ^ β j :=
    List.map_congr_left fun j _ ↦ pow_add (T j) (α j) (β j)
  rw [tuplePow_def, tuplePow_def, tuplePow_def, hpow]
  exact list_prod_mul_of_commute _ _ (fun j k ↦ ((hT.apply j k).pow_left (α j)).pow_right (β k)) _

/-- Multi-index powers of a commuting `d`-tuple commute pairwise. -/
theorem commute_tuplePow_of_isCommutingTuple {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : ContinuousLinearMap.IsCommutingTuple T) (α β : Fin d → ℕ) :
    Commute (tuplePow T α) (tuplePow T β) := by
  rw [commute_iff_eq, ← tuplePow_add_of_isCommutingTuple hT, add_comm,
    tuplePow_add_of_isCommutingTuple hT]

/-- A subspace `M` is *invariant* under an operator tuple `T` if `T j (M) ⊆ M` for every `j`. -/
abbrev IsTupleInvariant {ι : Type*} (T : ι → H →L[ℂ] H) (M : Submodule ℂ H) : Prop :=
  ∀ j, ∀ x ∈ M, T j x ∈ M
/-- Unfolding of `IsTupleInvariant`. -/
theorem isTupleInvariant_def {ι : Type*} (T : ι → H →L[ℂ] H) (M : Submodule ℂ H) :
    IsTupleInvariant T M = ∀ j, ∀ x ∈ M, T j x ∈ M := by rfl
/-- Pointwise characterization of `IsTupleInvariant`. -/
theorem isTupleInvariant_iff {ι : Type*} {T : ι → H →L[ℂ] H}
    {M : Submodule ℂ H} : IsTupleInvariant T M ↔ ∀ j, ∀ x ∈ M, T j x ∈ M := by rfl

/-- Joint eigenspaces `jointKer (tupleShift T μ)` of a commuting tuple are `T`-invariant. -/
theorem isTupleInvariant_jointKer_tupleShift {ι : Type*} {T : ι → H →L[ℂ] H}
    (hT : ContinuousLinearMap.IsCommutingTuple T) (μ : ι → ℂ) :
    IsTupleInvariant T (ContinuousLinearMap.jointKer (ContinuousLinearMap.tupleShift T μ)) :=
  fun j _ hx ↦ ContinuousLinearMap.mapsTo_jointKer_tupleShift hT μ j hx

/-- A subspace `M` *reduces* an operator tuple `T` if `M` reduces `T j` for every `j`. -/
def IsTupleReducing {ι : Type*} (T : ι → H →L[ℂ] H) (M : Submodule ℂ H) : Prop :=
  ∀ j, M.IsReducing (T j : Module.End ℂ H)
/-- Unfolding of `IsTupleReducing`. -/
theorem isTupleReducing_def {ι : Type*} (T : ι → H →L[ℂ] H) (M : Submodule ℂ H) :
    IsTupleReducing T M = ∀ j, M.IsReducing (T j : Module.End ℂ H) := by rfl
/-- Pointwise characterization of `IsTupleReducing`. -/
@[simp, grind =] theorem isTupleReducing_iff {ι : Type*} {T : ι → H →L[ℂ] H} {M : Submodule ℂ H} :
    IsTupleReducing T M ↔ ∀ j, M.IsReducing (T j : Module.End ℂ H) := by rfl

/-- Every reducing subspace of `T` is `T`-invariant. -/
theorem IsTupleReducing.isTupleInvariant {ι : Type*} {T : ι → H →L[ℂ] H} {M : Submodule ℂ H}
    (hM : IsTupleReducing T M) : IsTupleInvariant T M :=
  fun j _ hx ↦ (hM j).mem_invtSubmodule hx

/-- Every reducing subspace of `T` has `T`-invariant orthogonal complement `Mᗮ`. -/
theorem IsTupleReducing.isTupleInvariant_orthogonal {ι : Type*} {T : ι → H →L[ℂ] H}
    {M : Submodule ℂ H} (hM : IsTupleReducing T M) : IsTupleInvariant T Mᗮ :=
  fun j _ hx ↦ (hM j).orthogonal_mem_invtSubmodule hx

section CompleteTuples
variable [CompleteSpace H]

/-- Permutation action commutes with `ContinuousLinearMap.tupleAdjoint`. -/
theorem tupleAdjoint_permAct {d : ℕ} (η : Equiv.Perm (Fin d)) (T : Fin d → H →L[ℂ] H) :
    ContinuousLinearMap.tupleAdjoint (permAct η T) =
      permAct η (ContinuousLinearMap.tupleAdjoint T) := by
  funext j
  simp [ContinuousLinearMap.tupleAdjoint_apply, permAct_apply]

/-- Characterization of `IsTupleReducing` via joint invariance under `T` and `tupleAdjoint T`. -/
theorem isTupleReducing_iff_invariant_and_tupleAdjoint {ι : Type*} (T : ι → H →L[ℂ] H)
    (M : Submodule ℂ H) [M.HasOrthogonalProjection] :
    IsTupleReducing T M ↔
      IsTupleInvariant T M ∧ IsTupleInvariant (ContinuousLinearMap.tupleAdjoint T) M := by
  simp only [isTupleReducing_iff, ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint,
    forall_and, isTupleInvariant_iff, ContinuousLinearMap.tupleAdjoint_apply]
  rfl

/-- On a closed `A`-invariant subspace `M`, `‖(A|_M)† x‖ ≤ ‖A† x‖`. -/
theorem norm_adjoint_restrict_le {A : H →L[ℂ] H} {M : Submodule ℂ H} [CompleteSpace M]
    (hM : ∀ x ∈ M, A x ∈ M) (x : M) :
    ‖(A.restrict hM).adjoint x‖ ≤ ‖A.adjoint (x : H)‖ := by
  set u : M := (A.restrict hM).adjoint x
  have hsq : ‖u‖ ^ 2 = (⟪x, (A.restrict hM) u⟫_ℂ).re := by
    rw [← ContinuousLinearMap.adjoint_inner_left]
    simpa [u] using (inner_self_eq_norm_sq (𝕜 := ℂ) u).symm
  have hinner : ⟪x, (A.restrict hM) u⟫_ℂ = ⟪A.adjoint (x : H), (u : H)⟫_ℂ := by
    rw [Submodule.coe_inner, ContinuousLinearMap.restrict_apply,
      ContinuousLinearMap.adjoint_inner_left]
  have hle : ‖u‖ ^ 2 ≤ ‖A.adjoint (x : H)‖ * ‖u‖ := by
    calc ‖u‖ ^ 2 = (⟪A.adjoint (x : H), (u : H)⟫_ℂ).re := hsq.trans (congrArg Complex.re hinner)
      _ ≤ ‖⟪A.adjoint (x : H), (u : H)⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖A.adjoint (x : H)‖ * ‖(u : H)‖ := norm_inner_le_norm _ _
      _ = ‖A.adjoint (x : H)‖ * ‖u‖ := by rw [Submodule.norm_coe]
  nlinarith [norm_nonneg u, norm_nonneg (A.adjoint (x : H))]

/-- Second-order commutator identity `[T_j, [T_k†, T_k]] = [[T_j, T_k†], T_k]` for any commuting
tuple `T`. -/
theorem opCommutator_selfCommutator_eq_of_isCommutingTuple {ι : Type*} {T : ι → H →L[ℂ] H}
    (hT : ContinuousLinearMap.IsCommutingTuple T) (j k : ι) :
    opCommutator (T j) (selfCommutator (T k)) =
      opCommutator (opCommutator (T j) (T k).adjoint) (T k) := by
  have hjk : T j * T k = T k * T j := (hT.apply j k).eq
  simp only [selfCommutator_def, opCommutator_def, mul_sub, sub_mul, ← mul_assoc]
  have h2 : T j * T k * (T k).adjoint = T k * T j * (T k).adjoint := by rw [hjk]
  have h3 : (T k).adjoint * T k * T j = (T k).adjoint * T j * T k := by
    rw [mul_assoc, ← hjk, ← mul_assoc]
  rw [h2, h3]
  abel

/-- Imaginary-part commutator identity `[Im(T_j), Im(T_k)] = (i / 2) • Im([T_j†, T_k])` for any
commuting tuple `T`. -/
theorem opCommutator_imaginaryPart_eq_of_isCommutingTuple {ι : Type*} {T : ι → H →L[ℂ] H}
    (hT : ContinuousLinearMap.IsCommutingTuple T) (j k : ι) :
    opCommutator (imaginaryPart (T j) : H →L[ℂ] H) (imaginaryPart (T k) : H →L[ℂ] H) =
      (Complex.I / 2 : ℂ) • (imaginaryPart (opCommutator (T j).adjoint (T k)) : H →L[ℂ] H) := by
  have hc1 : opCommutator (T j) (T k) = 0 := opCommutator_eq_zero_of_isCommutingTuple hT j k
  have hc2 : opCommutator (T j).adjoint (T k).adjoint = 0 := by
    simpa [ContinuousLinearMap.tupleAdjoint_apply] using
      opCommutator_eq_zero_of_isCommutingTuple
        (ContinuousLinearMap.isCommutingTuple_tupleAdjoint hT) j k
  have hlhs : opCommutator (imaginaryPart (T j) : H →L[ℂ] H) (imaginaryPart (T k) : H →L[ℂ] H) =
      (4⁻¹ : ℂ) • (opCommutator (T j).adjoint (T k) - opCommutator (T k).adjoint (T j)) := by
    rw [imaginaryPart_coe_eq_inv_two_mul_I_sub, imaginaryPart_coe_eq_inv_two_mul_I_sub,
      opCommutator_smul_left, opCommutator_smul_right, smul_smul, opCommutator_sub_left,
      opCommutator_sub_right, opCommutator_sub_right, hc1, hc2, zero_sub, sub_zero,
      opCommutator_swap (T j) (T k).adjoint]
    have hcoeff : ((2 * Complex.I)⁻¹ : ℂ) * (2 * Complex.I)⁻¹ = -(4⁻¹ : ℂ) := by
      have := Complex.I_ne_zero; field_simp; ring_nf; simp [Complex.I_sq]
    rw [hcoeff, neg_smul, ← smul_neg]
    congr 1; abel
  have hrhs : (Complex.I / 2 : ℂ) •
      (imaginaryPart (opCommutator (T j).adjoint (T k)) : H →L[ℂ] H) =
      (4⁻¹ : ℂ) • (opCommutator (T j).adjoint (T k) - opCommutator (T k).adjoint (T j)) := by
    rw [imaginaryPart_coe_eq_inv_two_mul_I_sub, adjoint_opCommutator,
      ContinuousLinearMap.adjoint_adjoint, smul_smul]
    have hcoeff : (Complex.I / 2 : ℂ) * (2 * Complex.I)⁻¹ = (4⁻¹ : ℂ) := by
      have := Complex.I_ne_zero; field_simp; ring
    rw [hcoeff]
  rw [hlhs, hrhs]

/-- For a commuting tuple `T`, `imaginaryPart (T j)` and `imaginaryPart (T k)` commute if and only
if `[T_j†, T_k] = [T_k†, T_j]`. -/
theorem commute_imaginaryPart_iff_of_isCommutingTuple {ι : Type*} {T : ι → H →L[ℂ] H}
    (hT : ContinuousLinearMap.IsCommutingTuple T) (j k : ι) :
    Commute (imaginaryPart (T j) : H →L[ℂ] H) (imaginaryPart (T k) : H →L[ℂ] H) ↔
      opCommutator (T j).adjoint (T k) = opCommutator (T k).adjoint (T j) := by
  rw [← opCommutator_eq_zero_iff_commute, opCommutator_imaginaryPart_eq_of_isCommutingTuple hT,
    imaginaryPart_coe_eq_inv_two_mul_I_sub, adjoint_opCommutator,
    ContinuousLinearMap.adjoint_adjoint, smul_smul]
  have hne : (Complex.I / 2 : ℂ) * (2 * Complex.I)⁻¹ ≠ 0 :=
    mul_ne_zero (div_ne_zero Complex.I_ne_zero two_ne_zero)
      (inv_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero))
  rw [smul_eq_zero_iff_right hne, sub_eq_zero]

end CompleteTuples
end Tuples

/-! ### 3. Operator tuple classes, induced CP map, joint hyponormality, and sum-hyponormality -/

section TupleClasses
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An operator tuple `T` is *normal* if it is commuting and every coordinate `T j` is normal. -/
def IsNormalTuple {ι : Type*} (T : ι → H →L[ℂ] H) : Prop :=
  ContinuousLinearMap.IsCommutingTuple T ∧ ∀ j, IsStarNormal (T j)
/-- Unfolding of `IsNormalTuple`. -/
theorem isNormalTuple_def {ι : Type*} (T : ι → H →L[ℂ] H) :
    IsNormalTuple T = (ContinuousLinearMap.IsCommutingTuple T ∧ ∀ j, IsStarNormal (T j)) := by rfl
/-- Pointwise characterization of `IsNormalTuple`. -/
@[simp, grind =] theorem isNormalTuple_iff {ι : Type*} {T : ι → H →L[ℂ] H} :
    IsNormalTuple T ↔ ContinuousLinearMap.IsCommutingTuple T ∧ ∀ j, IsStarNormal (T j) := by rfl

/-- Characterization of `IsNormalTuple` via vanishing self-commutators. -/
theorem isNormalTuple_iff_selfCommutator_eq_zero {ι : Type*} {T : ι → H →L[ℂ] H} :
    IsNormalTuple T ↔ ContinuousLinearMap.IsCommutingTuple T ∧ ∀ j, selfCommutator (T j) = 0 := by
  simp_rw [isNormalTuple_iff, isStarNormal_iff_selfCommutator_eq_zero]

/-- An operator tuple `T` is *essentially normal* if it is commuting and every coordinate `T j`
satisfies `ContinuousLinearMap.IsEssentiallyNormal (T j)`. -/
def IsEssentiallyNormalTuple {ι : Type*} (T : ι → H →L[ℂ] H) : Prop :=
  ContinuousLinearMap.IsCommutingTuple T ∧ ∀ j, (T j).IsEssentiallyNormal
/-- Unfolding of `IsEssentiallyNormalTuple`. -/
theorem isEssentiallyNormalTuple_def {ι : Type*} (T : ι → H →L[ℂ] H) :
    IsEssentiallyNormalTuple T =
      (ContinuousLinearMap.IsCommutingTuple T ∧ ∀ j, (T j).IsEssentiallyNormal) := by rfl
/-- Pointwise characterization of `IsEssentiallyNormalTuple`. -/
@[simp, grind =] theorem isEssentiallyNormalTuple_iff {ι : Type*} {T : ι → H →L[ℂ] H} :
    IsEssentiallyNormalTuple T ↔
      ContinuousLinearMap.IsCommutingTuple T ∧ ∀ j, (T j).IsEssentiallyNormal := by rfl

/-- Characterization of `IsEssentiallyNormalTuple` via compactness of `[T_j†, T_j]`. -/
theorem isEssentiallyNormalTuple_iff_isCompactOperator_selfCommutator {ι : Type*}
    {T : ι → H →L[ℂ] H} :
    IsEssentiallyNormalTuple T ↔
      ContinuousLinearMap.IsCommutingTuple T ∧ ∀ j, IsCompactOperator (selfCommutator (T j)) := by
  simp only [isEssentiallyNormalTuple_iff, ContinuousLinearMap.isEssentiallyNormal_iff,
    selfCommutator_eq_sub, ContinuousLinearMap.star_eq_adjoint]

/-- Every normal tuple is essentially normal. -/
theorem IsNormalTuple.isEssentiallyNormalTuple {ι : Type*} {T : ι → H →L[ℂ] H}
    (hT : IsNormalTuple T) : IsEssentiallyNormalTuple T :=
  ⟨hT.1, fun j ↦
    let _ : IsStarNormal (T j) := hT.2 j
    ContinuousLinearMap.IsEssentiallyNormal.of_isStarNormal (T j)⟩

omit [CompleteSpace H] in
/-- An operator tuple `T` is *completely nonnormal* if no nonzero closed `T`-reducing subspace `M`
reduces `T` to a normal tuple. -/
def IsCompletelyNonnormalTuple {ι : Type*} (T : ι → H →L[ℂ] H) : Prop :=
  ∀ (M : Submodule ℂ H) [CompleteSpace M], M ≠ ⊥ → ∀ (hM : IsTupleReducing T M),
    ¬ IsNormalTuple (ContinuousLinearMap.tupleRestrict hM.isTupleInvariant)
omit [CompleteSpace H] in
/-- Unfolding of `IsCompletelyNonnormalTuple`. -/
theorem isCompletelyNonnormalTuple_def {ι : Type*} (T : ι → H →L[ℂ] H) :
    IsCompletelyNonnormalTuple T =
      ∀ (M : Submodule ℂ H) [CompleteSpace M], M ≠ ⊥ → ∀ (hM : IsTupleReducing T M),
        ¬ IsNormalTuple (ContinuousLinearMap.tupleRestrict hM.isTupleInvariant) := by rfl
omit [CompleteSpace H] in
/-- Pointwise characterization of `IsCompletelyNonnormalTuple`. -/
@[simp, grind =] theorem isCompletelyNonnormalTuple_iff {ι : Type*} {T : ι → H →L[ℂ] H} :
    IsCompletelyNonnormalTuple T ↔
      ∀ (M : Submodule ℂ H) [CompleteSpace M], M ≠ ⊥ → ∀ (hM : IsTupleReducing T M),
        ¬ IsNormalTuple (ContinuousLinearMap.tupleRestrict hM.isTupleInvariant) := by rfl

/-- Any doubly commuting tuple in the sense of `OperatorDilation.IsDoublyCommuting` is a commuting
tuple. -/
theorem isCommutingTuple_of_isDoublyCommuting {ι : Type*} {T : ι → H →L[ℂ] H}
    (hT : OperatorDilation.IsDoublyCommuting T) : ContinuousLinearMap.IsCommutingTuple T :=
  (ContinuousLinearMap.isCommutingTuple_iff T).mpr fun j k ↦
    (OperatorDilation.isDoublyCommuting_iff.mp hT).1 j k

/-- In any doubly commuting tuple `T`, `(T j)†` commutes with `T k` for `j ≠ k`. -/
theorem commute_adjoint_of_isDoublyCommuting {ι : Type*} {T : ι → H →L[ℂ] H}
    (hT : OperatorDilation.IsDoublyCommuting T) {j k : ι} (hjk : j ≠ k) :
    Commute (T j).adjoint (T k) :=
  (OperatorDilation.isDoublyCommuting_iff.mp hT).2 k j hjk.symm

/-- Equivalence between `OperatorDilation.IsDoublyCommuting` and the `Commute` formulation. -/
theorem isDoublyCommuting_iff_commute {ι : Type*} {T : ι → H →L[ℂ] H} :
    OperatorDilation.IsDoublyCommuting T ↔
      ContinuousLinearMap.IsCommutingTuple T ∧ ∀ j k, j ≠ k → Commute (T j).adjoint (T k) :=
  ⟨fun h ↦ ⟨isCommutingTuple_of_isDoublyCommuting h, fun _ _ hjk ↦
      commute_adjoint_of_isDoublyCommuting h hjk⟩,
    fun ⟨h1, h2⟩ ↦ OperatorDilation.isDoublyCommuting_iff.mpr
      ⟨fun j k ↦ (h1.apply j k).eq, fun j k hjk ↦ (h2 k j hjk.symm).eq⟩⟩

/-- By Fuglede–Putnam, every normal tuple satisfies `[T_j†, T_k] = 0` for all `j, k`. -/
theorem IsNormalTuple.commute_adjoint {ι : Type*} {T : ι → H →L[ℂ] H} (hT : IsNormalTuple T)
    (j k : ι) : Commute (T j).adjoint (T k) := by
  simpa [ContinuousLinearMap.star_eq_adjoint] using (hT.2 j).commute_star_left (hT.1.apply j k)

/-- Every normal tuple is doubly commuting (`OperatorDilation.IsDoublyCommuting`). -/
theorem IsNormalTuple.isDoublyCommuting {ι : Type*} {T : ι → H →L[ℂ] H}
    (hT : IsNormalTuple T) : OperatorDilation.IsDoublyCommuting T :=
  OperatorDilation.isDoublyCommuting_iff.mpr
    ⟨fun j k ↦ (hT.1.apply j k).eq, fun j k _ ↦ (hT.commute_adjoint k j).eq⟩

/-- Every doubly commuting tuple has pairwise commuting imaginary parts. -/
theorem commute_imaginaryPart_of_isDoublyCommuting {ι : Type*} {T : ι → H →L[ℂ] H}
    (hT : OperatorDilation.IsDoublyCommuting T) (j k : ι) :
    Commute (imaginaryPart (T j) : H →L[ℂ] H) (imaginaryPart (T k) : H →L[ℂ] H) := by
  by_cases hjk : j = k
  · subst hjk; exact Commute.refl _
  · rw [commute_imaginaryPart_iff_of_isCommutingTuple (isCommutingTuple_of_isDoublyCommuting hT),
      (opCommutator_eq_zero_iff_commute _ _).mpr (commute_adjoint_of_isDoublyCommuting hT hjk),
      (opCommutator_eq_zero_iff_commute _ _).mpr
        (commute_adjoint_of_isDoublyCommuting hT (Ne.symm hjk))]

/-- The completely positive map `X ↦ ∑ j, (T j)† * X * T j` induced by a finite operator tuple
`T`. -/
def tupleCPMap {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] H) : (H →L[ℂ] H) →CP (H →L[ℂ] H) where
  toLinearMap :=
    { toFun X := ∑ j, (T j).adjoint * X * T j
      map_add' _ _ := by simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' _ _ := by simp_rw [mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum]; rfl }
  map_cstarMatrix_nonneg' k M hM := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg] at hM ⊢
    intro v
    change 0 ≤ ∑ r : Fin k, ∑ s : Fin k,
      star (v r) * (∑ j : ι, (T j).adjoint * M r s * T j) * v s
    have hswap : (∑ r : Fin k, ∑ s : Fin k,
          star (v r) * (∑ j : ι, (T j).adjoint * M r s * T j) * v s) =
        ∑ j : ι, ∑ r : Fin k, ∑ s : Fin k, star (T j * v r) * M r s * (T j * v s) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, star_mul, ContinuousLinearMap.star_eq_adjoint,
        mul_assoc]
      exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    exact hswap ▸ Finset.sum_nonneg fun j _ ↦ hM fun r ↦ T j * v r

/-- Function-level unfolding of `tupleCPMap`. -/
theorem tupleCPMap_def {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] H) :
    (tupleCPMap T : (H →L[ℂ] H) → (H →L[ℂ] H)) = fun X ↦ ∑ j, (T j).adjoint * X * T j := by rfl
/-- Evaluation formula `tupleCPMap T X = ∑ j, (T j)† * X * T j`. -/
@[simp, grind =] theorem tupleCPMap_apply {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] H)
    (X : H →L[ℂ] H) : tupleCPMap T X = ∑ j, (T j).adjoint * X * T j := by rfl
/-- Value of `tupleCPMap T` at the identity operator `1`. -/
theorem tupleCPMap_one {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] H) :
    tupleCPMap T (1 : H →L[ℂ] H) = ∑ j, (T j).adjoint * T j := by simp

/-- Inner-product formula for `tupleCPMap T X`. -/
theorem inner_tupleCPMap_apply {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] H) (X : H →L[ℂ] H)
    (ξ η : H) : ⟪(tupleCPMap T X : H →L[ℂ] H) ξ, η⟫_ℂ = ∑ j, ⟪X (T j ξ), T j η⟫_ℂ := by
  simp [tupleCPMap_apply, sum_apply, ContinuousLinearMap.adjoint_inner_left]

/-- Quadratic form of `tupleCPMap T 1`: `⟪tupleCPMap T 1 ξ, ξ⟫ = ∑ j, ‖T j ξ‖²`. -/
theorem inner_tupleCPMap_one_self {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] H) (ξ : H) :
    ⟪(tupleCPMap T (1 : H →L[ℂ] H) : H →L[ℂ] H) ξ, ξ⟫_ℂ = ∑ j, (‖T j ξ‖ ^ 2 : ℂ) := by
  rw [inner_tupleCPMap_apply]
  simp [inner_self_eq_norm_sq_to_K]

/-- Athavale's block commutator operator `⟦T†, T⟧ = ([T_k†, T_j])_{j,k}` on
`PiLp 2 (fun _ : ι ↦ H)`. -/
def commutatorBlockOp {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] H) :
    PiLp 2 (fun _ : ι ↦ H) →L[ℂ] PiLp 2 (fun _ : ι ↦ H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ↦ H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun j ↦ ∑ k, opCommutator (T k).adjoint (T j) ∘L
      PiLp.proj 2 (fun _ : ι ↦ H) k
/-- Operator-level unfolding of `commutatorBlockOp`. -/
theorem commutatorBlockOp_def {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] H) :
    commutatorBlockOp T =
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ↦ H)).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi fun j ↦ ∑ k, opCommutator (T k).adjoint (T j) ∘L
          PiLp.proj 2 (fun _ : ι ↦ H) k := by rfl

/-- Coordinatewise evaluation `(commutatorBlockOp T x) j = ∑ k, [T_k†, T_j] (x k)`. -/
@[simp, grind =] theorem commutatorBlockOp_apply {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] H)
    (x : PiLp 2 (fun _ : ι ↦ H)) (j : ι) :
    commutatorBlockOp T x j = ∑ k, opCommutator (T k).adjoint (T j) (x k) := by
  simp [commutatorBlockOp_def]

/-- Matrix entries of `commutatorBlockOp T` are `(j, k) ↦ [T_k†, T_j]`. -/
@[simp] theorem piLpEntry_commutatorBlockOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ι → H →L[ℂ] H) (j k : ι) :
    (commutatorBlockOp T).piLpEntry j k = opCommutator (T k).adjoint (T j) := by
  ext ξ
  rw [ContinuousLinearMap.piLpEntry_apply, commutatorBlockOp_apply, Finset.sum_eq_single k]
  · simp
  · intro m _ hmk; simp [hmk]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Inner-product expansion of `commutatorBlockOp T`. -/
theorem inner_commutatorBlockOp_eq {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] H)
    (x y : PiLp 2 (fun _ : ι ↦ H)) :
    ⟪commutatorBlockOp T x, y⟫_ℂ =
      ∑ j, ∑ k, ⟪opCommutator (T k).adjoint (T j) (x k), y j⟫_ℂ := by
  simp only [PiLp.inner_apply, commutatorBlockOp_apply, sum_inner]

/-- `commutatorBlockOp T` is always self-adjoint on `PiLp 2 (fun _ : ι ↦ H)`. -/
theorem isSelfAdjoint_commutatorBlockOp {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] H) :
    IsSelfAdjoint (commutatorBlockOp T) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [inner_commutatorBlockOp_eq, PiLp.inner_apply]
  simp only [commutatorBlockOp_apply, inner_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_opCommutator,
    ContinuousLinearMap.adjoint_adjoint]

/-- Athavale's joint *hyponormality* of an operator tuple `T`: `T` commutes and
`commutatorBlockOp T` is positive semidefinite. -/
def IsHyponormalTuple {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] H) : Prop :=
  ContinuousLinearMap.IsCommutingTuple T ∧ (commutatorBlockOp T).IsPositive
/-- Unfolding of `IsHyponormalTuple`. -/
theorem isHyponormalTuple_def {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] H) :
    IsHyponormalTuple T =
      (ContinuousLinearMap.IsCommutingTuple T ∧ (commutatorBlockOp T).IsPositive) := by rfl
/-- Pointwise characterization of `IsHyponormalTuple`. -/
@[simp, grind =] theorem isHyponormalTuple_iff {ι : Type*} [Fintype ι] {T : ι → H →L[ℂ] H} :
    IsHyponormalTuple T ↔
      ContinuousLinearMap.IsCommutingTuple T ∧ (commutatorBlockOp T).IsPositive := by rfl

/-- Order characterization
`IsHyponormalTuple T ↔ ContinuousLinearMap.IsCommutingTuple T ∧ 0 ≤ commutatorBlockOp T`. -/
theorem isHyponormalTuple_iff_nonneg {ι : Type*} [Fintype ι] {T : ι → H →L[ℂ] H} :
    IsHyponormalTuple T ↔ ContinuousLinearMap.IsCommutingTuple T ∧ 0 ≤ commutatorBlockOp T := by
  rw [isHyponormalTuple_iff, ContinuousLinearMap.nonneg_iff_isPositive]

/-- Quadratic-form characterization of `IsHyponormalTuple`. -/
theorem isHyponormalTuple_iff_forall_sum_inner_nonneg {ι : Type*} [Fintype ι]
    {T : ι → H →L[ℂ] H} :
    IsHyponormalTuple T ↔ ContinuousLinearMap.IsCommutingTuple T ∧
      ∀ x : PiLp 2 (fun _ : ι ↦ H),
        0 ≤ ∑ j, ∑ k, ⟪opCommutator (T k).adjoint (T j) (x k), x j⟫_ℂ := by
  rw [isHyponormalTuple_iff, ContinuousLinearMap.isPositive_iff']
  simp_rw [isSelfAdjoint_commutatorBlockOp T, true_and, inner_commutatorBlockOp_eq]

/-- Every normal tuple has zero commutator block matrix. -/
theorem IsNormalTuple.commutatorBlockOp_eq_zero {ι : Type*} [Fintype ι] {T : ι → H →L[ℂ] H}
    (hT : IsNormalTuple T) : commutatorBlockOp T = 0 := by
  ext x j; simp [(opCommutator_eq_zero_iff_commute _ _).mpr (hT.commute_adjoint _ _)]

/-- Every normal tuple is jointly hyponormal. -/
theorem IsNormalTuple.isHyponormalTuple {ι : Type*} [Fintype ι] {T : ι → H →L[ℂ] H}
    (hT : IsNormalTuple T) : IsHyponormalTuple T := by
  rw [isHyponormalTuple_iff, hT.commutatorBlockOp_eq_zero]
  exact ⟨hT.1, ContinuousLinearMap.isPositive_zero⟩

/-- Every coordinate of a jointly hyponormal tuple is individually hyponormal. -/
theorem IsHyponormalTuple.isHyponormal {ι : Type*} [Fintype ι] {T : ι → H →L[ℂ] H}
    (hT : IsHyponormalTuple T) (j : ι) : (T j).IsHyponormal := by
  classical
  rw [isHyponormal_iff_selfCommutator_nonneg, ContinuousLinearMap.nonneg_iff_isPositive,
    ContinuousLinearMap.isPositive_iff']
  refine ⟨isSelfAdjoint_selfCommutator (T j), fun ξ ↦ ?_⟩
  let w : PiLp 2 (fun _ : ι ↦ H) := WithLp.toLp 2 (Pi.single j ξ)
  have hpos := (isHyponormalTuple_iff_forall_sum_inner_nonneg.mp hT).2 w
  have hsingle : (∑ m, ∑ k, ⟪opCommutator (T k).adjoint (T m) (w k), w m⟫_ℂ) =
      ⟪selfCommutator (T j) ξ, ξ⟫_ℂ := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single j]
      · simp [w, selfCommutator_def]
      · intro k _ hkj; simp [w, Pi.single_eq_of_ne hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro m _ hmj
      exact Finset.sum_eq_zero fun k _ ↦ by simp [w, Pi.single_eq_of_ne hmj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rwa [hsingle] at hpos

/-- Evaluating `commutatorBlockOp T` on `k ↦ T k ξ` yields `⟪(φ_T(φ_T(1)) - φ_T(1)²) ξ, ξ⟫`. -/
theorem inner_commutatorBlockOp_tuple_eq_of_isCommutingTuple {ι : Type*} [Fintype ι]
    {T : ι → H →L[ℂ] H} (hT : ContinuousLinearMap.IsCommutingTuple T) (ξ : H) :
    ⟪commutatorBlockOp T (WithLp.toLp 2 fun k ↦ T k ξ), WithLp.toLp 2 fun k ↦ T k ξ⟫_ℂ =
      ⟪((tupleCPMap T (tupleCPMap T (1 : H →L[ℂ] H)) : H →L[ℂ] H) -
          (tupleCPMap T (1 : H →L[ℂ] H) : H →L[ℂ] H) ^ 2) ξ, ξ⟫_ℂ := by
  rw [inner_commutatorBlockOp_eq]
  have hterm (j k : ι) :
      ⟪opCommutator (T k).adjoint (T j) (T k ξ), T j ξ⟫_ℂ =
        ⟪T k (T j ξ), T k (T j ξ)⟫_ℂ - ⟪(T k).adjoint (T k ξ), (T j).adjoint (T j ξ)⟫_ℂ := by
    have ha : ⟪(T k).adjoint (T j (T k ξ)), T j ξ⟫_ℂ = ⟪T k (T j ξ), T k (T j ξ)⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_left]
      have hc : T j (T k ξ) = T k (T j ξ) :=
        congrArg (fun S : H →L[ℂ] H ↦ S ξ) (hT.apply j k).eq
      rw [hc]
    have hb : ⟪T j ((T k).adjoint (T k ξ)), T j ξ⟫_ℂ =
        ⟪(T k).adjoint (T k ξ), (T j).adjoint (T j ξ)⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_right (T j) _ _).symm
    rw [opCommutator_apply, inner_sub_left, ha, hb]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have h1 : (∑ j, ∑ k, ⟪T k (T j ξ), T k (T j ξ)⟫_ℂ) =
      ⟪(tupleCPMap T (tupleCPMap T (1 : H →L[ℂ] H)) : H →L[ℂ] H) ξ, ξ⟫_ℂ := by
    rw [inner_tupleCPMap_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_tupleCPMap_one_self]
    simp [inner_self_eq_norm_sq_to_K]
  have h2 : (∑ j, ∑ k, ⟪(T k).adjoint (T k ξ), (T j).adjoint (T j ξ)⟫_ℂ) =
      ⟪((tupleCPMap T (1 : H →L[ℂ] H) : H →L[ℂ] H) ^ 2) ξ, ξ⟫_ℂ := by
    set P : H →L[ℂ] H := tupleCPMap T (1 : H →L[ℂ] H)
    have hpos : 0 ≤ P := map_nonneg (tupleCPMap T) zero_le_one
    have hsa : P.adjoint = P :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hpos).isSelfAdjoint.adjoint_eq
    have hmul : (P ^ 2) ξ = P (P ξ) := by rw [sq]; rfl
    rw [hmul, ← ContinuousLinearMap.adjoint_inner_right, hsa]
    have hPξ : P ξ = ∑ j, (T j).adjoint (T j ξ) := by simp [P]
    rw [hPξ, sum_inner, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (inner_sum _ _ _).symm
  rw [h1, h2, ← inner_sub_left]; rfl

/-- Chavan–Sholapurkar inequality: for any jointly hyponormal tuple `T`,
`(tupleCPMap T 1) ^ 2 ≤ tupleCPMap T (tupleCPMap T 1)`. -/
theorem IsHyponormalTuple.sq_tupleCPMap_one_le {ι : Type*} [Fintype ι] {T : ι → H →L[ℂ] H}
    (hT : IsHyponormalTuple T) :
    (tupleCPMap T (1 : H →L[ℂ] H) : H →L[ℂ] H) ^ 2 ≤
      tupleCPMap T (tupleCPMap T (1 : H →L[ℂ] H)) := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff']
  have hsa1 : IsSelfAdjoint (tupleCPMap T (1 : H →L[ℂ] H) : H →L[ℂ] H) :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (map_nonneg (tupleCPMap T) zero_le_one)).isSelfAdjoint
  have hsa2 : IsSelfAdjoint (tupleCPMap T (tupleCPMap T (1 : H →L[ℂ] H)) : H →L[ℂ] H) :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (map_nonneg (tupleCPMap T) (map_nonneg (tupleCPMap T) zero_le_one))).isSelfAdjoint
  refine ⟨hsa2.sub (hsa1.pow 2), fun ξ ↦ ?_⟩
  rw [← inner_commutatorBlockOp_tuple_eq_of_isCommutingTuple hT.1 ξ]
  exact hT.2.inner_nonneg_left _

/-- The *tuple commutator* `[T†, T] = ∑ j, [T_j†, T_j]` of a finite operator tuple `T`. -/
def tupleCommutator {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] H) : H →L[ℂ] H :=
  ∑ j, selfCommutator (T j)
/-- Operator-level unfolding of `tupleCommutator`. -/
theorem tupleCommutator_def {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] H) :
    tupleCommutator T = ∑ j, selfCommutator (T j) := by rfl
/-- Pointwise evaluation of `tupleCommutator`. -/
@[simp, grind =] theorem tupleCommutator_apply {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] H)
    (x : H) : tupleCommutator T x = ∑ j, selfCommutator (T j) x := by
  simp [tupleCommutator_def, sum_apply]

/-- `tupleCommutator T` is the operator trace `∑ j, (commutatorBlockOp T).piLpEntry j j`. -/
theorem tupleCommutator_eq_sum_piLpEntry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ι → H →L[ℂ] H) :
    tupleCommutator T = ∑ j, (commutatorBlockOp T).piLpEntry j j := by
  simp [tupleCommutator_def, selfCommutator_def]

/-- Decomposition
`tupleCommutator T = tupleCPMap T 1 - tupleCPMap (ContinuousLinearMap.tupleAdjoint T) 1`. -/
theorem tupleCommutator_eq_tupleCPMap_sub {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] H) :
    tupleCommutator T =
      tupleCPMap T (1 : H →L[ℂ] H) -
        tupleCPMap (ContinuousLinearMap.tupleAdjoint T) (1 : H →L[ℂ] H) := by
  simp [tupleCommutator_def, selfCommutator_eq_sub, ContinuousLinearMap.tupleAdjoint_apply,
    Finset.sum_sub_distrib]

/-- `tupleCommutator T` is always self-adjoint. -/
theorem isSelfAdjoint_tupleCommutator {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] H) :
    IsSelfAdjoint (tupleCommutator T) := by
  rw [isSelfAdjoint_iff, tupleCommutator_def, star_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (isSelfAdjoint_selfCommutator (T j)).star_eq

/-- Taking `ContinuousLinearMap.tupleAdjoint` negates `tupleCommutator`: `[T, T†] = -[T†, T]`. -/
@[simp] theorem tupleCommutator_tupleAdjoint {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] H) :
    tupleCommutator (ContinuousLinearMap.tupleAdjoint T) = -tupleCommutator T := by
  simp [tupleCommutator_def, ContinuousLinearMap.tupleAdjoint_apply, Finset.sum_neg_distrib]

/-- Scalar shifts preserve `tupleCommutator`: `[(T - μ)†, T - μ] = [T†, T]`. -/
@[simp] theorem tupleCommutator_tupleShift {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] H)
    (μ : ι → ℂ) :
    tupleCommutator (ContinuousLinearMap.tupleShift T μ) = tupleCommutator T := by
  simp [tupleCommutator_def, ContinuousLinearMap.tupleShift_apply]

/-- Quadratic form of `tupleCommutator`: `⟪[T†, T] x, x⟫ = ∑ j, (‖T j x‖² - ‖(T j)† x‖²)`. -/
theorem inner_tupleCommutator_eq {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] H) (x : H) :
    ⟪tupleCommutator T x, x⟫_ℂ =
      ∑ j, ((‖T j x‖ ^ 2 : ℂ) - (‖(T j).adjoint x‖ ^ 2 : ℂ)) := by
  rw [tupleCommutator_apply, sum_inner]
  exact Finset.sum_congr rfl fun j _ ↦ inner_selfCommutator_eq (T j) x

/-- Real quadratic form of `tupleCommutator`: `re ⟪[T†, T] x, x⟫ = ∑ j, (‖T j x‖² - ‖(T j)† x‖²)`.
-/
theorem re_inner_tupleCommutator_eq {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] H) (x : H) :
    (⟪tupleCommutator T x, x⟫_ℂ).re = ∑ j, (‖T j x‖ ^ 2 - ‖(T j).adjoint x‖ ^ 2) := by
  rw [inner_tupleCommutator_eq, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  norm_cast

/-- A finite operator tuple `T` is *sum-normal* if it commutes and `[T†, T] = 0`. -/
def IsSumNormal {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] H) : Prop :=
  ContinuousLinearMap.IsCommutingTuple T ∧ tupleCommutator T = 0
/-- Unfolding of `IsSumNormal`. -/
theorem isSumNormal_def {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] H) :
    IsSumNormal T = (ContinuousLinearMap.IsCommutingTuple T ∧ tupleCommutator T = 0) := by rfl
/-- Pointwise characterization of `IsSumNormal`. -/
@[simp, grind =] theorem isSumNormal_iff {ι : Type*} [Fintype ι] {T : ι → H →L[ℂ] H} :
    IsSumNormal T ↔ ContinuousLinearMap.IsCommutingTuple T ∧ tupleCommutator T = 0 := by rfl

/-- A finite operator tuple `T` is *sum-hyponormal* if it commutes and `0 ≤ [T†, T]`. -/
def IsSumHyponormal {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] H) : Prop :=
  ContinuousLinearMap.IsCommutingTuple T ∧ 0 ≤ tupleCommutator T
/-- Unfolding of `IsSumHyponormal`. -/
theorem isSumHyponormal_def {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] H) :
    IsSumHyponormal T =
      (ContinuousLinearMap.IsCommutingTuple T ∧ 0 ≤ tupleCommutator T) := by rfl
/-- Pointwise characterization of `IsSumHyponormal`. -/
@[simp, grind =] theorem isSumHyponormal_iff {ι : Type*} [Fintype ι] {T : ι → H →L[ℂ] H} :
    IsSumHyponormal T ↔ ContinuousLinearMap.IsCommutingTuple T ∧ 0 ≤ tupleCommutator T := by rfl

/-- Norm-square characterization of `IsSumHyponormal`:
`IsSumHyponormal T ↔
ContinuousLinearMap.IsCommutingTuple T ∧ ∀ x, ∑ j, ‖(T j)† x‖² ≤ ∑ j, ‖T j x‖²`. -/
theorem isSumHyponormal_iff_forall_sum_norm_sq_le {ι : Type*} [Fintype ι] {T : ι → H →L[ℂ] H} :
    IsSumHyponormal T ↔
      ContinuousLinearMap.IsCommutingTuple T ∧
        ∀ x : H, ∑ j, ‖(T j).adjoint x‖ ^ 2 ≤ ∑ j, ‖T j x‖ ^ 2 := by
  rw [isSumHyponormal_iff, ContinuousLinearMap.nonneg_iff_isPositive,
    ContinuousLinearMap.isPositive_def']
  refine and_congr_right'
    ⟨fun ⟨_, h⟩ x ↦ ?_, fun h ↦ ⟨isSelfAdjoint_tupleCommutator T, fun x ↦ ?_⟩⟩
  · have hx := h x
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex,
      re_inner_tupleCommutator_eq, Finset.sum_sub_distrib, sub_nonneg] at hx
    exact hx
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex,
      re_inner_tupleCommutator_eq, Finset.sum_sub_distrib, sub_nonneg]
    exact h x

/-- Norm-square characterization of `IsSumNormal`:
`IsSumNormal T ↔
ContinuousLinearMap.IsCommutingTuple T ∧ ∀ x, ∑ j, ‖T j x‖² = ∑ j, ‖(T j)† x‖²`. -/
theorem isSumNormal_iff_forall_sum_norm_sq_eq {ι : Type*} [Fintype ι] {T : ι → H →L[ℂ] H} :
    IsSumNormal T ↔
      ContinuousLinearMap.IsCommutingTuple T ∧
        ∀ x : H, ∑ j, ‖T j x‖ ^ 2 = ∑ j, ‖(T j).adjoint x‖ ^ 2 := by
  have hzero : tupleCommutator T = 0 ↔ 0 ≤ tupleCommutator T ∧ 0 ≤ -tupleCommutator T := by
    rw [neg_nonneg]
    exact ⟨fun h ↦ ⟨h.symm ▸ le_rfl, h.symm ▸ le_rfl⟩, fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1⟩
  rw [isSumNormal_iff, hzero, ← tupleCommutator_tupleAdjoint]
  refine ⟨fun ⟨hc, h1, h2⟩ ↦ ⟨hc, fun x ↦ ?_⟩, fun ⟨hc, h⟩ ↦ ⟨hc, ?_, ?_⟩⟩
  · have hle1 := (isSumHyponormal_iff_forall_sum_norm_sq_le.mp ⟨hc, h1⟩).2 x
    have hle2 := (isSumHyponormal_iff_forall_sum_norm_sq_le.mp
      ⟨(ContinuousLinearMap.isCommutingTuple_tupleAdjoint_iff T).mpr hc, h2⟩).2 x
    simp only [ContinuousLinearMap.tupleAdjoint_apply, ContinuousLinearMap.adjoint_adjoint] at hle2
    exact le_antisymm hle2 hle1
  · exact (isSumHyponormal_iff_forall_sum_norm_sq_le.mpr ⟨hc, fun x ↦ (h x).symm.le⟩).2
  · refine (isSumHyponormal_iff_forall_sum_norm_sq_le.mpr
      ⟨(ContinuousLinearMap.isCommutingTuple_tupleAdjoint_iff T).mpr hc, fun x ↦ ?_⟩).2
    simp [h x]

/-- Operator-order reformulation
`tupleCPMap (ContinuousLinearMap.tupleAdjoint T) 1 ≤ tupleCPMap T 1`. -/
theorem IsSumHyponormal.tupleCPMap_tupleAdjoint_one_le {ι : Type*} [Fintype ι]
    {T : ι → H →L[ℂ] H} (hT : IsSumHyponormal T) :
    (tupleCPMap (ContinuousLinearMap.tupleAdjoint T) (1 : H →L[ℂ] H) : H →L[ℂ] H) ≤
      tupleCPMap T (1 : H →L[ℂ] H) := by
  rw [← sub_nonneg, ← tupleCommutator_eq_tupleCPMap_sub]
  exact hT.2

/-- Every normal tuple is sum-normal. -/
theorem IsNormalTuple.isSumNormal {ι : Type*} [Fintype ι] {T : ι → H →L[ℂ] H}
    (hT : IsNormalTuple T) : IsSumNormal T := by
  rw [isNormalTuple_iff_selfCommutator_eq_zero] at hT
  exact ⟨hT.1, by simp [tupleCommutator_def, hT.2]⟩

/-- Every sum-normal tuple is sum-hyponormal. -/
theorem IsSumNormal.isSumHyponormal {ι : Type*} [Fintype ι] {T : ι → H →L[ℂ] H}
    (hT : IsSumNormal T) : IsSumHyponormal T := ⟨hT.1, hT.2.symm ▸ le_rfl⟩

/-- Every normal tuple is sum-hyponormal. -/
theorem IsNormalTuple.isSumHyponormal {ι : Type*} [Fintype ι] {T : ι → H →L[ℂ] H}
    (hT : IsNormalTuple T) : IsSumHyponormal T := hT.isSumNormal.isSumHyponormal

/-- A commuting tuple of hyponormal operators is sum-hyponormal. -/
theorem isSumHyponormal_of_forall_isHyponormal {ι : Type*} [Fintype ι]
    {T : ι → H →L[ℂ] H} (hT : ContinuousLinearMap.IsCommutingTuple T)
    (h : ∀ j, (T j).IsHyponormal) : IsSumHyponormal T :=
  ⟨hT, Finset.sum_nonneg fun j _ ↦ (isHyponormal_iff_selfCommutator_nonneg (T j)).mp (h j)⟩

/-- Every jointly hyponormal tuple is sum-hyponormal. -/
theorem IsHyponormalTuple.isSumHyponormal {ι : Type*} [Fintype ι] {T : ι → H →L[ℂ] H}
    (hT : IsHyponormalTuple T) : IsSumHyponormal T :=
  isSumHyponormal_of_forall_isHyponormal hT.1 hT.isHyponormal

/-- Scalar shifts preserve `IsSumNormal`. -/
theorem isSumNormal_tupleShift_iff {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] H) (μ : ι → ℂ) :
    IsSumNormal (ContinuousLinearMap.tupleShift T μ) ↔ IsSumNormal T := by
  rw [isSumNormal_iff, isSumNormal_iff, ContinuousLinearMap.isCommutingTuple_tupleShift_iff,
    tupleCommutator_tupleShift]

/-- Scalar shifts preserve `IsSumHyponormal`. -/
theorem isSumHyponormal_tupleShift_iff {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] H) (μ : ι → ℂ) :
    IsSumHyponormal (ContinuousLinearMap.tupleShift T μ) ↔ IsSumHyponormal T := by
  rw [isSumHyponormal_iff, isSumHyponormal_iff,
    ContinuousLinearMap.isCommutingTuple_tupleShift_iff, tupleCommutator_tupleShift]

/-- Single-operator (`d = 1`) equivalence between `IsNormalTuple` and `IsStarNormal`. -/
theorem isNormalTuple_fin_one_iff (T : Fin 1 → H →L[ℂ] H) :
    IsNormalTuple T ↔ IsStarNormal (T 0) := by
  rw [isNormalTuple_iff, ContinuousLinearMap.isCommutingTuple_iff]
  exact ⟨fun h ↦ h.2 0, fun h ↦ ⟨fun j k ↦ by fin_cases j; fin_cases k; rfl,
    fun j ↦ by fin_cases j; exact h⟩⟩

/-- Single-operator (`d = 1`) equivalence between `IsSumNormal` and `IsStarNormal`. -/
theorem isSumNormal_fin_one_iff (T : Fin 1 → H →L[ℂ] H) :
    IsSumNormal T ↔ IsStarNormal (T 0) := by
  rw [isSumNormal_iff, ContinuousLinearMap.isCommutingTuple_iff,
    isStarNormal_iff_selfCommutator_eq_zero, tupleCommutator_def, Fin.sum_univ_one]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun j k ↦ by fin_cases j; fin_cases k; rfl, h⟩⟩

/-- Single-operator (`d = 1`) equivalence between `IsSumHyponormal` and `IsHyponormal`. -/
theorem isSumHyponormal_fin_one_iff (T : Fin 1 → H →L[ℂ] H) :
    IsSumHyponormal T ↔ (T 0).IsHyponormal := by
  rw [isSumHyponormal_iff, ContinuousLinearMap.isCommutingTuple_iff,
    isHyponormal_iff_selfCommutator_nonneg, tupleCommutator_def, Fin.sum_univ_one]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun j k ↦ by fin_cases j; fin_cases k; rfl, h⟩⟩

/-- Single-operator (`d = 1`) equivalence between `IsHyponormalTuple` and `IsHyponormal`. -/
theorem isHyponormalTuple_fin_one_iff (T : Fin 1 → H →L[ℂ] H) :
    IsHyponormalTuple T ↔ (T 0).IsHyponormal := by
  refine ⟨fun h ↦ h.isHyponormal 0, fun h ↦ ?_⟩
  rw [isHyponormalTuple_iff_forall_sum_inner_nonneg, ContinuousLinearMap.isCommutingTuple_iff]
  refine ⟨fun j k ↦ by fin_cases j; fin_cases k; rfl, fun x ↦ ?_⟩
  rw [Fin.sum_univ_one, Fin.sum_univ_one, ← selfCommutator_def]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp
    ((isHyponormal_iff_selfCommutator_nonneg (T 0)).mp h)).inner_nonneg_left (x 0)

end TupleClasses

/-! ### 4. Adjoint symmetry, subspace restrictions, permutation invariance, and counterexample -/

section RemarkAndErratum
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A finite operator tuple `T` is sum-normal if and only if both `T` and
`ContinuousLinearMap.tupleAdjoint T` are sum-hyponormal. -/
theorem isSumNormal_iff_and_tupleAdjoint {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] H) :
    IsSumNormal T ↔ IsSumHyponormal T ∧ IsSumHyponormal (ContinuousLinearMap.tupleAdjoint T) := by
  rw [isSumNormal_iff, isSumHyponormal_iff, isSumHyponormal_iff,
    ContinuousLinearMap.isCommutingTuple_tupleAdjoint_iff, tupleCommutator_tupleAdjoint, neg_nonneg]
  exact ⟨fun ⟨hc, h0⟩ ↦ ⟨⟨hc, h0.symm ▸ le_rfl⟩, ⟨hc, h0.symm ▸ le_rfl⟩⟩,
    fun ⟨⟨hc, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨hc, le_antisymm h2 h1⟩⟩

/-- Restriction of a sum-hyponormal tuple to any closed `T`-invariant subspace `M` is
sum-hyponormal. -/
theorem IsSumHyponormal.tupleRestrict {ι : Type*} [Fintype ι] {T : ι → H →L[ℂ] H}
    (hT : IsSumHyponormal T) {M : Submodule ℂ H} [CompleteSpace M] (hM : IsTupleInvariant T M) :
    IsSumHyponormal (ContinuousLinearMap.tupleRestrict hM) := by
  rw [isSumHyponormal_iff_forall_sum_norm_sq_le] at hT ⊢
  refine ⟨ContinuousLinearMap.isCommutingTuple_tupleRestrict hM hT.1, fun x ↦ ?_⟩
  calc ∑ j, ‖(ContinuousLinearMap.tupleRestrict hM j).adjoint x‖ ^ 2
      ≤ ∑ j, ‖(T j).adjoint (x : H)‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [ContinuousLinearMap.tupleRestrict_apply]
        have hle := norm_adjoint_restrict_le (hM j) x
        nlinarith [norm_nonneg (((T j).restrict (hM j)).adjoint x),
          norm_nonneg ((T j).adjoint (x : H))]
    _ ≤ ∑ j, ‖T j (x : H)‖ ^ 2 := hT.2 (x : H)
    _ = ∑ j, ‖ContinuousLinearMap.tupleRestrict hM j x‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Submodule.norm_coe, ContinuousLinearMap.coe_tupleRestrict_apply]

/-- Restriction of a normal tuple to any closed `T`-reducing subspace `M` is normal. -/
theorem IsNormalTuple.tupleRestrict_of_reducing {ι : Type*} {T : ι → H →L[ℂ] H}
    (hT : IsNormalTuple T) {M : Submodule ℂ H} [CompleteSpace M] (hM : IsTupleReducing T M) :
    IsNormalTuple (ContinuousLinearMap.tupleRestrict hM.isTupleInvariant) := by
  have hM' : IsTupleInvariant (ContinuousLinearMap.tupleAdjoint T) M :=
    ((isTupleReducing_iff_invariant_and_tupleAdjoint T M).mp hM).2
  exact ⟨ContinuousLinearMap.isCommutingTuple_tupleRestrict hM.isTupleInvariant hT.1,
    fun j ↦ by
      rw [ContinuousLinearMap.tupleRestrict_apply]
      exact (hT.2 j).restrict (hM.isTupleInvariant j) fun y hy ↦ by
        simpa [ContinuousLinearMap.tupleAdjoint_apply] using hM' j y hy⟩

/-- Restriction of a sum-normal tuple to any closed `T`-reducing subspace `M` is sum-normal. -/
theorem IsSumNormal.tupleRestrict_of_reducing {ι : Type*} [Fintype ι] {T : ι → H →L[ℂ] H}
    (hT : IsSumNormal T) {M : Submodule ℂ H} [CompleteSpace M] (hM : IsTupleReducing T M) :
    IsSumNormal (ContinuousLinearMap.tupleRestrict hM.isTupleInvariant) := by
  have hM' : IsTupleInvariant (ContinuousLinearMap.tupleAdjoint T) M :=
    ((isTupleReducing_iff_invariant_and_tupleAdjoint T M).mp hM).2
  rw [isSumNormal_iff_forall_sum_norm_sq_eq] at hT ⊢
  refine ⟨ContinuousLinearMap.isCommutingTuple_tupleRestrict hM.isTupleInvariant hT.1, fun x ↦ ?_⟩
  have hadj (j : ι) :
      ‖(ContinuousLinearMap.tupleRestrict hM.isTupleInvariant j).adjoint x‖ =
        ‖(T j).adjoint (x : H)‖ := by
    have hj : ∀ y ∈ M, (T j).adjoint y ∈ M := fun y hy ↦ by
      simpa [ContinuousLinearMap.tupleAdjoint_apply] using hM' j y hy
    rw [ContinuousLinearMap.tupleRestrict_apply,
      ContinuousLinearMap.adjoint_restrict (hM.isTupleInvariant j) hj,
      ← Submodule.norm_coe, ContinuousLinearMap.restrict_apply]
  have hval (j : ι) :
      ‖ContinuousLinearMap.tupleRestrict hM.isTupleInvariant j x‖ = ‖T j (x : H)‖ := by
    rw [← Submodule.norm_coe, ContinuousLinearMap.coe_tupleRestrict_apply]
  simp_rw [hadj, hval]
  exact hT.2 (x : H)

/-- Counterexample showing that sum-normality (and even normality) is *not* inherited by closed
invariant subspaces in any positive dimension `d ≥ 1`: on `WithLp 2 (ℓ²(ℕ) × ℓ²(ℕ))`, the unitary
bilateral shift padded by zeros is normal and sum-normal, leaves the closed nonzero Hardy subspace
invariant, yet restricts to a non-sum-normal tuple. -/
theorem exists_isSumNormal_invariant_not_isSumNormal_restrict {d : ℕ} (hd : 1 ≤ d) :
    ∃ (T : Fin d → WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ]
          WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2))
      (M : Submodule ℂ (WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)))
      (_ : CompleteSpace M) (hM : IsTupleInvariant T M),
      IsNormalTuple T ∧ IsSumNormal T ∧
        IsClosed (M : Set (WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2))) ∧
        M ≠ ⊥ ∧ ¬ IsSumNormal (ContinuousLinearMap.tupleRestrict hM) := by
  let H₀ := WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)
  let U : H₀ →L[ℂ] H₀ := lp.bilateralShiftProd
  let T : Fin d → H₀ →L[ℂ] H₀ := fun j ↦ if j.val = 0 then U else 0
  let M : Submodule ℂ H₀ := LinearMap.ker (((1 : H₀ →L[ℂ] H₀) - lp.hardyProj : H₀ →L[ℂ] H₀) :
    H₀ →ₗ[ℂ] H₀)
  have hcl : IsClosed (M : Set H₀) :=
    ContinuousLinearMap.isClosed_ker ((1 : H₀ →L[ℂ] H₀) - lp.hardyProj)
  let _ : CompleteSpace M := hcl.completeSpace_coe
  have hmem (z : H₀) : z ∈ M ↔ z.snd = 0 := by
    rw [LinearMap.mem_ker]
    change (1 - lp.hardyProj) z = 0 ↔ z.snd = 0
    rw [sub_apply, one_apply_eq_self, sub_eq_zero, lp.hardyProj_apply]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hs := congrArg WithLp.snd h
      rwa [WithLp.toLp_snd] at hs
    · have hz_eq : WithLp.toLp 2 (z.fst, 0) = WithLp.toLp 2 z.ofLp :=
        congrArg (WithLp.toLp 2) (Prod.ext rfl h.symm)
      exact (WithLp.toLp_ofLp 2 z).symm.trans hz_eq.symm
  have hU_on_M (w : H₀) (hw : w.snd = 0) :
      U w = WithLp.toLp 2 (lp.unilateralShift w.fst, 0) := by
    change lp.bilateralShiftProd w = _
    rw [lp.bilateralShiftProd_apply, hw, map_zero, add_zero, map_zero]
  have hM : IsTupleInvariant T M := by
    intro j z hz; rw [hmem] at hz ⊢
    by_cases hj : j.val = 0
    · have hTj : T j = U := ite_eq_left_iff.mpr fun h ↦ absurd hj h
      rw [hTj, hU_on_M z hz, WithLp.toLp_snd]
    · have hTj : T j = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hj
      simp [hTj]
  have hU_normal : IsStarNormal U := by
    rw [isStarNormal_iff, commute_iff_eq]
    exact lp.star_mul_bilateralShiftProd.trans lp.bilateralShiftProd_mul_star.symm
  have hT_comm : ContinuousLinearMap.IsCommutingTuple T := by
    rw [ContinuousLinearMap.isCommutingTuple_iff]
    intro j k
    by_cases hj : j.val = 0
    · by_cases hk : k.val = 0
      · simp [T, hj, hk]
      · simp [T, hj, hk]
    · simp [T, hj]
  have hT_norm : IsNormalTuple T := ⟨hT_comm, fun j ↦ by
    by_cases hj : j.val = 0
    · simpa [T, hj] using hU_normal
    · have hTj : T j = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hj
      rw [hTj]; infer_instance⟩
  let f₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  let z₀ : H₀ := WithLp.toLp 2 (f₀, 0)
  have hz₀ : z₀ ∈ M := (hmem z₀).mpr rfl
  let e₀ : M := ⟨z₀, hz₀⟩
  have hM_ne : M ≠ ⊥ := by
    intro hbot
    have h0 : z₀ = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ hz₀)
    have hcoord : (f₀ : ℕ → ℂ) 0 = 0 :=
      congrFun (congrArg Subtype.val (congrArg WithLp.fst h0)) 0
    simp [f₀] at hcoord
  have hnot : ¬ IsSumNormal (ContinuousLinearMap.tupleRestrict hM) := by
    rw [isSumNormal_iff_forall_sum_norm_sq_eq]
    rintro ⟨_, hsq⟩
    have heq := hsq e₀
    let j₀ : Fin d := ⟨0, hd⟩
    have hj₀_eq : T j₀ = U := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hadj_j₀ : (ContinuousLinearMap.tupleRestrict hM j₀).adjoint e₀ = 0 := by
      apply ext_inner_right ℂ; intro v
      rw [inner_zero_left, ContinuousLinearMap.adjoint_inner_left, Submodule.coe_inner,
        ContinuousLinearMap.coe_tupleRestrict_apply]
      have hv : v.1.snd = 0 := (hmem v.1).mp v.2
      rw [hj₀_eq, hU_on_M v.1 hv, WithLp.prod_inner_apply]
      change ⟪f₀, (WithLp.toLp 2 (lp.unilateralShift v.1.fst, 0) : H₀).fst⟫_ℂ +
        ⟪(0 : lp (fun _ : ℕ ↦ ℂ) 2),
          (WithLp.toLp 2 (lp.unilateralShift v.1.fst, (0 : lp (fun _ : ℕ ↦ ℂ) 2))).snd⟫_ℂ = 0
      rw [WithLp.toLp_fst, WithLp.toLp_snd, inner_zero_left, add_zero, lp.inner_single_left,
        lp.unilateralShift_apply_zero, inner_zero_right]
    have hadj_zero (j : Fin d) : ‖(ContinuousLinearMap.tupleRestrict hM j).adjoint e₀‖ ^ 2 = 0 := by
      by_cases hj : j = j₀
      · subst hj; rw [hadj_j₀]; simp
      · have hjv : j.val ≠ 0 := fun hv ↦ hj (Fin.ext hv)
        have hzero : ContinuousLinearMap.tupleRestrict hM j = 0 := by
          ext w
          rw [ContinuousLinearMap.coe_tupleRestrict_apply]
          simp [T, hjv]
        rw [hzero]; simp
    rw [Finset.sum_eq_zero fun j _ ↦ hadj_zero j] at heq
    have hj₀_zero : ‖ContinuousLinearMap.tupleRestrict hM j₀ e₀‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp heq j₀ (Finset.mem_univ j₀)
    have happ_zero : (ContinuousLinearMap.tupleRestrict hM j₀ e₀ : H₀) = 0 :=
      congrArg Subtype.val (norm_eq_zero.mp (sq_eq_zero_iff.mp hj₀_zero))
    have h1 : ((ContinuousLinearMap.tupleRestrict hM j₀ e₀ : H₀).fst : ℕ → ℂ) 1 = 1 := by
      rw [ContinuousLinearMap.coe_tupleRestrict_apply, hj₀_eq]
      change ((U z₀).fst : ℕ → ℂ) 1 = 1
      rw [hU_on_M z₀ rfl, WithLp.toLp_fst]
      simp [z₀, WithLp.toLp_fst, lp.unilateralShift_apply_succ, f₀]
    have h0 : ((ContinuousLinearMap.tupleRestrict hM j₀ e₀ : H₀).fst : ℕ → ℂ) 1 = 0 := by
      rw [happ_zero]; rfl
    exact one_ne_zero (h1.symm.trans h0)
  exact ⟨T, M, inferInstance, hM, hT_norm, hT_norm.isSumNormal, hcl, hM_ne, hnot⟩

/-- Permutation invariance of `tupleCommutator`: `[(η • T)†, η • T] = [T†, T]`. -/
theorem tupleCommutator_permAct {d : ℕ} (η : Equiv.Perm (Fin d)) (T : Fin d → H →L[ℂ] H) :
    tupleCommutator (permAct η T) = tupleCommutator T := by
  rw [tupleCommutator_def, tupleCommutator_def]
  exact Equiv.sum_comp η⁻¹ fun j ↦ selfCommutator (T j)

/-- `IsSumHyponormal` is invariant under the action of `Equiv.Perm (Fin d)`. -/
theorem isSumHyponormal_permAct_iff {d : ℕ} (η : Equiv.Perm (Fin d)) (T : Fin d → H →L[ℂ] H) :
    IsSumHyponormal (permAct η T) ↔ IsSumHyponormal T := by
  rw [isSumHyponormal_iff, isSumHyponormal_iff, isCommutingTuple_permAct_iff,
    tupleCommutator_permAct]

/-- `IsSumNormal` is invariant under the action of `Equiv.Perm (Fin d)`. -/
theorem isSumNormal_permAct_iff {d : ℕ} (η : Equiv.Perm (Fin d)) (T : Fin d → H →L[ℂ] H) :
    IsSumNormal (permAct η T) ↔ IsSumNormal T := by
  rw [isSumNormal_iff, isSumNormal_iff, isCommutingTuple_permAct_iff, tupleCommutator_permAct]

/-- `IsNormalTuple` is invariant under the action of `Equiv.Perm (Fin d)`. -/
theorem isNormalTuple_permAct_iff {d : ℕ} (η : Equiv.Perm (Fin d)) (T : Fin d → H →L[ℂ] H) :
    IsNormalTuple (permAct η T) ↔ IsNormalTuple T := by
  rw [isNormalTuple_iff, isNormalTuple_iff, isCommutingTuple_permAct_iff]
  exact and_congr_right' ⟨fun h j ↦ by simpa using h (η j), fun h j ↦ h (η⁻¹ j)⟩

end RemarkAndErratum

/-! ### 5. Alternating complex-linear polynomial -/

section AltLinearPolynomial

private lemma range_sum_even_pairs {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∀ m : ℕ, ∑ k ∈ Finset.range (2 * m), g k = ∑ j ∈ Finset.range m, (g (2 * j) + g (2 * j + 1))
  | 0 => by simp
  | m + 1 => by
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, range_sum_even_pairs g m,
        Finset.sum_range_succ, add_assoc]

private lemma range_sum_pairs {M : Type*} [AddCommMonoid M] (d : ℕ) (g : ℕ → M) :
    ∑ k ∈ Finset.range d, g k =
      (∑ j ∈ Finset.range (d / 2), (g (2 * j) + g (2 * j + 1))) + (d % 2) • g (d - 1) := by
  rcases Nat.even_or_odd' d with ⟨m, rfl | rfl⟩
  · have hm : 2 * m / 2 = m := by omega
    have hmod : 2 * m % 2 = 0 := by omega
    rw [hm, hmod, zero_smul, add_zero, range_sum_even_pairs]
  · have hm : (2 * m + 1) / 2 = m := by omega
    have hmod : (2 * m + 1) % 2 = 1 := by omega
    rw [Finset.sum_range_succ, hm, hmod, one_smul, Nat.add_sub_cancel, range_sum_even_pairs]

private lemma fin_sum_pairs {M : Type*} [AddCommMonoid M] {d : ℕ} (hd : 1 ≤ d) (f : Fin d → M) :
    ∑ k : Fin d, f k =
      (∑ j : Fin (d / 2), (f ⟨2 * j.val, by omega⟩ + f ⟨2 * j.val + 1, by omega⟩)) +
        (d % 2) • f ⟨d - 1, by omega⟩ := by
  let g : ℕ → M := fun n ↦ if hn : n < d then f ⟨n, hn⟩ else 0
  have h1 : ∑ k : Fin d, f k = ∑ k ∈ Finset.range d, g k := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [g, k.isLt]
  have h2 : (∑ j : Fin (d / 2), (f ⟨2 * j.val, by omega⟩ + f ⟨2 * j.val + 1, by omega⟩)) =
      ∑ j ∈ Finset.range (d / 2), (g (2 * j) + g (2 * j + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj0 : 2 * j.val < d := by omega
    have hj1 : 2 * j.val + 1 < d := by omega
    simp [g, hj0, hj1]
  have h3 : f ⟨d - 1, by omega⟩ = g (d - 1) := by
    have hd1 : d - 1 < d := by omega
    simp [g, hd1]
  rw [h1, range_sum_pairs, ← h2, h3]

/-- Alternating coefficient `1` (at `0`-indexed even coordinates) and `Complex.I` (at `0`-indexed
odd coordinates). -/
def altLinearCoeff (d : ℕ) (j : Fin d) : ℂ := if j.val % 2 = 0 then 1 else Complex.I
/-- Unfolding of `altLinearCoeff`. -/
theorem altLinearCoeff_def (d : ℕ) (j : Fin d) :
    altLinearCoeff d j = if j.val % 2 = 0 then 1 else Complex.I := by rfl
/-- Evaluation of `altLinearCoeff` at even `0`-based indices. -/
@[simp] theorem altLinearCoeff_of_mod_two_eq_zero {d : ℕ} {j : Fin d} (hj : j.val % 2 = 0) :
    altLinearCoeff d j = 1 := by simp [altLinearCoeff_def, hj]
/-- Evaluation of `altLinearCoeff` at odd `0`-based indices. -/
@[simp] theorem altLinearCoeff_of_mod_two_ne_zero {d : ℕ} {j : Fin d} (hj : j.val % 2 ≠ 0) :
    altLinearCoeff d j = Complex.I := by simp [altLinearCoeff_def, hj]

/-- The alternating complex-linear polynomial `s ∈ ℂ[x_1, ..., x_d]` with coefficients `1, i, ...`
along `0`-indexed even and odd coordinates. -/
def altLinearPoly (d : ℕ) : MvPolynomial (Fin d) ℂ :=
  ∑ j : Fin d, MvPolynomial.C (altLinearCoeff d j) * MvPolynomial.X j
/-- Unfolding of `altLinearPoly`. -/
theorem altLinearPoly_def (d : ℕ) :
    altLinearPoly d =
      ∑ j : Fin d, MvPolynomial.C (altLinearCoeff d j) * MvPolynomial.X j := by rfl

/-- Pairwise decomposition of `altLinearPoly d` into consecutive `(x_{2j-1} + i x_{2j})` pairs
plus the trailing `(d % 2) x_d` term. -/
theorem altLinearPoly_eq_sum_pairs {d : ℕ} (hd : 1 ≤ d) :
    altLinearPoly d =
      (∑ j : Fin (d / 2),
        (MvPolynomial.X ⟨2 * j.val, by omega⟩ +
          MvPolynomial.C Complex.I * MvPolynomial.X ⟨2 * j.val + 1, by omega⟩)) +
        (d % 2) • MvPolynomial.X ⟨d - 1, by omega⟩ := by
  rw [altLinearPoly_def, fin_sum_pairs hd]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h0 : (⟨2 * j.val, by omega⟩ : Fin d).val % 2 = 0 := by simp
    have h1 : (⟨2 * j.val + 1, by omega⟩ : Fin d).val % 2 ≠ 0 := by
      change (2 * j.val + 1) % 2 ≠ 0; omega
    rw [altLinearCoeff_of_mod_two_eq_zero h0, altLinearCoeff_of_mod_two_ne_zero h1, map_one,
      one_mul]
  · rcases Nat.mod_two_eq_zero_or_one d with hmod | hmod
    · simp [hmod]
    · have h0 : (⟨d - 1, by omega⟩ : Fin d).val % 2 = 0 := by change (d - 1) % 2 = 0; omega
      rw [hmod, one_smul, one_smul, altLinearCoeff_of_mod_two_eq_zero h0, map_one, one_mul]

/-- Evaluation `s(x_1, ..., x_d) = ∑ j, altLinearCoeff d j • x j` of the alternating linear
polynomial on a `d`-tuple in any `ℂ`-algebra `A` (including `H →L[ℂ] H` and `ℂ`). -/
def altLinearEval {A : Type*} [Semiring A] [Algebra ℂ A] {d : ℕ} (x : Fin d → A) : A :=
  ∑ j : Fin d, altLinearCoeff d j • x j
/-- Unfolding of `altLinearEval`. -/
theorem altLinearEval_def {A : Type*} [Semiring A] [Algebra ℂ A] {d : ℕ} (x : Fin d → A) :
    altLinearEval x = ∑ j : Fin d, altLinearCoeff d j • x j := by rfl

/-- `altLinearEval` bundled as a `ℂ`-linear map `(Fin d → A) →ₗ[ℂ] A`. -/
def altLinearLinearMap (d : ℕ) (A : Type*) [Semiring A] [Algebra ℂ A] : (Fin d → A) →ₗ[ℂ] A where
  toFun := altLinearEval
  map_add' _ _ := by simp [altLinearEval_def, smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [altLinearEval_def, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (smul_comm c (altLinearCoeff d j) (x j)).symm
/-- Evaluation of `altLinearLinearMap` equals `altLinearEval`. -/
@[simp, grind =] theorem altLinearLinearMap_apply {A : Type*} [Semiring A] [Algebra ℂ A] {d : ℕ}
    (x : Fin d → A) : altLinearLinearMap d A x = altLinearEval x := by rfl

/-- Explicit pairwise formula `∑_{j=1}^{⌊d/2⌋} (x_{2j-1} + i x_{2j}) + (d mod 2) x_d` for
`altLinearEval`. -/
theorem altLinearEval_eq_sum_pairs {A : Type*} [Semiring A] [Algebra ℂ A] {d : ℕ} (hd : 1 ≤ d)
    (x : Fin d → A) :
    altLinearEval x =
      (∑ j : Fin (d / 2),
        (x ⟨2 * j.val, by omega⟩ + Complex.I • x ⟨2 * j.val + 1, by omega⟩)) +
        (d % 2) • x ⟨d - 1, by omega⟩ := by
  rw [altLinearEval_def, fin_sum_pairs hd]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h0 : (⟨2 * j.val, by omega⟩ : Fin d).val % 2 = 0 := by simp
    have h1 : (⟨2 * j.val + 1, by omega⟩ : Fin d).val % 2 ≠ 0 := by
      change (2 * j.val + 1) % 2 ≠ 0; omega
    rw [altLinearCoeff_of_mod_two_eq_zero h0, altLinearCoeff_of_mod_two_ne_zero h1, one_smul]
  · rcases Nat.mod_two_eq_zero_or_one d with hmod | hmod
    · simp [hmod]
    · have h0 : (⟨d - 1, by omega⟩ : Fin d).val % 2 = 0 := by change (d - 1) % 2 = 0; omega
      rw [hmod, one_smul, one_smul, altLinearCoeff_of_mod_two_eq_zero h0, one_smul]

/-- In any commutative `ℂ`-algebra `A`, `altLinearEval x` agrees with `MvPolynomial.aeval x`. -/
theorem altLinearEval_eq_aeval {A : Type*} [CommSemiring A] [Algebra ℂ A] {d : ℕ}
    (x : Fin d → A) : altLinearEval x = MvPolynomial.aeval x (altLinearPoly d) := by
  simp [altLinearPoly_def, altLinearEval_def, Algebra.smul_def]

/-- On `ℂ^d`, `altLinearEval z` agrees with `MvPolynomial.eval z (altLinearPoly d)`. -/
@[simp] theorem altLinearEval_complex_eq_eval {d : ℕ} (z : Fin d → ℂ) :
    altLinearEval z = MvPolynomial.eval z (altLinearPoly d) := by
  rw [altLinearEval_eq_aeval]; rfl

/-- For every `d ≥ 1`, `altLinearEval : (Fin d → ℂ) → ℂ` is surjective. -/
theorem surjective_altLinearEval {d : ℕ} (hd : 1 ≤ d) :
    Function.Surjective (altLinearEval : (Fin d → ℂ) → ℂ) := by
  intro w
  let j₀ : Fin d := ⟨0, hd⟩
  refine ⟨Pi.single j₀ w, ?_⟩
  rw [altLinearEval_def, Finset.sum_eq_single j₀]
  · have h0 : j₀.val % 2 = 0 := rfl
    rw [altLinearCoeff_of_mod_two_eq_zero h0, Pi.single_eq_same, one_smul]
  · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
  · intro hj; exact absurd (Finset.mem_univ j₀) hj

end AltLinearPolynomial

end Papers.arxiv_2609_19287
