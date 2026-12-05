module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. K. Minnumol, P. G. Romeo, "Ordered
   semigroups and ideal categories of principal ideal rings", arXiv:2605.25184,
   https://arxiv.org/abs/2605.25184. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Papers.arxiv_2605_25184.IdealSemigroup

import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Examples and Counterexamples for Ordered Semigroups of Ideals

This module formalizes all examples and remarks in P. K. Minnumol and P. G. Romeo, *"Ordered
semigroups and ideal categories of principal ideal rings"* (`arXiv:2605.25184`), illustrating
ordered regularity on the natural numbers, failure of `⟨a⟩⟨b⟩ = ⟨ab⟩` in noncommutative upper
triangular matrix rings, non-isomorphic fields `ℝ` and `ℚ` with isomorphic ideal semigroups, and
explicit ordered semigroup isomorphisms for `ℐ(ℤ)`, `ℐ(ℤ/nℤ)`, and `ℐ(F[X])`.

## Main declarations

- **Ordered regularity on `ℕ` and `ℕ+`**: `instIsRegularOrderedSemigroupNat`,
  `instIsRegularOrderedSemigroupPNat`, `pnat_isSemigroupRegular_iff_eq_one`,
  `nat_isSemigroupRegular_iff_eq_zero_or_one`.
- **Noncommutative upper triangular matrix counterexample**: `UpperTriangular2`,
  `mkUpperTriangular2`, `utElem11`, `utElem22`, `utElem12`, `utIdeal1`, `utIdeal2`,
  `mem_utIdeal1_iff`, `mem_utIdeal2_iff`, `utIdeal1_mul_utIdeal2`,
  `mem_utIdeal1_mul_utIdeal2_iff`, `utElem11_mul_utElem22`, `span_utElem11_mul_utElem22`,
  `utIdeal1_mul_utIdeal2_ne_span_mul`.
- **Field ideal semigroups and non-isomorphism of `ℝ` and `ℚ`**:
  `idealSemigroup_field_eq_bot_or_top`, `idealSemigroupIsoOfFields`, `idealSemigroupRealIsoRat`,
  `isEmpty_ringEquiv_real_rat`.
- **Ideal semigroup of `ℤ`**: `NatDvd`, `NatDvd.mul_val`, `NatDvd.le_iff`,
  `instCommSemigroupNatDvd`, `instPartialOrderNatDvd`, `instMulLeftMonoNatDvd`,
  `instMulRightMonoNatDvd`, `instIsRegularOrderedSemigroupNatDvd`, `idealSemigroupIntIsoNatDvd`,
  `idealSemigroupIntIsoNatDvd_principal`.
- **Ideal semigroup of `ZMod n`**: `PositiveDivisors`, `PositiveDivisors.mul_coe`,
  `PositiveDivisors.le_iff`, `instCommSemigroupPositiveDivisors`,
  `instPartialOrderPositiveDivisors`, `instMulLeftMonoPositiveDivisors`,
  `instMulRightMonoPositiveDivisors`, `instIsRegularOrderedSemigroupPositiveDivisors`,
  `idealSemigroupZModIsoPositiveDivisors`, `idealSemigroupZModIsoPositiveDivisors_principal`.
- **Ideal semigroup of `F[X]`**: `polyAssocSetoid`, `polyAssocSetoid_iff_associated`,
  `PolyAssocQuotient`, `polyAssocQuotient_mk_mul_mk`, `polyAssocQuotient_mk_le_mk_iff`,
  `instCommSemigroupPolyAssocQuotient`, `instPartialOrderPolyAssocQuotient`,
  `instMulLeftMonoPolyAssocQuotient`, `instMulRightMonoPolyAssocQuotient`,
  `instIsRegularOrderedSemigroupPolyAssocQuotient`, `idealSemigroupPolynomialIsoQuotient`,
  `idealSemigroupPolynomialIsoQuotient_principal`.

## Source correspondence

Corresponds to all examples and remarks in Sections 1 and 2 of
`pir.tex` (`arXiv:2605.25184`):
- Example 1.2 (`pir.tex`, lines 80–82): `instIsRegularOrderedSemigroupNat`,
  `instIsRegularOrderedSemigroupPNat`, `pnat_isSemigroupRegular_iff_eq_one`.
- Remark 2.3 & Example 2.4 (`pir.tex`, lines 270–397): `UpperTriangular2`, `utElem11`,
  `utElem22`, `utElem12`, `utIdeal1`, `utIdeal2`, `mem_utIdeal1_iff`, `mem_utIdeal2_iff`,
  `utIdeal1_mul_utIdeal2`, `mem_utIdeal1_mul_utIdeal2_iff`, `utElem11_mul_utElem22`,
  `span_utElem11_mul_utElem22`, `utIdeal1_mul_utIdeal2_ne_span_mul`.
- Remark 2.6 (`pir.tex`, lines 454–465): `idealSemigroup_field_eq_bot_or_top`,
  `idealSemigroupRealIsoRat`, `isEmpty_ringEquiv_real_rat`.
- Example 2.11 (`pir.tex`, lines 595–622): `NatDvd`, `instIsRegularOrderedSemigroupNatDvd`,
  `idealSemigroupIntIsoNatDvd`, `idealSemigroupIntIsoNatDvd_principal`.
- Example 2.12 (`pir.tex`, lines 623–669): `PositiveDivisors`,
  `instIsRegularOrderedSemigroupPositiveDivisors`, `idealSemigroupZModIsoPositiveDivisors`,
  `idealSemigroupZModIsoPositiveDivisors_principal`.
- Example 2.13 (`pir.tex`, lines 671–722): `polyAssocSetoid`, `PolyAssocQuotient`,
  `instIsRegularOrderedSemigroupPolyAssocQuotient`, `idealSemigroupPolynomialIsoQuotient`,
  `idealSemigroupPolynomialIsoQuotient_principal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_25184

open PaperLib PaperLib.OrderedSemigroup

private theorem ideal_span_singleton_generator {R : Type*} [CommRing R] (I : Ideal R)
    [I.IsPrincipal] :
    Ideal.span {Submodule.IsPrincipal.generator I} = I :=
  Submodule.IsPrincipal.span_singleton_generator I

section NaturalOrderedSemigroup

/-- The natural numbers `(ℕ, ·, ≤)` under usual multiplication and order form a regular ordered
semigroup, since `n ≤ n * 1 * n` for every `n : ℕ`. -/
instance instIsRegularOrderedSemigroupNat : IsRegularOrderedSemigroup ℕ where
  orderedRegular n := ⟨1, by simpa using Nat.le_mul_self n⟩

/-- The positive natural numbers `(ℕ+, ·, ≤)` under usual multiplication and order form a regular
ordered semigroup, since `n ≤ n * 1 * n` for every `n : ℕ+`. -/
instance instIsRegularOrderedSemigroupPNat : IsRegularOrderedSemigroup ℕ+ where
  orderedRegular n := ⟨1, by simp⟩

/-- In `(ℕ+, ·)`, `1` is the unique classically (von Neumann) regular element:
`∃ x : ℕ+, n * x * n = n` holds if and only if `n = 1`. -/
theorem pnat_isSemigroupRegular_iff_eq_one (n : ℕ+) :
    (∃ x : ℕ+, n * x * n = n) ↔ n = 1 := by
  constructor
  · rintro ⟨x, hx⟩
    have hval : (n : ℕ) * ((x : ℕ) * (n : ℕ)) = (n : ℕ) * 1 := by
      have h' : (n : ℕ) * (x : ℕ) * (n : ℕ) = (n : ℕ) := congrArg PNat.val hx
      linarith [mul_assoc (n : ℕ) (x : ℕ) (n : ℕ)]
    have hxn : (x : ℕ) * (n : ℕ) = 1 := Nat.mul_left_cancel n.pos hval
    exact PNat.eq (Nat.eq_one_of_mul_eq_one_left hxn)
  · rintro rfl
    exact ⟨1, rfl⟩

/-- In `(ℕ, ·)`, the classically (von Neumann) regular elements are precisely `0` and `1`. -/
theorem nat_isSemigroupRegular_iff_eq_zero_or_one (n : ℕ) :
    (∃ x : ℕ, n * x * n = n) ↔ n = 0 ∨ n = 1 := by
  constructor
  · rintro ⟨x, hx⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · exact Or.inl rfl
    · have hval : n * (x * n) = n * 1 := by
        calc
          n * (x * n) = n * x * n := (mul_assoc n x n).symm
          _ = n := hx
          _ = n * 1 := (mul_one n).symm
      have hxn : x * n = 1 := Nat.mul_left_cancel (Nat.pos_of_ne_zero hn0) hval
      exact Or.inr (Nat.eq_one_of_mul_eq_one_left hxn)
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

end NaturalOrderedSemigroup

section UpperTriangularCounterexample

/-- Product of two two-sided ideals `I * J`, defined as the two-sided ideal generated by
products `a * b` with `a ∈ I` and `b ∈ J`. -/
instance instMulTwoSidedIdeal {R : Type*} [NonUnitalNonAssocRing R] :
    Mul (TwoSidedIdeal R) where
  mul I J := TwoSidedIdeal.span {z | ∃ a ∈ I, ∃ b ∈ J, z = a * b}

/-- Product of two elements `a ∈ I` and `b ∈ J` lies in `I * J`. -/
private theorem twoSidedIdeal_mul_mem_mul {R : Type*} [NonUnitalNonAssocRing R]
    {I J : TwoSidedIdeal R} {a b : R} (ha : a ∈ I) (hb : b ∈ J) :
    a * b ∈ I * J :=
  TwoSidedIdeal.subset_span ⟨a, ha, b, hb, rfl⟩

/-- Upper-bound characterization for the product of two two-sided ideals. -/
private theorem twoSidedIdeal_mul_le {R : Type*} [NonUnitalNonAssocRing R]
    {I J K : TwoSidedIdeal R} :
    I * J ≤ K ↔ ∀ a ∈ I, ∀ b ∈ J, a * b ∈ K :=
  TwoSidedIdeal.span_le.trans
    ⟨fun h a ha b hb ↦ h ⟨a, ha, b, hb, rfl⟩,
     fun h _ ⟨a, ha, b, hb, hz⟩ ↦ hz ▸ h a ha b hb⟩

/-- The subring of upper triangular `2 × 2` matrices over a field `F`, consisting of matrices
whose `(1, 0)`-entry vanishes. -/
def UpperTriangular2 (F : Type*) [Field F] : Subring (Matrix (Fin 2) (Fin 2) F) where
  carrier := {M | M 1 0 = 0}
  mul_mem' {A B} hA hB := by
    change A 1 0 = 0 at hA
    change B 1 0 = 0 at hB
    change (A * B) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hB]
  one_mem' := by
    change (1 : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
    simp
  add_mem' {A B} hA hB := by
    change A 1 0 = 0 at hA
    change B 1 0 = 0 at hB
    change (A + B) 1 0 = 0
    simp [hA, hB]
  zero_mem' := by
    change (0 : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
    simp
  neg_mem' {A} hA := by
    change A 1 0 = 0 at hA
    change (-A) 1 0 = 0
    simp [hA]

/-- Construct an element of `UpperTriangular2 F` from its three upper-triangular entries
`a` (at `(0, 0)`), `b` (at `(0, 1)`), and `c` (at `(1, 1)`). -/
def mkUpperTriangular2 {F : Type*} [Field F] (a b c : F) : UpperTriangular2 F :=
  ⟨![![a, b], ![0, c]], rfl⟩

@[simp]
theorem mkUpperTriangular2_val_zero_zero {F : Type*} [Field F] (a b c : F) :
    (mkUpperTriangular2 a b c).1 0 0 = a :=
  rfl

@[simp]
theorem mkUpperTriangular2_val_zero_one {F : Type*} [Field F] (a b c : F) :
    (mkUpperTriangular2 a b c).1 0 1 = b :=
  rfl

@[simp]
theorem mkUpperTriangular2_val_one_zero {F : Type*} [Field F] (a b c : F) :
    (mkUpperTriangular2 a b c).1 1 0 = 0 :=
  rfl

@[simp]
theorem mkUpperTriangular2_val_one_one {F : Type*} [Field F] (a b c : F) :
    (mkUpperTriangular2 a b c).1 1 1 = c :=
  rfl

/-- Extensionality for `UpperTriangular2 F` in terms of the three upper-triangular entries. -/
theorem UpperTriangular2.ext_entries {F : Type*} [Field F] {A B : UpperTriangular2 F}
    (h00 : A.1 0 0 = B.1 0 0) (h01 : A.1 0 1 = B.1 0 1) (h11 : A.1 1 1 = B.1 1 1) :
    A = B := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact A.2.trans B.2.symm
  · exact h11

/-- The upper triangular matrix unit `e₁₁ = ![![1, 0], ![0, 0]]`. -/
def utElem11 (F : Type*) [Field F] : UpperTriangular2 F :=
  mkUpperTriangular2 1 0 0

/-- The upper triangular matrix unit `e₂₂ = ![![0, 0], ![0, 1]]`. -/
def utElem22 (F : Type*) [Field F] : UpperTriangular2 F :=
  mkUpperTriangular2 0 0 1

/-- The upper triangular matrix unit `e₁₂ = ![![0, 1], ![0, 0]]`. -/
def utElem12 (F : Type*) [Field F] : UpperTriangular2 F :=
  mkUpperTriangular2 0 1 0

/-- The two-sided ideal `I₁ = ⟨e₁₁⟩` in `UpperTriangular2 F`. -/
def utIdeal1 (F : Type*) [Field F] : TwoSidedIdeal (UpperTriangular2 F) :=
  TwoSidedIdeal.span {utElem11 F}

/-- The two-sided ideal `I₂ = ⟨e₂₂⟩` in `UpperTriangular2 F`. -/
def utIdeal2 (F : Type*) [Field F] : TwoSidedIdeal (UpperTriangular2 F) :=
  TwoSidedIdeal.span {utElem22 F}

/-- Membership in `utIdeal1 F` holds if and only if the `(1, 1)`-entry is `0`. -/
theorem mem_utIdeal1_iff {F : Type*} [Field F] (M : UpperTriangular2 F) :
    M ∈ utIdeal1 F ↔ M.1 1 1 = 0 := by
  constructor
  · intro hM
    have hle : utIdeal1 F ≤ TwoSidedIdeal.mk'
        {A : UpperTriangular2 F | A.1 1 1 = 0}
        (by simp)
        (fun {A B} hA hB ↦ by
          change A.1 1 1 = 0 at hA
          change B.1 1 1 = 0 at hB
          change (A.1 + B.1) 1 1 = 0
          simp [hA, hB])
        (fun {A} hA ↦ by
          change A.1 1 1 = 0 at hA
          change (-A.1) 1 1 = 0
          simp [hA])
        (fun {A B} hB ↦ by
          have hA10 : A.1 1 0 = 0 := A.2
          change B.1 1 1 = 0 at hB
          change (A.1 * B.1) 1 1 = 0
          simp [Matrix.mul_apply, Fin.sum_univ_two, hA10, hB])
        (fun {A B} hA ↦ by
          have hA10 : A.1 1 0 = 0 := A.2
          change A.1 1 1 = 0 at hA
          change (A.1 * B.1) 1 1 = 0
          simp [Matrix.mul_apply, Fin.sum_univ_two, hA10, hA]) :=
      TwoSidedIdeal.span_le.mpr (by
        intro X hX
        simp only [Set.mem_singleton_iff] at hX
        subst hX
        exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr (by simp [utElem11]))
    exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp (hle hM)
  · intro h11
    have hmul : utElem11 F * M = M := by
      apply UpperTriangular2.ext_entries <;>
        simp [utElem11, Matrix.mul_apply, Fin.sum_univ_two, h11]
    rw [← hmul]
    exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.subset_span rfl)

/-- Membership in `utIdeal2 F` holds if and only if the `(0, 0)`-entry is `0`. -/
theorem mem_utIdeal2_iff {F : Type*} [Field F] (M : UpperTriangular2 F) :
    M ∈ utIdeal2 F ↔ M.1 0 0 = 0 := by
  constructor
  · intro hM
    have hle : utIdeal2 F ≤ TwoSidedIdeal.mk'
        {A : UpperTriangular2 F | A.1 0 0 = 0}
        (by simp)
        (fun {A B} hA hB ↦ by
          change A.1 0 0 = 0 at hA
          change B.1 0 0 = 0 at hB
          change (A.1 + B.1) 0 0 = 0
          simp [hA, hB])
        (fun {A} hA ↦ by
          change A.1 0 0 = 0 at hA
          change (-A.1) 0 0 = 0
          simp [hA])
        (fun {A B} hB ↦ by
          have hB10 : B.1 1 0 = 0 := B.2
          change B.1 0 0 = 0 at hB
          change (A.1 * B.1) 0 0 = 0
          simp [Matrix.mul_apply, Fin.sum_univ_two, hB, hB10])
        (fun {A B} hA ↦ by
          have hB10 : B.1 1 0 = 0 := B.2
          change A.1 0 0 = 0 at hA
          change (A.1 * B.1) 0 0 = 0
          simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hB10]) :=
      TwoSidedIdeal.span_le.mpr (by
        intro X hX
        simp only [Set.mem_singleton_iff] at hX
        subst hX
        exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr (by simp [utElem22]))
    exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp (hle hM)
  · intro h00
    have hmul : M * utElem22 F = M := by
      apply UpperTriangular2.ext_entries <;>
        simp [utElem22, Matrix.mul_apply, Fin.sum_univ_two, h00]
    rw [← hmul]
    exact TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span rfl)

/-- Membership in the ideal product `utIdeal1 F * utIdeal2 F` holds if and only if both diagonal
entries `(0, 0)` and `(1, 1)` vanish. -/
theorem mem_utIdeal1_mul_utIdeal2_iff {F : Type*} [Field F] (M : UpperTriangular2 F) :
    M ∈ utIdeal1 F * utIdeal2 F ↔ M.1 0 0 = 0 ∧ M.1 1 1 = 0 := by
  constructor
  · intro hM
    have hle : utIdeal1 F * utIdeal2 F ≤ TwoSidedIdeal.mk'
        {A : UpperTriangular2 F | A.1 0 0 = 0 ∧ A.1 1 1 = 0}
        (by simp)
        (fun {A B} hA hB ↦ by
          change A.1 0 0 = 0 ∧ A.1 1 1 = 0 at hA
          change B.1 0 0 = 0 ∧ B.1 1 1 = 0 at hB
          change (A.1 + B.1) 0 0 = 0 ∧ (A.1 + B.1) 1 1 = 0
          simp [hA.1, hA.2, hB.1, hB.2])
        (fun {A} hA ↦ by
          change A.1 0 0 = 0 ∧ A.1 1 1 = 0 at hA
          change (-A.1) 0 0 = 0 ∧ (-A.1) 1 1 = 0
          simp [hA.1, hA.2])
        (fun {A B} hB ↦ by
          have hA10 : A.1 1 0 = 0 := A.2
          have hB10 : B.1 1 0 = 0 := B.2
          change B.1 0 0 = 0 ∧ B.1 1 1 = 0 at hB
          change (A.1 * B.1) 0 0 = 0 ∧ (A.1 * B.1) 1 1 = 0
          refine ⟨?_, ?_⟩
          · simp [Matrix.mul_apply, Fin.sum_univ_two, hB.1, hB10]
          · simp [Matrix.mul_apply, Fin.sum_univ_two, hA10, hB.2])
        (fun {A B} hA ↦ by
          have hA10 : A.1 1 0 = 0 := A.2
          have hB10 : B.1 1 0 = 0 := B.2
          change A.1 0 0 = 0 ∧ A.1 1 1 = 0 at hA
          change (A.1 * B.1) 0 0 = 0 ∧ (A.1 * B.1) 1 1 = 0
          refine ⟨?_, ?_⟩
          · simp [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hB10]
          · simp [Matrix.mul_apply, Fin.sum_univ_two, hA10, hA.2]) :=
      twoSidedIdeal_mul_le.mpr (by
        intro A hA B hB
        have hA10 : A.1 1 0 = 0 := A.2
        have hB10 : B.1 1 0 = 0 := B.2
        have hA11 : A.1 1 1 = 0 := (mem_utIdeal1_iff A).mp hA
        have hB00 : B.1 0 0 = 0 := (mem_utIdeal2_iff B).mp hB
        rw [TwoSidedIdeal.mem_mk']
        refine ⟨?_, ?_⟩
        · change (A.1 * B.1) 0 0 = 0
          simp [Matrix.mul_apply, Fin.sum_univ_two, hB00, hB10]
        · change (A.1 * B.1) 1 1 = 0
          simp [Matrix.mul_apply, Fin.sum_univ_two, hA10, hA11])
    have hMJ₁₂ := hle hM
    rw [TwoSidedIdeal.mem_mk'] at hMJ₁₂
    exact hMJ₁₂
  · rintro ⟨h00, h11⟩
    let B : UpperTriangular2 F := mkUpperTriangular2 0 (M.1 0 1) 1
    have hB : B ∈ utIdeal2 F := (mem_utIdeal2_iff B).mpr rfl
    have hmul : utElem11 F * B = M := by
      apply UpperTriangular2.ext_entries <;>
        simp [utElem11, B, Matrix.mul_apply, Fin.sum_univ_two, h00, h11]
    rw [← hmul]
    exact twoSidedIdeal_mul_mem_mul (TwoSidedIdeal.subset_span rfl) hB

/-- The product `utIdeal1 F * utIdeal2 F` equals the two-sided ideal generated by `utElem12 F`. -/
theorem utIdeal1_mul_utIdeal2 (F : Type*) [Field F] :
    utIdeal1 F * utIdeal2 F = TwoSidedIdeal.span ({utElem12 F} : Set (UpperTriangular2 F)) := by
  apply TwoSidedIdeal.ext
  intro M
  rw [mem_utIdeal1_mul_utIdeal2_iff]
  constructor
  · rintro ⟨h00, h11⟩
    let L : UpperTriangular2 F := mkUpperTriangular2 (M.1 0 1) 0 0
    have hmul : L * utElem12 F = M := by
      apply UpperTriangular2.ext_entries <;>
        simp [L, utElem12, Matrix.mul_apply, Fin.sum_univ_two, h00, h11]
    rw [← hmul]
    exact TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span rfl)
  · intro hM
    have hle : TwoSidedIdeal.span ({utElem12 F} : Set (UpperTriangular2 F)) ≤
        utIdeal1 F * utIdeal2 F :=
      TwoSidedIdeal.span_le.mpr (by
        intro X hX
        simp only [Set.mem_singleton_iff] at hX
        subst hX
        exact (mem_utIdeal1_mul_utIdeal2_iff (utElem12 F)).mpr ⟨rfl, rfl⟩)
    exact (mem_utIdeal1_mul_utIdeal2_iff M).mp (hle hM)

/-- The matrix product `utElem11 F * utElem22 F` is `0`. -/
theorem utElem11_mul_utElem22 (F : Type*) [Field F] :
    utElem11 F * utElem22 F = 0 := by
  apply UpperTriangular2.ext_entries <;>
    simp [utElem11, utElem22, Matrix.mul_apply, Fin.sum_univ_two]

/-- The two-sided ideal generated by `utElem11 F * utElem22 F` is `⊥`. -/
theorem span_utElem11_mul_utElem22 (F : Type*) [Field F] :
    TwoSidedIdeal.span ({utElem11 F * utElem22 F} : Set (UpperTriangular2 F)) = ⊥ := by
  rw [utElem11_mul_utElem22]
  exact le_antisymm (TwoSidedIdeal.span_le.mpr (by simp)) bot_le

/-- In the noncommutative ring `UpperTriangular2 F`, the product of the principal two-sided
ideals `⟨e₁₁⟩ * ⟨e₂₂⟩` does not equal `⟨e₁₁ * e₂₂⟩`. -/
theorem utIdeal1_mul_utIdeal2_ne_span_mul (F : Type*) [Field F] :
    utIdeal1 F * utIdeal2 F ≠
      TwoSidedIdeal.span ({utElem11 F * utElem22 F} : Set (UpperTriangular2 F)) := by
  intro heq
  rw [utIdeal1_mul_utIdeal2, span_utElem11_mul_utElem22] at heq
  have hmem : utElem12 F ∈ (⊥ : TwoSidedIdeal (UpperTriangular2 F)) := by
    rw [← heq]
    exact TwoSidedIdeal.subset_span rfl
  rw [TwoSidedIdeal.mem_bot] at hmem
  have h01 : (utElem12 F).1 0 1 = (0 : UpperTriangular2 F).1 0 1 :=
    congrArg (fun M : UpperTriangular2 F ↦ M.1 0 1) hmem
  simp [utElem12] at h01

end UpperTriangularCounterexample

section FieldsCounterexample

/-- Every element of `IdealSemigroup K` over a field `K` is either `⊥` (the unit ideal `⟨1⟩`)
or `⊤` (the zero ideal `⟨0⟩`). -/
theorem idealSemigroup_field_eq_bot_or_top {K : Type*} [Field K] (A : IdealSemigroup K) :
    A = ⊥ ∨ A = ⊤ := by
  rcases Ideal.eq_bot_or_top A.val with hzero | hone
  · exact Or.inr (IdealSemigroup.ext hzero)
  · exact Or.inl (IdealSemigroup.ext hone)

private theorem idealSemigroup_bot_mul_bot {R : Type*} [CommRing R] :
    (⊥ : IdealSemigroup R) * ⊥ = ⊥ := by
  rw [IdealSemigroup.bot_eq_principal_one, IdealSemigroup.principal_mul_principal, mul_one]

private theorem idealSemigroup_bot_mul_top {R : Type*} [CommRing R] :
    (⊥ : IdealSemigroup R) * ⊤ = ⊤ := by
  rw [IdealSemigroup.bot_eq_principal_one, IdealSemigroup.top_eq_principal_zero,
    IdealSemigroup.principal_mul_principal, one_mul]

private theorem idealSemigroup_top_mul_bot {R : Type*} [CommRing R] :
    (⊤ : IdealSemigroup R) * ⊥ = ⊤ := by
  rw [IdealSemigroup.bot_eq_principal_one, IdealSemigroup.top_eq_principal_zero,
    IdealSemigroup.principal_mul_principal, mul_one]

private theorem idealSemigroup_top_mul_top {R : Type*} [CommRing R] :
    (⊤ : IdealSemigroup R) * ⊤ = ⊤ := by
  rw [IdealSemigroup.top_eq_principal_zero, IdealSemigroup.principal_mul_principal, mul_zero]

/-- Any two fields `K` and `L` have isomorphic ordered semigroups of ideals. -/
noncomputable def idealSemigroupIsoOfFields (K L : Type*) [Field K] [Field L] :
    OrderSemigroupIso (IdealSemigroup K) (IdealSemigroup L) := by
  classical
  have hKL : (⊤ : IdealSemigroup K) ≠ ⊥ := by
    intro h
    have hval : (⊥ : Ideal K) = ⊤ := congrArg IdealSemigroup.val h
    exact bot_ne_top hval
  have hLK : (⊤ : IdealSemigroup L) ≠ ⊥ := by
    intro h
    have hval : (⊥ : Ideal L) = ⊤ := congrArg IdealSemigroup.val h
    exact bot_ne_top hval
  refine
    { toFun := fun A ↦ if A = ⊥ then ⊥ else ⊤
      invFun := fun B ↦ if B = ⊥ then ⊥ else ⊤
      left_inv := fun A ↦ by
        rcases idealSemigroup_field_eq_bot_or_top A with rfl | rfl
        · simp only [↓reduceIte]
        · simp only [hKL, hLK, ↓reduceIte]
      right_inv := fun B ↦ by
        rcases idealSemigroup_field_eq_bot_or_top B with rfl | rfl
        · simp only [↓reduceIte]
        · simp only [hKL, hLK, ↓reduceIte]
      map_mul' := fun A B ↦ by
        rcases idealSemigroup_field_eq_bot_or_top A with rfl | rfl <;>
        rcases idealSemigroup_field_eq_bot_or_top B with rfl | rfl
        · simp only [idealSemigroup_bot_mul_bot, ↓reduceIte]
        · simp only [idealSemigroup_bot_mul_top, hKL, ↓reduceIte]
        · simp only [idealSemigroup_top_mul_bot, hKL, ↓reduceIte]
        · simp only [idealSemigroup_top_mul_top, hKL, ↓reduceIte]
      map_rel_iff' := fun {A B} ↦ by
        rcases idealSemigroup_field_eq_bot_or_top A with rfl | rfl <;>
        rcases idealSemigroup_field_eq_bot_or_top B with rfl | rfl
        · change (if (⊥ : IdealSemigroup K) = ⊥ then (⊥ : IdealSemigroup L) else ⊤) ≤
            (if (⊥ : IdealSemigroup K) = ⊥ then (⊥ : IdealSemigroup L) else ⊤) ↔
            (⊥ : IdealSemigroup K) ≤ ⊥
          simp only [↓reduceIte, le_rfl]
        · change (if (⊥ : IdealSemigroup K) = ⊥ then (⊥ : IdealSemigroup L) else ⊤) ≤
            (if (⊤ : IdealSemigroup K) = ⊥ then (⊥ : IdealSemigroup L) else ⊤) ↔
            (⊥ : IdealSemigroup K) ≤ ⊤
          simp only [hKL, ↓reduceIte, bot_le]
        · change (if (⊤ : IdealSemigroup K) = ⊥ then (⊥ : IdealSemigroup L) else ⊤) ≤
            (if (⊥ : IdealSemigroup K) = ⊥ then (⊥ : IdealSemigroup L) else ⊤) ↔
            (⊤ : IdealSemigroup K) ≤ ⊥
          simp only [hKL, ↓reduceIte, top_le_iff]
          exact ⟨fun h ↦ False.elim (hLK h.symm), fun h ↦ False.elim (hKL h.symm)⟩
        · change (if (⊤ : IdealSemigroup K) = ⊥ then (⊥ : IdealSemigroup L) else ⊤) ≤
            (if (⊤ : IdealSemigroup K) = ⊥ then (⊥ : IdealSemigroup L) else ⊤) ↔
            (⊤ : IdealSemigroup K) ≤ ⊤
          simp only [hKL, ↓reduceIte, le_rfl] }

/-- The ordered semigroups of ideals `IdealSemigroup ℝ` and `IdealSemigroup ℚ` are isomorphic. -/
noncomputable def idealSemigroupRealIsoRat :
    OrderSemigroupIso (IdealSemigroup ℝ) (IdealSemigroup ℚ) :=
  idealSemigroupIsoOfFields ℝ ℚ

/-- The fields `ℝ` and `ℚ` are not isomorphic as rings (since `2` has a square root in `ℝ`
but not in `ℚ`). -/
theorem isEmpty_ringEquiv_real_rat : IsEmpty (ℝ ≃+* ℚ) := by
  refine ⟨fun ϕ ↦ ?_⟩
  have hsq : (ϕ (Real.sqrt 2)) ^ 2 = (2 : ℚ) := by
    calc
      (ϕ (Real.sqrt 2)) ^ 2 = ϕ (Real.sqrt 2 ^ 2) := (map_pow ϕ (Real.sqrt 2) 2).symm
      _ = ϕ 2 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      _ = (2 : ℚ) := map_ofNat ϕ 2
  have hirr : Irrational (Real.sqrt 2) := irrational_sqrt_two
  apply hirr
  have hrat : ((ϕ (Real.sqrt 2) : ℚ) : ℝ) ^ 2 = (Real.sqrt 2) ^ 2 := by
    have hrat2 : ((ϕ (Real.sqrt 2) : ℚ) : ℝ) ^ 2 = (2 : ℝ) := by exact_mod_cast hsq
    exact hrat2.trans (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hrat with hpos | hneg
  · exact ⟨ϕ (Real.sqrt 2), hpos⟩
  · refine ⟨-ϕ (Real.sqrt 2), ?_⟩
    push_cast
    linarith

end FieldsCounterexample

section IntExample

/-- The natural numbers `ℕ⁰ = ℕ ∪ {0}` equipped with multiplication and the divisibility partial
order `(ℕ, ·, ∣)`. -/
@[ext]
structure NatDvd where
  /-- The underlying natural number. -/
  val : ℕ

/-- Commutative semigroup structure on `NatDvd` given by multiplication of natural numbers. -/
instance instCommSemigroupNatDvd : CommSemigroup NatDvd where
  mul a b := ⟨a.val * b.val⟩
  mul_assoc a b c := NatDvd.ext (mul_assoc a.val b.val c.val)
  mul_comm a b := NatDvd.ext (mul_comm a.val b.val)

/-- Underlying natural number of a product in `NatDvd`. -/
@[simp]
theorem NatDvd.mul_val (a b : NatDvd) : (a * b).val = a.val * b.val :=
  rfl

/-- Partial order on `NatDvd` given by divisibility (`a ≤ b ↔ a.val ∣ b.val`). -/
instance instPartialOrderNatDvd : PartialOrder NatDvd where
  le a b := a.val ∣ b.val
  le_refl a := dvd_refl a.val
  le_trans _ _ _ hab hbc := dvd_trans hab hbc
  le_antisymm _ _ hab hba := NatDvd.ext (Nat.dvd_antisymm hab hba)

/-- Characterization of `≤` on `NatDvd` as divisibility in `ℕ`. -/
@[simp]
theorem NatDvd.le_iff (a b : NatDvd) : a ≤ b ↔ a.val ∣ b.val :=
  Iff.rfl

/-- Left multiplication in `NatDvd` is monotone with respect to divisibility. -/
instance instMulLeftMonoNatDvd : MulLeftMono NatDvd where
  elim a _ _ hbc := mul_dvd_mul_left a.val hbc

/-- Right multiplication in `NatDvd` is monotone with respect to divisibility. -/
instance instMulRightMonoNatDvd : MulRightMono NatDvd where
  elim a _ _ hbc := mul_dvd_mul_right hbc a.val

/-- `(ℕ, ·, ∣)` is a regular ordered semigroup since `a ∣ a * 1 * a` for every `a`. -/
instance instIsRegularOrderedSemigroupNatDvd : IsRegularOrderedSemigroup NatDvd where
  orderedRegular a := ⟨⟨1⟩, by simp⟩

/-- Ordered semigroup isomorphism `IdealSemigroup ℤ ≃*o NatDvd` sending `⟨n⟩` to `|n|`. -/
noncomputable def idealSemigroupIntIsoNatDvd : OrderSemigroupIso (IdealSemigroup ℤ) NatDvd :=
  let f : OrderSemigroupHom (IdealSemigroup ℤ) NatDvd :=
    { toFun := fun A ↦ ⟨(Submodule.IsPrincipal.generator A.val).natAbs⟩
      map_mul' := fun A B ↦ by
        apply NatDvd.ext
        dsimp only [NatDvd.mul_val]
        have hspan : Ideal.span {Submodule.IsPrincipal.generator (A * B).val} =
            Ideal.span {Submodule.IsPrincipal.generator A.val *
              Submodule.IsPrincipal.generator B.val} := by
          rw [ideal_span_singleton_generator]
          conv_rhs =>
            rw [← Ideal.span_singleton_mul_span_singleton,
              ideal_span_singleton_generator, ideal_span_singleton_generator]
          rfl
        have hassoc : Associated (Submodule.IsPrincipal.generator (A * B).val)
            (Submodule.IsPrincipal.generator A.val * Submodule.IsPrincipal.generator B.val) :=
          Ideal.span_singleton_eq_span_singleton.mp hspan
        exact (Int.associated_iff_natAbs.mp hassoc).trans (Int.natAbs_mul _ _)
      monotone' := fun A B hAB ↦ by
        rw [NatDvd.le_iff, Int.natAbs_dvd_natAbs, ← Ideal.span_singleton_le_span_singleton,
          ideal_span_singleton_generator, ideal_span_singleton_generator]
        exact hAB }
  OrderedSemigroup.isoOfBijective f
    ⟨fun A B hAB ↦ by
      have habs : (Submodule.IsPrincipal.generator A.val).natAbs =
          (Submodule.IsPrincipal.generator B.val).natAbs := congrArg NatDvd.val hAB
      apply IdealSemigroup.ext
      rw [← ideal_span_singleton_generator A.val, ← ideal_span_singleton_generator B.val,
        Ideal.span_singleton_eq_span_singleton]
      exact Int.associated_iff_natAbs.mpr habs,
     fun n ↦ by
      refine ⟨IdealSemigroup.principal (n.val : ℤ), ?_⟩
      apply NatDvd.ext
      dsimp only [f]
      have hassoc : Associated (Submodule.IsPrincipal.generator (Ideal.span {(n.val : ℤ)}))
          (n.val : ℤ) :=
        Ideal.span_singleton_eq_span_singleton.mp (ideal_span_singleton_generator _)
      exact (Int.associated_iff_natAbs.mp hassoc).trans (Int.natAbs_natCast n.val)⟩
    (fun {A B} ↦ by
      change (Submodule.IsPrincipal.generator A.val).natAbs ∣
        (Submodule.IsPrincipal.generator B.val).natAbs ↔ A ≤ B
      rw [Int.natAbs_dvd_natAbs, ← Ideal.span_singleton_le_span_singleton,
        ideal_span_singleton_generator, ideal_span_singleton_generator]
      exact Iff.rfl)

/-- On principal ideals of `ℤ`, `idealSemigroupIntIsoNatDvd` maps `⟨n⟩` to `⟨n.natAbs⟩`. -/
@[simp]
theorem idealSemigroupIntIsoNatDvd_principal (n : ℤ) :
    idealSemigroupIntIsoNatDvd (IdealSemigroup.principal n) = ⟨n.natAbs⟩ := by
  apply NatDvd.ext
  dsimp only [idealSemigroupIntIsoNatDvd, OrderedSemigroup.isoOfBijective_apply]
  have hassoc : Associated (Submodule.IsPrincipal.generator (Ideal.span {n})) n :=
    Ideal.span_singleton_eq_span_singleton.mp (ideal_span_singleton_generator _)
  exact Int.associated_iff_natAbs.mp hassoc

end IntExample

section ZModExample

/-- The set `D(n)` of positive divisors of a nonzero natural number `n`. -/
def PositiveDivisors (n : ℕ) := {d : ℕ // d ∈ Nat.divisors n}

private theorem gcd_mul_gcd_left (x y n : ℕ) :
    Nat.gcd (Nat.gcd x n * y) n = Nat.gcd (x * y) n := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd
      (dvd_trans (Nat.gcd_dvd_left _ _) (mul_dvd_mul_right (Nat.gcd_dvd_left x n) y))
      (Nat.gcd_dvd_right _ _)
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have h1 : Nat.gcd (x * y) n ∣ x * y := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (x * y) n ∣ n * y := dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) y
    have h3 : Nat.gcd (x * y) n ∣ Nat.gcd (x * y) (n * y) := Nat.dvd_gcd h1 h2
    rwa [Nat.gcd_mul_right] at h3

private theorem gcd_mul_gcd_right (x y n : ℕ) :
    Nat.gcd (x * Nat.gcd y n) n = Nat.gcd (x * y) n := by
  rw [mul_comm x (Nat.gcd y n), gcd_mul_gcd_left, mul_comm y x]

/-- Commutative semigroup structure on `PositiveDivisors n` given by `d₁ * d₂ = gcd(d₁ * d₂, n)`. -/
instance instCommSemigroupPositiveDivisors (n : ℕ) [NeZero n] :
    CommSemigroup (PositiveDivisors n) where
  mul d₁ d₂ :=
    ⟨Nat.gcd (d₁.1 * d₂.1) n, Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, NeZero.ne n⟩⟩
  mul_assoc a b c := by
    apply Subtype.ext
    change Nat.gcd (Nat.gcd (a.1 * b.1) n * c.1) n = Nat.gcd (a.1 * Nat.gcd (b.1 * c.1) n) n
    rw [gcd_mul_gcd_left, gcd_mul_gcd_right, mul_assoc]
  mul_comm a b := by
    apply Subtype.ext
    change Nat.gcd (a.1 * b.1) n = Nat.gcd (b.1 * a.1) n
    rw [mul_comm a.1 b.1]

/-- Underlying natural number of a product in `PositiveDivisors n`. -/
@[simp]
theorem PositiveDivisors.mul_coe {n : ℕ} [NeZero n] (d₁ d₂ : PositiveDivisors n) :
    (d₁ * d₂).1 = Nat.gcd (d₁.1 * d₂.1) n :=
  rfl

/-- Partial order on `PositiveDivisors n` given by divisibility (`d₁ ≤ d₂ ↔ d₁.1 ∣ d₂.1`). -/
instance instPartialOrderPositiveDivisors (n : ℕ) :
    PartialOrder (PositiveDivisors n) where
  le d₁ d₂ := d₁.1 ∣ d₂.1
  le_refl d := dvd_refl d.1
  le_trans _ _ _ hab hbc := dvd_trans hab hbc
  le_antisymm _ _ hab hba := Subtype.ext (Nat.dvd_antisymm hab hba)

/-- Characterization of `≤` on `PositiveDivisors n` as divisibility in `ℕ`. -/
@[simp]
theorem PositiveDivisors.le_iff {n : ℕ} (d₁ d₂ : PositiveDivisors n) :
    d₁ ≤ d₂ ↔ d₁.1 ∣ d₂.1 :=
  Iff.rfl

/-- Left multiplication in `PositiveDivisors n` is monotone with respect to divisibility. -/
instance instMulLeftMonoPositiveDivisors (n : ℕ) [NeZero n] :
    MulLeftMono (PositiveDivisors n) where
  elim a _ _ hbc := by
    simp only [PositiveDivisors.le_iff, PositiveDivisors.mul_coe] at hbc ⊢
    exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (mul_dvd_mul_left a.1 hbc))
      (Nat.gcd_dvd_right _ _)

/-- Right multiplication in `PositiveDivisors n` is monotone with respect to divisibility. -/
instance instMulRightMonoPositiveDivisors (n : ℕ) [NeZero n] :
    MulRightMono (PositiveDivisors n) where
  elim a _ _ hbc := by
    simp only [PositiveDivisors.le_iff, PositiveDivisors.mul_coe] at hbc ⊢
    exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (mul_dvd_mul_right hbc a.1))
      (Nat.gcd_dvd_right _ _)

/-- `(D(n), *, ∣)` is a regular ordered semigroup since `d ≤ d * 1 * d` for every `d ∈ D(n)`. -/
instance instIsRegularOrderedSemigroupPositiveDivisors (n : ℕ) [NeZero n] :
    IsRegularOrderedSemigroup (PositiveDivisors n) where
  orderedRegular d := by
    let u : PositiveDivisors n := ⟨1, Nat.one_mem_divisors.mpr (NeZero.ne n)⟩
    refine ⟨u, ?_⟩
    rw [PositiveDivisors.le_iff, PositiveDivisors.mul_coe (d * u) d,
      PositiveDivisors.mul_coe d u]
    change d.1 ∣ Nat.gcd (Nat.gcd (d.1 * 1) n * d.1) n
    rw [mul_one, gcd_mul_gcd_left]
    exact Nat.dvd_gcd (dvd_mul_right d.1 d.1) (Nat.dvd_of_mem_divisors d.2)

private theorem zmod_span_eq_span_gcd (n : ℕ) [NeZero n] (a : ZMod n) :
    Ideal.span ({a} : Set (ZMod n)) = Ideal.span ({((Nat.gcd a.val n : ℕ) : ZMod n)}) := by
  apply le_antisymm
  · rw [Ideal.span_singleton_le_span_singleton]
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_left a.val n
    refine ⟨(k : ZMod n), ?_⟩
    conv_lhs => rw [← ZMod.natCast_zmod_val a, hk, Nat.cast_mul]
  · rw [Ideal.span_singleton_le_span_singleton]
    refine ⟨(Nat.gcdA a.val n : ZMod n), ?_⟩
    have hbez_int : (Nat.gcd a.val n : ℤ) =
        (a.val : ℤ) * Nat.gcdA a.val n + (n : ℤ) * Nat.gcdB a.val n :=
      Nat.gcd_eq_gcd_ab a.val n
    have hbez : ((Nat.gcd a.val n : ℕ) : ZMod n) =
        ((a.val : ℤ) : ZMod n) * (Nat.gcdA a.val n : ZMod n) +
          ((n : ℤ) : ZMod n) * (Nat.gcdB a.val n : ZMod n) := by
      have hcast := congrArg (Int.cast : ℤ → ZMod n) hbez_int
      simpa using hcast
    rw [hbez, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_natCast,
      ZMod.natCast_self, zero_mul, add_zero]

private theorem zmod_natCast_dvd_iff {n d₁ d₂ : ℕ} [NeZero n] (hd₁ : d₁ ∣ n) :
    ((d₁ : ℕ) : ZMod n) ∣ ((d₂ : ℕ) : ZMod n) ↔ d₁ ∣ d₂ := by
  constructor
  · rintro ⟨r, hr⟩
    have hzero : (((d₂ : ℤ) - (d₁ : ℤ) * (r.val : ℤ) : ℤ) : ZMod n) = 0 := by
      rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
        Int.cast_natCast, ZMod.natCast_zmod_val, hr, sub_self]
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((d₂ : ℤ) - (d₁ : ℤ) * (r.val : ℤ)) n).mp
      hzero
    have hd₁_int : (d₁ : ℤ) ∣ (d₂ : ℤ) := by
      refine ⟨(r.val : ℤ) + (n / d₁ : ℕ) * k, ?_⟩
      have hn : (n : ℤ) = (d₁ : ℤ) * (n / d₁ : ℕ) := by
        exact_mod_cast (Nat.mul_div_cancel' hd₁).symm
      calc
        (d₂ : ℤ) = (d₂ : ℤ) - (d₁ : ℤ) * (r.val : ℤ) + (d₁ : ℤ) * (r.val : ℤ) := by ring
        _ = (n : ℤ) * k + (d₁ : ℤ) * (r.val : ℤ) := by rw [hk]
        _ = (d₁ : ℤ) * (n / d₁ : ℕ) * k + (d₁ : ℤ) * (r.val : ℤ) := by rw [hn]
        _ = (d₁ : ℤ) * ((r.val : ℤ) + (n / d₁ : ℕ) * k) := by ring
    exact Int.ofNat_dvd.mp hd₁_int
  · rintro ⟨k, rfl⟩
    exact ⟨(k : ZMod n), Nat.cast_mul d₁ k⟩

private theorem zmod_span_natCast_eq_iff {n d₁ d₂ : ℕ} [NeZero n] (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) :
    Ideal.span ({((d₁ : ℕ) : ZMod n)}) = Ideal.span ({((d₂ : ℕ) : ZMod n)}) ↔ d₁ = d₂ := by
  rw [le_antisymm_iff, Ideal.span_singleton_le_span_singleton,
    Ideal.span_singleton_le_span_singleton, zmod_natCast_dvd_iff hd₁, zmod_natCast_dvd_iff hd₂]
  exact ⟨fun ⟨h12, h21⟩ ↦ Nat.dvd_antisymm h21 h12, fun h ↦ h ▸ ⟨dvd_rfl, dvd_rfl⟩⟩

private theorem zmod_span_natCast_eq_span_gcd (n m : ℕ) :
    Ideal.span ({((m : ℕ) : ZMod n)}) = Ideal.span ({((Nat.gcd m n : ℕ) : ZMod n)}) := by
  apply le_antisymm
  · rw [Ideal.span_singleton_le_span_singleton]
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_left m n
    refine ⟨(k : ZMod n), ?_⟩
    conv_lhs => rw [hk, Nat.cast_mul]
  · rw [Ideal.span_singleton_le_span_singleton]
    refine ⟨(Nat.gcdA m n : ZMod n), ?_⟩
    have hbez_int : (Nat.gcd m n : ℤ) =
        (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n :=
      Nat.gcd_eq_gcd_ab m n
    have hbez : ((Nat.gcd m n : ℕ) : ZMod n) =
        ((m : ℤ) : ZMod n) * (Nat.gcdA m n : ZMod n) +
          ((n : ℤ) : ZMod n) * (Nat.gcdB m n : ZMod n) := by
      have hcast := congrArg (Int.cast : ℤ → ZMod n) hbez_int
      simpa using hcast
    rw [hbez, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]

/-- Ordered semigroup isomorphism `IdealSemigroup (ZMod n) ≃*o PositiveDivisors n` mapping each
ideal `⟨a⟩` to `gcd(a.val, n)`. -/
noncomputable def idealSemigroupZModIsoPositiveDivisors (n : ℕ) [NeZero n] :
    OrderSemigroupIso (IdealSemigroup (ZMod n)) (PositiveDivisors n) :=
  have := IsPrincipalIdealRing.of_surjective (Int.castRingHom (ZMod n)) ZMod.intCast_surjective
  let f : OrderSemigroupHom (IdealSemigroup (ZMod n)) (PositiveDivisors n) :=
    { toFun := fun A ↦
        ⟨Nat.gcd (Submodule.IsPrincipal.generator A.val).val n,
          Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, NeZero.ne n⟩⟩
      map_mul' := fun A B ↦ by
        apply Subtype.ext
        change Nat.gcd (Submodule.IsPrincipal.generator (A * B).val).val n =
          Nat.gcd (Nat.gcd (Submodule.IsPrincipal.generator A.val).val n *
            Nat.gcd (Submodule.IsPrincipal.generator B.val).val n) n
        let a := Submodule.IsPrincipal.generator A.val
        let b := Submodule.IsPrincipal.generator B.val
        let c := Submodule.IsPrincipal.generator (A * B).val
        have hspan : Ideal.span {((Nat.gcd c.val n : ℕ) : ZMod n)} =
            Ideal.span {((Nat.gcd (Nat.gcd a.val n * Nat.gcd b.val n) n : ℕ) : ZMod n)} := by
          calc
            Ideal.span {((Nat.gcd c.val n : ℕ) : ZMod n)} = Ideal.span {c} :=
              (zmod_span_eq_span_gcd n c).symm
            _ = (A * B).val := ideal_span_singleton_generator _
            _ = Ideal.span {a} * Ideal.span {b} := by
              rw [IdealSemigroup.mul_val, ideal_span_singleton_generator,
                ideal_span_singleton_generator]
            _ = Ideal.span {((Nat.gcd a.val n : ℕ) : ZMod n)} *
                  Ideal.span {((Nat.gcd b.val n : ℕ) : ZMod n)} := by
              rw [zmod_span_eq_span_gcd n a, zmod_span_eq_span_gcd n b]
            _ = Ideal.span {(((Nat.gcd a.val n * Nat.gcd b.val n : ℕ)) : ZMod n)} := by
              rw [Ideal.span_singleton_mul_span_singleton, Nat.cast_mul]
            _ = Ideal.span {((Nat.gcd (Nat.gcd a.val n * Nat.gcd b.val n) n : ℕ) : ZMod n)} :=
              zmod_span_natCast_eq_span_gcd n _
        exact (zmod_span_natCast_eq_iff (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)).mp hspan
      monotone' := fun A B hAB ↦ by
        change Nat.gcd (Submodule.IsPrincipal.generator A.val).val n ∣
          Nat.gcd (Submodule.IsPrincipal.generator B.val).val n
        rw [← zmod_natCast_dvd_iff (Nat.gcd_dvd_right _ _),
          ← Ideal.span_singleton_le_span_singleton,
          ← zmod_span_eq_span_gcd, ← zmod_span_eq_span_gcd,
          ideal_span_singleton_generator, ideal_span_singleton_generator]
        exact hAB }
  OrderedSemigroup.isoOfBijective f
    ⟨fun A B hAB ↦ by
      have hgcd : Nat.gcd (Submodule.IsPrincipal.generator A.val).val n =
          Nat.gcd (Submodule.IsPrincipal.generator B.val).val n := congrArg Subtype.val hAB
      apply IdealSemigroup.ext
      rw [← ideal_span_singleton_generator A.val, ← ideal_span_singleton_generator B.val,
        zmod_span_eq_span_gcd n (Submodule.IsPrincipal.generator A.val),
        zmod_span_eq_span_gcd n (Submodule.IsPrincipal.generator B.val), hgcd],
     fun d ↦ by
      refine ⟨IdealSemigroup.principal (d.1 : ZMod n), ?_⟩
      apply Subtype.ext
      dsimp only [f]
      have hspan : Ideal.span {((Nat.gcd
            (Submodule.IsPrincipal.generator (Ideal.span {(d.1 : ZMod n)})).val n : ℕ) : ZMod n)} =
          Ideal.span {(d.1 : ZMod n)} := by
        rw [← zmod_span_eq_span_gcd, ideal_span_singleton_generator]
      exact (zmod_span_natCast_eq_iff (Nat.gcd_dvd_right _ _)
        (Nat.dvd_of_mem_divisors d.2)).mp hspan⟩
    (fun {A B} ↦ by
      change Nat.gcd (Submodule.IsPrincipal.generator A.val).val n ∣
        Nat.gcd (Submodule.IsPrincipal.generator B.val).val n ↔ A ≤ B
      rw [← zmod_natCast_dvd_iff (Nat.gcd_dvd_right _ _),
        ← Ideal.span_singleton_le_span_singleton,
        ← zmod_span_eq_span_gcd, ← zmod_span_eq_span_gcd,
        ideal_span_singleton_generator, ideal_span_singleton_generator]
      exact Iff.rfl)

/-- On a principal ideal `⟨d⟩` generated by a positive divisor `d ∣ n`,
`idealSemigroupZModIsoPositiveDivisors n` maps `⟨d⟩` to `⟨d, _⟩`. -/
theorem idealSemigroupZModIsoPositiveDivisors_principal (n : ℕ) [NeZero n] (d : ℕ)
    (_hd0 : 0 < d) (hdn : d ∣ n) :
    idealSemigroupZModIsoPositiveDivisors n (IdealSemigroup.principal (d : ZMod n)) =
      ⟨d, Nat.mem_divisors.mpr ⟨hdn, NeZero.ne n⟩⟩ := by
  apply Subtype.ext
  dsimp only [idealSemigroupZModIsoPositiveDivisors, OrderedSemigroup.isoOfBijective_apply]
  have := IsPrincipalIdealRing.of_surjective (Int.castRingHom (ZMod n)) ZMod.intCast_surjective
  have hspan : Ideal.span {((Nat.gcd
        (Submodule.IsPrincipal.generator (Ideal.span {(d : ZMod n)})).val n : ℕ) : ZMod n)} =
      Ideal.span {(d : ZMod n)} := by
    rw [← zmod_span_eq_span_gcd, ideal_span_singleton_generator]
  exact (zmod_span_natCast_eq_iff (Nat.gcd_dvd_right _ _) hdn).mp hspan

end ZModExample

section PolynomialExample

open scoped Polynomial

/-- The associate equivalence relation `p ~ q ↔ ∃ a : Fˣ, p = a • q` on `F[X]`. -/
def polyAssocSetoid (F : Type*) [Field F] : Setoid F[X] where
  r p q := ∃ a : Fˣ, p = a • q
  iseqv :=
    { refl := fun p ↦ ⟨1, by simp⟩
      symm := fun ⟨a, ha⟩ ↦ ⟨a⁻¹, by simp [ha, smul_smul]⟩
      trans := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a * b, by simp [ha, hb, mul_smul]⟩ }

/-- Over a field `F`, two polynomials are scalar-unit multiples (`polyAssocSetoid F p q`) if and
only if they are `Associated` in `F[X]`. -/
theorem polyAssocSetoid_iff_associated {F : Type*} [Field F] (p q : F[X]) :
    polyAssocSetoid F p q ↔ Associated p q := by
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨⟨Polynomial.C ((a⁻¹ : Fˣ) : F), Polynomial.C (a : F), ?_, ?_⟩, ?_⟩
    · rw [← Polynomial.C_mul, Units.inv_mul, map_one]
    · rw [← Polynomial.C_mul, Units.mul_inv, map_one]
    · change a • q * Polynomial.C ((a⁻¹ : Fˣ) : F) = q
      rw [Units.smul_def, Polynomial.smul_eq_C_mul, mul_comm (Polynomial.C (a : F)),
        mul_assoc, ← Polynomial.C_mul, Units.mul_inv, map_one, mul_one]
  · rintro ⟨u, rfl⟩
    have hdeg : u.1.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    have hu0 : u.1 ≠ 0 := u.ne_zero
    have hc0 : u.1.coeff 0 ≠ 0 := by
      intro h0
      apply hu0
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, h0, map_zero]
    have hqp : polyAssocSetoid F (p * u.1) p := by
      refine ⟨Units.mk0 (u.1.coeff 0) hc0, ?_⟩
      rw [Units.smul_def, Units.val_mk0, Polynomial.smul_eq_C_mul,
        ← Polynomial.eq_C_of_natDegree_eq_zero hdeg, mul_comm]
    exact (polyAssocSetoid F).symm hqp

/-- For every nonzero scalar `a : Fˣ`, the principal ideal `⟨C a⟩` in `F[X]` is the unit ideal
`⊥ : IdealSemigroup F[X]`. -/
theorem idealSemigroup_polynomial_principal_unit_smul {F : Type*} [Field F] (a : Fˣ) :
    IdealSemigroup.principal (Polynomial.C (a : F)) = ⊥ := by
  rw [IdealSemigroup.bot_eq_principal_one]
  apply IdealSemigroup.ext
  rw [IdealSemigroup.principal_val, IdealSemigroup.principal_val,
    Ideal.span_singleton_eq_span_singleton]
  have hassoc : polyAssocSetoid F (Polynomial.C (a : F)) 1 :=
    ⟨a, by simp [Units.smul_def, Polynomial.smul_eq_C_mul]⟩
  exact (polyAssocSetoid_iff_associated _ _).mp hassoc

/-- The quotient `F[X] / ~` of polynomials modulo nonzero scalar multiples. -/
abbrev PolyAssocQuotient (F : Type*) [Field F] := Quotient (polyAssocSetoid F)

/-- Commutative semigroup structure on `PolyAssocQuotient F` induced by polynomial
multiplication. -/
noncomputable instance instCommSemigroupPolyAssocQuotient (F : Type*) [Field F] :
    CommSemigroup (PolyAssocQuotient F) where
  mul := Quotient.lift₂ (fun p q ↦ ⟦p * q⟧) (by
    rintro p₁ q₁ p₂ q₂ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact Quotient.sound ⟨a * b, by
      simp only [Units.smul_def, Units.val_mul, Polynomial.smul_eq_C_mul, map_mul]
      ring⟩)
  mul_assoc := Quotient.ind fun p ↦ Quotient.ind fun q ↦ Quotient.ind fun r ↦
    congrArg (Quotient.mk _) (mul_assoc p q r)
  mul_comm := Quotient.ind fun p ↦ Quotient.ind fun q ↦
    congrArg (Quotient.mk _) (mul_comm p q)

/-- Multiplication of equivalence classes in `PolyAssocQuotient F`. -/
@[simp]
theorem polyAssocQuotient_mk_mul_mk {F : Type*} [Field F] (p q : F[X]) :
    (⟦p⟧ : PolyAssocQuotient F) * ⟦q⟧ = ⟦p * q⟧ :=
  rfl

/-- Partial order on `PolyAssocQuotient F` induced by polynomial divisibility
(`⟦p⟧ ≤ ⟦q⟧ ↔ p ∣ q`). -/
instance instPartialOrderPolyAssocQuotient (F : Type*) [Field F] :
    PartialOrder (PolyAssocQuotient F) where
  le := Quotient.lift₂ (fun p q ↦ p ∣ q) (by
    rintro p₁ q₁ p₂ q₂ hp hq
    have hpu : Associated p₁ p₂ := (polyAssocSetoid_iff_associated p₁ p₂).mp hp
    have hqu : Associated q₁ q₂ := (polyAssocSetoid_iff_associated q₁ q₂).mp hq
    exact propext ⟨fun h ↦ hpu.symm.dvd.trans (h.trans hqu.dvd),
      fun h ↦ hpu.dvd.trans (h.trans hqu.symm.dvd)⟩)
  le_refl := Quotient.ind fun p ↦ dvd_refl p
  le_trans := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ Quotient.ind fun _ hpq hqr ↦
    dvd_trans hpq hqr
  le_antisymm := Quotient.ind fun p ↦ Quotient.ind fun q hpq hqp ↦
    Quotient.sound ((polyAssocSetoid_iff_associated p q).mpr (associated_of_dvd_dvd hpq hqp))

/-- Characterization of `≤` on `PolyAssocQuotient F` in terms of divisibility in `F[X]`. -/
@[simp]
theorem polyAssocQuotient_mk_le_mk_iff {F : Type*} [Field F] (p q : F[X]) :
    (⟦p⟧ : PolyAssocQuotient F) ≤ ⟦q⟧ ↔ p ∣ q :=
  Iff.rfl

/-- Left multiplication in `PolyAssocQuotient F` is monotone with respect to divisibility. -/
instance instMulLeftMonoPolyAssocQuotient (F : Type*) [Field F] :
    MulLeftMono (PolyAssocQuotient F) where
  elim a b c hbc := by
    revert hbc a b c
    refine Quotient.ind fun a ↦ Quotient.ind fun b ↦ Quotient.ind fun c hbc ↦ ?_
    exact mul_dvd_mul_left a hbc

/-- Right multiplication in `PolyAssocQuotient F` is monotone with respect to divisibility. -/
instance instMulRightMonoPolyAssocQuotient (F : Type*) [Field F] :
    MulRightMono (PolyAssocQuotient F) where
  elim a b c hbc := by
    revert hbc a b c
    refine Quotient.ind fun a ↦ Quotient.ind fun b ↦ Quotient.ind fun c hbc ↦ ?_
    exact mul_dvd_mul_right hbc a

/-- `(F[X] / ~, ·, ∣)` is a regular ordered semigroup since `⟦p⟧ ≤ ⟦p⟧ * ⟦1⟧ * ⟦p⟧`. -/
instance instIsRegularOrderedSemigroupPolyAssocQuotient (F : Type*) [Field F] :
    IsRegularOrderedSemigroup (PolyAssocQuotient F) where
  orderedRegular := Quotient.ind fun p ↦ ⟨⟦1⟧, by simp⟩

/-- Ordered semigroup isomorphism `IdealSemigroup F[X] ≃*o PolyAssocQuotient F` sending each
principal ideal `⟨p⟩` to its equivalence class `⟦p⟧`. -/
noncomputable def idealSemigroupPolynomialIsoQuotient (F : Type*) [Field F] :
    OrderSemigroupIso (IdealSemigroup F[X]) (PolyAssocQuotient F) where
  toFun A := ⟦Submodule.IsPrincipal.generator A.val⟧
  invFun := Quotient.lift IdealSemigroup.principal (by
    intro p q hpq
    apply IdealSemigroup.ext
    rw [IdealSemigroup.principal_val, IdealSemigroup.principal_val,
      Ideal.span_singleton_eq_span_singleton]
    exact (polyAssocSetoid_iff_associated p q).mp hpq)
  left_inv A := by
    apply IdealSemigroup.ext
    dsimp only [Quotient.lift_mk, IdealSemigroup.principal_val]
    exact ideal_span_singleton_generator A.val
  right_inv := Quotient.ind fun p ↦ by
    dsimp only [Quotient.lift_mk, IdealSemigroup.principal_val]
    apply Quotient.sound
    exact (polyAssocSetoid_iff_associated _ p).mpr
      (Ideal.span_singleton_eq_span_singleton.mp (ideal_span_singleton_generator _))
  map_mul' A B := by
    apply Quotient.sound
    refine (polyAssocSetoid_iff_associated _ _).mpr ?_
    rw [← Ideal.span_singleton_eq_span_singleton, ideal_span_singleton_generator]
    conv_rhs =>
      rw [← Ideal.span_singleton_mul_span_singleton,
        ideal_span_singleton_generator, ideal_span_singleton_generator]
    rfl
  map_rel_iff' {A B} := by
    change (⟦Submodule.IsPrincipal.generator A.val⟧ : PolyAssocQuotient F) ≤
      ⟦Submodule.IsPrincipal.generator B.val⟧ ↔ A ≤ B
    rw [polyAssocQuotient_mk_le_mk_iff, ← Ideal.span_singleton_le_span_singleton,
      ideal_span_singleton_generator, ideal_span_singleton_generator]
    exact Iff.rfl

/-- On principal ideals of `F[X]`, `idealSemigroupPolynomialIsoQuotient F` maps `⟨p⟩` to `⟦p⟧`. -/
@[simp]
theorem idealSemigroupPolynomialIsoQuotient_principal {F : Type*} [Field F] (p : F[X]) :
    idealSemigroupPolynomialIsoQuotient F (IdealSemigroup.principal p) = ⟦p⟧ := by
  apply Quotient.sound
  exact (polyAssocSetoid_iff_associated _ p).mpr
    (Ideal.span_singleton_eq_span_singleton.mp (ideal_span_singleton_generator _))

end PolynomialExample

end Papers.arxiv_2605_25184
