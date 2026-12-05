module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ján Mináč, Tung T. Nguyen, Nguyen Duy
   Tân, "Sums of units in finite rings and applications to Cayley graphs", arXiv:2607.00404,
   https://arxiv.org/abs/2607.00404v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.UnitEquation.ExceptionalUnit
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import PaperLib.LinearAlgebra.Matrix.BlockCompletion.RankNormal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Unique
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The `n`-Sum Property, GCD-Sets, and `2`-Sum in Matrix Rings

This module formalizes the general `n`-sum property with respect to a subset, the `2`-sum property
with respect to units, gcd-sets, and Section 3.1 (matrix rings over a field) of
`arxiv.tex` under standard Lean axioms, reusing
`Ring.IsExceptionalUnit` from `PaperLib.NumberTheory.UnitEquation.ExceptionalUnit` and
`Matrix.exists_isUnit_mul_mul_eq_rankNormalForm` from
`PaperLib.LinearAlgebra.Matrix.BlockCompletion.RankNormal`.

## Main declarations

* `HasNSumProperty`, `HasTwoSumProperty`, `IsGcdSet`: the `n`-sum property with respect to a
  subset `S`, the `2`-sum property with respect to units, and unit-bi-invariant subsets
  (`Rˣ S Rˣ = S`).
* `HasNSumProperty.mono`, `HasNSumProperty.map_of_surjective`,
  `HasNSumProperty.succ_of_one_mem`, `HasNSumProperty.of_le_of_one_mem`, `HasNSumProperty.prod`,
  `HasNSumProperty.pi`, `hasTwoSumProperty_pi`, `hasTwoSumProperty_of_ringEquiv`,
  `hasTwoSumProperty_of_field`, `hasTwoSumProperty_matrix_one`: structural closure properties
  and base cases for fields other than `𝔽₂` and `1 × 1` matrices.
* `pmSL`, `pmSLSubgroup`: the normalized matrix unit set `± SLₙ(F)` and its subgroup inside
  `GL n F`.
* `exists_gl_mul_mul_gl_eq_diagonal_rankNormal`: rank normal form `P C Q = I_r ⊕ 0_{n - r}`
  over an arbitrary field `F`.
* `exists_sub_det_eq_one`, `matrix_hasNSumProperty_pmSL`, `matrix_hasTwoSumProperty`: for any
  field `F` and `2 ≤ n`, every matrix in `Mₙ(F)` is a difference of two elements of `SLₙ(F)`,
  so `Mₙ(F)` has the `2`-sum property with respect to `± SLₙ(F)` and with respect to units.
* `sum_sl_eq_zero`, `sum_filter_det_eq_one_eq_zero`: over any finite field `F` and `2 ≤ n`, the
  sum of all elements in `SLₙ(F)` vanishes.
* `not_hasTwoSumProperty_zmod_two`, `matrix_two_zmod_two_hasTwoSumProperty`,
  `matrix_three_zmod_three_witness`, `exists_isExceptionalUnit_and_not_zmod_five`: concrete
  sharpness and non-vacuity witnesses.

## Source correspondence

Corresponds to Definitions in Section 2 and Section 3.1 of
`arxiv.tex`:
* Section 2 (lines 298, 324–329, 519): `HasNSumProperty`, `HasTwoSumProperty`, `IsGcdSet`,
  `hasTwoSumProperty_of_field`, `hasTwoSumProperty_matrix_one` (with Nagell's exceptional units
  represented via `Ring.IsExceptionalUnit` in `exists_isExceptionalUnit_and_not_zmod_five`).
* Section 3 (lines 592–594): `HasNSumProperty`, `HasNSumProperty.mono`,
  `HasNSumProperty.map_of_surjective`, `HasNSumProperty.succ_of_one_mem`,
  `HasNSumProperty.of_le_of_one_mem`, `HasNSumProperty.prod`, `HasNSumProperty.pi`,
  `hasTwoSumProperty_pi`, `hasTwoSumProperty_of_ringEquiv`.
* Section 3.1 (lines 621–729): `pmSL`, `pmSLSubgroup`,
  `exists_gl_mul_mul_gl_eq_diagonal_rankNormal`, `exists_sub_det_eq_one`,
  `matrix_hasNSumProperty_pmSL`, `matrix_hasTwoSumProperty`, `sum_sl_eq_zero`,
  `sum_filter_det_eq_one_eq_zero`.
-/

public section

namespace Papers.arxiv_2607_00404

/-! ### 1. The `n`-Sum Property, `2`-Sum Property, and GCD-Sets -/

section Definitions

/-- A monoid `R` has the `n`-sum property with respect to a subset `S ⊆ R` if every element of `R`
can be written as a sum of `n` elements of `S`. -/
@[expose] def HasNSumProperty {R : Type*} [AddCommMonoid R] (n : ℕ) (S : Set R) : Prop :=
  ∀ x : R, ∃ f : Fin n → R, (∀ i, f i ∈ S) ∧ ∑ i, f i = x

/-- Definitional unfolding of `HasNSumProperty`. -/
theorem hasNSumProperty_def {R : Type*} [AddCommMonoid R] (n : ℕ) (S : Set R) :
    HasNSumProperty n S ↔ ∀ x : R, ∃ f : Fin n → R, (∀ i, f i ∈ S) ∧ ∑ i, f i = x :=
  Iff.rfl

/-- A semiring `R` has the `2`-sum property if every element of `R` is a sum of two units. -/
@[expose] def HasTwoSumProperty (R : Type*) [Semiring R] : Prop :=
  HasNSumProperty 2 {u : R | IsUnit u}

/-- Definitional unfolding of `HasTwoSumProperty`. -/
theorem hasTwoSumProperty_def (R : Type*) [Semiring R] :
    HasTwoSumProperty R ↔ HasNSumProperty 2 {u : R | IsUnit u} :=
  Iff.rfl

/-- Elementwise characterization of `HasTwoSumProperty`: every element `x : R` equals `u + v` for
units `u` and `v`. -/
@[simp, grind =]
theorem hasTwoSumProperty_iff (R : Type*) [Semiring R] :
    HasTwoSumProperty R ↔ ∀ x : R, ∃ u v : R, IsUnit u ∧ IsUnit v ∧ u + v = x := by
  constructor
  · intro h x
    obtain ⟨f, hfS, hsum⟩ := h x
    refine ⟨f 0, f 1, hfS 0, hfS 1, ?_⟩
    simpa [Fin.sum_univ_two] using hsum
  · intro h x
    obtain ⟨u, v, hu, hv, huv⟩ := h x
    refine ⟨![u, v], fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact hu
      · exact hv
    · simpa [Fin.sum_univ_two] using huv

/-- A subset `S : Set R` of a ring `R` is a gcd-set if it is stable under both left and right
multiplication by units: `u * s * v ∈ S` for all `u, v : Rˣ` and `s ∈ S`. -/
@[expose] def IsGcdSet (R : Type*) [Ring R] (S : Set R) : Prop :=
  ∀ u v : Rˣ, ∀ s ∈ S, (u : R) * s * (v : R) ∈ S

/-- Definitional unfolding of `IsGcdSet`. -/
theorem isGcdSet_def (R : Type*) [Ring R] (S : Set R) :
    IsGcdSet R S ↔ ∀ u v : Rˣ, ∀ s ∈ S, (u : R) * s * (v : R) ∈ S :=
  Iff.rfl

/-- Logical characterization of `IsGcdSet`. -/
@[simp, grind =]
theorem isGcdSet_iff (R : Type*) [Ring R] (S : Set R) :
    IsGcdSet R S ↔ ∀ u v : Rˣ, ∀ s ∈ S, (u : R) * s * (v : R) ∈ S :=
  Iff.rfl

/-- Any gcd-set is symmetric under additive negation (`-1 ∈ Rˣ`). -/
theorem IsGcdSet.neg_mem {R : Type*} [Ring R] {S : Set R} (hS : IsGcdSet R S) {s : R}
    (hs : s ∈ S) : -s ∈ S := by
  simpa using hS (-1) 1 s hs

/-- Any gcd-set is left-stable under `Rˣ`. -/
theorem IsGcdSet.mul_left {R : Type*} [Ring R] {S : Set R} (hS : IsGcdSet R S) (u : Rˣ) {s : R}
    (hs : s ∈ S) : (u : R) * s ∈ S := by
  simpa using hS u 1 s hs

/-- Any gcd-set is right-stable under `Rˣ`. -/
theorem IsGcdSet.mul_right {R : Type*} [Ring R] {S : Set R} (hS : IsGcdSet R S) {s : R}
    (hs : s ∈ S) (v : Rˣ) : s * (v : R) ∈ S := by
  simpa using hS 1 v s hs

end Definitions

/-! ### 2. Structural Properties of `HasNSumProperty` and `HasTwoSumProperty` -/

section GeneralProperties

/-- Monotonicity of `HasNSumProperty` in the generating subset `S`. -/
theorem HasNSumProperty.mono {R : Type*} [AddCommMonoid R] {n : ℕ} {S S' : Set R}
    (hSS' : S ⊆ S') (hS : HasNSumProperty n S) : HasNSumProperty n S' := by
  intro x
  obtain ⟨f, hfS, hsum⟩ := hS x
  exact ⟨f, fun i ↦ hSS' (hfS i), hsum⟩

/-- A surjective additive monoid homomorphism maps the `n`-sum property from `R` to `R'` when
it carries `S` into `S'`. -/
theorem HasNSumProperty.map_of_surjective {R R' : Type*} [AddCommMonoid R] [AddCommMonoid R']
    {n : ℕ} {S : Set R} {S' : Set R'} (φ : R →+ R') (hφ : Function.Surjective φ)
    (hmap : ∀ x ∈ S, φ x ∈ S') (hS : HasNSumProperty n S) : HasNSumProperty n S' := by
  intro y
  obtain ⟨x, rfl⟩ := hφ y
  obtain ⟨f, hfS, hsum⟩ := hS x
  refine ⟨fun i ↦ φ (f i), fun i ↦ hmap _ (hfS i), ?_⟩
  rw [← map_sum, hsum]

/-- A surjective ring homomorphism maps `HasTwoSumProperty` from `R` to `R'`. -/
theorem hasTwoSumProperty_of_surjective {R R' : Type*} [Semiring R] [Semiring R']
    (φ : R →+* R') (hφ : Function.Surjective φ) (hR : HasTwoSumProperty R) :
    HasTwoSumProperty R' :=
  HasNSumProperty.map_of_surjective φ.toAddMonoidHom hφ (fun _ hu ↦ IsUnit.map φ hu) hR

/-- If `1 ∈ S` in a ring `R`, then the `n`-sum property with respect to `S` implies the
`(n + 1)`-sum property with respect to `S`. -/
theorem HasNSumProperty.succ_of_one_mem {R : Type*} [AddCommGroup R] [One R] {n : ℕ}
    {S : Set R} (h1 : (1 : R) ∈ S) (hS : HasNSumProperty n S) : HasNSumProperty (n + 1) S := by
  intro x
  obtain ⟨f, hfS, hsum⟩ := hS (x - 1)
  refine ⟨Fin.snoc f (1 : R), fun i ↦ ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa using h1
    · simpa using hfS j
  · rw [Fin.sum_univ_castSucc]
    simp [hsum]

/-- If `1 ∈ S` in a ring `R` and `m ≤ n`, then the `m`-sum property implies the `n`-sum property
with respect to `S`. -/
theorem HasNSumProperty.of_le_of_one_mem {R : Type*} [AddCommGroup R] [One R] {m n : ℕ}
    {S : Set R} (hmn : m ≤ n) (h1 : (1 : R) ∈ S) (hS : HasNSumProperty m S) :
    HasNSumProperty n S := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmn
    exact hS
  | succ k ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact hS
    · exact (ih (Nat.lt_succ_iff.mp hlt)).succ_of_one_mem h1

/-- Product compatibility for `HasNSumProperty` on a binary Cartesian product. -/
theorem HasNSumProperty.prod {R₁ R₂ : Type*} [AddCommMonoid R₁] [AddCommMonoid R₂] {n : ℕ}
    {S₁ : Set R₁} {S₂ : Set R₂} (h₁ : HasNSumProperty n S₁) (h₂ : HasNSumProperty n S₂) :
    HasNSumProperty n (S₁ ×ˢ S₂) := by
  intro x
  obtain ⟨f₁, hf₁, hs₁⟩ := h₁ x.1
  obtain ⟨f₂, hf₂, hs₂⟩ := h₂ x.2
  refine ⟨fun i ↦ (f₁ i, f₂ i), fun i ↦ ⟨hf₁ i, hf₂ i⟩, ?_⟩
  exact Prod.ext (by rw [Prod.fst_sum]; exact hs₁) (by rw [Prod.snd_sum]; exact hs₂)

/-- Product compatibility for `HasNSumProperty` on an arbitrary indexed Pi product. -/
theorem HasNSumProperty.pi {ι : Type*} {R : ι → Type*} [∀ i, AddCommMonoid (R i)] {n : ℕ}
    {S : ∀ i, Set (R i)} (hS : ∀ i, HasNSumProperty n (S i)) :
    HasNSumProperty n {f : ∀ i, R i | ∀ i, f i ∈ S i} := by
  classical
  intro x
  choose f hfS hsum using fun i ↦ hS i (x i)
  refine ⟨fun j i ↦ f i j, fun j i ↦ hfS i j, ?_⟩
  ext i
  simpa using hsum i

/-- An arbitrary product of semirings with the `2`-sum property has the `2`-sum property. -/
theorem hasTwoSumProperty_pi {ι : Type*} {R : ι → Type*} [∀ i, Semiring (R i)]
    (hR : ∀ i, HasTwoSumProperty (R i)) : HasTwoSumProperty (∀ i, R i) := by
  have hpi := HasNSumProperty.pi hR
  refine hpi.mono (fun f hf ↦ ?_)
  exact Pi.isUnit_iff.mpr hf

/-- A ring equivalence preserves the `2`-sum property. -/
theorem hasTwoSumProperty_of_ringEquiv {R R' : Type*} [Semiring R] [Semiring R']
    (e : R ≃+* R') (hR : HasTwoSumProperty R) : HasTwoSumProperty R' :=
  hasTwoSumProperty_of_surjective e.toRingHom e.surjective hR

/-- Every field `F` other than `𝔽₂` (characterized by `Nat.card F ≠ 2`, covering both finite fields
of cardinality `> 2` and infinite fields) has the `2`-sum property. -/
theorem hasTwoSumProperty_of_field {F : Type*} [Field F] (hF : Nat.card F ≠ 2) :
    HasTwoSumProperty F := by
  classical
  rw [hasTwoSumProperty_iff]
  obtain ⟨u, hu0, hu1⟩ : ∃ u : F, u ≠ 0 ∧ u ≠ 1 := by
    by_contra hnot
    simp only [not_exists, not_and, not_not] at hnot
    let e : Bool ≃ F :=
      { toFun := fun b ↦ if b then 1 else 0
        invFun := fun x ↦ decide (x = 1)
        left_inv := fun b ↦ by cases b <;> simp [zero_ne_one]
        right_inv := fun x ↦ by
          by_cases hx0 : x = 0
          · simp [hx0, zero_ne_one]
          · simp [hnot x hx0] }
    exact hF (by simpa using (Nat.card_congr e.symm))
  intro x
  by_cases hx : x = 0
  · refine ⟨1, -1, isUnit_one, isUnit_one.neg, ?_⟩
    simp [hx]
  · refine ⟨x * u, x * (1 - u), isUnit_iff_ne_zero.mpr (mul_ne_zero hx hu0),
      isUnit_iff_ne_zero.mpr (mul_ne_zero hx (sub_ne_zero.mpr hu1.symm)), ?_⟩
    ring

/-- The `1 × 1` matrix ring over any field `F` with `Nat.card F ≠ 2` has the `2`-sum
property. -/
theorem hasTwoSumProperty_matrix_one {F : Type*} [Field F] (hF : Nat.card F ≠ 2) :
    HasTwoSumProperty (Matrix (Fin 1) (Fin 1) F) :=
  hasTwoSumProperty_of_ringEquiv (Matrix.uniqueRingEquiv (m := Fin 1) (A := F)).symm
    (hasTwoSumProperty_of_field hF)

end GeneralProperties

/-! ### 3. The `± SL_n(F)` Subset and Rank Normal Form -/

section RankNormalForm

/-- The set `± SLₙ(F)` of matrices `A` over a commutative ring `F` with `det A = 1` or
`det (-A) = 1`. -/
def pmSL (n : Type*) [Fintype n] [DecidableEq n] (F : Type*) [CommRing F] :
    Set (Matrix n n F) :=
  {A | A.det = 1 ∨ (-A).det = 1}

/-- Definitional characterization of `pmSL`. -/
theorem pmSL_def (n : Type*) [Fintype n] [DecidableEq n] (F : Type*) [CommRing F] :
    pmSL n F = {A | A.det = 1 ∨ (-A).det = 1} := by
  rfl

/-- Membership characterization for `pmSL`. -/
@[simp, grind =]
theorem mem_pmSL_iff {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [CommRing F]
    {A : Matrix n n F} : A ∈ pmSL n F ↔ A.det = 1 ∨ (-A).det = 1 := by
  rfl

/-- `pmSL n F` is closed under negation. -/
theorem neg_mem_pmSL {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [CommRing F]
    {A : Matrix n n F} (hA : A ∈ pmSL n F) : -A ∈ pmSL n F := by
  simp only [mem_pmSL_iff, neg_neg] at hA ⊢
  exact hA.symm

/-- The identity matrix belongs to `pmSL n F`. -/
theorem one_mem_pmSL {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [CommRing F] :
    (1 : Matrix n n F) ∈ pmSL n F := by
  simp

/-- `pmSL n F` is closed under matrix multiplication. -/
theorem mul_mem_pmSL {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [CommRing F]
    {A B : Matrix n n F} (hA : A ∈ pmSL n F) (hB : B ∈ pmSL n F) : A * B ∈ pmSL n F := by
  simp only [mem_pmSL_iff] at hA hB ⊢
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · left; rw [Matrix.det_mul, hA, hB, mul_one]
  · right; rw [show -(A * B) = A * (-B) by simp, Matrix.det_mul, hA, hB, mul_one]
  · right; rw [show -(A * B) = (-A) * B by simp, Matrix.det_mul, hA, hB, mul_one]
  · left; rw [show A * B = (-A) * (-B) by simp, Matrix.det_mul, hA, hB, mul_one]

/-- Every matrix in `pmSL n F` is invertible. -/
theorem pmSL_subset_isUnit {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [CommRing F] :
    pmSL n F ⊆ {A : Matrix n n F | IsUnit A} := by
  intro A hA
  rw [Set.mem_ofPred_eq, Matrix.isUnit_iff_isUnit_det]
  rcases hA with hA | hA
  · rw [hA]; exact isUnit_one
  · have hneg : (-A).det = (-1 : F) ^ Fintype.card n * A.det := by
      simpa using Matrix.det_neg A
    rw [hA] at hneg
    have hunit : IsUnit ((-1 : F) ^ Fintype.card n * A.det) := by
      rw [← hneg]; exact isUnit_one
    exact isUnit_of_mul_isUnit_right hunit

/-- The subgroup of `GL n F` consisting of matrices in `pmSL n F`. -/
def pmSLSubgroup (n : Type*) [Fintype n] [DecidableEq n] (F : Type*) [CommRing F] :
    Subgroup (Matrix.GeneralLinearGroup n F) where
  carrier := {g | (g : Matrix n n F) ∈ pmSL n F}
  one_mem' := one_mem_pmSL
  mul_mem' {a b} ha hb := mul_mem_pmSL ha hb
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, mem_pmSL_iff] at ha ⊢
    rcases ha with ha | ha
    · left
      have hmul : ((a⁻¹ : Matrix.GeneralLinearGroup n F) : Matrix n n F).det *
          (a : Matrix n n F).det = 1 := by
        rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
      rwa [ha, mul_one] at hmul
    · right
      have hmul : (-(a⁻¹ : Matrix.GeneralLinearGroup n F) : Matrix n n F).det *
          (-(a : Matrix n n F)).det = 1 := by
        rw [← Matrix.det_mul]
        have hprod : (-(a⁻¹ : Matrix.GeneralLinearGroup n F) : Matrix n n F) *
            (-(a : Matrix n n F)) = 1 := by
          simp
        rw [hprod, Matrix.det_one]
      rwa [ha, mul_one] at hmul

/-- Rank normal form over an arbitrary field `F`: every `n × n` matrix `C` is `GL`-equivalent
to `I_r ⊕ 0_{n - r}` for some `r ≤ n`. -/
theorem exists_gl_mul_mul_gl_eq_diagonal_rankNormal {n : ℕ} {F : Type*} [Field F]
    (C : Matrix (Fin n) (Fin n) F) :
    ∃ (P Q : Matrix.GeneralLinearGroup (Fin n) F) (r : ℕ),
      r ≤ n ∧
      (P : Matrix (Fin n) (Fin n) F) * C * (Q : Matrix (Fin n) (Fin n) F) =
        Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) < r then (1 : F) else 0) := by
  obtain ⟨X, Y, hX, hY, hXY⟩ := Matrix.exists_isUnit_mul_mul_eq_rankNormalForm C
  refine ⟨hX.unit, hY.unit, C.rank, C.rank_le_height, ?_⟩
  change X * C * Y = _
  rw [hXY]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.rankNormalForm_apply]
  · have hval : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    simp [Matrix.rankNormalForm_apply, hij, hval]

end RankNormalForm

/-! ### 4. Cyclic Matrix Construction and `2`-Sum in `M_n(F)` (`n ≥ 2`) -/

section MatrixTwoSum

private def cyclicMatrix {n : ℕ} {F : Type*} [Zero F] (x a : Fin n → F) :
    Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j ↦
    if i = j then x i
    else if (j : ℕ) = (i : ℕ) + 1 then a i
    else if (i : ℕ) + 1 = n ∧ (j : ℕ) = 0 then a i
    else 0

private lemma cyclicMatrix_diag {n : ℕ} {F : Type*} [Zero F] (x a : Fin n → F) (i : Fin n) :
    cyclicMatrix x a i i = x i := by
  simp [cyclicMatrix]

private lemma cyclicMatrix_superdiag {n : ℕ} {F : Type*} [Zero F] (x a : Fin n → F) (i : Fin n)
    (hi : (i : ℕ) + 1 < n) :
    cyclicMatrix x a i ⟨(i : ℕ) + 1, hi⟩ = a i := by
  have hne : i ≠ ⟨(i : ℕ) + 1, hi⟩ := by
    intro h
    have hval := congrArg Fin.val h
    simp only at hval
    omega
  simp [cyclicMatrix, hne]

private lemma cyclicMatrix_last_zero {n : ℕ} {F : Type*} [Zero F] (hn : 2 ≤ n)
    (x a : Fin n → F) :
    cyclicMatrix x a ⟨n - 1, by omega⟩ ⟨0, by omega⟩ = a ⟨n - 1, by omega⟩ := by
  have hne : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
    intro h
    have hval := congrArg Fin.val h
    simp only at hval
    omega
  simp [cyclicMatrix, hne, show n - 1 + 1 = n by omega]

private lemma cyclicMatrix_col_zero {n : ℕ} {F : Type*} [Zero F] (hn : 2 ≤ n) (x a : Fin n → F)
    (i : Fin n) :
    cyclicMatrix x a i ⟨0, by omega⟩ =
      if (i : ℕ) = 0 then x ⟨0, by omega⟩
      else if (i : ℕ) = n - 1 then a ⟨n - 1, by omega⟩
      else 0 := by
  by_cases h0 : (i : ℕ) = 0
  · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
    rw [hi0]
    simp [cyclicMatrix]
  · by_cases hlast : (i : ℕ) = n - 1
    · have hil : i = ⟨n - 1, by omega⟩ := Fin.ext hlast
      rw [hil]
      simp [cyclicMatrix_last_zero hn, show n - 1 ≠ 0 by omega]
    · have hne : i ≠ ⟨0, by omega⟩ := fun h ↦ h0 (congrArg Fin.val h)
      have hnotlast : (i : ℕ) + 1 ≠ n := by omega
      simp only [cyclicMatrix, Matrix.of_apply, h0, ↓reduceIte, hlast]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
        ite_eq_right_iff.mpr (fun h ↦ by omega),
        ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hnotlast)]

private lemma det_cyclicMatrix {n : ℕ} {F : Type*} [CommRing F] (hn : 2 ≤ n) (x a : Fin n → F) :
    (cyclicMatrix x a).det =
      (∏ i : Fin n, x i) + (-1 : F) ^ (n + 1) * (∏ i : Fin n, a i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm : 1 ≤ m := by omega
  rw [Matrix.det_succ_column_zero]
  have hsum :
      ∑ i : Fin (m + 1),
          (-1 : F) ^ (i : ℕ) * cyclicMatrix x a i 0 *
            ((cyclicMatrix x a).submatrix i.succAbove Fin.succ).det =
        (-1 : F) ^ 0 * cyclicMatrix x a 0 0 *
            ((cyclicMatrix x a).submatrix (0 : Fin (m + 1)).succAbove Fin.succ).det +
          (-1 : F) ^ m * cyclicMatrix x a (Fin.last m) 0 *
            ((cyclicMatrix x a).submatrix (Fin.last m).succAbove Fin.succ).det := by
    have hsplit := Fin.sum_univ_succ (f := fun i : Fin (m + 1) ↦
      (-1 : F) ^ (i : ℕ) * cyclicMatrix x a i 0 *
        ((cyclicMatrix x a).submatrix i.succAbove Fin.succ).det)
    rw [hsplit]
    congr 1
    let jLast : Fin m := ⟨m - 1, by omega⟩
    have hjLast_succ : jLast.succ = Fin.last m := by
      ext
      simp [jLast, Nat.sub_add_cancel hm]
    have hlast_mem : jLast ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
    have hsum_tail := Finset.add_sum_erase Finset.univ (fun j : Fin m ↦
      (-1 : F) ^ ((j.succ : Fin (m + 1)) : ℕ) * cyclicMatrix x a j.succ 0 *
        ((cyclicMatrix x a).submatrix j.succ.succAbove Fin.succ).det) hlast_mem
    have hzero :
        ∑ j ∈ Finset.univ.erase jLast,
          (-1 : F) ^ ((j.succ : Fin (m + 1)) : ℕ) * cyclicMatrix x a j.succ 0 *
            ((cyclicMatrix x a).submatrix j.succ.succAbove Fin.succ).det = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjne : j ≠ jLast := (Finset.mem_erase.mp hj).1
      have hjval : (j.succ : ℕ) ≠ 0 := Nat.succ_ne_zero _
      have hjval_last : (j.succ : ℕ) ≠ m := by
        intro h
        apply hjne
        ext
        simp only [jLast, Fin.val_succ] at h ⊢
        omega
      have hcol : cyclicMatrix x a j.succ 0 = 0 := by
        have hcol0 := cyclicMatrix_col_zero hn x a j.succ
        change cyclicMatrix x a j.succ ⟨0, by omega⟩ = 0
        rw [hcol0, ite_eq_right_iff.mpr (fun h ↦ absurd h hjval),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by simpa using hjval_last))]
      simp [hcol]
    rw [← hsum_tail, hzero, add_zero, hjLast_succ]
    simp
  rw [hsum]
  have h0_entry : cyclicMatrix x a 0 0 = x 0 := cyclicMatrix_diag x a 0
  have hlast_entry : cyclicMatrix x a (Fin.last m) 0 = a (Fin.last m) := by
    simpa [Fin.last] using cyclicMatrix_last_zero hn x a
  let M0 := (cyclicMatrix x a).submatrix (0 : Fin (m + 1)).succAbove Fin.succ
  have hM0_tri : M0.IsUpperTriangular := by
    intro i j hij
    change cyclicMatrix x a ((0 : Fin (m + 1)).succAbove i) j.succ = 0
    rw [Fin.succAbove_zero]
    have hlt : (j : ℕ) < (i : ℕ) := hij
    have hne : i.succ ≠ j.succ := fun h ↦ hlt.ne (congrArg Fin.val (Fin.succ_injective _ h)).symm
    have h1 : (j.succ : ℕ) ≠ (i.succ : ℕ) + 1 := by
      simp only [Fin.val_succ]
      omega
    have h2 : ¬ ((i.succ : ℕ) + 1 = m + 1 ∧ (j.succ : ℕ) = 0) := by simp
    simp only [cyclicMatrix, Matrix.of_apply]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
  have hM0_det : M0.det = ∏ i : Fin m, x i.succ := by
    rw [Matrix.det_of_isUpperTriangular hM0_tri]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change cyclicMatrix x a ((0 : Fin (m + 1)).succAbove i) i.succ = x i.succ
    rw [Fin.succAbove_zero, cyclicMatrix_diag]
  let Mlast := (cyclicMatrix x a).submatrix (Fin.last m).succAbove Fin.succ
  have hMlast_tri : Mlast.IsLowerTriangular := by
    intro i j hij
    change cyclicMatrix x a ((Fin.last m).succAbove i) j.succ = 0
    have hlt : (i : ℕ) < m := i.isLt
    have hsuccA : (Fin.last m).succAbove i = i.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, hlt])
    rw [hsuccA]
    have hij_nat : (i : ℕ) < (j : ℕ) := hij
    have hne : i.castSucc ≠ j.succ := by
      intro h
      have hval := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_succ] at hval
      omega
    have h1 : (j.succ : ℕ) ≠ (i.castSucc : ℕ) + 1 := by
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
    have h2 : ¬ ((i.castSucc : ℕ) + 1 = m + 1 ∧ (j.succ : ℕ) = 0) := by simp
    simp only [cyclicMatrix, Matrix.of_apply]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
  have hMlast_det : Mlast.det = ∏ i : Fin m, a i.castSucc := by
    rw [Matrix.det_of_isLowerTriangular Mlast hMlast_tri]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change cyclicMatrix x a ((Fin.last m).succAbove i) i.succ = a i.castSucc
    have hsuccA : (Fin.last m).succAbove i = i.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])
    rw [hsuccA]
    have hi1 : (i.castSucc : ℕ) + 1 < m + 1 := by simp
    have heq : i.succ = ⟨(i.castSucc : ℕ) + 1, hi1⟩ := by ext; simp
    rw [heq, cyclicMatrix_superdiag x a i.castSucc hi1]
  rw [h0_entry, hlast_entry]
  change (-1 : F) ^ 0 * x 0 * M0.det + (-1 : F) ^ m * a (Fin.last m) * Mlast.det =
    (∏ i : Fin (m + 1), x i) + (-1 : F) ^ (m + 1 + 1) * (∏ i : Fin (m + 1), a i)
  rw [hM0_det, hMlast_det]
  have hprod_x : x 0 * ∏ i : Fin m, x i.succ = ∏ i : Fin (m + 1), x i :=
    (Fin.prod_univ_succ x).symm
  have hprod_a : (∏ i : Fin m, a i.castSucc) * a (Fin.last m) = ∏ i : Fin (m + 1), a i :=
    (Fin.prod_univ_castSucc a).symm
  have hsign : (-1 : F) ^ m = (-1 : F) ^ (m + 1 + 1) := by
    rw [add_assoc, show (1 + 1 : ℕ) = 2 by rfl, pow_add, neg_one_sq, mul_one]
  calc
    (-1 : F) ^ 0 * x 0 * ∏ i : Fin m, x i.succ +
        (-1 : F) ^ m * a (Fin.last m) * ∏ i : Fin m, a i.castSucc
      = x 0 * ∏ i : Fin m, x i.succ +
          (-1 : F) ^ m * ((∏ i : Fin m, a i.castSucc) * a (Fin.last m)) := by
        simp [mul_assoc, mul_left_comm, mul_comm]
    _ = (∏ i : Fin (m + 1), x i) + (-1 : F) ^ (m + 1 + 1) * (∏ i : Fin (m + 1), a i) := by
        rw [hprod_x, hprod_a, hsign]

private lemma cyclicMatrix_sub {n : ℕ} {F : Type*} [Ring F] (x y a : Fin n → F) :
    cyclicMatrix x a - cyclicMatrix y a = Matrix.diagonal (fun i ↦ x i - y i) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [cyclicMatrix_diag]
  · simp only [Matrix.sub_apply, Matrix.diagonal_apply, hij, ↓reduceIte]
    simp only [cyclicMatrix, Matrix.of_apply]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
    split_ifs <;> simp

/-- Over any field `F` and for every `n ≥ 2`, any `n × n` matrix `C` can be written as `A - B`
with `A.det = 1` and `B.det = 1`. -/
theorem exists_sub_det_eq_one {n : ℕ} {F : Type*} [Field F] (hn : 2 ≤ n)
    (C : Matrix (Fin n) (Fin n) F) :
    ∃ A B : Matrix (Fin n) (Fin n) F, A.det = 1 ∧ B.det = 1 ∧ A - B = C := by
  obtain ⟨P, Q, r, hr, hPCQ⟩ := exists_gl_mul_mul_gl_eq_diagonal_rankNormal C
  let α : F := (P : Matrix (Fin n) (Fin n) F).det * (Q : Matrix (Fin n) (Fin n) F).det
  let a : Fin n → F := fun i ↦ if (i : ℕ) = 0 then (-1 : F) ^ (n + 1) * α else 1
  have hprod_a : ∏ i : Fin n, a i = (-1 : F) ^ (n + 1) * α := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Fin.prod_univ_succ]
    have htail : ∏ i : Fin m, a i.succ = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ ?_
      simp [a]
    simp [a]
  have hterm_a : (-1 : F) ^ (n + 1) * (∏ i : Fin n, a i) = α := by
    rw [hprod_a, ← mul_assoc, ← pow_two, show ((-1 : F) ^ (n + 1)) ^ 2 = 1 by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow], one_mul]
  let y : Fin n → F :=
    if r = n then fun i ↦ if (i : ℕ) = 0 then -1 else 0 else fun _ ↦ 0
  let x : Fin n → F := fun i ↦ (if (i : ℕ) < r then (1 : F) else 0) + y i
  let A' : Matrix (Fin n) (Fin n) F := cyclicMatrix x a
  let B' : Matrix (Fin n) (Fin n) F := cyclicMatrix y a
  have hA'_det : A'.det = α := by
    rw [det_cyclicMatrix hn, hterm_a]
    have hprod_x : ∏ i : Fin n, x i = 0 := by
      by_cases hrn : r = n
      · refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) ?_
        simp [x, y, hrn]
      · refine Finset.prod_eq_zero (Finset.mem_univ ⟨n - 1, by omega⟩) ?_
        have hr_lt : r < n := lt_of_le_of_ne hr hrn
        simp [x, y, hrn, show ¬ (n - 1 < r) by omega]
    rw [hprod_x, zero_add]
  have hB'_det : B'.det = α := by
    rw [det_cyclicMatrix hn, hterm_a]
    have hprod_y : ∏ i : Fin n, y i = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨n - 1, by omega⟩) ?_
      by_cases hrn : r = n
      · simp [y, hrn, show n - 1 ≠ 0 by omega]
      · simp [y, hrn]
    rw [hprod_y, zero_add]
  let Pinv : Matrix (Fin n) (Fin n) F := ((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) :
    Matrix (Fin n) (Fin n) F)
  let Qinv : Matrix (Fin n) (Fin n) F := ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) :
    Matrix (Fin n) (Fin n) F)
  let A : Matrix (Fin n) (Fin n) F := Pinv * A' * Qinv
  let B : Matrix (Fin n) (Fin n) F := Pinv * B' * Qinv
  have hdet_inv : Pinv.det * Qinv.det * α = 1 := by
    have hP : Pinv * (P : Matrix (Fin n) (Fin n) F) = 1 := by
      rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.GeneralLinearGroup.coe_one]
    have hQ : (Q : Matrix (Fin n) (Fin n) F) * Qinv = 1 := by
      rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.GeneralLinearGroup.coe_one]
    have hdP : Pinv.det * (P : Matrix (Fin n) (Fin n) F).det = 1 := by
      rw [← Matrix.det_mul, hP, Matrix.det_one]
    have hdQ : (Q : Matrix (Fin n) (Fin n) F).det * Qinv.det = 1 := by
      rw [← Matrix.det_mul, hQ, Matrix.det_one]
    calc
      Pinv.det * Qinv.det * α
          = (Pinv.det * (P : Matrix (Fin n) (Fin n) F).det) *
              ((Q : Matrix (Fin n) (Fin n) F).det * Qinv.det) := by
            dsimp [α]; ring
      _ = 1 := by rw [hdP, hdQ, mul_one]
  refine ⟨A, B, ?_, ?_, ?_⟩
  · dsimp [A]
    rw [Matrix.det_mul, Matrix.det_mul, hA'_det]
    simpa [mul_assoc, mul_left_comm, mul_comm] using hdet_inv
  · dsimp [B]
    rw [Matrix.det_mul, Matrix.det_mul, hB'_det]
    simpa [mul_assoc, mul_left_comm, mul_comm] using hdet_inv
  · have hsub_diag : A' - B' = (P : Matrix (Fin n) (Fin n) F) * C *
        (Q : Matrix (Fin n) (Fin n) F) := by
      rw [hPCQ]
      change cyclicMatrix x a - cyclicMatrix y a = _
      rw [cyclicMatrix_sub]
      congr 1
      funext i
      simp [x]
    calc
      A - B = Pinv * (A' - B') * Qinv := by
        dsimp [A, B]
        rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = Pinv * ((P : Matrix (Fin n) (Fin n) F) * C * (Q : Matrix (Fin n) (Fin n) F)) * Qinv := by
        rw [hsub_diag]
      _ = (Pinv * (P : Matrix (Fin n) (Fin n) F)) * C *
          ((Q : Matrix (Fin n) (Fin n) F) * Qinv) := by
        simp only [Matrix.mul_assoc]
      _ = C := by
        have hP : Pinv * (P : Matrix (Fin n) (Fin n) F) = 1 := by
          rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
            Matrix.GeneralLinearGroup.coe_one]
        have hQ : (Q : Matrix (Fin n) (Fin n) F) * Qinv = 1 := by
          rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
            Matrix.GeneralLinearGroup.coe_one]
        rw [hP, hQ, Matrix.one_mul, Matrix.mul_one]

/-- For any field `F` and `2 ≤ n`, the matrix ring `Matrix (Fin n) (Fin n) F` has the `2`-sum
property with respect to `pmSL (Fin n) F`. -/
theorem matrix_hasNSumProperty_pmSL {n : ℕ} {F : Type*} [Field F] (hn : 2 ≤ n) :
    HasNSumProperty 2 (pmSL (Fin n) F) := by
  intro C
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_sub_det_eq_one hn C
  refine ⟨![A, -B], fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact Or.inl hA
    · exact neg_mem_pmSL (Or.inl hB)
  · simp [Fin.sum_univ_two, ← sub_eq_add_neg, hAB]

/-- For any field `F` and `2 ≤ n`, the matrix ring `Matrix (Fin n) (Fin n) F` has the `2`-sum
property with respect to its unit group. -/
theorem matrix_hasTwoSumProperty {n : ℕ} {F : Type*} [Field F] (hn : 2 ≤ n) :
    HasTwoSumProperty (Matrix (Fin n) (Fin n) F) :=
  (matrix_hasNSumProperty_pmSL hn).mono pmSL_subset_isUnit

/-- Over a finite field `F` with `2 ≤ n`, the sum of all matrices in `SLₙ(F)` is zero. -/
theorem sum_sl_eq_zero {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hn : 2 ≤ n) :
    ∑ u : Matrix.SpecialLinearGroup (Fin n) F, (u : Matrix (Fin n) (Fin n) F) = 0 := by
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_sub_det_eq_one hn (1 : Matrix (Fin n) (Fin n) F)
  let sA : Matrix.SpecialLinearGroup (Fin n) F := ⟨A, hA⟩
  let T : Matrix (Fin n) (Fin n) F :=
    ∑ u : Matrix.SpecialLinearGroup (Fin n) F, (u : Matrix (Fin n) (Fin n) F)
  have hAT : A * T = T := by
    calc
      A * T = ∑ u : Matrix.SpecialLinearGroup (Fin n) F, A * (u : Matrix (Fin n) (Fin n) F) := by
        rw [Matrix.mul_sum]
      _ = ∑ u : Matrix.SpecialLinearGroup (Fin n) F,
          ((sA * u : Matrix.SpecialLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) := rfl
      _ = T := by
        exact Fintype.sum_equiv (Equiv.mulLeft sA)
          (fun u ↦ ((sA * u : Matrix.SpecialLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F))
          (fun u ↦ (u : Matrix (Fin n) (Fin n) F))
          (fun _ ↦ rfl)
  have hBT : B * T = 0 := by
    calc
      B * T = (A - 1) * T := by rw [← hAB]; simp [sub_sub_cancel]
      _ = A * T - T := by rw [Matrix.sub_mul, Matrix.one_mul]
      _ = 0 := by rw [hAT, sub_self]
  have hunitB : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr (by rw [hB]; exact isUnit_one)
  let Binv : Matrix (Fin n) (Fin n) F := ((hunitB.unit⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ) :
    Matrix (Fin n) (Fin n) F)
  have hBinvB : Binv * B = 1 := by
    change ((hunitB.unit⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ) : Matrix (Fin n) (Fin n) F) *
      (hunitB.unit : Matrix (Fin n) (Fin n) F) = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  calc
    T = 1 * T := (Matrix.one_mul T).symm
    _ = (Binv * B) * T := by rw [hBinvB]
    _ = Binv * (B * T) := Matrix.mul_assoc _ _ _
    _ = Binv * 0 := by rw [hBT]
    _ = 0 := Matrix.mul_zero _

/-- Over a finite field `F` with `2 ≤ n`, the sum of all `n × n` matrices with determinant `1`
is zero. -/
theorem sum_filter_det_eq_one_eq_zero {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hn : 2 ≤ n) :
    ∑ A ∈ Finset.univ.filter (fun A : Matrix (Fin n) (Fin n) F ↦ A.det = 1), A = 0 := by
  let s := Finset.univ.filter (fun A : Matrix (Fin n) (Fin n) F ↦ A.det = 1)
  have hbij : ∑ u : Matrix.SpecialLinearGroup (Fin n) F, (u : Matrix (Fin n) (Fin n) F) =
      ∑ A ∈ s, A := by
    refine Finset.sum_bij (fun u _ ↦ (u : Matrix (Fin n) (Fin n) F)) ?_ ?_ ?_ ?_
    · intro u _
      simp [s, u.det_coe]
    · intro u _ v _ huv
      exact Subtype.ext huv
    · intro A hA
      have hdet : A.det = 1 := (Finset.mem_filter.mp hA).2
      exact ⟨⟨A, hdet⟩, Finset.mem_univ _, rfl⟩
    · intro _ _
      rfl
  rw [← hbij]
  exact sum_sl_eq_zero hn

end MatrixTwoSum

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Over `ZMod 2`, `1` is the unique nonzero element and `1 - 1 = 0` is not a unit, so
`ZMod 2` fails `HasTwoSumProperty` and has no exceptional unit. -/
theorem not_hasTwoSumProperty_zmod_two : ¬ HasTwoSumProperty (ZMod 2) := by
  intro h
  obtain ⟨u, v, hu, hv, huv⟩ := (hasTwoSumProperty_iff (ZMod 2)).mp h 1
  have hu1 : u = 1 := by
    have hne : u ≠ 0 := hu.ne_zero
    fin_cases u
    · exact absurd rfl hne
    · rfl
  have hv1 : v = 1 := by
    have hne : v ≠ 0 := hv.ne_zero
    fin_cases v
    · exact absurd rfl hne
    · rfl
  rw [hu1, hv1] at huv
  exact (by decide : (1 : ZMod 2) + 1 ≠ 1) huv

/-- Positive witness: `Matrix (Fin 2) (Fin 2) (ZMod 2)` has the `2`-sum property with respect to
`pmSL (Fin 2) (ZMod 2)` and with respect to units, even though `ZMod 2` itself does not. -/
theorem matrix_two_zmod_two_hasTwoSumProperty :
    HasNSumProperty 2 (pmSL (Fin 2) (ZMod 2)) ∧
      HasTwoSumProperty (Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  have _inst2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨matrix_hasNSumProperty_pmSL (le_refl 2), matrix_hasTwoSumProperty (le_refl 2)⟩

/-- Positive witness: `Matrix (Fin 3) (Fin 3) (ZMod 3)` satisfies `sum_sl_eq_zero` and
`HasTwoSumProperty`. -/
theorem matrix_three_zmod_three_witness :
    HasTwoSumProperty (Matrix (Fin 3) (Fin 3) (ZMod 3)) ∧
      ∑ u : Matrix.SpecialLinearGroup (Fin 3) (ZMod 3),
        (u : Matrix (Fin 3) (Fin 3) (ZMod 3)) = 0 := by
  have _inst3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ⟨matrix_hasTwoSumProperty (by omega), sum_sl_eq_zero (by omega)⟩

/-- Positive and negative exceptional-unit witness over `ZMod 5`: `2` is exceptional while `1`
is not. -/
theorem exists_isExceptionalUnit_and_not_zmod_five :
    (∃ u : ZMod 5, Ring.IsExceptionalUnit u) ∧ (∃ u : ZMod 5, ¬ Ring.IsExceptionalUnit u) :=
  Ring.exists_isExceptionalUnit_and_not_zmod_five

end Witnesses

end Papers.arxiv_2607_00404
