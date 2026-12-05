module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oksana Bezushchak, "Lie and Jordan
   Isomorphisms of Algebras of Triangular Matrices over Associative Rings", arXiv:2607.06418,
   https://arxiv.org/abs/2607.06418v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Algebra.Ring.Idempotent
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic

import Mathlib.Tactic.NoncommRing

/-!
# Algebras of Upper Triangular Matrices over Associative Rings (`arXiv:2607.06418`, §§1–2)

Formalizes the triangular matrix algebra $T(R) = \mathrm{Diag}(\Phi) \ltimes \mathfrak{A}(R)$
of $n \times n$ upper-triangular matrices over an associative unital $\Phi$-algebra $R$ with
diagonal entries in $\Phi$, its strictly upper-triangular ideal $\mathfrak{A}(R)$ and filtration
$\mathfrak{A}(R)^k$, and the central scalar ideal $\Phi \cdot I_R$ with quotient Lie algebra
$T(R)^{(-)} / (\Phi \cdot I_R)$.

## Main declarations

- `Papers.arxiv_2607_06418.upperTriangularAlg`: the $\Phi$-subalgebra $T(R)$ of
  `Matrix (Fin n) (Fin n) R`.
- `Papers.arxiv_2607_06418.diagUnit`, `Papers.arxiv_2607_06418.strictUnit`: matrix units
  $e_{ii}(c)$ ($c \in \Phi$) and $e_{ij}(a)$ ($i < j$, $a \in R$) in $T(R)$.
- `Papers.arxiv_2607_06418.strictUpperIdeal`, `Papers.arxiv_2607_06418.strictUpperPow`: the
  strictly upper-triangular ideal $\mathfrak{A}(R)$ and its filtration $\mathfrak{A}(R)^k$.
- `Papers.arxiv_2607_06418.scalarCenterIdeal`, `Papers.arxiv_2607_06418.LieQuotient`: the
  central Lie ideal $\Phi \cdot I_R$ and quotient Lie algebra $T(R)^{(-)} / (\Phi \cdot I_R)$.

## Source correspondence

Corresponds to `Lie_and_Jordan_triang_matrices.tex`
(`arXiv:2607.06418`), Section 1 (lines 48–162) and Section 2 (Examples 1–4, lines 165–254).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_06418

open Matrix TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

section TriangularAlgebra

variable (Φ : Type*) [CommRing Φ] (n : ℕ) (R : Type*) [Ring R] [Algebra Φ R]

/-- The associative $\Phi$-algebra $T(R)$ of $n \times n$ upper-triangular matrices over $R$
whose diagonal entries lie in $\Phi \cdot 1_R$. -/
def upperTriangularAlg : Subalgebra Φ (Matrix (Fin n) (Fin n) R) where
  carrier := {M | M.IsUpperTriangular ∧ ∀ i : Fin n, M i i ∈ Set.range (algebraMap Φ R)}
  mul_mem' {A B} hA hB := by
    refine ⟨hA.1.mul hB.1, fun i ↦ ?_⟩
    rw [Matrix.mul_apply_diag_of_isUpperTriangular hA.1 hB.1]
    rcases hA.2 i with ⟨a, ha⟩
    rcases hB.2 i with ⟨b, hb⟩
    exact ⟨a * b, by rw [map_mul, ha, hb]⟩
  one_mem' := by
    refine ⟨Matrix.blockTriangular_one, fun i ↦ ⟨1, by simp⟩⟩
  add_mem' {A B} hA hB := by
    refine ⟨hA.1.add hB.1, fun i ↦ ?_⟩
    rcases hA.2 i with ⟨a, ha⟩
    rcases hB.2 i with ⟨b, hb⟩
    exact ⟨a + b, by simp [ha, hb]⟩
  zero_mem' := ⟨Matrix.blockTriangular_zero, fun _ ↦ ⟨0, by simp⟩⟩
  algebraMap_mem' c := by
    refine ⟨Matrix.blockTriangular_diagonal _, fun i ↦ ?_⟩
    exact ⟨c, by simp [Algebra.algebraMap_eq_smul_one]⟩

variable {Φ n R}

/-- Characterization of membership in `upperTriangularAlg Φ n R`. -/
theorem mem_upperTriangularAlg_iff {M : Matrix (Fin n) (Fin n) R} :
    M ∈ upperTriangularAlg Φ n R ↔
      M.IsUpperTriangular ∧ ∀ i : Fin n, M i i ∈ Set.range (algebraMap Φ R) :=
  Iff.rfl

/-- Every element of `upperTriangularAlg Φ n R` is upper triangular. -/
theorem isUpperTriangular_of_mem (M : upperTriangularAlg Φ n R) :
    (M : Matrix (Fin n) (Fin n) R).IsUpperTriangular :=
  M.2.1

/-- Every diagonal entry of `M : upperTriangularAlg Φ n R` lies in the range of `algebraMap Φ R`. -/
theorem diag_mem_range (M : upperTriangularAlg Φ n R) (i : Fin n) :
    (M : Matrix (Fin n) (Fin n) R) i i ∈ Set.range (algebraMap Φ R) :=
  M.2.2 i

/-- Extract a scalar diagonal entry `diagScalar M i : Φ` of `M : upperTriangularAlg Φ n R`
whose image under `algebraMap Φ R` equals `M i i` (unique when `[FaithfulSMul Φ R]`). -/
noncomputable def diagScalar (M : upperTriangularAlg Φ n R) (i : Fin n) : Φ :=
  Classical.choose (diag_mem_range M i)

/-- The scalar diagonal entry maps to the `(i, i)` matrix entry. -/
@[simp]
theorem algebraMap_diagScalar (M : upperTriangularAlg Φ n R) (i : Fin n) :
    algebraMap Φ R (diagScalar M i) = (M : Matrix (Fin n) (Fin n) R) i i :=
  Classical.choose_spec (diag_mem_range M i)

/-- Characterization of `diagScalar M i`. -/
theorem diagScalar_eq_iff [FaithfulSMul Φ R] (M : upperTriangularAlg Φ n R) (i : Fin n) (c : Φ) :
    diagScalar M i = c ↔ (M : Matrix (Fin n) (Fin n) R) i i = algebraMap Φ R c := by
  constructor
  · rintro rfl; exact (algebraMap_diagScalar M i).symm
  · intro h; exact FaithfulSMul.algebraMap_injective Φ R ((algebraMap_diagScalar M i).trans h)

@[simp]
theorem diagScalar_zero [FaithfulSMul Φ R] (i : Fin n) :
    diagScalar (0 : upperTriangularAlg Φ n R) i = 0 := by
  rw [diagScalar_eq_iff]; simp

@[simp]
theorem diagScalar_one [FaithfulSMul Φ R] (i : Fin n) :
    diagScalar (1 : upperTriangularAlg Φ n R) i = 1 := by
  rw [diagScalar_eq_iff]; simp

@[simp]
theorem diagScalar_add [FaithfulSMul Φ R] (A B : upperTriangularAlg Φ n R) (i : Fin n) :
    diagScalar (A + B) i = diagScalar A i + diagScalar B i := by
  rw [diagScalar_eq_iff]; simp

@[simp]
theorem diagScalar_sub [FaithfulSMul Φ R] (A B : upperTriangularAlg Φ n R) (i : Fin n) :
    diagScalar (A - B) i = diagScalar A i - diagScalar B i := by
  rw [diagScalar_eq_iff]; simp

@[simp]
theorem diagScalar_neg [FaithfulSMul Φ R] (A : upperTriangularAlg Φ n R) (i : Fin n) :
    diagScalar (-A) i = -diagScalar A i := by
  rw [diagScalar_eq_iff]; simp

@[simp]
theorem diagScalar_mul [FaithfulSMul Φ R] (A B : upperTriangularAlg Φ n R) (i : Fin n) :
    diagScalar (A * B) i = diagScalar A i * diagScalar B i := by
  rw [diagScalar_eq_iff, Subalgebra.coe_mul,
    Matrix.mul_apply_diag_of_isUpperTriangular (isUpperTriangular_of_mem A)
      (isUpperTriangular_of_mem B), map_mul, algebraMap_diagScalar, algebraMap_diagScalar]

@[simp]
theorem diagScalar_smul [FaithfulSMul Φ R] (c : Φ) (A : upperTriangularAlg Φ n R) (i : Fin n) :
    diagScalar (c • A) i = c * diagScalar A i := by
  rw [diagScalar_eq_iff]
  change (c • (A : Matrix (Fin n) (Fin n) R)) i i = algebraMap Φ R (c * diagScalar A i)
  rw [Matrix.smul_apply, Algebra.smul_def, map_mul, algebraMap_diagScalar]

@[simp]
theorem diagScalar_algebraMap [FaithfulSMul Φ R] (c : Φ) (i : Fin n) :
    diagScalar (algebraMap Φ (upperTriangularAlg Φ n R) c) i = c := by
  rw [diagScalar_eq_iff]
  simp [Algebra.algebraMap_eq_smul_one]

/-- Two elements of `upperTriangularAlg Φ n R` are equal if their diagonal scalar entries and
strictly upper-triangular entries agree. -/
theorem ext_diag_strict {A B : upperTriangularAlg Φ n R}
    (hdiag : ∀ i : Fin n, diagScalar A i = diagScalar B i)
    (hstrict : ∀ i j : Fin n, i < j →
      (A : Matrix (Fin n) (Fin n) R) i j = (B : Matrix (Fin n) (Fin n) R) i j) :
    A = B := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hstrict i j hij
  · rw [← algebraMap_diagScalar A i, ← algebraMap_diagScalar B i, hdiag i]
  · rw [isUpperTriangular_of_mem A hji, isUpperTriangular_of_mem B hji]

/-- Diagonal matrix unit $e_{ii}(c)$ ($c \in \Phi$) in `upperTriangularAlg Φ n R`. -/
def diagUnit (i : Fin n) (c : Φ) : upperTriangularAlg Φ n R :=
  ⟨Matrix.single i i (algebraMap Φ R c), by
    refine ⟨Matrix.blockTriangular_single le_rfl _, fun k ↦ ?_⟩
    by_cases hk : k = i
    · subst hk; exact ⟨c, by simp⟩
    · exact ⟨0, by simp [Ne.symm hk]⟩⟩

/-- Strictly upper-triangular matrix unit $e_{ij}(a)$ ($i < j$, $a \in R$) in
`upperTriangularAlg Φ n R`. -/
def strictUnit (i j : Fin n) (hij : i < j) (a : R) : upperTriangularAlg Φ n R :=
  ⟨Matrix.single i j a, by
    refine ⟨Matrix.blockTriangular_single (le_of_lt hij) _, fun k ↦ ⟨0, ?_⟩⟩
    rw [Matrix.single_apply, ite_eq_right (fun h ↦ absurd (h.1.trans h.2.symm) hij.ne), map_zero]⟩

@[simp]
theorem coe_diagUnit (i : Fin n) (c : Φ) :
    (diagUnit (R := R) i c : Matrix (Fin n) (Fin n) R) = Matrix.single i i (algebraMap Φ R c) :=
  rfl

@[simp]
theorem coe_strictUnit (i j : Fin n) (hij : i < j) (a : R) :
    (strictUnit (Φ := Φ) i j hij a : Matrix (Fin n) (Fin n) R) = Matrix.single i j a :=
  rfl

@[simp]
theorem diagScalar_diagUnit [FaithfulSMul Φ R] (i k : Fin n) (c : Φ) :
    diagScalar (diagUnit (R := R) i c) k = if i = k then c else 0 := by
  rw [diagScalar_eq_iff, coe_diagUnit, Matrix.single_apply]
  by_cases hik : i = k <;> simp [hik]

@[simp]
theorem diagScalar_strictUnit [FaithfulSMul Φ R] (i j : Fin n) (hij : i < j) (a : R) (k : Fin n) :
    diagScalar (strictUnit (Φ := Φ) i j hij a) k = 0 := by
  rw [diagScalar_eq_iff, coe_strictUnit, Matrix.single_apply, map_zero, ite_eq_right_iff]
  rintro ⟨rfl, hjk⟩
  exact absurd hjk hij.ne'

@[simp]
theorem diagUnit_zero (i : Fin n) : diagUnit (R := R) i (0 : Φ) = 0 := by
  ext r s; simp

@[simp]
theorem diagUnit_add (i : Fin n) (c d : Φ) :
    diagUnit (R := R) i (c + d) = diagUnit i c + diagUnit i d := by
  ext r s
  simp only [coe_diagUnit, Subalgebra.coe_add, Matrix.add_apply, Matrix.single_apply, map_add]
  split_ifs <;> simp

@[simp]
theorem smul_diagUnit (c d : Φ) (i : Fin n) :
    c • diagUnit (R := R) i d = diagUnit i (c * d) := by
  ext r s
  change (c • (diagUnit (R := R) i d : Matrix (Fin n) (Fin n) R)) r s =
    (diagUnit (R := R) i (c * d) : Matrix (Fin n) (Fin n) R) r s
  simp only [coe_diagUnit, Matrix.smul_apply, Matrix.single_apply, Algebra.smul_def, map_mul]
  by_cases hr : i = r <;> by_cases hs : i = s <;> simp [hr, hs]

@[simp]
theorem strictUnit_zero (i j : Fin n) (hij : i < j) :
    strictUnit (Φ := Φ) i j hij (0 : R) = 0 := by
  ext r s; simp

@[simp]
theorem strictUnit_add (i j : Fin n) (hij : i < j) (a b : R) :
    strictUnit (Φ := Φ) i j hij (a + b) = strictUnit i j hij a + strictUnit i j hij b := by
  ext r s
  simp only [coe_strictUnit, Subalgebra.coe_add, Matrix.add_apply, Matrix.single_apply]
  split_ifs <;> simp

@[simp]
theorem smul_strictUnit (c : Φ) (i j : Fin n) (hij : i < j) (a : R) :
    c • strictUnit (Φ := Φ) i j hij a = strictUnit i j hij (c • a) := by
  ext r s
  simp only [Subalgebra.coe_smul, coe_strictUnit, Matrix.smul_apply, Matrix.single_apply]
  split_ifs <;> simp

private theorem sum_coe_apply {ι : Type*} (S : Finset ι) (f : ι → upperTriangularAlg Φ n R)
    (r s : Fin n) :
    ((∑ x ∈ S, f x : upperTriangularAlg Φ n R) : Matrix (Fin n) (Fin n) R) r s =
      ∑ x ∈ S, (f x : Matrix (Fin n) (Fin n) R) r s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Subalgebra.coe_add, Matrix.add_apply, ih]

/-- Sum of `diagUnit i 1` over all `i : Fin n` equals `1`. -/
theorem sum_diagUnit_one :
    (∑ i : Fin n, diagUnit (Φ := Φ) (R := R) i 1) = 1 := by
  ext r s
  rw [sum_coe_apply]
  by_cases hrs : r = s
  · subst hrs
    rw [Finset.sum_eq_single r]
    · simp
    · intro i _ hir
      simp [hir]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · have hzero :
        (∑ i : Fin n, (diagUnit (Φ := Φ) (R := R) i 1 : Matrix (Fin n) (Fin n) R) r s) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        simp only [coe_diagUnit, Matrix.single_apply, ite_eq_right_iff, and_imp]
        rintro rfl rfl
        exact absurd rfl hrs
    rw [hzero]
    simp [hrs]

private theorem single_mul_single_apply {α : Type*} [NonUnitalNonAssocSemiring α]
    (i j k l : Fin n) (a b : α) (r s : Fin n) :
    (Matrix.single i j a * Matrix.single k l b) r s =
      if i = r ∧ j = k ∧ l = s then a * b else 0 := by
  rw [Matrix.mul_apply]
  by_cases hir : i = r
  · subst hir
    rw [Finset.sum_eq_single j]
    · simp only [Matrix.single_apply, true_and]
      by_cases hjk : j = k
      · subst hjk
        by_cases hls : l = s <;> simp [hls]
      · have hkj : k ≠ j := Ne.symm hjk
        by_cases hls : l = s <;> simp [hjk, hkj, hls]
    · intro m _ hmj
      simp [Ne.symm hmj]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · have hzero : (∑ m : Fin n, Matrix.single i j a r m * Matrix.single k l b m s) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by simp [hir]
    rw [hzero, ite_eq_right]
    intro h
    exact absurd h.1 hir

private theorem single_mul_apply_aux {α : Type*} [NonUnitalNonAssocSemiring α]
    (i j : Fin n) (a : α) (M : Matrix (Fin n) (Fin n) α) (r s : Fin n) :
    (Matrix.single i j a * M) r s = if r = i then a * M j s else 0 := by
  rw [Matrix.mul_apply]
  by_cases hri : r = i
  · subst hri
    rw [Finset.sum_eq_single j]
    · simp
    · intro m _ hmj
      simp [Ne.symm hmj]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · have hzero : (∑ m : Fin n, Matrix.single i j a r m * M m s) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by simp [Ne.symm hri]
    rw [hzero, ite_eq_right]
    intro h
    exact absurd h hri

private theorem mul_single_apply_aux {α : Type*} [NonUnitalNonAssocSemiring α]
    (M : Matrix (Fin n) (Fin n) α) (i j : Fin n) (a : α) (r s : Fin n) :
    (M * Matrix.single i j a) r s = if s = j then M r i * a else 0 := by
  rw [Matrix.mul_apply]
  by_cases hsj : s = j
  · subst hsj
    rw [Finset.sum_eq_single i]
    · simp
    · intro m _ hmi
      simp [Ne.symm hmi]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · have hzero : (∑ m : Fin n, M r m * Matrix.single i j a m s) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by simp [Ne.symm hsj]
    rw [hzero, ite_eq_right]
    intro h
    exact absurd h hsj

/-- Product of two diagonal matrix units. -/
theorem diagUnit_mul_diagUnit (i j : Fin n) (c d : Φ) :
    diagUnit (R := R) i c * diagUnit j d = if i = j then diagUnit i (c * d) else 0 := by
  split_ifs with hij
  · subst hij
    ext r s
    simp only [Subalgebra.coe_mul, coe_diagUnit, single_mul_single_apply, Matrix.single_apply,
      map_mul]
    by_cases hr : i = r <;> by_cases hs : i = s <;> simp [hr, hs]
  · ext r s
    simp only [Subalgebra.coe_mul, coe_diagUnit, single_mul_single_apply, ZeroMemClass.coe_zero,
      Matrix.zero_apply]
    simp [hij]

/-- Product of a diagonal unit on the left with a strictly upper-triangular unit. -/
theorem diagUnit_mul_strictUnit (k i j : Fin n) (hij : i < j) (c : Φ) (a : R) :
    diagUnit (R := R) k c * strictUnit i j hij a =
      if k = i then strictUnit i j hij (c • a) else 0 := by
  split_ifs with hki
  · subst hki
    ext r s
    simp only [Subalgebra.coe_mul, coe_diagUnit, coe_strictUnit, single_mul_single_apply,
      Matrix.single_apply, Algebra.smul_def]
    by_cases hr : k = r <;> by_cases hs : j = s <;> simp [hr, hs]
  · ext r s
    simp only [Subalgebra.coe_mul, coe_diagUnit, coe_strictUnit, single_mul_single_apply,
      ZeroMemClass.coe_zero, Matrix.zero_apply]
    simp [hki]

/-- Product of a strictly upper-triangular unit with a diagonal unit on the right. -/
theorem strictUnit_mul_diagUnit (i j k : Fin n) (hij : i < j) (a : R) (c : Φ) :
    strictUnit (Φ := Φ) i j hij a * diagUnit k c =
      if j = k then strictUnit i j hij (c • a) else 0 := by
  split_ifs with hjk
  · subst hjk
    ext r s
    simp only [Subalgebra.coe_mul, coe_strictUnit, coe_diagUnit, single_mul_single_apply,
      Matrix.single_apply, Algebra.smul_def, Algebra.commutes]
    by_cases hr : i = r <;> by_cases hs : j = s <;> simp [hr, hs]
  · ext r s
    simp only [Subalgebra.coe_mul, coe_strictUnit, coe_diagUnit, single_mul_single_apply,
      ZeroMemClass.coe_zero, Matrix.zero_apply]
    simp [hjk]

/-- Product of two strictly upper-triangular units. -/
theorem strictUnit_mul_strictUnit (i j k l : Fin n) (hij : i < j) (hkl : k < l) (a b : R) :
    strictUnit (Φ := Φ) i j hij a * strictUnit k l hkl b =
      if h : j = k then strictUnit i l (hij.trans (h ▸ hkl)) (a * b) else 0 := by
  split_ifs with hjk
  · subst hjk
    ext r s
    simp only [Subalgebra.coe_mul, coe_strictUnit, single_mul_single_apply, Matrix.single_apply]
    by_cases hr : i = r <;> by_cases hs : l = s <;> simp [hr, hs]
  · ext r s
    simp only [Subalgebra.coe_mul, coe_strictUnit, single_mul_single_apply, ZeroMemClass.coe_zero,
      Matrix.zero_apply]
    simp [hjk]

/-- Lie bracket of a diagonal unit with a strictly upper-triangular unit. -/
theorem lie_diagUnit_strictUnit (k i j : Fin n) (hij : i < j) (c : Φ) (a : R) :
    ⁅(diagUnit k c : upperTriangularAlg Φ n R), strictUnit (Φ := Φ) i j hij a⁆ =
      (if k = i then strictUnit i j hij (c • a) else 0) -
        (if k = j then strictUnit i j hij (c • a) else 0) := by
  rw [Ring.lie_def, diagUnit_mul_strictUnit, strictUnit_mul_diagUnit]
  simp only [eq_comm]

/-- Lie bracket of two strictly upper-triangular units. -/
theorem lie_strictUnit_strictUnit (i j k l : Fin n) (hij : i < j) (hkl : k < l) (a b : R) :
    ⁅(strictUnit (Φ := Φ) i j hij a : upperTriangularAlg Φ n R),
        strictUnit (Φ := Φ) k l hkl b⁆ =
      (if h : j = k then strictUnit i l (hij.trans (h ▸ hkl)) (a * b) else 0) -
        (if h : l = i then strictUnit k j (hkl.trans (h ▸ hij)) (b * a) else 0) := by
  rw [Ring.lie_def, strictUnit_mul_strictUnit, strictUnit_mul_strictUnit]

/-- Entrywise formula for left multiplication by `diagUnit k c`. -/
@[simp]
theorem diagUnit_mul_apply (k : Fin n) (c : Φ) (M : upperTriangularAlg Φ n R) (r s : Fin n) :
    ((diagUnit k c * M : upperTriangularAlg Φ n R) : Matrix (Fin n) (Fin n) R) r s =
      if r = k then c • (M : Matrix (Fin n) (Fin n) R) k s else 0 := by
  rw [Subalgebra.coe_mul, coe_diagUnit, single_mul_apply_aux, Algebra.smul_def]

/-- Entrywise formula for right multiplication by `diagUnit k c`. -/
@[simp]
theorem mul_diagUnit_apply (M : upperTriangularAlg Φ n R) (k : Fin n) (c : Φ) (r s : Fin n) :
    ((M * diagUnit k c : upperTriangularAlg Φ n R) : Matrix (Fin n) (Fin n) R) r s =
      if s = k then c • (M : Matrix (Fin n) (Fin n) R) r k else 0 := by
  rw [Subalgebra.coe_mul, coe_diagUnit, mul_single_apply_aux, Algebra.smul_def, Algebra.commutes]

/-- Entrywise formula for left multiplication by `strictUnit i j hij a`. -/
@[simp]
theorem strictUnit_mul_apply (i j : Fin n) (hij : i < j) (a : R)
    (M : upperTriangularAlg Φ n R) (r s : Fin n) :
    ((strictUnit i j hij a * M : upperTriangularAlg Φ n R) : Matrix (Fin n) (Fin n) R) r s =
      if r = i then a * (M : Matrix (Fin n) (Fin n) R) j s else 0 := by
  rw [Subalgebra.coe_mul, coe_strictUnit, single_mul_apply_aux]

/-- Entrywise formula for right multiplication by `strictUnit i j hij a`. -/
@[simp]
theorem mul_strictUnit_apply (M : upperTriangularAlg Φ n R) (i j : Fin n) (hij : i < j) (a : R)
    (r s : Fin n) :
    ((M * strictUnit i j hij a : upperTriangularAlg Φ n R) : Matrix (Fin n) (Fin n) R) r s =
      if s = j then (M : Matrix (Fin n) (Fin n) R) r i * a else 0 := by
  rw [Subalgebra.coe_mul, coe_strictUnit, mul_single_apply_aux]

/-- Every element of `T(R)` decomposes into its diagonal part and strictly upper-triangular
part. -/
theorem eq_sum_diagUnit_add_strictUnit (M : upperTriangularAlg Φ n R) :
    M = (∑ i : Fin n, diagUnit i (diagScalar M i)) +
      ∑ p ∈ (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).attach,
        strictUnit p.1.1 p.1.2 (Finset.mem_filter.mp p.2).2
          ((M : Matrix (Fin n) (Fin n) R) p.1.1 p.1.2) := by
  ext r s
  rw [Subalgebra.coe_add, Matrix.add_apply, sum_coe_apply, sum_coe_apply]
  simp only [coe_diagUnit, coe_strictUnit, Matrix.single_apply]
  rcases lt_trichotomy r s with hrs | rfl | hsr
  · have hdiag : (∑ i : Fin n, if i = r ∧ i = s then algebraMap Φ R (diagScalar M i) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        split_ifs with h1
        · exact absurd (h1.1.symm.trans h1.2) hrs.ne
        · rfl
    rw [hdiag, zero_add,
      Finset.sum_eq_single ⟨(r, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrs⟩⟩]
    · simp
    · intro p _ hp
      have hp' : p.1 ≠ (r, s) := fun h ↦ hp (Subtype.ext h)
      simp only [ne_eq, Prod.ext_iff, not_and] at hp'
      split_ifs with h1
      · exact absurd h1.2 (hp' h1.1)
      · rfl
    · intro hmem
      exact absurd (Finset.mem_attach _ _) hmem
  · have hstrict :
        (∑ p ∈ (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).attach,
          if p.1.1 = r ∧ p.1.2 = r then (M : Matrix (Fin n) (Fin n) R) p.1.1 p.1.2 else 0) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by
        have hlt := (Finset.mem_filter.mp p.2).2
        split_ifs with h1
        · exact absurd (h1.1.trans h1.2.symm) hlt.ne
        · rfl
    rw [hstrict, add_zero, Finset.sum_eq_single r]
    · simp
    · intro i _ hir
      simp [hir]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · have hdiag : (∑ i : Fin n, if i = r ∧ i = s then algebraMap Φ R (diagScalar M i) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        split_ifs with h1
        · exact absurd (h1.1.symm.trans h1.2) hsr.ne'
        · rfl
    have hstrict :
        (∑ p ∈ (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).attach,
          if p.1.1 = r ∧ p.1.2 = s then (M : Matrix (Fin n) (Fin n) R) p.1.1 p.1.2 else 0) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by
        have hlt := (Finset.mem_filter.mp p.2).2
        split_ifs with h1
        · rw [h1.1, h1.2] at hlt
          exact absurd hlt (lt_asymm hsr)
        · rfl
    rw [hdiag, hstrict, add_zero, isUpperTriangular_of_mem M hsr]

/-! ### Strictly Upper-Triangular Ideal $\mathfrak{A}(R)$ and Filtration $\mathfrak{A}(R)^k$ -/

variable (Φ n R)

/-- The strictly upper-triangular ideal $\mathfrak{A}(R) \subset T(R)$, consisting of matrices
in $T(R)$ whose diagonal entries vanish. -/
def strictUpperIdeal : Submodule Φ (upperTriangularAlg Φ n R) where
  carrier := {M | ∀ i : Fin n, (M : Matrix (Fin n) (Fin n) R) i i = 0}
  zero_mem' _ := rfl
  add_mem' {A B} hA hB i := by simp [hA i, hB i]
  smul_mem' c {A} hA i := by simp [hA i]

/-- The $k$-th filtration submodule $\mathfrak{A}(R)^k \subseteq T(R)$ ($k \ge 1$), consisting
of matrices supported on entries $(i, j)$ with $i + k \le j$. -/
def strictUpperPow (k : ℕ) : Submodule Φ (upperTriangularAlg Φ n R) where
  carrier := {M | ∀ i j : Fin n, j.1 < i.1 + k → (M : Matrix (Fin n) (Fin n) R) i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {A B} hA hB i j hij := by simp [hA i j hij, hB i j hij]
  smul_mem' c {A} hA i j hij := by simp [hA i j hij]

variable {Φ n R}

@[simp]
theorem mem_strictUpperIdeal_iff {M : upperTriangularAlg Φ n R} :
    M ∈ strictUpperIdeal Φ n R ↔ ∀ i : Fin n, (M : Matrix (Fin n) (Fin n) R) i i = 0 :=
  Iff.rfl

@[simp]
theorem mem_strictUpperPow_iff {k : ℕ} {M : upperTriangularAlg Φ n R} :
    M ∈ strictUpperPow Φ n R k ↔
      ∀ i j : Fin n, j.1 < i.1 + k → (M : Matrix (Fin n) (Fin n) R) i j = 0 :=
  Iff.rfl

/-- `strictUpperPow 1` coincides with `strictUpperIdeal`. -/
theorem strictUpperPow_one : strictUpperPow Φ n R 1 = strictUpperIdeal Φ n R := by
  ext M
  simp only [mem_strictUpperPow_iff, mem_strictUpperIdeal_iff]
  constructor
  · intro h i
    exact h i i (by omega)
  · intro h i j hij
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hji | hji
    · exact isUpperTriangular_of_mem M hji
    · have : j = i := Fin.ext hji
      subst this
      exact h j

/-- `strictUpperIdeal` is closed under left multiplication by `T(R)`. -/
theorem mul_mem_strictUpperIdeal_left (A : upperTriangularAlg Φ n R) {B : upperTriangularAlg Φ n R}
    (hB : B ∈ strictUpperIdeal Φ n R) : A * B ∈ strictUpperIdeal Φ n R := by
  intro i
  rw [Subalgebra.coe_mul,
    Matrix.mul_apply_diag_of_isUpperTriangular (isUpperTriangular_of_mem A)
      (isUpperTriangular_of_mem B), hB i, mul_zero]

/-- `strictUpperIdeal` is closed under right multiplication by `T(R)`. -/
theorem mul_mem_strictUpperIdeal_right {A : upperTriangularAlg Φ n R}
    (hA : A ∈ strictUpperIdeal Φ n R) (B : upperTriangularAlg Φ n R) :
    A * B ∈ strictUpperIdeal Φ n R := by
  intro i
  rw [Subalgebra.coe_mul,
    Matrix.mul_apply_diag_of_isUpperTriangular (isUpperTriangular_of_mem A)
      (isUpperTriangular_of_mem B), hA i, zero_mul]

/-- The Lie bracket of any two elements of `T(R)` lies in `strictUpperIdeal Φ n R`. -/
theorem lie_mem_strictUpperIdeal (A B : upperTriangularAlg Φ n R) :
    ⁅A, B⁆ ∈ strictUpperIdeal Φ n R := by
  intro i
  rw [Ring.lie_def, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_mul,
    Matrix.sub_apply,
    Matrix.mul_apply_diag_of_isUpperTriangular (isUpperTriangular_of_mem A)
      (isUpperTriangular_of_mem B),
    Matrix.mul_apply_diag_of_isUpperTriangular (isUpperTriangular_of_mem B)
      (isUpperTriangular_of_mem A)]
  rcases diag_mem_range A i with ⟨a, ha⟩
  rcases diag_mem_range B i with ⟨b, hb⟩
  rw [← ha, ← hb, ← map_mul, ← map_mul, mul_comm]
  exact sub_self _

/-- Every matrix unit `strictUnit i j hij a` belongs to `strictUpperPow Φ n R k` whenever
`i.1 + k ≤ j.1`. -/
theorem strictUnit_mem_strictUpperPow {k : ℕ} (i j : Fin n) (hij : i < j)
    (hk : i.1 + k ≤ j.1) (a : R) :
    strictUnit (Φ := Φ) i j hij a ∈ strictUpperPow Φ n R k := by
  intro r s hrs
  rw [coe_strictUnit, Matrix.single_apply]
  split_ifs with h1
  · rcases h1 with ⟨rfl, rfl⟩
    omega
  · rfl

/-- Product of an element of `strictUpperPow k` and an element of `strictUpperPow m` lies in
`strictUpperPow (k + m)`. -/
theorem mul_mem_strictUpperPow {k m : ℕ} {A B : upperTriangularAlg Φ n R}
    (hA : A ∈ strictUpperPow Φ n R k) (hB : B ∈ strictUpperPow Φ n R m) :
    A * B ∈ strictUpperPow Φ n R (k + m) := by
  intro i j hij
  rw [Subalgebra.coe_mul, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hil : l.1 < i.1 + k
  · rw [hA i l hil, zero_mul]
  · rw [hB l j (by omega), mul_zero]

/-- `strictUpperPow k` is closed under left multiplication by `T(R)`. -/
theorem mul_mem_strictUpperPow_left {k : ℕ} (A : upperTriangularAlg Φ n R)
    {B : upperTriangularAlg Φ n R} (hB : B ∈ strictUpperPow Φ n R k) :
    A * B ∈ strictUpperPow Φ n R k := by
  intro i j hij
  rw [Subalgebra.coe_mul, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hli : l.1 < i.1
  · rw [isUpperTriangular_of_mem A (Fin.lt_def.mpr hli), zero_mul]
  · rw [hB l j (by omega), mul_zero]

/-- `strictUpperPow k` is closed under right multiplication by `T(R)`. -/
theorem mul_mem_strictUpperPow_right {k : ℕ} {A : upperTriangularAlg Φ n R}
    (hA : A ∈ strictUpperPow Φ n R k) (B : upperTriangularAlg Φ n R) :
    A * B ∈ strictUpperPow Φ n R k := by
  intro i j hij
  rw [Subalgebra.coe_mul, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hjl : j.1 < l.1
  · rw [isUpperTriangular_of_mem B (Fin.lt_def.mpr hjl), mul_zero]
  · rw [hA i l (by omega), zero_mul]

/-- `strictUpperPow k` is a two-sided Lie ideal of `T(R)`. -/
theorem lie_mem_strictUpperPow_left {k : ℕ} (A : upperTriangularAlg Φ n R)
    {B : upperTriangularAlg Φ n R} (hB : B ∈ strictUpperPow Φ n R k) :
    ⁅A, B⁆ ∈ strictUpperPow Φ n R k :=
  sub_mem (mul_mem_strictUpperPow_left A hB) (mul_mem_strictUpperPow_right hB A)

/-- For $k \ge n$, $\mathfrak{A}(R)^k = 0$. -/
theorem eq_zero_of_mem_strictUpperPow_of_le {k : ℕ} (hk : n ≤ k) {A : upperTriangularAlg Φ n R}
    (hA : A ∈ strictUpperPow Φ n R k) : A = 0 := by
  ext i j
  exact hA i j (by omega)

/-! ### Central Scalar Ideal $\Phi \cdot I_R$ and Quotient Lie Algebra
$T(R)^{(-)} / (\Phi \cdot I_R)$ -/

variable (Φ n R)

/-- The central ideal $\Phi \cdot I_R \subset T(R)$, realized as a Lie ideal of $T(R)^{(-)}$. -/
def scalarCenterIdeal : LieIdeal Φ (upperTriangularAlg Φ n R) where
  carrier := Set.range (algebraMap Φ (upperTriangularAlg Φ n R))
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add _ a b⟩
  zero_mem' := ⟨0, map_zero _⟩
  smul_mem' c := by
    rintro _ ⟨a, rfl⟩
    exact ⟨c * a, by rw [map_mul, Algebra.smul_def]⟩
  lie_mem {x} := by
    rintro _ ⟨c, rfl⟩
    have hcomm : ⁅x, algebraMap Φ (upperTriangularAlg Φ n R) c⁆ = 0 := by
      rw [Ring.lie_def, Algebra.commutes, sub_self]
    rw [hcomm]
    exact ⟨0, map_zero _⟩

/-- The quotient Lie algebra $T(R)^{(-)} / (\Phi \cdot I_R)$. -/
abbrev LieQuotient := upperTriangularAlg Φ n R ⧸ scalarCenterIdeal Φ n R

variable {Φ n R}

@[simp]
theorem mem_scalarCenterIdeal_iff {M : upperTriangularAlg Φ n R} :
    M ∈ scalarCenterIdeal Φ n R ↔ ∃ c : Φ, algebraMap Φ (upperTriangularAlg Φ n R) c = M :=
  Iff.rfl

/-- Canonical quotient Lie algebra homomorphism $T(R)^{(-)} \to T(R)^{(-)} / (\Phi \cdot I_R)$. -/
def mkLie : upperTriangularAlg Φ n R →ₗ⁅Φ⁆ LieQuotient Φ n R where
  toLinearMap := (scalarCenterIdeal Φ n R).toSubmodule.mkQ
  map_lie' := rfl

@[simp]
theorem mkLie_apply (M : upperTriangularAlg Φ n R) :
    mkLie M = LieSubmodule.Quotient.mk M :=
  rfl

theorem mkLie_eq_zero_iff {M : upperTriangularAlg Φ n R} :
    mkLie M = 0 ↔ M ∈ scalarCenterIdeal Φ n R := by
  rw [mkLie_apply]
  exact LieSubmodule.Quotient.mk_eq_zero'

theorem mkLie_eq_iff {A B : upperTriangularAlg Φ n R} :
    mkLie A = mkLie B ↔ A - B ∈ scalarCenterIdeal Φ n R := by
  rw [← sub_eq_zero, ← map_sub, mkLie_eq_zero_iff]

/-- Strictly upper-triangular matrices intersect $\Phi \cdot I_R$ trivially. -/
theorem eq_zero_of_mem_strictUpperIdeal_of_mem_scalarCenter {M : upperTriangularAlg Φ n R}
    (hstrict : M ∈ strictUpperIdeal Φ n R) (hcenter : M ∈ scalarCenterIdeal Φ n R) :
    M = 0 := by
  rcases hcenter with ⟨c, rfl⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    simpa using hstrict i
  · simp [Algebra.algebraMap_eq_smul_one, hij]

/-- A strictly upper-triangular matrix `M` has `mkLie M = 0` iff `M = 0`. -/
theorem mkLie_eq_zero_iff_eq_zero_of_mem_strictUpper {M : upperTriangularAlg Φ n R}
    (hstrict : M ∈ strictUpperIdeal Φ n R) :
    mkLie M = 0 ↔ M = 0 := by
  rw [mkLie_eq_zero_iff]
  exact ⟨eq_zero_of_mem_strictUpperIdeal_of_mem_scalarCenter hstrict,
    by rintro rfl; exact zero_mem _⟩

end TriangularAlgebra

end Papers.arxiv_2607_06418
