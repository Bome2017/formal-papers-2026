module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amílcar Branquinho, Juan E. F. Díaz, Ana
   Foulquié-Moreno, Manuel Mañas, "Piñeiro mixed orthogonal polynomials and bidiagonal
   factorization", arXiv:2609.07678, https://arxiv.org/abs/2609.07678. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Semi-Infinite Gauss–Borel Factorization and Step-Line Mixed Orthogonal Polynomials

This module formalizes Subsections 3.1–3.3 (semi-infinite matrix algebra, Gauss–Borel LU
factorization, moment matrix, step-line mixed multiple orthogonal polynomials, and biorthogonality)
of Amílcar Branquinho, Juan E. F. Díaz, Ana Foulquié-Moreno, and Manuel Mañas, *"Piñeiro mixed
orthogonal polynomials and bidiagonal factorization"*, `arXiv:2609.07678`, under standard Lean
axioms. The shift/recurrence matrix, `(p, q)`-bandedness, Christoffel perturbations, and
bidiagonal / Darboux factorizations (Subsections 3.4–3.5 and Section 4) are formalized in
`Papers.arxiv_2609_07678.BidiagonalFactorization`.

## Main declarations

* `IsSemiRowFinite`, `IsSemiColFinite`, `IsSemiLowerTriangular`, `IsSemiLowerUnitriangular`,
  `IsSemiUpperTriangular`, `IsSemiNonsingUpper`, `IsPQBanded`, `IsUnitLowerBidiagonal`,
  `IsUnitSuperUpperBidiagonal`: support and triangularity predicates for semi-infinite matrices
  `Matrix ℕ ℕ R`.
* `semiMul`, `semiMul_assoc`, `semiLowerInv`, `semiUpperInv`, `semiAscProd`, `semiDescProd`:
  algebraic product, associativity, two-sided triangular inverses, and ordered finite products of
  semi-infinite matrices.
* `leadingSubmatrix`, `gaussBorel_exists_unique_iff_leadingSubmatrix_isUnit_det`: Gauss–Borel
  existence and uniqueness theorem characterizing factorizations `M = L⁻¹ U⁻¹` by nonsingularity of
  all leading principal submatrices.
* `monomialBlockMatrix`, `momentMatrix`, `stepPolyB`, `stepPolyA`, `stepMultiIndex`: monomial block
  matrices `X_{[r]}(x)`, moment matrices `𝓜(μ)` of `(q × p)` matrices of Borel measures on `Δ`,
  step-line polynomial matrices `B(x) = mathscrL X_{[q]}(x)` and `A(x) = X_{[p]}^⊤(x) mathscrU`,
  biorthogonality, and step-line mixed multiple orthogonality relations.

## Source correspondence

* Subsections 3.1–3.2 (lines 955–998): `monomialBlockMatrix`, `momentMatrix`, `leadingSubmatrix`,
  `gaussBorel_exists_unique_iff_leadingSubmatrix_isUnit_det`.
* Subsection 3.3 (lines 999–1093, `\label{eq:stepA-ni}`, `\label{eq:n_idos}`): `stepPolyB`,
  `stepPolyA`, `stepMultiIndex`, `stepPoly_biorthogonal`, `stepPolyA_mixed_orthogonality`,
  `stepPolyB_mixed_orthogonality`, `stepMultiIndex_eq_ceil`, `sum_stepMultiIndex`.

-/

@[expose] public section

open scoped Matrix Polynomial
open MeasureTheory

namespace Papers.arxiv_2609_07678

/-! ### 1. Semi-infinite matrix algebra and triangular inverses -/

section SemiInfiniteAlgebra

variable {R : Type*}

/-- A semi-infinite matrix `A : Matrix ℕ ℕ R` is row-finite if each row has finitely many nonzero
entries. -/
def IsSemiRowFinite [Zero R] (A : Matrix ℕ ℕ R) : Prop :=
  ∀ i : ℕ, {k : ℕ | A i k ≠ 0}.Finite

theorem isSemiRowFinite_def [Zero R] (A : Matrix ℕ ℕ R) :
    IsSemiRowFinite A = ∀ i : ℕ, {k : ℕ | A i k ≠ 0}.Finite := rfl

@[simp, grind =]
theorem isSemiRowFinite_iff [Zero R] {A : Matrix ℕ ℕ R} :
    IsSemiRowFinite A ↔ ∀ i : ℕ, {k : ℕ | A i k ≠ 0}.Finite := Iff.rfl

/-- A semi-infinite matrix `A : Matrix ℕ ℕ R` is column-finite if each column has finitely many
nonzero entries. -/
def IsSemiColFinite [Zero R] (A : Matrix ℕ ℕ R) : Prop :=
  ∀ j : ℕ, {k : ℕ | A k j ≠ 0}.Finite

theorem isSemiColFinite_def [Zero R] (A : Matrix ℕ ℕ R) :
    IsSemiColFinite A = ∀ j : ℕ, {k : ℕ | A k j ≠ 0}.Finite := rfl

@[simp, grind =]
theorem isSemiColFinite_iff [Zero R] {A : Matrix ℕ ℕ R} :
    IsSemiColFinite A ↔ ∀ j : ℕ, {k : ℕ | A k j ≠ 0}.Finite := Iff.rfl

/-- A semi-infinite matrix is lower triangular if entries strictly above the diagonal vanish. -/
def IsSemiLowerTriangular [Zero R] (A : Matrix ℕ ℕ R) : Prop :=
  ∀ i j : ℕ, i < j → A i j = 0

@[simp, grind =]
theorem isSemiLowerTriangular_iff [Zero R] {A : Matrix ℕ ℕ R} :
    IsSemiLowerTriangular A ↔ ∀ i j : ℕ, i < j → A i j = 0 := Iff.rfl

/-- A semi-infinite matrix is lower unitriangular if it is lower triangular with unit diagonal. -/
def IsSemiLowerUnitriangular [Zero R] [One R] (A : Matrix ℕ ℕ R) : Prop :=
  IsSemiLowerTriangular A ∧ ∀ i : ℕ, A i i = 1

@[simp, grind =]
theorem isSemiLowerUnitriangular_iff [Zero R] [One R] {A : Matrix ℕ ℕ R} :
    IsSemiLowerUnitriangular A ↔ IsSemiLowerTriangular A ∧ ∀ i : ℕ, A i i = 1 := Iff.rfl

/-- A semi-infinite matrix is upper triangular if entries strictly below the diagonal vanish. -/
def IsSemiUpperTriangular [Zero R] (A : Matrix ℕ ℕ R) : Prop :=
  ∀ i j : ℕ, j < i → A i j = 0

@[simp, grind =]
theorem isSemiUpperTriangular_iff [Zero R] {A : Matrix ℕ ℕ R} :
    IsSemiUpperTriangular A ↔ ∀ i j : ℕ, j < i → A i j = 0 := Iff.rfl

/-- A semi-infinite matrix is nonsingular upper triangular if it is upper triangular and every
diagonal entry is a unit. -/
def IsSemiNonsingUpper [Semiring R] (A : Matrix ℕ ℕ R) : Prop :=
  IsSemiUpperTriangular A ∧ ∀ i : ℕ, IsUnit (A i i)

@[simp, grind =]
theorem isSemiNonsingUpper_iff [Semiring R] {A : Matrix ℕ ℕ R} :
    IsSemiNonsingUpper A ↔ IsSemiUpperTriangular A ∧ ∀ i : ℕ, IsUnit (A i i) := Iff.rfl

/-- A semi-infinite matrix is `(p, q)`-banded if it has at most `p` subdiagonals and `q`
superdiagonals. -/
def IsPQBanded [Zero R] (p q : ℕ) (T : Matrix ℕ ℕ R) : Prop :=
  ∀ i j : ℕ, j + p < i ∨ i + q < j → T i j = 0

@[simp, grind =]
theorem isPQBanded_iff [Zero R] {p q : ℕ} {T : Matrix ℕ ℕ R} :
    IsPQBanded p q T ↔ ∀ i j : ℕ, j + p < i ∨ i + q < j → T i j = 0 := Iff.rfl

/-- Lower bidiagonal matrix with unit main diagonal. -/
def IsUnitLowerBidiagonal [Zero R] [One R] (L : Matrix ℕ ℕ R) : Prop :=
  (∀ i : ℕ, L i i = 1) ∧ ∀ i j : ℕ, i ≠ j → i ≠ j + 1 → L i j = 0

@[simp, grind =]
theorem isUnitLowerBidiagonal_iff [Zero R] [One R] {L : Matrix ℕ ℕ R} :
    IsUnitLowerBidiagonal L ↔
      (∀ i : ℕ, L i i = 1) ∧ ∀ i j : ℕ, i ≠ j → i ≠ j + 1 → L i j = 0 := Iff.rfl

/-- Upper bidiagonal matrix with unit first superdiagonal. -/
def IsUnitSuperUpperBidiagonal [Zero R] [One R] (U : Matrix ℕ ℕ R) : Prop :=
  (∀ i : ℕ, U i (i + 1) = 1) ∧ ∀ i j : ℕ, j ≠ i → j ≠ i + 1 → U i j = 0

@[simp, grind =]
theorem isUnitSuperUpperBidiagonal_iff [Zero R] [One R] {U : Matrix ℕ ℕ R} :
    IsUnitSuperUpperBidiagonal U ↔
      (∀ i : ℕ, U i (i + 1) = 1) ∧ ∀ i j : ℕ, j ≠ i → j ≠ i + 1 → U i j = 0 := Iff.rfl

theorem IsSemiLowerTriangular.isSemiRowFinite [Zero R] {A : Matrix ℕ ℕ R}
    (hA : IsSemiLowerTriangular A) : IsSemiRowFinite A := fun i ↦
  (Finset.range (i + 1)).finite_toSet.subset fun k hk ↦ Finset.mem_coe.mpr <|
    Finset.mem_range.mpr <| by by_contra h; exact hk (hA i k (by omega))

theorem IsSemiLowerUnitriangular.isSemiRowFinite [Zero R] [One R] {A : Matrix ℕ ℕ R}
    (hA : IsSemiLowerUnitriangular A) : IsSemiRowFinite A := hA.1.isSemiRowFinite

theorem IsSemiUpperTriangular.isSemiColFinite [Zero R] {A : Matrix ℕ ℕ R}
    (hA : IsSemiUpperTriangular A) : IsSemiColFinite A := fun j ↦
  (Finset.range (j + 1)).finite_toSet.subset fun k hk ↦ Finset.mem_coe.mpr <|
    Finset.mem_range.mpr <| by by_contra h; exact hk (hA k j (by omega))

theorem IsSemiNonsingUpper.isSemiColFinite [Semiring R] {A : Matrix ℕ ℕ R}
    (hA : IsSemiNonsingUpper A) : IsSemiColFinite A := hA.1.isSemiColFinite

theorem IsPQBanded.isSemiRowFinite [Zero R] {p q : ℕ} {T : Matrix ℕ ℕ R}
    (hT : IsPQBanded p q T) : IsSemiRowFinite T := fun i ↦
  (Finset.range (i + q + 1)).finite_toSet.subset fun j hj ↦ Finset.mem_coe.mpr <|
    Finset.mem_range.mpr <| by by_contra h; exact hj (hT i j (Or.inr (by omega)))

theorem IsPQBanded.isSemiColFinite [Zero R] {p q : ℕ} {T : Matrix ℕ ℕ R}
    (hT : IsPQBanded p q T) : IsSemiColFinite T := fun j ↦
  (Finset.range (j + p + 1)).finite_toSet.subset fun i hi ↦ Finset.mem_coe.mpr <|
    Finset.mem_range.mpr <| by by_contra h; exact hi (hT i j (Or.inl (by omega)))

theorem IsUnitLowerBidiagonal.isSemiLowerUnitriangular [Zero R] [One R] {L : Matrix ℕ ℕ R}
    (hL : IsUnitLowerBidiagonal L) : IsSemiLowerUnitriangular L :=
  ⟨fun i j hij ↦ hL.2 i j (by omega) (by omega), hL.1⟩

theorem IsUnitSuperUpperBidiagonal.isSemiNonsingUpper [Semiring R] {U : Matrix ℕ ℕ R}
    (hU : IsUnitSuperUpperBidiagonal U) (hd : ∀ i : ℕ, IsUnit (U i i)) :
    IsSemiNonsingUpper U :=
  ⟨fun i j hij ↦ hU.2 i j (by omega) (by omega), hd⟩

/-- Entrywise semi-infinite matrix product `(A * B)_{i, j} = ∑ᶠ k, A_{i, k} B_{k, j}`. -/
noncomputable def semiMul [Semiring R] (A B : Matrix ℕ ℕ R) : Matrix ℕ ℕ R :=
  fun i j ↦ ∑ᶠ k : ℕ, A i k * B k j

theorem semiMul_def [Semiring R] (A B : Matrix ℕ ℕ R) :
    semiMul A B = fun i j ↦ ∑ᶠ k : ℕ, A i k * B k j := rfl

@[simp, grind =]
theorem semiMul_apply [Semiring R] (A B : Matrix ℕ ℕ R) (i j : ℕ) :
    semiMul A B i j = ∑ᶠ k : ℕ, A i k * B k j := rfl

theorem semiMul_apply_eq_sum_finset_left [Semiring R] {A B : Matrix ℕ ℕ R} (i j : ℕ)
    {s : Finset ℕ} (hs : ∀ k : ℕ, A i k ≠ 0 → k ∈ s) :
    semiMul A B i j = ∑ k ∈ s, A i k * B k j := by
  rw [semiMul_apply, finsum_eq_sum_of_support_subset]
  exact fun k hk ↦ hs k fun h0 ↦ hk (by simp [h0])

theorem semiMul_apply_eq_sum_finset_right [Semiring R] {A B : Matrix ℕ ℕ R} (i j : ℕ)
    {s : Finset ℕ} (hs : ∀ k : ℕ, B k j ≠ 0 → k ∈ s) :
    semiMul A B i j = ∑ k ∈ s, A i k * B k j := by
  rw [semiMul_apply, finsum_eq_sum_of_support_subset]
  exact fun k hk ↦ hs k fun h0 ↦ hk (by simp [h0])

theorem semiMul_apply_of_isSemiLowerTriangular_left [Semiring R] {A B : Matrix ℕ ℕ R}
    (hA : IsSemiLowerTriangular A) (i j : ℕ) :
    semiMul A B i j = ∑ k ∈ Finset.range (i + 1), A i k * B k j :=
  semiMul_apply_eq_sum_finset_left i j fun k hk ↦ Finset.mem_range.mpr <| by
    by_contra h; exact hk (hA i k (by omega))

theorem semiMul_apply_of_isSemiUpperTriangular_right [Semiring R] {A B : Matrix ℕ ℕ R}
    (hB : IsSemiUpperTriangular B) (i j : ℕ) :
    semiMul A B i j = ∑ k ∈ Finset.range (j + 1), A i k * B k j :=
  semiMul_apply_eq_sum_finset_right i j fun k hk ↦ Finset.mem_range.mpr <| by
    by_contra h; exact hk (hB k j (by omega))

@[simp]
theorem semiMul_one [Semiring R] (A : Matrix ℕ ℕ R) : semiMul A 1 = A := by
  ext i j
  rw [semiMul_apply_eq_sum_finset_right i j (s := {j})]
  · simp
  · intro k hk; rw [Finset.mem_singleton]; by_contra h; exact hk (Matrix.one_apply_ne h)

@[simp]
theorem one_semiMul [Semiring R] (A : Matrix ℕ ℕ R) : semiMul 1 A = A := by
  ext i j
  rw [semiMul_apply_eq_sum_finset_left i j (s := {i})]
  · simp
  · intro k hk; rw [Finset.mem_singleton]; by_contra h; exact hk (Matrix.one_apply_ne (Ne.symm h))

@[simp]
theorem semiMul_zero [Semiring R] (A : Matrix ℕ ℕ R) : semiMul A 0 = 0 := by
  ext i j; simp [semiMul]

@[simp]
theorem zero_semiMul [Semiring R] (A : Matrix ℕ ℕ R) : semiMul 0 A = 0 := by
  ext i j; simp [semiMul]

theorem isSemiLowerUnitriangular_one [Semiring R] :
    IsSemiLowerUnitriangular (1 : Matrix ℕ ℕ R) :=
  ⟨fun i j hij ↦ Matrix.one_apply_ne (by omega), fun _ ↦ Matrix.one_apply_eq _⟩

theorem isSemiNonsingUpper_one [Semiring R] :
    IsSemiNonsingUpper (1 : Matrix ℕ ℕ R) :=
  ⟨fun i j hij ↦ Matrix.one_apply_ne (by omega), fun _ ↦ by simp⟩

theorem IsSemiRowFinite.semiMul [Semiring R] {A B : Matrix ℕ ℕ R}
    (hA : IsSemiRowFinite A) (hB : IsSemiRowFinite B) : IsSemiRowFinite (semiMul A B) := by
  classical
  intro i
  let S := (hA i).toFinset
  refine (S.biUnion fun k ↦ (hB k).toFinset).finite_toSet.subset fun j hj ↦ ?_
  rw [Finset.mem_coe]
  by_contra hjU
  apply hj
  rw [semiMul_apply_eq_sum_finset_left i j (fun k hk ↦ (hA i).mem_toFinset.mpr hk)]
  refine Finset.sum_eq_zero fun k hkS ↦ ?_
  have h0 : B k j = 0 := by
    by_contra hne; exact hjU (Finset.mem_biUnion.mpr ⟨k, hkS, (hB k).mem_toFinset.mpr hne⟩)
  simp [h0]

theorem IsSemiColFinite.semiMul [Semiring R] {A B : Matrix ℕ ℕ R}
    (hA : IsSemiColFinite A) (hB : IsSemiColFinite B) : IsSemiColFinite (semiMul A B) := by
  classical
  intro j
  let S := (hB j).toFinset
  refine (S.biUnion fun k ↦ (hA k).toFinset).finite_toSet.subset fun i hi ↦ ?_
  rw [Finset.mem_coe]
  by_contra hiU
  apply hi
  rw [semiMul_apply_eq_sum_finset_right i j (fun k hk ↦ (hB j).mem_toFinset.mpr hk)]
  refine Finset.sum_eq_zero fun k hkS ↦ ?_
  have h0 : A i k = 0 := by
    by_contra hne; exact hiU (Finset.mem_biUnion.mpr ⟨k, hkS, (hA k).mem_toFinset.mpr hne⟩)
  simp [h0]

theorem IsSemiLowerTriangular.semiMul [Semiring R] {A B : Matrix ℕ ℕ R}
    (hA : IsSemiLowerTriangular A) (hB : IsSemiLowerTriangular B) :
    IsSemiLowerTriangular (semiMul A B) := by
  intro i j hij
  rw [semiMul_apply_of_isSemiLowerTriangular_left hA]
  exact Finset.sum_eq_zero fun k hk ↦ by rw [hB k j (by simp at hk; omega), mul_zero]

theorem IsSemiLowerUnitriangular.semiMul [Semiring R] {A B : Matrix ℕ ℕ R}
    (hA : IsSemiLowerUnitriangular A) (hB : IsSemiLowerUnitriangular B) :
    IsSemiLowerUnitriangular (semiMul A B) := by
  refine ⟨hA.1.semiMul hB.1, fun i ↦ ?_⟩
  rw [semiMul_apply_of_isSemiLowerTriangular_left hA.1, Finset.sum_range_succ,
    Finset.sum_eq_zero (fun k hk ↦ by rw [hB.1 k i (by simp at hk; omega), mul_zero]),
    zero_add, hA.2 i, hB.2 i, one_mul]

theorem IsSemiUpperTriangular.semiMul [Semiring R] {A B : Matrix ℕ ℕ R}
    (hA : IsSemiUpperTriangular A) (hB : IsSemiUpperTriangular B) :
    IsSemiUpperTriangular (semiMul A B) := by
  intro i j hij
  rw [semiMul_apply_of_isSemiUpperTriangular_right hB]
  exact Finset.sum_eq_zero fun k hk ↦ by rw [hA i k (by simp at hk; omega), zero_mul]

theorem IsSemiNonsingUpper.semiMul [CommRing R] {A B : Matrix ℕ ℕ R}
    (hA : IsSemiNonsingUpper A) (hB : IsSemiNonsingUpper B) :
    IsSemiNonsingUpper (semiMul A B) := by
  refine ⟨hA.1.semiMul hB.1, fun i ↦ ?_⟩
  rw [semiMul_apply_of_isSemiUpperTriangular_right hB.1, Finset.sum_range_succ,
    Finset.sum_eq_zero (fun k hk ↦ by rw [hA.1 i k (by simp at hk; omega), zero_mul]), zero_add]
  exact (hA.2 i).mul (hB.2 i)

theorem IsPQBanded.semiMul [Semiring R] {p₁ q₁ p₂ q₂ : ℕ} {A B : Matrix ℕ ℕ R}
    (hA : IsPQBanded p₁ q₁ A) (hB : IsPQBanded p₂ q₂ B) :
    IsPQBanded (p₁ + p₂) (q₁ + q₂) (semiMul A B) := by
  classical
  intro i j hij
  rw [semiMul_apply_eq_sum_finset_left i j (fun k hk ↦ (hA.isSemiRowFinite i).mem_toFinset.mpr hk)]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases hij with hij | hij
  · by_cases hik : k + p₁ < i
    · rw [hA i k (Or.inl hik), zero_mul]
    · rw [hB k j (Or.inl (by omega)), mul_zero]
  · by_cases hik : i + q₁ < k
    · rw [hA i k (Or.inr hik), zero_mul]
    · rw [hB k j (Or.inr (by omega)), mul_zero]

theorem semiMul_transpose [CommSemiring R] (A B : Matrix ℕ ℕ R) :
    (semiMul A B)ᵀ = semiMul Bᵀ Aᵀ := by
  ext i j; simp only [Matrix.transpose_apply, semiMul_apply, mul_comm]

/-- Fundamental associativity of semi-infinite matrix multiplication whenever `(A, C)` is
row/column finite (for arbitrary `B`), `(A, B)` are row-finite, or `(B, C)` are column-finite. -/
theorem semiMul_assoc [Semiring R] (A B C : Matrix ℕ ℕ R)
    (h : (IsSemiRowFinite A ∧ IsSemiColFinite C) ∨
      (IsSemiRowFinite A ∧ IsSemiRowFinite B) ∨
      (IsSemiColFinite B ∧ IsSemiColFinite C)) :
    semiMul (semiMul A B) C = semiMul A (semiMul B C) := by
  classical
  ext i l
  have hST : ∃ (S T : Finset ℕ),
      (semiMul (semiMul A B) C i l = ∑ j ∈ T, (∑ k ∈ S, A i k * B k j) * C j l) ∧
      (semiMul A (semiMul B C) i l = ∑ k ∈ S, A i k * (∑ j ∈ T, B k j * C j l)) := by
    rcases h with ⟨hA, hC⟩ | ⟨hA, hB⟩ | ⟨hB, hC⟩
    · refine ⟨(hA i).toFinset, (hC l).toFinset, ?_, ?_⟩
      · rw [semiMul_apply_eq_sum_finset_right i l (fun j hj ↦ (hC l).mem_toFinset.mpr hj)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [semiMul_apply_eq_sum_finset_left i j (fun k hk ↦ (hA i).mem_toFinset.mpr hk)]
      · rw [semiMul_apply_eq_sum_finset_left i l (fun k hk ↦ (hA i).mem_toFinset.mpr hk)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [semiMul_apply_eq_sum_finset_right k l (fun j hj ↦ (hC l).mem_toFinset.mpr hj)]
    · let S := (hA i).toFinset
      let T := S.biUnion fun k ↦ (hB k).toFinset
      have hABT : ∀ j, semiMul A B i j ≠ 0 → j ∈ T := by
        intro j hj; by_contra hjT; apply hj
        rw [semiMul_apply_eq_sum_finset_left i j (fun k hk ↦ (hA i).mem_toFinset.mpr hk)]
        refine Finset.sum_eq_zero fun k hkS ↦ ?_
        have h0 : B k j = 0 := by
          by_contra hne; exact hjT (Finset.mem_biUnion.mpr ⟨k, hkS, (hB k).mem_toFinset.mpr hne⟩)
        simp [h0]
      refine ⟨S, T, ?_, ?_⟩
      · rw [semiMul_apply_eq_sum_finset_left i l hABT]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [semiMul_apply_eq_sum_finset_left i j (fun k hk ↦ (hA i).mem_toFinset.mpr hk)]
      · rw [semiMul_apply_eq_sum_finset_left i l (fun k hk ↦ (hA i).mem_toFinset.mpr hk)]
        refine Finset.sum_congr rfl fun k hkS ↦ ?_
        rw [semiMul_apply_eq_sum_finset_left k l (s := T)]
        intro j hj
        exact Finset.mem_biUnion.mpr ⟨k, hkS, (hB k).mem_toFinset.mpr hj⟩
    · let T := (hC l).toFinset
      let S := T.biUnion fun j ↦ (hB j).toFinset
      have hBCS : ∀ k, semiMul B C k l ≠ 0 → k ∈ S := by
        intro k hk; by_contra hkS; apply hk
        rw [semiMul_apply_eq_sum_finset_right k l (fun j hj ↦ (hC l).mem_toFinset.mpr hj)]
        refine Finset.sum_eq_zero fun j hjT ↦ ?_
        have h0 : B k j = 0 := by
          by_contra hne; exact hkS (Finset.mem_biUnion.mpr ⟨j, hjT, (hB j).mem_toFinset.mpr hne⟩)
        simp [h0]
      refine ⟨S, T, ?_, ?_⟩
      · rw [semiMul_apply_eq_sum_finset_right i l (fun j hj ↦ (hC l).mem_toFinset.mpr hj)]
        refine Finset.sum_congr rfl fun j hjT ↦ ?_
        rw [semiMul_apply_eq_sum_finset_right i j (s := S)]
        intro k hk
        exact Finset.mem_biUnion.mpr ⟨j, hjT, (hB j).mem_toFinset.mpr hk⟩
      · rw [semiMul_apply_eq_sum_finset_right i l hBCS]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [semiMul_apply_eq_sum_finset_right k l (fun j hj ↦ (hC l).mem_toFinset.mpr hj)]
  rcases hST with ⟨S, T, h1, h2⟩
  rw [h1, h2]
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem semiMul_assoc_of_row_col [Semiring R] {A C : Matrix ℕ ℕ R} (B : Matrix ℕ ℕ R)
    (hA : IsSemiRowFinite A) (hC : IsSemiColFinite C) :
    semiMul (semiMul A B) C = semiMul A (semiMul B C) :=
  semiMul_assoc A B C (Or.inl ⟨hA, hC⟩)

theorem semiMul_assoc_of_row [Semiring R] {A B : Matrix ℕ ℕ R} (C : Matrix ℕ ℕ R)
    (hA : IsSemiRowFinite A) (hB : IsSemiRowFinite B) :
    semiMul (semiMul A B) C = semiMul A (semiMul B C) :=
  semiMul_assoc A B C (Or.inr (Or.inl ⟨hA, hB⟩))

theorem semiMul_assoc_of_col [Semiring R] (A : Matrix ℕ ℕ R) {B C : Matrix ℕ ℕ R}
    (hB : IsSemiColFinite B) (hC : IsSemiColFinite C) :
    semiMul (semiMul A B) C = semiMul A (semiMul B C) :=
  semiMul_assoc A B C (Or.inr (Or.inr ⟨hB, hC⟩))

/-- Recursive forward substitution for `semiLowerInv`. -/
def semiLowerInvAux [Ring R] (L : Matrix ℕ ℕ R) : ℕ → ℕ → R
  | 0, j => if 0 = j then 1 else 0
  | i + 1, j =>
    if i + 1 < j then 0
    else if i + 1 = j then 1
    else -∑ t : Fin (i + 1), L (i + 1) t.1 * semiLowerInvAux L t.1 j

/-- Canonical two-sided semi-infinite inverse of a lower unitriangular matrix `L`. -/
def semiLowerInv [Ring R] (L : Matrix ℕ ℕ R) : Matrix ℕ ℕ R :=
  Matrix.of (semiLowerInvAux L)

theorem semiLowerInv_apply_gt [Ring R] (L : Matrix ℕ ℕ R) {i j : ℕ} (hij : i < j) :
    semiLowerInv L i j = 0 := by
  change semiLowerInvAux L i j = 0
  cases i with
  | zero => simp [semiLowerInvAux, show (0 : ℕ) ≠ j by omega]
  | succ n => simp [semiLowerInvAux, hij]

@[simp]
theorem semiLowerInv_apply_diag [Ring R] (L : Matrix ℕ ℕ R) (i : ℕ) :
    semiLowerInv L i i = 1 := by
  change semiLowerInvAux L i i = 1
  cases i with
  | zero => simp [semiLowerInvAux]
  | succ n => simp [semiLowerInvAux]

theorem semiLowerInv_apply_lt [Ring R] (L : Matrix ℕ ℕ R) {i j : ℕ} (hij : j < i) :
    semiLowerInv L i j = -∑ k ∈ Finset.range i, L i k * semiLowerInv L k j := by
  change semiLowerInvAux L i j = -∑ k ∈ Finset.range i, L i k * semiLowerInvAux L k j
  cases i with
  | zero => omega
  | succ n =>
    have hlt : ¬ n + 1 < j := by omega
    have hne : n + 1 ≠ j := by omega
    simp only [semiLowerInvAux, hlt, ↓reduceIte, hne]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun k ↦ L (n + 1) k * semiLowerInvAux L k j) (n + 1)

theorem semiLowerInv_isSemiLowerUnitriangular [Ring R] (L : Matrix ℕ ℕ R) :
    IsSemiLowerUnitriangular (semiLowerInv L) :=
  ⟨fun _ _ hij ↦ semiLowerInv_apply_gt L hij, semiLowerInv_apply_diag L⟩

@[simp]
theorem semiLowerInv_subdiag [Ring R] (L : Matrix ℕ ℕ R) (n : ℕ) :
    semiLowerInv L (n + 1) n = -L (n + 1) n := by
  rw [semiLowerInv_apply_lt L (Nat.lt_succ_self n), Finset.sum_range_succ,
    Finset.sum_eq_zero (fun k hk ↦ by rw [semiLowerInv_apply_gt L (Finset.mem_range.mp hk),
      mul_zero]), zero_add, semiLowerInv_apply_diag, mul_one]

theorem semiMul_semiLowerInv [Ring R] {L : Matrix ℕ ℕ R} (hL : IsSemiLowerUnitriangular L) :
    semiMul L (semiLowerInv L) = 1 := by
  ext i j
  rw [semiMul_apply_of_isSemiLowerTriangular_left hL.1]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [Matrix.one_apply_ne (by omega)]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [semiLowerInv_apply_gt L (by simp at hk; omega), mul_zero]
  · rw [Matrix.one_apply_eq, Finset.sum_range_succ,
      Finset.sum_eq_zero (fun k hk ↦ by rw [semiLowerInv_apply_gt L (Finset.mem_range.mp hk),
        mul_zero]), zero_add, hL.2 i, semiLowerInv_apply_diag, one_mul]
  · rw [Matrix.one_apply_ne (by omega), Finset.sum_range_succ, hL.2 i, one_mul,
      semiLowerInv_apply_lt L hij, add_neg_cancel]

theorem semiLowerInv_semiMul [Ring R] {L : Matrix ℕ ℕ R} (hL : IsSemiLowerUnitriangular L) :
    semiMul (semiLowerInv L) L = 1 := by
  let X := semiLowerInv L
  have hX := semiLowerInv_isSemiLowerUnitriangular L
  have hLY : L = semiLowerInv X := by
    calc
      L = semiMul L 1 := (semiMul_one L).symm
      _ = semiMul L (semiMul X (semiLowerInv X)) := by rw [semiMul_semiLowerInv hX]
      _ = semiMul (semiMul L X) (semiLowerInv X) :=
        (semiMul_assoc_of_row _ hL.isSemiRowFinite hX.isSemiRowFinite).symm
      _ = semiLowerInv X := by rw [semiMul_semiLowerInv hL, one_semiMul]
  simpa [X, ← hLY] using semiMul_semiLowerInv hX

theorem eq_semiLowerInv_of_semiMul_eq_one [Ring R] {L M : Matrix ℕ ℕ R}
    (hL : IsSemiLowerUnitriangular L) (hM : semiMul L M = 1) :
    M = semiLowerInv L := by
  calc
    M = semiMul 1 M := (one_semiMul M).symm
    _ = semiMul (semiMul (semiLowerInv L) L) M := by rw [semiLowerInv_semiMul hL]
    _ = semiMul (semiLowerInv L) (semiMul L M) :=
      semiMul_assoc_of_row M (semiLowerInv_isSemiLowerUnitriangular L).isSemiRowFinite
        hL.isSemiRowFinite
    _ = semiLowerInv L := by rw [hM, semiMul_one]

theorem semiLowerInv_involutive [Ring R] {L : Matrix ℕ ℕ R} (hL : IsSemiLowerUnitriangular L) :
    semiLowerInv (semiLowerInv L) = L :=
  (eq_semiLowerInv_of_semiMul_eq_one (semiLowerInv_isSemiLowerUnitriangular L)
    (semiLowerInv_semiMul hL)).symm

@[simp]
theorem semiLowerInv_one [Ring R] : semiLowerInv (1 : Matrix ℕ ℕ R) = 1 :=
  (eq_semiLowerInv_of_semiMul_eq_one isSemiLowerUnitriangular_one (semiMul_one 1)).symm

theorem semiLowerInv_semiMul_distrib [Ring R] {L₁ L₂ : Matrix ℕ ℕ R}
    (h₁ : IsSemiLowerUnitriangular L₁) (h₂ : IsSemiLowerUnitriangular L₂) :
    semiLowerInv (semiMul L₁ L₂) = semiMul (semiLowerInv L₂) (semiLowerInv L₁) := by
  symm
  apply eq_semiLowerInv_of_semiMul_eq_one (h₁.semiMul h₂)
  rw [semiMul_assoc_of_row _ h₁.isSemiRowFinite h₂.isSemiRowFinite,
    ← semiMul_assoc_of_row _ h₂.isSemiRowFinite
      (semiLowerInv_isSemiLowerUnitriangular L₂).isSemiRowFinite,
    semiMul_semiLowerInv h₂, one_semiMul, semiMul_semiLowerInv h₁]

/-- Recursive backward substitution across columns for `semiUpperInv`. -/
noncomputable def semiUpperInvAux [CommRing R] (U : Matrix ℕ ℕ R) (i : ℕ) : ℕ → R
  | 0 => if i = 0 then Ring.inverse (U 0 0) else 0
  | j + 1 =>
    if j + 1 < i then 0
    else if j + 1 = i then Ring.inverse (U (j + 1) (j + 1))
    else -(∑ t : Fin (j + 1), semiUpperInvAux U i t.1 * U t.1 (j + 1)) *
      Ring.inverse (U (j + 1) (j + 1))

/-- Canonical two-sided semi-infinite inverse of a nonsingular upper triangular matrix `U`. -/
noncomputable def semiUpperInv [CommRing R] (U : Matrix ℕ ℕ R) : Matrix ℕ ℕ R :=
  Matrix.of fun i j ↦ semiUpperInvAux U i j

theorem semiUpperInv_apply_lt [CommRing R] (U : Matrix ℕ ℕ R) {i j : ℕ} (hij : j < i) :
    semiUpperInv U i j = 0 := by
  change semiUpperInvAux U i j = 0
  cases j with
  | zero => simp [semiUpperInvAux, show i ≠ 0 by omega]
  | succ n => simp [semiUpperInvAux, hij]

@[simp]
theorem semiUpperInv_apply_diag [CommRing R] (U : Matrix ℕ ℕ R) (i : ℕ) :
    semiUpperInv U i i = Ring.inverse (U i i) := by
  change semiUpperInvAux U i i = Ring.inverse (U i i)
  cases i with
  | zero => simp [semiUpperInvAux]
  | succ n => simp [semiUpperInvAux]

theorem semiUpperInv_apply_gt [CommRing R] (U : Matrix ℕ ℕ R) {i j : ℕ} (hij : i < j) :
    semiUpperInv U i j =
      -(∑ k ∈ Finset.range j, semiUpperInv U i k * U k j) * Ring.inverse (U j j) := by
  change semiUpperInvAux U i j =
    -(∑ k ∈ Finset.range j, semiUpperInvAux U i k * U k j) * Ring.inverse (U j j)
  cases j with
  | zero => omega
  | succ n =>
    have hlt : ¬ n + 1 < i := by omega
    have hne : n + 1 ≠ i := by omega
    simp only [semiUpperInvAux, hlt, ↓reduceIte, hne]
    congr 2
    exact Fin.sum_univ_eq_sum_range (fun k ↦ semiUpperInvAux U i k * U k (n + 1)) (n + 1)

theorem semiUpperInv_isSemiNonsingUpper [CommRing R] {U : Matrix ℕ ℕ R}
    (hU : IsSemiNonsingUpper U) : IsSemiNonsingUpper (semiUpperInv U) := by
  refine ⟨fun _ _ hij ↦ semiUpperInv_apply_lt U hij, fun i ↦ ?_⟩
  rw [semiUpperInv_apply_diag]
  exact isUnit_iff_exists_inv.mpr ⟨U i i, Ring.inverse_mul_cancel _ (hU.2 i)⟩

theorem semiUpperInv_semiMul [CommRing R] {U : Matrix ℕ ℕ R} (hU : IsSemiNonsingUpper U) :
    semiMul (semiUpperInv U) U = 1 := by
  ext i j
  rw [semiMul_apply_of_isSemiUpperTriangular_right hU.1]
  rcases lt_trichotomy j i with hij | rfl | hij
  · rw [Matrix.one_apply_ne (by omega)]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [semiUpperInv_apply_lt U (by simp at hk; omega), zero_mul]
  · rw [Matrix.one_apply_eq, Finset.sum_range_succ,
      Finset.sum_eq_zero (fun k hk ↦ by rw [semiUpperInv_apply_lt U (Finset.mem_range.mp hk),
        zero_mul]), zero_add, semiUpperInv_apply_diag, Ring.inverse_mul_cancel _ (hU.2 j)]
  · rw [Matrix.one_apply_ne (by omega), Finset.sum_range_succ, semiUpperInv_apply_gt U hij,
      mul_assoc, Ring.inverse_mul_cancel _ (hU.2 j), mul_one, add_neg_cancel]

theorem semiMul_semiUpperInv [CommRing R] {U : Matrix ℕ ℕ R} (hU : IsSemiNonsingUpper U) :
    semiMul U (semiUpperInv U) = 1 := by
  let X := semiUpperInv U
  have hX := semiUpperInv_isSemiNonsingUpper hU
  have hUY : U = semiUpperInv X := by
    calc
      U = semiMul 1 U := (one_semiMul U).symm
      _ = semiMul (semiMul (semiUpperInv X) X) U := by rw [semiUpperInv_semiMul hX]
      _ = semiMul (semiUpperInv X) (semiMul X U) :=
        semiMul_assoc_of_col _ hX.isSemiColFinite hU.isSemiColFinite
      _ = semiUpperInv X := by rw [semiUpperInv_semiMul hU, semiMul_one]
  simpa [X, ← hUY] using semiUpperInv_semiMul hX

theorem eq_semiUpperInv_of_semiMul_eq_one [CommRing R] {U M : Matrix ℕ ℕ R}
    (hU : IsSemiNonsingUpper U) (hM : semiMul M U = 1) :
    M = semiUpperInv U := by
  calc
    M = semiMul M 1 := (semiMul_one M).symm
    _ = semiMul M (semiMul U (semiUpperInv U)) := by rw [semiMul_semiUpperInv hU]
    _ = semiMul (semiMul M U) (semiUpperInv U) :=
      (semiMul_assoc_of_col M hU.isSemiColFinite
        (semiUpperInv_isSemiNonsingUpper hU).isSemiColFinite).symm
    _ = semiUpperInv U := by rw [hM, one_semiMul]

theorem semiUpperInv_involutive [CommRing R] {U : Matrix ℕ ℕ R} (hU : IsSemiNonsingUpper U) :
    semiUpperInv (semiUpperInv U) = U :=
  (eq_semiUpperInv_of_semiMul_eq_one (semiUpperInv_isSemiNonsingUpper hU)
    (semiMul_semiUpperInv hU)).symm

@[simp]
theorem semiUpperInv_one [CommRing R] : semiUpperInv (1 : Matrix ℕ ℕ R) = 1 :=
  (eq_semiUpperInv_of_semiMul_eq_one isSemiNonsingUpper_one (one_semiMul 1)).symm

theorem semiUpperInv_semiMul_distrib [CommRing R] {U₁ U₂ : Matrix ℕ ℕ R}
    (h₁ : IsSemiNonsingUpper U₁) (h₂ : IsSemiNonsingUpper U₂) :
    semiUpperInv (semiMul U₁ U₂) = semiMul (semiUpperInv U₂) (semiUpperInv U₁) := by
  symm
  apply eq_semiUpperInv_of_semiMul_eq_one (h₁.semiMul h₂)
  rw [semiMul_assoc_of_col (semiUpperInv U₂) (semiUpperInv_isSemiNonsingUpper h₁).isSemiColFinite
      (h₁.semiMul h₂).isSemiColFinite,
    ← semiMul_assoc_of_col (semiUpperInv U₁) h₁.isSemiColFinite h₂.isSemiColFinite,
    semiUpperInv_semiMul h₁, one_semiMul, semiUpperInv_semiMul h₂]

/-- Ascending product `F a * F (a + 1) * ⋯ * F (a + k - 1)`. -/
noncomputable def semiAscProd [Semiring R] (F : ℕ → Matrix ℕ ℕ R) (a : ℕ) : ℕ → Matrix ℕ ℕ R
  | 0 => 1
  | k + 1 => semiMul (semiAscProd F a k) (F (a + k))

@[simp]
theorem semiAscProd_zero [Semiring R] (F : ℕ → Matrix ℕ ℕ R) (a : ℕ) :
    semiAscProd F a 0 = 1 := rfl

theorem semiAscProd_succ [Semiring R] (F : ℕ → Matrix ℕ ℕ R) (a k : ℕ) :
    semiAscProd F a (k + 1) = semiMul (semiAscProd F a k) (F (a + k)) := rfl

/-- Descending product `F (a + k - 1) * ⋯ * F (a + 1) * F a`. -/
noncomputable def semiDescProd [Semiring R] (F : ℕ → Matrix ℕ ℕ R) (a : ℕ) : ℕ → Matrix ℕ ℕ R
  | 0 => 1
  | k + 1 => semiMul (F (a + k)) (semiDescProd F a k)

@[simp]
theorem semiDescProd_zero [Semiring R] (F : ℕ → Matrix ℕ ℕ R) (a : ℕ) :
    semiDescProd F a 0 = 1 := rfl

theorem semiDescProd_succ [Semiring R] (F : ℕ → Matrix ℕ ℕ R) (a k : ℕ) :
    semiDescProd F a (k + 1) = semiMul (F (a + k)) (semiDescProd F a k) := rfl

theorem semiAscProd_isSemiRowFinite [Semiring R] {F : ℕ → Matrix ℕ ℕ R} {a k : ℕ}
    (h : ∀ j < k, IsSemiRowFinite (F (a + j))) : IsSemiRowFinite (semiAscProd F a k) := by
  induction k with
  | zero => exact isSemiLowerUnitriangular_one.isSemiRowFinite
  | succ k ih => exact (ih fun j hj ↦ h j (by omega)).semiMul (h k (by omega))

theorem semiDescProd_isSemiColFinite [Semiring R] {F : ℕ → Matrix ℕ ℕ R} {a k : ℕ}
    (h : ∀ j < k, IsSemiColFinite (F (a + j))) : IsSemiColFinite (semiDescProd F a k) := by
  induction k with
  | zero => exact isSemiNonsingUpper_one.isSemiColFinite
  | succ k ih => exact (h k (by omega)).semiMul (ih fun j hj ↦ h j (by omega))

theorem semiAscProd_isSemiLowerUnitriangular [Semiring R] {F : ℕ → Matrix ℕ ℕ R} {a k : ℕ}
    (h : ∀ j < k, IsSemiLowerUnitriangular (F (a + j))) :
    IsSemiLowerUnitriangular (semiAscProd F a k) := by
  induction k with
  | zero => exact isSemiLowerUnitriangular_one
  | succ k ih => exact (ih fun j hj ↦ h j (by omega)).semiMul (h k (by omega))

theorem semiDescProd_isSemiNonsingUpper [CommRing R] {F : ℕ → Matrix ℕ ℕ R} {a k : ℕ}
    (h : ∀ j < k, IsSemiNonsingUpper (F (a + j))) :
    IsSemiNonsingUpper (semiDescProd F a k) := by
  induction k with
  | zero => exact isSemiNonsingUpper_one
  | succ k ih => exact (h k (by omega)).semiMul (ih fun j hj ↦ h j (by omega))

theorem semiAscProd_add_of_row [Semiring R] (F : ℕ → Matrix ℕ ℕ R) (a k m : ℕ)
    (h : ∀ j < k + m, IsSemiRowFinite (F (a + j))) :
    semiAscProd F a (k + m) = semiMul (semiAscProd F a k) (semiAscProd F (a + k) m) := by
  have hk := semiAscProd_isSemiRowFinite (F := F) (a := a) (k := k) (fun j hj ↦ h j (by omega))
  induction m with
  | zero => simp
  | succ m ih =>
    have hm := semiAscProd_isSemiRowFinite (F := F) (a := a + k) (k := m) fun j hj ↦ by
      rw [Nat.add_assoc]; exact h (k + j) (by omega)
    rw [Nat.add_succ, semiAscProd_succ, ih (fun j hj ↦ h j (by omega)), semiAscProd_succ,
      Nat.add_assoc, semiMul_assoc_of_row _ hk hm]

theorem semiDescProd_add_of_col [Semiring R] (F : ℕ → Matrix ℕ ℕ R) (a k m : ℕ)
    (h : ∀ j < k + m, IsSemiColFinite (F (a + j))) :
    semiDescProd F a (k + m) = semiMul (semiDescProd F (a + k) m) (semiDescProd F a k) := by
  have hk := semiDescProd_isSemiColFinite (F := F) (a := a) (k := k) (fun j hj ↦ h j (by omega))
  induction m with
  | zero => simp
  | succ m ih =>
    have hm := semiDescProd_isSemiColFinite (F := F) (a := a + k) (k := m) fun j hj ↦ by
      rw [Nat.add_assoc]; exact h (k + j) (by omega)
    rw [Nat.add_succ, semiDescProd_succ, ih (fun j hj ↦ h j (by omega)), semiDescProd_succ,
      Nat.add_assoc, ← semiMul_assoc_of_col _ hm hk]

theorem semiLowerInv_semiAscProd [Ring R] (F : ℕ → Matrix ℕ ℕ R) (a k : ℕ)
    (h : ∀ j < k, IsSemiLowerUnitriangular (F (a + j))) :
    semiLowerInv (semiAscProd F a k) = semiDescProd (fun i ↦ semiLowerInv (F i)) a k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [semiAscProd_succ, semiDescProd_succ,
      semiLowerInv_semiMul_distrib
        (semiAscProd_isSemiLowerUnitriangular fun j hj ↦ h j (by omega)) (h k (by omega)),
      ih fun j hj ↦ h j (by omega)]

theorem semiUpperInv_semiDescProd [CommRing R] (F : ℕ → Matrix ℕ ℕ R) (a k : ℕ)
    (h : ∀ j < k, IsSemiNonsingUpper (F (a + j))) :
    semiUpperInv (semiDescProd F a k) = semiAscProd (fun i ↦ semiUpperInv (F i)) a k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [semiDescProd_succ, semiAscProd_succ,
      semiUpperInv_semiMul_distrib (h k (by omega))
        (semiDescProd_isSemiNonsingUpper fun j hj ↦ h j (by omega)),
      ih fun j hj ↦ h j (by omega)]

end SemiInfiniteAlgebra

/-! ### 2. Leading principal submatrices and Gauss–Borel factorization (§3.2) -/

section GaussBorel

/-- The `k × k` leading principal truncation `M^{[k]}` of a semi-infinite matrix `M`. -/
def leadingSubmatrix {R : Type*} (M : Matrix ℕ ℕ R) (k : ℕ) : Matrix (Fin k) (Fin k) R :=
  fun a b ↦ M a.1 b.1

@[simp, grind =]
theorem leadingSubmatrix_apply {R : Type*} (M : Matrix ℕ ℕ R) (k : ℕ) (a b : Fin k) :
    leadingSubmatrix M k a b = M a.1 b.1 := rfl

theorem leadingSubmatrix_semiMul_of_lower_left {R : Type*} [Semiring R]
    {L B : Matrix ℕ ℕ R} (hL : IsSemiLowerTriangular L) (k : ℕ) :
    leadingSubmatrix (semiMul L B) k = leadingSubmatrix L k * leadingSubmatrix B k := by
  ext a b
  have ha : a.1 < k := a.2
  rw [leadingSubmatrix_apply, Matrix.mul_apply,
    semiMul_apply_eq_sum_finset_left a.1 b.1 (s := Finset.range k) (fun t ht ↦
      Finset.mem_range.mpr <| by by_contra h; exact ht (hL a.1 t (by omega))),
    ← Fin.sum_univ_eq_sum_range]
  rfl

/-- Uniqueness of Gauss–Borel factorization over any commutative ring `R`. -/
theorem gaussBorel_unique {R : Type*} [CommRing R] {M L₁ U₁ L₂ U₂ : Matrix ℕ ℕ R}
    (hL₁ : IsSemiLowerUnitriangular L₁) (hU₁ : IsSemiNonsingUpper U₁)
    (hL₂ : IsSemiLowerUnitriangular L₂) (hU₂ : IsSemiNonsingUpper U₂)
    (h₁ : M = semiMul (semiLowerInv L₁) (semiUpperInv U₁))
    (h₂ : M = semiMul (semiLowerInv L₂) (semiUpperInv U₂)) :
    L₁ = L₂ ∧ U₁ = U₂ := by
  have hLinv₁ := semiLowerInv_isSemiLowerUnitriangular L₁
  have hUinv₁ := semiUpperInv_isSemiNonsingUpper hU₁
  have hLinv₂ := semiLowerInv_isSemiLowerUnitriangular L₂
  have hUinv₂ := semiUpperInv_isSemiNonsingUpper hU₂
  have hrel : semiMul L₂ (semiLowerInv L₁) = semiMul (semiUpperInv U₂) U₁ := by
    calc
      semiMul L₂ (semiLowerInv L₁)
        = semiMul (semiMul L₂ (semiLowerInv L₁)) (semiMul (semiUpperInv U₁) U₁) := by
          rw [semiUpperInv_semiMul hU₁, semiMul_one]
      _ = semiMul L₂ (semiMul (semiLowerInv L₁) (semiMul (semiUpperInv U₁) U₁)) :=
          semiMul_assoc_of_row _ hL₂.isSemiRowFinite hLinv₁.isSemiRowFinite
      _ = semiMul L₂ (semiMul (semiMul (semiLowerInv L₁) (semiUpperInv U₁)) U₁) := by
          rw [semiMul_assoc_of_row_col _ hLinv₁.isSemiRowFinite hU₁.isSemiColFinite]
      _ = semiMul L₂ (semiMul (semiMul (semiLowerInv L₂) (semiUpperInv U₂)) U₁) := by
          rw [← h₁, h₂]
      _ = semiMul L₂ (semiMul (semiLowerInv L₂) (semiMul (semiUpperInv U₂) U₁)) := by
          rw [semiMul_assoc_of_row_col _ hLinv₂.isSemiRowFinite hU₁.isSemiColFinite]
      _ = semiMul (semiUpperInv U₂) U₁ := by
          rw [← semiMul_assoc_of_row _ hL₂.isSemiRowFinite hLinv₂.isSemiRowFinite,
            semiMul_semiLowerInv hL₂, one_semiMul]
  have hlow := hL₂.semiMul hLinv₁
  have hupp := hUinv₂.semiMul hU₁
  have honeL : semiMul L₂ (semiLowerInv L₁) = 1 := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [hlow.1 i j hij, Matrix.one_apply_ne (by omega)]
    · rw [hlow.2 i, Matrix.one_apply_eq]
    · rw [hrel, hupp.1 i j hij, Matrix.one_apply_ne (by omega)]
  have honeU : semiMul (semiUpperInv U₂) U₁ = 1 := hrel.symm.trans honeL
  have hL_eq : L₁ = L₂ := by
    have hinv := eq_semiLowerInv_of_semiMul_eq_one hL₂ honeL
    calc
      L₁ = semiLowerInv (semiLowerInv L₁) := (semiLowerInv_involutive hL₁).symm
      _ = semiLowerInv (semiLowerInv L₂) := by rw [hinv]
      _ = L₂ := semiLowerInv_involutive hL₂
  have hU_eq : U₁ = U₂ := by
    have hinv := eq_semiUpperInv_of_semiMul_eq_one hU₁ honeU
    calc
      U₁ = semiUpperInv (semiUpperInv U₁) := (semiUpperInv_involutive hU₁).symm
      _ = semiUpperInv (semiUpperInv U₂) := by rw [← hinv]
      _ = U₂ := semiUpperInv_involutive hU₂
  exact ⟨hL_eq, hU_eq⟩

/-- Doolittle recursive construction of `(U⁻¹ row, L⁻¹ col)` at pivot index `m`. -/
noncomputable def doolittleStep {K : Type*} [Field K] (M : Matrix ℕ ℕ K) :
    ℕ → (ℕ → K) × (ℕ → K)
  | m =>
    let uRow : ℕ → K := fun j ↦
      if j < m then 0
      else M m j - ∑ t : Fin m, (doolittleStep M t.1).2 m * (doolittleStep M t.1).1 j
    let lCol : ℕ → K := fun i ↦
      if i < m then 0
      else if i = m then 1
      else (M i m - ∑ t : Fin m, (doolittleStep M t.1).2 i * (doolittleStep M t.1).1 m) /
        uRow m
    (uRow, lCol)

/-- **Gauss–Borel factorization existence and uniqueness theorem**:
Over a field `K`, a semi-infinite matrix `M : Matrix ℕ ℕ K` admits a Gauss–Borel factorization
`M = mathscrL⁻¹ mathscrU⁻¹` with `mathscrL` lower unitriangular and `mathscrU` nonsingular upper
triangular if and only if all leading principal submatrices `M^{[k]}` (`k : ℕ`) are nonsingular.
Moreover, when it exists, the pair `(mathscrL, mathscrU)` is unique. -/
theorem gaussBorel_exists_unique_iff_leadingSubmatrix_isUnit_det {K : Type*} [Field K]
    (M : Matrix ℕ ℕ K) :
    (∀ k : ℕ, IsUnit (leadingSubmatrix M k).det) ↔
      ∃ L U : Matrix ℕ ℕ K,
        IsSemiLowerUnitriangular L ∧ IsSemiNonsingUpper U ∧
        M = semiMul (semiLowerInv L) (semiUpperInv U) ∧
        ∀ L' U' : Matrix ℕ ℕ K,
          IsSemiLowerUnitriangular L' → IsSemiNonsingUpper U' →
          M = semiMul (semiLowerInv L') (semiUpperInv U') → L' = L ∧ U' = U := by
  constructor
  · intro hdet
    let Linv : Matrix ℕ ℕ K := Matrix.of fun i j ↦ (doolittleStep M j).2 i
    let Uinv : Matrix ℕ ℕ K := Matrix.of fun i j ↦ (doolittleStep M i).1 j
    have hLinv : IsSemiLowerUnitriangular Linv := by
      refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · dsimp only [Linv, Matrix.of_apply]; rw [doolittleStep]; simp [hij]
      · dsimp only [Linv, Matrix.of_apply]; rw [doolittleStep]; simp
    have hUinv_upp : IsSemiUpperTriangular Uinv := by
      intro i j hij
      dsimp only [Uinv, Matrix.of_apply]; rw [doolittleStep]; simp [hij]
    have hUinv_eq : ∀ {i j : ℕ}, i ≤ j →
        Uinv i j = M i j - ∑ t ∈ Finset.range i, Linv i t * Uinv t j := by
      intro i j hij
      have hnot : ¬ j < i := by omega
      dsimp only [Uinv, Linv, Matrix.of_apply]
      conv_lhs => rw [doolittleStep]
      simp only [hnot, ↓reduceIte]
      congr 1
      exact Fin.sum_univ_eq_sum_range (fun t ↦ (doolittleStep M t).2 i * (doolittleStep M t).1 j) i
    have hLinv_eq : ∀ {i j : ℕ}, j < i →
        Linv i j = (M i j - ∑ t ∈ Finset.range j, Linv i t * Uinv t j) / Uinv j j := by
      intro i j hij
      have h1 : ¬ i < j := by omega
      have h2 : i ≠ j := by omega
      dsimp only [Linv, Uinv, Matrix.of_apply]
      conv_lhs => rw [doolittleStep]
      simp only [h1, ↓reduceIte, h2]
      congr 1
      · congr 1
        exact Fin.sum_univ_eq_sum_range
          (fun t ↦ (doolittleStep M t).2 i * (doolittleStep M t).1 j) j
      · conv_rhs => rw [doolittleStep]
    have hmul_le : ∀ {i j : ℕ}, i ≤ j → semiMul Linv Uinv i j = M i j := by
      intro i j hij
      rw [semiMul_apply_of_isSemiLowerTriangular_left hLinv.1, Finset.sum_range_succ,
        hLinv.2 i, one_mul, hUinv_eq hij, add_sub_cancel]
    have hmul_gt : ∀ {i j : ℕ}, j < i → Uinv j j ≠ 0 → semiMul Linv Uinv i j = M i j := by
      intro i j hij hUjj
      rw [semiMul_apply_of_isSemiUpperTriangular_right hUinv_upp, Finset.sum_range_succ,
        hLinv_eq hij, div_mul_cancel₀ _ hUjj, add_sub_cancel]
    have hUdiag_ne : ∀ m : ℕ, Uinv m m ≠ 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        have hlead : leadingSubmatrix M (m + 1) =
            leadingSubmatrix Linv (m + 1) * leadingSubmatrix Uinv (m + 1) := by
          rw [← leadingSubmatrix_semiMul_of_lower_left hLinv.1]
          ext a b
          rcases le_or_gt a.1 b.1 with hab | hab
          · exact (hmul_le hab).symm
          · exact (hmul_gt hab (ih b.1 (by omega))).symm
        have hdetm : (leadingSubmatrix M (m + 1)).det ≠ 0 := (hdet (m + 1)).ne_zero
        rw [hlead, Matrix.det_mul,
          Matrix.det_of_isLowerTriangular _ (fun a b hab ↦ hLinv.1 a.1 b.1 hab),
          Finset.prod_eq_one (fun a _ ↦ hLinv.2 a.1), one_mul,
          Matrix.det_of_isUpperTriangular (fun a b hab ↦ hUinv_upp a.1 b.1 hab),
          Finset.prod_ne_zero_iff] at hdetm
        exact hdetm (Fin.last m) (Finset.mem_univ _)
    have hUinv : IsSemiNonsingUpper Uinv := ⟨hUinv_upp, fun m ↦ (hUdiag_ne m).isUnit⟩
    have hM_inv : M = semiMul Linv Uinv := by
      ext i j
      rcases le_or_gt i j with hij | hij
      · exact (hmul_le hij).symm
      · exact (hmul_gt hij (hUdiag_ne j)).symm
    let L := semiLowerInv Linv
    let U := semiUpperInv Uinv
    have hL : IsSemiLowerUnitriangular L := semiLowerInv_isSemiLowerUnitriangular Linv
    have hU : IsSemiNonsingUpper U := semiUpperInv_isSemiNonsingUpper hUinv
    have hM_eq : M = semiMul (semiLowerInv L) (semiUpperInv U) := by
      rwa [semiLowerInv_involutive hLinv, semiUpperInv_involutive hUinv]
    exact ⟨L, U, hL, hU, hM_eq, fun L' U' hL' hU' hM' ↦
      gaussBorel_unique hL' hU' hL hU hM' hM_eq⟩
  · rintro ⟨L, U, hL, hU, rfl, _⟩ k
    have hLinv := semiLowerInv_isSemiLowerUnitriangular L
    have hUinv := semiUpperInv_isSemiNonsingUpper hU
    rw [leadingSubmatrix_semiMul_of_lower_left hLinv.1, Matrix.det_mul,
      Matrix.det_of_isLowerTriangular _ (fun a b hab ↦ hLinv.1 a.1 b.1 hab),
      Finset.prod_eq_one (fun a _ ↦ hLinv.2 a.1), one_mul,
      Matrix.det_of_isUpperTriangular (fun a b hab ↦ hUinv.1 a.1 b.1 hab),
      IsUnit.prod_iff]
    intro i _
    exact hUinv.2 i.1

end GaussBorel

/-! ### 3. Monomial block matrices, moment matrix, and step-line polynomials (§3.1–3.3) -/

section MomentsStepLine

/-- Auxiliary function computing the `r`-block monomial matrix entry `X_{[r]}(x)_{k r + a, a} = x^k`
and `0` elsewhere, where columns are indexed by `0 ≤ j < r`. -/
def monomialBlockMatrix (r : ℕ) (x : ℝ) : Matrix ℕ ℕ ℝ :=
  Matrix.of fun i j ↦ if j < r ∧ i % r = j then x ^ (i / r) else 0

theorem monomialBlockMatrix_def (r : ℕ) (x : ℝ) :
    monomialBlockMatrix r x = Matrix.of fun i j ↦
      if j < r ∧ i % r = j then x ^ (i / r) else 0 := rfl

@[simp, grind =]
theorem monomialBlockMatrix_apply (r : ℕ) (x : ℝ) (i j : ℕ) :
    monomialBlockMatrix r x i j = if j < r ∧ i % r = j then x ^ (i / r) else 0 := rfl

theorem monomialBlockMatrix_block_apply {r : ℕ} (k : ℕ) {a b : ℕ} (ha : a < r) (hb : b < r)
    (x : ℝ) :
    monomialBlockMatrix r x (k * r + a) b = if a = b then x ^ k else 0 := by
  rw [monomialBlockMatrix_apply]
  have hmod : (k * r + a) % r = a := by
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ha]
  have hdiv : (k * r + a) / r = k := by
    rw [mul_comm k r, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ha, add_zero]
  simp only [hb, true_and, hmod, hdiv]

theorem monomialBlockMatrix_isSemiRowFinite (r : ℕ) (x : ℝ) :
    IsSemiRowFinite (monomialBlockMatrix r x) := by
  intro i
  refine (Finset.range r).finite_toSet.subset fun j hj ↦ Finset.mem_coe.mpr <|
    Finset.mem_range.mpr <| by
      by_contra h
      exact hj (by simp [monomialBlockMatrix, h])

/-- Moment matrix `𝓜` of a `(q × p)` matrix of Borel measures `μ` on `Δ : Set ℝ`,
defined by `(𝓜)_{k q + a, l p + b} = ∫_Δ x^{k + l} dμ_{a, b}(x)` (`0 ≤ a < q`, `0 ≤ b < p`). -/
noncomputable def momentMatrix {q p : ℕ} (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) (hq : 0 < q)
    (hp : 0 < p) : Matrix ℕ ℕ ℝ :=
  Matrix.of fun i j ↦
    let a : Fin q := ⟨i % q, Nat.mod_lt i hq⟩
    let b : Fin p := ⟨j % p, Nat.mod_lt j hp⟩
    ∫ x in Δ, x ^ (i / q + j / p) ∂(μ a b)

theorem momentMatrix_def {q p : ℕ} (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) (hq : 0 < q)
    (hp : 0 < p) :
    momentMatrix Δ μ hq hp = Matrix.of fun i j ↦
      ∫ x in Δ, x ^ (i / q + j / p) ∂(μ ⟨i % q, Nat.mod_lt i hq⟩ ⟨j % p, Nat.mod_lt j hp⟩) :=
  rfl

@[simp, grind =]
theorem momentMatrix_apply {q p : ℕ} (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) (hq : 0 < q)
    (hp : 0 < p) (i j : ℕ) :
    momentMatrix Δ μ hq hp i j =
      ∫ x in Δ, x ^ (i / q + j / p) ∂(μ ⟨i % q, Nat.mod_lt i hq⟩ ⟨j % p, Nat.mod_lt j hp⟩) :=
  rfl

theorem momentMatrix_block_apply {q p : ℕ} (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ)
    (hq : 0 < q) (hp : 0 < p) (k l : ℕ) {a b : ℕ} (ha : a < q) (hb : b < p) :
    momentMatrix Δ μ hq hp (k * q + a) (l * p + b) =
      ∫ x in Δ, x ^ (k + l) ∂(μ ⟨a, ha⟩ ⟨b, hb⟩) := by
  have hmod1 : (k * q + a) % q = a := by
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ha]
  have hdiv1 : (k * q + a) / q = k := by
    rw [mul_comm k q, Nat.mul_add_div hq, Nat.div_eq_of_lt ha, add_zero]
  have hmod2 : (l * p + b) % p = b := by
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hb]
  have hdiv2 : (l * p + b) / p = l := by
    rw [mul_comm l p, Nat.mul_add_div hp, Nat.div_eq_of_lt hb, add_zero]
  simp only [momentMatrix_apply, hmod1, hdiv1, hmod2, hdiv2]

/-- Integral representation of the moment matrix in terms of `monomialBlockMatrix`. -/
theorem momentMatrix_eq_integral_monomialBlockMatrix {q p : ℕ} (Δ : Set ℝ)
    (μ : Fin q → Fin p → Measure ℝ) (hq : 0 < q) (hp : 0 < p) (i j : ℕ) :
    momentMatrix Δ μ hq hp i j =
      ∫ x in Δ, (monomialBlockMatrix q x) i (i % q) * (monomialBlockMatrix p x) j (j % p)
        ∂(μ ⟨i % q, Nat.mod_lt i hq⟩ ⟨j % p, Nat.mod_lt j hp⟩) := by
  simp only [monomialBlockMatrix_apply, Nat.mod_lt i hq, Nat.mod_lt j hp, true_and, ↓reduceIte,
    ← pow_add, momentMatrix_apply]

/-- Evaluation matrix `B(x) = mathscrL X_{[q]}(x)` of the step-line polynomials. -/
noncomputable def stepPolyBEval (L : Matrix ℕ ℕ ℝ) (q : ℕ) (x : ℝ) : Matrix ℕ ℕ ℝ :=
  semiMul L (monomialBlockMatrix q x)

theorem stepPolyBEval_def (L : Matrix ℕ ℕ ℝ) (q : ℕ) (x : ℝ) :
    stepPolyBEval L q x = semiMul L (monomialBlockMatrix q x) := rfl

@[simp, grind =]
theorem stepPolyBEval_apply (L : Matrix ℕ ℕ ℝ) (q : ℕ) (x : ℝ) (n a : ℕ) :
    stepPolyBEval L q x n a = semiMul L (monomialBlockMatrix q x) n a := rfl

/-- Step-line polynomial `B_n^{(a)} : ℝ[X]` (`0 ≤ a < q`). -/
noncomputable def stepPolyB (L : Matrix ℕ ℕ ℝ) (q n a : ℕ) : ℝ[X] :=
  if _ : a < q then
    ∑ k ∈ Finset.range (n + 1), if k % q = a then Polynomial.C (L n k) * Polynomial.X ^ (k / q)
    else 0
  else 0

theorem stepPolyB_eval {L : Matrix ℕ ℕ ℝ} (hL : IsSemiLowerTriangular L) (q n a : ℕ) (x : ℝ) :
    (stepPolyB L q n a).eval x = stepPolyBEval L q x n a := by
  rw [stepPolyBEval_apply, semiMul_apply_of_isSemiLowerTriangular_left hL, stepPolyB]
  split_ifs with ha
  · rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk <;> simp [monomialBlockMatrix_apply, ha, hk]
  · rw [Polynomial.eval_zero]
    exact (Finset.sum_eq_zero fun k _ ↦ by simp [monomialBlockMatrix_apply, ha]).symm

/-- Evaluation matrix `A(x) = X_{[p]}^⊤(x) mathscrU` of the step-line polynomials. -/
noncomputable def stepPolyAEval (U : Matrix ℕ ℕ ℝ) (p : ℕ) (x : ℝ) : Matrix ℕ ℕ ℝ :=
  semiMul (monomialBlockMatrix p x)ᵀ U

theorem stepPolyAEval_def (U : Matrix ℕ ℕ ℝ) (p : ℕ) (x : ℝ) :
    stepPolyAEval U p x = semiMul (monomialBlockMatrix p x)ᵀ U := rfl

@[simp, grind =]
theorem stepPolyAEval_apply (U : Matrix ℕ ℕ ℝ) (p : ℕ) (x : ℝ) (b n : ℕ) :
    stepPolyAEval U p x b n = semiMul (monomialBlockMatrix p x)ᵀ U b n := rfl

/-- Step-line polynomial `A_n^{(b)} : ℝ[X]` (`0 ≤ b < p`). -/
noncomputable def stepPolyA (U : Matrix ℕ ℕ ℝ) (p b n : ℕ) : ℝ[X] :=
  if _ : b < p then
    ∑ k ∈ Finset.range (n + 1), if k % p = b then Polynomial.C (U k n) * Polynomial.X ^ (k / p)
    else 0
  else 0

theorem stepPolyA_eval {U : Matrix ℕ ℕ ℝ} (hU : IsSemiUpperTriangular U) (p b n : ℕ) (x : ℝ) :
    (stepPolyA U p b n).eval x = stepPolyAEval U p x b n := by
  rw [stepPolyAEval_apply, semiMul_apply_of_isSemiUpperTriangular_right hU, stepPolyA]
  split_ifs with hb
  · rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Matrix.transpose_apply, monomialBlockMatrix_apply, hb, hk, and_self, ↓reduceIte]
      ring
    · simp [monomialBlockMatrix_apply, hb, hk]
  · rw [Polynomial.eval_zero]
    exact (Finset.sum_eq_zero fun k _ ↦ by simp [monomialBlockMatrix_apply, hb]).symm

/-- Step-line multi-index vector component `⌈(n + 1 - i) / r⌉` for `n, i, r : ℕ` (`r > 0`). -/
def stepMultiIndex (r n i : ℕ) : ℕ :=
  if r = 0 then 0 else if i ≤ n then (n - i) / r + 1 else 0

theorem stepMultiIndex_def (r n i : ℕ) :
    stepMultiIndex r n i = if r = 0 then 0 else if i ≤ n then (n - i) / r + 1 else 0 := rfl

theorem stepMultiIndex_eq_ceil {r : ℕ} (hr : 0 < r) (n i : ℕ) :
    stepMultiIndex r n i = Int.toNat ⌈((n : ℝ) + 1 - (i : ℝ)) / (r : ℝ)⌉ := by
  rw [stepMultiIndex, ite_eq_right]
  · have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    split_ifs with hin
    · have hq : n - i = ((n - i) / r) * r + (n - i) % r := by
        rw [mul_comm]; exact (Nat.div_add_mod (n - i) r).symm
      let k : ℕ := (n - i) / r
      let rem : ℕ := (n - i) % r
      have hrem_lt : rem < r := Nat.mod_lt (n - i) hr
      have hreal : (n : ℝ) + 1 - (i : ℝ) = ((k : ℝ) * (r : ℝ)) + ((rem : ℝ) + 1) := by
        have hni : (n : ℝ) - (i : ℝ) = ((n - i : ℕ) : ℝ) := by rw [Nat.cast_sub hin]
        have hq' : ((n - i : ℕ) : ℝ) = (k : ℝ) * (r : ℝ) + (rem : ℝ) := by exact_mod_cast hq
        linarith
      have hceil : ⌈((n : ℝ) + 1 - (i : ℝ)) / (r : ℝ)⌉ = ((k + 1 : ℕ) : ℤ) := by
        rw [Int.ceil_eq_iff]
        constructor
        · rw [Int.cast_natCast, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
            lt_div_iff₀ hr_pos, hreal]
          have hpos : (0 : ℝ) < (rem : ℝ) + 1 := by positivity
          linarith
        · rw [Int.cast_natCast, div_le_iff₀ hr_pos, hreal, Nat.cast_add, Nat.cast_one, add_mul,
            one_mul]
          have hle : (rem : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hrem_lt
          linarith
      rw [hceil, Int.toNat_natCast]
    · have hnonpos : ((n : ℝ) + 1 - (i : ℝ)) / (r : ℝ) ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg _ (le_of_lt hr_pos)
        have hni : n + 1 ≤ i := by omega
        have : (n : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hni
        linarith
      have hceil_le : ⌈((n : ℝ) + 1 - (i : ℝ)) / (r : ℝ)⌉ ≤ 0 := Int.ceil_nonpos.mpr hnonpos
      exact (Int.toNat_eq_zero.mpr hceil_le).symm
  · intro h; exact absurd h hr.ne'

/-- Sum of step-line multi-index entries satisfies `∑_{i < r} stepMultiIndex r n i = n + 1`. -/
theorem sum_stepMultiIndex {r : ℕ} (hr : 0 < r) (n : ℕ) :
    ∑ i ∈ Finset.range r, stepMultiIndex r n i = n + 1 := by
  induction n with
  | zero =>
    rw [Finset.sum_eq_single 0]
    · simp [stepMultiIndex, hr.ne']
    · intro i _ hi0; simp [stepMultiIndex, hr.ne', show ¬ i ≤ 0 by omega]
    · intro h0'; exact absurd (Finset.mem_range.mpr hr) h0'
  | succ m ih =>
    let j : ℕ := (m + 1) % r
    have hj_mem : j ∈ Finset.range r := Finset.mem_range.mpr (Nat.mod_lt (m + 1) hr)
    have hj_eq : stepMultiIndex r (m + 1) j = stepMultiIndex r m j + 1 := by
      have hj_lt : j < r := Nat.mod_lt (m + 1) hr
      have hm1_div : m + 1 = ((m + 1) / r) * r + j := by
        rw [mul_comm]; exact (Nat.div_add_mod (m + 1) r).symm
      rcases le_or_gt j m with hjm | hjm
      · simp only [stepMultiIndex, hr.ne', ↓reduceIte, hjm, show j ≤ m + 1 by omega]
        have hpos_div : 0 < (m + 1) / r := by
          apply Nat.div_pos _ hr
          by_contra hlt
          have hmod_eq : j = m + 1 := Nat.mod_eq_of_lt (by omega)
          omega
        let q' : ℕ := (m + 1) / r - 1
        have hdiv_succ : (m + 1) / r = q' + 1 := (Nat.sub_add_cancel hpos_div).symm
        have hm1_div' : m + 1 = (q' + 1) * r + j := by
          calc
            m + 1 = ((m + 1) / r) * r + j := hm1_div
            _ = (q' + 1) * r + j := by rw [hdiv_succ]
        have hm1_j : m + 1 - j = (q' + 1) * r := by omega
        have h1 : (q' + 1) * r = q' * r + r := Nat.succ_mul q' r
        have hm_j : m - j = q' * r + (r - 1) := by omega
        have hm1_j_div : (m + 1 - j) / r = q' + 1 := by
          rw [hm1_j, Nat.mul_div_left _ hr]
        have hm_j_div : (m - j) / r = q' := by
          rw [hm_j, mul_comm q' r, Nat.mul_add_div hr, Nat.div_eq_of_lt (by omega), add_zero]
        omega
      · have hle : j ≤ m + 1 := Nat.mod_le (m + 1) r
        have hm_lt : m + 1 < r := by omega
        have hj_m1 : j = m + 1 := Nat.mod_eq_of_lt hm_lt
        simp [stepMultiIndex, hr.ne', hj_m1]
    have hother : ∀ i ∈ Finset.range r, i ≠ j →
        stepMultiIndex r (m + 1) i = stepMultiIndex r m i := by
      intro i hi hij
      rw [Finset.mem_range] at hi
      rcases lt_trichotomy i (m + 1) with him | rfl | him
      · have him_le : i ≤ m := by omega
        simp only [stepMultiIndex, hr.ne', ↓reduceIte, him_le, show i ≤ m + 1 by omega]
        have hndiv : ¬ r ∣ (m + 1 - i) := by
          intro ⟨q, hq⟩
          have hmod_eq : (m + 1) % r = i % r := by
            have heq : m + 1 = (m + 1 - i) + i := by omega
            rw [heq, hq, Nat.mul_add_mod]
          rw [Nat.mod_eq_of_lt hi] at hmod_eq
          exact hij hmod_eq.symm
        have hdiv_eq : (m + 1 - i) / r = (m - i) / r := by
          have heq : m + 1 - i = (m - i) + 1 := by omega
          rw [heq, Nat.succ_div_of_not_dvd]
          exact fun h ↦ hndiv (heq ▸ h)
        rw [hdiv_eq]
      · exact False.elim (hij (Nat.mod_eq_of_lt hi).symm)
      · simp [stepMultiIndex, hr.ne', show ¬ i ≤ m + 1 by omega, show ¬ i ≤ m by omega]
    calc
      ∑ i ∈ Finset.range r, stepMultiIndex r (m + 1) i
        = stepMultiIndex r (m + 1) j +
            ∑ i ∈ (Finset.range r).erase j, stepMultiIndex r (m + 1) i :=
          (Finset.add_sum_erase (Finset.range r) (stepMultiIndex r (m + 1)) hj_mem).symm
      _ = (stepMultiIndex r m j + 1) +
            ∑ i ∈ (Finset.range r).erase j, stepMultiIndex r m i := by
          rw [hj_eq, Finset.sum_congr rfl fun i hi ↦
            hother i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)]
      _ = (stepMultiIndex r m j + ∑ i ∈ (Finset.range r).erase j, stepMultiIndex r m i) + 1 := by
          ring
      _ = (∑ i ∈ Finset.range r, stepMultiIndex r m i) + 1 := by
          rw [Finset.add_sum_erase (Finset.range r) (stepMultiIndex r m) hj_mem]
      _ = m + 1 + 1 := by rw [ih]

/-- Degree bound for `stepPolyB L q n a`: when `a < q` and `0 < stepMultiIndex q n a`,
`natDegree (stepPolyB L q n a) < stepMultiIndex q n a`. -/
theorem stepPolyB_natDegree_lt {q : ℕ} (hq : 0 < q) (L : Matrix ℕ ℕ ℝ) (n a : ℕ)
    (ha : a < q) (hdeg : 0 < stepMultiIndex q n a) :
    (stepPolyB L q n a).natDegree < stepMultiIndex q n a := by
  rw [stepPolyB]
  split_ifs
  apply lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_)
  · exact Nat.sub_lt hdeg Nat.zero_lt_one
  · rw [Finset.mem_range] at hk
    split_ifs with hmod
    · refine (Polynomial.natDegree_C_mul_le _ _).trans <|
        (Polynomial.natDegree_X_pow_le _).trans ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp hk
      have hka : a ≤ n := (hmod ▸ Nat.mod_le k q).trans hkn
      have hk_div : k / q ≤ (n - a) / q := by
        have hka2 : k = (k / q) * q + a := by
          rw [mul_comm, ← hmod]; exact (Nat.div_add_mod k q).symm
        exact (Nat.le_div_iff_mul_le hq).mpr (by omega)
      simp only [stepMultiIndex, hq.ne', ↓reduceIte, hka]
      omega
    · simp

/-- Degree bound for `stepPolyA U p b n`: when `b < p` and `0 < stepMultiIndex p n b`,
`natDegree (stepPolyA U p b n) < stepMultiIndex p n b`. -/
theorem stepPolyA_natDegree_lt {p : ℕ} (hp : 0 < p) (U : Matrix ℕ ℕ ℝ) (b n : ℕ)
    (hb : b < p) (hdeg : 0 < stepMultiIndex p n b) :
    (stepPolyA U p b n).natDegree < stepMultiIndex p n b := by
  rw [stepPolyA]
  split_ifs
  apply lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_)
  · exact Nat.sub_lt hdeg Nat.zero_lt_one
  · rw [Finset.mem_range] at hk
    split_ifs with hmod
    · refine (Polynomial.natDegree_C_mul_le _ _).trans <|
        (Polynomial.natDegree_X_pow_le _).trans ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp hk
      have hkb : b ≤ n := (hmod ▸ Nat.mod_le k p).trans hkn
      have hk_div : k / p ≤ (n - b) / p := by
        have hkb2 : k = (k / p) * p + b := by
          rw [mul_comm, ← hmod]; exact (Nat.div_add_mod k p).symm
        exact (Nat.le_div_iff_mul_le hp).mpr (by omega)
      simp only [stepMultiIndex, hp.ne', ↓reduceIte, hkb]
      omega
    · simp

private theorem stepPolyB_of_lt (L : Matrix ℕ ℕ ℝ) {q n a : ℕ} (ha : a < q) :
    stepPolyB L q n a =
      ∑ k ∈ Finset.range (n + 1), if k % q = a then Polynomial.C (L n k) * Polynomial.X ^ (k / q)
      else 0 := by
  rw [stepPolyB]; split_ifs; rfl

private theorem stepPolyA_of_lt (U : Matrix ℕ ℕ ℝ) {p b n : ℕ} (hb : b < p) :
    stepPolyA U p b n =
      ∑ k ∈ Finset.range (n + 1), if k % p = b then Polynomial.C (U k n) * Polynomial.X ^ (k / p)
      else 0 := by
  rw [stepPolyA]; split_ifs; rfl

/-- Biorthogonality of the step-line polynomial sequences `{A_m^{(b)}}` and `{B_n^{(a)}}`:
`∑_{a < q, b < p} ∫_Δ B_n^{(a)}(x) A_m^{(b)}(x) dμ_{a,b}(x) = δ_{n,m}`. -/
theorem stepPoly_biorthogonal {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ)
    (hInt : ∀ (a : Fin q) (b : Fin p) (k : ℕ), IntegrableOn (fun x : ℝ ↦ x ^ k) Δ (μ a b))
    {M L U : Matrix ℕ ℕ ℝ}
    (hM_eq : M = momentMatrix Δ μ hq hp)
    (hL : IsSemiLowerUnitriangular L) (hU : IsSemiNonsingUpper U)
    (hGB : M = semiMul (semiLowerInv L) (semiUpperInv U)) (n m : ℕ) :
    ∑ a : Fin q, ∑ b : Fin p,
      ∫ x in Δ, (stepPolyB L q n a.1).eval x * (stepPolyA U p b.1 m).eval x ∂(μ a b) =
        (1 : Matrix ℕ ℕ ℝ) n m := by
  have hLMU : semiMul (semiMul L M) U = 1 := by
    calc
      semiMul (semiMul L M) U
        = semiMul (semiMul L (semiMul (semiLowerInv L) (semiUpperInv U))) U := by rw [hGB]
      _ = semiMul (semiMul (semiMul L (semiLowerInv L)) (semiUpperInv U)) U := by
          rw [semiMul_assoc_of_row (semiUpperInv U) hL.isSemiRowFinite
            (semiLowerInv_isSemiLowerUnitriangular L).isSemiRowFinite]
      _ = semiMul (semiUpperInv U) U := by rw [semiMul_semiLowerInv hL, one_semiMul]
      _ = 1 := semiUpperInv_semiMul hU
  have h1 : (1 : Matrix ℕ ℕ ℝ) n m =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1), L n i * M i j * U j m := by
    rw [← hLMU, semiMul_apply_of_isSemiUpperTriangular_right hU.1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [semiMul_apply_of_isSemiLowerTriangular_left hL.1, Finset.sum_mul]
  rw [h1]
  have hInt_term : ∀ (a : Fin q) (b : Fin p) (i j : ℕ),
      IntegrableOn (fun x : ℝ ↦ (if i % q = a.1 then L n i * x ^ (i / q) else 0) *
        (if j % p = b.1 then U j m * x ^ (j / p) else 0)) Δ (μ a b) := by
    intro a b i j
    split_ifs
    · have hmul : (fun x : ℝ ↦ (L n i * x ^ (i / q)) * (U j m * x ^ (j / p))) =
          fun x : ℝ ↦ (L n i * U j m) * x ^ (i / q + j / p) := by
        ext x; rw [pow_add]; ring
      rw [hmul]
      exact (hInt a b (i / q + j / p)).const_mul (L n i * U j m)
    · simp
    · simp
    · simp
  have hsum_int : ∀ (a : Fin q) (b : Fin p),
      ∫ x in Δ, (stepPolyB L q n a.1).eval x * (stepPolyA U p b.1 m).eval x ∂(μ a b) =
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
          ∫ x in Δ, (if i % q = a.1 then L n i * x ^ (i / q) else 0) *
            (if j % p = b.1 then U j m * x ^ (j / p) else 0) ∂(μ a b) := by
    intro a b
    have hfun : ∀ x : ℝ, (stepPolyB L q n a.1).eval x * (stepPolyA U p b.1 m).eval x =
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
          (if i % q = a.1 then L n i * x ^ (i / q) else 0) *
            (if j % p = b.1 then U j m * x ^ (j / p) else 0) := by
      intro x
      rw [stepPolyB_of_lt L a.2, stepPolyA_of_lt U b.2,
        Polynomial.eval_finsetSum, Polynomial.eval_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    simp_rw [hfun]
    rw [integral_finsetSum (Finset.range (n + 1)) fun i _ ↦
      integrable_finsetSum (Finset.range (m + 1)) fun j _ ↦ hInt_term a b i j]
    refine Finset.sum_congr rfl fun i _ ↦
      integral_finsetSum (Finset.range (m + 1)) fun j _ ↦ hInt_term a b i j
  simp_rw [hsum_int]
  have hswap :
      (∑ i ∈ Finset.range (n + 1), ∑ a : Fin q, ∑ b : Fin p, ∑ j ∈ Finset.range (m + 1),
        ∫ x in Δ, (if i % q = a.1 then L n i * x ^ (i / q) else 0) *
          (if j % p = b.1 then U j m * x ^ (j / p) else 0) ∂(μ a b)) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1), L n i * M i j * U j m := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      ∑ a : Fin q, ∑ b : Fin p, ∑ j ∈ Finset.range (m + 1),
          ∫ x in Δ, (if i % q = a.1 then L n i * x ^ (i / q) else 0) *
            (if j % p = b.1 then U j m * x ^ (j / p) else 0) ∂(μ a b)
        = ∑ a : Fin q, ∑ j ∈ Finset.range (m + 1), ∑ b : Fin p,
            ∫ x in Δ, (if i % q = a.1 then L n i * x ^ (i / q) else 0) *
               (if j % p = b.1 then U j m * x ^ (j / p) else 0) ∂(μ a b) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ j ∈ Finset.range (m + 1), ∑ a : Fin q, ∑ b : Fin p,
            ∫ x in Δ, (if i % q = a.1 then L n i * x ^ (i / q) else 0) *
              (if j % p = b.1 then U j m * x ^ (j / p) else 0) ∂(μ a b) := Finset.sum_comm
      _ = ∑ j ∈ Finset.range (m + 1), L n i * M i j * U j m := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single ⟨i % q, Nat.mod_lt i hq⟩]
          · rw [Finset.sum_eq_single ⟨j % p, Nat.mod_lt j hp⟩]
            · simp only [↓reduceIte]
              have hconst : (fun x : ℝ ↦ (L n i * x ^ (i / q)) * (U j m * x ^ (j / p))) =
                  fun x : ℝ ↦ (L n i * U j m) * x ^ (i / q + j / p) := by
                ext x; rw [pow_add]; ring
              rw [hconst, integral_const_mul, hM_eq, momentMatrix_apply]; ring
            · intro b _ hb; simp [show j % p ≠ b.1 from fun heq ↦ hb (Fin.ext heq.symm)]
            · simp
          · intro a _ ha
            exact Finset.sum_eq_zero fun b _ ↦ by
              simp [show i % q ≠ a.1 from fun heq ↦ ha (Fin.ext heq.symm)]
          · simp
  calc
    ∑ a : Fin q, ∑ b : Fin p, ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        ∫ x in Δ, (if i % q = a.1 then L n i * x ^ (i / q) else 0) *
          (if j % p = b.1 then U j m * x ^ (j / p) else 0) ∂(μ a b)
      = ∑ a : Fin q, ∑ i ∈ Finset.range (n + 1), ∑ b : Fin p, ∑ j ∈ Finset.range (m + 1),
          ∫ x in Δ, (if i % q = a.1 then L n i * x ^ (i / q) else 0) *
            (if j % p = b.1 then U j m * x ^ (j / p) else 0) ∂(μ a b) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i ∈ Finset.range (n + 1), ∑ a : Fin q, ∑ b : Fin p, ∑ j ∈ Finset.range (m + 1),
          ∫ x in Δ, (if i % q = a.1 then L n i * x ^ (i / q) else 0) *
            (if j % p = b.1 then U j m * x ^ (j / p) else 0) ∂(μ a b) := Finset.sum_comm
    _ = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1), L n i * M i j * U j m := hswap

/-- Step-line mixed multiple orthogonality for `A_m`:
for `k * q + a.1 < m`, `∑_{b < p} ∫_Δ x^k A_m^{(b)}(x) dμ_{a,b}(x) = 0`. -/
theorem stepPolyA_mixed_orthogonality {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ)
    (hInt : ∀ (a : Fin q) (b : Fin p) (k : ℕ), IntegrableOn (fun x : ℝ ↦ x ^ k) Δ (μ a b))
    {M L U : Matrix ℕ ℕ ℝ} (hM_eq : M = momentMatrix Δ μ hq hp) (hU : IsSemiNonsingUpper U)
    (hGB : M = semiMul (semiLowerInv L) (semiUpperInv U))
    {m k : ℕ} (a : Fin q) (hk : k * q + a.1 < m) :
    ∑ b : Fin p, ∫ x in Δ, x ^ k * (stepPolyA U p b.1 m).eval x ∂(μ a b) = 0 := by
  have hMU : semiMul M U = semiLowerInv L := by
    calc
      semiMul M U = semiMul (semiMul (semiLowerInv L) (semiUpperInv U)) U := by rw [hGB]
      _ = semiMul (semiLowerInv L) (semiMul (semiUpperInv U) U) :=
          semiMul_assoc_of_col _ (semiUpperInv_isSemiNonsingUpper hU).isSemiColFinite
            hU.isSemiColFinite
      _ = semiLowerInv L := by rw [semiUpperInv_semiMul hU, semiMul_one]
  let r : ℕ := k * q + a.1
  have hzero : semiMul M U r m = 0 := by rw [hMU]; exact semiLowerInv_apply_gt L hk
  rw [semiMul_apply_of_isSemiUpperTriangular_right hU.1] at hzero
  have hmod_r : r % q = a.1 := by
    dsimp [r]; rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt a.2]
  have hdiv_r : r / q = k := by
    dsimp [r]; rw [mul_comm k q, Nat.mul_add_div hq, Nat.div_eq_of_lt a.2, add_zero]
  have hInt_term : ∀ (b : Fin p) (j : ℕ),
      IntegrableOn (fun x : ℝ ↦ x ^ k * (if j % p = b.1 then U j m * x ^ (j / p) else 0))
        Δ (μ a b) := by
    intro b j; split_ifs
    · have hmul : (fun x : ℝ ↦ x ^ k * (U j m * x ^ (j / p))) =
          fun x : ℝ ↦ U j m * x ^ (k + j / p) := by ext x; rw [pow_add]; ring
      rw [hmul]; exact (hInt a b (k + j / p)).const_mul (U j m)
    · simp
  have hsum_int : ∀ b : Fin p,
      ∫ x in Δ, x ^ k * (stepPolyA U p b.1 m).eval x ∂(μ a b) =
        ∑ j ∈ Finset.range (m + 1),
          ∫ x in Δ, x ^ k * (if j % p = b.1 then U j m * x ^ (j / p) else 0) ∂(μ a b) := by
    intro b
    have hfun : ∀ x : ℝ, x ^ k * (stepPolyA U p b.1 m).eval x =
        ∑ j ∈ Finset.range (m + 1),
          x ^ k * (if j % p = b.1 then U j m * x ^ (j / p) else 0) := by
      intro x
      rw [stepPolyA_of_lt U b.2, Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> simp
    simp_rw [hfun]; exact integral_finsetSum (Finset.range (m + 1)) fun j _ ↦ hInt_term b j
  simp_rw [hsum_int]; rw [Finset.sum_comm]
  calc
    ∑ j ∈ Finset.range (m + 1),
        ∑ b : Fin p, ∫ x in Δ, x ^ k * (if j % p = b.1 then U j m * x ^ (j / p) else 0) ∂(μ a b)
      = ∑ j ∈ Finset.range (m + 1), M r j * U j m := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single ⟨j % p, Nat.mod_lt j hp⟩]
          · simp only [↓reduceIte]
            have hconst : (fun x : ℝ ↦ x ^ k * (U j m * x ^ (j / p))) =
                fun x : ℝ ↦ U j m * x ^ (k + j / p) := by ext x; rw [pow_add]; ring
            rw [hconst, integral_const_mul, hM_eq, momentMatrix_apply]
            simp only [hmod_r, hdiv_r, mul_comm]
          · intro b _ hb; simp [show j % p ≠ b.1 from fun heq ↦ hb (Fin.ext heq.symm)]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    _ = 0 := hzero

/-- Step-line mixed multiple orthogonality for `B_n`:
for `k * p + b.1 < n`, `∑_{a < q} ∫_Δ B_n^{(a)}(x) x^k dμ_{a,b}(x) = 0`. -/
theorem stepPolyB_mixed_orthogonality {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ)
    (hInt : ∀ (a : Fin q) (b : Fin p) (k : ℕ), IntegrableOn (fun x : ℝ ↦ x ^ k) Δ (μ a b))
    {M L U : Matrix ℕ ℕ ℝ} (hM_eq : M = momentMatrix Δ μ hq hp) (hL : IsSemiLowerUnitriangular L)
    (hGB : M = semiMul (semiLowerInv L) (semiUpperInv U))
    {n k : ℕ} (b : Fin p) (hk : k * p + b.1 < n) :
    ∑ a : Fin q, ∫ x in Δ, (stepPolyB L q n a.1).eval x * x ^ k ∂(μ a b) = 0 := by
  have hLM : semiMul L M = semiUpperInv U := by
    calc
      semiMul L M = semiMul L (semiMul (semiLowerInv L) (semiUpperInv U)) := by rw [hGB]
      _ = semiMul (semiMul L (semiLowerInv L)) (semiUpperInv U) :=
          (semiMul_assoc_of_row _ hL.isSemiRowFinite
            (semiLowerInv_isSemiLowerUnitriangular L).isSemiRowFinite).symm
      _ = semiUpperInv U := by rw [semiMul_semiLowerInv hL, one_semiMul]
  let c : ℕ := k * p + b.1
  have hzero : semiMul L M n c = 0 := by rw [hLM]; exact semiUpperInv_apply_lt U hk
  rw [semiMul_apply_of_isSemiLowerTriangular_left hL.1] at hzero
  have hmod_c : c % p = b.1 := by
    dsimp [c]; rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt b.2]
  have hdiv_c : c / p = k := by
    dsimp [c]; rw [mul_comm k p, Nat.mul_add_div hp, Nat.div_eq_of_lt b.2, add_zero]
  have hInt_term : ∀ (a : Fin q) (i : ℕ),
      IntegrableOn (fun x : ℝ ↦ (if i % q = a.1 then L n i * x ^ (i / q) else 0) * x ^ k)
        Δ (μ a b) := by
    intro a i; split_ifs
    · have hmul : (fun x : ℝ ↦ (L n i * x ^ (i / q)) * x ^ k) =
          fun x : ℝ ↦ L n i * x ^ (i / q + k) := by ext x; rw [pow_add]; ring
      rw [hmul]; exact (hInt a b (i / q + k)).const_mul (L n i)
    · simp
  have hsum_int : ∀ a : Fin q,
      ∫ x in Δ, (stepPolyB L q n a.1).eval x * x ^ k ∂(μ a b) =
        ∑ i ∈ Finset.range (n + 1),
          ∫ x in Δ, (if i % q = a.1 then L n i * x ^ (i / q) else 0) * x ^ k ∂(μ a b) := by
    intro a
    have hfun : ∀ x : ℝ, (stepPolyB L q n a.1).eval x * x ^ k =
        ∑ i ∈ Finset.range (n + 1),
          (if i % q = a.1 then L n i * x ^ (i / q) else 0) * x ^ k := by
      intro x
      rw [stepPolyB_of_lt L a.2, Polynomial.eval_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp
    simp_rw [hfun]; exact integral_finsetSum (Finset.range (n + 1)) fun i _ ↦ hInt_term a i
  simp_rw [hsum_int]; rw [Finset.sum_comm]
  calc
    ∑ i ∈ Finset.range (n + 1),
        ∑ a : Fin q, ∫ x in Δ, (if i % q = a.1 then L n i * x ^ (i / q) else 0) * x ^ k ∂(μ a b)
      = ∑ i ∈ Finset.range (n + 1), L n i * M i c := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single ⟨i % q, Nat.mod_lt i hq⟩]
          · simp only [↓reduceIte]
            have hconst : (fun x : ℝ ↦ (L n i * x ^ (i / q)) * x ^ k) =
                fun x : ℝ ↦ L n i * x ^ (i / q + k) := by ext x; rw [pow_add]; ring
            rw [hconst, integral_const_mul, hM_eq, momentMatrix_apply]; simp only [hmod_c, hdiv_c]
          · intro a _ ha; simp [show i % q ≠ a.1 from fun heq ↦ ha (Fin.ext heq.symm)]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    _ = 0 := hzero

end MomentsStepLine

end Papers.arxiv_2609_07678
