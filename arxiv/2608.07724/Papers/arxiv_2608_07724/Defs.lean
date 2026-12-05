module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioanna Evtushevskaya-Konovalova, Alexander
   Tiskin, "Communication-efficient parallel Bruhat decomposition", arXiv:2608.07724,
   https://arxiv.org/abs/2608.07724. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Communication-Efficient Parallel Bruhat Decomposition

This module defines the algebraic and parallel-computation carriers for the formalization of
Evtushevskaya-Konovalova and Tiskin, *"Communication-efficient parallel Bruhat decomposition"*
(`arXiv:2608.07724`):

## Main definitions

- `IsSubpermutation`: subpermutation matrices (Section 2, Definition 1, `main.tex:64-66`).
- `IsZeroRow`, `IsZeroCol`: zero rows and zero columns of a matrix.
- `IsLEUDecomposition`, `IsLeftRightLEU`, `IsStrongLeftRightLEU`: Malaschonok's normalized
  $LEU$-decomposition $A = L E U$ and its equivalent reduction form $L A U = E$ (Section 2,
  Definition 2, `main.tex:67-70`).
- `IsLiteralZeroRowLEU`: the literal zero-row/column equality variant of Definition 2.
- `IsClassicalBruhat`: classical Bruhat decomposition $A = U_1 P U_2$ (Section 1, `main.tex:47`).
- `antiDiagMatrix`: anti-diagonal reversal permutation matrix $J$ connecting $L (J A) U = P$ to
  classical Bruhat decomposition (`main.tex:50-54`).
- `BSPModel`, `BSPSchedule`: the Bulk Synchronous Parallel (BSP) computation model with
  parameters $(p, g, l)$, superstep computation/communication costs, and sequential/parallel
  composition (Section 3.1, `main.tex:76-104`).
- `IsLowerBanded`, `IsUpperBanded`, `lowerBandTrunc`, `upperBandTrunc`: lower- and upper-banded
  matrices of bandwidth $k$ and bandwidth truncation (Section 5.1, Definition 3,
  `main.tex:512-518`).
- `InStrip`, `InStripHalfOpen`, `IsStripReduced`, `IsStripHalfOpenReduced`: antidiagonal strips
  and strip reduction (Section 5.2, `main.tex:570, 582`).

## Main results

- `isSubpermutation_iff_exists_pequiv`: equivalence between subpermutation matrices and
  `PEquiv.toMatrix`.
- `IsSubpermutation.rank_eq_card_nonzero_rows`: rank of a subpermutation matrix equals the number
  of its nonzero rows.
- `IsSubpermutation.isUnit_iff_exists_permMatrix`: a nonsingular square subpermutation matrix is a
  permutation matrix.
- `isLeftRightLEU_iff_isLEUDecomposition`: equivalence between $L A U = E$ and $A = L^{-1} E U^{-1}$
  preserving triangularity, nonsingularity, and Malaschonok normalization.
- `counterexample_literal_zero_row_LEU`: the rank-1 all-ones $2 \times 2$ matrix has no
  decomposition satisfying the literal zero-row equality of `main.tex:67-70`, while admitting a
  valid normalized `IsLEUDecomposition`.
- `classicalBruhat_of_lau`: reduction from $L (J A) U = P$ to classical Bruhat $A = U_1 P' U_2$.
-/

public section

namespace Papers.arxiv_2608_07724

open Matrix Finset

/-! ### Section 2: Subpermutation Matrices (Definition 1) -/

/-- A matrix `E` is a *subpermutation matrix* if every entry is `0` or `1`, and every row and
every column contains at most one nonzero entry (`main.tex:64-66`, Definition 1). -/
def IsSubpermutation {m n R : Type*} [Zero R] [One R] (E : Matrix m n R) : Prop :=
  (∀ i j, E i j = 0 ∨ E i j = 1) ∧
  (∀ i j₁ j₂, E i j₁ ≠ 0 → E i j₂ ≠ 0 → j₁ = j₂) ∧
  (∀ i₁ i₂ j, E i₁ j ≠ 0 → E i₂ j ≠ 0 → i₁ = i₂)

lemma isSubpermutation_iff {m n R : Type*} [Zero R] [One R] (E : Matrix m n R) :
    IsSubpermutation E ↔
      (∀ i j, E i j = 0 ∨ E i j = 1) ∧
      (∀ i j₁ j₂, E i j₁ ≠ 0 → E i j₂ ≠ 0 → j₁ = j₂) ∧
      (∀ i₁ i₂ j, E i₁ j ≠ 0 → E i₂ j ≠ 0 → i₁ = i₂) :=
  Iff.rfl

lemma IsSubpermutation.entry_eq_zero_or_one {m n R : Type*} [Zero R] [One R]
    {E : Matrix m n R} (hE : IsSubpermutation E) (i : m) (j : n) :
    E i j = 0 ∨ E i j = 1 :=
  hE.1 i j

lemma IsSubpermutation.eq_one_of_ne_zero {m n R : Type*} [Zero R] [One R]
    {E : Matrix m n R} (hE : IsSubpermutation E) {i : m} {j : n} (h : E i j ≠ 0) :
    E i j = 1 :=
  (hE.1 i j).resolve_left h

lemma IsSubpermutation.row_unique {m n R : Type*} [Zero R] [One R]
    {E : Matrix m n R} (hE : IsSubpermutation E) {i : m} {j₁ j₂ : n}
    (h₁ : E i j₁ ≠ 0) (h₂ : E i j₂ ≠ 0) : j₁ = j₂ :=
  hE.2.1 i j₁ j₂ h₁ h₂

lemma IsSubpermutation.col_unique {m n R : Type*} [Zero R] [One R]
    {E : Matrix m n R} (hE : IsSubpermutation E) {i₁ i₂ : m} {j : n}
    (h₁ : E i₁ j ≠ 0) (h₂ : E i₂ j ≠ 0) : i₁ = i₂ :=
  hE.2.2 i₁ i₂ j h₁ h₂

lemma IsSubpermutation.transpose {m n R : Type*} [Zero R] [One R]
    {E : Matrix m n R} (hE : IsSubpermutation E) : IsSubpermutation Eᵀ :=
  ⟨fun i j ↦ hE.1 j i, fun i j₁ j₂ h₁ h₂ ↦ hE.2.2 j₁ j₂ i h₁ h₂,
   fun i₁ i₂ j h₁ h₂ ↦ hE.2.1 j i₁ i₂ h₁ h₂⟩

lemma isSubpermutation_zero {m n R : Type*} [Zero R] [One R] :
    IsSubpermutation (0 : Matrix m n R) :=
  ⟨fun _ _ ↦ Or.inl rfl, fun _ _ _ h ↦ (h rfl).elim, fun _ _ _ h ↦ (h rfl).elim⟩

lemma isSubpermutation_one {n R : Type*} [DecidableEq n] [Zero R] [One R] :
    IsSubpermutation (1 : Matrix n n R) := by
  refine ⟨fun i j ↦ ?_, fun i j₁ j₂ h₁ h₂ ↦ ?_, fun i₁ i₂ j h₁ h₂ ↦ ?_⟩
  · by_cases h : i = j
    · subst h; right; simp
    · left; simp [Matrix.one_apply_ne h]
  · have h1 : i = j₁ := by
      by_contra hne; exact h₁ (Matrix.one_apply_ne hne)
    have h2 : i = j₂ := by
      by_contra hne; exact h₂ (Matrix.one_apply_ne hne)
    exact h1.symm.trans h2
  · have h1 : i₁ = j := by
      by_contra hne; exact h₁ (Matrix.one_apply_ne hne)
    have h2 : i₂ = j := by
      by_contra hne; exact h₂ (Matrix.one_apply_ne hne)
    exact h1.trans h2.symm

lemma isSubpermutation_toMatrix {m n R : Type*} [DecidableEq n] [Zero R] [One R]
    (f : m ≃. n) : IsSubpermutation (f.toMatrix : Matrix m n R) := by
  refine ⟨fun i j ↦ ?_, fun i j₁ j₂ h₁ h₂ ↦ ?_, fun i₁ i₂ j h₁ h₂ ↦ ?_⟩
  · simp only [PEquiv.toMatrix_apply]
    split_ifs <;> simp
  · simp only [PEquiv.toMatrix_apply] at h₁ h₂
    have hj₁ : j₁ ∈ f i := by by_contra h; exact h₁ (by simp [h])
    have hj₂ : j₂ ∈ f i := by by_contra h; exact h₂ (by simp [h])
    exact Option.mem_unique hj₁ hj₂
  · simp only [PEquiv.toMatrix_apply] at h₁ h₂
    have hi₁ : j ∈ f i₁ := by by_contra h; exact h₁ (by simp [h])
    have hi₂ : j ∈ f i₂ := by by_contra h; exact h₂ (by simp [h])
    exact f.inj hi₁ hi₂

lemma isSubpermutation_permMatrix {n R : Type*} [DecidableEq n] [Zero R] [One R]
    (σ : Equiv.Perm n) : IsSubpermutation (σ.permMatrix R) :=
  isSubpermutation_toMatrix σ.toPEquiv

/-- Every subpermutation matrix arises from a partial equivalence `PEquiv.toMatrix` (canonical
characterization connecting Definition 1 to Mathlib's `PEquiv`). -/
theorem isSubpermutation_iff_exists_pequiv {m n R : Type*}
    [DecidableEq n] [Zero R] [One R] (E : Matrix m n R) :
    IsSubpermutation E ↔ ∃ f : m ≃. n, E = f.toMatrix := by
  classical
  constructor
  · intro hE
    let toFun : m → Option n := fun i ↦
      if h : ∃ j : n, E i j ≠ 0 then some (Classical.choose h) else none
    let invFun : n → Option m := fun j ↦
      if h : ∃ i : m, E i j ≠ 0 then some (Classical.choose h) else none
    have hinv : ∀ (a : m) (b : n), invFun b = some a ↔ toFun a = some b := by
      intro a b
      simp only [toFun, invFun]
      constructor
      · intro h
        split_ifs at h with hex
        · have ha : Classical.choose hex = a := Option.some.inj h
          have hne : E a b ≠ 0 := ha ▸ Classical.choose_spec hex
          have hex' : ∃ j : n, E a j ≠ 0 := ⟨b, hne⟩
          simp only [hex', ↓reduceDIte, Option.some.injEq]
          exact hE.row_unique (Classical.choose_spec hex') hne
      · intro h
        split_ifs at h with hex
        · have hb : Classical.choose hex = b := Option.some.inj h
          have hne : E a b ≠ 0 := hb ▸ Classical.choose_spec hex
          have hex' : ∃ i : m, E i b ≠ 0 := ⟨a, hne⟩
          simp only [hex', ↓reduceDIte, Option.some.injEq]
          exact hE.col_unique (Classical.choose_spec hex') hne
    refine ⟨⟨toFun, invFun, hinv⟩, ?_⟩
    ext i j
    rw [PEquiv.toMatrix_apply]
    change E i j = if toFun i = some j then 1 else 0
    simp only [toFun]
    by_cases hex : ∃ j' : n, E i j' ≠ 0
    · simp only [hex, ↓reduceDIte, Option.some.injEq]
      by_cases hj : Classical.choose hex = j
      · simp only [hj, ↓reduceIte]
        exact hE.eq_one_of_ne_zero (hj ▸ Classical.choose_spec hex)
      · simp only [hj, ↓reduceIte]
        by_contra hne
        exact hj (hE.row_unique (Classical.choose_spec hex) hne)
    · simp only [hex, ↓reduceDIte, reduceCtorEq, ↓reduceIte]
      by_contra hne
      exact hex ⟨j, hne⟩
  · rintro ⟨f, rfl⟩
    exact isSubpermutation_toMatrix f

/-- Off-diagonal entries of `E * Eᵀ` vanish for any subpermutation matrix `E`. -/
theorem IsSubpermutation.mul_transpose_apply_of_ne {m n R : Type*} [Fintype n] [Semiring R]
    {E : Matrix m n R} (hE : IsSubpermutation E) {i k : m} (hik : i ≠ k) :
    (E * Eᵀ) i k = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases h1 : E i j = 0
  · simp [h1]
  · by_cases h2 : E k j = 0
    · simp [Matrix.transpose_apply, h2]
    · exact (hik (hE.col_unique h1 h2)).elim

/-- Diagonal entry `(i, i)` of `E * Eᵀ` equals `1` if row `i` of `E` is nonzero. -/
theorem IsSubpermutation.mul_transpose_apply_self_of_exists {m n R : Type*} [Fintype n]
    [Semiring R] {E : Matrix m n R} (hE : IsSubpermutation E) {i : m}
    (hi : ∃ j, E i j ≠ 0) : (E * Eᵀ) i i = 1 := by
  rcases hi with ⟨j₀, hj₀⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single j₀]
  · simp [Matrix.transpose_apply, hE.eq_one_of_ne_zero hj₀]
  · intro j _ hjne
    have h0 : E i j = 0 := by
      by_contra hne
      exact hjne (hE.row_unique hne hj₀)
    simp [h0]
  · intro hmem; exact (hmem (Finset.mem_univ j₀)).elim

/-- Diagonal entry `(i, i)` of `E * Eᵀ` equals `0` if row `i` of `E` is zero. -/
theorem IsSubpermutation.mul_transpose_apply_self_of_zero {m n R : Type*} [Fintype n]
    [Semiring R] {E : Matrix m n R} {i : m} (hi : ∀ j, E i j = 0) :
    (E * Eᵀ) i i = 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun j _ ↦ by simp [hi j]

/-- Off-diagonal entries of `Eᵀ * E` vanish for any subpermutation matrix `E`. -/
theorem IsSubpermutation.transpose_mul_apply_of_ne {m n R : Type*} [Fintype m] [Semiring R]
    {E : Matrix m n R} (hE : IsSubpermutation E) {j l : n} (hjl : j ≠ l) :
    (Eᵀ * E) j l = 0 :=
  hE.transpose.mul_transpose_apply_of_ne hjl

/-- Diagonal entry `(j, j)` of `Eᵀ * E` equals `1` if column `j` of `E` is nonzero. -/
theorem IsSubpermutation.transpose_mul_apply_self_of_exists {m n R : Type*} [Fintype m]
    [Semiring R] {E : Matrix m n R} (hE : IsSubpermutation E) {j : n}
    (hj : ∃ i, E i j ≠ 0) : (Eᵀ * E) j j = 1 :=
  hE.transpose.mul_transpose_apply_self_of_exists hj

/-- Diagonal entry `(j, j)` of `Eᵀ * E` equals `0` if column `j` of `E` is zero. -/
theorem IsSubpermutation.transpose_mul_apply_self_of_zero {m n R : Type*} [Fintype m]
    [Semiring R] {E : Matrix m n R} {j : n} (hj : ∀ i, E i j = 0) :
    (Eᵀ * E) j j = 0 :=
  IsSubpermutation.mul_transpose_apply_self_of_zero (E := Eᵀ) hj

theorem IsSubpermutation.mul_transpose_mul_self {m n R : Type*} [Fintype m] [Fintype n]
    [Semiring R] {E : Matrix m n R} (hE : IsSubpermutation E) :
    E * Eᵀ * E = E := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hij : E i j = 0
  · refine (Finset.sum_eq_zero fun k _ ↦ ?_).trans hij.symm
    by_cases hik : i = k
    · subst hik; simp [hij]
    · rw [hE.mul_transpose_apply_of_ne hik, zero_mul]
  · rw [Finset.sum_eq_single i]
    · rw [hE.mul_transpose_apply_self_of_exists ⟨j, hij⟩, one_mul]
    · intro k _ hki
      rw [hE.mul_transpose_apply_of_ne hki.symm, zero_mul]
    · intro hmem; exact (hmem (Finset.mem_univ i)).elim

/-- A subpermutation matrix `E` over a field has rank equal to the number of its nonzero rows
(equivalently, its nonzero entries). -/
theorem IsSubpermutation.rank_eq_card_nonzero_rows {m n K : Type*} [Fintype m] [Fintype n]
    [Field K] {E : Matrix m n K} (hE : IsSubpermutation E)
    [DecidablePred fun i : m ↦ ∃ j, E i j ≠ 0] :
    E.rank = (Finset.univ.filter fun i : m ↦ ∃ j, E i j ≠ 0).card := by
  classical
  rw [Matrix.rank_eq_finrank_span_row]
  let S : Finset m := Finset.univ.filter fun i : m ↦ ∃ j, E i j ≠ 0
  have hspan : Submodule.span K (Set.range E.row) =
      Submodule.span K (Set.range fun i : S ↦ E.row i.1) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro v ⟨i, rfl⟩
      by_cases hi : ∃ j, E i j ≠ 0
      · exact Submodule.subset_span ⟨⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩, rfl⟩
      · have hrow : E.row i = 0 := by
          ext j; simp only [Matrix.row_apply, Pi.zero_apply]
          by_contra hne; exact hi ⟨j, hne⟩
        rw [hrow]; exact Submodule.zero_mem _
    · apply Submodule.span_mono
      rintro v ⟨i, rfl⟩; exact ⟨i.1, rfl⟩
  rw [hspan]
  have hli : LinearIndependent K (fun i : S ↦ E.row i.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    rcases (Finset.mem_filter.1 i.2).2 with ⟨j, hj⟩
    have hval := congrFun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul,
      Pi.zero_apply] at hval
    rw [Finset.sum_eq_single i] at hval
    · rw [hE.eq_one_of_ne_zero hj, mul_one] at hval
      exact hval
    · intro k _ hki
      have hk0 : E k.1 j = 0 := by
        by_contra hne
        exact hki (Subtype.ext (hE.col_unique hne hj))
      simp [hk0]
    · intro hmem; exact (hmem (Finset.mem_univ i)).elim
  rw [finrank_span_eq_card hli, Fintype.card_coe]

/-- A square subpermutation matrix over a field is invertible if and only if it is a permutation
matrix (`main.tex:284`). -/
theorem IsSubpermutation.isUnit_iff_exists_permMatrix {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] {E : Matrix n n K} (hE : IsSubpermutation E) :
    IsUnit E ↔ ∃ σ : Equiv.Perm n, E = σ.permMatrix K := by
  classical
  constructor
  · intro hunit
    have hrow_ne : ∀ i : n, ∃ j : n, E i j ≠ 0 := by
      intro i
      by_contra hzero
      push Not at hzero
      have hdet : E.det = 0 := Matrix.det_eq_zero_of_row_eq_zero i hzero
      exact (Matrix.isUnit_iff_isUnit_det _).1 hunit |>.ne_zero hdet
    let f : n → n := fun i ↦ Classical.choose (hrow_ne i)
    have hf_spec : ∀ i, E i (f i) ≠ 0 := fun i ↦ Classical.choose_spec (hrow_ne i)
    have hf_inj : Function.Injective f := fun i₁ i₂ heq ↦
      hE.col_unique (hf_spec i₁) (heq ▸ hf_spec i₂)
    let σ : Equiv.Perm n := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf_inj)
    refine ⟨σ, ?_⟩
    ext i j
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq]
    by_cases hij : σ i = j
    · simp only [hij, ↓reduceIte]
      have : f i = j := hij
      exact hE.eq_one_of_ne_zero (this ▸ hf_spec i)
    · simp only [hij, ↓reduceIte]
      by_contra hne
      exact hij (hE.row_unique (hf_spec i) hne)
  · rintro ⟨σ, rfl⟩
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_permutation]
    exact isUnit_iff_ne_zero.2 (by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h])

/-! ### Section 2: Zero Rows/Columns and $LEU$-Decomposition (Definition 2) -/

/-- Row `i` of matrix `A` is identically zero. -/
def IsZeroRow {m n R : Type*} [Zero R] (A : Matrix m n R) (i : m) : Prop :=
  ∀ j, A i j = 0

/-- Column `j` of matrix `A` is identically zero. -/
def IsZeroCol {m n R : Type*} [Zero R] (A : Matrix m n R) (j : n) : Prop :=
  ∀ i, A i j = 0

lemma isZeroRow_iff {m n R : Type*} [Zero R] (A : Matrix m n R) (i : m) :
    IsZeroRow A i ↔ ∀ j, A i j = 0 :=
  Iff.rfl

lemma isZeroCol_iff {m n R : Type*} [Zero R] (A : Matrix m n R) (j : n) :
    IsZeroCol A j ↔ ∀ i, A i j = 0 :=
  Iff.rfl

/-- Normalized $LEU$-decomposition $A = L E U$ of an $n \times n$ matrix `A` over a field `K`
(`main.tex:67-70`, Definition 2, Malaschonok normalization on the zero rows and columns of `E`). -/
def IsLEUDecomposition {n : ℕ} {K : Type*} [Field K]
    (A L E U : Matrix (Fin n) (Fin n) K) : Prop :=
  IsUnit L ∧ L.IsLowerTriangular ∧
  IsUnit U ∧ U.IsUpperTriangular ∧
  IsSubpermutation E ∧
  A = L * E * U ∧
  E.rank = A.rank ∧
  (∀ i, IsZeroRow A i → IsZeroRow E i) ∧
  (∀ j, IsZeroCol A j → IsZeroCol E j) ∧
  (∀ i, IsZeroRow E i → ∀ r, L r i = (1 : Matrix (Fin n) (Fin n) K) r i) ∧
  (∀ j, IsZeroCol E j → ∀ c, U j c = (1 : Matrix (Fin n) (Fin n) K) j c)

/-- Equivalent reduction form $L A U = E$ of the normalized $LEU$-decomposition used throughout
Sections 1, 4, and 5 (`main.tex:52, 131, 200, 282`). -/
def IsLeftRightLEU {n : ℕ} {K : Type*} [Field K]
    (A L E U : Matrix (Fin n) (Fin n) K) : Prop :=
  IsUnit L ∧ L.IsLowerTriangular ∧
  IsUnit U ∧ U.IsUpperTriangular ∧
  IsSubpermutation E ∧
  L * A * U = E ∧
  E.rank = A.rank ∧
  (∀ i, IsZeroRow A i → IsZeroRow E i) ∧
  (∀ j, IsZeroCol A j → IsZeroCol E j) ∧
  (∀ i, IsZeroRow E i → ∀ r, L r i = (1 : Matrix (Fin n) (Fin n) K) r i) ∧
  (∀ j, IsZeroCol E j → ∀ c, U j c = (1 : Matrix (Fin n) (Fin n) K) j c)

/-- Strengthened left-right $LEU$-decomposition additionally keeping row `i` of `L` (for every
zero row `i` of `A`) and column `j` of `U` (for every zero column `j` of `A`) equal to the
identity matrix. -/
def IsStrongLeftRightLEU {n : ℕ} {K : Type*} [Field K]
    (A L E U : Matrix (Fin n) (Fin n) K) : Prop :=
  IsLeftRightLEU A L E U ∧
  (∀ i, IsZeroRow A i → ∀ c, L i c = (1 : Matrix (Fin n) (Fin n) K) i c) ∧
  (∀ j, IsZeroCol A j → ∀ r, U r j = (1 : Matrix (Fin n) (Fin n) K) r j)

lemma isLEUDecomposition_iff {n : ℕ} {K : Type*} [Field K]
    (A L E U : Matrix (Fin n) (Fin n) K) :
    IsLEUDecomposition A L E U ↔
      IsUnit L ∧ L.IsLowerTriangular ∧
      IsUnit U ∧ U.IsUpperTriangular ∧
      IsSubpermutation E ∧
      A = L * E * U ∧
      E.rank = A.rank ∧
      (∀ i, IsZeroRow A i → IsZeroRow E i) ∧
      (∀ j, IsZeroCol A j → IsZeroCol E j) ∧
      (∀ i, IsZeroRow E i → ∀ r, L r i = (1 : Matrix (Fin n) (Fin n) K) r i) ∧
      (∀ j, IsZeroCol E j → ∀ c, U j c = (1 : Matrix (Fin n) (Fin n) K) j c) :=
  Iff.rfl

lemma isLeftRightLEU_iff {n : ℕ} {K : Type*} [Field K]
    (A L E U : Matrix (Fin n) (Fin n) K) :
    IsLeftRightLEU A L E U ↔
      IsUnit L ∧ L.IsLowerTriangular ∧
      IsUnit U ∧ U.IsUpperTriangular ∧
      IsSubpermutation E ∧
      L * A * U = E ∧
      E.rank = A.rank ∧
      (∀ i, IsZeroRow A i → IsZeroRow E i) ∧
      (∀ j, IsZeroCol A j → IsZeroCol E j) ∧
      (∀ i, IsZeroRow E i → ∀ r, L r i = (1 : Matrix (Fin n) (Fin n) K) r i) ∧
      (∀ j, IsZeroCol E j → ∀ c, U j c = (1 : Matrix (Fin n) (Fin n) K) j c) :=
  Iff.rfl

lemma isStrongLeftRightLEU_iff {n : ℕ} {K : Type*} [Field K]
    (A L E U : Matrix (Fin n) (Fin n) K) :
    IsStrongLeftRightLEU A L E U ↔
      IsLeftRightLEU A L E U ∧
      (∀ i, IsZeroRow A i → ∀ c, L i c = (1 : Matrix (Fin n) (Fin n) K) i c) ∧
      (∀ j, IsZeroCol A j → ∀ r, U r j = (1 : Matrix (Fin n) (Fin n) K) r j) :=
  Iff.rfl

/-- The inverse of a nonsingular lower-triangular matrix is lower-triangular. -/
lemma isLowerTriangular_inv {m R : Type*} [Fintype m] [DecidableEq m] [LinearOrder m]
    [CommRing R] {L : Matrix m m R} (hU : IsUnit L) (hL : L.IsLowerTriangular) :
    L⁻¹.IsLowerTriangular := by
  have : Invertible L := Matrix.invertibleOfIsUnitDet _ ((Matrix.isUnit_iff_isUnit_det _).1 hU)
  exact Matrix.blockTriangular_inv_of_blockTriangular hL

/-- The inverse of a nonsingular upper-triangular matrix is upper-triangular. -/
lemma isUpperTriangular_inv {m R : Type*} [Fintype m] [DecidableEq m] [LinearOrder m]
    [CommRing R] {U : Matrix m m R} (hUnit : IsUnit U) (hU : U.IsUpperTriangular) :
    U⁻¹.IsUpperTriangular := by
  have : Invertible U := Matrix.invertibleOfIsUnitDet _ ((Matrix.isUnit_iff_isUnit_det _).1 hUnit)
  exact Matrix.blockTriangular_inv_of_blockTriangular hU

/-- The inverse of a nonsingular matrix is nonsingular. -/
lemma isUnit_inv {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    {A : Matrix m m R} (hA : IsUnit A) : IsUnit A⁻¹ := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).1 hA
  exact isUnit_iff_exists_inv.2 ⟨A, Matrix.nonsing_inv_mul _ hdet⟩

/-- Column `i` of a nonsingular matrix `L` equals column `i` of `1` iff the same holds for
`L⁻¹`. -/
lemma inv_col_eq_one_iff {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    {L : Matrix m m R} (hL : IsUnit L) (i : m) :
    (∀ r, L⁻¹ r i = (1 : Matrix m m R) r i) ↔ ∀ r, L r i = (1 : Matrix m m R) r i := by
  have hdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det _).1 hL
  constructor
  · intro h r
    have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv L hdet) r) i
    rw [Matrix.mul_apply] at hmul
    have hsum : ∑ k : m, L r k * L⁻¹ k i = L r i := by
      rw [Finset.sum_eq_single i]
      · rw [h i, Matrix.one_apply_eq, mul_one]
      · intro k _ hki; rw [h k, Matrix.one_apply_ne hki, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ i)).elim
    exact hsum.symm.trans hmul
  · intro h r
    have hmul := congrFun (congrFun (Matrix.nonsing_inv_mul L hdet) r) i
    rw [Matrix.mul_apply] at hmul
    have hsum : ∑ k : m, L⁻¹ r k * L k i = L⁻¹ r i := by
      rw [Finset.sum_eq_single i]
      · rw [h i, Matrix.one_apply_eq, mul_one]
      · intro k _ hki; rw [h k, Matrix.one_apply_ne hki, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ i)).elim
    exact hsum.symm.trans hmul

/-- Row `j` of a nonsingular matrix `U` equals row `j` of `1` iff the same holds for `U⁻¹`. -/
lemma inv_row_eq_one_iff {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    {U : Matrix m m R} (hU : IsUnit U) (j : m) :
    (∀ c, U⁻¹ j c = (1 : Matrix m m R) j c) ↔ ∀ c, U j c = (1 : Matrix m m R) j c := by
  have hdet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det _).1 hU
  constructor
  · intro h c
    have hmul := congrFun (congrFun (Matrix.nonsing_inv_mul U hdet) j) c
    rw [Matrix.mul_apply] at hmul
    have hsum : ∑ k : m, U⁻¹ j k * U k c = U j c := by
      rw [Finset.sum_eq_single j]
      · rw [h j, Matrix.one_apply_eq, one_mul]
      · intro k _ hkj; rw [h k, Matrix.one_apply_ne hkj.symm, zero_mul]
      · intro hm; exact (hm (Finset.mem_univ j)).elim
    exact hsum.symm.trans hmul
  · intro h c
    have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv U hdet) j) c
    rw [Matrix.mul_apply] at hmul
    have hsum : ∑ k : m, U j k * U⁻¹ k c = U⁻¹ j c := by
      rw [Finset.sum_eq_single j]
      · rw [h j, Matrix.one_apply_eq, one_mul]
      · intro k _ hkj; rw [h k, Matrix.one_apply_ne hkj.symm, zero_mul]
      · intro hm; exact (hm (Finset.mem_univ j)).elim
    exact hsum.symm.trans hmul

/-- Multiplying on the left by a nonsingular lower-triangular matrix and on the right by a
nonsingular upper-triangular matrix preserves rank. -/
lemma rank_mul_left_right_triangular {n : ℕ} {K : Type*} [Field K]
    {A L U : Matrix (Fin n) (Fin n) K}
    (hLu : IsUnit L) (hL : L.IsLowerTriangular)
    (hUu : IsUnit U) (hU : U.IsUpperTriangular) :
    (L * A * U).rank = A.rank := by
  have hLd : ∀ i, L.diag i ≠ 0 :=
    hL.det_ne_zero_iff.1 ((Matrix.isUnit_iff_isUnit_det _).1 hLu).ne_zero
  have hUd : ∀ i, U.diag i ≠ 0 :=
    hU.det_ne_zero_iff.1 ((Matrix.isUnit_iff_isUnit_det _).1 hUu).ne_zero
  have h1 : (L * A * U).rank = (L * A).rank := by
    rw [← Matrix.rank_transpose (L * A * U), Matrix.transpose_mul]
    have hUt : Uᵀ.IsLowerTriangular := fun i j hij ↦ hU hij
    have hUtd : ∀ i, Uᵀ.diag i ≠ 0 := fun i ↦ hUd i
    rw [Matrix.rank_mul_eq_right_of_isLowerTriangular Uᵀ (L * A)ᵀ hUt hUtd,
      Matrix.rank_transpose]
  rw [h1, Matrix.rank_mul_eq_right_of_isLowerTriangular L A hL hLd]

/-- Any zero row of `A` is automatically a zero row of `E` whenever `L * A * U = E` with
nonsingular lower-triangular `L` and subpermutation `E`. -/
theorem isZeroRow_of_leftRightLEU {n : ℕ} {K : Type*} [Field K]
    {A L E U : Matrix (Fin n) (Fin n) K}
    (hLu : IsUnit L) (hL : L.IsLowerTriangular)
    (hE : IsSubpermutation E) (hEq : L * A * U = E)
    {i : Fin n} (hi : IsZeroRow A i) : IsZeroRow E i := by
  have hLdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det _).1 hLu
  have hLinv : L⁻¹.IsLowerTriangular := isLowerTriangular_inv hLu hL
  have hLinv_diag : ∀ k, L⁻¹ k k ≠ 0 :=
    hLinv.det_ne_zero_iff.1 ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_inv hLu)).ne_zero
  have hAU : A * U = L⁻¹ * E := by
    calc A * U = 1 * (A * U) := (Matrix.one_mul _).symm
      _ = (L⁻¹ * L) * (A * U) := by rw [Matrix.nonsing_inv_mul _ hLdet]
      _ = L⁻¹ * (L * A * U) := by simp [Matrix.mul_assoc]
      _ = L⁻¹ * E := by rw [hEq]
  intro j
  by_contra hne
  have h0 : (A * U) i j = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hi k, zero_mul]
  rw [hAU, Matrix.mul_apply] at h0
  rw [Finset.sum_eq_single i] at h0
  · rw [hE.eq_one_of_ne_zero hne, mul_one] at h0
    exact hLinv_diag i h0
  · intro k _ hki
    have hEk : E k j = 0 := by
      by_contra hk
      exact hki (hE.col_unique hk hne)
    simp [hEk]
  · intro hm; exact (hm (Finset.mem_univ i)).elim

/-- Any zero column of `A` is automatically a zero column of `E` whenever `L * A * U = E` with
nonsingular upper-triangular `U` and subpermutation `E`. -/
theorem isZeroCol_of_leftRightLEU {n : ℕ} {K : Type*} [Field K]
    {A L E U : Matrix (Fin n) (Fin n) K}
    (hUu : IsUnit U) (hU : U.IsUpperTriangular)
    (hE : IsSubpermutation E) (hEq : L * A * U = E)
    {j : Fin n} (hj : IsZeroCol A j) : IsZeroCol E j := by
  have hUt : Uᵀ.IsLowerTriangular := fun a b hab ↦ hU hab
  have hUut : IsUnit Uᵀ :=
    (Matrix.isUnit_iff_isUnit_det _).2
      (Matrix.isUnit_det_transpose _ ((Matrix.isUnit_iff_isUnit_det _).1 hUu))
  have hEqT : Uᵀ * Aᵀ * Lᵀ = Eᵀ := by
    calc Uᵀ * Aᵀ * Lᵀ = (L * A * U)ᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Eᵀ := by rw [hEq]
  intro i
  exact isZeroRow_of_leftRightLEU hUut hUt hE.transpose hEqT (fun k ↦ hj k) i

private lemma det_ne_zero_of_isUnit_inv {n : ℕ} {K : Type*} [Field K]
    {M : Matrix (Fin n) (Fin n) K} (hMinv : IsUnit M⁻¹) : M.det ≠ 0 := by
  intro h0
  have hM0 : M⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _ (by simp [h0])
  rw [hM0] at hMinv
  cases n with
  | zero =>
    have : M.det = 1 := by simp
    exact one_ne_zero (this.symm.trans h0)
  | succ m =>
    have hdet0 : (0 : Matrix (Fin (m + 1)) (Fin (m + 1)) K).det = 0 := Matrix.det_zero
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hMinv).ne_zero hdet0

/-- Left-right $LEU$-decomposition $L A U = E$ is equivalent to $A = L^{-1} E U^{-1}$. -/
theorem isLeftRightLEU_iff_isLEUDecomposition {n : ℕ} {K : Type*} [Field K]
    (A L E U : Matrix (Fin n) (Fin n) K) :
    IsLeftRightLEU A L E U ↔ IsLEUDecomposition A L⁻¹ E U⁻¹ := by
  constructor
  · rintro ⟨hLu, hL, hUu, hU, hE, hEq, hrank, hzr, hzc, hLn, hUn⟩
    have hLdet := (Matrix.isUnit_iff_isUnit_det _).1 hLu
    have hUdet := (Matrix.isUnit_iff_isUnit_det _).1 hUu
    have hAeq : A = L⁻¹ * E * U⁻¹ := by
      calc A = (L⁻¹ * L) * A * (U * U⁻¹) := by
              rw [Matrix.nonsing_inv_mul _ hLdet, Matrix.mul_nonsing_inv _ hUdet,
                Matrix.one_mul, Matrix.mul_one]
        _ = L⁻¹ * (L * A * U) * U⁻¹ := by simp [Matrix.mul_assoc]
        _ = L⁻¹ * E * U⁻¹ := by rw [hEq]
    exact ⟨isUnit_inv hLu, isLowerTriangular_inv hLu hL,
      isUnit_inv hUu, isUpperTriangular_inv hUu hU,
      hE, hAeq, hrank, hzr, hzc,
      fun i hi ↦ (inv_col_eq_one_iff hLu i).2 (hLn i hi),
      fun j hj ↦ (inv_row_eq_one_iff hUu j).2 (hUn j hj)⟩
  · rintro ⟨hLinvu, hLinv, hUinvu, hUinv, hE, hAeq, hrank, hzr, hzc, hLn, hUn⟩
    have hLdet_ne : L.det ≠ 0 := det_ne_zero_of_isUnit_inv hLinvu
    have hUdet_ne : U.det ≠ 0 := det_ne_zero_of_isUnit_inv hUinvu
    have hLu : IsUnit L := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hLdet_ne)
    have hUu : IsUnit U := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hUdet_ne)
    have : Invertible L := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 hLdet_ne)
    have : Invertible U := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 hUdet_ne)
    have hL : L.IsLowerTriangular := by
      simpa [Matrix.inv_inv_of_invertible] using isLowerTriangular_inv hLinvu hLinv
    have hU : U.IsUpperTriangular := by
      simpa [Matrix.inv_inv_of_invertible] using isUpperTriangular_inv hUinvu hUinv
    have hEq : L * A * U = E := by
      calc L * A * U = L * (L⁻¹ * E * U⁻¹) * U := by rw [hAeq]
        _ = (L * L⁻¹) * E * (U⁻¹ * U) := by simp [Matrix.mul_assoc]
        _ = E := by
            rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hLdet_ne),
              Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hUdet_ne),
              Matrix.one_mul, Matrix.mul_one]
    exact ⟨hLu, hL, hUu, hU, hE, hEq, hrank, hzr, hzc,
      fun i hi ↦ (inv_col_eq_one_iff hLu i).1 (hLn i hi),
      fun j hj ↦ (inv_row_eq_one_iff hUu j).1 (hUn j hj)⟩

/-- Literal reading of Definition 2 (`main.tex:67-69`) requiring the zero rows and columns of `E`
to be *identical* to the zero rows and columns of `A`. -/
def IsLiteralZeroRowLEU {n : ℕ} {K : Type*} [Field K]
    (A L E U : Matrix (Fin n) (Fin n) K) : Prop :=
  IsLEUDecomposition A L E U ∧
  (∀ i, IsZeroRow E i ↔ IsZeroRow A i) ∧
  (∀ j, IsZeroCol E j ↔ IsZeroCol A j)

/-- Counterexample showing that the literal zero-row/column equality reading of Definition 2
(`main.tex:67-70`) does not hold for every square matrix: the rank-1 all-ones $2 \times 2$ matrix
has no zero rows or columns, yet has rank $1$, so any $2 \times 2$ subpermutation matrix `E` with
`E.rank = A.rank` must have a zero row. -/
theorem counterexample_literal_zero_row_LEU (K : Type*) [Field K] :
    let A : Matrix (Fin 2) (Fin 2) K := Matrix.of fun _ _ ↦ 1
    ¬ ∃ L E U, IsLiteralZeroRowLEU A L E U := by
  intro A
  rintro ⟨L, E, U, ⟨_, _, _, _, hE, _, hrank, _, _, _, _⟩, hzr, _⟩
  have hAnozero : ∀ i : Fin 2, ¬ IsZeroRow A i := by
    intro i hi
    have : (1 : K) = 0 := hi 0
    exact one_ne_zero this
  have hEall : ∀ i : Fin 2, ∃ j : Fin 2, E i j ≠ 0 := by
    intro i
    by_contra h
    push Not at h
    exact hAnozero i ((hzr i).1 h)
  classical
  have hEcard : (Finset.univ.filter fun i : Fin 2 ↦ ∃ j : Fin 2, E i j ≠ 0).card = 2 := by
    rw [Finset.filter_true_of_mem (fun i _ ↦ hEall i), Finset.card_univ, Fintype.card_fin]
  have hErank : E.rank = 2 := by
    rw [hE.rank_eq_card_nonzero_rows, hEcard]
  have hArank_le : A.rank ≤ 1 := by
    rw [Matrix.rank_eq_finrank_span_row]
    have hsub : Submodule.span K (Set.range A.row) ≤
        Submodule.span K {(fun _ : Fin 2 ↦ (1 : K))} := by
      rw [Submodule.span_le]
      rintro v ⟨i, rfl⟩
      exact Submodule.subset_span rfl
    exact (Submodule.finrank_mono hsub).trans (finrank_span_singleton (by
      intro h; exact one_ne_zero (congrFun h 0))).le
  omega

/-- The rank-1 all-ones $2 \times 2$ matrix admits a valid normalized $LEU$-decomposition under
Malaschonok's definition `IsLEUDecomposition`. -/
theorem witness_rankOne_isLEUDecomposition (K : Type*) [Field K] :
    let A : Matrix (Fin 2) (Fin 2) K := Matrix.of fun _ _ ↦ 1
    let L : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦ if j ≤ i then 1 else 0
    let E : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    let U : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦ if i ≤ j then 1 else 0
    IsLEUDecomposition A L E U := by
  intro A L E U
  have hLtri : L.IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    change (if j ≤ i then (1 : K) else 0) = 0
    simp [not_le_of_gt hij']
  have hUtri : U.IsUpperTriangular := by
    intro i j hij
    have hij' : j < i := hij
    change (if i ≤ j then (1 : K) else 0) = 0
    simp [not_le_of_gt hij']
  have hLu : IsUnit L := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular L hLtri]
    have hprod : (∏ i : Fin 2, L i i) = 1 := by simp [L]
    rw [hprod]; exact isUnit_one
  have hUu : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hUtri]
    have hprod : (∏ i : Fin 2, U i i) = 1 := by simp [U]
    rw [hprod]; exact isUnit_one
  have hE : IsSubpermutation E := by
    refine ⟨fun i j ↦ ?_, fun i j₁ j₂ h₁ h₂ ↦ ?_, fun i₁ i₂ j h₁ h₂ ↦ ?_⟩
    · simp only [E, Matrix.of_apply]; split_ifs <;> simp
    · simp only [E, Matrix.of_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
        Classical.not_not] at h₁ h₂
      exact h₁.2.trans h₂.2.symm
    · simp only [E, Matrix.of_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
        Classical.not_not] at h₁ h₂
      exact h₁.1.trans h₂.1.symm
  have hEq : A = L * E * U := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, L, E, U, Matrix.mul_apply, Fin.sum_univ_two]
  have hrank : E.rank = A.rank := by
    rw [hEq, rank_mul_left_right_triangular hLu hLtri hUu hUtri]
  refine ⟨hLu, hLtri, hUu, hUtri, hE, hEq, hrank, ?_, ?_, ?_, ?_⟩
  · intro i hi; exfalso; exact one_ne_zero (hi 0)
  · intro j hj; exfalso; exact one_ne_zero (hj 0)
  · intro i hi r
    fin_cases i
    · exfalso; exact one_ne_zero (hi 0)
    · fin_cases r <;> simp [L]
  · intro j hj c
    fin_cases j
    · exfalso; exact one_ne_zero (hj 0)
    · fin_cases c <;> simp [U]

/-! ### Section 1: Classical Bruhat Decomposition & Reformulation -/

/-- Classical Bruhat decomposition $A = U_1 P U_2$ of a square matrix `A`, where `U₁`, `U₂` are
nonsingular upper-triangular matrices and `P` is a permutation matrix (`main.tex:47`). -/
def IsClassicalBruhat {n : ℕ} {K : Type*} [Field K]
    (A U₁ P U₂ : Matrix (Fin n) (Fin n) K) : Prop :=
  IsUnit U₁ ∧ U₁.IsUpperTriangular ∧
  IsUnit U₂ ∧ U₂.IsUpperTriangular ∧
  (∃ σ : Equiv.Perm (Fin n), P = σ.permMatrix K) ∧
  A = U₁ * P * U₂

lemma isClassicalBruhat_iff {n : ℕ} {K : Type*} [Field K]
    (A U₁ P U₂ : Matrix (Fin n) (Fin n) K) :
    IsClassicalBruhat A U₁ P U₂ ↔
      IsUnit U₁ ∧ U₁.IsUpperTriangular ∧
      IsUnit U₂ ∧ U₂.IsUpperTriangular ∧
      (∃ σ : Equiv.Perm (Fin n), P = σ.permMatrix K) ∧
      A = U₁ * P * U₂ :=
  Iff.rfl

/-- The anti-diagonal reversal permutation matrix $J$ of size $n \times n$
(`J i j = 1` iff `i.rev = j`). -/
def antiDiagMatrix (n : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin n) (Fin n) R :=
  (Fin.revPerm : Equiv.Perm (Fin n)).permMatrix R

lemma antiDiagMatrix_mul_self (n : ℕ) (R : Type*) [Semiring R] :
    antiDiagMatrix n R * antiDiagMatrix n R = 1 := by
  rw [antiDiagMatrix, ← Matrix.permMatrix_mul]
  have hsq : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
    ext i; simp [Fin.revPerm]
  rw [hsq, Matrix.permMatrix_one]

lemma isUnit_antiDiagMatrix (n : ℕ) (R : Type*) [CommRing R] :
    IsUnit (antiDiagMatrix n R) :=
  isUnit_iff_exists_inv.2 ⟨antiDiagMatrix n R, antiDiagMatrix_mul_self n R⟩

/-- Conjugating a lower-triangular matrix by the anti-diagonal reversal matrix $J$ yields an
upper-triangular matrix. -/
lemma isUpperTriangular_antiDiag_mul_lower_mul_antiDiag {n : ℕ} {R : Type*} [Semiring R]
    {L : Matrix (Fin n) (Fin n) R} (hL : L.IsLowerTriangular) :
    (antiDiagMatrix n R * L * antiDiagMatrix n R).IsUpperTriangular := by
  intro i j hij
  have happly : (antiDiagMatrix n R * L * antiDiagMatrix n R) i j = L i.rev j.rev := by
    rw [antiDiagMatrix, Equiv.Perm.permMatrix, Matrix.mul_assoc]
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    simp [Fin.revPerm]
  rw [happly]
  have hrev : i.rev < j.rev := Fin.rev_lt_rev.2 hij
  exact hL hrev

/-- Reformulation from Section 1 (`main.tex:50-54`): given nonsingular lower-triangular `L`,
nonsingular upper-triangular `U`, and permutation `σ` satisfying $L (J A) U = P_\sigma$, the
triple $(J L^{-1} J, J P_\sigma, U^{-1})$ is a classical Bruhat decomposition of `A`. -/
theorem classicalBruhat_of_lau {n : ℕ} {K : Type*} [Field K]
    {A L U : Matrix (Fin n) (Fin n) K} {σ : Equiv.Perm (Fin n)}
    (hLu : IsUnit L) (hL : L.IsLowerTriangular)
    (hUu : IsUnit U) (hU : U.IsUpperTriangular)
    (hEq : L * (antiDiagMatrix n K * A) * U = σ.permMatrix K) :
    IsClassicalBruhat A
      (antiDiagMatrix n K * L⁻¹ * antiDiagMatrix n K)
      ((σ * Fin.revPerm).permMatrix K)
      U⁻¹ := by
  have hLdet := (Matrix.isUnit_iff_isUnit_det _).1 hLu
  have hUdet := (Matrix.isUnit_iff_isUnit_det _).1 hUu
  have hJ : IsUnit (antiDiagMatrix n K) := isUnit_antiDiagMatrix n K
  have hU1u : IsUnit (antiDiagMatrix n K * L⁻¹ * antiDiagMatrix n K) :=
    (hJ.mul (isUnit_inv hLu)).mul hJ
  have hU1t : (antiDiagMatrix n K * L⁻¹ * antiDiagMatrix n K).IsUpperTriangular :=
    isUpperTriangular_antiDiag_mul_lower_mul_antiDiag (isLowerTriangular_inv hLu hL)
  have hU2u : IsUnit U⁻¹ := isUnit_inv hUu
  have hU2t : U⁻¹.IsUpperTriangular := isUpperTriangular_inv hUu hU
  have hA : A = (antiDiagMatrix n K * L⁻¹ * antiDiagMatrix n K) *
      (σ * Fin.revPerm).permMatrix K * U⁻¹ := by
    rw [Matrix.permMatrix_mul]
    have hJA : antiDiagMatrix n K * A = L⁻¹ * σ.permMatrix K * U⁻¹ := by
      calc antiDiagMatrix n K * A
          = (L⁻¹ * L) * (antiDiagMatrix n K * A) * (U * U⁻¹) := by
            rw [Matrix.nonsing_inv_mul _ hLdet, Matrix.mul_nonsing_inv _ hUdet,
              Matrix.one_mul, Matrix.mul_one]
        _ = L⁻¹ * (L * (antiDiagMatrix n K * A) * U) * U⁻¹ := by simp [Matrix.mul_assoc]
        _ = L⁻¹ * σ.permMatrix K * U⁻¹ := by rw [hEq]
    calc A = (antiDiagMatrix n K * antiDiagMatrix n K) * A := by
            rw [antiDiagMatrix_mul_self, Matrix.one_mul]
      _ = antiDiagMatrix n K * (antiDiagMatrix n K * A) := by rw [Matrix.mul_assoc]
      _ = antiDiagMatrix n K * (L⁻¹ * σ.permMatrix K * U⁻¹) := by rw [hJA]
      _ = antiDiagMatrix n K * L⁻¹ * (antiDiagMatrix n K * antiDiagMatrix n K) *
            σ.permMatrix K * U⁻¹ := by
            rw [antiDiagMatrix_mul_self]; simp [Matrix.mul_assoc]
      _ = (antiDiagMatrix n K * L⁻¹ * antiDiagMatrix n K) *
            (Fin.revPerm.permMatrix K * σ.permMatrix K) * U⁻¹ := by
            simp only [antiDiagMatrix, Matrix.mul_assoc]
  exact ⟨hU1u, hU1t, hU2u, hU2t, ⟨σ * Fin.revPerm, rfl⟩, hA⟩

/-! ### Section 3.1: The BSP Model (`main.tex:76-104`) -/

/-- Bulk Synchronous Parallel (BSP) machine parameters $(p, g, l)$ (`main.tex:83`):
`p > 0` processors, bandwidth reciprocal `g ≥ 0`, and barrier synchronization cost `l ≥ 0`. -/
@[ext]
structure BSPModel where
  /-- Number of processors $p$. -/
  p : ℕ
  /-- Positivity of processor count ($p \ge 1$). -/
  hp : 0 < p
  /-- Reciprocal bandwidth parameter $g \ge 0$. -/
  g : ℝ
  /-- Nonnegativity of $g$. -/
  hg : 0 ≤ g
  /-- Synchronization barrier cost $l \ge 0$. -/
  l : ℝ
  /-- Nonnegativity of $l$. -/
  hl : 0 ≤ l

/-- A concrete BSP execution schedule on `p` processors consisting of `supersteps` supersteps,
with local computation cost $W(k, r) \ge 0$ and communication cost $H(k, r) \ge 0$ on processor `r`
at superstep `k` (`main.tex:86-90`). -/
@[ext]
structure BSPSchedule (p : ℕ) where
  /-- Number of supersteps $S$. -/
  supersteps : ℕ
  /-- Local computation cost $W(k, r)$ on processor $r$ during superstep $k$. -/
  compCost : Fin supersteps → Fin p → ℝ
  /-- Communication cost $H(k, r)$ on processor $r$ during superstep $k$. -/
  commCost : Fin supersteps → Fin p → ℝ
  /-- Local computation costs are nonnegative. -/
  compCost_nonneg : ∀ k r, 0 ≤ compCost k r
  /-- Local communication costs are nonnegative. -/
  commCost_nonneg : ∀ k r, 0 ≤ commCost k r

/-- Computation cost $W(k) = \max_r W(k, r)$ at superstep `k` (`main.tex:94`). -/
def BSPSchedule.stepWork {p : ℕ} (hp : 0 < p) (sched : BSPSchedule p)
    (k : Fin sched.supersteps) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hp))
    (fun r : Fin p ↦ sched.compCost k r)

/-- Communication cost $H(k) = \max_r H(k, r)$ at superstep `k` (`main.tex:95`). -/
def BSPSchedule.stepComm {p : ℕ} (hp : 0 < p) (sched : BSPSchedule p)
    (k : Fin sched.supersteps) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hp))
    (fun r : Fin p ↦ sched.commCost k r)

/-- Total computation cost $W = \sum_k W(k)$ across all supersteps. -/
def BSPSchedule.totalWork {p : ℕ} (hp : 0 < p) (sched : BSPSchedule p) : ℝ :=
  ∑ k : Fin sched.supersteps, sched.stepWork hp k

/-- Total communication cost $H = \sum_k H(k)$ across all supersteps. -/
def BSPSchedule.totalComm {p : ℕ} (hp : 0 < p) (sched : BSPSchedule p) : ℝ :=
  ∑ k : Fin sched.supersteps, sched.stepComm hp k

lemma BSPSchedule.totalWork_eq_sum {p : ℕ} (hp : 0 < p) (sched : BSPSchedule p) :
    sched.totalWork hp = ∑ k : Fin sched.supersteps, sched.stepWork hp k := by
  rfl

lemma BSPSchedule.totalComm_eq_sum {p : ℕ} (hp : 0 < p) (sched : BSPSchedule p) :
    sched.totalComm hp = ∑ k : Fin sched.supersteps, sched.stepComm hp k := by
  rfl

/-- Total BSP cost $\sum_k (W(k) + g \cdot H(k) + l)$ (`main.tex:100`). -/
def BSPSchedule.totalCost (M : BSPModel) (sched : BSPSchedule M.p) : ℝ :=
  ∑ k : Fin sched.supersteps, (sched.stepWork M.hp k + M.g * sched.stepComm M.hp k + M.l)

lemma BSPSchedule.stepWork_nonneg {p : ℕ} (hp : 0 < p) (sched : BSPSchedule p)
    (k : Fin sched.supersteps) : 0 ≤ sched.stepWork hp k := by
  let r0 : Fin p := ⟨0, hp⟩
  exact (sched.compCost_nonneg k r0).trans
    (Finset.le_sup' (f := fun r : Fin p ↦ sched.compCost k r) (Finset.mem_univ r0))

lemma BSPSchedule.stepComm_nonneg {p : ℕ} (hp : 0 < p) (sched : BSPSchedule p)
    (k : Fin sched.supersteps) : 0 ≤ sched.stepComm hp k := by
  let r0 : Fin p := ⟨0, hp⟩
  exact (sched.commCost_nonneg k r0).trans
    (Finset.le_sup' (f := fun r : Fin p ↦ sched.commCost k r) (Finset.mem_univ r0))

lemma BSPSchedule.stepWork_le {p : ℕ} (hp : 0 < p) (sched : BSPSchedule p)
    (k : Fin sched.supersteps) {B : ℝ} (hB : ∀ r, sched.compCost k r ≤ B) :
    sched.stepWork hp k ≤ B :=
  Finset.sup'_le _ _ fun r _ ↦ hB r

lemma BSPSchedule.stepComm_le {p : ℕ} (hp : 0 < p) (sched : BSPSchedule p)
    (k : Fin sched.supersteps) {B : ℝ} (hB : ∀ r, sched.commCost k r ≤ B) :
    sched.stepComm hp k ≤ B :=
  Finset.sup'_le _ _ fun r _ ↦ hB r

lemma BSPSchedule.le_stepWork {p : ℕ} (hp : 0 < p) (sched : BSPSchedule p)
    (k : Fin sched.supersteps) (r : Fin p) :
    sched.compCost k r ≤ sched.stepWork hp k :=
  Finset.le_sup' (f := fun r : Fin p ↦ sched.compCost k r) (Finset.mem_univ r)

lemma BSPSchedule.le_stepComm {p : ℕ} (hp : 0 < p) (sched : BSPSchedule p)
    (k : Fin sched.supersteps) (r : Fin p) :
    sched.commCost k r ≤ sched.stepComm hp k :=
  Finset.le_sup' (f := fun r : Fin p ↦ sched.commCost k r) (Finset.mem_univ r)

lemma BSPSchedule.totalWork_nonneg {p : ℕ} (hp : 0 < p) (sched : BSPSchedule p) :
    0 ≤ sched.totalWork hp :=
  Finset.sum_nonneg fun k _ ↦ sched.stepWork_nonneg hp k

lemma BSPSchedule.totalComm_nonneg {p : ℕ} (hp : 0 < p) (sched : BSPSchedule p) :
    0 ≤ sched.totalComm hp :=
  Finset.sum_nonneg fun k _ ↦ sched.stepComm_nonneg hp k

/-- Total BSP cost decomposes linearly into `totalWork + g * totalComm + l * supersteps`. -/
theorem BSPSchedule.totalCost_eq (M : BSPModel) (sched : BSPSchedule M.p) :
    sched.totalCost M =
      sched.totalWork M.hp + M.g * sched.totalComm M.hp + M.l * (sched.supersteps : ℝ) := by
  simp only [BSPSchedule.totalCost, BSPSchedule.totalWork, BSPSchedule.totalComm,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_comm (sched.supersteps : ℝ) M.l]

/-- Single-superstep BSP schedule with explicit per-processor costs. -/
@[expose] def BSPSchedule.single (p : ℕ) (w h : Fin p → ℝ)
    (hw : ∀ r, 0 ≤ w r) (hh : ∀ r, 0 ≤ h r) : BSPSchedule p where
  supersteps := 1
  compCost := fun _ r ↦ w r
  commCost := fun _ r ↦ h r
  compCost_nonneg := fun _ r ↦ hw r
  commCost_nonneg := fun _ r ↦ hh r

lemma BSPSchedule.supersteps_single (p : ℕ) (w h : Fin p → ℝ)
    (hw : ∀ r, 0 ≤ w r) (hh : ∀ r, 0 ≤ h r) :
    (BSPSchedule.single p w h hw hh).supersteps = 1 :=
  rfl

/-- Sequential composition of two BSP schedules on the same `p` processors. -/
@[expose] def BSPSchedule.append {p : ℕ} (s₁ s₂ : BSPSchedule p) : BSPSchedule p where
  supersteps := s₁.supersteps + s₂.supersteps
  compCost := fun k r ↦
    if h : k.val < s₁.supersteps then s₁.compCost ⟨k.val, h⟩ r
    else s₂.compCost ⟨k.val - s₁.supersteps, by omega⟩ r
  commCost := fun k r ↦
    if h : k.val < s₁.supersteps then s₁.commCost ⟨k.val, h⟩ r
    else s₂.commCost ⟨k.val - s₁.supersteps, by omega⟩ r
  compCost_nonneg := fun k r ↦ by
    split_ifs with h
    · exact s₁.compCost_nonneg _ r
    · exact s₂.compCost_nonneg _ r
  commCost_nonneg := fun k r ↦ by
    split_ifs with h
    · exact s₁.commCost_nonneg _ r
    · exact s₂.commCost_nonneg _ r

lemma BSPSchedule.supersteps_append {p : ℕ} (s₁ s₂ : BSPSchedule p) :
    (s₁.append s₂).supersteps = s₁.supersteps + s₂.supersteps :=
  rfl

theorem BSPSchedule.totalWork_append {p : ℕ} (hp : 0 < p) (s₁ s₂ : BSPSchedule p) :
    (s₁.append s₂).totalWork hp = s₁.totalWork hp + s₂.totalWork hp := by
  let f : Fin (s₁.supersteps + s₂.supersteps) → ℝ := fun k ↦ (s₁.append s₂).stepWork hp k
  change (∑ k : Fin (s₁.supersteps + s₂.supersteps), f k) = s₁.totalWork hp + s₂.totalWork hp
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [f, BSPSchedule.stepWork, BSPSchedule.append]
    congr 1; ext r; simp [Fin.castAdd]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [f, BSPSchedule.stepWork, BSPSchedule.append]
    congr 1; ext r
    have hnot : ¬ (s₁.supersteps + k.val < s₁.supersteps) := by omega
    simp [Fin.natAdd, hnot]

theorem BSPSchedule.totalComm_append {p : ℕ} (hp : 0 < p) (s₁ s₂ : BSPSchedule p) :
    (s₁.append s₂).totalComm hp = s₁.totalComm hp + s₂.totalComm hp := by
  let f : Fin (s₁.supersteps + s₂.supersteps) → ℝ := fun k ↦ (s₁.append s₂).stepComm hp k
  change (∑ k : Fin (s₁.supersteps + s₂.supersteps), f k) = s₁.totalComm hp + s₂.totalComm hp
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [f, BSPSchedule.stepComm, BSPSchedule.append]
    congr 1; ext r; simp [Fin.castAdd]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [f, BSPSchedule.stepComm, BSPSchedule.append]
    congr 1; ext r
    have hnot : ¬ (s₁.supersteps + k.val < s₁.supersteps) := by omega
    simp [Fin.natAdd, hnot]

/-- Parallel composition of two BSP schedules executing simultaneously on disjoint processor
groups of sizes `p₁` and `p₂` (`p₁ + p₂` total processors), padding the shorter schedule with idle
supersteps (used in Section 4.2 to run the two off-diagonal recursive calls in parallel). -/
@[expose] def BSPSchedule.parSplit {p₁ p₂ : ℕ} (s₁ : BSPSchedule p₁) (s₂ : BSPSchedule p₂) :
    BSPSchedule (p₁ + p₂) where
  supersteps := max s₁.supersteps s₂.supersteps
  compCost := fun k r ↦
    if hr : r.val < p₁ then
      if hk : k.val < s₁.supersteps then s₁.compCost ⟨k.val, hk⟩ ⟨r.val, hr⟩ else 0
    else
      if hk : k.val < s₂.supersteps then s₂.compCost ⟨k.val, hk⟩ ⟨r.val - p₁, by omega⟩ else 0
  commCost := fun k r ↦
    if hr : r.val < p₁ then
      if hk : k.val < s₁.supersteps then s₁.commCost ⟨k.val, hk⟩ ⟨r.val, hr⟩ else 0
    else
      if hk : k.val < s₂.supersteps then s₂.commCost ⟨k.val, hk⟩ ⟨r.val - p₁, by omega⟩ else 0
  compCost_nonneg := fun k r ↦ by
    split_ifs
    · exact s₁.compCost_nonneg _ _
    · exact le_rfl
    · exact s₂.compCost_nonneg _ _
    · exact le_rfl
  commCost_nonneg := fun k r ↦ by
    split_ifs
    · exact s₁.commCost_nonneg _ _
    · exact le_rfl
    · exact s₂.commCost_nonneg _ _
    · exact le_rfl

lemma BSPSchedule.supersteps_parSplit {p₁ p₂ : ℕ} (s₁ : BSPSchedule p₁) (s₂ : BSPSchedule p₂) :
    (s₁.parSplit s₂).supersteps = max s₁.supersteps s₂.supersteps :=
  rfl

private lemma sum_fin_dite_le (m N : ℕ) (hN : m ≤ N) (f : Fin m → ℝ) :
    (∑ k : Fin N, if hk : k.val < m then f ⟨k.val, hk⟩ else 0) = ∑ k : Fin m, f k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [Fin.sum_univ_add]
  have h1 : (∑ k : Fin m, if hk : (Fin.castAdd d k).val < m then f ⟨_, hk⟩ else 0) =
      ∑ k : Fin m, f k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Fin.castAdd]
  have h2 : (∑ k : Fin d, if hk : (Fin.natAdd m k).val < m then f ⟨_, hk⟩ else 0) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hnot : ¬ (m + k.val < m) := by omega
    simp [Fin.natAdd, hnot]
  rw [h1, h2, add_zero]

/-- Step-wise work of two schedules run in parallel on disjoint processor groups is at most the
maximum of their step-wise works. -/
theorem BSPSchedule.stepWork_parSplit_le_max {p₁ p₂ : ℕ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (s₁ : BSPSchedule p₁) (s₂ : BSPSchedule p₂) (k : Fin (s₁.parSplit s₂).supersteps) :
    (s₁.parSplit s₂).stepWork (Nat.add_pos_left hp₁ p₂) k ≤
      max (if hk : k.val < s₁.supersteps then s₁.stepWork hp₁ ⟨k.val, hk⟩ else 0)
          (if hk : k.val < s₂.supersteps then s₂.stepWork hp₂ ⟨k.val, hk⟩ else 0) := by
  apply BSPSchedule.stepWork_le
  intro r
  dsimp only [BSPSchedule.parSplit]
  by_cases hr : r.val < p₁
  · simp only [hr, ↓reduceDIte]
    by_cases hk₁ : k.val < s₁.supersteps
    · simp only [hk₁, ↓reduceDIte]
      exact le_trans (s₁.le_stepWork hp₁ ⟨k.val, hk₁⟩ ⟨r.val, hr⟩) (le_max_left _ _)
    · simp only [hk₁, ↓reduceDIte]
      exact le_max_left _ _
  · simp only [hr, ↓reduceDIte]
    by_cases hk₂ : k.val < s₂.supersteps
    · simp only [hk₂, ↓reduceDIte]
      exact le_trans (s₂.le_stepWork hp₂ ⟨k.val, hk₂⟩ ⟨r.val - p₁, by omega⟩) (le_max_right _ _)
    · simp only [hk₂, ↓reduceDIte]
      exact le_max_right _ _

/-- Step-wise communication of two schedules run in parallel on disjoint processor groups is at
most the maximum of their step-wise communication costs. -/
theorem BSPSchedule.stepComm_parSplit_le_max {p₁ p₂ : ℕ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (s₁ : BSPSchedule p₁) (s₂ : BSPSchedule p₂) (k : Fin (s₁.parSplit s₂).supersteps) :
    (s₁.parSplit s₂).stepComm (Nat.add_pos_left hp₁ p₂) k ≤
      max (if hk : k.val < s₁.supersteps then s₁.stepComm hp₁ ⟨k.val, hk⟩ else 0)
          (if hk : k.val < s₂.supersteps then s₂.stepComm hp₂ ⟨k.val, hk⟩ else 0) := by
  apply BSPSchedule.stepComm_le
  intro r
  dsimp only [BSPSchedule.parSplit]
  by_cases hr : r.val < p₁
  · simp only [hr, ↓reduceDIte]
    by_cases hk₁ : k.val < s₁.supersteps
    · simp only [hk₁, ↓reduceDIte]
      exact le_trans (s₁.le_stepComm hp₁ ⟨k.val, hk₁⟩ ⟨r.val, hr⟩) (le_max_left _ _)
    · simp only [hk₁, ↓reduceDIte]
      exact le_max_left _ _
  · simp only [hr, ↓reduceDIte]
    by_cases hk₂ : k.val < s₂.supersteps
    · simp only [hk₂, ↓reduceDIte]
      exact le_trans (s₂.le_stepComm hp₂ ⟨k.val, hk₂⟩ ⟨r.val - p₁, by omega⟩) (le_max_right _ _)
    · simp only [hk₂, ↓reduceDIte]
      exact le_max_right _ _

/-- Total work of two schedules run in parallel on disjoint processor groups is bounded by the
sum of their total works. -/
theorem BSPSchedule.totalWork_parSplit_le_add {p₁ p₂ : ℕ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (s₁ : BSPSchedule p₁) (s₂ : BSPSchedule p₂) :
    (s₁.parSplit s₂).totalWork (Nat.add_pos_left hp₁ p₂) ≤
      s₁.totalWork hp₁ + s₂.totalWork hp₂ := by
  let hp : 0 < p₁ + p₂ := Nat.add_pos_left hp₁ p₂
  have h1 : ∀ k : Fin (s₁.parSplit s₂).supersteps,
      (s₁.parSplit s₂).stepWork hp k ≤
        (if hk : k.val < s₁.supersteps then s₁.stepWork hp₁ ⟨k.val, hk⟩ else 0) +
        (if hk : k.val < s₂.supersteps then s₂.stepWork hp₂ ⟨k.val, hk⟩ else 0) := by
    intro k
    have hmax := BSPSchedule.stepWork_parSplit_le_max hp₁ hp₂ s₁ s₂ k
    have ha : 0 ≤ (if hk : k.val < s₁.supersteps then s₁.stepWork hp₁ ⟨k.val, hk⟩ else 0) := by
      split_ifs with hk
      · exact s₁.stepWork_nonneg hp₁ _
      · exact le_rfl
    have hb : 0 ≤ (if hk : k.val < s₂.supersteps then s₂.stepWork hp₂ ⟨k.val, hk⟩ else 0) := by
      split_ifs with hk
      · exact s₂.stepWork_nonneg hp₂ _
      · exact le_rfl
    exact hmax.trans (max_le (le_add_of_nonneg_right hb) (le_add_of_nonneg_left ha))
  calc (s₁.parSplit s₂).totalWork hp
      ≤ ∑ k : Fin (s₁.parSplit s₂).supersteps,
          ((if hk : k.val < s₁.supersteps then s₁.stepWork hp₁ ⟨k.val, hk⟩ else 0) +
           (if hk : k.val < s₂.supersteps then s₂.stepWork hp₂ ⟨k.val, hk⟩ else 0)) :=
        Finset.sum_le_sum fun k _ ↦ h1 k
    _ = (∑ k : Fin (max s₁.supersteps s₂.supersteps),
          if hk : k.val < s₁.supersteps then s₁.stepWork hp₁ ⟨k.val, hk⟩ else 0) +
        (∑ k : Fin (max s₁.supersteps s₂.supersteps),
          if hk : k.val < s₂.supersteps then s₂.stepWork hp₂ ⟨k.val, hk⟩ else 0) :=
        Finset.sum_add_distrib
    _ = s₁.totalWork hp₁ + s₂.totalWork hp₂ := by
        rw [sum_fin_dite_le _ _ (le_max_left _ _), sum_fin_dite_le _ _ (le_max_right _ _)]
        rfl

/-- Total work of two identical schedules run in parallel on two equal processor groups is at most
the total work of one copy. -/
theorem BSPSchedule.totalWork_parSplit_self {p : ℕ} (hp : 0 < p) (s : BSPSchedule p) :
    (s.parSplit s).totalWork (Nat.add_pos_left hp p) ≤ s.totalWork hp := by
  calc (s.parSplit s).totalWork (Nat.add_pos_left hp p)
      ≤ ∑ k : Fin (max s.supersteps s.supersteps),
          max (if hk : k.val < s.supersteps then s.stepWork hp ⟨k.val, hk⟩ else 0)
              (if hk : k.val < s.supersteps then s.stepWork hp ⟨k.val, hk⟩ else 0) :=
        Finset.sum_le_sum fun k _ ↦ BSPSchedule.stepWork_parSplit_le_max hp hp s s k
    _ = ∑ k : Fin (max s.supersteps s.supersteps),
          if hk : k.val < s.supersteps then s.stepWork hp ⟨k.val, hk⟩ else 0 := by
        simp only [max_self]
    _ = s.totalWork hp :=
        sum_fin_dite_le s.supersteps (max s.supersteps s.supersteps) (le_max_left _ _)
          (s.stepWork hp)

/-- Total communication of two identical schedules run in parallel on two equal processor groups
is at most the total communication of one copy. -/
theorem BSPSchedule.totalComm_parSplit_self {p : ℕ} (hp : 0 < p) (s : BSPSchedule p) :
    (s.parSplit s).totalComm (Nat.add_pos_left hp p) ≤ s.totalComm hp := by
  calc (s.parSplit s).totalComm (Nat.add_pos_left hp p)
      ≤ ∑ k : Fin (max s.supersteps s.supersteps),
          max (if hk : k.val < s.supersteps then s.stepComm hp ⟨k.val, hk⟩ else 0)
              (if hk : k.val < s.supersteps then s.stepComm hp ⟨k.val, hk⟩ else 0) :=
        Finset.sum_le_sum fun k _ ↦ BSPSchedule.stepComm_parSplit_le_max hp hp s s k
    _ = ∑ k : Fin (max s.supersteps s.supersteps),
          if hk : k.val < s.supersteps then s.stepComm hp ⟨k.val, hk⟩ else 0 := by
        simp only [max_self]
    _ = s.totalComm hp :=
        sum_fin_dite_le s.supersteps (max s.supersteps s.supersteps) (le_max_left _ _)
          (s.stepComm hp)

/-! ### Section 5.1 & 5.2: Banded Matrices and Antidiagonal Strips -/

/-- A square matrix `A` is *lower banded of bandwidth `k`* if `A i j ≠ 0 → 0 ≤ i - j ≤ k`
(`main.tex:512-516`, Definition 3). -/
def IsLowerBanded {n : ℕ} {R : Type*} [Zero R] (k : ℕ) (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, A i j ≠ 0 → j.val ≤ i.val ∧ i.val - j.val ≤ k

/-- A square matrix `A` is *upper banded of bandwidth `k`* if `A i j ≠ 0 → 0 ≤ j - i ≤ k`
(`main.tex:517`, Definition 3). -/
def IsUpperBanded {n : ℕ} {R : Type*} [Zero R] (k : ℕ) (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, A i j ≠ 0 → i.val ≤ j.val ∧ j.val - i.val ≤ k

lemma isLowerBanded_iff {n : ℕ} {R : Type*} [Zero R] (k : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    IsLowerBanded k A ↔ ∀ i j : Fin n, A i j ≠ 0 → j.val ≤ i.val ∧ i.val - j.val ≤ k :=
  Iff.rfl

lemma isUpperBanded_iff {n : ℕ} {R : Type*} [Zero R] (k : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    IsUpperBanded k A ↔ ∀ i j : Fin n, A i j ≠ 0 → i.val ≤ j.val ∧ j.val - i.val ≤ k :=
  Iff.rfl

lemma isUpperBanded_iff_transpose_isLowerBanded {n : ℕ} {R : Type*} [Zero R] (k : ℕ)
    (A : Matrix (Fin n) (Fin n) R) :
    IsUpperBanded k A ↔ IsLowerBanded k Aᵀ :=
  ⟨fun h i j hij ↦ h j i hij, fun h i j hij ↦ h j i hij⟩

lemma IsLowerBanded.isLowerTriangular {n : ℕ} {R : Type*} [Zero R] {k : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : IsLowerBanded k A) : A.IsLowerTriangular := by
  intro i j hij
  have hij' : i.val < j.val := hij
  by_contra hne
  have := (hA i j hne).1
  omega

lemma IsUpperBanded.isUpperTriangular {n : ℕ} {R : Type*} [Zero R] {k : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : IsUpperBanded k A) : A.IsUpperTriangular := by
  intro i j hij
  have hij' : j.val < i.val := hij
  by_contra hne
  have := (hA i j hne).1
  omega

lemma IsLowerBanded.mono {n : ℕ} {R : Type*} [Zero R] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {A : Matrix (Fin n) (Fin n) R} (hA : IsLowerBanded k₁ A) : IsLowerBanded k₂ A :=
  fun i j hij ↦ ⟨(hA i j hij).1, (hA i j hij).2.trans hk⟩

lemma IsUpperBanded.mono {n : ℕ} {R : Type*} [Zero R] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {A : Matrix (Fin n) (Fin n) R} (hA : IsUpperBanded k₁ A) : IsUpperBanded k₂ A :=
  fun i j hij ↦ ⟨(hA i j hij).1, (hA i j hij).2.trans hk⟩

lemma isLowerBanded_one {n : ℕ} {R : Type*} [Zero R] [One R] (k : ℕ) :
    IsLowerBanded k (1 : Matrix (Fin n) (Fin n) R) := by
  intro i j hij
  have : i = j := by by_contra hne; exact hij (Matrix.one_apply_ne hne)
  subst this; simp

lemma isUpperBanded_one {n : ℕ} {R : Type*} [Zero R] [One R] (k : ℕ) :
    IsUpperBanded k (1 : Matrix (Fin n) (Fin n) R) := by
  intro i j hij
  have : i = j := by by_contra hne; exact hij (Matrix.one_apply_ne hne)
  subst this; simp

/-- Truncate a matrix to its lower band of bandwidth `k` (keeping entries with `0 ≤ i - j ≤ k`). -/
def lowerBandTrunc {n : ℕ} {R : Type*} [Zero R] (k : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if j.val ≤ i.val ∧ i.val - j.val ≤ k then A i j else 0

/-- Truncate a matrix to its upper band of bandwidth `k` (keeping entries with `0 ≤ j - i ≤ k`). -/
def upperBandTrunc {n : ℕ} {R : Type*} [Zero R] (k : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i.val ≤ j.val ∧ j.val - i.val ≤ k then A i j else 0

lemma lowerBandTrunc_apply {n : ℕ} {R : Type*} [Zero R] (k : ℕ) (A : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) :
    lowerBandTrunc k A i j = if j.val ≤ i.val ∧ i.val - j.val ≤ k then A i j else 0 := by
  rfl

lemma upperBandTrunc_apply {n : ℕ} {R : Type*} [Zero R] (k : ℕ) (A : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) :
    upperBandTrunc k A i j = if i.val ≤ j.val ∧ j.val - i.val ≤ k then A i j else 0 := by
  rfl

lemma isLowerBanded_lowerBandTrunc {n : ℕ} {R : Type*} [Zero R] (k : ℕ)
    (A : Matrix (Fin n) (Fin n) R) : IsLowerBanded k (lowerBandTrunc k A) := by
  intro i j hij
  rw [lowerBandTrunc_apply] at hij
  by_contra h
  exact hij (ite_eq_right fun h' ↦ (h h').elim)

lemma isUpperBanded_upperBandTrunc {n : ℕ} {R : Type*} [Zero R] (k : ℕ)
    (A : Matrix (Fin n) (Fin n) R) : IsUpperBanded k (upperBandTrunc k A) := by
  intro i j hij
  rw [upperBandTrunc_apply] at hij
  by_contra h
  exact hij (ite_eq_right fun h' ↦ (h h').elim)

lemma lowerBandTrunc_diag {n : ℕ} {R : Type*} [Zero R] (k : ℕ) (A : Matrix (Fin n) (Fin n) R)
    (i : Fin n) : lowerBandTrunc k A i i = A i i := by
  simp [lowerBandTrunc_apply]

lemma upperBandTrunc_diag {n : ℕ} {R : Type*} [Zero R] (k : ℕ) (A : Matrix (Fin n) (Fin n) R)
    (i : Fin n) : upperBandTrunc k A i i = A i i := by
  simp [upperBandTrunc_apply]

lemma isUnit_lowerBandTrunc {n : ℕ} {K : Type*} [Field K] (k : ℕ)
    {L : Matrix (Fin n) (Fin n) K} (hLu : IsUnit L) (hL : L.IsLowerTriangular) :
    IsUnit (lowerBandTrunc k L) := by
  have htri := (isLowerBanded_lowerBandTrunc k L).isLowerTriangular
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, htri.det_ne_zero_iff]
  intro i
  rw [Matrix.diag_apply, lowerBandTrunc_diag]
  exact hL.det_ne_zero_iff.1 ((Matrix.isUnit_iff_isUnit_det _).1 hLu).ne_zero i

lemma isUnit_upperBandTrunc {n : ℕ} {K : Type*} [Field K] (k : ℕ)
    {U : Matrix (Fin n) (Fin n) K} (hUu : IsUnit U) (hU : U.IsUpperTriangular) :
    IsUnit (upperBandTrunc k U) := by
  have htri := (isUpperBanded_upperBandTrunc k U).isUpperTriangular
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, htri.det_ne_zero_iff]
  intro i
  rw [Matrix.diag_apply, upperBandTrunc_diag]
  exact hU.det_ne_zero_iff.1 ((Matrix.isUnit_iff_isUnit_det _).1 hUu).ne_zero i

/-- Entry `(i, j)` lies in the closed antidiagonal strip $A\langle a, b\rangle$, consisting of
antidiagonals $a \le i + j \le b$ (`main.tex:582`, 0-indexed). -/
def InStrip {n : ℕ} (a b : ℕ) (i j : Fin n) : Prop :=
  a ≤ i.val + j.val ∧ i.val + j.val ≤ b

lemma inStrip_iff {n : ℕ} (a b : ℕ) (i j : Fin n) :
    InStrip a b i j ↔ a ≤ i.val + j.val ∧ i.val + j.val ≤ b :=
  Iff.rfl

/-- Entry `(i, j)` lies in the half-open antidiagonal strip of width `m` starting at `a`:
$a \le i + j < a + m$. -/
def InStripHalfOpen {n : ℕ} (a m : ℕ) (i j : Fin n) : Prop :=
  a ≤ i.val + j.val ∧ i.val + j.val < a + m

lemma inStripHalfOpen_iff {n : ℕ} (a m : ℕ) (i j : Fin n) :
    InStripHalfOpen a m i j ↔ a ≤ i.val + j.val ∧ i.val + j.val < a + m :=
  Iff.rfl

/-- Closed antidiagonal strip $A\langle a, b\rangle$ is *reduced* if every row and every column
contains at most one nonzero entry within the strip, and every nonzero entry in the strip equals
`1` (`main.tex:570`). -/
def IsStripReduced {n : ℕ} {R : Type*} [Zero R] [One R] (a b : ℕ)
    (A : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i j, InStrip a b i j → A i j = 0 ∨ A i j = 1) ∧
  (∀ i j₁ j₂, InStrip a b i j₁ → InStrip a b i j₂ → A i j₁ ≠ 0 → A i j₂ ≠ 0 → j₁ = j₂) ∧
  (∀ i₁ i₂ j, InStrip a b i₁ j → InStrip a b i₂ j → A i₁ j ≠ 0 → A i₂ j ≠ 0 → i₁ = i₂)

lemma isStripReduced_iff {n : ℕ} {R : Type*} [Zero R] [One R] (a b : ℕ)
    (A : Matrix (Fin n) (Fin n) R) :
    IsStripReduced a b A ↔
      (∀ i j, InStrip a b i j → A i j = 0 ∨ A i j = 1) ∧
      (∀ i j₁ j₂, InStrip a b i j₁ → InStrip a b i j₂ → A i j₁ ≠ 0 → A i j₂ ≠ 0 → j₁ = j₂) ∧
      (∀ i₁ i₂ j, InStrip a b i₁ j → InStrip a b i₂ j → A i₁ j ≠ 0 → A i₂ j ≠ 0 → i₁ = i₂) :=
  Iff.rfl

/-- Half-open antidiagonal strip $[a, a + m)$ is *reduced*. -/
def IsStripHalfOpenReduced {n : ℕ} {R : Type*} [Zero R] [One R] (a m : ℕ)
    (A : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i j, InStripHalfOpen a m i j → A i j = 0 ∨ A i j = 1) ∧
  (∀ i j₁ j₂, InStripHalfOpen a m i j₁ → InStripHalfOpen a m i j₂ →
    A i j₁ ≠ 0 → A i j₂ ≠ 0 → j₁ = j₂) ∧
  (∀ i₁ i₂ j, InStripHalfOpen a m i₁ j → InStripHalfOpen a m i₂ j →
    A i₁ j ≠ 0 → A i₂ j ≠ 0 → i₁ = i₂)

lemma isStripHalfOpenReduced_iff {n : ℕ} {R : Type*} [Zero R] [One R] (a m : ℕ)
    (A : Matrix (Fin n) (Fin n) R) :
    IsStripHalfOpenReduced a m A ↔
      (∀ i j, InStripHalfOpen a m i j → A i j = 0 ∨ A i j = 1) ∧
      (∀ i j₁ j₂, InStripHalfOpen a m i j₁ → InStripHalfOpen a m i j₂ →
        A i j₁ ≠ 0 → A i j₂ ≠ 0 → j₁ = j₂) ∧
      (∀ i₁ i₂ j, InStripHalfOpen a m i₁ j → InStripHalfOpen a m i₂ j →
        A i₁ j ≠ 0 → A i₂ j ≠ 0 → i₁ = i₂) :=
  Iff.rfl

/-- A matrix whose full antidiagonal range $[0, 2n)$ is reduced is a subpermutation matrix. -/
lemma isSubpermutation_of_isStripHalfOpenReduced_full {n : ℕ} {R : Type*} [Zero R] [One R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsStripHalfOpenReduced 0 (2 * n) A) :
    IsSubpermutation A := by
  have hin : ∀ i j : Fin n, InStripHalfOpen 0 (2 * n) i j := fun i j ↦
    ⟨Nat.zero_le _, by omega⟩
  exact ⟨fun i j ↦ hA.1 i j (hin i j),
    fun i j₁ j₂ h₁ h₂ ↦ hA.2.1 i j₁ j₂ (hin i j₁) (hin i j₂) h₁ h₂,
    fun i₁ i₂ j h₁ h₂ ↦ hA.2.2 i₁ i₂ j (hin i₁ j) (hin i₂ j) h₁ h₂⟩

end Papers.arxiv_2608_07724
