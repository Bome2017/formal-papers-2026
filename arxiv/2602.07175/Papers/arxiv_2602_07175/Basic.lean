module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao You Chen, Ali Reza Moghaddamfar,
   Kambiz Moghaddamfar, "Factorizations of Matrices With Recursive Entries and Related Topics",
   arXiv:2602.07175 (v1), https://arxiv.org/abs/2602.07175. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Weighted Recurrence Matrices and Special Families

This module formalizes the foundational definitions, recurrence characterizations, transpose
duality, and special matrix families from Section 1 (together with the finite family
$\mathrm{WRM}(n)$ and the determinant of lower-triangular weighted $7_{\lambda_a, \mu}$-matrices)
of Xiao You Chen, Ali Reza Moghaddamfar, and Kambiz Moghaddamfar,
*Factorizations of Matrices With Recursive Entries and Related Topics* (`arXiv:2602.07175v1`).

All definitions and identities are developed over an arbitrary commutative ring `R` (or minimal
multiplicative/zero-one structures where appropriate) in `namespace Papers.arxiv_2602_07175` so
that specializations to `ℂ` and arbitrary ground rings apply directly.

## Main declarations

- **Standard boundary sequences**:
  - `geomSeq`: the geometric sequence $\lambda_z = (z^i)_{i \ge 0}$, with `geomSeq_def`,
    `geomSeq_apply`, and `geomSeq_zero_apply`.
  - `unitSeq`: the unit coordinate sequence $\mu = (1, 0, 0, \ldots)$, with `unitSeq_def`,
    `unitSeq_zero`, `unitSeq_succ`, `unitSeq_ne_zero`, and `geomSeq_zero`.
- **Infinite and finite weighted recurrence matrices**:
  - `weightedRecInfinite`: the infinite matrix $P_{\alpha, \beta}^{[x, y, z]}$ defined by first
    column $\alpha$, positive first-row entries from $\beta$, and recurrence
    $P_{i+1, j+1} = x P_{i+1, j} + y P_{i, j} + z P_{i, j+1}$, together with
    `weightedRecInfinite_zero_col`, `weightedRecInfinite_zero_row_succ`,
    `weightedRecInfinite_zero_row`, `weightedRecInfinite_succ_succ`,
    `eq_weightedRecInfinite_of_rec`, and `weightedRecInfinite_transpose`.
  - `weightedRecMatrix`: the principal $n \times n$ submatrix of `weightedRecInfinite`, together
    with `weightedRecMatrix_def`, `weightedRecMatrix_apply`, `weightedRecMatrix_congr`,
    `weightedRecMatrix_rec`, `eq_weightedRecMatrix_of_rec`, `eq_weightedRecMatrix_of_succ_rec`, and
    `weightedRecMatrix_transpose`.
  - `wrmSet`: the set $\mathrm{WRM}(n)$ of $n \times n$ weighted recurrence matrices with compatible
    initial corner $\alpha_0 = \beta_0$, with `mem_wrmSet_iff`, `weightedRecMatrix_mem_wrmSet`,
    `transpose_mem_wrmSet`, and intrinsic recurrence characterization `mem_wrmSet_iff_exists_rec`.
- **Special matrix families**:
  - **Pascal matrices**: `weightedRecInfinite_pascal_apply` and `weightedRecMatrix_pascal_apply`.
  - **Toeplitz and weighted Toeplitz matrices**: `weightedRecInfinite_weightedToeplitz_of_le`,
    `weightedRecInfinite_weightedToeplitz_of_lt`, `weightedRecInfinite_weightedToeplitz_apply`,
    `weightedRecInfinite_toeplitz_apply`, their `weightedRecMatrix` counterparts, and
    `weightedRecMatrix_zero_one_zero_unitSeq`.
  - **Weighted $7_{\lambda_z, \mu}$-matrices and their determinants**:
    `weightedRecInfinite_seven_geom_apply`, `weightedRecMatrix_seven_geom_apply`,
    `weightedRecMatrix_seven_geom_eq_zero_of_lt`, `weightedRecMatrix_seven_geom_isLowerTriangular`,
    `weightedRecMatrix_seven_geom_diag`, `weightedRecMatrix_seven_one_zero`, and
    `det_weightedRecMatrix_seven_geom`.

## Source correspondence

- Section 1 (`Factorizations_of_Matrices.tex`, lines 57–63, 90–96):
  - Boundary sequences $\lambda_z$ and $\mu = \lambda_0$ (lines 90–95): `geomSeq`, `unitSeq`,
    `geomSeq_zero`.
  - Infinite and principal $n \times n$ weighted recurrence matrices $P_{\alpha, \beta}^{[x, y, z]}$
    (lines 57–63, 96): `weightedRecInfinite`, `weightedRecMatrix`,
    `weightedRecInfinite_transpose`, `weightedRecMatrix_transpose`.
  - Case (a), classical Pascal matrix $P_{\lambda_1, \lambda_1}^{[1, 0, 1]}$ (lines 66–67):
    `weightedRecInfinite_pascal_apply`, `weightedRecMatrix_pascal_apply`.
  - Case (b), Toeplitz $P_{\alpha, \beta}^{[0, 1, 0]}$ and weighted Toeplitz
    $P_{\alpha, \beta}^{[0, x, 0]}$ matrices (lines 67–76):
    `weightedRecInfinite_weightedToeplitz_apply`, `weightedRecInfinite_toeplitz_apply`,
    `weightedRecMatrix_weightedToeplitz_apply`, `weightedRecMatrix_toeplitz_apply`.
  - Case (c), weighted $7_{\lambda_z, \mu}$-matrices $P_{\lambda_z, \mu}^{[0, y, z]}$ (lines 78–87):
    `weightedRecInfinite_seven_geom_apply`, `weightedRecMatrix_seven_geom_apply`.
- Section 2 (`Factorizations_of_Matrices.tex`, line 120):
  - Family $\mathrm{WRM}(n)$ of $n \times n$ weighted recurrence matrices: `wrmSet`,
    `mem_wrmSet_iff_exists_rec`.
- Section 4 (`Factorizations_of_Matrices.tex`, line 389):
  - Determinant evaluation $\det P_{\lambda_a, \mu}^{[0, b, a]} = b^{\binom{n}{2}}$:
    `det_weightedRecMatrix_seven_geom`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_07175

open Matrix

/-! ### Standard boundary sequences -/

section UnitSeq

variable {R : Type*} [Zero R] [One R]

/-- The unit sequence $\mu = (1, 0, 0, \ldots)$ taking value `1` at index `0` and `0` at all
positive indices. -/
def unitSeq : ℕ → R := fun i ↦ if i = 0 then 1 else 0

/-- Definitional expansion of `unitSeq`. -/
theorem unitSeq_def : unitSeq (R := R) = fun i ↦ if i = 0 then 1 else 0 := by rfl

@[simp, grind =]
theorem unitSeq_zero : unitSeq (R := R) 0 = 1 := by rfl

@[simp, grind =]
theorem unitSeq_succ (i : ℕ) : unitSeq (R := R) (i + 1) = 0 := by simp [unitSeq]

/-- Every positive index of `unitSeq` vanishes. -/
theorem unitSeq_ne_zero {i : ℕ} (hi : i ≠ 0) : unitSeq (R := R) i = 0 := by simp [unitSeq, hi]

end UnitSeq

section GeomSeq

variable {R : Type*} [MonoidWithZero R]

/-- The geometric sequence $\lambda_z = (z^i)_{i \ge 0}$ associated with a scalar `z`. -/
def geomSeq (z : R) : ℕ → R := fun i ↦ z ^ i

/-- Definitional expansion of `geomSeq`. -/
theorem geomSeq_def (z : R) : geomSeq z = fun i ↦ z ^ i := by rfl

@[simp, grind =]
theorem geomSeq_apply (z : R) (i : ℕ) : geomSeq z i = z ^ i := by rfl

/-- At index `0`, the geometric sequence `geomSeq z` evaluates to `1`. -/
theorem geomSeq_zero_apply (z : R) : geomSeq z 0 = 1 := by simp

/-- The geometric sequence at `0` coincides with `unitSeq` via $0^0 = 1$. -/
@[simp]
theorem geomSeq_zero : geomSeq (0 : R) = unitSeq := by
  ext (_ | i) <;> simp

end GeomSeq

/-! ### Infinite and finite weighted recurrence matrices -/

section WeightedRec

variable {R : Type*} [CommRing R]

private def weightedRecEntry (x y z : R) (α β : ℕ → R) : ℕ → ℕ → R
  | i, 0 => α i
  | 0, j + 1 => β (j + 1)
  | i + 1, j + 1 =>
    x * weightedRecEntry x y z α β (i + 1) j +
      y * weightedRecEntry x y z α β i j +
      z * weightedRecEntry x y z α β i (j + 1)

/-- The infinite weighted recurrence matrix $P_{\alpha, \beta}^{[x, y, z]}$ with first column `α`,
positive first-row entries from `β`, and interior recurrence
$P_{i+1, j+1} = x P_{i+1, j} + y P_{i, j} + z P_{i, j+1}$. -/
def weightedRecInfinite (x y z : R) (α β : ℕ → R) : Matrix ℕ ℕ R :=
  Matrix.of (weightedRecEntry x y z α β)

@[simp, grind =]
theorem weightedRecInfinite_zero_col (x y z : R) (α β : ℕ → R) (i : ℕ) :
    weightedRecInfinite x y z α β i 0 = α i := by
  cases i <;> simp [weightedRecInfinite, weightedRecEntry]

@[simp, grind =]
theorem weightedRecInfinite_zero_row_succ (x y z : R) (α β : ℕ → R) (j : ℕ) :
    weightedRecInfinite x y z α β 0 (j + 1) = β (j + 1) := by
  simp [weightedRecInfinite, weightedRecEntry]

/-- When the boundary sequences share a common initial entry `α 0 = β 0`, the entire zeroth row of
`weightedRecInfinite x y z α β` equals `β`. -/
theorem weightedRecInfinite_zero_row {x y z : R} {α β : ℕ → R} (hαβ : α 0 = β 0) (j : ℕ) :
    weightedRecInfinite x y z α β 0 j = β j := by
  cases j with
  | zero => simpa using hαβ
  | succ j => simp

@[simp, grind =]
theorem weightedRecInfinite_succ_succ (x y z : R) (α β : ℕ → R) (i j : ℕ) :
    weightedRecInfinite x y z α β (i + 1) (j + 1) =
      x * weightedRecInfinite x y z α β (i + 1) j +
        y * weightedRecInfinite x y z α β i j +
        z * weightedRecInfinite x y z α β i (j + 1) := by
  simp [weightedRecInfinite, weightedRecEntry]

/-- Entry `(i, j)` of `weightedRecInfinite` depends only on `α k` for `k ≤ i` and `β l` for
`1 ≤ l ≤ j`. -/
theorem weightedRecInfinite_congr_le {x y z : R} {α α' β β' : ℕ → R} {i j : ℕ}
    (hα : ∀ k ≤ i, α k = α' k) (hβ : ∀ l, 1 ≤ l → l ≤ j → β l = β' l) :
    weightedRecInfinite x y z α β i j = weightedRecInfinite x y z α' β' i j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simpa using hα 0 le_rfl
    | succ j => simpa using hβ (j + 1) (Nat.succ_pos j) le_rfl
  | succ i ih_i =>
    induction j with
    | zero => simpa using hα (i + 1) le_rfl
    | succ j ih_j =>
      have h1 : weightedRecInfinite x y z α β (i + 1) j =
          weightedRecInfinite x y z α' β' (i + 1) j :=
        ih_j (fun l hl hlj ↦ hβ l hl (Nat.le_succ_of_le hlj))
      have h2 : weightedRecInfinite x y z α β i j =
          weightedRecInfinite x y z α' β' i j :=
        ih_i (fun k hk ↦ hα k (Nat.le_succ_of_le hk))
          (fun l hl hlj ↦ hβ l hl (Nat.le_succ_of_le hlj))
      have h3 : weightedRecInfinite x y z α β i (j + 1) =
          weightedRecInfinite x y z α' β' i (j + 1) :=
        ih_i (fun k hk ↦ hα k (Nat.le_succ_of_le hk)) hβ
      simp [h1, h2, h3]

/-- Uniqueness of the infinite weighted recurrence matrix: any infinite matrix matching the first
column `α`, positive first-row entries `β`, and three-term interior recurrence equals
`weightedRecInfinite x y z α β`. -/
theorem eq_weightedRecInfinite_of_rec {x y z : R} {α β : ℕ → R} {M : Matrix ℕ ℕ R}
    (hcol : ∀ i, M i 0 = α i)
    (hrow : ∀ j, M 0 (j + 1) = β (j + 1))
    (hrec : ∀ i j, M (i + 1) (j + 1) =
      x * M (i + 1) j + y * M i j + z * M i (j + 1)) :
    M = weightedRecInfinite x y z α β := by
  ext i j
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simp [hcol]
    | succ j => simp [hrow]
  | succ i ih_i =>
    induction j with
    | zero => simp [hcol]
    | succ j ih_j => simp [hrec, ih_j, ih_i]

/-- Transposing `weightedRecInfinite x y z α β` when `α 0 = β 0` swaps the off-diagonal
weights `x` and `z` and interchanges the boundary sequences `α` and `β`. -/
theorem weightedRecInfinite_transpose {x y z : R} {α β : ℕ → R} (hαβ : α 0 = β 0) :
    (weightedRecInfinite x y z α β)ᵀ = weightedRecInfinite z y x β α := by
  refine eq_weightedRecInfinite_of_rec (fun i ↦ ?_) (fun j ↦ ?_) (fun i j ↦ ?_)
  · exact weightedRecInfinite_zero_row hαβ i
  · simp
  · simp only [transpose_apply, weightedRecInfinite_succ_succ]
    ring

/-- Scaling the boundary sequences `α` and `β` by `c` scales `weightedRecInfinite` by `c`. -/
theorem smul_weightedRecInfinite (c x y z : R) (α β : ℕ → R) :
    c • weightedRecInfinite x y z α β = weightedRecInfinite x y z (c • α) (c • β) := by
  refine eq_weightedRecInfinite_of_rec (fun i ↦ ?_) (fun j ↦ ?_) (fun i j ↦ ?_)
  · simp
  · simp
  · change c * weightedRecInfinite x y z α β (i + 1) (j + 1) = _
    rw [weightedRecInfinite_succ_succ]
    change _ =
      x * (c * weightedRecInfinite x y z α β (i + 1) j) +
        y * (c * weightedRecInfinite x y z α β i j) +
        z * (c * weightedRecInfinite x y z α β i (j + 1))
    ring

/-- The principal $n \times n$ weighted recurrence matrix $P_{\alpha, \beta}^{[x, y, z]}(n)$,
obtained as the top-left `Fin n × Fin n` submatrix of `weightedRecInfinite x y z α β`. -/
def weightedRecMatrix (n : ℕ) (x y z : R) (α β : ℕ → R) : Matrix (Fin n) (Fin n) R :=
  (weightedRecInfinite x y z α β).submatrix Fin.val Fin.val

/-- Definitional expansion of `weightedRecMatrix` as a principal submatrix. -/
theorem weightedRecMatrix_def (n : ℕ) (x y z : R) (α β : ℕ → R) :
    weightedRecMatrix n x y z α β =
      (weightedRecInfinite x y z α β).submatrix Fin.val Fin.val := by rfl

@[simp, grind =]
theorem weightedRecMatrix_apply (n : ℕ) (x y z : R) (α β : ℕ → R) (i j : Fin n) :
    weightedRecMatrix n x y z α β i j = weightedRecInfinite x y z α β i.1 j.1 := by rfl

/-- First-column evaluation of `weightedRecMatrix`. -/
theorem weightedRecMatrix_zero_col {n : ℕ} (x y z : R) (α β : ℕ → R) (i : Fin n)
    (h0 : 0 < n := Nat.zero_lt_of_lt i.2) :
    weightedRecMatrix n x y z α β i ⟨0, h0⟩ = α i.1 := by
  simp

/-- Positive first-row evaluation of `weightedRecMatrix`. -/
theorem weightedRecMatrix_zero_row_of_pos {n : ℕ} (x y z : R) (α β : ℕ → R) {j : Fin n}
    (hj : 1 ≤ j.1) (h0 : 0 < n := Nat.zero_lt_of_lt j.2) :
    weightedRecMatrix n x y z α β ⟨0, h0⟩ j = β j.1 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j.1 ≠ 0)
  simp [hk]

/-- Full first-row evaluation of `weightedRecMatrix` when `α 0 = β 0`. -/
theorem weightedRecMatrix_zero_row {n : ℕ} {x y z : R} {α β : ℕ → R} (hαβ : α 0 = β 0)
    (j : Fin n) (h0 : 0 < n := Nat.zero_lt_of_lt j.2) :
    weightedRecMatrix n x y z α β ⟨0, h0⟩ j = β j.1 :=
  weightedRecInfinite_zero_row hαβ j.1

/-- Interior three-term recurrence for entries of `weightedRecMatrix` with `1 ≤ i.1` and
`1 ≤ j.1`. -/
theorem weightedRecMatrix_rec {n : ℕ} (x y z : R) (α β : ℕ → R) {i j : Fin n}
    (hi : 1 ≤ i.1) (hj : 1 ≤ j.1) :
    weightedRecMatrix n x y z α β i j =
      x * weightedRecMatrix n x y z α β i ⟨j.1 - 1, Nat.sub_lt_of_lt j.2⟩ +
        y * weightedRecMatrix n x y z α β
          ⟨i.1 - 1, Nat.sub_lt_of_lt i.2⟩ ⟨j.1 - 1, Nat.sub_lt_of_lt j.2⟩ +
        z * weightedRecMatrix n x y z α β ⟨i.1 - 1, Nat.sub_lt_of_lt i.2⟩ j := by
  obtain ⟨i', hi'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i.1 ≠ 0)
  obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j.1 ≠ 0)
  simp [hi', hj']

/-- Successor-indexed interior three-term recurrence for `weightedRecMatrix`. -/
theorem weightedRecMatrix_succ_succ {n : ℕ} (x y z : R) (α β : ℕ → R) {i j : ℕ}
    (hi : i + 1 < n) (hj : j + 1 < n) :
    weightedRecMatrix n x y z α β ⟨i + 1, hi⟩ ⟨j + 1, hj⟩ =
      x * weightedRecMatrix n x y z α β ⟨i + 1, hi⟩ ⟨j, Nat.lt_of_succ_lt hj⟩ +
        y * weightedRecMatrix n x y z α β
          ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨j, Nat.lt_of_succ_lt hj⟩ +
        z * weightedRecMatrix n x y z α β ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨j + 1, hj⟩ := by
  simp

/-- `weightedRecMatrix n x y z α β` depends only on the first `n` terms of `α` and `β`. -/
theorem weightedRecMatrix_congr {n : ℕ} {x y z : R} {α α' β β' : ℕ → R}
    (hα : ∀ i < n, α i = α' i) (hβ : ∀ j < n, β j = β' j) :
    weightedRecMatrix n x y z α β = weightedRecMatrix n x y z α' β' := by
  ext i j
  exact weightedRecInfinite_congr_le
    (fun k hk ↦ hα k (Nat.lt_of_le_of_lt hk i.2))
    (fun l _ hl ↦ hβ l (Nat.lt_of_le_of_lt hl j.2))

/-- Uniqueness of `weightedRecMatrix`: any $n \times n$ matrix matching the first column,
positive first-row entries, and three-term interior recurrence equals
`weightedRecMatrix n x y z α β`. -/
theorem eq_weightedRecMatrix_of_rec {n : ℕ} {x y z : R} {α β : ℕ → R}
    {M : Matrix (Fin n) (Fin n) R}
    (hcol : ∀ i : Fin n, M i ⟨0, Nat.zero_lt_of_lt i.2⟩ = α i.1)
    (hrow : ∀ j : Fin n, 1 ≤ j.1 → M ⟨0, Nat.zero_lt_of_lt j.2⟩ j = β j.1)
    (hrec : ∀ i j : Fin n, 1 ≤ i.1 → 1 ≤ j.1 →
      M i j =
        x * M i ⟨j.1 - 1, Nat.sub_lt_of_lt j.2⟩ +
          y * M ⟨i.1 - 1, Nat.sub_lt_of_lt i.2⟩ ⟨j.1 - 1, Nat.sub_lt_of_lt j.2⟩ +
          z * M ⟨i.1 - 1, Nat.sub_lt_of_lt i.2⟩ j) :
    M = weightedRecMatrix n x y z α β := by
  suffices h : ∀ (a b : ℕ) (ha : a < n) (hb : b < n),
      M ⟨a, ha⟩ ⟨b, hb⟩ = weightedRecInfinite x y z α β a b by
    ext i j
    exact h i.1 j.1 i.2 j.2
  intro a
  induction a with
  | zero =>
    intro b ha hb
    cases b with
    | zero => simpa using hcol ⟨0, ha⟩
    | succ b => simpa using hrow ⟨b + 1, hb⟩ (Nat.succ_pos b)
  | succ a ih_a =>
    intro b ha hb
    induction b with
    | zero => simpa using hcol ⟨a + 1, ha⟩
    | succ b ih_b =>
      have h1 := ih_b (Nat.lt_of_succ_lt hb)
      have h2 := ih_a b (Nat.lt_of_succ_lt ha) (Nat.lt_of_succ_lt hb)
      have h3 := ih_a (b + 1) (Nat.lt_of_succ_lt ha) hb
      have hr := hrec ⟨a + 1, ha⟩ ⟨b + 1, hb⟩ (Nat.succ_pos a) (Nat.succ_pos b)
      simpa [h1, h2, h3] using hr

/-- Successor-indexed variant of `eq_weightedRecMatrix_of_rec`. -/
theorem eq_weightedRecMatrix_of_succ_rec {n : ℕ} {x y z : R} {α β : ℕ → R}
    {M : Matrix (Fin n) (Fin n) R}
    (hcol : ∀ (i : ℕ) (hi : i < n), M ⟨i, hi⟩ ⟨0, Nat.zero_lt_of_lt hi⟩ = α i)
    (hrow : ∀ (j : ℕ) (hj : j + 1 < n),
      M ⟨0, Nat.zero_lt_of_lt hj⟩ ⟨j + 1, hj⟩ = β (j + 1))
    (hrec : ∀ (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n),
      M ⟨i + 1, hi⟩ ⟨j + 1, hj⟩ =
        x * M ⟨i + 1, hi⟩ ⟨j, Nat.lt_of_succ_lt hj⟩ +
          y * M ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨j, Nat.lt_of_succ_lt hj⟩ +
          z * M ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨j + 1, hj⟩) :
    M = weightedRecMatrix n x y z α β := by
  refine eq_weightedRecMatrix_of_rec (fun i ↦ hcol i.1 i.2) (fun j hj ↦ ?_) (fun i j hi hj ↦ ?_)
  · rcases j with ⟨_ | j', hjlt⟩
    · simp at hj
    · exact hrow j' hjlt
  · rcases i with ⟨_ | i', hilt⟩
    · simp at hi
    · rcases j with ⟨_ | j', hjlt⟩
      · simp at hj
      · exact hrec i' j' hilt hjlt

/-- Transposing `weightedRecMatrix n x y z α β` when `α 0 = β 0` swaps `x` and `z` and
interchanges `α` and `β`. -/
theorem weightedRecMatrix_transpose {n : ℕ} {x y z : R} {α β : ℕ → R} (hαβ : α 0 = β 0) :
    (weightedRecMatrix n x y z α β)ᵀ = weightedRecMatrix n z y x β α := by
  ext i j
  simpa using congr_fun₂ (weightedRecInfinite_transpose (x := x) (y := y) (z := z) hαβ) i.1 j.1

/-- Scaling the boundary sequences `α` and `β` by `c` scales `weightedRecMatrix` by `c`. -/
theorem smul_weightedRecMatrix (n : ℕ) (c x y z : R) (α β : ℕ → R) :
    c • weightedRecMatrix n x y z α β = weightedRecMatrix n x y z (c • α) (c • β) := by
  ext i j
  simpa using congr_fun₂ (smul_weightedRecInfinite c x y z α β) i.1 j.1

variable (R) in
/-- The set $\mathrm{WRM}(n)$ of $n \times n$ weighted recurrence matrices over `R` associated with
boundary sequences satisfying `α 0 = β 0`. -/
def wrmSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) R) :=
  {M | ∃ (x y z : R) (α β : ℕ → R), α 0 = β 0 ∧ M = weightedRecMatrix n x y z α β}

variable (R) in
/-- Definitional expansion of `wrmSet`. -/
theorem wrmSet_def (n : ℕ) :
    wrmSet R n =
      {M | ∃ (x y z : R) (α β : ℕ → R), α 0 = β 0 ∧ M = weightedRecMatrix n x y z α β} := by rfl

@[simp, grind =]
theorem mem_wrmSet_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) R} :
    M ∈ wrmSet R n ↔
      ∃ (x y z : R) (α β : ℕ → R), α 0 = β 0 ∧ M = weightedRecMatrix n x y z α β := by rfl

/-- Every `weightedRecMatrix n x y z α β` with `α 0 = β 0` belongs to `wrmSet R n`. -/
theorem weightedRecMatrix_mem_wrmSet {n : ℕ} (x y z : R) {α β : ℕ → R} (hαβ : α 0 = β 0) :
    weightedRecMatrix n x y z α β ∈ wrmSet R n := by
  exact ⟨x, y, z, α, β, hαβ, rfl⟩

/-- `wrmSet R n` is closed under matrix transposition. -/
theorem transpose_mem_wrmSet {n : ℕ} {M : Matrix (Fin n) (Fin n) R} (hM : M ∈ wrmSet R n) :
    Mᵀ ∈ wrmSet R n := by
  rw [mem_wrmSet_iff] at hM
  rcases hM with ⟨x, y, z, α, β, hαβ, rfl⟩
  rw [weightedRecMatrix_transpose hαβ]
  exact weightedRecMatrix_mem_wrmSet z y x hαβ.symm

/-- Intrinsic recurrence characterization of $\mathrm{WRM}(n)$: an $n \times n$ matrix belongs to
`wrmSet R n` if and only if there exist weights `x, y, z : R` for which every interior entry
satisfies the three-term recurrence. -/
theorem mem_wrmSet_iff_exists_rec {n : ℕ} {M : Matrix (Fin n) (Fin n) R} :
    M ∈ wrmSet R n ↔
      ∃ x y z : R, ∀ i j : Fin n, 1 ≤ i.1 → 1 ≤ j.1 →
        M i j =
          x * M i ⟨j.1 - 1, Nat.sub_lt_of_lt j.2⟩ +
            y * M ⟨i.1 - 1, Nat.sub_lt_of_lt i.2⟩ ⟨j.1 - 1, Nat.sub_lt_of_lt j.2⟩ +
            z * M ⟨i.1 - 1, Nat.sub_lt_of_lt i.2⟩ j := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y, z, α, β, -, rfl⟩
    exact ⟨x, y, z, fun i j hi hj ↦ weightedRecMatrix_rec x y z α β hi hj⟩
  · rintro ⟨x, y, z, hrec⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨x, y, z, 0, 0, rfl, ?_⟩
      ext i
      exact i.elim0
    · let α : ℕ → R := fun k ↦ if hk : k < n then M ⟨k, hk⟩ ⟨0, hn⟩ else 0
      let β : ℕ → R := fun l ↦ if hl : l < n then M ⟨0, hn⟩ ⟨l, hl⟩ else 0
      refine ⟨x, y, z, α, β, by simp [α, β, hn], ?_⟩
      refine eq_weightedRecMatrix_of_rec (fun i ↦ ?_) (fun j _ ↦ ?_) hrec
      · simp [α, i.2]
      · simp [β, j.2]

end WeightedRec

/-! ### Special matrix families -/

section SpecialFamilies

variable {R : Type*} [CommRing R]

/-- The infinite classical Pascal matrix $P_{\lambda_1, \lambda_1}^{[1, 0, 1]}$ has `(i, j)`-entry
$\binom{i + j}{i}$. -/
theorem weightedRecInfinite_pascal_apply (i j : ℕ) :
    weightedRecInfinite (1 : R) 0 1 (geomSeq 1) (geomSeq 1) i j = ((i + j).choose i : R) := by
  induction i generalizing j with
  | zero =>
    cases j <;> simp
  | succ i ih_i =>
    induction j with
    | zero => simp
    | succ j ih_j =>
      have hchoose :
          (i + 1 + (j + 1)).choose (i + 1) =
            (i + 1 + j).choose (i + 1) + (i + (j + 1)).choose i := by
        have h1 : i + 1 + (j + 1) = (i + j + 1) + 1 := by omega
        have h2 : i + 1 + j = i + j + 1 := by omega
        have h3 : i + (j + 1) = i + j + 1 := by omega
        rw [h1, h2, h3, Nat.choose_succ_succ, Nat.add_comm]
      rw [weightedRecInfinite_succ_succ, ih_j, ih_i (j + 1), hchoose]
      push_cast
      ring

/-- The $n \times n$ classical Pascal matrix $P_{\lambda_1, \lambda_1}^{[1, 0, 1]}(n)$ has
`(i, j)`-entry $\binom{i + j}{i}$. -/
theorem weightedRecMatrix_pascal_apply (n : ℕ) (i j : Fin n) :
    weightedRecMatrix n (1 : R) 0 1 (geomSeq 1) (geomSeq 1) i j =
      ((i.1 + j.1).choose i.1 : R) :=
  weightedRecInfinite_pascal_apply i.1 j.1

/-- Lower-triangular and diagonal entries (`j ≤ i`) of the infinite weighted Toeplitz matrix
$P_{\alpha, \beta}^{[0, x, 0]}$. -/
theorem weightedRecInfinite_weightedToeplitz_of_le (x : R) (α β : ℕ → R) {i j : ℕ}
    (hij : j ≤ i) :
    weightedRecInfinite 0 x 0 α β i j = α (i - j) * x ^ j := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hle : j ≤ i' := by omega
    rw [weightedRecInfinite_succ_succ, ih hle, Nat.succ_sub_succ_eq_sub, pow_succ]
    ring

/-- Strictly upper-triangular entries (`i < j`) of the infinite weighted Toeplitz matrix
$P_{\alpha, \beta}^{[0, x, 0]}$. -/
theorem weightedRecInfinite_weightedToeplitz_of_lt (x : R) (α β : ℕ → R) {i j : ℕ}
    (hij : i < j) :
    weightedRecInfinite 0 x 0 α β i j = β (j - i) * x ^ i := by
  induction i generalizing j with
  | zero =>
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    simp
  | succ i ih =>
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hlt : i < j' := by omega
    rw [weightedRecInfinite_succ_succ, ih hlt, Nat.succ_sub_succ_eq_sub, pow_succ]
    ring

/-- Closed-form entry formula for the infinite weighted Toeplitz matrix
$P_{\alpha, \beta}^{[0, x, 0]}$. -/
theorem weightedRecInfinite_weightedToeplitz_apply (x : R) (α β : ℕ → R) (i j : ℕ) :
    weightedRecInfinite 0 x 0 α β i j =
      if j ≤ i then α (i - j) * x ^ j else β (j - i) * x ^ i := by
  split_ifs with hij
  · exact weightedRecInfinite_weightedToeplitz_of_le x α β hij
  · exact weightedRecInfinite_weightedToeplitz_of_lt x α β (Nat.lt_of_not_ge hij)

/-- Closed-form entry formula for the infinite unweighted Toeplitz matrix
$P_{\alpha, \beta}^{[0, 1, 0]}$. -/
theorem weightedRecInfinite_toeplitz_apply (α β : ℕ → R) (i j : ℕ) :
    weightedRecInfinite 0 1 0 α β i j = if j ≤ i then α (i - j) else β (j - i) := by
  simpa using weightedRecInfinite_weightedToeplitz_apply (1 : R) α β i j

/-- Lower-triangular and diagonal entries (`j ≤ i`) of the $n \times n$ weighted Toeplitz matrix
$P_{\alpha, \beta}^{[0, x, 0]}(n)$. -/
theorem weightedRecMatrix_weightedToeplitz_of_le (n : ℕ) (x : R) (α β : ℕ → R) {i j : Fin n}
    (hij : j ≤ i) :
    weightedRecMatrix n 0 x 0 α β i j = α (i.1 - j.1) * x ^ j.1 :=
  weightedRecInfinite_weightedToeplitz_of_le x α β hij

/-- Strictly upper-triangular entries (`i < j`) of the $n \times n$ weighted Toeplitz matrix
$P_{\alpha, \beta}^{[0, x, 0]}(n)$. -/
theorem weightedRecMatrix_weightedToeplitz_of_lt (n : ℕ) (x : R) (α β : ℕ → R) {i j : Fin n}
    (hij : i < j) :
    weightedRecMatrix n 0 x 0 α β i j = β (j.1 - i.1) * x ^ i.1 :=
  weightedRecInfinite_weightedToeplitz_of_lt x α β hij

/-- Closed-form entry formula for the $n \times n$ weighted Toeplitz matrix
$P_{\alpha, \beta}^{[0, x, 0]}(n)$. -/
theorem weightedRecMatrix_weightedToeplitz_apply (n : ℕ) (x : R) (α β : ℕ → R) (i j : Fin n) :
    weightedRecMatrix n 0 x 0 α β i j =
      if j ≤ i then α (i.1 - j.1) * x ^ j.1 else β (j.1 - i.1) * x ^ i.1 :=
  weightedRecInfinite_weightedToeplitz_apply x α β i.1 j.1

/-- Closed-form entry formula for the $n \times n$ unweighted Toeplitz matrix
$P_{\alpha, \beta}^{[0, 1, 0]}(n)$. -/
theorem weightedRecMatrix_toeplitz_apply (n : ℕ) (α β : ℕ → R) (i j : Fin n) :
    weightedRecMatrix n 0 1 0 α β i j = if j ≤ i then α (i.1 - j.1) else β (j.1 - i.1) :=
  weightedRecInfinite_toeplitz_apply α β i.1 j.1

/-- The $n \times n$ Toeplitz matrix $P_{\mu, \mu}^{[0, 1, 0]}(n)$ with unit boundary sequences is
the identity matrix. -/
@[simp]
theorem weightedRecMatrix_zero_one_zero_unitSeq (n : ℕ) :
    weightedRecMatrix n (0 : R) 1 0 unitSeq unitSeq = 1 := by
  ext i j
  rw [weightedRecMatrix_toeplitz_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    split_ifs with hle
    · rw [unitSeq_ne_zero (by omega), one_apply_ne hij]
    · rw [unitSeq_ne_zero (by omega), one_apply_ne hij]

/-- Closed-form entry formula $\binom{i}{j} y^j z^{i - j}$ for the infinite weighted
$7_{\lambda_z, \mu}$-matrix $P_{\lambda_z, \mu}^{[0, y, z]}$. -/
theorem weightedRecInfinite_seven_geom_apply (y z : R) (i j : ℕ) :
    weightedRecInfinite 0 y z (geomSeq z) unitSeq i j =
      (i.choose j : R) * y ^ j * z ^ (i - j) := by
  induction i generalizing j with
  | zero =>
    cases j <;> simp
  | succ i ih_i =>
    cases j with
    | zero => simp
    | succ j =>
      rw [weightedRecInfinite_succ_succ, zero_mul, zero_add, ih_i j, ih_i (j + 1)]
      rcases lt_trichotomy i j with hij | rfl | hij
      · have h1 : i.choose j = 0 := Nat.choose_eq_zero_of_lt hij
        have h2 : i.choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have h3 : (i + 1).choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [h1, h2, h3]
      · simp [pow_succ, mul_comm]
      · have hsub : i - j = i - (j + 1) + 1 := by omega
        rw [Nat.choose_succ_succ, Nat.succ_sub_succ_eq_sub, hsub, pow_succ y j,
          pow_succ z (i - (j + 1))]
        push_cast
        ring

/-- Closed-form entry formula $\binom{i}{j} y^j z^{i - j}$ for the $n \times n$ weighted
$7_{\lambda_z, \mu}$-matrix $P_{\lambda_z, \mu}^{[0, y, z]}(n)$. -/
theorem weightedRecMatrix_seven_geom_apply (n : ℕ) (y z : R) (i j : Fin n) :
    weightedRecMatrix n 0 y z (geomSeq z) unitSeq i j =
      (i.1.choose j.1 : R) * y ^ j.1 * z ^ (i.1 - j.1) :=
  weightedRecInfinite_seven_geom_apply y z i.1 j.1

/-- Strictly upper-triangular entries (`i < j`) of $P_{\lambda_z, \mu}^{[0, y, z]}(n)$ vanish. -/
theorem weightedRecMatrix_seven_geom_eq_zero_of_lt {n : ℕ} (y z : R) {i j : Fin n}
    (hij : i < j) :
    weightedRecMatrix n 0 y z (geomSeq z) unitSeq i j = 0 := by
  rw [weightedRecMatrix_seven_geom_apply, Nat.choose_eq_zero_of_lt hij]
  simp

/-- The $n \times n$ weighted $7_{\lambda_z, \mu}$-matrix $P_{\lambda_z, \mu}^{[0, y, z]}(n)$ is
lower triangular. -/
theorem weightedRecMatrix_seven_geom_isLowerTriangular (n : ℕ) (y z : R) :
    (weightedRecMatrix n 0 y z (geomSeq z) unitSeq).IsLowerTriangular :=
  fun _ _ hij ↦ weightedRecMatrix_seven_geom_eq_zero_of_lt y z hij

/-- Diagonal entries of $P_{\lambda_z, \mu}^{[0, y, z]}(n)$ are geometric powers $y^i$. -/
theorem weightedRecMatrix_seven_geom_diag (n : ℕ) (y z : R) (i : Fin n) :
    weightedRecMatrix n 0 y z (geomSeq z) unitSeq i i = y ^ i.1 := by
  rw [weightedRecMatrix_seven_geom_apply]
  simp

/-- The $n \times n$ weighted $7_{\lambda_0, \mu}$-matrix $P_{\lambda_0, \mu}^{[0, 1, 0]}(n)$ is
the identity matrix. -/
theorem weightedRecMatrix_seven_one_zero (n : ℕ) :
    weightedRecMatrix n (0 : R) 1 0 (geomSeq 0) unitSeq = 1 := by
  simp

/-- The determinant of the $n \times n$ weighted $7_{\lambda_a, \mu}$-matrix
$P_{\lambda_a, \mu}^{[0, b, a]}(n)$ equals $b^{\binom{n}{2}}$. -/
theorem det_weightedRecMatrix_seven_geom (n : ℕ) (b a : R) :
    (weightedRecMatrix n 0 b a (geomSeq a) unitSeq).det = b ^ n.choose 2 := by
  rw [det_of_isLowerTriangular _ (weightedRecMatrix_seven_geom_isLowerTriangular n b a)]
  simp_rw [weightedRecMatrix_seven_geom_diag]
  rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun k ↦ k) n, Finset.sum_range_id,
    ← Nat.choose_two_right]

end SpecialFamilies

end Papers.arxiv_2602_07175

end
