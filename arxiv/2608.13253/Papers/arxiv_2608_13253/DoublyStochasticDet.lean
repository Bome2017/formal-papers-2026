module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingwen Fu, Ming Xiao, "Resource-efficient
   Semantic Coding Schemes with Manifold-constrained Hyper-connections", arXiv:2608.13253 (v1),
   https://arxiv.org/abs/2608.13253. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2608_13253.Defs

import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Determinant Bound and Permutation Characterization for Doubly Stochastic Matrices

Non-singularity regularity condition for doubly stochastic stream-mixing matrices, simplex
$\ell_2 \le \ell_1$ norm bounds, Hadamard's row determinant inequality, the sharp $|\det(H)| \le 1$
bound over the Birkhoff polytope with equality if and only if $H$ is a permutation matrix, and
concrete non-vacuity witnesses at $S = 4$, proved under standard Lean axioms for Fu and Xiao
(`arXiv:2608.13253v1`).

## Main declarations

- `Papers.arxiv_2608_13253.IsNonsingularDoublyStochastic`,
  `Papers.arxiv_2608_13253.isNonsingularDoublyStochastic_permMatrix`:
  non-singular doubly stochastic stream-mixing predicate and permutation-matrix instances.
- `Papers.arxiv_2608_13253.sum_sq_le_one_of_nonneg_of_sum_eq_one`,
  `Papers.arxiv_2608_13253.sum_sq_eq_one_iff_zero_or_one`,
  `Papers.arxiv_2608_13253.row_l2Norm_le_one_of_mem_doublyStochastic`,
  `Papers.arxiv_2608_13253.row_l2Norm_eq_one_iff_unique_one`:
  simplex $\ell_2 \le \ell_1 = 1$ bounds and standard-basis equality characterization for rows of
  doubly stochastic matrices.
- `Papers.arxiv_2608_13253.abs_det_le_prod_row_l2Norm`:
  Hadamard's determinant inequality $|\det(H)| \le \prod_i \|r_i\|_2$ for matrix rows.
- `Papers.arxiv_2608_13253.abs_det_le_one_of_mem_doublyStochastic`,
  `Papers.arxiv_2608_13253.abs_det_eq_one_iff_isPermutationMatrix`,
  `Papers.arxiv_2608_13253.abs_det_eq_one_iff_exists_permMatrix`,
  `Papers.arxiv_2608_13253.abs_det_lt_one_iff_not_isPermutationMatrix`:
  determinant bound $|\det(H)| \le 1$ for $H \in \mathrm{DS}_S$ and permutation-matrix equality
  characterization.
- `Papers.arxiv_2608_13253.strictMixingFin4`,
  `Papers.arxiv_2608_13253.isNonsingularDoublyStochastic_strictMixingFin4`,
  `Papers.arxiv_2608_13253.abs_det_strictMixingFin4_lt_one`:
  explicit non-singular strictly mixing $4 \times 4$ doubly stochastic matrix with
  $\det(H) = 1 / 2$.

## Source correspondence

- `bare_jrnl.tex` (`arXiv:2608.13253v1`):
  - `\label{assump:invertible_main}`: `IsNonsingularDoublyStochastic`,
    `isNonsingularDoublyStochastic_def`, `isNonsingularDoublyStochastic_iff`,
    `isNonsingularDoublyStochastic_permMatrix`.
  - `\label{thm:det_bound_main}` and `\label{app:proof_det_bound}`:
    `sum_sq_le_one_of_nonneg_of_sum_eq_one`, `sum_sq_eq_one_iff_zero_or_one`,
    `row_l2Norm_le_one_of_mem_doublyStochastic`, `row_l2Norm_eq_one_iff_unique_one`,
    `abs_det_le_prod_row_l2Norm`, `abs_det_le_one_of_mem_doublyStochastic`,
    `abs_det_eq_one_iff_isPermutationMatrix`, `abs_det_eq_one_iff_exists_permMatrix`,
    `abs_det_lt_one_iff_not_isPermutationMatrix`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2608_13253

open Matrix Finset BigOperators

/-! ### Non-Singular Doubly Stochastic Mixing Matrices -/

section NonsingularDoublyStochastic

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Predicate that a square real matrix `H` lies in the Birkhoff polytope `doublyStochastic ℝ S`
and has nonzero determinant (`H.det ≠ 0`). -/
def IsNonsingularDoublyStochastic (H : Matrix S S ℝ) : Prop :=
  H ∈ doublyStochastic ℝ S ∧ H.det ≠ 0

theorem isNonsingularDoublyStochastic_def (H : Matrix S S ℝ) :
    IsNonsingularDoublyStochastic H ↔ H ∈ doublyStochastic ℝ S ∧ H.det ≠ 0 := by rfl

@[simp, grind =]
theorem isNonsingularDoublyStochastic_iff (H : Matrix S S ℝ) :
    IsNonsingularDoublyStochastic H ↔ H ∈ doublyStochastic ℝ S ∧ H.det ≠ 0 := by rfl

/-- Projection to membership in `doublyStochastic ℝ S`. -/
theorem IsNonsingularDoublyStochastic.mem_doublyStochastic {H : Matrix S S ℝ}
    (hH : IsNonsingularDoublyStochastic H) : H ∈ doublyStochastic ℝ S :=
  hH.1

/-- Projection to non-vanishing determinant `H.det ≠ 0`. -/
theorem IsNonsingularDoublyStochastic.det_ne_zero {H : Matrix S S ℝ}
    (hH : IsNonsingularDoublyStochastic H) : H.det ≠ 0 :=
  hH.2

/-- The identity matrix is a non-singular doubly stochastic matrix. -/
theorem isNonsingularDoublyStochastic_one :
    IsNonsingularDoublyStochastic (1 : Matrix S S ℝ) :=
  ⟨Submonoid.one_mem (doublyStochastic ℝ S), by simp⟩

/-- Non-singular doubly stochastic matrices are closed under matrix multiplication. -/
theorem IsNonsingularDoublyStochastic.mul {H₁ H₂ : Matrix S S ℝ}
    (h₁ : IsNonsingularDoublyStochastic H₁) (h₂ : IsNonsingularDoublyStochastic H₂) :
    IsNonsingularDoublyStochastic (H₁ * H₂) :=
  ⟨Submonoid.mul_mem (doublyStochastic ℝ S) h₁.1 h₂.1,
    by rw [Matrix.det_mul]; exact mul_ne_zero h₁.2 h₂.2⟩

/-- Non-singular doubly stochastic matrices are closed under matrix transposition. -/
theorem IsNonsingularDoublyStochastic.transpose {H : Matrix S S ℝ}
    (hH : IsNonsingularDoublyStochastic H) :
    IsNonsingularDoublyStochastic Hᵀ :=
  ⟨transpose_mem_doublyStochastic_iff.mpr hH.1, by rw [Matrix.det_transpose]; exact hH.2⟩

/-- Every permutation matrix `(σ : Equiv.Perm S).permMatrix ℝ` has unit absolute determinant
`|(σ.permMatrix ℝ).det| = 1`. -/
theorem abs_det_permMatrix (σ : Equiv.Perm S) :
    |(σ.permMatrix ℝ).det| = 1 := by
  rw [Matrix.det_permutation]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign <;> simp [hsign]

/-- Every permutation matrix `(σ : Equiv.Perm S).permMatrix ℝ` is a non-singular doubly stochastic
matrix. -/
theorem isNonsingularDoublyStochastic_permMatrix (σ : Equiv.Perm S) :
    IsNonsingularDoublyStochastic (σ.permMatrix ℝ) := by
  refine ⟨permMatrix_mem_doublyStochastic, ?_⟩
  have habs := abs_det_permMatrix σ
  exact fun h0 ↦ by simp [h0] at habs

/-- Every matrix satisfying `Matrix.IsPermutationMatrix` is a non-singular doubly stochastic
matrix. -/
theorem isNonsingularDoublyStochastic_of_isPermutationMatrix {H : Matrix S S ℝ}
    (hH : H.IsPermutationMatrix) : IsNonsingularDoublyStochastic H := by
  rw [Matrix.isPermutationMatrix_def] at hH
  obtain ⟨σ, rfl⟩ := hH
  exact isNonsingularDoublyStochastic_permMatrix σ

end NonsingularDoublyStochastic

/-! ### Simplex $\ell_2 \le \ell_1$ Bounds and Standard-Basis Row Characterization -/

section SimplexRowBounds

/-- Algebraic identity decomposing `1 - ∑ j, (r j) ^ 2` as `∑ j, r j * (1 - r j)` whenever
`∑ j, r j = 1`. -/
private lemma one_sub_sum_sq_eq_sum_mul_one_sub {S : Type*} [Fintype S] {r : S → ℝ}
    (hr1 : ∑ j : S, r j = 1) :
    1 - ∑ j : S, (r j) ^ 2 = ∑ j : S, r j * (1 - r j) := by
  have hsub : ∀ j : S, r j * (1 - r j) = r j - (r j) ^ 2 := fun j ↦ by ring
  simp_rw [hsub, Finset.sum_sub_distrib, hr1]

/-- Each entry of a nonnegative vector summing to `1` is at most `1`. -/
private lemma entry_le_one_of_nonneg_of_sum_eq_one {S : Type*} [Fintype S] {r : S → ℝ}
    (hr0 : ∀ j : S, 0 ≤ r j) (hr1 : ∑ j : S, r j = 1) (j : S) :
    r j ≤ 1 := by
  rw [← hr1]
  exact Finset.single_le_sum (fun k _ ↦ hr0 k) (Finset.mem_univ j)

/-- For any nonnegative vector `r : S → ℝ` with unit sum `∑ j, r j = 1`, the sum of squares
satisfies `∑ j, (r j) ^ 2 ≤ 1`. -/
theorem sum_sq_le_one_of_nonneg_of_sum_eq_one {S : Type*} [Fintype S] {r : S → ℝ}
    (hr0 : ∀ j, 0 ≤ r j) (hr1 : ∑ j, r j = 1) :
    ∑ j, (r j) ^ 2 ≤ 1 := by
  have hnn : 0 ≤ ∑ j : S, r j * (1 - r j) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hr0 j)
      (sub_nonneg.mpr (entry_le_one_of_nonneg_of_sum_eq_one hr0 hr1 j))
  linarith [one_sub_sum_sq_eq_sum_mul_one_sub hr1]

/-- For a nonnegative vector `r : S → ℝ` with unit sum `∑ j, r j = 1`, the sum of squares equals
`1` if and only if every coordinate lies in `{0, 1}`. -/
theorem sum_sq_eq_one_iff_zero_or_one {S : Type*} [Fintype S] {r : S → ℝ}
    (hr0 : ∀ j, 0 ≤ r j) (hr1 : ∑ j, r j = 1) :
    ∑ j, (r j) ^ 2 = 1 ↔ ∀ j, r j = 0 ∨ r j = 1 := by
  constructor
  · intro hsq j
    have hzero : ∑ k : S, r k * (1 - r k) = 0 := by
      linarith [one_sub_sum_sq_eq_sum_mul_one_sub hr1]
    have hterm_nn : ∀ k ∈ (Finset.univ : Finset S), 0 ≤ r k * (1 - r k) := fun k _ ↦
      mul_nonneg (hr0 k) (sub_nonneg.mpr (entry_le_one_of_nonneg_of_sum_eq_one hr0 hr1 k))
    have hj := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hzero j (Finset.mem_univ j)
    rcases mul_eq_zero.mp hj with hrj | h1rj
    · exact Or.inl hrj
    · exact Or.inr (by linarith)
  · intro h01
    have hsq_eq : ∀ j : S, (r j) ^ 2 = r j := fun j ↦ by
      rcases h01 j with hj | hj <;> simp [hj]
    simp_rw [hsq_eq, hr1]

/-- A vector `r : S → ℝ` with unit sum `∑ j, r j = 1` and `{0, 1}`-valued entries has a unique
coordinate equal to `1` and all other coordinates equal to `0`. -/
private lemma exists_unique_one_of_sum_eq_one_of_zero_or_one {S : Type*} [Fintype S] {r : S → ℝ}
    (hr0 : ∀ j, 0 ≤ r j) (hr1 : ∑ j, r j = 1) (h01 : ∀ j, r j = 0 ∨ r j = 1) :
    ∃ j : S, r j = 1 ∧ ∀ k : S, k ≠ j → r k = 0 := by
  classical
  have hex : ∃ j : S, r j = 1 := by
    by_contra hno
    push Not at hno
    have hall0 : ∀ j : S, r j = 0 := fun j ↦ (h01 j).resolve_right (hno j)
    have hsum0 : ∑ j : S, r j = 0 := Finset.sum_eq_zero fun j _ ↦ hall0 j
    linarith
  obtain ⟨j, hj1⟩ := hex
  refine ⟨j, hj1, fun k hkj ↦ ?_⟩
  have hsplit := Finset.add_sum_erase Finset.univ r (Finset.mem_univ j)
  have herase0 : ∑ x ∈ Finset.univ.erase j, r x = 0 := by linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hr0 x).mp herase0 k
    (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)

/-- Every row of a doubly stochastic matrix `H ∈ doublyStochastic ℝ S` has Euclidean `ℓ_2` norm at
most `1`. -/
theorem row_l2Norm_le_one_of_mem_doublyStochastic {S : Type*} [Fintype S] [DecidableEq S]
    {H : Matrix S S ℝ} (hH : H ∈ doublyStochastic ℝ S) (i : S) :
    ‖WithLp.toLp 2 (H i)‖ ≤ 1 := by
  have hsq : ‖WithLp.toLp 2 (H i)‖ ^ 2 ≤ 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, one_pow]
    exact sum_sq_le_one_of_nonneg_of_sum_eq_one
      (fun j ↦ nonneg_of_mem_doublyStochastic hH)
      (sum_row_of_mem_doublyStochastic hH i)
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- For `H ∈ doublyStochastic ℝ S`, the `i`-th row has unit Euclidean `ℓ_2` norm if and only if
it is a standard basis vector (one entry equal to `1` and all remaining entries equal to `0`). -/
theorem row_l2Norm_eq_one_iff_unique_one {S : Type*} [Fintype S] [DecidableEq S]
    {H : Matrix S S ℝ} (hH : H ∈ doublyStochastic ℝ S) (i : S) :
    ‖WithLp.toLp 2 (H i)‖ = 1 ↔ ∃ j : S, H i j = 1 ∧ ∀ k : S, k ≠ j → H i k = 0 := by
  have hr0 : ∀ j : S, 0 ≤ H i j := fun j ↦ nonneg_of_mem_doublyStochastic hH
  have hr1 : ∑ j : S, H i j = 1 := sum_row_of_mem_doublyStochastic hH i
  have hnorm_sq : ‖WithLp.toLp 2 (H i)‖ = 1 ↔ ∑ j : S, (H i j) ^ 2 = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq]
  rw [hnorm_sq, sum_sq_eq_one_iff_zero_or_one hr0 hr1]
  refine ⟨exists_unique_one_of_sum_eq_one_of_zero_or_one hr0 hr1, ?_⟩
  rintro ⟨j, hj1, hk0⟩ k
  by_cases hkj : k = j
  · exact Or.inr (hkj ▸ hj1)
  · exact Or.inl (hk0 k hkj)

end SimplexRowBounds

/-! ### Hadamard's Row Determinant Inequality and Doubly Stochastic Determinant Bound -/

section DeterminantBound

/-- The Gram matrix of the Euclidean rows `fun i ↦ WithLp.toLp 2 (H i)` of `H : Matrix S S ℝ`
equals `H * Hᵀ`. -/
private lemma gram_rows_eq_mul_transpose {S : Type*} [Fintype S] (H : Matrix S S ℝ) :
    Matrix.gram ℝ (fun i : S ↦ WithLp.toLp 2 (H i)) = H * Hᵀ := by
  ext i j
  rw [Matrix.gram_apply, PiLp.inner_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Matrix.transpose_apply, mul_comm]

/-- Hadamard's determinant inequality for the rows of a real square matrix:
`|H.det| ≤ ∏ i, ‖WithLp.toLp 2 (H i)‖`. -/
theorem abs_det_le_prod_row_l2Norm {S : Type*} [Fintype S] [DecidableEq S]
    (H : Matrix S S ℝ) :
    |H.det| ≤ ∏ i : S, ‖WithLp.toLp 2 (H i)‖ := by
  let v : S → EuclideanSpace ℝ S := fun i ↦ WithLp.toLp 2 (H i)
  have hgram_det : (Matrix.gram ℝ v).det = H.det ^ 2 := by
    rw [gram_rows_eq_mul_transpose H, Matrix.det_mul, Matrix.det_transpose, sq]
  have hhad : (Matrix.gram ℝ v).det ≤ ∏ i : S, ‖v i‖ ^ 2 := by
    simpa using Matrix.det_gram_le_prod_norm_sq (𝕜 := ℝ) v
  rw [hgram_det, Finset.prod_pow, ← sq_abs H.det] at hhad
  exact (sq_le_sq₀ (abs_nonneg H.det) (Finset.prod_nonneg fun i _ ↦ norm_nonneg (v i))).mp hhad

/-- Every permutation matrix `(σ : Equiv.Perm S).permMatrix ℝ` has orthonormal rows in
`EuclideanSpace ℝ S`, and in particular every row has Euclidean `ℓ_2` norm `1`. -/
theorem orthonormal_rows_permMatrix {S : Type*} [Fintype S] [DecidableEq S]
    (σ : Equiv.Perm S) :
    Orthonormal ℝ (fun i : S ↦ WithLp.toLp 2 ((σ.permMatrix ℝ) i)) := by
  rw [orthonormal_iff_ite]
  intro i j
  have hmul : (σ.permMatrix ℝ) * (σ.permMatrix ℝ)ᵀ = 1 := by
    rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one]
  have hgram := congrArg (fun M : Matrix S S ℝ ↦ M i j)
    (gram_rows_eq_mul_transpose (σ.permMatrix ℝ))
  rw [Matrix.gram_apply, hmul, Matrix.one_apply] at hgram
  exact hgram

/-- If every factor in a finite product lies in `[0, 1]` and the product equals `1`, then every
factor equals `1`. -/
private lemma eq_one_of_prod_eq_one_of_nonneg_of_le_one {S : Type*} [Fintype S] {a : S → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) (hprod : ∏ i : S, a i = 1) (i : S) :
    a i = 1 := by
  classical
  by_contra hne
  have hlt : a i < 1 := lt_of_le_of_ne (ha1 i) hne
  have hsplit := (Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i)).symm
  rw [hprod] at hsplit
  set p := ∏ j ∈ Finset.univ.erase i, a j
  have hp0 : 0 ≤ p := Finset.prod_nonneg fun j _ ↦ ha0 j
  have hp1 : p ≤ 1 := Finset.prod_le_one₀ (fun j _ ↦ ha0 j) (fun j _ ↦ ha1 j)
  rcases hp0.eq_or_lt with hp_zero | hp_pos
  · rw [← hp_zero, mul_zero] at hsplit
    exact one_ne_zero hsplit
  · have hmul_lt : a i * p < 1 * p := mul_lt_mul_of_pos_right hlt hp_pos
    linarith

/-- For every doubly stochastic matrix `H ∈ doublyStochastic ℝ S`, the determinant satisfies
`|H.det| ≤ 1`. -/
theorem abs_det_le_one_of_mem_doublyStochastic {S : Type*} [Fintype S] [DecidableEq S]
    {H : Matrix S S ℝ} (hH : H ∈ doublyStochastic ℝ S) :
    |H.det| ≤ 1 := by
  refine (abs_det_le_prod_row_l2Norm H).trans ?_
  exact Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _)
    (fun i _ ↦ row_l2Norm_le_one_of_mem_doublyStochastic hH i)

/-- For `H ∈ doublyStochastic ℝ S`, equality `|H.det| = 1` holds if and only if `H` is a
permutation matrix (`H.IsPermutationMatrix`). -/
theorem abs_det_eq_one_iff_isPermutationMatrix {S : Type*} [Fintype S] [DecidableEq S]
    {H : Matrix S S ℝ} (hH : H ∈ doublyStochastic ℝ S) :
    |H.det| = 1 ↔ H.IsPermutationMatrix := by
  constructor
  · intro hdet
    have hprod_le : ∏ i : S, ‖WithLp.toLp 2 (H i)‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _)
        (fun i _ ↦ row_l2Norm_le_one_of_mem_doublyStochastic hH i)
    have hle_prod : 1 ≤ ∏ i : S, ‖WithLp.toLp 2 (H i)‖ := by
      rw [← hdet]
      exact abs_det_le_prod_row_l2Norm H
    have hprod_eq : ∏ i : S, ‖WithLp.toLp 2 (H i)‖ = 1 := le_antisymm hprod_le hle_prod
    have hrow_norm : ∀ i : S, ‖WithLp.toLp 2 (H i)‖ = 1 :=
      eq_one_of_prod_eq_one_of_nonneg_of_le_one
        (fun i ↦ norm_nonneg _)
        (row_l2Norm_le_one_of_mem_doublyStochastic hH)
        hprod_eq
    have hrow_unique : ∀ i : S, ∃ j : S, H i j = 1 ∧ ∀ k : S, k ≠ j → H i k = 0 :=
      fun i ↦ (row_l2Norm_eq_one_iff_unique_one hH i).mp (hrow_norm i)
    have h01 : ∀ i j : S, H i j = 0 ∨ H i j = 1 := fun i j ↦ by
      obtain ⟨j₀, hj₀1, hk0⟩ := hrow_unique i
      by_cases hij : j = j₀
      · exact Or.inr (hij ▸ hj₀1)
      · exact Or.inl (hk0 j hij)
    have hcol_unique : ∀ j : S, ∃ i : S, H i j = 1 ∧ ∀ k : S, k ≠ i → H k j = 0 :=
      fun j ↦ exists_unique_one_of_sum_eq_one_of_zero_or_one
        (fun i ↦ nonneg_of_mem_doublyStochastic hH)
        (sum_col_of_mem_doublyStochastic hH j)
        (fun i ↦ h01 i j)
    exact (Matrix.isPermutationMatrix_iff_unique_one H).mpr ⟨hrow_unique, hcol_unique⟩
  · intro hperm
    rw [Matrix.isPermutationMatrix_def] at hperm
    obtain ⟨σ, rfl⟩ := hperm
    exact abs_det_permMatrix σ

/-- Explicit permutation-witness reformulation of the doubly stochastic determinant equality case:
for `H ∈ doublyStochastic ℝ S`, `|H.det| = 1 ↔ ∃ σ : Equiv.Perm S, H = σ.permMatrix ℝ`. -/
theorem abs_det_eq_one_iff_exists_permMatrix {S : Type*} [Fintype S] [DecidableEq S]
    {H : Matrix S S ℝ} (hH : H ∈ doublyStochastic ℝ S) :
    |H.det| = 1 ↔ ∃ σ : Equiv.Perm S, H = σ.permMatrix ℝ := by
  rw [abs_det_eq_one_iff_isPermutationMatrix hH, Matrix.isPermutationMatrix_def]

/-- For `H ∈ doublyStochastic ℝ S`, strict determinant contraction `|H.det| < 1` holds if and only
if `H` is not a permutation matrix. -/
theorem abs_det_lt_one_iff_not_isPermutationMatrix {S : Type*} [Fintype S] [DecidableEq S]
    {H : Matrix S S ℝ} (hH : H ∈ doublyStochastic ℝ S) :
    |H.det| < 1 ↔ ¬ H.IsPermutationMatrix := by
  rw [← abs_det_eq_one_iff_isPermutationMatrix hH]
  exact ⟨ne_of_lt, lt_of_le_of_ne (abs_det_le_one_of_mem_doublyStochastic hH)⟩

end DeterminantBound

/-! ### Concrete Non-Vacuity and Strict Contraction Witness at $S = 4$ -/

section Fin4Witness

/-- Concrete strictly mixing `4 × 4` doubly stochastic matrix
`(3 / 4) • 1 + (1 / 4) • (Equiv.swap 0 1).permMatrix ℝ` on `Fin 4`. -/
noncomputable def strictMixingFin4 : Matrix (Fin 4) (Fin 4) ℝ :=
  (3 / 4 : ℝ) • 1 + (1 / 4 : ℝ) • (Equiv.swap (0 : Fin 4) 1).permMatrix ℝ

theorem strictMixingFin4_def :
    strictMixingFin4 =
      (3 / 4 : ℝ) • 1 + (1 / 4 : ℝ) • (Equiv.swap (0 : Fin 4) 1).permMatrix ℝ := by rfl

/-- `strictMixingFin4` belongs to `doublyStochastic ℝ (Fin 4)` as a convex combination of the
identity matrix and a transposition permutation matrix. -/
theorem strictMixingFin4_mem_doublyStochastic :
    strictMixingFin4 ∈ doublyStochastic ℝ (Fin 4) := by
  rw [strictMixingFin4_def]
  exact convex_doublyStochastic (Submonoid.one_mem (doublyStochastic ℝ (Fin 4)))
    permMatrix_mem_doublyStochastic (by norm_num) (by norm_num) (by norm_num)

/-- The determinant of `strictMixingFin4` equals `1 / 2`. -/
theorem det_strictMixingFin4 : strictMixingFin4.det = 1 / 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, strictMixingFin4_def, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Equiv.swap_apply_def, Fin.succAbove, Fin.lt_def]
  norm_num

/-- `strictMixingFin4` satisfies the non-singular doubly stochastic condition
`IsNonsingularDoublyStochastic`. -/
theorem isNonsingularDoublyStochastic_strictMixingFin4 :
    IsNonsingularDoublyStochastic strictMixingFin4 :=
  ⟨strictMixingFin4_mem_doublyStochastic, by rw [det_strictMixingFin4]; norm_num⟩

/-- `strictMixingFin4` is not a permutation matrix. -/
theorem not_isPermutationMatrix_strictMixingFin4 :
    ¬ strictMixingFin4.IsPermutationMatrix := by
  rw [← abs_det_lt_one_iff_not_isPermutationMatrix strictMixingFin4_mem_doublyStochastic,
    det_strictMixingFin4]
  norm_num

/-- `strictMixingFin4` satisfies the strict determinant contraction `|strictMixingFin4.det| < 1`. -/
theorem abs_det_strictMixingFin4_lt_one : |strictMixingFin4.det| < 1 := by
  rw [det_strictMixingFin4]
  norm_num

end Fin4Witness

end Papers.arxiv_2608_13253
