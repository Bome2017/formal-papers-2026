module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nian Shao, Yuji Nakatsukasa, "Accelerating
   preconditioned Jacobi methods via perturbation-inspired pivoting", arXiv:2607.23187,
   https://arxiv.org/abs/2607.23187. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Triangular

/-!
# Jacobi Eigenvalue and One-Sided SVD Methods and Mixed-Precision QR Preconditioning

Formalization of Section 2 and Subsection 2.1 of Nian Shao and Yuji Nakatsukasa,
*Accelerating preconditioned Jacobi methods via perturbation-inspired pivoting*
(`arXiv:2607.23187`), inside `namespace Papers.arxiv_2607_23187`.

## Main declarations

- **Jacobi Givens rotations**: `Matrix.jacobiGivens`, `Matrix.jacobiGivens_mem_unitaryGroup`,
  `Matrix.jacobiGivens_mem_orthogonalGroup`, `Matrix.det_jacobiGivens`,
  `Matrix.isSymm_jacobiGivens_conj`, `Matrix.eigenvalues₀_jacobiGivens_conj`,
  `Matrix.jacobiGivens_conj_apply_*`.
- **Off-diagonal energy & 2x2 diagonalization**: `Matrix.offDiagFrobSq`,
  `Matrix.offDiagFrobSq_eq_frob_norm_sq_sub_diag`, `Matrix.sum_diag_sq_jacobiGivens_eq_add`,
  `Matrix.offDiagFrobSq_jacobiGivens_eq_sub`, `Matrix.jacobiRotationParams`,
  `Matrix.jacobiRotationParams_sq_add_sq`, `Matrix.jacobiGivens_jacobiRotationParams_apply_ij`.
- **Jacobi EVP & one-sided SVD iterations**: `Matrix.jacobiEvpStep`, `Matrix.jacobiEvpIter`,
  `Matrix.isSymm_jacobiEvpIter`, `Matrix.eigenvalues₀_jacobiEvpIter`,
  `Matrix.offDiagFrobSq_jacobiEvpIter_antitone`, `Matrix.jacobiSvdStep`, `Matrix.jacobiSvdIter`,
  `Matrix.jacobiSvdIter_gram_eq_jacobiEvpIter`, `Matrix.singularValue_jacobiSvdIter`,
  `Matrix.col_dotProduct_col_jacobiGivens_eq_zero`,
  `Matrix.col_dotProduct_col_jacobiSvdStep_eq_zero`,
  `Matrix.singularValue_eq_col_norm_of_gram_diag`.
- **Mixed-precision QR preconditioning**: `Matrix.qrReorthogonalize`,
  `Matrix.qrReorthogonalizeFactor`, `Matrix.qrReorthogonalize_eq_self_of_orthogonal`,
  `Matrix.spectralNorm_orthogonal_conj_sub_diagonal_le`,
  `Matrix.spectralNorm_qrReorthogonalize_conj_sub_diagonal_le`,
  `Matrix.offDiagFrobSq_qrReorthogonalize_conj_le`,
  `Matrix.spectralNorm_gram_mul_orthogonal_sub_diagonal_sq_le`,
  `Matrix.spectralNorm_gram_mul_qrReorthogonalize_sub_diagonal_sq_le`,
  `Matrix.offDiagFrobSq_gram_mul_qrReorthogonalize_le`.
- **Witnesses**: `Matrix.exists_distinct_pivot`, `Matrix.jacobi_fin_two_witness`.

## Source correspondence

- `main.tex`, Section 2 and Subsection 2.1 (lines 160-232):
  - Planar rotation `G(c, s, i, j)`: `Matrix.jacobiGivens` and congruence/spectral APIs.
  - `\label{algo:EVP}`: `Matrix.jacobiRotationParams`, `Matrix.jacobiEvpStep`,
    `Matrix.jacobiEvpIter`, `Matrix.isSymm_jacobiEvpIter`, `Matrix.eigenvalues₀_jacobiEvpIter`,
    `Matrix.offDiagFrobSq_jacobiGivens_eq_sub`.
  - `\label{algo:SVD}`: `Matrix.jacobiSvdStep`, `Matrix.jacobiSvdIter`,
    `Matrix.jacobiSvdIter_gram_eq_jacobiEvpIter`, `Matrix.singularValue_jacobiSvdIter`,
    `Matrix.col_dotProduct_col_jacobiGivens_eq_zero`,
    `Matrix.singularValue_eq_col_norm_of_gram_diag`.
  - Subsection 2.1: `Matrix.qrReorthogonalize`, `Matrix.qrReorthogonalizeFactor`,
    `Matrix.qrReorthogonalize_eq_self_of_orthogonal`,
    `Matrix.spectralNorm_qrReorthogonalize_conj_sub_diagonal_le`,
    `Matrix.offDiagFrobSq_qrReorthogonalize_conj_le`,
    `Matrix.spectralNorm_gram_mul_qrReorthogonalize_sub_diagonal_sq_le`,
    `Matrix.offDiagFrobSq_gram_mul_qrReorthogonalize_le`.

-/

@[expose] public section

namespace Papers.arxiv_2607_23187

open Matrix

/-! ### 1. Jacobi Givens Rotation Matrix `G(c, s, i, j)` -/

section JacobiGivens

/-- Planar Jacobi Givens rotation matrix `G(c, s, i, j) ∈ ℝ^{n × n}` agreeing with `1` outside
`{i, j} × {i, j}` and having `2 × 2` block `[[c, -s], [s, c]]` on `(i, j)` when `i ≠ j`. -/
def jacobiGivens {n : ℕ} (c s : ℝ) (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  givensMatrix i j c (-s)

/-- Definitional formula for `Matrix.jacobiGivens`. -/
theorem jacobiGivens_def {n : ℕ} (c s : ℝ) (i j : Fin n) :
    jacobiGivens c s i j = givensMatrix i j c (-s) := rfl

@[simp, grind =] theorem jacobiGivens_apply_ii {n : ℕ} (c s : ℝ) (i j : Fin n) :
    jacobiGivens c s i j i i = c := by rw [jacobiGivens_def, givensMatrix_apply_pp]

@[simp, grind =] theorem jacobiGivens_apply_ij {n : ℕ} (c s : ℝ) {i j : Fin n} (hij : i ≠ j) :
    jacobiGivens c s i j i j = -s := by rw [jacobiGivens_def, givensMatrix_apply_pq hij]

@[simp, grind =] theorem jacobiGivens_apply_ji {n : ℕ} (c s : ℝ) {i j : Fin n} (hij : i ≠ j) :
    jacobiGivens c s i j j i = s := by
  rw [jacobiGivens_def, givensMatrix_apply_qp hij, star_trivial, neg_neg]

@[simp, grind =] theorem jacobiGivens_apply_jj {n : ℕ} (c s : ℝ) {i j : Fin n} (hij : i ≠ j) :
    jacobiGivens c s i j j j = c := by
  rw [jacobiGivens_def, givensMatrix_apply_qq hij, star_trivial]

@[simp, grind =] theorem jacobiGivens_apply_of_ne {n : ℕ} (c s : ℝ) {i j k l : Fin n}
    (hki : k ≠ i) (hkj : k ≠ j) : jacobiGivens c s i j k l = if k = l then 1 else 0 := by
  rw [jacobiGivens_def, givensMatrix_apply_of_ne_row hki hkj]

@[simp, grind =] theorem jacobiGivens_apply_of_ne_col {n : ℕ} (c s : ℝ) {i j k l : Fin n}
    (hli : l ≠ i) (hlj : l ≠ j) : jacobiGivens c s i j k l = if k = l then 1 else 0 := by
  rw [jacobiGivens_def, givensMatrix_apply_of_ne_col hli hlj]

/-- When `i ≠ j` and `c ^ 2 + s ^ 2 = 1`, `jacobiGivens c s i j ∈ unitaryGroup (Fin n) ℝ`. -/
theorem jacobiGivens_mem_unitaryGroup {n : ℕ} {c s : ℝ} {i j : Fin n}
    (hij : i ≠ j) (hcs : c ^ 2 + s ^ 2 = 1) :
    jacobiGivens c s i j ∈ unitaryGroup (Fin n) ℝ := by
  rw [jacobiGivens_def]
  exact givensMatrix_mem_unitaryGroup hij (by
    simpa only [Real.norm_eq_abs, sq_abs, neg_sq] using hcs)

/-- When `i ≠ j` and `c ^ 2 + s ^ 2 = 1`, `jacobiGivens c s i j ∈ orthogonalGroup (Fin n) ℝ`. -/
theorem jacobiGivens_mem_orthogonalGroup {n : ℕ} {c s : ℝ} {i j : Fin n}
    (hij : i ≠ j) (hcs : c ^ 2 + s ^ 2 = 1) :
    jacobiGivens c s i j ∈ orthogonalGroup (Fin n) ℝ :=
  jacobiGivens_mem_unitaryGroup hij hcs

/-- Left-inverse identity `Gᵀ * G = 1` for a normalized Jacobi Givens rotation. -/
theorem jacobiGivens_transpose_mul_self {n : ℕ} {c s : ℝ} {i j : Fin n}
    (hij : i ≠ j) (hcs : c ^ 2 + s ^ 2 = 1) :
    (jacobiGivens c s i j)ᵀ * jacobiGivens c s i j = 1 :=
  (mem_orthogonalGroup_iff' (Fin n) ℝ).mp (jacobiGivens_mem_orthogonalGroup hij hcs)

/-- Right-inverse identity `G * Gᵀ = 1` for a normalized Jacobi Givens rotation. -/
theorem jacobiGivens_mul_transpose_self {n : ℕ} {c s : ℝ} {i j : Fin n}
    (hij : i ≠ j) (hcs : c ^ 2 + s ^ 2 = 1) :
    jacobiGivens c s i j * (jacobiGivens c s i j)ᵀ = 1 :=
  (mem_orthogonalGroup_iff (Fin n) ℝ).mp (jacobiGivens_mem_orthogonalGroup hij hcs)

/-- When `i ≠ j` and `c ^ 2 + s ^ 2 = 1`, `Matrix.jacobiGivens c s i j` has determinant `1`. -/
theorem det_jacobiGivens {n : ℕ} {c s : ℝ} {i j : Fin n}
    (hij : i ≠ j) (hcs : c ^ 2 + s ^ 2 = 1) : (jacobiGivens c s i j).det = 1 := by
  rw [jacobiGivens_def]
  exact det_givensMatrix hij (by simpa only [Real.norm_eq_abs, sq_abs, neg_sq] using hcs)

/-- Orthogonal congruence by a Jacobi Givens rotation preserves matrix symmetry. -/
theorem isSymm_jacobiGivens_conj {n : ℕ} (c s : ℝ) (i j : Fin n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    ((jacobiGivens c s i j)ᵀ * A * jacobiGivens c s i j).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]

/-- Orthogonal congruence by a normalized Jacobi Givens rotation preserves `eigenvalues₀`. -/
theorem eigenvalues₀_jacobiGivens_conj {n : ℕ} {c s : ℝ} {i j : Fin n}
    (hij : i ≠ j) (hcs : c ^ 2 + s ^ 2 = 1) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hGconj : ((jacobiGivens c s i j)ᵀ * A * jacobiGivens c s i j).IsHermitian) :
    hGconj.eigenvalues₀ = hA.eigenvalues₀ := by
  set G := jacobiGivens c s i j
  have hchar : (Gᵀ * A * G).charpoly = A.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      jacobiGivens_mul_transpose_self hij hcs, Matrix.one_mul]
  have heig := (hGconj.eigenvalues_eq_eigenvalues_iff hA).mpr hchar
  funext k
  rw [← hGconj.eigenvalues_apply_equivOfCardEq k, ← hA.eigenvalues_apply_equivOfCardEq k, heig]

private lemma sum_jacobiGivens_col_pair {n : ℕ} (c s : ℝ) {i j k : Fin n} (hij : i ≠ j)
    (hk : k = i ∨ k = j) (f : Fin n → ℝ) :
    ∑ r : Fin n, jacobiGivens c s i j r k * f r =
      jacobiGivens c s i j i k * f i + jacobiGivens c s i j j k * f j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hrest : ∑ r ∈ (Finset.univ.erase i).erase j, jacobiGivens c s i j r k * f r = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
    have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    have hrk : r ≠ k := hk.elim (· ▸ hri) (· ▸ hrj)
    simp [hri, hrj, hrk]
  rw [hrest, add_zero]

private lemma sum_jacobiGivens_col_of_ne {n : ℕ} (c s : ℝ) {i j k : Fin n}
    (hki : k ≠ i) (hkj : k ≠ j) (f : Fin n → ℝ) :
    ∑ r : Fin n, jacobiGivens c s i j r k * f r = f k := by
  rw [Finset.sum_eq_single k]
  · simp [hki, hkj]
  · intro r _ hrk; simp [hki, hkj, hrk]
  · exact fun hk ↦ absurd (Finset.mem_univ k) hk

private lemma transpose_jacobiGivens_mul_apply {n : ℕ} (c s : ℝ) {i j : Fin n} (hij : i ≠ j)
    (A : Matrix (Fin n) (Fin n) ℝ) (l : Fin n) :
    ((jacobiGivens c s i j)ᵀ * A) i l = c * A i l + s * A j l ∧
    ((jacobiGivens c s i j)ᵀ * A) j l = -s * A i l + c * A j l := by
  refine ⟨?_, ?_⟩ <;> simp only [Matrix.mul_apply, transpose_apply]
  · simpa only [jacobiGivens_apply_ii, jacobiGivens_apply_ji c s hij] using
      sum_jacobiGivens_col_pair c s hij (Or.inl rfl) (fun r ↦ A r l)
  · simpa only [jacobiGivens_apply_ij c s hij, jacobiGivens_apply_jj c s hij] using
      sum_jacobiGivens_col_pair c s hij (Or.inr rfl) (fun r ↦ A r l)

private lemma mul_jacobiGivens_apply {n : ℕ} (c s : ℝ) {i j : Fin n} (hij : i ≠ j)
    (M : Matrix (Fin n) (Fin n) ℝ) (u : Fin n) :
    (M * jacobiGivens c s i j) u i = c * M u i + s * M u j ∧
    (M * jacobiGivens c s i j) u j = -s * M u i + c * M u j := by
  refine ⟨?_, ?_⟩ <;> rw [Matrix.mul_apply]
  · simpa only [mul_comm (M u _), jacobiGivens_apply_ii, jacobiGivens_apply_ji c s hij] using
      sum_jacobiGivens_col_pair c s hij (Or.inl rfl) (M u)
  · simpa only [mul_comm (M u _), jacobiGivens_apply_ij c s hij, jacobiGivens_apply_jj c s hij]
      using sum_jacobiGivens_col_pair c s hij (Or.inr rfl) (M u)

private lemma transpose_jacobiGivens_mul_apply_of_ne {n : ℕ} (c s : ℝ) {i j k : Fin n}
    (hki : k ≠ i) (hkj : k ≠ j) (A : Matrix (Fin n) (Fin n) ℝ) (l : Fin n) :
    ((jacobiGivens c s i j)ᵀ * A) k l = A k l := by
  simpa only [Matrix.mul_apply, transpose_apply] using
    sum_jacobiGivens_col_of_ne c s hki hkj (fun r ↦ A r l)

private lemma mul_jacobiGivens_apply_of_ne {n : ℕ} (c s : ℝ) {i j k : Fin n}
    (hki : k ≠ i) (hkj : k ≠ j) (M : Matrix (Fin n) (Fin n) ℝ) (u : Fin n) :
    (M * jacobiGivens c s i j) u k = M u k := by
  rw [Matrix.mul_apply]
  simpa only [mul_comm (M u _)] using sum_jacobiGivens_col_of_ne c s hki hkj (M u)

/-- Entrywise `(i, i)` formula under Jacobi Givens congruence for symmetric `A`. -/
theorem jacobiGivens_conj_apply_ii {n : ℕ} (c s : ℝ) {i j : Fin n} (hij : i ≠ j)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    ((jacobiGivens c s i j)ᵀ * A * jacobiGivens c s i j) i i =
      c ^ 2 * A i i + 2 * c * s * A i j + s ^ 2 * A j j := by
  rw [(mul_jacobiGivens_apply c s hij _ i).1, (transpose_jacobiGivens_mul_apply c s hij A i).1,
    (transpose_jacobiGivens_mul_apply c s hij A j).1, hA.apply i j]; ring

/-- Entrywise `(j, j)` formula under Jacobi Givens congruence for symmetric `A`. -/
theorem jacobiGivens_conj_apply_jj {n : ℕ} (c s : ℝ) {i j : Fin n} (hij : i ≠ j)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    ((jacobiGivens c s i j)ᵀ * A * jacobiGivens c s i j) j j =
      s ^ 2 * A i i - 2 * c * s * A i j + c ^ 2 * A j j := by
  rw [(mul_jacobiGivens_apply c s hij _ j).2, (transpose_jacobiGivens_mul_apply c s hij A i).2,
    (transpose_jacobiGivens_mul_apply c s hij A j).2, hA.apply i j]; ring

/-- Entrywise `(i, j)` formula under Jacobi Givens congruence for symmetric `A`. -/
theorem jacobiGivens_conj_apply_ij {n : ℕ} (c s : ℝ) {i j : Fin n} (hij : i ≠ j)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    ((jacobiGivens c s i j)ᵀ * A * jacobiGivens c s i j) i j =
      (c ^ 2 - s ^ 2) * A i j + c * s * (A j j - A i i) := by
  rw [(mul_jacobiGivens_apply c s hij _ i).2, (transpose_jacobiGivens_mul_apply c s hij A i).1,
    (transpose_jacobiGivens_mul_apply c s hij A j).1, hA.apply i j]; ring

/-- Entrywise `(i, k)` formula under Jacobi Givens congruence for `k ∉ {i, j}`. -/
theorem jacobiGivens_conj_apply_ik {n : ℕ} (c s : ℝ) {i j k : Fin n}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (A : Matrix (Fin n) (Fin n) ℝ) :
    ((jacobiGivens c s i j)ᵀ * A * jacobiGivens c s i j) i k = c * A i k + s * A j k := by
  rw [mul_jacobiGivens_apply_of_ne c s hki hkj, (transpose_jacobiGivens_mul_apply c s hij A k).1]

/-- Entrywise `(j, k)` formula under Jacobi Givens congruence for `k ∉ {i, j}`. -/
theorem jacobiGivens_conj_apply_jk {n : ℕ} (c s : ℝ) {i j k : Fin n}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (A : Matrix (Fin n) (Fin n) ℝ) :
    ((jacobiGivens c s i j)ᵀ * A * jacobiGivens c s i j) j k = -s * A i k + c * A j k := by
  rw [mul_jacobiGivens_apply_of_ne c s hki hkj, (transpose_jacobiGivens_mul_apply c s hij A k).2]

/-- Entrywise `(k, i)` formula under Jacobi Givens congruence for `k ∉ {i, j}`. -/
theorem jacobiGivens_conj_apply_ki {n : ℕ} (c s : ℝ) {i j k : Fin n}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (A : Matrix (Fin n) (Fin n) ℝ) :
    ((jacobiGivens c s i j)ᵀ * A * jacobiGivens c s i j) k i = c * A k i + s * A k j := by
  rw [(mul_jacobiGivens_apply c s hij _ k).1, transpose_jacobiGivens_mul_apply_of_ne c s hki hkj,
    transpose_jacobiGivens_mul_apply_of_ne c s hki hkj]

/-- Entrywise `(k, j)` formula under Jacobi Givens congruence for `k ∉ {i, j}`. -/
theorem jacobiGivens_conj_apply_kj {n : ℕ} (c s : ℝ) {i j k : Fin n}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (A : Matrix (Fin n) (Fin n) ℝ) :
    ((jacobiGivens c s i j)ᵀ * A * jacobiGivens c s i j) k j = -s * A k i + c * A k j := by
  rw [(mul_jacobiGivens_apply c s hij _ k).2, transpose_jacobiGivens_mul_apply_of_ne c s hki hkj,
    transpose_jacobiGivens_mul_apply_of_ne c s hki hkj]

/-- Outside rows and columns `i, j`, Jacobi Givens congruence leaves entries unchanged. -/
theorem jacobiGivens_conj_apply_of_ne {n : ℕ} (c s : ℝ) {i j k l : Fin n}
    (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j) (A : Matrix (Fin n) (Fin n) ℝ) :
    ((jacobiGivens c s i j)ᵀ * A * jacobiGivens c s i j) k l = A k l := by
  rw [mul_jacobiGivens_apply_of_ne c s hli hlj, transpose_jacobiGivens_mul_apply_of_ne c s hki hkj]

end JacobiGivens

/-! ### 2. Off-Diagonal Frobenius Energy and Constructive 2x2 Diagonalization -/

section OffDiagAndRotation

/-- Sum of squares of all off-diagonal entries of `A : Matrix (Fin n) (Fin n) ℝ`. -/
def offDiagFrobSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (A i j) ^ 2 else 0

/-- Definitional expansion of `Matrix.offDiagFrobSq`. -/
theorem offDiagFrobSq_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    offDiagFrobSq A = ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (A i j) ^ 2 else 0 := rfl

/-- `Matrix.offDiagFrobSq` is always nonnegative. -/
theorem offDiagFrobSq_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ offDiagFrobSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

/-- `Matrix.offDiagFrobSq A` vanishes if and only if every off-diagonal entry of `A` is `0`. -/
theorem offDiagFrobSq_eq_zero_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    offDiagFrobSq A = 0 ↔ ∀ i j : Fin n, i ≠ j → A i j = 0 := by
  rw [offDiagFrobSq_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity]
  refine ⟨fun h i j hij ↦ ?_, fun h i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_⟩
  · have hi := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
      by split_ifs <;> positivity).mp (h i (Finset.mem_univ i)) j (Finset.mem_univ j)
    simpa [hij] using hi
  · split_ifs with hij
    · simp [h i j hij]
    · rfl

/-- `Matrix.offDiagFrobSq A` vanishes if and only if `A` is diagonal. -/
theorem offDiagFrobSq_eq_zero_iff_isDiag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    offDiagFrobSq A = 0 ↔ A.IsDiag :=
  (offDiagFrobSq_eq_zero_iff A).trans ⟨fun h _ _ hij ↦ h _ _ hij, fun h _ _ hij ↦ h hij⟩

section FrobeniusEnergy

open scoped Matrix.Norms.Frobenius

/-- Under `Matrix.Norms.Frobenius`, `offDiagFrobSq A = ‖A‖ ^ 2 - ∑ i, (A i i) ^ 2`. -/
theorem offDiagFrobSq_eq_frob_norm_sq_sub_diag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    offDiagFrobSq A = ‖A‖ ^ 2 - ∑ i : Fin n, (A i i) ^ 2 := by
  have hnorm : ‖A‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ), frobenius_real_inner_eq_sum_mul]
    simp only [RCLike.re_to_real, ← sq]
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 =
      (∑ i : Fin n, (A i i) ^ 2) + offDiagFrobSq A := by
    rw [offDiagFrobSq_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [(Finset.ne_of_mem_erase hj).symm]
  rw [hnorm, hsplit]; ring

/-- When a normalized Jacobi Givens congruence annihilates `(i, j)` of a symmetric matrix `A`, the
sum of squared diagonal entries increases by `2 * (A i j) ^ 2`. -/
theorem sum_diag_sq_jacobiGivens_eq_add {n : ℕ} {c s : ℝ} {i j : Fin n}
    (hij : i ≠ j) (hcs : c ^ 2 + s ^ 2 = 1) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hzero : ((jacobiGivens c s i j)ᵀ * A * jacobiGivens c s i j) i j = 0) :
    ∑ k : Fin n, (((jacobiGivens c s i j)ᵀ * A * jacobiGivens c s i j) k k) ^ 2 =
      ∑ k : Fin n, (A k k) ^ 2 + 2 * (A i j) ^ 2 := by
  set A' := (jacobiGivens c s i j)ᵀ * A * jacobiGivens c s i j
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, (A' k k) ^ 2 =
      ∑ k ∈ (Finset.univ.erase i).erase j, (A k k) ^ 2 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    dsimp only [A']
    rw [jacobiGivens_conj_apply_of_ne c s
      (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1
      (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1 A]
  have hij' : (c ^ 2 - s ^ 2) * A i j + c * s * (A j j - A i i) = 0 := by
    rwa [← jacobiGivens_conj_apply_ij c s hij hA]
  have halg : (A' i i) ^ 2 + (A' j j) ^ 2 = (A i i) ^ 2 + (A j j) ^ 2 + 2 * (A i j) ^ 2 := by
    dsimp only [A']
    rw [jacobiGivens_conj_apply_ii c s hij hA, jacobiGivens_conj_apply_jj c s hij hA]
    have hpow : (c ^ 2 + s ^ 2) ^ 2 = 1 := by rw [hcs, one_pow]
    linear_combination -(2 * ((c ^ 2 - s ^ 2) * A i j + c * s * (A j j - A i i))) * hij' +
      ((A i i) ^ 2 + (A j j) ^ 2 + 2 * (A i j) ^ 2) * hpow
  rw [hrest]; linarith

/-- When a normalized Jacobi Givens congruence annihilates `(i, j)` of a symmetric matrix `A`, the
off-diagonal Frobenius energy drops by `2 * (A i j) ^ 2`. -/
theorem offDiagFrobSq_jacobiGivens_eq_sub {n : ℕ} {c s : ℝ} {i j : Fin n}
    (hij : i ≠ j) (hcs : c ^ 2 + s ^ 2 = 1) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hzero : ((jacobiGivens c s i j)ᵀ * A * jacobiGivens c s i j) i j = 0) :
    offDiagFrobSq ((jacobiGivens c s i j)ᵀ * A * jacobiGivens c s i j) =
      offDiagFrobSq A - 2 * (A i j) ^ 2 := by
  set G := jacobiGivens c s i j
  have hGu : G ∈ unitaryGroup (Fin n) ℝ := jacobiGivens_mem_unitaryGroup hij hcs
  have hnorm : ‖Gᵀ * A * G‖ = ‖A‖ := by
    rw [frobenius_norm_mul_unitary _ ⟨G, hGu⟩]
    exact frobenius_norm_unitary_mul ⟨Gᵀ, transpose_mem_unitaryGroup_iff.mpr hGu⟩ A
  rw [offDiagFrobSq_eq_frob_norm_sq_sub_diag, offDiagFrobSq_eq_frob_norm_sq_sub_diag, hnorm,
    sum_diag_sq_jacobiGivens_eq_add hij hcs hA hzero]; ring

private lemma offDiagFrobSq_le_card_mul_spectralNorm_sub_diag_sq {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    offDiagFrobSq M ≤ (n : ℝ) * (M - diagonal d).spectralNorm ^ 2 := by
  let D := M - diagonal d
  have hoff_eq : offDiagFrobSq M = offDiagFrobSq D := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij
    · simp [D, diagonal_apply_ne _ hij]
    · rfl
  have hoff_le : offDiagFrobSq M ≤ ‖D‖ ^ 2 := by
    rw [hoff_eq, offDiagFrobSq_eq_frob_norm_sq_sub_diag]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (D i i)]
  have hop := frobenius_norm_le_sqrt_card_mul_l2_opNorm D
  rw [Fintype.card_fin, ← spectralNorm_eq_l2OpNorm D] at hop
  have hsq : ‖D‖ ^ 2 ≤ (Real.sqrt n * D.spectralNorm) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hop 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
  exact hoff_le.trans hsq

end FrobeniusEnergy

/-- Constructive Jacobi Givens rotation parameters `(c, s)` annihilating the `(i, j)` entry of a
symmetric matrix under `G(c, s, i, j)ᵀ A G(c, s, i, j)`. Returns `(1, 0)` when `A i j = 0`. -/
noncomputable def jacobiRotationParams {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : ℝ × ℝ :=
  if A i j = 0 then (1, 0)
  else
    let τ := (A i i - A j j) / (2 * A i j)
    let t := if 0 ≤ τ then 1 / (τ + Real.sqrt (1 + τ ^ 2))
             else -1 / (-τ + Real.sqrt (1 + τ ^ 2))
    let c := 1 / Real.sqrt (1 + t ^ 2)
    (c, t * c)

/-- Definitional formula for `Matrix.jacobiRotationParams`. -/
theorem jacobiRotationParams_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    jacobiRotationParams A i j =
      if A i j = 0 then (1, 0)
      else
        let τ := (A i i - A j j) / (2 * A i j)
        let t := if 0 ≤ τ then 1 / (τ + Real.sqrt (1 + τ ^ 2))
                 else -1 / (-τ + Real.sqrt (1 + τ ^ 2))
        let c := 1 / Real.sqrt (1 + t ^ 2)
        (c, t * c) := rfl

@[simp, grind =] theorem jacobiRotationParams_of_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {i j : Fin n} (h : A i j = 0) : jacobiRotationParams A i j = (1, 0) := by
  simp [jacobiRotationParams_def, h]

private lemma jacobiRotationParams_tangent_eq {τ t : ℝ}
    (ht : t = if 0 ≤ τ then 1 / (τ + Real.sqrt (1 + τ ^ 2))
              else -1 / (-τ + Real.sqrt (1 + τ ^ 2))) : 1 - t ^ 2 = 2 * τ * t := by
  have hrad : 0 < 1 + τ ^ 2 := by positivity
  have hsqrt : 0 < Real.sqrt (1 + τ ^ 2) := Real.sqrt_pos.mpr hrad
  have hsq : Real.sqrt (1 + τ ^ 2) ^ 2 = 1 + τ ^ 2 := Real.sq_sqrt hrad.le
  by_cases hτ : 0 ≤ τ
  · have hden : 0 < τ + Real.sqrt (1 + τ ^ 2) := add_pos_of_nonneg_of_pos hτ hsqrt
    have ht' : t = Real.sqrt (1 + τ ^ 2) - τ := by
      simp only [ht, hτ, ↓reduceIte]; exact div_eq_of_eq_mul hden.ne' (by nlinarith [hsq])
    rw [ht']; nlinarith [hsq]
  · have hden : 0 < -τ + Real.sqrt (1 + τ ^ 2) := add_pos (neg_pos.mpr (lt_of_not_ge hτ)) hsqrt
    have ht' : t = -(τ + Real.sqrt (1 + τ ^ 2)) := by
      simp only [ht, hτ, ↓reduceIte, neg_div, neg_inj]
      exact div_eq_of_eq_mul hden.ne' (by nlinarith [hsq])
    rw [ht']; nlinarith [hsq]

/-- The rotation parameters `(c, s) = jacobiRotationParams A i j` satisfy `c ^ 2 + s ^ 2 = 1`. -/
theorem jacobiRotationParams_sq_add_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (jacobiRotationParams A i j).1 ^ 2 + (jacobiRotationParams A i j).2 ^ 2 = 1 := by
  by_cases hij0 : A i j = 0
  · simp [hij0]
  · simp only [jacobiRotationParams_def, hij0, ↓reduceIte]
    set τ := (A i i - A j j) / (2 * A i j)
    set t := if 0 ≤ τ then 1 / (τ + Real.sqrt (1 + τ ^ 2))
             else -1 / (-τ + Real.sqrt (1 + τ ^ 2))
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have hcs : (1 / Real.sqrt (1 + t ^ 2)) ^ 2 + (t * (1 / Real.sqrt (1 + t ^ 2))) ^ 2 =
        (1 + t ^ 2) / Real.sqrt (1 + t ^ 2) ^ 2 := by ring
    rw [hcs, Real.sq_sqrt hpos.le, div_self hpos.ne']

/-- When `A` is symmetric and `i ≠ j`, conjugating `A` by `jacobiGivens` with
`jacobiRotationParams A i j` annihilates the `(i, j)` entry. -/
theorem jacobiGivens_jacobiRotationParams_apply_ij {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {i j : Fin n} (hij : i ≠ j) :
    ((jacobiGivens (jacobiRotationParams A i j).1 (jacobiRotationParams A i j).2 i j)ᵀ * A *
      jacobiGivens (jacobiRotationParams A i j).1 (jacobiRotationParams A i j).2 i j) i j = 0 := by
  rw [jacobiGivens_conj_apply_ij _ _ hij hA]
  by_cases hij0 : A i j = 0
  · simp [hij0]
  · simp only [jacobiRotationParams_def, hij0, ↓reduceIte]
    set τ := (A i i - A j j) / (2 * A i j)
    set t := if 0 ≤ τ then 1 / (τ + Real.sqrt (1 + τ ^ 2))
             else -1 / (-τ + Real.sqrt (1 + τ ^ 2))
    set c := 1 / Real.sqrt (1 + t ^ 2)
    have htan : 1 - t ^ 2 = 2 * τ * t := jacobiRotationParams_tangent_eq rfl
    have hdiff : A j j - A i i = -(2 * τ * A i j) := by dsimp only [τ]; field_simp [hij0]; ring
    calc
      (c ^ 2 - (t * c) ^ 2) * A i j + c * (t * c) * (A j j - A i i)
          = c ^ 2 * ((1 - t ^ 2) * A i j + t * (A j j - A i i)) := by ring
      _ = c ^ 2 * ((2 * τ * t) * A i j + t * -(2 * τ * A i j)) := by rw [htan, hdiff]
      _ = 0 := by ring

/-- When `i ≠ j`, `jacobiGivens` with `jacobiRotationParams A i j` lies in `orthogonalGroup`. -/
theorem jacobiGivens_jacobiRotationParams_mem_orthogonalGroup {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hij : i ≠ j) :
    jacobiGivens (jacobiRotationParams A i j).1 (jacobiRotationParams A i j).2 i j ∈
      orthogonalGroup (Fin n) ℝ :=
  jacobiGivens_mem_orthogonalGroup hij (jacobiRotationParams_sq_add_sq A i j)

end OffDiagAndRotation

/-! ### 3. Two-Sided Jacobi Eigenvalue and One-Sided SVD Iterations -/

section JacobiAlgorithms

/-- One step of the two-sided Jacobi eigenvalue iteration with pivot rule `pivot`. -/
noncomputable def jacobiEvpStep {n : ℕ} (pivot : Matrix (Fin n) (Fin n) ℝ → Fin n × Fin n)
    (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let p := pivot A
  let cs := jacobiRotationParams A p.1 p.2
  let G := jacobiGivens cs.1 cs.2 p.1 p.2
  Gᵀ * A * G

/-- Definitional expansion of `Matrix.jacobiEvpStep`. -/
theorem jacobiEvpStep_def {n : ℕ} (pivot : Matrix (Fin n) (Fin n) ℝ → Fin n × Fin n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    jacobiEvpStep pivot A =
      (jacobiGivens (jacobiRotationParams A (pivot A).1 (pivot A).2).1
        (jacobiRotationParams A (pivot A).1 (pivot A).2).2 (pivot A).1 (pivot A).2)ᵀ * A *
      jacobiGivens (jacobiRotationParams A (pivot A).1 (pivot A).2).1
        (jacobiRotationParams A (pivot A).1 (pivot A).2).2 (pivot A).1 (pivot A).2 := rfl

/-- `t` steps of the two-sided Jacobi eigenvalue iteration starting from `A`. -/
noncomputable def jacobiEvpIter {n : ℕ} (pivot : Matrix (Fin n) (Fin n) ℝ → Fin n × Fin n)
    (A : Matrix (Fin n) (Fin n) ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => A
  | t + 1 => jacobiEvpStep pivot (jacobiEvpIter pivot A t)

@[simp, grind =] theorem jacobiEvpIter_zero {n : ℕ}
    (pivot : Matrix (Fin n) (Fin n) ℝ → Fin n × Fin n) (A : Matrix (Fin n) (Fin n) ℝ) :
    jacobiEvpIter pivot A 0 = A := rfl

@[simp, grind =] theorem jacobiEvpIter_succ {n : ℕ}
    (pivot : Matrix (Fin n) (Fin n) ℝ → Fin n × Fin n) (A : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    jacobiEvpIter pivot A (t + 1) = jacobiEvpStep pivot (jacobiEvpIter pivot A t) := rfl

/-- One step of `jacobiEvpStep` preserves matrix symmetry. -/
theorem isSymm_jacobiEvpStep {n : ℕ} (pivot : Matrix (Fin n) (Fin n) ℝ → Fin n × Fin n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) : (jacobiEvpStep pivot A).IsSymm :=
  isSymm_jacobiGivens_conj _ _ _ _ hA

/-- Every iterate of `jacobiEvpIter` remains symmetric when `A` is symmetric. -/
theorem isSymm_jacobiEvpIter {n : ℕ} (pivot : Matrix (Fin n) (Fin n) ℝ → Fin n × Fin n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (t : ℕ) :
    (jacobiEvpIter pivot A t).IsSymm := by
  induction t with | zero => exact hA | succ t ih => exact isSymm_jacobiEvpStep pivot ih

/-- Whenever `(pivot A).1 ≠ (pivot A).2`, `jacobiEvpStep` preserves `eigenvalues₀`. -/
theorem eigenvalues₀_jacobiEvpStep {n : ℕ} (pivot : Matrix (Fin n) (Fin n) ℝ → Fin n × Fin n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hp : (pivot A).1 ≠ (pivot A).2)
    (hA : A.IsHermitian) (hStep : (jacobiEvpStep pivot A).IsHermitian) :
    hStep.eigenvalues₀ = hA.eigenvalues₀ :=
  eigenvalues₀_jacobiGivens_conj hp
    (jacobiRotationParams_sq_add_sq A (pivot A).1 (pivot A).2) hA hStep

/-- Whenever `pivot` selects distinct indices on every matrix, every iterate `jacobiEvpIter`
preserves all sorted eigenvalues `eigenvalues₀`. -/
theorem eigenvalues₀_jacobiEvpIter {n : ℕ} (pivot : Matrix (Fin n) (Fin n) ℝ → Fin n × Fin n)
    (hpivot : ∀ M : Matrix (Fin n) (Fin n) ℝ, (pivot M).1 ≠ (pivot M).2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (t : ℕ)
    (hIter : (jacobiEvpIter pivot A t).IsHermitian) :
    hIter.eigenvalues₀ = hA.eigenvalues₀ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ht : (jacobiEvpIter pivot A t).IsHermitian :=
      isHermitian_iff_isSymm.mpr (isSymm_jacobiEvpIter pivot hA.isSymm t)
    exact (eigenvalues₀_jacobiEvpStep pivot (hpivot _) ht hIter).trans (ih ht)

/-- Under `A.IsSymm` and `(pivot A).1 ≠ (pivot A).2`, `jacobiEvpStep` drops `offDiagFrobSq`
by `2 * (A (pivot A).1 (pivot A).2) ^ 2`. -/
theorem offDiagFrobSq_jacobiEvpStep {n : ℕ} (pivot : Matrix (Fin n) (Fin n) ℝ → Fin n × Fin n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hp : (pivot A).1 ≠ (pivot A).2) :
    offDiagFrobSq (jacobiEvpStep pivot A) =
      offDiagFrobSq A - 2 * (A (pivot A).1 (pivot A).2) ^ 2 :=
  offDiagFrobSq_jacobiGivens_eq_sub hp
    (jacobiRotationParams_sq_add_sq A (pivot A).1 (pivot A).2) hA
    (jacobiGivens_jacobiRotationParams_apply_ij hA hp)

/-- The off-diagonal Frobenius energy is nonincreasing along `jacobiEvpIter`. -/
theorem offDiagFrobSq_jacobiEvpIter_antitone {n : ℕ}
    (pivot : Matrix (Fin n) (Fin n) ℝ → Fin n × Fin n)
    (hpivot : ∀ M : Matrix (Fin n) (Fin n) ℝ, (pivot M).1 ≠ (pivot M).2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    Antitone fun t ↦ offDiagFrobSq (jacobiEvpIter pivot A t) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  let A_t := jacobiEvpIter pivot A t
  rw [jacobiEvpIter_succ,
    offDiagFrobSq_jacobiEvpStep pivot (isSymm_jacobiEvpIter pivot hA t) (hpivot A_t)]
  linarith [sq_nonneg (A_t (pivot A_t).1 (pivot A_t).2)]

/-- One step of the one-sided Jacobi SVD iteration on `B : Matrix (Fin m) (Fin n) ℝ`. -/
noncomputable def jacobiSvdStep {m n : ℕ} (pivot : Matrix (Fin n) (Fin n) ℝ → Fin n × Fin n)
    (B : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  let A := Bᵀ * B
  let p := pivot A
  let cs := jacobiRotationParams A p.1 p.2
  B * jacobiGivens cs.1 cs.2 p.1 p.2

/-- Definitional expansion of `Matrix.jacobiSvdStep`. -/
theorem jacobiSvdStep_def {m n : ℕ} (pivot : Matrix (Fin n) (Fin n) ℝ → Fin n × Fin n)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    jacobiSvdStep pivot B = B *
      jacobiGivens (jacobiRotationParams (Bᵀ * B) (pivot (Bᵀ * B)).1 (pivot (Bᵀ * B)).2).1
        (jacobiRotationParams (Bᵀ * B) (pivot (Bᵀ * B)).1 (pivot (Bᵀ * B)).2).2
        (pivot (Bᵀ * B)).1 (pivot (Bᵀ * B)).2 := rfl

/-- `t` steps of the one-sided Jacobi SVD iteration starting from `B`. -/
noncomputable def jacobiSvdIter {m n : ℕ} (pivot : Matrix (Fin n) (Fin n) ℝ → Fin n × Fin n)
    (B : Matrix (Fin m) (Fin n) ℝ) : ℕ → Matrix (Fin m) (Fin n) ℝ
  | 0 => B
  | t + 1 => jacobiSvdStep pivot (jacobiSvdIter pivot B t)

@[simp, grind =] theorem jacobiSvdIter_zero {m n : ℕ}
    (pivot : Matrix (Fin n) (Fin n) ℝ → Fin n × Fin n) (B : Matrix (Fin m) (Fin n) ℝ) :
    jacobiSvdIter pivot B 0 = B := rfl

@[simp, grind =] theorem jacobiSvdIter_succ {m n : ℕ}
    (pivot : Matrix (Fin n) (Fin n) ℝ → Fin n × Fin n) (B : Matrix (Fin m) (Fin n) ℝ) (t : ℕ) :
    jacobiSvdIter pivot B (t + 1) = jacobiSvdStep pivot (jacobiSvdIter pivot B t) := rfl

/-- The Gram matrix after one one-sided Jacobi SVD step equals `jacobiEvpStep pivot (Bᵀ * B)`. -/
theorem jacobiSvdStep_gram_eq_jacobiEvpStep {m n : ℕ}
    (pivot : Matrix (Fin n) (Fin n) ℝ → Fin n × Fin n) (B : Matrix (Fin m) (Fin n) ℝ) :
    (jacobiSvdStep pivot B)ᵀ * jacobiSvdStep pivot B = jacobiEvpStep pivot (Bᵀ * B) := by
  rw [jacobiSvdStep_def, jacobiEvpStep_def, transpose_mul]; simp only [Matrix.mul_assoc]

/-- The Gram matrix after `t` one-sided Jacobi SVD steps equals `jacobiEvpIter pivot (Bᵀ * B) t`. -/
theorem jacobiSvdIter_gram_eq_jacobiEvpIter {m n : ℕ}
    (pivot : Matrix (Fin n) (Fin n) ℝ → Fin n × Fin n) (B : Matrix (Fin m) (Fin n) ℝ) (t : ℕ) :
    (jacobiSvdIter pivot B t)ᵀ * jacobiSvdIter pivot B t = jacobiEvpIter pivot (Bᵀ * B) t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [jacobiSvdIter_succ, jacobiEvpIter_succ, jacobiSvdStep_gram_eq_jacobiEvpStep, ih]

private lemma singularValue_mul_of_orthogonal {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G ∈ orthogonalGroup (Fin n) ℝ) (k : ℕ) :
    (B * G).singularValue k = B.singularValue k := by
  have hGt : Gᵀ.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff, transpose_transpose]
    exact (mem_orthogonalGroup_iff (Fin n) ℝ).mp hG
  simpa only [transpose_transpose] using hGt.singularValue_mul_transpose_right B k

/-- Whenever `(pivot (Bᵀ * B)).1 ≠ (pivot (Bᵀ * B)).2`, `jacobiSvdStep` preserves
singular values. -/
theorem singularValue_jacobiSvdStep {m n : ℕ} (pivot : Matrix (Fin n) (Fin n) ℝ → Fin n × Fin n)
    (B : Matrix (Fin m) (Fin n) ℝ) (hp : (pivot (Bᵀ * B)).1 ≠ (pivot (Bᵀ * B)).2) (k : ℕ) :
    (jacobiSvdStep pivot B).singularValue k = B.singularValue k := by
  rw [jacobiSvdStep_def]
  exact singularValue_mul_of_orthogonal B
    (jacobiGivens_jacobiRotationParams_mem_orthogonalGroup (Bᵀ * B) hp) k

/-- Whenever `pivot` selects distinct indices, every iterate `jacobiSvdIter` preserves all
singular values of `B`. -/
theorem singularValue_jacobiSvdIter {m n : ℕ} (pivot : Matrix (Fin n) (Fin n) ℝ → Fin n × Fin n)
    (hpivot : ∀ M : Matrix (Fin n) (Fin n) ℝ, (pivot M).1 ≠ (pivot M).2)
    (B : Matrix (Fin m) (Fin n) ℝ) (t k : ℕ) :
    (jacobiSvdIter pivot B t).singularValue k = B.singularValue k := by
  induction t with
  | zero => rfl
  | succ t ih => rw [jacobiSvdIter_succ, singularValue_jacobiSvdStep pivot _ (hpivot _) k, ih]

private lemma gram_apply_eq_col_dotProduct {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i j : Fin n) : (Mᵀ * M) i j = M.col i ⬝ᵥ M.col j := by
  simp [Matrix.mul_apply, dotProduct]

private lemma isSymm_gram {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) : (Bᵀ * B).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_transpose]

/-- Single-step column orthogonality: rotating columns `(i, j)` of `B` using
`jacobiRotationParams (Bᵀ * B) i j` makes columns `i` and `j` of `B * G` orthogonal. -/
theorem col_dotProduct_col_jacobiGivens_eq_zero {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    {i j : Fin n} (hij : i ≠ j) :
    let cs := jacobiRotationParams (Bᵀ * B) i j
    let G := jacobiGivens cs.1 cs.2 i j
    (B * G).col i ⬝ᵥ (B * G).col j = 0 := by
  intro cs G; dsimp only [G, cs]
  rw [← gram_apply_eq_col_dotProduct, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ B,
    ← Matrix.mul_assoc]
  exact jacobiGivens_jacobiRotationParams_apply_ij (isSymm_gram B) hij

/-- When `(pivot (Bᵀ * B)).1 ≠ (pivot (Bᵀ * B)).2`, the pivot columns of `jacobiSvdStep pivot B`
are orthogonal. -/
theorem col_dotProduct_col_jacobiSvdStep_eq_zero {m n : ℕ}
    (pivot : Matrix (Fin n) (Fin n) ℝ → Fin n × Fin n) (B : Matrix (Fin m) (Fin n) ℝ)
    (hp : (pivot (Bᵀ * B)).1 ≠ (pivot (Bᵀ * B)).2) :
    (jacobiSvdStep pivot B).col (pivot (Bᵀ * B)).1 ⬝ᵥ
      (jacobiSvdStep pivot B).col (pivot (Bᵀ * B)).2 = 0 := by
  rw [jacobiSvdStep_def]; exact col_dotProduct_col_jacobiGivens_eq_zero B hp

private lemma col_euclidean_norm_sq {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    ‖WithLp.toLp 2 (B.col j)‖ ^ 2 = (Bᵀ * B) j j := by
  rw [EuclideanSpace.norm_sq_eq, gram_apply_eq_col_dotProduct]
  exact Finset.sum_congr rfl fun r _ ↦ by simp [Real.norm_eq_abs, sq]

/-- When `Bᵀ * B` is diagonal and `π` sorts the Euclidean column norms in nonincreasing order,
`B.singularValue k = ‖WithLp.toLp 2 (B.col (π k))‖` for every `k : Fin n`. -/
theorem singularValue_eq_col_norm_of_gram_diag_of_antitone {m n : ℕ}
    {B : Matrix (Fin m) (Fin n) ℝ} (hdiag : (Bᵀ * B).IsDiag) {π : Equiv.Perm (Fin n)}
    (hanti : Antitone fun k : Fin n ↦ ‖WithLp.toLp 2 (B.col (π k))‖) (k : Fin n) :
    B.singularValue k = ‖WithLp.toLp 2 (B.col (π k))‖ := by
  let b₀ := EuclideanSpace.basisFun (Fin n) ℝ
  let e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := b₀.reindex π.symm
  let μ : Fin n → ℝ := fun k ↦ ‖WithLp.toLp 2 (B.col (π k))‖ ^ 2
  have heig : ∀ r : Fin n,
      (LinearMap.adjoint B.toEuclideanLin ∘ₗ B.toEuclideanLin) (e r) = μ r • e r := fun r ↦ by
    have hconj : Bᴴ = Bᵀ := by ext a b; simp [conjTranspose_apply]
    have hcomp : LinearMap.adjoint B.toEuclideanLin ∘ₗ B.toEuclideanLin =
        (Bᵀ * B).toEuclideanLin := by
      rw [← toEuclideanLin_conjTranspose_eq_adjoint, hconj]
      ext x i; simp [toEuclideanLin, toLpLin_apply, mulVec_mulVec]
    have hstd : (Bᵀ * B).toEuclideanLin (b₀ (π r)) = μ r • b₀ (π r) := by
      ext i
      simp only [b₀, EuclideanSpace.basisFun_apply, toEuclideanLin, toLpLin_apply,
        WithLp.ofLp_toLp, PiLp.ofLp_single, mulVec_single, MulOpposite.op_one, one_smul,
        PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, col_apply]
      by_cases hi : i = π r
      · subst hi; simp [μ, col_euclidean_norm_sq]
      · simp [hi, hdiag hi]
    simpa only [e, OrthonormalBasis.reindex_apply, Equiv.symm_symm, hcomp] using hstd
  have hsq : B.singularValue k ^ 2 = μ k := by
    simpa only [singularValue_def] using
      B.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e
        (fun a b hab ↦ pow_le_pow_left₀ (norm_nonneg _) (hanti hab) 2) heig k
  exact (sq_eq_sq₀ (B.singularValue_nonneg k) (norm_nonneg _)).mp hsq

/-- When `Bᵀ * B` is diagonal, there exists a column permutation `π` sorting the Euclidean column
norms in nonincreasing order such that `B.singularValue k = ‖WithLp.toLp 2 (B.col (π k))‖`. -/
theorem singularValue_eq_col_norm_of_gram_diag {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hdiag : (Bᵀ * B).IsDiag) :
    ∃ π : Equiv.Perm (Fin n), Antitone (fun k : Fin n ↦ ‖WithLp.toLp 2 (B.col (π k))‖) ∧
      ∀ k : Fin n, B.singularValue k = ‖WithLp.toLp 2 (B.col (π k))‖ := by
  let d : Fin n → ℝ := fun j ↦ ‖WithLp.toLp 2 (B.col j)‖
  exact ⟨Tuple.sortDesc d, Tuple.antitone_sortDesc d,
    singularValue_eq_col_norm_of_gram_diag_of_antitone hdiag (Tuple.antitone_sortDesc d)⟩

end JacobiAlgorithms

/-! ### 4. Mixed-Precision QR Reorthogonalization and Preconditioning -/

section MixedPrecisionPreconditioning

/-- QR reorthogonalization `V` of `V_l : Matrix (Fin n) (Fin n) ℝ` via Householder QR. -/
noncomputable def qrReorthogonalize {n : ℕ} (V_l : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := (exists_qr_factorization V_l).choose

/-- Upper-triangular factor `R` paired with `V = qrReorthogonalize V_l` in `V_l = V * R`. -/
noncomputable def qrReorthogonalizeFactor {n : ℕ} (V_l : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := (exists_qr_factorization V_l).choose_spec.2.choose

/-- `qrReorthogonalize V_l` belongs to `unitaryGroup (Fin n) ℝ`. -/
theorem qrReorthogonalize_mem_unitaryGroup {n : ℕ} (V_l : Matrix (Fin n) (Fin n) ℝ) :
    qrReorthogonalize V_l ∈ unitaryGroup (Fin n) ℝ := (exists_qr_factorization V_l).choose_spec.1

/-- `qrReorthogonalize V_l` belongs to `orthogonalGroup (Fin n) ℝ`. -/
theorem qrReorthogonalize_mem_orthogonalGroup {n : ℕ} (V_l : Matrix (Fin n) (Fin n) ℝ) :
    qrReorthogonalize V_l ∈ orthogonalGroup (Fin n) ℝ := qrReorthogonalize_mem_unitaryGroup V_l

/-- Column orthonormality `Vᵀ * V = 1` of `V = qrReorthogonalize V_l`. -/
theorem qrReorthogonalize_transpose_mul_self {n : ℕ} (V_l : Matrix (Fin n) (Fin n) ℝ) :
    (qrReorthogonalize V_l)ᵀ * qrReorthogonalize V_l = 1 :=
  (mem_orthogonalGroup_iff' (Fin n) ℝ).mp (qrReorthogonalize_mem_orthogonalGroup V_l)

/-- Row orthonormality `V * Vᵀ = 1` of `V = qrReorthogonalize V_l`. -/
theorem qrReorthogonalize_mul_transpose_self {n : ℕ} (V_l : Matrix (Fin n) (Fin n) ℝ) :
    qrReorthogonalize V_l * (qrReorthogonalize V_l)ᵀ = 1 :=
  (mem_orthogonalGroup_iff (Fin n) ℝ).mp (qrReorthogonalize_mem_orthogonalGroup V_l)

/-- The QR factor `qrReorthogonalizeFactor V_l` is upper triangular. -/
theorem qrReorthogonalizeFactor_isUpperTriangular {n : ℕ} (V_l : Matrix (Fin n) (Fin n) ℝ) :
    (qrReorthogonalizeFactor V_l).IsUpperTriangular :=
  isUpperTrapezoidal_iff_isUpperTriangular.mp
    (exists_qr_factorization V_l).choose_spec.2.choose_spec.1

/-- Every diagonal entry of `qrReorthogonalizeFactor V_l` is nonnegative. -/
theorem qrReorthogonalizeFactor_diag_nonneg {n : ℕ} (V_l : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    0 ≤ qrReorthogonalizeFactor V_l j j :=
  (exists_qr_factorization V_l).choose_spec.2.choose_spec.2.1 j j rfl

/-- Exact QR factorization identity `V_l = qrReorthogonalize V_l * qrReorthogonalizeFactor V_l`. -/
theorem qrReorthogonalize_mul_factor {n : ℕ} (V_l : Matrix (Fin n) (Fin n) ℝ) :
    V_l = qrReorthogonalize V_l * qrReorthogonalizeFactor V_l :=
  (exists_qr_factorization V_l).choose_spec.2.choose_spec.2.2

/-- Gram preservation `Rᵀ * R = V_lᵀ * V_l` for `R = qrReorthogonalizeFactor V_l`. -/
theorem qrReorthogonalizeFactor_transpose_mul_self {n : ℕ} (V_l : Matrix (Fin n) (Fin n) ℝ) :
    (qrReorthogonalizeFactor V_l)ᵀ * qrReorthogonalizeFactor V_l = V_lᵀ * V_l := by
  set V := qrReorthogonalize V_l; set R := qrReorthogonalizeFactor V_l
  calc
    Rᵀ * R = Rᵀ * (Vᵀ * V) * R := by rw [qrReorthogonalize_transpose_mul_self, Matrix.mul_one]
    _ = (V * R)ᵀ * (V * R) := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = V_lᵀ * V_l := by rw [← qrReorthogonalize_mul_factor]

/-- QR reorthogonalization fixes matrices that are already orthogonal. -/
theorem qrReorthogonalize_eq_self_of_orthogonal {n : ℕ} {V_l : Matrix (Fin n) (Fin n) ℝ}
    (hV_l : V_lᵀ * V_l = 1) : qrReorthogonalize V_l = V_l := by
  set R := qrReorthogonalizeFactor V_l
  have hRt : R.IsUpperTriangular := qrReorthogonalizeFactor_isUpperTriangular V_l
  have hgram : Rᵀ * R = 1 := (qrReorthogonalizeFactor_transpose_mul_self V_l).trans hV_l
  have hRu : R ∈ unitaryGroup (Fin n) ℝ := by
    rwa [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hdet_sq : R.det ^ 2 = 1 := by
    rw [sq]; nth_rw 1 [← det_transpose R]; rw [← det_mul, hgram, det_one]
  have hdet_ne : R.det ≠ 0 := fun h0 ↦ by simp [h0] at hdet_sq
  rw [det_of_isUpperTriangular hRt] at hdet_ne
  have hRpos : ∀ j : Fin n, 0 < R j j := fun j ↦
    lt_of_le_of_ne (qrReorthogonalizeFactor_diag_nonneg V_l j)
      ((Finset.prod_ne_zero_iff.mp hdet_ne) j (Finset.mem_univ j)).symm
  calc
    qrReorthogonalize V_l = qrReorthogonalize V_l * R := by
      rw [hRt.eq_one_of_mem_unitaryGroup hRu hRpos, Matrix.mul_one]
    _ = V_l := (qrReorthogonalize_mul_factor V_l).symm

/-- Quantitative spectral-norm preconditioning error for symmetric eigenvalue Jacobi: if
`Vᵀ * V = 1`, `(V_l - V).spectralNorm ≤ η`, and
`(A - V_l * diagonal lam_l * V_lᵀ).spectralNorm ≤ ε`, then
`(Vᵀ * A * V - diagonal lam_l).spectralNorm` is at most
`ε + (2 * V_l.spectralNorm + η) * (diagonal lam_l).spectralNorm * η`. -/
theorem spectralNorm_orthogonal_conj_sub_diagonal_le {n : ℕ}
    {A V V_l : Matrix (Fin n) (Fin n) ℝ} {lam_l : Fin n → ℝ} {ε η : ℝ}
    (hV : Vᵀ * V = 1) (hη : (V_l - V).spectralNorm ≤ η)
    (hε : (A - V_l * diagonal lam_l * V_lᵀ).spectralNorm ≤ ε) :
    (Vᵀ * A * V - diagonal lam_l).spectralNorm ≤
      ε + (2 * V_l.spectralNorm + η) * (diagonal lam_l).spectralNorm * η := by
  set D := diagonal lam_l; set E := A - V_l * D * V_lᵀ; set Δ := V_l - V
  have hV_orth : V.IsOrthonormalCols := isOrthonormalCols_iff.mpr hV
  have hV_cancel : Vᵀ * (V * D * Vᵀ) * V = D := by
    calc
      Vᵀ * (V * D * Vᵀ) * V = (Vᵀ * V) * D * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
      _ = D := by rw [hV, Matrix.one_mul, Matrix.mul_one]
  have hident : Vᵀ * A * V - D = Vᵀ * E * V + Vᵀ * (Δ * D * V_lᵀ + V * D * Δᵀ) * V := by
    have hdiff : V_l * D * V_lᵀ - V * D * Vᵀ = Δ * D * V_lᵀ + V * D * Δᵀ := by
      simp only [Δ, transpose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
    calc
      Vᵀ * A * V - D = Vᵀ * A * V - Vᵀ * (V * D * Vᵀ) * V := by rw [hV_cancel]
      _ = Vᵀ * (E + (V_l * D * V_lᵀ - V * D * Vᵀ)) * V := by
        simp only [E, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]; abel
      _ = Vᵀ * E * V + Vᵀ * (Δ * D * V_lᵀ + V * D * Δᵀ) * V := by
        rw [hdiff, Matrix.mul_add, Matrix.add_mul]
  have hV_norm : V.spectralNorm ≤ V_l.spectralNorm + η := by
    rw [show V = V_l - Δ by simp [Δ]]
    exact (spectralNorm_sub_le V_l Δ).trans (add_le_add le_rfl hη)
  have hΔ_nn : 0 ≤ η := (spectralNorm_nonneg Δ).trans hη
  have hterm1 : (Vᵀ * E * V).spectralNorm ≤ ε :=
    (spectralNorm_transpose_mul_mul_le hV_orth hV_orth E).trans hε
  have hterm2a : (Δ * D * V_lᵀ).spectralNorm ≤ η * D.spectralNorm * V_l.spectralNorm := by
    refine (spectralNorm_mul_le _ _).trans ?_
    rw [spectralNorm_transpose]
    exact mul_le_mul_of_nonneg_right
      ((spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hη (spectralNorm_nonneg _)))
      (spectralNorm_nonneg _)
  have hterm2b : (V * D * Δᵀ).spectralNorm ≤ (V_l.spectralNorm + η) * D.spectralNorm * η := by
    refine (spectralNorm_mul_le _ _).trans ?_
    rw [spectralNorm_transpose]
    exact mul_le_mul ((spectralNorm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hV_norm (spectralNorm_nonneg _)))
      hη (spectralNorm_nonneg _)
      (mul_nonneg (add_nonneg (spectralNorm_nonneg _) hΔ_nn) (spectralNorm_nonneg _))
  have hterm2 : (Vᵀ * (Δ * D * V_lᵀ + V * D * Δᵀ) * V).spectralNorm ≤
      (2 * V_l.spectralNorm + η) * D.spectralNorm * η := by
    refine (spectralNorm_transpose_mul_mul_le hV_orth hV_orth _).trans ?_
    refine (spectralNorm_add_le _ _).trans ?_; linarith
  rw [hident]
  exact (spectralNorm_add_le _ _).trans (add_le_add hterm1 hterm2)

/-- Specialization of `spectralNorm_orthogonal_conj_sub_diagonal_le` to
`V = qrReorthogonalize V_l`. -/
theorem spectralNorm_qrReorthogonalize_conj_sub_diagonal_le {n : ℕ}
    {A V_l : Matrix (Fin n) (Fin n) ℝ} {lam_l : Fin n → ℝ} {ε η : ℝ}
    (hη : (V_l - qrReorthogonalize V_l).spectralNorm ≤ η)
    (hε : (A - V_l * diagonal lam_l * V_lᵀ).spectralNorm ≤ ε) :
    ((qrReorthogonalize V_l)ᵀ * A * qrReorthogonalize V_l - diagonal lam_l).spectralNorm ≤
      ε + (2 * V_l.spectralNorm + η) * (diagonal lam_l).spectralNorm * η :=
  spectralNorm_orthogonal_conj_sub_diagonal_le (qrReorthogonalize_transpose_mul_self V_l) hη hε

/-- Quantitative off-diagonal Frobenius energy bound for `Vᵀ * A * V` when `Vᵀ * V = 1`. -/
theorem offDiagFrobSq_orthogonal_conj_le {n : ℕ}
    {A V V_l : Matrix (Fin n) (Fin n) ℝ} {lam_l : Fin n → ℝ} {ε η : ℝ}
    (hV : Vᵀ * V = 1) (hη : (V_l - V).spectralNorm ≤ η)
    (hε : (A - V_l * diagonal lam_l * V_lᵀ).spectralNorm ≤ ε) :
    offDiagFrobSq (Vᵀ * A * V) ≤
      (n : ℝ) * (ε + (2 * V_l.spectralNorm + η) * (diagonal lam_l).spectralNorm * η) ^ 2 :=
  (offDiagFrobSq_le_card_mul_spectralNorm_sub_diag_sq (Vᵀ * A * V) lam_l).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (spectralNorm_nonneg _)
      (spectralNorm_orthogonal_conj_sub_diagonal_le hV hη hε) 2) (Nat.cast_nonneg n))

/-- Off-diagonal Frobenius bound for `(qrReorthogonalize V_l)ᵀ * A * qrReorthogonalize V_l`. -/
theorem offDiagFrobSq_qrReorthogonalize_conj_le {n : ℕ}
    {A V_l : Matrix (Fin n) (Fin n) ℝ} {lam_l : Fin n → ℝ} {ε η : ℝ}
    (hη : (V_l - qrReorthogonalize V_l).spectralNorm ≤ η)
    (hε : (A - V_l * diagonal lam_l * V_lᵀ).spectralNorm ≤ ε) :
    offDiagFrobSq ((qrReorthogonalize V_l)ᵀ * A * qrReorthogonalize V_l) ≤
      (n : ℝ) * (ε + (2 * V_l.spectralNorm + η) * (diagonal lam_l).spectralNorm * η) ^ 2 :=
  offDiagFrobSq_orthogonal_conj_le (qrReorthogonalize_transpose_mul_self V_l) hη hε

/-- One-sided SVD preconditioning error: if `Vᵀ * V = 1`, `(V_l - V).spectralNorm ≤ η`, and
`(B - U_l * diagonal sig_l * V_lᵀ).spectralNorm ≤ ε`, then
`(B * V - U_l * diagonal sig_l).spectralNorm` is at most
`ε + U_l.spectralNorm * (diagonal sig_l).spectralNorm * η`. -/
theorem spectralNorm_mul_orthogonal_sub_le {m n : ℕ}
    {B : Matrix (Fin m) (Fin n) ℝ} {U_l : Matrix (Fin m) (Fin n) ℝ}
    {V V_l : Matrix (Fin n) (Fin n) ℝ} {sig_l : Fin n → ℝ} {ε η : ℝ}
    (hV : Vᵀ * V = 1) (hη : (V_l - V).spectralNorm ≤ η)
    (hε : (B - U_l * diagonal sig_l * V_lᵀ).spectralNorm ≤ ε) :
    (B * V - U_l * diagonal sig_l).spectralNorm ≤
      ε + U_l.spectralNorm * (diagonal sig_l).spectralNorm * η := by
  set S := diagonal sig_l
  have hV_orth : V.IsOrthonormalCols := isOrthonormalCols_iff.mpr hV
  have hident : B * V - U_l * S = (B - U_l * S * V_lᵀ) * V + U_l * S * (V_l - V)ᵀ * V := by
    symm
    calc
      (B - U_l * S * V_lᵀ) * V + U_l * S * (V_l - V)ᵀ * V
          = B * V - U_l * S * V_lᵀ * V + U_l * S * V_lᵀ * V - U_l * S * (Vᵀ * V) := by
            simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
      _ = B * V - U_l * S := by rw [hV, Matrix.mul_one]; abel
  have h1 : ((B - U_l * S * V_lᵀ) * V).spectralNorm ≤ ε :=
    (spectralNorm_mul_le _ _).trans <|
      (mul_le_mul hε hV_orth.spectralNorm_le_one (spectralNorm_nonneg _)
        ((spectralNorm_nonneg _).trans hε)).trans_eq (mul_one _)
  have h2 : (U_l * S * (V_l - V)ᵀ * V).spectralNorm ≤ U_l.spectralNorm * S.spectralNorm * η := by
    refine (spectralNorm_mul_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left hV_orth.spectralNorm_le_one (spectralNorm_nonneg _)).trans ?_
    rw [mul_one]; refine (spectralNorm_mul_le _ _).trans ?_; rw [spectralNorm_transpose]
    exact mul_le_mul (spectralNorm_mul_le _ _) hη (spectralNorm_nonneg _)
      (mul_nonneg (spectralNorm_nonneg _) (spectralNorm_nonneg _))
  rw [hident]; exact (spectralNorm_add_le _ _).trans (add_le_add h1 h2)

/-- Quantitative Gram error bound for `(B * V)ᵀ * (B * V)` when `Vᵀ * V = 1`. -/
theorem spectralNorm_gram_mul_orthogonal_sub_diagonal_sq_le {m n : ℕ}
    {B : Matrix (Fin m) (Fin n) ℝ} {U_l : Matrix (Fin m) (Fin n) ℝ}
    {V V_l : Matrix (Fin n) (Fin n) ℝ} {sig_l : Fin n → ℝ} {ε η δ : ℝ}
    (hV : Vᵀ * V = 1) (hη : (V_l - V).spectralNorm ≤ η)
    (hε : (B - U_l * diagonal sig_l * V_lᵀ).spectralNorm ≤ ε)
    (hδ : (U_lᵀ * U_l - 1).spectralNorm ≤ δ) :
    ((B * V)ᵀ * (B * V) - diagonal (fun j ↦ sig_l j ^ 2)).spectralNorm ≤
      (diagonal sig_l).spectralNorm ^ 2 * δ +
        (U_l.spectralNorm * (diagonal sig_l).spectralNorm + B.spectralNorm) *
          (ε + U_l.spectralNorm * (diagonal sig_l).spectralNorm * η) := by
  set S := diagonal sig_l; set ΔB := B * V - U_l * S
  have hV_orth : V.IsOrthonormalCols := isOrthonormalCols_iff.mpr hV
  have hΔB_le : ΔB.spectralNorm ≤ ε + U_l.spectralNorm * S.spectralNorm * η :=
    spectralNorm_mul_orthogonal_sub_le hV hη hε
  have hS_sq : S * S = diagonal (fun j ↦ sig_l j ^ 2) := by
    rw [diagonal_mul_diagonal]; congr 1; funext j; exact (sq (sig_l j)).symm
  have hSt : Sᵀ = S := diagonal_transpose sig_l
  have hident : (B * V)ᵀ * (B * V) - diagonal (fun j ↦ sig_l j ^ 2) =
      S * (U_lᵀ * U_l - 1) * S + (U_l * S)ᵀ * ΔB + ΔBᵀ * (B * V) := by
    rw [← hS_sq]
    simp only [ΔB, transpose_sub, transpose_mul, hSt, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc, Matrix.one_mul]; abel
  have hterm1 : (S * (U_lᵀ * U_l - 1) * S).spectralNorm ≤ S.spectralNorm ^ 2 * δ := by
    refine (spectralNorm_mul_le _ _).trans ?_
    refine (mul_le_mul ((spectralNorm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left hδ (spectralNorm_nonneg _))) le_rfl (spectralNorm_nonneg _)
      (mul_nonneg (spectralNorm_nonneg _) ((spectralNorm_nonneg _).trans hδ))).trans_eq ?_; ring
  have hterm2 : ((U_l * S)ᵀ * ΔB).spectralNorm ≤
      U_l.spectralNorm * S.spectralNorm * (ε + U_l.spectralNorm * S.spectralNorm * η) := by
    refine (spectralNorm_mul_le _ _).trans ?_; rw [spectralNorm_transpose]
    exact mul_le_mul (spectralNorm_mul_le _ _) hΔB_le (spectralNorm_nonneg _)
      (mul_nonneg (spectralNorm_nonneg _) (spectralNorm_nonneg _))
  have hBV_le : (B * V).spectralNorm ≤ B.spectralNorm := (spectralNorm_mul_le _ _).trans
    (mul_le_of_le_one_right (spectralNorm_nonneg _) hV_orth.spectralNorm_le_one)
  have hterm3 : (ΔBᵀ * (B * V)).spectralNorm ≤
      B.spectralNorm * (ε + U_l.spectralNorm * S.spectralNorm * η) := by
    refine (spectralNorm_mul_le _ _).trans ?_; rw [spectralNorm_transpose, mul_comm]
    exact mul_le_mul hBV_le hΔB_le (spectralNorm_nonneg _) (spectralNorm_nonneg _)
  rw [hident]
  have hsum := (spectralNorm_add_le _ _).trans
    (add_le_add ((spectralNorm_add_le _ _).trans (add_le_add hterm1 hterm2)) hterm3)
  linarith

/-- Quantitative Gram error bound for the QR-reorthogonalized SVD preconditioner `B * V` with
`V = qrReorthogonalize V_l`. -/
theorem spectralNorm_gram_mul_qrReorthogonalize_sub_diagonal_sq_le {m n : ℕ}
    {B : Matrix (Fin m) (Fin n) ℝ} {U_l : Matrix (Fin m) (Fin n) ℝ}
    {V_l : Matrix (Fin n) (Fin n) ℝ} {sig_l : Fin n → ℝ} {ε η δ : ℝ}
    (hη : (V_l - qrReorthogonalize V_l).spectralNorm ≤ η)
    (hε : (B - U_l * diagonal sig_l * V_lᵀ).spectralNorm ≤ ε)
    (hδ : (U_lᵀ * U_l - 1).spectralNorm ≤ δ) :
    ((B * qrReorthogonalize V_l)ᵀ * (B * qrReorthogonalize V_l) -
        diagonal (fun j ↦ sig_l j ^ 2)).spectralNorm ≤
      (diagonal sig_l).spectralNorm ^ 2 * δ +
        (U_l.spectralNorm * (diagonal sig_l).spectralNorm + B.spectralNorm) *
          (ε + U_l.spectralNorm * (diagonal sig_l).spectralNorm * η) :=
  spectralNorm_gram_mul_orthogonal_sub_diagonal_sq_le
    (qrReorthogonalize_transpose_mul_self V_l) hη hε hδ

/-- Off-diagonal Gram Frobenius bound for the QR-reorthogonalized SVD preconditioner `B * V`. -/
theorem offDiagFrobSq_gram_mul_qrReorthogonalize_le {m n : ℕ}
    {B : Matrix (Fin m) (Fin n) ℝ} {U_l : Matrix (Fin m) (Fin n) ℝ}
    {V_l : Matrix (Fin n) (Fin n) ℝ} {sig_l : Fin n → ℝ} {ε η δ : ℝ}
    (hη : (V_l - qrReorthogonalize V_l).spectralNorm ≤ η)
    (hε : (B - U_l * diagonal sig_l * V_lᵀ).spectralNorm ≤ ε)
    (hδ : (U_lᵀ * U_l - 1).spectralNorm ≤ δ) :
    offDiagFrobSq ((B * qrReorthogonalize V_l)ᵀ * (B * qrReorthogonalize V_l)) ≤
      (n : ℝ) * ((diagonal sig_l).spectralNorm ^ 2 * δ +
        (U_l.spectralNorm * (diagonal sig_l).spectralNorm + B.spectralNorm) *
          (ε + U_l.spectralNorm * (diagonal sig_l).spectralNorm * η)) ^ 2 :=
  (offDiagFrobSq_le_card_mul_spectralNorm_sub_diag_sq
    ((B * qrReorthogonalize V_l)ᵀ * (B * qrReorthogonalize V_l))
    (fun j ↦ sig_l j ^ 2)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (spectralNorm_nonneg _)
        (spectralNorm_gram_mul_qrReorthogonalize_sub_diagonal_sq_le hη hε hδ) 2)
      (Nat.cast_nonneg n))

end MixedPrecisionPreconditioning

/-! ### 5. Concrete `Fin 2` Non-Diagonal Real Symmetric and SVD Witnesses -/

section FinTwoWitness

/-- For every `n ≥ 2`, there exists a pivot rule selecting distinct indices on every matrix. -/
theorem exists_distinct_pivot {n : ℕ} (hn : 2 ≤ n) :
    ∃ pivot : Matrix (Fin n) (Fin n) ℝ → Fin n × Fin n,
      ∀ M : Matrix (Fin n) (Fin n) ℝ, (pivot M).1 ≠ (pivot M).2 :=
  ⟨fun _ ↦ (⟨0, by omega⟩, ⟨1, by omega⟩), fun _ h ↦ by
    have hv := congrArg Fin.val h; simp at hv⟩

private lemma jacobiRotationParams_of_ratio_7_24 {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h01 : M 0 1 ≠ 0) (hτ : (M 0 0 - M 1 1) / (2 * M 0 1) = (7 / 24 : ℝ)) :
    jacobiRotationParams M 0 1 = (4 / 5, 3 / 5) := by
  have hrad : Real.sqrt (1 + (7 / 24 : ℝ) ^ 2) = 25 / 24 := by
    rw [show (1 + (7 / 24 : ℝ) ^ 2) = (25 / 24) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hτpos : 0 ≤ (7 / 24 : ℝ) := by norm_num
  have hrt : Real.sqrt (1 + (3 / 4 : ℝ) ^ 2) = 5 / 4 := by
    rw [show (1 + (3 / 4 : ℝ) ^ 2) = (5 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [jacobiRotationParams_def, h01, ↓reduceIte, hτ, hrad, hτpos]
  rw [show (1 : ℝ) / (7 / 24 + 25 / 24) = 3 / 4 by norm_num, hrt]; norm_num

/-- Concrete non-diagonal real symmetric `2 × 2` witness executing `jacobiEvpStep` and
`jacobiSvdStep` in exact rational arithmetic. -/
theorem jacobi_fin_two_witness :
    let pivot : Matrix (Fin 2) (Fin 2) ℝ → Fin 2 × Fin 2 := fun _ ↦ (0, 1)
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then 17 else 12) else (if j = 0 then 12 else 10)
    let B : Matrix (Fin 2) (Fin 2) ℝ :=
      of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then 8 else 6) else (if j = 0 then -3 else 4)
    A.IsSymm ∧ ¬ A.IsDiag ∧ offDiagFrobSq A = 288 ∧
      jacobiRotationParams A 0 1 = (4 / 5, 3 / 5) ∧
      jacobiEvpStep pivot A = diagonal (fun i : Fin 2 ↦ if i = 0 then 26 else 1) ∧
      offDiagFrobSq (jacobiEvpStep pivot A) = 0 ∧ ¬ (Bᵀ * B).IsDiag ∧
      jacobiSvdStep pivot B = diagonal (fun i : Fin 2 ↦ if i = 0 then 10 else 5) ∧
      (jacobiSvdStep pivot B).col 0 ⬝ᵥ (jacobiSvdStep pivot B).col 1 = 0 ∧
      (jacobiSvdStep pivot B).singularValue 0 = 10 ∧
      (jacobiSvdStep pivot B).singularValue 1 = 5 := by
  intro pivot A B
  have hA_symm : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hA_not_diag : ¬ A.IsDiag := fun h ↦ by have h01 := @h 0 1 (by decide); simp [A] at h01
  have hA_off : offDiagFrobSq A = 288 := by
    simp [offDiagFrobSq_def, Fin.sum_univ_two, A]; norm_num
  have hA_params : jacobiRotationParams A 0 1 = (4 / 5, 3 / 5) :=
    jacobiRotationParams_of_ratio_7_24 (by simp [A]) (by simp [A]; norm_num)
  have hA_step : jacobiEvpStep pivot A = diagonal (fun i : Fin 2 ↦ if i = 0 then 26 else 1) := by
    rw [jacobiEvpStep_def]; dsimp only [pivot]; rw [hA_params]; dsimp only
    set A' := (jacobiGivens (4 / 5) (3 / 5) 0 1)ᵀ * A * jacobiGivens (4 / 5) (3 / 5) 0 1
    have h00 : A' 0 0 = 26 := by
      dsimp only [A']; rw [jacobiGivens_conj_apply_ii _ _ (by decide) hA_symm]; simp [A]; norm_num
    have h01 : A' 0 1 = 0 := by
      dsimp only [A']; rw [jacobiGivens_conj_apply_ij _ _ (by decide) hA_symm]; simp [A]; norm_num
    have h10 : A' 1 0 = 0 := by
      dsimp only [A']
      rw [← (isSymm_jacobiGivens_conj (4 / 5) (3 / 5) 0 1 hA_symm).apply 1 0]; exact h01
    have h11 : A' 1 1 = 1 := by
      dsimp only [A']; rw [jacobiGivens_conj_apply_jj _ _ (by decide) hA_symm]; simp [A]; norm_num
    ext i j; fin_cases i <;> fin_cases j <;> simp [A', h00, h01, h10, h11]
  have hA_step_off : offDiagFrobSq (jacobiEvpStep pivot A) = 0 := by
    rw [hA_step, offDiagFrobSq_eq_zero_iff_isDiag]; exact isDiag_diagonal _
  have hB_gram : Bᵀ * B = of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 73 else 36) else (if j = 0 then 36 else 52) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hB_not_diag : ¬ (Bᵀ * B).IsDiag := fun h ↦ by
    have h01 := @h 0 1 (by decide); rw [hB_gram] at h01; simp at h01
  have hB_params : jacobiRotationParams (Bᵀ * B) 0 1 = (4 / 5, 3 / 5) :=
    jacobiRotationParams_of_ratio_7_24 (by rw [hB_gram]; simp) (by rw [hB_gram]; simp; norm_num)
  have hB_step : jacobiSvdStep pivot B = diagonal (fun i : Fin 2 ↦ if i = 0 then 10 else 5) := by
    rw [jacobiSvdStep_def]; dsimp only [pivot]; rw [hB_params]; dsimp only
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_two, jacobiGivens_apply_ii,
        jacobiGivens_apply_ij, jacobiGivens_apply_ji, jacobiGivens_apply_jj] <;> norm_num
  have hB_col : (jacobiSvdStep pivot B).col 0 ⬝ᵥ (jacobiSvdStep pivot B).col 1 = 0 := by
    rw [hB_step, dotProduct, Fin.sum_univ_two]; simp
  have hB_sv_diag : (jacobiSvdStep pivot B)ᵀ * jacobiSvdStep pivot B =
      diagonal (fun i : Fin 2 ↦ if i = 0 then 100 else 25) := by
    rw [hB_step, diagonal_transpose, diagonal_mul_diagonal]
    congr 1; funext i; fin_cases i <;> norm_num
  have hB_gram_diag : ((jacobiSvdStep pivot B)ᵀ * jacobiSvdStep pivot B).IsDiag := by
    rw [hB_sv_diag]; exact isDiag_diagonal _
  have hcol0 : ‖WithLp.toLp 2 ((jacobiSvdStep pivot B).col 0)‖ = 10 :=
    (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
      (by rw [col_euclidean_norm_sq, hB_sv_diag]; simp; norm_num)
  have hcol1 : ‖WithLp.toLp 2 ((jacobiSvdStep pivot B).col 1)‖ = 5 :=
    (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
      (by rw [col_euclidean_norm_sq, hB_sv_diag]; simp; norm_num)
  have hB_anti : Antitone fun k : Fin 2 ↦ ‖WithLp.toLp 2 ((jacobiSvdStep pivot B).col k)‖ := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all; norm_num
  have hsv0 : (jacobiSvdStep pivot B).singularValue 0 = 10 := by
    simpa [hcol0] using singularValue_eq_col_norm_of_gram_diag_of_antitone hB_gram_diag
      (π := Equiv.refl _) hB_anti 0
  have hsv1 : (jacobiSvdStep pivot B).singularValue 1 = 5 := by
    simpa [hcol1] using singularValue_eq_col_norm_of_gram_diag_of_antitone hB_gram_diag
      (π := Equiv.refl _) hB_anti 1
  exact ⟨hA_symm, hA_not_diag, hA_off, hA_params, hA_step, hA_step_off,
    hB_not_diag, hB_step, hB_col, hsv0, hsv1⟩

end FinTwoWitness

end Papers.arxiv_2607_23187
