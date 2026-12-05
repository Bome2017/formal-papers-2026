module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Non-Archimedean Brauer
   Oval (of Cassini) Theorem and Applications", arXiv:2601.04228,
   https://arxiv.org/abs/2601.04228. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Statistics.HighDimensional.GraphicalLasso
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Core Definitions for Non-Archimedean Brauer Ovals of Cassini and Polynomial Zero Bounds

This module defines the matrix eigenvalue spectrum, column Gershgorin disks and Brauer ovals,
full row and column $\ell_1$ sums and $\ell_\infty$ maxima, non-Archimedean off-diagonal row and
column maxima $h_j(A)$ and $v_k(A)$, non-Archimedean Gershgorin disks and Brauer ovals of Cassini,
three-row and three-column product regions, the Frobenius companion matrix $C_p$, and the
normalized reciprocal polynomial $q(z) = c_0^{-1} z^n p(1/z)$.

## Main declarations

- `Papers.arxiv_2601_04228.matrixSpectrum`: eigenvalue spectrum $\sigma(A)$ of a square matrix.
- `Papers.arxiv_2601_04228.gershgorinColDisk`, `Papers.arxiv_2601_04228.brauerColOval`:
  Archimedean column Gershgorin disks and Brauer ovals of Cassini.
- `Papers.arxiv_2601_04228.maxRowSum`, `Papers.arxiv_2601_04228.maxColSum`,
  `Papers.arxiv_2601_04228.maxRowMax`, `Papers.arxiv_2601_04228.maxColMax`:
  maximum full row and column $\ell_1$ sums and $\ell_\infty$ maxima.
- `Papers.arxiv_2601_04228.offDiagRowMax`, `Papers.arxiv_2601_04228.offDiagColMax`:
  non-Archimedean off-diagonal row and column maxima $h_j(A)$ and $v_k(A)$.
- `Papers.arxiv_2601_04228.nonArchRowDisk`, `Papers.arxiv_2601_04228.nonArchColDisk`,
  `Papers.arxiv_2601_04228.nonArchRowOval`, `Papers.arxiv_2601_04228.nonArchColOval`:
  non-Archimedean Gershgorin disks and Brauer ovals of Cassini.
- `Papers.arxiv_2601_04228.nonArchThreeRowRegion`,
  `Papers.arxiv_2601_04228.nonArchThreeColRegion`:
  three-row and three-column product regions used in the non-extension counterexample.
- `Papers.arxiv_2601_04228.frobeniusCompanion`,
  `Papers.arxiv_2601_04228.normalizedReciprocalPoly`:
  Frobenius companion matrix $C_p$ with negated coefficients in the last row and normalized
  reciprocal polynomial $q(z) = c_0^{-1} z^n p(1/z)$.

## Source correspondence

- `BRAUER.tex` (`arXiv:2601.04228`):
  - Lines 94–111, 281–290: $r_j(A)$ (`Matrix.offDiagRowSum`), $c_k(A)$ (`Matrix.offDiagColSum`),
    $\sigma(A)$ (`matrixSpectrum`), row/column Gershgorin disks (`Matrix.gershgorinRowDisk`,
    `gershgorinColDisk`), and row/column Brauer ovals (`Matrix.brauerCassiniOval`,
    `brauerColOval`).
  - Lines 113–137, 179–196, 435–448: full row/column $\ell_1$ sums (`maxRowSum`, `maxColSum`),
    Frobenius companion matrix $C_p$ (`frobeniusCompanion`), and normalized reciprocal polynomial
    $q$ (`normalizedReciprocalPoly`).
  - Lines 363–382, 424–434, 553–563, 690–703: $h_j(A)$ (`offDiagRowMax`), $v_k(A)$
    (`offDiagColMax`), full row/column $\ell_\infty$ maxima (`maxRowMax`, `maxColMax`),
    non-Archimedean disks and Brauer ovals (`nonArchRowDisk`, `nonArchColDisk`,
    `nonArchRowOval`, `nonArchColOval`), and three-row/three-column regions
    (`nonArchThreeRowRegion`, `nonArchThreeColRegion`).

## Formalization Notes

None in definitions; boundary conditions for $n \ge 2$ and the $\{1\}$ three-row region value are
recorded in `BrauerOval.lean` and `Counterexamples.lean`.
-/

public section

namespace Papers.arxiv_2601_04228

open Polynomial
open scoped Matrix

/-! ### 1. Matrix Eigenvalue Spectrum -/

section MatrixSpectrum
variable {ι R K : Type*} [Fintype ι] [DecidableEq ι]

section CommRing
variable [CommRing R]

/-- The eigenvalue spectrum `{μ : R | Module.End.HasEigenvalue (Matrix.toLin' A) μ}` of a square
matrix `A : Matrix ι ι R`. -/
def matrixSpectrum (A : Matrix ι ι R) : Set R :=
  {μ : R | Module.End.HasEigenvalue (Matrix.toLin' A) μ}

/-- Definitional expansion of `matrixSpectrum`. -/
theorem matrixSpectrum_def (A : Matrix ι ι R) :
    matrixSpectrum A = {μ : R | Module.End.HasEigenvalue (Matrix.toLin' A) μ} := by rfl

@[simp]
theorem mem_matrixSpectrum_iff {A : Matrix ι ι R} {μ : R} :
    μ ∈ matrixSpectrum A ↔ Module.End.HasEigenvalue (Matrix.toLin' A) μ := by rfl

end CommRing

section Field
variable [Field K]

/-- Over a field, `μ` belongs to `matrixSpectrum A` if and only if `A *ᵥ x = μ • x` for some
nonzero vector `x`. -/
theorem mem_matrixSpectrum_iff_exists_mulVec {A : Matrix ι ι K} {μ : K} :
    μ ∈ matrixSpectrum A ↔ ∃ x : ι → K, x ≠ 0 ∧ A *ᵥ x = μ • x := by
  rw [mem_matrixSpectrum_iff]
  refine ⟨fun hμ ↦ ?_, fun ⟨x, hx_ne, hAx⟩ ↦ ?_⟩
  · obtain ⟨x, hx_eig, hx_ne⟩ := hμ.exists_hasEigenvector
    exact ⟨x, hx_ne, Module.End.mem_eigenspace_iff.mp hx_eig⟩
  · exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hAx, hx_ne⟩

/-- Over a field, `μ` belongs to `matrixSpectrum A` if and only if
`(Matrix.scalar ι μ - A).det = 0`. -/
theorem mem_matrixSpectrum_iff_det_scalar_sub_eq_zero {A : Matrix ι ι K} {μ : K} :
    μ ∈ matrixSpectrum A ↔ (Matrix.scalar ι μ - A).det = 0 := by
  rw [mem_matrixSpectrum_iff_exists_mulVec, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  have hsc : (Matrix.scalar ι μ - A) *ᵥ x = μ • x - A *ᵥ x := by
    rw [Matrix.sub_mulVec]
    congr 1
    ext i
    simp [Matrix.mulVec_diagonal]
  rw [hsc, sub_eq_zero, eq_comm]

/-- Scalar-identity form: `μ ∈ matrixSpectrum A` if and only if `(μ • 1 - A).det = 0`. -/
theorem mem_matrixSpectrum_iff_det_smul_one_sub_eq_zero {A : Matrix ι ι K} {μ : K} :
    μ ∈ matrixSpectrum A ↔ (μ • (1 : Matrix ι ι K) - A).det = 0 := by
  rw [mem_matrixSpectrum_iff_det_scalar_sub_eq_zero]
  have hsc : Matrix.scalar ι μ = μ • (1 : Matrix ι ι K) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, Matrix.one_apply_ne hij]
  rw [hsc]

/-- Over a field, `μ ∈ matrixSpectrum A` if and only if `μ` is a root of `A.charpoly`. -/
theorem mem_matrixSpectrum_iff_isRoot_charpoly {A : Matrix ι ι K} {μ : K} :
    μ ∈ matrixSpectrum A ↔ A.charpoly.IsRoot μ := by
  rw [mem_matrixSpectrum_iff_det_scalar_sub_eq_zero, Polynomial.IsRoot.def, Matrix.eval_charpoly]

/-- Zero is an eigenvalue of `A` over a field if and only if `A` is not invertible. -/
theorem zero_mem_matrixSpectrum_iff_not_isUnit {A : Matrix ι ι K} :
    (0 : K) ∈ matrixSpectrum A ↔ ¬ IsUnit A := by
  rw [mem_matrixSpectrum_iff_det_smul_one_sub_eq_zero, zero_smul, zero_sub, Matrix.det_neg,
    mul_eq_zero, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr h⟩
  rcases h with hpow | hdet
  · exfalso
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) hpow
  · exact hdet

/-- A scalar `μ` belongs to `matrixSpectrum A` if and only if `0 ∈ matrixSpectrum (μ • 1 - A)`. -/
theorem mem_matrixSpectrum_iff_zero_mem_smul_one_sub {A : Matrix ι ι K} {μ : K} :
    μ ∈ matrixSpectrum A ↔ (0 : K) ∈ matrixSpectrum (μ • (1 : Matrix ι ι K) - A) := by
  rw [mem_matrixSpectrum_iff_det_smul_one_sub_eq_zero, zero_mem_matrixSpectrum_iff_not_isUnit,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]

/-- Over a field, the eigenvalue spectrum of `Aᵀ` coincides with that of `A`. -/
@[simp]
theorem matrixSpectrum_transpose (A : Matrix ι ι K) :
    matrixSpectrum Aᵀ = matrixSpectrum A := by
  ext μ
  rw [mem_matrixSpectrum_iff_isRoot_charpoly, mem_matrixSpectrum_iff_isRoot_charpoly,
    Matrix.charpoly_transpose]

/-- Over an empty index type, `matrixSpectrum A` is empty. -/
@[simp]
theorem matrixSpectrum_of_isEmpty [IsEmpty ι] (A : Matrix ι ι K) :
    matrixSpectrum A = ∅ := by
  ext μ
  rw [Set.mem_empty_iff_false, iff_false, mem_matrixSpectrum_iff_exists_mulVec]
  rintro ⟨x, hx, -⟩
  exact hx (Subsingleton.elim x 0)

end Field
end MatrixSpectrum

/-! ### 2. Archimedean Column Sets and Full Row/Column Sums -/

section ArchimedeanColSets
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup K]

/-- The `k`-th closed Gershgorin column disk `{z : K | ‖z - A k k‖ ≤ A.offDiagColSum k}` of `A`. -/
def gershgorinColDisk (A : Matrix ι ι K) (k : ι) : Set K :=
  {z : K | ‖z - A k k‖ ≤ A.offDiagColSum k}

/-- Definitional expansion of `gershgorinColDisk`. -/
theorem gershgorinColDisk_def (A : Matrix ι ι K) (k : ι) :
    gershgorinColDisk A k = {z : K | ‖z - A k k‖ ≤ A.offDiagColSum k} := by rfl

@[simp]
theorem mem_gershgorinColDisk_iff {A : Matrix ι ι K} {k : ι} {z : K} :
    z ∈ gershgorinColDisk A k ↔ ‖z - A k k‖ ≤ A.offDiagColSum k := by rfl

/-- Column Gershgorin disks of `A` agree with row Gershgorin disks of `Aᵀ`. -/
theorem gershgorinColDisk_eq_transpose (A : Matrix ι ι K) (k : ι) :
    gershgorinColDisk A k = Aᵀ.gershgorinRowDisk k := by
  ext z
  simp [Matrix.offDiagRowSum_transpose]

/-- The `(j, k)` column Brauer oval `{z : K | ‖z - A j j‖ * ‖z - A k k‖ ≤
A.offDiagColSum j * A.offDiagColSum k}` of `A`. -/
def brauerColOval (A : Matrix ι ι K) (j k : ι) : Set K :=
  {z : K | ‖z - A j j‖ * ‖z - A k k‖ ≤ A.offDiagColSum j * A.offDiagColSum k}

/-- Definitional expansion of `brauerColOval`. -/
theorem brauerColOval_def (A : Matrix ι ι K) (j k : ι) :
    brauerColOval A j k =
      {z : K | ‖z - A j j‖ * ‖z - A k k‖ ≤ A.offDiagColSum j * A.offDiagColSum k} := by rfl

@[simp]
theorem mem_brauerColOval_iff {A : Matrix ι ι K} {j k : ι} {z : K} :
    z ∈ brauerColOval A j k ↔
      ‖z - A j j‖ * ‖z - A k k‖ ≤ A.offDiagColSum j * A.offDiagColSum k := by rfl

/-- Column Brauer ovals of `A` agree with row Brauer ovals of `Aᵀ`. -/
theorem brauerColOval_eq_transpose (A : Matrix ι ι K) (j k : ι) :
    brauerColOval A j k = Aᵀ.brauerCassiniOval j k := by
  ext z
  simp [Matrix.offDiagRowSum_transpose]

end ArchimedeanColSets

section FullRowColSumsAndMaxima
variable {ι K : Type*} [Fintype ι] [SeminormedAddCommGroup K]

/-- Maximum full row $\ell_1$ norm $\max_j \sum_k \|A_{j,k}\|$ of `A`. -/
noncomputable def maxRowSum (A : Matrix ι ι K) : ℝ :=
  ↑(Finset.univ.sup fun j : ι ↦ ∑ k : ι, ‖A j k‖₊)

/-- Definitional expansion of `maxRowSum`. -/
theorem maxRowSum_def (A : Matrix ι ι K) :
    maxRowSum A = ↑(Finset.univ.sup fun j : ι ↦ ∑ k : ι, ‖A j k‖₊) := by rfl

/-- Nonnegativity of `maxRowSum`. -/
theorem maxRowSum_nonneg (A : Matrix ι ι K) : 0 ≤ maxRowSum A := by
  rw [maxRowSum_def]
  exact NNReal.coe_nonneg _

/-- Every full row $\ell_1$ sum of `A` is at most `maxRowSum A`. -/
theorem row_sum_le_maxRowSum (A : Matrix ι ι K) (j : ι) :
    (∑ k : ι, ‖A j k‖) ≤ maxRowSum A := by
  rw [maxRowSum_def]
  have hcast : (∑ k : ι, ‖A j k‖) = ↑(∑ k : ι, ‖A j k‖₊) := by simp
  rw [hcast]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun i : ι ↦ ∑ k : ι, ‖A i k‖₊) (Finset.mem_univ j))

/-- Maximum full column $\ell_1$ norm $\max_k \sum_j \|A_{j,k}\|$ of `A`. -/
noncomputable def maxColSum (A : Matrix ι ι K) : ℝ :=
  ↑(Finset.univ.sup fun k : ι ↦ ∑ j : ι, ‖A j k‖₊)

/-- Definitional expansion of `maxColSum`. -/
theorem maxColSum_def (A : Matrix ι ι K) :
    maxColSum A = ↑(Finset.univ.sup fun k : ι ↦ ∑ j : ι, ‖A j k‖₊) := by rfl

/-- Nonnegativity of `maxColSum`. -/
theorem maxColSum_nonneg (A : Matrix ι ι K) : 0 ≤ maxColSum A := by
  rw [maxColSum_def]
  exact NNReal.coe_nonneg _

/-- Every full column $\ell_1$ sum of `A` is at most `maxColSum A`. -/
theorem col_sum_le_maxColSum (A : Matrix ι ι K) (k : ι) :
    (∑ j : ι, ‖A j k‖) ≤ maxColSum A := by
  rw [maxColSum_def]
  have hcast : (∑ j : ι, ‖A j k‖) = ↑(∑ j : ι, ‖A j k‖₊) := by simp
  rw [hcast]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun c : ι ↦ ∑ j : ι, ‖A j c‖₊) (Finset.mem_univ k))

/-- Transposing swaps `maxRowSum` and `maxColSum`. -/
@[simp]
theorem maxRowSum_transpose (A : Matrix ι ι K) : maxRowSum Aᵀ = maxColSum A := by rfl

/-- Iterated row-then-column maximum $\max_j \max_k \|A_{j,k}\|$ of `A`. -/
noncomputable def maxRowMax (A : Matrix ι ι K) : ℝ :=
  ↑(Finset.univ.sup fun j : ι ↦ Finset.univ.sup fun k : ι ↦ ‖A j k‖₊)

/-- Definitional expansion of `maxRowMax`. -/
theorem maxRowMax_def (A : Matrix ι ι K) :
    maxRowMax A = ↑(Finset.univ.sup fun j : ι ↦ Finset.univ.sup fun k : ι ↦ ‖A j k‖₊) := by rfl

/-- Iterated column-then-row maximum $\max_k \max_j \|A_{j,k}\|$ of `A`. -/
noncomputable def maxColMax (A : Matrix ι ι K) : ℝ :=
  ↑(Finset.univ.sup fun k : ι ↦ Finset.univ.sup fun j : ι ↦ ‖A j k‖₊)

/-- Definitional expansion of `maxColMax`. -/
theorem maxColMax_def (A : Matrix ι ι K) :
    maxColMax A = ↑(Finset.univ.sup fun k : ι ↦ Finset.univ.sup fun j : ι ↦ ‖A j k‖₊) := by rfl

/-- `maxRowMax A` coincides with `Matrix.maxEntryNorm A`. -/
theorem maxRowMax_eq_maxEntryNorm (A : Matrix ι ι K) :
    maxRowMax A = Matrix.maxEntryNorm A := by
  apply le_antisymm
  · rw [maxRowMax_def,
      ← Real.coe_toNNReal (Matrix.maxEntryNorm A) (Matrix.maxEntryNorm_nonneg A),
      NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ ↦ Finset.sup_le fun j _ ↦ ?_
    exact (Real.le_toNNReal_iff_coe_le (Matrix.maxEntryNorm_nonneg A)).mpr
      (Matrix.norm_apply_le_maxEntryNorm A i j)
  · rw [Matrix.maxEntryNorm_le_iff]
    refine ⟨maxRowMax_def A ▸ NNReal.coe_nonneg _, fun i j ↦ ?_⟩
    rw [maxRowMax_def]
    have h1 : ‖A i j‖₊ ≤ Finset.univ.sup fun k : ι ↦ ‖A i k‖₊ :=
      Finset.le_sup (f := fun k : ι ↦ ‖A i k‖₊) (Finset.mem_univ j)
    have h2 : (Finset.univ.sup fun k : ι ↦ ‖A i k‖₊) ≤
        Finset.univ.sup fun r : ι ↦ Finset.univ.sup fun k : ι ↦ ‖A r k‖₊ :=
      Finset.le_sup (f := fun r : ι ↦ Finset.univ.sup fun k : ι ↦ ‖A r k‖₊) (Finset.mem_univ i)
    exact NNReal.coe_le_coe.mpr (h1.trans h2)

/-- `maxColMax A` coincides with `Matrix.maxEntryNorm A`. -/
theorem maxColMax_eq_maxEntryNorm (A : Matrix ι ι K) :
    maxColMax A = Matrix.maxEntryNorm A := by
  have htr : maxColMax A = maxRowMax Aᵀ := by rfl
  rw [htr, maxRowMax_eq_maxEntryNorm, Matrix.maxEntryNorm_transpose]

end FullRowColSumsAndMaxima

/-! ### 3. Non-Archimedean Off-Diagonal Maxima, Disks, and Brauer Ovals -/

section NonArchimedeanSets
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup K]

/-- The `j`-th non-Archimedean off-diagonal row maximum
$h_j(A) = \max_{k \neq j} \|A_{j,k}\|$. -/
noncomputable def offDiagRowMax (A : Matrix ι ι K) (j : ι) : ℝ :=
  ↑((Finset.univ.erase j).sup fun k ↦ ‖A j k‖₊)

/-- Definitional expansion of `offDiagRowMax`. -/
theorem offDiagRowMax_def (A : Matrix ι ι K) (j : ι) :
    offDiagRowMax A j = ↑((Finset.univ.erase j).sup fun k ↦ ‖A j k‖₊) := by rfl

/-- Nonnegativity of `offDiagRowMax`. -/
theorem offDiagRowMax_nonneg (A : Matrix ι ι K) (j : ι) : 0 ≤ offDiagRowMax A j := by
  rw [offDiagRowMax_def]
  exact NNReal.coe_nonneg _

/-- Every off-diagonal entry norm `‖A j k‖` (`k ≠ j`) is bounded by `offDiagRowMax A j`. -/
theorem norm_le_offDiagRowMax {A : Matrix ι ι K} {j k : ι} (hk : k ≠ j) :
    ‖A j k‖ ≤ offDiagRowMax A j := by
  rw [offDiagRowMax_def]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun l ↦ ‖A j l‖₊) (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩))

/-- Upper-bound characterization of `offDiagRowMax`. -/
theorem offDiagRowMax_le_iff {A : Matrix ι ι K} {j : ι} {R : ℝ} :
    offDiagRowMax A j ≤ R ↔ 0 ≤ R ∧ ∀ k : ι, k ≠ j → ‖A j k‖ ≤ R := by
  refine ⟨fun h ↦ ⟨(offDiagRowMax_nonneg A j).trans h,
    fun k hk ↦ (norm_le_offDiagRowMax hk).trans h⟩, fun ⟨hR, hk⟩ ↦ ?_⟩
  rw [offDiagRowMax_def, ← Real.coe_toNNReal R hR, NNReal.coe_le_coe]
  refine Finset.sup_le fun k hmem ↦ ?_
  exact (Real.le_toNNReal_iff_coe_le hR).mpr (hk k (Finset.mem_erase.mp hmem).1)

/-- Strict upper-bound characterization of `offDiagRowMax`. -/
theorem offDiagRowMax_lt_iff {A : Matrix ι ι K} {j : ι} {R : ℝ} :
    offDiagRowMax A j < R ↔ 0 < R ∧ ∀ k : ι, k ≠ j → ‖A j k‖ < R := by
  refine ⟨fun h ↦ ⟨(offDiagRowMax_nonneg A j).trans_lt h,
    fun k hk ↦ (norm_le_offDiagRowMax hk).trans_lt h⟩, fun ⟨hR, hk⟩ ↦ ?_⟩
  rcases (Finset.univ.erase j).eq_empty_or_nonempty with hemp | hne
  · simpa [offDiagRowMax_def, hemp] using hR
  · obtain ⟨k, hk_mem, hk_sup⟩ := Finset.exists_mem_eq_sup' hne (fun l ↦ ‖A j l‖₊)
    have hsup : (Finset.univ.erase j).sup (fun l ↦ ‖A j l‖₊) = ‖A j k‖₊ := by
      rw [← Finset.sup'_eq_sup hne, hk_sup]
    rw [offDiagRowMax_def, hsup, coe_nnNorm]
    exact hk k (Finset.mem_erase.mp hk_mem).1

/-- The `k`-th non-Archimedean off-diagonal column maximum
$v_k(A) = \max_{j \neq k} \|A_{j,k}\|$. -/
noncomputable def offDiagColMax (A : Matrix ι ι K) (k : ι) : ℝ :=
  ↑((Finset.univ.erase k).sup fun j ↦ ‖A j k‖₊)

/-- Definitional expansion of `offDiagColMax`. -/
theorem offDiagColMax_def (A : Matrix ι ι K) (k : ι) :
    offDiagColMax A k = ↑((Finset.univ.erase k).sup fun j ↦ ‖A j k‖₊) := by rfl

/-- Nonnegativity of `offDiagColMax`. -/
theorem offDiagColMax_nonneg (A : Matrix ι ι K) (k : ι) : 0 ≤ offDiagColMax A k := by
  rw [offDiagColMax_def]
  exact NNReal.coe_nonneg _

/-- Transposing swaps `offDiagRowMax` and `offDiagColMax`. -/
@[simp]
theorem offDiagRowMax_transpose (A : Matrix ι ι K) (k : ι) :
    offDiagRowMax Aᵀ k = offDiagColMax A k := by rfl

@[simp]
theorem offDiagColMax_transpose (A : Matrix ι ι K) (j : ι) :
    offDiagColMax Aᵀ j = offDiagRowMax A j := by rfl

/-- Every off-diagonal column entry norm `‖A j k‖` (`j ≠ k`) is bounded by `offDiagColMax A k`. -/
theorem norm_le_offDiagColMax {A : Matrix ι ι K} {j k : ι} (hj : j ≠ k) :
    ‖A j k‖ ≤ offDiagColMax A k :=
  norm_le_offDiagRowMax (A := Aᵀ) hj

/-- Upper-bound characterization of `offDiagColMax`. -/
theorem offDiagColMax_le_iff {A : Matrix ι ι K} {k : ι} {R : ℝ} :
    offDiagColMax A k ≤ R ↔ 0 ≤ R ∧ ∀ j : ι, j ≠ k → ‖A j k‖ ≤ R :=
  offDiagRowMax_le_iff (A := Aᵀ)

/-- The `j`-th non-Archimedean Gershgorin (Nica–Sprague) row disk
`{z : K | ‖z - A j j‖ ≤ offDiagRowMax A j}`. -/
def nonArchRowDisk (A : Matrix ι ι K) (j : ι) : Set K :=
  {z : K | ‖z - A j j‖ ≤ offDiagRowMax A j}

/-- Definitional expansion of `nonArchRowDisk`. -/
theorem nonArchRowDisk_def (A : Matrix ι ι K) (j : ι) :
    nonArchRowDisk A j = {z : K | ‖z - A j j‖ ≤ offDiagRowMax A j} := by rfl

@[simp]
theorem mem_nonArchRowDisk_iff {A : Matrix ι ι K} {j : ι} {z : K} :
    z ∈ nonArchRowDisk A j ↔ ‖z - A j j‖ ≤ offDiagRowMax A j := by rfl

/-- The `k`-th non-Archimedean Gershgorin (Nica–Sprague) column disk
`{z : K | ‖z - A k k‖ ≤ offDiagColMax A k}`. -/
def nonArchColDisk (A : Matrix ι ι K) (k : ι) : Set K :=
  {z : K | ‖z - A k k‖ ≤ offDiagColMax A k}

/-- Definitional expansion of `nonArchColDisk`. -/
theorem nonArchColDisk_def (A : Matrix ι ι K) (k : ι) :
    nonArchColDisk A k = {z : K | ‖z - A k k‖ ≤ offDiagColMax A k} := by rfl

@[simp]
theorem mem_nonArchColDisk_iff {A : Matrix ι ι K} {k : ι} {z : K} :
    z ∈ nonArchColDisk A k ↔ ‖z - A k k‖ ≤ offDiagColMax A k := by rfl

/-- Column non-Archimedean disks of `A` agree with row non-Archimedean disks of `Aᵀ`. -/
theorem nonArchColDisk_eq_transpose (A : Matrix ι ι K) (k : ι) :
    nonArchColDisk A k = nonArchRowDisk Aᵀ k := by rfl

/-- The `(j, k)` non-Archimedean Brauer row oval of Cassini
`{z : K | ‖z - A j j‖ * ‖z - A k k‖ ≤ offDiagRowMax A j * offDiagRowMax A k}`. -/
def nonArchRowOval (A : Matrix ι ι K) (j k : ι) : Set K :=
  {z : K | ‖z - A j j‖ * ‖z - A k k‖ ≤ offDiagRowMax A j * offDiagRowMax A k}

/-- Definitional expansion of `nonArchRowOval`. -/
theorem nonArchRowOval_def (A : Matrix ι ι K) (j k : ι) :
    nonArchRowOval A j k =
      {z : K | ‖z - A j j‖ * ‖z - A k k‖ ≤ offDiagRowMax A j * offDiagRowMax A k} := by rfl

@[simp]
theorem mem_nonArchRowOval_iff {A : Matrix ι ι K} {j k : ι} {z : K} :
    z ∈ nonArchRowOval A j k ↔
      ‖z - A j j‖ * ‖z - A k k‖ ≤ offDiagRowMax A j * offDiagRowMax A k := by rfl

/-- Symmetry of `nonArchRowOval` in `(j, k)`. -/
theorem nonArchRowOval_comm (A : Matrix ι ι K) (j k : ι) :
    nonArchRowOval A j k = nonArchRowOval A k j := by
  ext z
  simp [mul_comm]

/-- Left focus `A j j` belongs to `nonArchRowOval A j k`. -/
theorem diag_mem_nonArchRowOval_left (A : Matrix ι ι K) (j k : ι) :
    A j j ∈ nonArchRowOval A j k := by
  rw [mem_nonArchRowOval_iff, sub_self, norm_zero, zero_mul]
  exact mul_nonneg (offDiagRowMax_nonneg A j) (offDiagRowMax_nonneg A k)

/-- Right focus `A k k` belongs to `nonArchRowOval A j k`. -/
theorem diag_mem_nonArchRowOval_right (A : Matrix ι ι K) (j k : ι) :
    A k k ∈ nonArchRowOval A j k := by
  rw [nonArchRowOval_comm]
  exact diag_mem_nonArchRowOval_left A k j

/-- The `(j, k)` non-Archimedean Brauer column oval of Cassini
`{z : K | ‖z - A j j‖ * ‖z - A k k‖ ≤ offDiagColMax A j * offDiagColMax A k}`. -/
def nonArchColOval (A : Matrix ι ι K) (j k : ι) : Set K :=
  {z : K | ‖z - A j j‖ * ‖z - A k k‖ ≤ offDiagColMax A j * offDiagColMax A k}

/-- Definitional expansion of `nonArchColOval`. -/
theorem nonArchColOval_def (A : Matrix ι ι K) (j k : ι) :
    nonArchColOval A j k =
      {z : K | ‖z - A j j‖ * ‖z - A k k‖ ≤ offDiagColMax A j * offDiagColMax A k} := by rfl

@[simp]
theorem mem_nonArchColOval_iff {A : Matrix ι ι K} {j k : ι} {z : K} :
    z ∈ nonArchColOval A j k ↔
      ‖z - A j j‖ * ‖z - A k k‖ ≤ offDiagColMax A j * offDiagColMax A k := by rfl

/-- Column non-Archimedean Brauer ovals of `A` agree with row ovals of `Aᵀ`. -/
theorem nonArchColOval_eq_transpose (A : Matrix ι ι K) (j k : ι) :
    nonArchColOval A j k = nonArchRowOval Aᵀ j k := by rfl

/-- Three-row non-Archimedean product region
`{z : K | ‖z - A j j‖ * ‖z - A k k‖ * ‖z - A l l‖ ≤ h_j(A) h_k(A) h_l(A)}`. -/
def nonArchThreeRowRegion (A : Matrix ι ι K) (j k l : ι) : Set K :=
  {z : K | ‖z - A j j‖ * ‖z - A k k‖ * ‖z - A l l‖ ≤
    offDiagRowMax A j * offDiagRowMax A k * offDiagRowMax A l}

/-- Definitional expansion of `nonArchThreeRowRegion`. -/
theorem nonArchThreeRowRegion_def (A : Matrix ι ι K) (j k l : ι) :
    nonArchThreeRowRegion A j k l =
      {z : K | ‖z - A j j‖ * ‖z - A k k‖ * ‖z - A l l‖ ≤
        offDiagRowMax A j * offDiagRowMax A k * offDiagRowMax A l} := by rfl

@[simp]
theorem mem_nonArchThreeRowRegion_iff {A : Matrix ι ι K} {j k l : ι} {z : K} :
    z ∈ nonArchThreeRowRegion A j k l ↔
      ‖z - A j j‖ * ‖z - A k k‖ * ‖z - A l l‖ ≤
        offDiagRowMax A j * offDiagRowMax A k * offDiagRowMax A l := by rfl

/-- Three-column non-Archimedean product region
`{z : K | ‖z - A j j‖ * ‖z - A k k‖ * ‖z - A l l‖ ≤ v_j(A) v_k(A) v_l(A)}`. -/
def nonArchThreeColRegion (A : Matrix ι ι K) (j k l : ι) : Set K :=
  {z : K | ‖z - A j j‖ * ‖z - A k k‖ * ‖z - A l l‖ ≤
    offDiagColMax A j * offDiagColMax A k * offDiagColMax A l}

/-- Definitional expansion of `nonArchThreeColRegion`. -/
theorem nonArchThreeColRegion_def (A : Matrix ι ι K) (j k l : ι) :
    nonArchThreeColRegion A j k l =
      {z : K | ‖z - A j j‖ * ‖z - A k k‖ * ‖z - A l l‖ ≤
        offDiagColMax A j * offDiagColMax A k * offDiagColMax A l} := by rfl

@[simp]
theorem mem_nonArchThreeColRegion_iff {A : Matrix ι ι K} {j k l : ι} {z : K} :
    z ∈ nonArchThreeColRegion A j k l ↔
      ‖z - A j j‖ * ‖z - A k k‖ * ‖z - A l l‖ ≤
        offDiagColMax A j * offDiagColMax A k * offDiagColMax A l := by rfl

end NonArchimedeanSets

section NonArchimedeanShift
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [SeminormedRing K]

/-- Shifting `A` by `μ • 1` preserves `offDiagRowMax`: `h_j(μ I - A) = h_j(A)`. -/
@[simp]
theorem offDiagRowMax_smul_one_sub (A : Matrix ι ι K) (μ : K) (j : ι) :
    offDiagRowMax (μ • (1 : Matrix ι ι K) - A) j = offDiagRowMax A j := by
  rw [offDiagRowMax_def, offDiagRowMax_def]
  congr 1
  refine Finset.sup_congr rfl fun k hk ↦ ?_
  have hkj : j ≠ k := (Finset.mem_erase.mp hk).1.symm
  simp [Matrix.one_apply_ne hkj]

/-- Shifting `A` by `μ • 1` preserves `offDiagColMax`: `v_k(μ I - A) = v_k(A)`. -/
@[simp]
theorem offDiagColMax_smul_one_sub (A : Matrix ι ι K) (μ : K) (k : ι) :
    offDiagColMax (μ • (1 : Matrix ι ι K) - A) k = offDiagColMax A k := by
  have htr : (μ • (1 : Matrix ι ι K) - A)ᵀ = μ • (1 : Matrix ι ι K) - Aᵀ := by
    ext r s
    by_cases hrs : r = s
    · subst hrs
      simp
    · have hsr : s ≠ r := fun h ↦ hrs h.symm
      simp [Matrix.one_apply_ne hrs, Matrix.one_apply_ne hsr]
  rw [← offDiagRowMax_transpose, htr, offDiagRowMax_smul_one_sub, offDiagRowMax_transpose]

end NonArchimedeanShift

/-! ### 4. Frobenius Companion Matrix and Normalized Reciprocal Polynomial -/

section CompanionAndReciprocal

open PaperLib

/-- The Frobenius companion matrix $C_p \in \mathrm{M}_n(R)$ with superdiagonal ones and negated
polynomial coefficients `(-c_0, -c_1, ..., -c_{n-1})` in the last row, defined as the transpose of
`Matrix.companion n p`. -/
def frobeniusCompanion {R : Type*} [Ring R] (n : ℕ) (p : R[X]) : Matrix (Fin n) (Fin n) R :=
  (Matrix.companion n p)ᵀ

/-- Definitional expansion of `frobeniusCompanion`. -/
theorem frobeniusCompanion_def {R : Type*} [Ring R] (n : ℕ) (p : R[X]) :
    frobeniusCompanion n p = (Matrix.companion n p)ᵀ := by rfl

@[simp]
theorem frobeniusCompanion_apply {R : Type*} [Ring R] (n : ℕ) (p : R[X]) (i j : Fin n) :
    frobeniusCompanion n p i j =
      if i.1 + 1 < n then (if j.1 = i.1 + 1 then 1 else 0) else -p.coeff j.1 := by
  rw [frobeniusCompanion_def, Matrix.transpose_apply, Matrix.companion_apply]

/-- Characteristic polynomial of `frobeniusCompanion n p` for a monic polynomial `p` of
`natDegree = n`. -/
theorem charpoly_frobeniusCompanion {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} {p : R[X]}
    (hp : p.Monic) (hdeg : p.natDegree = n) :
    (frobeniusCompanion n p).charpoly = p := by
  rw [frobeniusCompanion_def, Matrix.charpoly_transpose]
  exact Matrix.charpoly_companion hp
    ((Polynomial.degree_eq_natDegree hp.ne_zero).trans (congrArg Nat.cast hdeg))

/-- Over a field, the eigenvalues of `frobeniusCompanion n p` for a monic polynomial `p` of
`natDegree = n` coincide with the roots of `p`. -/
theorem mem_matrixSpectrum_frobeniusCompanion_iff {K : Type*} [Field K] {n : ℕ} {p : K[X]}
    (hp : p.Monic) (hdeg : p.natDegree = n) {lam : K} :
    lam ∈ matrixSpectrum (frobeniusCompanion n p) ↔ p.IsRoot lam := by
  rw [mem_matrixSpectrum_iff_isRoot_charpoly, charpoly_frobeniusCompanion hp hdeg]

/-- Diagonal entries of `frobeniusCompanion (d + 1) p`: `0` on rows `< d` and `-p.coeff d` on the
last row. -/
theorem frobeniusCompanion_diag {R : Type*} [Ring R] (d : ℕ) (p : R[X]) (i : Fin (d + 1)) :
    frobeniusCompanion (d + 1) p i i = if i.1 < d then 0 else -p.coeff d := by
  rw [frobeniusCompanion_apply]
  by_cases hlt : i.1 < d
  · have hi1 : i.1 + 1 < d + 1 := by omega
    simp [hlt, hi1]
  · have hi_eq : i.1 = d := by omega
    simp [hi_eq]

/-- Off-diagonal row $\ell_1$ sum of `frobeniusCompanion (d + 1) p` over a normed field. -/
theorem offDiagRowSum_frobeniusCompanion {K : Type*} [NormedField K] (d : ℕ) (p : K[X])
    (i : Fin (d + 1)) :
    (frobeniusCompanion (d + 1) p).offDiagRowSum i =
      if i.1 < d then 1 else ∑ j ∈ Finset.range d, ‖p.coeff j‖ := by
  rw [Matrix.offDiagRowSum_def]
  split_ifs with hlt
  · have hsucc_mem : (⟨i.1 + 1, by omega⟩ : Fin (d + 1)) ∈ Finset.univ.erase i := by
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro h
      have hv : i.1 + 1 = i.1 := congrArg Fin.val h
      omega
    rw [Finset.sum_eq_single ⟨i.1 + 1, by omega⟩]
    · have hi1 : i.1 + 1 < d + 1 := by omega
      simp [frobeniusCompanion_apply, hi1]
    · intro j _ hne
      have hi1 : i.1 + 1 < d + 1 := by omega
      have hjne : j.1 ≠ i.1 + 1 := fun hval ↦ hne (Fin.ext hval)
      simp [frobeniusCompanion_apply, hi1, hjne]
    · intro hnot
      exact False.elim (hnot hsucc_mem)
  · have hi_eq : i = Fin.last d := by
      ext
      rw [Fin.val_last]
      omega
    subst hi_eq
    have herase : Finset.univ.erase (Fin.last d) = Finset.image Fin.castSucc Finset.univ := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
      refine ⟨fun hj ↦ ?_, ?_⟩
      · have hne_val : j.1 ≠ d := fun hv ↦ hj (Fin.ext (hv.trans (Fin.val_last d).symm))
        exact ⟨⟨j.1, by omega⟩, Fin.ext rfl⟩
      · rintro ⟨k, rfl⟩ hlast
        have hv : k.1 = d := by
          have hc := congrArg Fin.val hlast
          simpa [Fin.val_last] using hc
        omega
    rw [herase, Finset.sum_image (fun a _ b _ hab ↦ Fin.castSucc_injective d hab)]
    have hsum : (∑ k : Fin d, ‖frobeniusCompanion (d + 1) p (Fin.last d) k.castSucc‖) =
        ∑ k : Fin d, ‖p.coeff k.1‖ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [frobeniusCompanion_apply]
    rw [hsum, Fin.sum_univ_eq_sum_range (fun m ↦ ‖p.coeff m‖) d]

/-- Off-diagonal column $\ell_1$ sum of `frobeniusCompanion (d + 1) p` over a normed field when
`1 ≤ d` (i.e. matrix size `n = d + 1 ≥ 2`). -/
theorem offDiagColSum_frobeniusCompanion {K : Type*} [NormedField K] {d : ℕ} (hd : 1 ≤ d)
    (p : K[X]) (k : Fin (d + 1)) :
    (frobeniusCompanion (d + 1) p).offDiagColSum k =
      if k.1 = 0 then ‖p.coeff 0‖
      else if k.1 < d then 1 + ‖p.coeff k.1‖
      else 1 := by
  rw [Matrix.offDiagColSum_def]
  split_ifs with hk0 hklt
  · have hk_eq : k = 0 := Fin.ext hk0
    subst hk_eq
    rw [Finset.sum_eq_single (Fin.last d)]
    · simp [frobeniusCompanion_apply]
    · intro j _ hne
      have hjlt : j.1 + 1 < d + 1 := by
        have hjne : j.1 ≠ d := fun hv ↦ hne (Fin.ext (hv.trans (Fin.val_last d).symm))
        omega
      simp [frobeniusCompanion_apply, hjlt]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro hlast
      have hv : d = 0 := by simpa [Fin.val_last] using congrArg Fin.val hlast
      omega
  · let prev : Fin (d + 1) := ⟨k.1 - 1, by omega⟩
    have hprev_ne_k : prev ≠ k := by
      intro h
      have hv : k.1 - 1 = k.1 := congrArg Fin.val h
      omega
    have hlast_ne_k : Fin.last d ≠ k := by
      intro h
      have hv : d = k.1 := by simpa [Fin.val_last] using congrArg Fin.val h
      omega
    have hprev_ne_last : prev ≠ Fin.last d := by
      intro h
      have hv : k.1 - 1 = d := by simpa [Fin.val_last] using congrArg Fin.val h
      omega
    have hsub : ({prev, Fin.last d} : Finset (Fin (d + 1))) ⊆ Finset.univ.erase k := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rw [Finset.mem_erase]
      rcases hj with rfl | rfl
      · exact ⟨hprev_ne_k, Finset.mem_univ _⟩
      · exact ⟨hlast_ne_k, Finset.mem_univ _⟩
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hprev_ne_last]
      have h1 : ‖frobeniusCompanion (d + 1) p prev k‖ = 1 := by
        have hp1 : prev.1 + 1 < d + 1 := by
          dsimp [prev]
          omega
        have hkprev : k.1 = prev.1 + 1 := by
          dsimp [prev]
          omega
        simp [frobeniusCompanion_apply, hp1, hkprev]
      have h2 : ‖frobeniusCompanion (d + 1) p (Fin.last d) k‖ = ‖p.coeff k.1‖ := by
        simp [frobeniusCompanion_apply]
      rw [h1, h2]
    · intro j _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hjlt : j.1 + 1 < d + 1 := by
        have hjne : j.1 ≠ d := fun hv ↦ hnot.2 (Fin.ext (hv.trans (Fin.val_last d).symm))
        omega
      have hk_ne_j1 : k.1 ≠ j.1 + 1 := by
        intro hkj
        apply hnot.1
        ext
        dsimp [prev]
        omega
      simp [frobeniusCompanion_apply, hjlt, hk_ne_j1]
  · have hk_eq : k = Fin.last d := by
      ext
      rw [Fin.val_last]
      omega
    subst hk_eq
    let prev : Fin (d + 1) := ⟨d - 1, by omega⟩
    rw [Finset.sum_eq_single prev]
    · have hpeq : d = prev.1 + 1 := by
        dsimp [prev]
        omega
      simp [frobeniusCompanion_apply, hpeq]
    · intro j hj hne
      have hjne_d : j.1 ≠ d :=
        fun hv ↦ (Finset.mem_erase.mp hj).1 (Fin.ext (hv.trans (Fin.val_last d).symm))
      have hjlt : j.1 + 1 < d + 1 := by omega
      have hne1 : d ≠ j.1 + 1 := by
        intro hdj
        apply hne
        ext
        dsimp [prev]
        omega
      simp [frobeniusCompanion_apply, hjlt, hne1]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro hlast
      have hv : d - 1 = d := by simpa [Fin.val_last, prev] using congrArg Fin.val hlast
      omega

/-- Non-Archimedean off-diagonal row maximum $h_i(C_p)$ of `frobeniusCompanion (d + 1) p`. -/
theorem offDiagRowMax_frobeniusCompanion {K : Type*} [NormedField K] (d : ℕ) (p : K[X])
    (i : Fin (d + 1)) :
    offDiagRowMax (frobeniusCompanion (d + 1) p) i =
      if i.1 < d then 1 else ↑((Finset.range d).sup fun j ↦ ‖p.coeff j‖₊) := by
  split_ifs with hlt
  · apply le_antisymm
    · rw [offDiagRowMax_le_iff]
      refine ⟨zero_le_one, fun k _ ↦ ?_⟩
      have hi1 : i.1 + 1 < d + 1 := by omega
      rw [frobeniusCompanion_apply]
      simp only [hi1, ↓reduceIte]
      split_ifs
      · simp
      · simp
    · let succIdx : Fin (d + 1) := ⟨i.1 + 1, by omega⟩
      have hne : succIdx ≠ i := by
        intro h
        have hv : i.1 + 1 = i.1 := congrArg Fin.val h
        omega
      have hle := norm_le_offDiagRowMax (A := frobeniusCompanion (d + 1) p) hne
      have hi1 : i.1 + 1 < d + 1 := by omega
      have hval : ‖frobeniusCompanion (d + 1) p i succIdx‖ = 1 := by
        simp [frobeniusCompanion_apply, hi1, succIdx]
      linarith
  · have hi_eq : i = Fin.last d := by
      ext
      rw [Fin.val_last]
      omega
    subst hi_eq
    apply le_antisymm
    · rw [offDiagRowMax_le_iff]
      refine ⟨NNReal.coe_nonneg _, fun k hk ↦ ?_⟩
      have hklt : k.1 < d := by
        have hne_val : k.1 ≠ d := fun hv ↦ hk (Fin.ext (hv.trans (Fin.val_last d).symm))
        omega
      have hentry : ‖frobeniusCompanion (d + 1) p (Fin.last d) k‖ = ‖p.coeff k.1‖ := by
        simp [frobeniusCompanion_apply]
      rw [hentry]
      exact NNReal.coe_le_coe.mpr
        (Finset.le_sup (f := fun j ↦ ‖p.coeff j‖₊) (Finset.mem_range.mpr hklt))
    · have hnn := offDiagRowMax_nonneg (frobeniusCompanion (d + 1) p) (Fin.last d)
      rw [← Real.coe_toNNReal _ hnn, NNReal.coe_le_coe]
      refine Finset.sup_le fun j hj ↦ ?_
      have hjlt : j < d := Finset.mem_range.mp hj
      let k : Fin (d + 1) := ⟨j, by omega⟩
      have hk_ne : k ≠ Fin.last d := by
        intro h
        have hv : j = d := by simpa [Fin.val_last, k] using congrArg Fin.val h
        omega
      have hle := norm_le_offDiagRowMax (A := frobeniusCompanion (d + 1) p) hk_ne
      have hentry : ‖frobeniusCompanion (d + 1) p (Fin.last d) k‖ = ‖p.coeff j‖ := by
        simp [frobeniusCompanion_apply, k]
      rw [hentry] at hle
      exact (Real.le_toNNReal_iff_coe_le hnn).mpr hle

/-- Non-Archimedean off-diagonal column maximum $v_k(C_p)$ of `frobeniusCompanion (d + 1) p` when
`1 ≤ d` (i.e. matrix size `n = d + 1 ≥ 2`). -/
theorem offDiagColMax_frobeniusCompanion {K : Type*} [NormedField K] {d : ℕ} (hd : 1 ≤ d)
    (p : K[X]) (k : Fin (d + 1)) :
    offDiagColMax (frobeniusCompanion (d + 1) p) k =
      if k.1 = 0 then ‖p.coeff 0‖
      else if k.1 < d then max 1 ‖p.coeff k.1‖
      else 1 := by
  split_ifs with hk0 hklt
  · have hk_eq : k = 0 := Fin.ext hk0
    subst hk_eq
    apply le_antisymm
    · rw [offDiagColMax_le_iff]
      refine ⟨norm_nonneg _, fun j _ ↦ ?_⟩
      by_cases hjlast : j = Fin.last d
      · subst hjlast
        simp [frobeniusCompanion_apply]
      · have hjlt : j.1 + 1 < d + 1 := by
          have hjne : j.1 ≠ d := fun hv ↦ hjlast (Fin.ext (hv.trans (Fin.val_last d).symm))
          omega
        simp [frobeniusCompanion_apply, hjlt]
    · have hlast_ne : Fin.last d ≠ (0 : Fin (d + 1)) := by
        intro h
        have hv : d = 0 := by simpa [Fin.val_last] using congrArg Fin.val h
        omega
      have hle := norm_le_offDiagColMax (A := frobeniusCompanion (d + 1) p) hlast_ne
      simpa [frobeniusCompanion_apply] using hle
  · apply le_antisymm
    · rw [offDiagColMax_le_iff]
      refine ⟨by positivity, fun j _ ↦ ?_⟩
      by_cases hjlast : j = Fin.last d
      · subst hjlast
        have hentry : ‖frobeniusCompanion (d + 1) p (Fin.last d) k‖ = ‖p.coeff k.1‖ := by
          simp [frobeniusCompanion_apply]
        rw [hentry]
        exact le_max_right 1 ‖p.coeff k.1‖
      · have hjlt : j.1 + 1 < d + 1 := by
          have hjne : j.1 ≠ d := fun hv ↦ hjlast (Fin.ext (hv.trans (Fin.val_last d).symm))
          omega
        rw [frobeniusCompanion_apply]
        simp only [hjlt, ↓reduceIte]
        split_ifs
        · rw [norm_one]
          exact le_max_left 1 ‖p.coeff k.1‖
        · rw [norm_zero]
          positivity
    · refine max_le ?_ ?_
      · let prev : Fin (d + 1) := ⟨k.1 - 1, by omega⟩
        have hprev_ne : prev ≠ k := by
          intro h
          have hv : k.1 - 1 = k.1 := congrArg Fin.val h
          omega
        have hle := norm_le_offDiagColMax (A := frobeniusCompanion (d + 1) p) hprev_ne
        have hp1 : prev.1 + 1 < d + 1 := by
          dsimp [prev]
          omega
        have hkprev : k.1 = prev.1 + 1 := by
          dsimp [prev]
          omega
        simpa [frobeniusCompanion_apply, hp1, hkprev] using hle
      · have hlast_ne : Fin.last d ≠ k := by
          intro h
          have hv : d = k.1 := by simpa [Fin.val_last] using congrArg Fin.val h
          omega
        have hle := norm_le_offDiagColMax (A := frobeniusCompanion (d + 1) p) hlast_ne
        simpa [frobeniusCompanion_apply] using hle
  · have hk_eq : k = Fin.last d := by
      ext
      rw [Fin.val_last]
      omega
    subst hk_eq
    apply le_antisymm
    · rw [offDiagColMax_le_iff]
      refine ⟨zero_le_one, fun j hj ↦ ?_⟩
      have hjlt : j.1 + 1 < d + 1 := by
        have hjne : j.1 ≠ d := fun hv ↦ hj (Fin.ext (hv.trans (Fin.val_last d).symm))
        omega
      rw [frobeniusCompanion_apply]
      simp only [hjlt, ↓reduceIte]
      split_ifs
      · simp
      · simp
    · let prev : Fin (d + 1) := ⟨d - 1, by omega⟩
      have hprev_ne : prev ≠ Fin.last d := by
        intro h
        have hv : d - 1 = d := by simpa [Fin.val_last, prev] using congrArg Fin.val h
        omega
      have hle := norm_le_offDiagColMax (A := frobeniusCompanion (d + 1) p) hprev_ne
      have hp1 : prev.1 + 1 < d + 1 := by
        dsimp [prev]
        omega
      have hpeq : d = prev.1 + 1 := by
        dsimp [prev]
        omega
      simpa [frobeniusCompanion_apply, hp1, hpeq] using hle

/-- The normalized reciprocal polynomial $q(z) = c_0^{-1} z^n p(1/z) = (p.\mathrm{coeff}\ 0)^{-1}
\cdot p.\mathrm{reverse}$ of `p : K[X]`. -/
noncomputable def normalizedReciprocalPoly {K : Type*} [Field K] (p : K[X]) : K[X] :=
  (p.coeff 0)⁻¹ • p.reverse

/-- Definitional expansion of `normalizedReciprocalPoly`. -/
theorem normalizedReciprocalPoly_def {K : Type*} [Field K] (p : K[X]) :
    normalizedReciprocalPoly p = (p.coeff 0)⁻¹ • p.reverse := by rfl

/-- Coefficients of `normalizedReciprocalPoly p` for `k ≤ p.natDegree`. -/
theorem coeff_normalizedReciprocalPoly_of_le {K : Type*} [Field K] (p : K[X]) {k : ℕ}
    (hk : k ≤ p.natDegree) :
    (normalizedReciprocalPoly p).coeff k = p.coeff (p.natDegree - k) / p.coeff 0 := by
  rw [normalizedReciprocalPoly_def, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_reverse,
    Polynomial.revAt_le hk, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- Constant coefficient of `normalizedReciprocalPoly p` for monic `p`. -/
theorem coeff_zero_normalizedReciprocalPoly {K : Type*} [Field K] {p : K[X]} (hp : p.Monic) :
    (normalizedReciprocalPoly p).coeff 0 = (p.coeff 0)⁻¹ := by
  rw [coeff_normalizedReciprocalPoly_of_le p (Nat.zero_le _), Nat.sub_zero,
    Polynomial.coeff_natDegree, hp.leadingCoeff, one_div]

/-- When `p.coeff 0 ≠ 0`, `normalizedReciprocalPoly p` has the same `natDegree` as `p`. -/
theorem natDegree_normalizedReciprocalPoly {K : Type*} [Field K] {p : K[X]}
    (hc0 : p.coeff 0 ≠ 0) :
    (normalizedReciprocalPoly p).natDegree = p.natDegree := by
  have htrail : p.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero_of_constantCoeff_ne_zero hc0
  have hrev_deg : p.reverse.natDegree = p.natDegree := by
    have h := Polynomial.natDegree_eq_reverse_natDegree_add_natTrailingDegree p
    omega
  rw [normalizedReciprocalPoly_def, Polynomial.natDegree_smul _ (inv_ne_zero hc0), hrev_deg]

/-- When `p.coeff 0 ≠ 0`, `normalizedReciprocalPoly p` is monic. -/
theorem monic_normalizedReciprocalPoly {K : Type*} [Field K] {p : K[X]}
    (hc0 : p.coeff 0 ≠ 0) :
    (normalizedReciprocalPoly p).Monic := by
  rw [Polynomial.Monic.def, Polynomial.leadingCoeff, natDegree_normalizedReciprocalPoly hc0,
    coeff_normalizedReciprocalPoly_of_le p le_rfl, Nat.sub_self, div_self hc0]

/-- Nonzero roots of `p` correspond to reciprocal roots of `normalizedReciprocalPoly p`: for
`p.coeff 0 ≠ 0` and `lam ≠ 0`, `(normalizedReciprocalPoly p).IsRoot lam⁻¹ ↔ p.IsRoot lam`. -/
theorem isRoot_inv_normalizedReciprocalPoly_iff {K : Type*} [Field K] {p : K[X]}
    (hc0 : p.coeff 0 ≠ 0) {lam : K} (hlam : lam ≠ 0) :
    (normalizedReciprocalPoly p).IsRoot lam⁻¹ ↔ p.IsRoot lam := by
  rw [normalizedReciprocalPoly_def, Polynomial.IsRoot.def, Polynomial.IsRoot.def,
    Polynomial.eval_smul, smul_eq_mul, mul_eq_zero, inv_eq_zero]
  have hnot : ¬ (p.coeff 0 = 0) := hc0
  simp only [hnot, false_or]
  let instInv : Invertible lam := invertibleOfNonzero hlam
  exact Polynomial.eval₂_reflect_eq_zero_iff (RingHom.id K) lam p.natDegree p le_rfl

/-- If `p.IsRoot lam` and `p.coeff 0 ≠ 0`, then `lam ≠ 0`. -/
theorem ne_zero_of_isRoot_of_coeff_zero_ne_zero {K : Type*} [Field K] {p : K[X]}
    (hc0 : p.coeff 0 ≠ 0) {lam : K} (hroot : p.IsRoot lam) :
    lam ≠ 0 := by
  intro h0
  subst h0
  rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero] at hroot
  exact hc0 hroot

/-- Any monic polynomial having a root in a nontrivial ring has positive `natDegree`. -/
theorem pos_natDegree_of_monic_of_isRoot {R : Type*} [CommRing R] [Nontrivial R] {p : R[X]}
    (hp : p.Monic) {lam : R} (hroot : p.IsRoot lam) :
    1 ≤ p.natDegree := by
  by_contra hlt
  have hdeg0 : p.natDegree = 0 := by omega
  have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp hdeg0
  rw [hp1, Polynomial.IsRoot.def, Polynomial.eval_one] at hroot
  exact one_ne_zero hroot

end CompanionAndReciprocal

end Papers.arxiv_2601_04228
