module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Birgit Hillebrecht, "L2-L2-gain bounds for
   quadratic output systems", arXiv:2607.00552v2, https://arxiv.org/abs/2607.00552v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Basic

/-!
# Vector and Matrix Norms and Full-Matrix Reconstruction for Quadratic-Output Systems

This module formalizes the vector and matrix norms ($\|\cdot\|_2$, $\|\cdot\|_F$, and
$\sigma_{\max}$) and the full-matrix reconstruction map $\mathrm{vtf}_{k \times l}$ from Section 1
(`Hil26.tex:40-96`) of Birgit Hillebrecht, *"$\mathcal{L}_2$-$\mathcal{L}_2$-gain bounds for
quadratic output systems"* (`arXiv:2607.00552v2`).

## Main declarations

* `Papers.arxiv_2607_00552.vecNormSq`, `Papers.arxiv_2607_00552.vecNorm`,
  `Papers.arxiv_2607_00552.vecKronecker`: Euclidean 2-norm and Kronecker product of vectors
  (`Hil26.tex:44, 95, 197`).
* `Papers.arxiv_2607_00552.frobNormSq`, `Papers.arxiv_2607_00552.frobNorm`,
  `Papers.arxiv_2607_00552.spectralNorm`, `Papers.arxiv_2607_00552.maxSingVal`,
  `Papers.arxiv_2607_00552.spectralNorm_eq_frobNorm_of_unique`:
  Frobenius norm $\|\cdot\|_F$, spectral norm / largest singular value $\sigma_{\max}$, and their
  single-output equality.
* `Papers.arxiv_2607_00552.vtf`: reconstruction $\mathrm{vtf}_{k \times l}$ of a full $k \times l$
  matrix from its column-stacked vectorization (`Hil26.tex:80, 95`), inverse to `Matrix.vec`.
-/

public section

open Matrix
open scoped Kronecker Matrix

namespace Papers.arxiv_2607_00552

/-- Squared Euclidean 2-norm $\|v\|_2^2 = \sum_i \|v_i\|^2$ of a vector `v : ι → 𝕜`
(`Hil26.tex:95`). -/
def vecNormSq {ι 𝕜 : Type*} [Fintype ι] [Norm 𝕜] (v : ι → 𝕜) : ℝ :=
  ∑ i : ι, ‖v i‖ ^ 2

/-- Definitional expansion of `vecNormSq`. -/
theorem vecNormSq_def {ι 𝕜 : Type*} [Fintype ι] [Norm 𝕜] (v : ι → 𝕜) :
    vecNormSq v = ∑ i : ι, ‖v i‖ ^ 2 := by rfl

/-- Euclidean 2-norm $\|v\|_2 = \sqrt{\sum_i \|v_i\|^2}$ of a vector `v : ι → 𝕜`
(`Hil26.tex:95`). -/
noncomputable def vecNorm {ι 𝕜 : Type*} [Fintype ι] [Norm 𝕜] (v : ι → 𝕜) : ℝ :=
  Real.sqrt (vecNormSq v)

/-- Definitional expansion of `vecNorm`. -/
theorem vecNorm_def {ι 𝕜 : Type*} [Fintype ι] [Norm 𝕜] (v : ι → 𝕜) :
    vecNorm v = Real.sqrt (vecNormSq v) := by rfl

/-- Nonnegativity of `vecNormSq`. -/
@[simp]
theorem vecNormSq_nonneg {ι 𝕜 : Type*} [Fintype ι] [Norm 𝕜] (v : ι → 𝕜) :
    0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `vecNorm`. -/
@[simp]
theorem vecNorm_nonneg {ι 𝕜 : Type*} [Fintype ι] [Norm 𝕜] (v : ι → 𝕜) :
    0 ≤ vecNorm v :=
  Real.sqrt_nonneg _

/-- Squaring `vecNorm v` recovers `vecNormSq v`. -/
@[simp]
theorem sq_vecNorm {ι 𝕜 : Type*} [Fintype ι] [Norm 𝕜] (v : ι → 𝕜) :
    vecNorm v ^ 2 = vecNormSq v :=
  Real.sq_sqrt (vecNormSq_nonneg v)

/-- `vecNormSq` of the zero vector is `0`. -/
@[simp]
theorem vecNormSq_zero {ι 𝕜 : Type*} [Fintype ι] [SeminormedAddCommGroup 𝕜] :
    vecNormSq (0 : ι → 𝕜) = 0 := by
  simp [vecNormSq_def]

/-- `vecNorm` of the zero vector is `0`. -/
@[simp]
theorem vecNorm_zero {ι 𝕜 : Type*} [Fintype ι] [SeminormedAddCommGroup 𝕜] :
    vecNorm (0 : ι → 𝕜) = 0 := by
  simp [vecNorm_def]

/-- `vecNormSq` is invariant under casting real vectors to complex vectors. -/
@[simp]
theorem vecNormSq_comp_ofReal {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vecNormSq (Complex.ofReal ∘ v) = vecNormSq v := by
  simp [vecNormSq_def]

/-- `vecNorm` is invariant under casting real vectors to complex vectors. -/
@[simp]
theorem vecNorm_comp_ofReal {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vecNorm (Complex.ofReal ∘ v) = vecNorm v := by
  simp [vecNorm_def]

/-- Kronecker product $u \otimes v$ of two vectors `u : m → R` and `v : n → R`, indexed by
`m × n` (`Hil26.tex:44, 72-73, 111`). -/
def vecKronecker {m n R : Type*} [Mul R] (u : m → R) (v : n → R) : m × n → R :=
  fun ij ↦ u ij.1 * v ij.2

/-- Definitional expansion of `vecKronecker`. -/
theorem vecKronecker_def {m n R : Type*} [Mul R] (u : m → R) (v : n → R) :
    vecKronecker u v = fun ij ↦ u ij.1 * v ij.2 := by rfl

/-- Evaluation of `vecKronecker u v` at `(i, j)`. -/
@[simp]
theorem vecKronecker_apply {m n R : Type*} [Mul R] (u : m → R) (v : n → R) (ij : m × n) :
    vecKronecker u v ij = u ij.1 * v ij.2 := by rfl

/-- Action of a Kronecker product matrix `(A ⊗ₖ B)` on `vecKronecker u v` equals
`vecKronecker (A *ᵥ u) (B *ᵥ v)` (`Hil26.tex:67, 72-73, 110-111, 343-346`). -/
theorem kronecker_mulVec_vecKronecker {l m p q R : Type*} [CommSemiring R] [Fintype m] [Fintype q]
    (A : Matrix l m R) (B : Matrix p q R) (u : m → R) (v : q → R) :
    (A ⊗ₖ B) *ᵥ vecKronecker u v = vecKronecker (A *ᵥ u) (B *ᵥ v) :=
  Matrix.kronecker_mulVec_mul A B u v

/-- Multiplicativity of `vecNormSq` under `vecKronecker`:
$\|u \otimes v\|_2^2 = \|u\|_2^2 \|v\|_2^2$ (`Hil26.tex:197, 201, 388`). -/
theorem vecNormSq_vecKronecker {m n 𝕜 : Type*} [Fintype m] [Fintype n] [NormedDivisionRing 𝕜]
    (u : m → 𝕜) (v : n → 𝕜) :
    vecNormSq (vecKronecker u v) = vecNormSq u * vecNormSq v := by
  simp only [vecNormSq_def, vecKronecker_apply, norm_mul, mul_pow, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]

/-- Multiplicativity of `vecNorm` under `vecKronecker`:
$\|u \otimes v\|_2 = \|u\|_2 \|v\|_2$ (`Hil26.tex:197, 201, 388`). -/
theorem vecNorm_vecKronecker {m n 𝕜 : Type*} [Fintype m] [Fintype n] [NormedDivisionRing 𝕜]
    (u : m → 𝕜) (v : n → 𝕜) :
    vecNorm (vecKronecker u v) = vecNorm u * vecNorm v := by
  rw [vecNorm_def, vecNorm_def, vecNorm_def, vecNormSq_vecKronecker,
    Real.sqrt_mul (vecNormSq_nonneg u)]

/-- Squared Frobenius norm $\|M\|_F^2 = \sum_{i, j} \|M_{i, j}\|^2$ of a matrix `M : Matrix ι κ 𝕜`
(`Hil26.tex:95`, `def.tex:21, 354, 377`). -/
def frobNormSq {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [Norm 𝕜] (M : Matrix ι κ 𝕜) : ℝ :=
  ∑ i : ι, ∑ j : κ, ‖M i j‖ ^ 2

/-- Definitional expansion of `frobNormSq`. -/
theorem frobNormSq_def {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [Norm 𝕜] (M : Matrix ι κ 𝕜) :
    frobNormSq M = ∑ i : ι, ∑ j : κ, ‖M i j‖ ^ 2 := by rfl

/-- Frobenius norm $\|M\|_F = \sqrt{\sum_{i, j} \|M_{i, j}\|^2}$ of a matrix `M : Matrix ι κ 𝕜`
(`Hil26.tex:95`, `def.tex:21, 354, 377`). -/
noncomputable def frobNorm {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [Norm 𝕜]
    (M : Matrix ι κ 𝕜) : ℝ :=
  Real.sqrt (frobNormSq M)

/-- Definitional expansion of `frobNorm`. -/
theorem frobNorm_def {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [Norm 𝕜] (M : Matrix ι κ 𝕜) :
    frobNorm M = Real.sqrt (frobNormSq M) := by rfl

/-- Nonnegativity of `frobNormSq`. -/
@[simp]
theorem frobNormSq_nonneg {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [Norm 𝕜] (M : Matrix ι κ 𝕜) :
    0 ≤ frobNormSq M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `frobNorm`. -/
@[simp]
theorem frobNorm_nonneg {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [Norm 𝕜] (M : Matrix ι κ 𝕜) :
    0 ≤ frobNorm M :=
  Real.sqrt_nonneg _

/-- Squaring `frobNorm M` recovers `frobNormSq M`. -/
@[simp]
theorem sq_frobNorm {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [Norm 𝕜] (M : Matrix ι κ 𝕜) :
    frobNorm M ^ 2 = frobNormSq M :=
  Real.sq_sqrt (frobNormSq_nonneg M)

/-- The squared Frobenius norm of `M` equals the sum of the squared Euclidean 2-norms of its rows
(`Hil26.tex:121, 225, 255`). -/
theorem frobNormSq_eq_sum_vecNormSq_row {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [Norm 𝕜]
    (M : Matrix ι κ 𝕜) :
    frobNormSq M = ∑ i : ι, vecNormSq (M i) := by rfl

/-- The squared Frobenius norm of `M` equals the squared Euclidean 2-norm of its vectorization
`M.vec` (`Hil26.tex:82, 125, 183-187`). -/
theorem frobNormSq_eq_vecNormSq_vec {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [Norm 𝕜]
    (M : Matrix ι κ 𝕜) :
    frobNormSq M = vecNormSq M.vec := by
  simp only [frobNormSq_def, vecNormSq_def, Matrix.vec, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- The Frobenius norm of `M` equals the Euclidean 2-norm of `M.vec`. -/
theorem frobNorm_eq_vecNorm_vec {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [Norm 𝕜]
    (M : Matrix ι κ 𝕜) :
    frobNorm M = vecNorm M.vec := by
  rw [frobNorm_def, vecNorm_def, frobNormSq_eq_vecNormSq_vec]

/-- `frobNormSq` is invariant under matrix transpose. -/
@[simp]
theorem frobNormSq_transpose {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [Norm 𝕜]
    (M : Matrix ι κ 𝕜) :
    frobNormSq Mᵀ = frobNormSq M := by
  simp only [frobNormSq_def, transpose_apply]
  exact Finset.sum_comm

/-- `frobNormSq` of a complex matrix equals the real part of $\mathrm{trace}(M^H M)$
(`Hil26.tex:225`). -/
theorem frobNormSq_eq_re_trace_conjTranspose_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℂ) :
    frobNormSq M = (Mᴴ * M).trace.re := by
  simp only [frobNormSq_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Cauchy-Schwarz inequality for the squared dot product of vectors:
$\|u \cdot v\|^2 \le \|u\|_2^2 \|v\|_2^2$ (`Hil26.tex:181, 352, 359`). -/
theorem sq_norm_dotProduct_le_vecNormSq_mul_vecNormSq {ι 𝕜 : Type*} [Fintype ι]
    [NormedDivisionRing 𝕜] (u v : ι → 𝕜) :
    ‖u ⬝ᵥ v‖ ^ 2 ≤ vecNormSq u * vecNormSq v := by
  calc ‖u ⬝ᵥ v‖ ^ 2
      = ‖∑ i : ι, u i * v i‖ ^ 2 := rfl
    _ ≤ (∑ i : ι, ‖u i * v i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ = (∑ i : ι, ‖u i‖ * ‖v i‖) ^ 2 := by
        simp_rw [norm_mul]
    _ ≤ (∑ i : ι, ‖u i‖ ^ 2) * ∑ i : ι, ‖v i‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖u i‖) (fun i ↦ ‖v i‖)
    _ = vecNormSq u * vecNormSq v := rfl

/-- Cauchy-Schwarz inequality for the dot product of vectors:
$\|u \cdot v\| \le \|u\|_2 \|v\|_2$ (`Hil26.tex:181, 352, 359`). -/
theorem norm_dotProduct_le_vecNorm_mul_vecNorm {ι 𝕜 : Type*} [Fintype ι]
    [NormedDivisionRing 𝕜] (u v : ι → 𝕜) :
    ‖u ⬝ᵥ v‖ ≤ vecNorm u * vecNorm v := by
  rw [← Real.sqrt_sq (norm_nonneg _), vecNorm_def, vecNorm_def,
    ← Real.sqrt_mul (vecNormSq_nonneg u)]
  exact Real.sqrt_le_sqrt (sq_norm_dotProduct_le_vecNormSq_mul_vecNormSq u v)

/-- Submultiplicativity of `vecNormSq` under matrix-vector multiplication with `frobNormSq`:
$\|M v\|_2^2 \le \|M\|_F^2 \|v\|_2^2$ (`Hil26.tex:358, 386`). -/
theorem vecNormSq_mulVec_le_frobNormSq_mul_vecNormSq {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ]
    [NormedDivisionRing 𝕜] (M : Matrix ι κ 𝕜) (v : κ → 𝕜) :
    vecNormSq (M *ᵥ v) ≤ frobNormSq M * vecNormSq v := by
  calc vecNormSq (M *ᵥ v)
      = ∑ i : ι, ‖M i ⬝ᵥ v‖ ^ 2 := rfl
    _ ≤ ∑ i : ι, vecNormSq (M i) * vecNormSq v :=
        Finset.sum_le_sum fun i _ ↦ sq_norm_dotProduct_le_vecNormSq_mul_vecNormSq (M i) v
    _ = (∑ i : ι, vecNormSq (M i)) * vecNormSq v := (Finset.sum_mul _ _ _).symm
    _ = frobNormSq M * vecNormSq v := rfl

/-- Submultiplicativity of `vecNorm` under matrix-vector multiplication with `frobNorm`:
$\|M v\|_2 \le \|M\|_F \|v\|_2$ (`Hil26.tex:358, 386`). -/
theorem vecNorm_mulVec_le_frobNorm_mul_vecNorm {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ]
    [NormedDivisionRing 𝕜] (M : Matrix ι κ 𝕜) (v : κ → 𝕜) :
    vecNorm (M *ᵥ v) ≤ frobNorm M * vecNorm v := by
  rw [vecNorm_def, frobNorm_def, vecNorm_def, ← Real.sqrt_mul (frobNormSq_nonneg M)]
  exact Real.sqrt_le_sqrt (vecNormSq_mulVec_le_frobNormSq_mul_vecNormSq M v)

/-- Spectral 2-norm $\|M\|_2 = \sup_{\|v\|_2 \le 1} \|M v\|_2$ of a matrix `M : Matrix ι κ 𝕜`
(`Hil26.tex:95, 358, 386, 429`). -/
noncomputable def spectralNorm {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [NormedDivisionRing 𝕜]
    (M : Matrix ι κ 𝕜) : ℝ :=
  sSup {r : ℝ | ∃ v : κ → 𝕜, vecNorm v ≤ 1 ∧ r = vecNorm (M *ᵥ v)}

/-- Definitional expansion of `spectralNorm`. -/
theorem spectralNorm_def {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [NormedDivisionRing 𝕜]
    (M : Matrix ι κ 𝕜) :
    spectralNorm M = sSup {r : ℝ | ∃ v : κ → 𝕜, vecNorm v ≤ 1 ∧ r = vecNorm (M *ᵥ v)} := by rfl

/-- Largest singular value $\sigma_{\max}(M)$ of a matrix `M : Matrix ι κ 𝕜`, coinciding with the
spectral 2-norm $\|M\|_2$ (`def.tex:375`, `Hil26.tex:429, 433, 449`). -/
noncomputable abbrev maxSingVal {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [NormedDivisionRing 𝕜]
    (M : Matrix ι κ 𝕜) : ℝ :=
  spectralNorm M

private lemma bddAbove_spectralNorm_set {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ]
    [NormedDivisionRing 𝕜] (M : Matrix ι κ 𝕜) :
    BddAbove {r : ℝ | ∃ v : κ → 𝕜, vecNorm v ≤ 1 ∧ r = vecNorm (M *ᵥ v)} := by
  refine ⟨frobNorm M, ?_⟩
  rintro r ⟨v, hv, rfl⟩
  calc vecNorm (M *ᵥ v)
      ≤ frobNorm M * vecNorm v := vecNorm_mulVec_le_frobNorm_mul_vecNorm M v
    _ ≤ frobNorm M * 1 := mul_le_mul_of_nonneg_left hv (frobNorm_nonneg M)
    _ = frobNorm M := mul_one _

private lemma nonempty_spectralNorm_set {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ]
    [NormedDivisionRing 𝕜] (M : Matrix ι κ 𝕜) :
    {r : ℝ | ∃ v : κ → 𝕜, vecNorm v ≤ 1 ∧ r = vecNorm (M *ᵥ v)}.Nonempty :=
  ⟨0, 0, by simp, by simp [Matrix.mulVec_zero]⟩

/-- The spectral norm of a matrix is bounded above by its Frobenius norm:
$\|M\|_2 \le \|M\|_F$. -/
theorem spectralNorm_le_frobNorm {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [NormedDivisionRing 𝕜]
    (M : Matrix ι κ 𝕜) :
    spectralNorm M ≤ frobNorm M := by
  rw [spectralNorm_def]
  refine csSup_le (nonempty_spectralNorm_set M) ?_
  rintro r ⟨v, hv, rfl⟩
  calc vecNorm (M *ᵥ v)
      ≤ frobNorm M * vecNorm v := vecNorm_mulVec_le_frobNorm_mul_vecNorm M v
    _ ≤ frobNorm M * 1 := mul_le_mul_of_nonneg_left hv (frobNorm_nonneg M)
    _ = frobNorm M := mul_one _

/-- Nonnegativity of `spectralNorm`. -/
@[simp]
theorem spectralNorm_nonneg {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [NormedDivisionRing 𝕜]
    (M : Matrix ι κ 𝕜) :
    0 ≤ spectralNorm M := by
  rw [spectralNorm_def]
  refine le_csSup (bddAbove_spectralNorm_set M) ?_
  exact ⟨0, by simp, by simp [Matrix.mulVec_zero]⟩

/-- Fundamental operator-norm bound $\|M v\|_2 \le \|M\|_2 \|v\|_2$ for `spectralNorm` over
$\mathbb{R}$ or $\mathbb{C}$ (`Hil26.tex:358, 386`). -/
theorem vecNorm_mulVec_le_spectralNorm_mul_vecNorm {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ]
    [RCLike 𝕜] (M : Matrix ι κ 𝕜) (v : κ → 𝕜) :
    vecNorm (M *ᵥ v) ≤ spectralNorm M * vecNorm v := by
  by_cases hv0 : vecNorm v = 0
  · have hv_sq : vecNormSq v = 0 := by
      rw [← sq_vecNorm, hv0, sq, mul_zero]
    have hv_zero : ∀ j : κ, v j = 0 := by
      intro j
      have hj : ‖v j‖ ^ 2 = 0 := by
        refine le_antisymm ?_ (sq_nonneg _)
        rw [← hv_sq, vecNormSq_def]
        exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖v k‖) (Finset.mem_univ j)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
    have hveq : v = 0 := funext hv_zero
    simp [hveq, Matrix.mulVec_zero]
  · have hv_pos : 0 < vecNorm v := lt_of_le_of_ne (vecNorm_nonneg v) (Ne.symm hv0)
    let c : 𝕜 := algebraMap ℝ 𝕜 (vecNorm v)⁻¹
    have hc_norm : ‖c‖ = (vecNorm v)⁻¹ := by
      simp [c, abs_of_pos hv_pos]
    let w : κ → 𝕜 := c • v
    have hw_normSq : vecNormSq w = (vecNorm v)⁻¹ ^ 2 * vecNormSq v := by
      simp only [vecNormSq_def, w, Pi.smul_apply, smul_eq_mul, norm_mul, hc_norm, mul_pow,
        ← Finset.mul_sum]
    have hw_norm : vecNorm w = 1 := by
      rw [vecNorm_def, hw_normSq, ← sq_vecNorm, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hv0),
        Real.sqrt_one]
    have hMw_normSq : vecNormSq (M *ᵥ w) = (vecNorm v)⁻¹ ^ 2 * vecNormSq (M *ᵥ v) := by
      have hMw : M *ᵥ w = c • (M *ᵥ v) := Matrix.mulVec_smul M c v
      rw [hMw]
      simp only [vecNormSq_def, Pi.smul_apply, smul_eq_mul, norm_mul, hc_norm, mul_pow,
        ← Finset.mul_sum]
    have hMw_norm : vecNorm (M *ᵥ w) = (vecNorm v)⁻¹ * vecNorm (M *ᵥ v) := by
      rw [vecNorm_def, hMw_normSq, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (inv_nonneg.mpr hv_pos.le), ← vecNorm_def]
    have hle : vecNorm (M *ᵥ w) ≤ spectralNorm M := by
      rw [spectralNorm_def]
      exact le_csSup (bddAbove_spectralNorm_set M) ⟨w, hw_norm.le, rfl⟩
    rw [hMw_norm] at hle
    calc vecNorm (M *ᵥ v)
        = (vecNorm v * (vecNorm v)⁻¹) * vecNorm (M *ᵥ v) := by
          rw [mul_inv_cancel₀ hv0, one_mul]
      _ = ((vecNorm v)⁻¹ * vecNorm (M *ᵥ v)) * vecNorm v := by ring
      _ ≤ spectralNorm M * vecNorm v :=
          mul_le_mul_of_nonneg_right hle hv_pos.le

/-- Squared operator-norm bound $\|M v\|_2^2 \le \|M\|_2^2 \|v\|_2^2$ (`Hil26.tex:358, 386`). -/
theorem vecNormSq_mulVec_le_sq_spectralNorm_mul_vecNormSq {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ]
    [RCLike 𝕜] (M : Matrix ι κ 𝕜) (v : κ → 𝕜) :
    vecNormSq (M *ᵥ v) ≤ spectralNorm M ^ 2 * vecNormSq v := by
  rw [← sq_vecNorm (M *ᵥ v), ← sq_vecNorm v, ← mul_pow]
  exact pow_le_pow_left₀ (vecNorm_nonneg _) (vecNorm_mulVec_le_spectralNorm_mul_vecNorm M v) 2

/-- For a single-output row vector (`Unique ι`, i.e. $p = 1$), the Frobenius norm and the spectral
norm coincide: $\|M\|_F = \|M\|_2$. -/
theorem spectralNorm_eq_frobNorm_of_unique {ι κ : Type*} [Fintype ι] [Unique ι] [Fintype κ]
    (M : Matrix ι κ ℂ) :
    spectralNorm M = frobNorm M := by
  refine le_antisymm (spectralNorm_le_frobNorm M) ?_
  have hM_frobSq : frobNormSq M = vecNormSq (M default) := by
    rw [frobNormSq_eq_sum_vecNormSq_row, Fintype.sum_unique]
  have hM_frob : frobNorm M = vecNorm (M default) := by
    rw [frobNorm_def, vecNorm_def, hM_frobSq]
  by_cases h0 : frobNorm M = 0
  · rw [h0]
    exact spectralNorm_nonneg M
  · have hpos : 0 < vecNorm (M default) := by
      rw [← hM_frob]
      exact lt_of_le_of_ne (frobNorm_nonneg M) (Ne.symm h0)
    let v : κ → ℂ := fun j ↦ ((vecNorm (M default))⁻¹ : ℝ) • star (M default j)
    have hv_normSq : vecNormSq v = 1 := by
      simp only [vecNormSq_def, v, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
        norm_star, mul_pow, ← Finset.mul_sum]
      rw [← vecNormSq_def, ← sq_vecNorm, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hpos.ne')]
    have hv_norm : vecNorm v = 1 := by
      rw [vecNorm_def, hv_normSq, Real.sqrt_one]
    have hMv_normSq : vecNormSq (M *ᵥ v) = frobNorm M ^ 2 := by
      rw [vecNormSq_def, Fintype.sum_unique]
      have hdot : (M *ᵥ v) default = (vecNorm (M default) : ℂ) := by
        simp only [Matrix.mulVec, dotProduct, v, Complex.real_smul]
        calc ∑ j : κ, M default j * (↑(vecNorm (M default))⁻¹ * star (M default j))
            = ↑(vecNorm (M default))⁻¹ * ∑ j : κ, M default j * star (M default j) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ↑(vecNorm (M default))⁻¹ * ↑(vecNormSq (M default)) := by
              congr 1
              simp only [vecNormSq_def, Complex.ofReal_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              change M default j * (starRingEnd ℂ) (M default j) = ↑(‖M default j‖ ^ 2)
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          _ = (vecNorm (M default) : ℂ) := by
              rw [← sq_vecNorm]
              push_cast
              have hne : (vecNorm (M default) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
              field_simp [hne]
      rw [hdot, Complex.norm_real, Real.norm_of_nonneg hpos.le, hM_frob]
    have hMv_norm : vecNorm (M *ᵥ v) = frobNorm M := by
      rw [vecNorm_def, hMv_normSq, Real.sqrt_sq (frobNorm_nonneg M)]
    rw [← hMv_norm, spectralNorm_def]
    exact le_csSup (bddAbove_spectralNorm_set M) ⟨v, hv_norm.le, rfl⟩

/-- Reconstruction $\mathrm{vtf}_{k \times l}(v)$ of a full $k \times l$ matrix from a vector
`v : l × k → R` (`def.tex:257`, `Hil26.tex:80, 95`), defined as the inverse of
`Matrix.vecLinearEquiv R k l`. -/
def vtf {k l R : Type*} [Semiring R] (v : l × k → R) : Matrix k l R :=
  (Matrix.vecLinearEquiv R k l).symm v

/-- Definitional expansion of `vtf`. -/
theorem vtf_def {k l R : Type*} [Semiring R] (v : l × k → R) :
    vtf v = (Matrix.vecLinearEquiv R k l).symm v := by rfl

/-- Evaluation of `vtf v` at `(i, j)` returns `v (j, i)`. -/
@[simp]
theorem vtf_apply {k l R : Type*} [Semiring R] (v : l × k → R) (i : k) (j : l) :
    vtf v i j = v (j, i) :=
  Matrix.vecLinearEquiv_symm_apply v i j

/-- Vectorizing `vtf v` recovers `v` (`Hil26.tex:95`). -/
@[simp]
theorem vec_vtf {k l R : Type*} [Semiring R] (v : l × k → R) :
    (vtf v).vec = v := by
  ext ij
  simp [Matrix.vec]

/-- Applying `vtf` to `A.vec` recovers `A` (`Hil26.tex:95`). -/
@[simp]
theorem vtf_vec {k l R : Type*} [Semiring R] (A : Matrix k l R) :
    vtf A.vec = A :=
  Matrix.vecLinearEquiv_symm_vec A

/-- Quadratic form identity connecting `vtf` and `vecKronecker`:
$r \cdot (u \otimes v) = v^T \mathrm{vtf}(r) u$ (`Hil26.tex:80-82, 344-347`). -/
theorem dotProduct_vecKronecker_eq_dotProduct_vtf_mulVec {k l R : Type*} [CommSemiring R]
    [Fintype k] [Fintype l] (r : l × k → R) (u : l → R) (v : k → R) :
    r ⬝ᵥ vecKronecker u v = v ⬝ᵥ (vtf r *ᵥ u) := by
  simp only [dotProduct, vecKronecker_apply, Matrix.mulVec, vtf_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

end Papers.arxiv_2607_00552
