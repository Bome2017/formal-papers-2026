module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sonia Reilly, Georg Stadler, "Amortized
   low-rank approximation for hyperparameter marginalization in PDE-governed Bayesian inverse
   problems", arXiv:2607.03355, https://arxiv.org/abs/2607.03355v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Analysis.Matrix.Spectrum
public import Papers.arxiv_2607_03355.WeightedBayesian

/-!
# Prior-Preconditioned Low-Rank Precision Updates and Spectral Bounds

This module formalizes the prior-preconditioned precision update (PP) method for linear Gaussian
Bayesian inverse problems on weighted finite-element parameter spaces, together with reusable
descending spectral decompositions and Loewner/Weyl eigenvalue comparison inequalities under
standard Lean axioms.

In a discretized inverse problem with symmetric positive-definite mass matrix `M`, invertible
prior square-root factor `R` with prior precision `Q_pr = δ^2 • ((M⁻¹ * Rᵀ) * R)`, forward map
`A : Matrix (Fin q) (Fin n) ℝ`, and noise precision `(1 / σ^2) • P`, factoring out the prior
yields the prior-preconditioned precision update
`ppUpdateMatrix M R A P = (M⁻¹ * Rᵀ)⁻¹ * (M⁻¹ * Aᵀ * P * A) * R⁻¹`.
When `M` and `R` are invertible, the mass matrix cancels algebraically so that
`ppUpdateMatrix M R A P = (A * R⁻¹)ᵀ * P * (A * R⁻¹)`, which is symmetric positive semidefinite
of rank at most `q` whenever `P` is positive semidefinite.

Truncating an orthonormal descending eigendecomposition `H = V * diag(λ) * Vᵀ` at rank `r`
splits `H` into a rank-`r` spectral approximation `V_r * Λ_r * V_rᵀ` and a remainder
`V_{r+} * Λ_{r+} * V_{r+}ᵀ`, expressed both via genuine rectangular submatrices indexed by
`{i : Fin n // (i : ℕ) < r}` and `{i : Fin n // r ≤ (i : ℕ)}` and via `n × n` diagonalizations.
The resulting approximate posterior precision `ppApproxPrecision` admits an exact
Sherman–Morrison–Woodbury inverse `ppApproxCovariance`, exact determinant-ratio log expansions,
tight log-determinant truncation error bounds, Rayleigh-quotient bounds (and eigenvector
attainment) for the posterior-mean quadratic error without conjugate gradients, and exactness
whenever `n ≤ r` or `q ≤ r`.

Finally, we establish cyclic Gram eigenvalue invariance, Loewner monotonicity, Weyl's additive
sandwich for positive-semidefinite perturbations, and congruence contraction bounds on
`sortedEigenvalues` to support amortized weakest-prior and unpreconditioned error bounds.

## Main declarations

* `Papers.arxiv_2607_03355.sortedEigenvalues`,
  `Papers.arxiv_2607_03355.canonicalEigenbasisMatrix`,
  `Papers.arxiv_2607_03355.IsDescendingEigenbasis`: canonical descending eigenvalues, canonical
  orthogonal eigenbasis matrix, and predicate for orthonormal descending eigendecompositions, with
  uniqueness `IsDescendingEigenbasis.eq_sortedEigenvalues`.
* `Papers.arxiv_2607_03355.truncSubmatrix`, `Papers.arxiv_2607_03355.remSubmatrix`,
  `Papers.arxiv_2607_03355.truncDiag`, `Papers.arxiv_2607_03355.remDiag`,
  `Papers.arxiv_2607_03355.truncSpectralApprox`, `Papers.arxiv_2607_03355.remSpectralApprox`:
  rank-`r` rectangular eigenvector blocks and spectral approximations.
* `Papers.arxiv_2607_03355.ppPriorPrecision`, `Papers.arxiv_2607_03355.ppExactPrecision`,
  `Papers.arxiv_2607_03355.ppUpdateMatrix`, `Papers.arxiv_2607_03355.ppApproxPrecision`,
  `Papers.arxiv_2607_03355.ppWoodburyDiag`, `Papers.arxiv_2607_03355.ppApproxCovariance`:
  prior-preconditioned precision update, rank-`r` approximate precision, and Woodbury covariance.
* `Papers.arxiv_2607_03355.ppLogDetError`, `Papers.arxiv_2607_03355.ppMeanError`:
  log-determinant error `e_1` and mean quadratic-form error `e_2`, together with their spectral
  identities, upper bounds, Rayleigh-quotient attainment, and observation-rank exactness.
* `Papers.arxiv_2607_03355.sortedEigenvalues_transpose_mul_self_eq`,
  `Papers.arxiv_2607_03355.sortedEigenvalues_mono`,
  `Papers.arxiv_2607_03355.sortedEigenvalues_add_posSemidef_sandwich`,
  `Papers.arxiv_2607_03355.sortedEigenvalues_conj_le_of_transpose_mul_self_le_one`:
  reusable spectral comparison inequalities for sorted eigenvalues.

## Source correspondence

* Section 3.1 (`latent.tex`, lines 297–314): log-determinant error `e_1` and mean quadratic error
  `e_2`.
* Section 3.2–3.3 (`latent.tex`, lines 316–435): prior factorization `Q_pr = δ^2 R^♯ R`,
  prior-preconditioned precision update, rank-`r` spectral split, Sherman–Morrison–Woodbury
  inverse, log-determinant ratio identities and tail bound, Rayleigh quotient maximum and CG-free
  error bound `e_2`.
* Section 4.1 (`latent.tex`, lines 442–529): Weyl perturbation, cyclic Gram spectrum, and
  congruence contraction tools used in the weakest-prior preconditioning error analysis.
* Section 5.1 (`latent.tex`, line 914): zero truncation error when the truncation rank `r` is at
  least the observation dimension `q`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped BigOperators MatrixOrder

namespace Papers.arxiv_2607_03355

/-! ### Descending Orthonormal Eigendecompositions and Uniqueness -/

/-- The `i`-th eigenvalue of a symmetric `n × n` real matrix `H` in descending (antitone) order,
using `0`-based indexing `i : Fin n` (corresponding to `λ_{i+1}` in `1`-based indexing). -/
noncomputable def sortedEigenvalues {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (i : Fin n) : ℝ :=
  hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)

/-- Explicit unfolding formula for `sortedEigenvalues`. -/
theorem sortedEigenvalues_def {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (i : Fin n) :
    sortedEigenvalues hH i = hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) := by
  rfl

/-- `sortedEigenvalues` depends only on the matrix, not on the proof of symmetry. -/
theorem sortedEigenvalues_proof_irrel {n : ℕ} {H₁ H₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (h : H₁ = H₂) (i : Fin n) :
    sortedEigenvalues h₁ i = sortedEigenvalues h₂ i := by
  subst h
  rfl

/-- The descending eigenvalue sequence `sortedEigenvalues hH` is antitone on `Fin n`. -/
theorem sortedEigenvalues_antitone {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) : Antitone (sortedEigenvalues hH) :=
  fun _ _ hij ↦ hH.eigenvalues₀_antitone (by simpa using hij)

/-- Every sorted eigenvalue of a symmetric positive-semidefinite matrix is nonnegative. -/
theorem sortedEigenvalues_nonneg {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) (i : Fin n) : 0 ≤ sortedEigenvalues hH.isHermitian i :=
  hH.eigenvalues₀_nonneg (Fin.cast (Fintype.card_fin n).symm i)

/-- Every sorted eigenvalue of a symmetric positive-definite matrix is strictly positive. -/
theorem sortedEigenvalues_pos {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) (i : Fin n) : 0 < sortedEigenvalues hH.isHermitian i := by
  rw [sortedEigenvalues_def, ← hH.isHermitian.eigenvalues_apply_equivOfCardEq]
  exact hH.eigenvalues_pos _

/-- Sorted eigenvalues of a symmetric positive-semidefinite matrix vanish from the matrix rank
onward (`0`-based index `d ≤ i`). -/
theorem sortedEigenvalues_eq_zero_of_rank_le {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) {d : ℕ} (hrank : H.rank ≤ d) (i : Fin n) (hi : d ≤ (i : ℕ)) :
    sortedEigenvalues hH.isHermitian i = 0 :=
  hH.eigenvalues₀_eq_zero_of_rank_le hrank (Fin.cast (Fintype.card_fin n).symm i)
    (by simpa using hi)

/-- Canonical orthogonal matrix whose columns form an orthonormal eigenbasis of `H` ordered to
match `sortedEigenvalues hH`. -/
noncomputable def canonicalEigenbasisMatrix {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) : Matrix (Fin n) (Fin n) ℝ :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix
    (((isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis finrank_euclideanSpace).reindex
      (Fin.castOrderIso (Fintype.card_fin n)).toEquiv).toBasis

/-- Explicit definition of `canonicalEigenbasisMatrix`. -/
theorem canonicalEigenbasisMatrix_def {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) :
    canonicalEigenbasisMatrix hH =
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix
        (((isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis finrank_euclideanSpace).reindex
          (Fin.castOrderIso (Fintype.card_fin n)).toEquiv).toBasis := by
  rfl

/-- Predicate stating that `V` is an orthogonal matrix of eigenvectors and `lam` is a descending
(`Antitone`) vector of eigenvalues diagonalizing the real matrix `H` as `H = V * diag(lam) * Vᵀ`. -/
def IsDescendingEigenbasis {n : ℕ} (H V : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) : Prop :=
  Vᵀ * V = 1 ∧ Antitone lam ∧ H = V * Matrix.diagonal lam * Vᵀ

/-- Explicit unfolding of `IsDescendingEigenbasis`. -/
theorem isDescendingEigenbasis_def {n : ℕ} (H V : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) :
    IsDescendingEigenbasis H V lam ↔
      Vᵀ * V = 1 ∧ Antitone lam ∧ H = V * Matrix.diagonal lam * Vᵀ := by rfl

/-- Simp characterization of `IsDescendingEigenbasis`. -/
@[simp, grind =]
theorem isDescendingEigenbasis_iff {n : ℕ} (H V : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) :
    IsDescendingEigenbasis H V lam ↔
      Vᵀ * V = 1 ∧ Antitone lam ∧ H = V * Matrix.diagonal lam * Vᵀ := by rfl

/-- Orthogonality `Vᵀ * V = 1` of an `IsDescendingEigenbasis`. -/
theorem IsDescendingEigenbasis.orthogonal {n : ℕ} {H V : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (h : IsDescendingEigenbasis H V lam) : Vᵀ * V = 1 := h.1

/-- Antitone property of `lam` in an `IsDescendingEigenbasis`. -/
theorem IsDescendingEigenbasis.antitone {n : ℕ} {H V : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (h : IsDescendingEigenbasis H V lam) : Antitone lam := h.2.1

/-- Spectral factorization `H = V * diag(lam) * Vᵀ` of an `IsDescendingEigenbasis`. -/
theorem IsDescendingEigenbasis.eq_spectral {n : ℕ} {H V : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (h : IsDescendingEigenbasis H V lam) :
    H = V * Matrix.diagonal lam * Vᵀ := h.2.2

/-- Right-orthogonality `V * Vᵀ = 1` for any square matrix satisfying `Vᵀ * V = 1`. -/
theorem mul_transpose_self_of_transpose_mul_self {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : Vᵀ * V = 1) : V * Vᵀ = 1 :=
  mul_eq_one_comm.mp hV

/-- Any matrix admitting an orthonormal descending eigendecomposition is symmetric
(`IsHermitian`). -/
theorem IsDescendingEigenbasis.isHermitian {n : ℕ} {H V : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (h : IsDescendingEigenbasis H V lam) : H.IsHermitian := by
  rcases h with ⟨_, _, rfl⟩
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  simp [Matrix.mul_assoc]

/-- Canonical existence: every real symmetric matrix `H` admits `canonicalEigenbasisMatrix hH` and
`sortedEigenvalues hH` as a descending orthonormal eigendecomposition. -/
theorem isDescendingEigenbasis_canonical {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) :
    IsDescendingEigenbasis H (canonicalEigenbasisMatrix hH) (sortedEigenvalues hH) := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    (Fin.castOrderIso (Fintype.card_fin n)).toEquiv
  let b := ((isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis
    finrank_euclideanSpace).reindex e
  have hmem : canonicalEigenbasisMatrix hH ∈ Matrix.unitaryGroup (Fin n) ℝ :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toMatrix_orthonormalBasis_mem_unitary b
  have hVtV : (canonicalEigenbasisMatrix hH)ᵀ * canonicalEigenbasisMatrix hH = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose] using hmem
  have hVVt : canonicalEigenbasisMatrix hH * (canonicalEigenbasisMatrix hH)ᵀ = 1 :=
    mul_transpose_self_of_transpose_mul_self hVtV
  refine ⟨hVtV, sortedEigenvalues_antitone hH, ?_⟩
  have hboth : H * canonicalEigenbasisMatrix hH =
      canonicalEigenbasisMatrix hH * Matrix.diagonal (sortedEigenvalues hH) := by
    ext r j
    have hcol : canonicalEigenbasisMatrix hH *ᵥ Pi.single j (1 : ℝ) = ⇑(b j) := by
      rw [Matrix.mulVec_single_one]; rfl
    have hesymm : e.symm j = Fin.cast (Fintype.card_fin n).symm j := rfl
    have heig : H *ᵥ ⇑(b j) = sortedEigenvalues hH j • ⇑(b j) := by
      have raw := (isSymmetric_toEuclideanLin_iff.mpr hH).apply_eigenvectorBasis
        finrank_euclideanSpace (e.symm j)
      rw [RCLike.ofReal_real_eq_id] at raw
      have raw' := congrArg WithLp.ofLp raw
      simp only [toLpLin_apply, WithLp.ofLp_smul] at raw'
      have hbj : ((isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis
          finrank_euclideanSpace (e.symm j)).ofLp = ⇑(b j) := by
        simp [b]
      rw [hbj] at raw'
      rw [sortedEigenvalues_def, Matrix.IsHermitian.eigenvalues₀, ← hesymm]
      exact raw'
    have hright : (canonicalEigenbasisMatrix hH * Matrix.diagonal (sortedEigenvalues hH)) *ᵥ
        Pi.single j (1 : ℝ) = sortedEigenvalues hH j • ⇑(b j) := by
      have hsingle : Pi.single j (sortedEigenvalues hH j) =
          sortedEigenvalues hH j • Pi.single j (1 : ℝ) := by ext k; simp [Pi.single_apply]
      rw [← Matrix.mulVec_mulVec, Matrix.diagonal_mulVec_single, mul_one, hsingle,
        Matrix.mulVec_smul, hcol]
    have hc := congrFun (heig.trans hright.symm) r
    rw [← hcol, Matrix.mulVec_mulVec, Matrix.mulVec_single_one,
      Matrix.mulVec_single_one] at hc
    exact hc
  calc
    H = H * (canonicalEigenbasisMatrix hH * (canonicalEigenbasisMatrix hH)ᵀ) := by
      rw [hVVt, Matrix.mul_one]
    _ = (H * canonicalEigenbasisMatrix hH) * (canonicalEigenbasisMatrix hH)ᵀ := by
      rw [Matrix.mul_assoc]
    _ = canonicalEigenbasisMatrix hH * Matrix.diagonal (sortedEigenvalues hH) *
          (canonicalEigenbasisMatrix hH)ᵀ := by rw [hboth]

/-- Uniqueness of sorted eigenvalues: any descending orthonormal eigendecomposition `(V, lam)` of
`H` has `lam = sortedEigenvalues hH`, regardless of eigenvalue multiplicities. -/
theorem IsDescendingEigenbasis.eq_sortedEigenvalues {n : ℕ} {H V : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (h : IsDescendingEigenbasis H V lam) (hH : H.IsHermitian) (i : Fin n) :
    lam i = sortedEigenvalues hH i := by
  rcases h with ⟨hVtV, hAnti, hEq⟩
  have hchar : H.charpoly = (Matrix.diagonal lam).charpoly := by
    rw [hEq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hVtV, Matrix.one_mul]
  have hrootsD : ((Matrix.diagonal lam).charpoly.roots.map RCLike.re).sort (· ≥ ·) =
      List.ofFn lam := by
    have hr : (Matrix.diagonal lam).charpoly.roots = Multiset.map lam Finset.univ.val := by
      rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
      · simp
      · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
    rw [hr, Multiset.map_map]
    have hcomp : RCLike.re ∘ lam = lam := rfl
    rw [hcomp, Fin.univ_val_map, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hAnti.sortedGE_ofFn
  have hlam_eq : List.ofFn lam = List.ofFn hH.eigenvalues₀ := by
    rw [← hrootsD, ← hchar, hH.sort_roots_charpoly_eq_eigenvalues₀]
  have hget := congrArg (fun l : List ℝ ↦ l[(i : ℕ)]?) hlam_eq
  have hi_card : (i : ℕ) < Fintype.card (Fin n) := by simp
  rw [sortedEigenvalues_def]
  simp only [List.getElem?_ofFn, i.2, hi_card, ↓reduceDIte, Option.some.injEq] at hget
  exact hget

/-- Two descending orthonormal eigendecompositions of the same matrix have identical eigenvalue
vectors. -/
theorem IsDescendingEigenbasis.lam_unique {n : ℕ} {H V₁ V₂ : Matrix (Fin n) (Fin n) ℝ}
    {lam₁ lam₂ : Fin n → ℝ} (h₁ : IsDescendingEigenbasis H V₁ lam₁)
    (h₂ : IsDescendingEigenbasis H V₂ lam₂) : lam₁ = lam₂ := by
  ext i
  rw [h₁.eq_sortedEigenvalues h₁.isHermitian i, h₂.eq_sortedEigenvalues h₁.isHermitian i]

/-- If `H` is positive semidefinite and `(V, lam)` is a descending orthonormal eigendecomposition
of `H`, then every `lam i` is nonnegative. -/
theorem IsDescendingEigenbasis.lam_nonneg {n : ℕ} {H V : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (hH : H.PosSemidef) (h : IsDescendingEigenbasis H V lam) (i : Fin n) :
    0 ≤ lam i := by
  rw [h.eq_sortedEigenvalues hH.isHermitian i]
  exact sortedEigenvalues_nonneg hH i

/-- Action of an eigendecomposition matrix `V` on standard basis vectors gives eigenvectors of
`H`. -/
theorem IsDescendingEigenbasis.mulVec_col {n : ℕ} {H V : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (h : IsDescendingEigenbasis H V lam) (i : Fin n) :
    H *ᵥ (V *ᵥ Pi.single i 1) = lam i • (V *ᵥ Pi.single i 1) := by
  rcases h with ⟨hVtV, _, rfl⟩
  have hsingle : Pi.single i (lam i) = lam i • Pi.single i (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  calc
    (V * Matrix.diagonal lam * Vᵀ) *ᵥ (V *ᵥ Pi.single i 1)
      = ((V * Matrix.diagonal lam) * (Vᵀ * V)) *ᵥ Pi.single i 1 := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (V * Matrix.diagonal lam) *ᵥ Pi.single i 1 := by rw [hVtV, Matrix.mul_one]
    _ = V *ᵥ (Matrix.diagonal lam *ᵥ Pi.single i 1) := by rw [← Matrix.mulVec_mulVec]
    _ = lam i • (V *ᵥ Pi.single i 1) := by
        rw [Matrix.diagonal_mulVec_single, mul_one, hsingle, Matrix.mulVec_smul]

/-! ### Rank-`r` Rectangular Blocks and Spectral Truncation -/

/-- Rectangular `n × min(r, n)` matrix `V_r` consisting of the first `r` columns of `V`, indexed
cleanly for any `r : ℕ` by `{i : Fin n // (i : ℕ) < r}`. -/
def truncSubmatrix {n : ℕ} (r : ℕ) (V : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) {i : Fin n // (i : ℕ) < r} ℝ := V.submatrix id Subtype.val

/-- Explicit definition of `truncSubmatrix`. -/
theorem truncSubmatrix_def {n : ℕ} (r : ℕ) (V : Matrix (Fin n) (Fin n) ℝ) :
    truncSubmatrix r V = V.submatrix id Subtype.val := by rfl

/-- Entrywise evaluation of `truncSubmatrix`. -/
@[simp, grind =]
theorem truncSubmatrix_apply {n : ℕ} (r : ℕ) (V : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) (j : {k : Fin n // (k : ℕ) < r}) :
    truncSubmatrix r V i j = V i j.1 := by rfl

/-- Rectangular `n × (n - min(r, n))` matrix `V_{r+}` consisting of the trailing columns of `V`
from `0`-based index `r` onward, indexed by `{i : Fin n // r ≤ (i : ℕ)}`. -/
def remSubmatrix {n : ℕ} (r : ℕ) (V : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) {i : Fin n // r ≤ (i : ℕ)} ℝ := V.submatrix id Subtype.val

/-- Explicit definition of `remSubmatrix`. -/
theorem remSubmatrix_def {n : ℕ} (r : ℕ) (V : Matrix (Fin n) (Fin n) ℝ) :
    remSubmatrix r V = V.submatrix id Subtype.val := by rfl

/-- Entrywise evaluation of `remSubmatrix`. -/
@[simp, grind =]
theorem remSubmatrix_apply {n : ℕ} (r : ℕ) (V : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) (j : {k : Fin n // r ≤ (k : ℕ)}) :
    remSubmatrix r V i j = V i j.1 := by rfl

/-- Leading diagonal vector `Λ_r` on `{i : Fin n // (i : ℕ) < r}` extracted from `lam`. -/
def truncBlockDiag {n : ℕ} (r : ℕ) (lam : Fin n → ℝ)
    (i : {k : Fin n // (k : ℕ) < r}) : ℝ := lam i.1

/-- Entrywise evaluation of `truncBlockDiag`. -/
@[simp, grind =]
theorem truncBlockDiag_apply {n : ℕ} (r : ℕ) (lam : Fin n → ℝ)
    (i : {k : Fin n // (k : ℕ) < r}) :
    truncBlockDiag r lam i = lam i.1 := by rfl

/-- Remainder diagonal vector `Λ_{r+}` on `{i : Fin n // r ≤ (i : ℕ)}` extracted from `lam`. -/
def remBlockDiag {n : ℕ} (r : ℕ) (lam : Fin n → ℝ)
    (i : {k : Fin n // r ≤ (k : ℕ)}) : ℝ := lam i.1

/-- Entrywise evaluation of `remBlockDiag`. -/
@[simp, grind =]
theorem remBlockDiag_apply {n : ℕ} (r : ℕ) (lam : Fin n → ℝ)
    (i : {k : Fin n // r ≤ (k : ℕ)}) :
    remBlockDiag r lam i = lam i.1 := by rfl

/-- Zero-padded `n`-vector retaining the first `r` entries of `lam` and setting indices `≥ r` to
zero. -/
def truncDiag {n : ℕ} (r : ℕ) (lam : Fin n → ℝ) (i : Fin n) : ℝ :=
  if (i : ℕ) < r then lam i else 0

/-- Explicit definition of `truncDiag`. -/
theorem truncDiag_def {n : ℕ} (r : ℕ) (lam : Fin n → ℝ) :
    truncDiag r lam = fun i : Fin n ↦ if (i : ℕ) < r then lam i else 0 := by rfl

/-- Entrywise evaluation of `truncDiag`. -/
@[simp, grind =]
theorem truncDiag_apply {n : ℕ} (r : ℕ) (lam : Fin n → ℝ) (i : Fin n) :
    truncDiag r lam i = if (i : ℕ) < r then lam i else 0 := by rfl

/-- Zero-padded `n`-vector retaining the remainder entries `r ≤ i` of `lam` and setting leading
indices `< r` to zero. -/
def remDiag {n : ℕ} (r : ℕ) (lam : Fin n → ℝ) (i : Fin n) : ℝ :=
  if (i : ℕ) < r then 0 else lam i

/-- Explicit definition of `remDiag`. -/
theorem remDiag_def {n : ℕ} (r : ℕ) (lam : Fin n → ℝ) :
    remDiag r lam = fun i : Fin n ↦ if (i : ℕ) < r then 0 else lam i := by rfl

/-- Entrywise evaluation of `remDiag`. -/
@[simp, grind =]
theorem remDiag_apply {n : ℕ} (r : ℕ) (lam : Fin n → ℝ) (i : Fin n) :
    remDiag r lam i = if (i : ℕ) < r then 0 else lam i := by rfl

/-- Pointwise decomposition `truncDiag r lam + remDiag r lam = lam`. -/
@[simp, grind =]
theorem truncDiag_add_remDiag {n : ℕ} (r : ℕ) (lam : Fin n → ℝ) :
    truncDiag r lam + remDiag r lam = lam := by
  ext i
  simp only [Pi.add_apply, truncDiag_apply, remDiag_apply]
  split_ifs <;> simp

/-- Pointwise orthogonality `truncDiag r lam * remDiag r lam = 0`. -/
@[simp, grind =]
theorem truncDiag_mul_remDiag {n : ℕ} (r : ℕ) (lam : Fin n → ℝ) :
    truncDiag r lam * remDiag r lam = 0 := by
  ext i
  simp only [Pi.mul_apply, Pi.zero_apply, truncDiag_apply, remDiag_apply]
  split_ifs <;> simp

/-- Orthonormality of the columns of `truncSubmatrix r V` when `Vᵀ * V = 1`. -/
theorem transpose_truncSubmatrix_mul_self {n : ℕ} (r : ℕ) {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : Vᵀ * V = 1) : (truncSubmatrix r V)ᵀ * truncSubmatrix r V = 1 := by
  ext i j
  simpa [truncSubmatrix, Matrix.mul_apply, Matrix.one_apply, Subtype.ext_iff] using
    congrFun₂ hV i.1 j.1

/-- Orthonormality of the columns of `remSubmatrix r V` when `Vᵀ * V = 1`. -/
theorem transpose_remSubmatrix_mul_self {n : ℕ} (r : ℕ) {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : Vᵀ * V = 1) : (remSubmatrix r V)ᵀ * remSubmatrix r V = 1 := by
  ext i j
  simpa [remSubmatrix, Matrix.mul_apply, Matrix.one_apply, Subtype.ext_iff] using
    congrFun₂ hV i.1 j.1

/-- Mutual orthogonality `(truncSubmatrix r V)ᵀ * remSubmatrix r V = 0` when `Vᵀ * V = 1`. -/
theorem transpose_truncSubmatrix_mul_remSubmatrix {n : ℕ} (r : ℕ) {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : Vᵀ * V = 1) : (truncSubmatrix r V)ᵀ * remSubmatrix r V = 0 := by
  ext i j
  have hne : i.1 ≠ j.1 := fun h ↦ by
    have := congrArg Fin.val h
    omega
  simpa [truncSubmatrix, remSubmatrix, Matrix.mul_apply, Matrix.one_apply, hne] using
    congrFun₂ hV i.1 j.1

/-- Rank-`r` spectral approximation `V_r * Λ_r * V_rᵀ`, defined directly from the rectangular
block submatrix `truncSubmatrix r V` and `truncBlockDiag r lam`. -/
def truncSpectralApprox {n : ℕ} (r : ℕ) (V : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  truncSubmatrix r V * Matrix.diagonal (truncBlockDiag r lam) * (truncSubmatrix r V)ᵀ

/-- Explicit definition of `truncSpectralApprox`. -/
theorem truncSpectralApprox_def {n : ℕ} (r : ℕ) (V : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) :
    truncSpectralApprox r V lam =
      truncSubmatrix r V * Matrix.diagonal (truncBlockDiag r lam) * (truncSubmatrix r V)ᵀ := by
  rfl

/-- Remainder spectral term `V_{r+} * Λ_{r+} * V_{r+}ᵀ`, defined directly from the rectangular
block submatrix `remSubmatrix r V` and `remBlockDiag r lam`. -/
def remSpectralApprox {n : ℕ} (r : ℕ) (V : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  remSubmatrix r V * Matrix.diagonal (remBlockDiag r lam) * (remSubmatrix r V)ᵀ

/-- Explicit definition of `remSpectralApprox`. -/
theorem remSpectralApprox_def {n : ℕ} (r : ℕ) (V : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) :
    remSpectralApprox r V lam =
      remSubmatrix r V * Matrix.diagonal (remBlockDiag r lam) * (remSubmatrix r V)ᵀ := by
  rfl

/-- Equivalence between the rectangular block form `V_r * Λ_r * V_rᵀ` and the `n × n` zero-padded
diagonal form `V * diag(truncDiag r lam) * Vᵀ`. -/
theorem truncSpectralApprox_eq_diagonal {n : ℕ} (r : ℕ) (V : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) :
    truncSpectralApprox r V lam = V * Matrix.diagonal (truncDiag r lam) * Vᵀ := by
  rw [truncSpectralApprox_def]
  ext i j
  have hL : (truncSubmatrix r V * Matrix.diagonal (truncBlockDiag r lam) *
      (truncSubmatrix r V)ᵀ) i j =
      ∑ k : {m : Fin n // (m : ℕ) < r}, V i k.1 * lam k.1 * V j k.1 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal, truncSubmatrix_apply, truncBlockDiag_apply, Matrix.transpose_apply,
      truncSubmatrix_apply]
  have hR : (V * Matrix.diagonal (truncDiag r lam) * Vᵀ) i j =
      ∑ k : Fin n, V i k * truncDiag r lam k * V j k := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  rw [hL, hR, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ (k : ℕ) < r)]
  have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬(k : ℕ) < r),
      V i k * truncDiag r lam k * V j k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp [truncDiag_apply, hk]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun k _ ↦ (k.1 : Fin n)) (fun k _ ↦ by simp [k.2])
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
    (fun k _ ↦ by simp [truncDiag_apply, k.2])

/-- Equivalence between the rectangular remainder `V_{r+} * Λ_{r+} * V_{r+}ᵀ` and the `n × n`
zero-padded diagonal form `V * diag(remDiag r lam) * Vᵀ`. -/
theorem remSpectralApprox_eq_diagonal {n : ℕ} (r : ℕ) (V : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) :
    remSpectralApprox r V lam = V * Matrix.diagonal (remDiag r lam) * Vᵀ := by
  rw [remSpectralApprox_def]
  ext i j
  have hL : (remSubmatrix r V * Matrix.diagonal (remBlockDiag r lam) *
      (remSubmatrix r V)ᵀ) i j =
      ∑ k : {m : Fin n // r ≤ (m : ℕ)}, V i k.1 * lam k.1 * V j k.1 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal, remSubmatrix_apply, remBlockDiag_apply, Matrix.transpose_apply,
      remSubmatrix_apply]
  have hR : (V * Matrix.diagonal (remDiag r lam) * Vᵀ) i j =
      ∑ k : Fin n, V i k * remDiag r lam k * V j k := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  rw [hL, hR, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ r ≤ (k : ℕ))]
  have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬r ≤ (k : ℕ)),
      V i k * remDiag r lam k * V j k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk
      simp [remDiag_apply, hk]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun k _ ↦ (k.1 : Fin n)) (fun k _ ↦ by simp [k.2])
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
    (fun k _ ↦ by simp [remDiag_apply, not_lt.mpr k.2])

/-- Exact spectral split `V * diag(lam) * Vᵀ = V_r * Λ_r * V_rᵀ + V_{r+} * Λ_{r+} * V_{r+}ᵀ`. -/
theorem truncSpectralApprox_add_remSpectralApprox {n : ℕ} (r : ℕ) (V : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) :
    truncSpectralApprox r V lam + remSpectralApprox r V lam = V * Matrix.diagonal lam * Vᵀ := by
  rw [truncSpectralApprox_eq_diagonal, remSpectralApprox_eq_diagonal,
    ← Matrix.add_mul, ← Matrix.mul_add]
  have hdiag : Matrix.diagonal (truncDiag r lam) + Matrix.diagonal (remDiag r lam) =
      Matrix.diagonal lam := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hpt := congrFun (truncDiag_add_remDiag r lam) i
      simpa [Matrix.diagonal] using hpt
    · simp [Matrix.diagonal, hij]
  rw [hdiag]

/-- Exact decomposition `H = V_r * Λ_r * V_rᵀ + V_{r+} * Λ_{r+} * V_{r+}ᵀ` for any descending
orthonormal eigendecomposition of `H`. -/
theorem IsDescendingEigenbasis.eq_trunc_add_rem {n : ℕ} {H V : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (h : IsDescendingEigenbasis H V lam) (r : ℕ) :
    H = truncSpectralApprox r V lam + remSpectralApprox r V lam := by
  rw [truncSpectralApprox_add_remSpectralApprox, ← h.2.2]

/-- Symmetry (`IsHermitian`) of `truncSpectralApprox r V lam`. -/
theorem isHermitian_truncSpectralApprox {n : ℕ} (r : ℕ) (V : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) : (truncSpectralApprox r V lam).IsHermitian := by
  rw [truncSpectralApprox_eq_diagonal, Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  simp [Matrix.mul_assoc]

/-- Symmetry (`IsHermitian`) of `remSpectralApprox r V lam`. -/
theorem isHermitian_remSpectralApprox {n : ℕ} (r : ℕ) (V : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) : (remSpectralApprox r V lam).IsHermitian := by
  rw [remSpectralApprox_eq_diagonal, Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  simp [Matrix.mul_assoc]

/-- Positive semidefiniteness of `truncSpectralApprox r V lam` when `0 ≤ lam`. -/
theorem posSemidef_truncSpectralApprox {n : ℕ} (r : ℕ) (V : Matrix (Fin n) (Fin n) ℝ)
    {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    (truncSpectralApprox r V lam).PosSemidef := by
  rw [truncSpectralApprox_eq_diagonal]
  have hdiag : (Matrix.diagonal (truncDiag r lam)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by
      simp only [truncDiag_apply]
      split_ifs
      · exact hlam i
      · exact le_rfl
  simpa [conjTranspose_eq_transpose_of_trivial] using hdiag.mul_mul_conjTranspose_same V

/-- Positive semidefiniteness of `remSpectralApprox r V lam` when `0 ≤ lam`. -/
theorem posSemidef_remSpectralApprox {n : ℕ} (r : ℕ) (V : Matrix (Fin n) (Fin n) ℝ)
    {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    (remSpectralApprox r V lam).PosSemidef := by
  rw [remSpectralApprox_eq_diagonal]
  have hdiag : (Matrix.diagonal (remDiag r lam)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by
      simp only [remDiag_apply]
      split_ifs
      · exact le_rfl
      · exact hlam i
  simpa [conjTranspose_eq_transpose_of_trivial] using hdiag.mul_mul_conjTranspose_same V

/-- Rank bound `(truncSpectralApprox r V lam).rank ≤ r`. -/
theorem rank_truncSpectralApprox_le {n : ℕ} (r : ℕ) (V : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) : (truncSpectralApprox r V lam).rank ≤ r := by
  rw [truncSpectralApprox_def]
  let f : {i : Fin n // (i : ℕ) < r} → Fin r := fun i ↦ ⟨(i.1 : ℕ), i.2⟩
  have hf : Function.Injective f := fun _ _ h ↦
    Subtype.ext (Fin.ext (congrArg (fun x : Fin r ↦ x.val) h))
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width _).trans (by simpa using Fintype.card_le_of_injective f hf)))

/-- Vanishing of the remainder `remSpectralApprox r V lam = 0` when all eigenvalues at indices
`r ≤ i` vanish. -/
theorem remSpectralApprox_eq_zero_of_tail_eq_zero {n : ℕ} (r : ℕ) (V : Matrix (Fin n) (Fin n) ℝ)
    {lam : Fin n → ℝ} (htail : ∀ i : Fin n, r ≤ (i : ℕ) → lam i = 0) :
    remSpectralApprox r V lam = 0 := by
  rw [remSpectralApprox_eq_diagonal]
  have hrem : remDiag r lam = 0 := by
    ext i
    simp only [remDiag_apply, Pi.zero_apply]
    split_ifs with hi
    · rfl
    · exact htail i (not_lt.mp hi)
  simp [hrem]

/-- Vanishing of `remSpectralApprox r V lam = 0` whenever `n ≤ r`. -/
@[simp]
theorem remSpectralApprox_eq_zero_of_le {n : ℕ} {r : ℕ} (hr : n ≤ r)
    (V : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) :
    remSpectralApprox r V lam = 0 :=
  remSpectralApprox_eq_zero_of_tail_eq_zero r V fun i hi ↦
    absurd (lt_of_lt_of_le i.2 hr) (not_lt.mpr hi)

/-- Exactness `truncSpectralApprox r V lam = V * diag(lam) * Vᵀ` when all tail entries `r ≤ i`
vanish. -/
theorem truncSpectralApprox_eq_full_of_tail_eq_zero {n : ℕ} (r : ℕ) (V : Matrix (Fin n) (Fin n) ℝ)
    {lam : Fin n → ℝ} (htail : ∀ i : Fin n, r ≤ (i : ℕ) → lam i = 0) :
    truncSpectralApprox r V lam = V * Matrix.diagonal lam * Vᵀ := by
  rw [← truncSpectralApprox_add_remSpectralApprox r V lam,
    remSpectralApprox_eq_zero_of_tail_eq_zero r V htail, add_zero]

/-! ### Reusable Spectral Comparison Inequalities (Cyclic Gram, Loewner, Weyl, Contraction) -/

/-- Cyclic Gram eigenvalue equality: for any square real matrix `X`, `Xᵀ * X` and `X * Xᵀ` have
identical descending eigenvalue vectors `sortedEigenvalues`. -/
theorem sortedEigenvalues_transpose_mul_self_eq {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) :
    sortedEigenvalues (posSemidef_conjTranspose_mul_self X).isHermitian i =
      sortedEigenvalues (posSemidef_self_mul_conjTranspose X).isHermitian i := by
  have hchar : (Xᴴ * X).charpoly = (X * Xᴴ).charpoly := Matrix.charpoly_mul_comm Xᴴ X
  have heig : (posSemidef_conjTranspose_mul_self X).isHermitian.eigenvalues₀ =
      (posSemidef_self_mul_conjTranspose X).isHermitian.eigenvalues₀ := by
    rw [← List.ofFn_inj,
      ← (posSemidef_conjTranspose_mul_self X).isHermitian.sort_roots_charpoly_eq_eigenvalues₀,
      ← (posSemidef_self_mul_conjTranspose X).isHermitian.sort_roots_charpoly_eq_eigenvalues₀,
      hchar]
  rw [sortedEigenvalues_def, sortedEigenvalues_def]
  exact congrFun heig _

/-- Convenience form of cyclic Gram eigenvalue equality written with explicit transpose `Xᵀ`. -/
theorem sortedEigenvalues_transpose_mul_self_eq' {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    {h₁ : (Xᵀ * X).IsHermitian} {h₂ : (X * Xᵀ).IsHermitian} (i : Fin n) :
    sortedEigenvalues h₁ i = sortedEigenvalues h₂ i := by
  have h1 : Xᵀ * X = Xᴴ * X := by rw [conjTranspose_eq_transpose_of_trivial]
  have h2 : X * Xᵀ = X * Xᴴ := by rw [conjTranspose_eq_transpose_of_trivial]
  rw [sortedEigenvalues_proof_irrel h₁ (posSemidef_conjTranspose_mul_self X).isHermitian h1 i,
    sortedEigenvalues_proof_irrel h₂ (posSemidef_self_mul_conjTranspose X).isHermitian h2 i]
  exact sortedEigenvalues_transpose_mul_self_eq X i

/-- Loewner monotonicity of sorted eigenvalues: if `A ≤ B` (`(B - A).PosSemidef`) for symmetric
matrices `A, B`, then `sortedEigenvalues hA i ≤ sortedEigenvalues hB i` for every `i`. -/
theorem sortedEigenvalues_mono {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B) (i : Fin n) :
    sortedEigenvalues hA i ≤ sortedEigenvalues hB i := by
  rw [sortedEigenvalues_def, sortedEigenvalues_def]
  simp only [Matrix.IsHermitian.eigenvalues₀]
  refine LinearMap.IsSymmetric.eigenvalue_mono
    (isSymmetric_toEuclideanLin_iff.mpr hA) (isSymmetric_toEuclideanLin_iff.mpr hB)
    finrank_euclideanSpace (fun x ↦ ?_) _
  have hq' : 0 ≤ x.ofLp ⬝ᵥ ((B - A) *ᵥ x.ofLp) := by
    simpa using (Matrix.le_iff.mp hAB).re_dotProduct_nonneg x.ofLp
  have hinner : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      RCLike.re (inner ℝ (M.toEuclideanLin x) x) = x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := fun M ↦ by
    rw [real_inner_comm]
    simp [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, dotProduct_comm]
  rw [hinner A, hinner B]
  rw [Matrix.sub_mulVec, dotProduct_sub] at hq'
  linarith

/-- Weyl additive sandwich for a positive-semidefinite perturbation `D` of a symmetric matrix `C`:
every sorted eigenvalue of `C + D` lies between that of `C` and that of `C` plus the largest
eigenvalue of `D`. -/
theorem sortedEigenvalues_add_posSemidef_sandwich {n : ℕ} {C D : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.IsHermitian) (hD : D.PosSemidef) (i : Fin n) :
    sortedEigenvalues hC i ≤ sortedEigenvalues (hC.add hD.isHermitian) i ∧
      sortedEigenvalues (hC.add hD.isHermitian) i ≤
        sortedEigenvalues hC i +
          (if hn : 0 < n then sortedEigenvalues hD.isHermitian ⟨0, hn⟩ else 0) := by
  have hn : 0 < n := i.pos
  refine ⟨sortedEigenvalues_mono hC (hC.add hD.isHermitian)
    (by rw [Matrix.le_iff, add_sub_cancel_left]; exact hD) i, ?_⟩
  split_ifs
  rw [sortedEigenvalues_def, sortedEigenvalues_def, sortedEigenvalues_def]
  let i' : Fin (Fintype.card (Fin n)) := Fin.cast (Fintype.card_fin n).symm i
  let z' : Fin (Fintype.card (Fin n)) := ⟨0, by simpa using hn⟩
  exact hC.eigenvalues₀_add_le hD.isHermitian (i := i') (j := z') (k := i') (by simp [z'])

/-- Congruence contraction bound on sorted eigenvalues: if `Bᵀ * B ≤ 1` in the Loewner order and
`S` is symmetric positive semidefinite, then
`sortedEigenvalues hBSB i ≤ sortedEigenvalues hS.isHermitian i` for all `i`. -/
theorem sortedEigenvalues_conj_le_of_transpose_mul_self_le_one {n : ℕ}
    {B S : Matrix (Fin n) (Fin n) ℝ} (hB : Bᵀ * B ≤ 1) (hS : S.PosSemidef)
    (hBSB : (B * S * Bᵀ).IsHermitian) (i : Fin n) :
    sortedEigenvalues hBSB i ≤ sortedEigenvalues hS.isHermitian i := by
  let Ssqrt := CFC.sqrt S
  have hSsqrt_psd : Ssqrt.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)
  have hSsqrt_tr : Ssqrtᵀ = Ssqrt := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hSsqrt_psd.isHermitian.eq
  have hSsqrt_sq : Ssqrt * Ssqrt = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  let X := Ssqrt * Bᵀ
  have hXtX : Xᵀ * X = B * S * Bᵀ := by
    dsimp only [X]
    rw [transpose_mul, transpose_transpose, hSsqrt_tr,
      Matrix.mul_assoc B Ssqrt (Ssqrt * Bᵀ), ← Matrix.mul_assoc Ssqrt Ssqrt Bᵀ, hSsqrt_sq,
      ← Matrix.mul_assoc]
  have hXXt : X * Xᵀ = Ssqrt * (Bᵀ * B) * Ssqrt := by
    dsimp only [X]
    rw [transpose_mul, transpose_transpose, hSsqrt_tr]
    simp only [Matrix.mul_assoc]
  have hXXt_herm : (X * Xᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul,
      transpose_transpose]
  have hXtX_herm : (Xᵀ * X).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul,
      transpose_transpose]
  have hle : X * Xᵀ ≤ S := by
    rw [Matrix.le_iff, hXXt]
    have hdiff : S - Ssqrt * (Bᵀ * B) * Ssqrt = Ssqrt * (1 - Bᵀ * B) * Ssqrtᵀ := by
      rw [hSsqrt_tr, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hSsqrt_sq]
    rw [hdiff, ← conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.le_iff.mp hB).mul_mul_conjTranspose_same Ssqrt
  calc
    sortedEigenvalues hBSB i = sortedEigenvalues hXtX_herm i :=
      sortedEigenvalues_proof_irrel hBSB hXtX_herm hXtX.symm i
    _ = sortedEigenvalues hXXt_herm i := sortedEigenvalues_transpose_mul_self_eq' X i
    _ ≤ sortedEigenvalues hS.isHermitian i := sortedEigenvalues_mono hXXt_herm hS.isHermitian hle i

/-! ### Section 3.3: Prior-Preconditioned Precision Update (PP) -/

/-- Factored prior precision matrix `Q_pr = δ^2 • (R^♯ * R) = δ^2 • ((M⁻¹ * Rᵀ) * R)`. -/
noncomputable def ppPriorPrecision {n : ℕ} (M R : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (δ ^ 2) • ((M⁻¹ * Rᵀ) * R)

/-- Explicit definition of `ppPriorPrecision`. -/
theorem ppPriorPrecision_def {n : ℕ} (M R : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) :
    ppPriorPrecision M R δ = (δ ^ 2) • ((M⁻¹ * Rᵀ) * R) := by rfl

/-- Exact agreement between `ppPriorPrecision M R δ` and `factoredPriorPrecision M δ R`. -/
theorem ppPriorPrecision_eq_factoredPriorPrecision {n : ℕ}
    (M R : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) :
    ppPriorPrecision M R δ = factoredPriorPrecision M δ R := by
  rw [ppPriorPrecision_def, factoredPriorPrecision_def, sharpAdjoint_def]

/-- Exact posterior precision matrix
`Q_post = δ^2 • ((M⁻¹ * Rᵀ) * R) + (1 / σ^2) • (M⁻¹ * Aᵀ * P * A)`. -/
noncomputable def ppExactPrecision {n q : ℕ} (M R : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin q) (Fin n) ℝ) (P : Matrix (Fin q) (Fin q) ℝ) (δ σ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ppPriorPrecision M R δ + (1 / σ ^ 2) • (M⁻¹ * Aᵀ * P * A)

/-- Explicit definition of `ppExactPrecision`. -/
theorem ppExactPrecision_def {n q : ℕ} (M R : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin q) (Fin n) ℝ) (P : Matrix (Fin q) (Fin q) ℝ) (δ σ : ℝ) :
    ppExactPrecision M R A P δ σ =
      ppPriorPrecision M R δ + (1 / σ ^ 2) • (M⁻¹ * Aᵀ * P * A) := by rfl

/-- The prior-preconditioned precision update `(R^♯)⁻¹ * A^♯ * P * A * R⁻¹`, written directly in
terms of the mass matrix `M`, prior factor `R`, forward map `A`, and noise precision core `P`. -/
noncomputable def ppUpdateMatrix {n q : ℕ} (M R : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin q) (Fin n) ℝ) (P : Matrix (Fin q) (Fin q) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (M⁻¹ * Rᵀ)⁻¹ * (M⁻¹ * Aᵀ * P * A) * R⁻¹

/-- Explicit definition of `ppUpdateMatrix`. -/
theorem ppUpdateMatrix_def {n q : ℕ} (M R : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin q) (Fin n) ℝ) (P : Matrix (Fin q) (Fin q) ℝ) :
    ppUpdateMatrix M R A P = (M⁻¹ * Rᵀ)⁻¹ * (M⁻¹ * Aᵀ * P * A) * R⁻¹ := by rfl

private theorem inv_inv_mul_transpose {n : ℕ} {M R : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (hR : IsUnit R.det) : (M⁻¹ * Rᵀ)⁻¹ = (R⁻¹)ᵀ * M := by
  refine Matrix.inv_eq_left_inv ?_
  calc
    ((R⁻¹)ᵀ * M) * (M⁻¹ * Rᵀ) = (R⁻¹)ᵀ * (M * M⁻¹) * Rᵀ := by simp [Matrix.mul_assoc]
    _ = 1 := by
        rw [Matrix.mul_nonsing_inv M hM, Matrix.mul_one, ← Matrix.transpose_mul,
          Matrix.mul_nonsing_inv R hR, Matrix.transpose_one]

private theorem isUnit_det_inv_mul_transpose {n : ℕ} {M R : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (hR : IsUnit R.det) : IsUnit (M⁻¹ * Rᵀ).det := by
  rw [Matrix.det_mul, Matrix.det_transpose]; exact (M.isUnit_nonsing_inv_det hM).mul hR

/-- Mass-matrix cancellation: when `M` and `R` are nonsingular, the prior-preconditioned update
simplifies to the symmetric congruence `(A * R⁻¹)ᵀ * P * (A * R⁻¹)`, completely eliminating `M`. -/
theorem ppUpdateMatrix_eq_congruence {n q : ℕ} {M R : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (hR : IsUnit R.det)
    (A : Matrix (Fin q) (Fin n) ℝ) (P : Matrix (Fin q) (Fin q) ℝ) :
    ppUpdateMatrix M R A P = (A * R⁻¹)ᵀ * P * (A * R⁻¹) := by
  rw [ppUpdateMatrix_def, inv_inv_mul_transpose hM hR, Matrix.transpose_mul]
  calc
    ((R⁻¹)ᵀ * M) * (M⁻¹ * Aᵀ * P * A) * R⁻¹
      = (R⁻¹)ᵀ * (M * M⁻¹) * Aᵀ * P * A * R⁻¹ := by simp [Matrix.mul_assoc]
    _ = (R⁻¹)ᵀ * Aᵀ * P * (A * R⁻¹) := by rw [Matrix.mul_nonsing_inv M hM]; simp [Matrix.mul_assoc]

/-- Symmetry (`IsHermitian`) of `ppUpdateMatrix M R A P` whenever `M, R` are nonsingular and `P`
is symmetric. -/
theorem isHermitian_ppUpdateMatrix {n q : ℕ} {M R : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (hR : IsUnit R.det)
    (A : Matrix (Fin q) (Fin n) ℝ) {P : Matrix (Fin q) (Fin q) ℝ} (hP : P.IsHermitian) :
    (ppUpdateMatrix M R A P).IsHermitian := by
  rw [ppUpdateMatrix_eq_congruence hM hR A P, ← conjTranspose_eq_transpose_of_trivial]
  exact isHermitian_conjTranspose_mul_mul (A * R⁻¹) hP

/-- Positive semidefiniteness of `ppUpdateMatrix M R A P` whenever `M, R` are nonsingular and `P`
is positive semidefinite. -/
theorem posSemidef_ppUpdateMatrix {n q : ℕ} {M R : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (hR : IsUnit R.det)
    (A : Matrix (Fin q) (Fin n) ℝ) {P : Matrix (Fin q) (Fin q) ℝ} (hP : P.PosSemidef) :
    (ppUpdateMatrix M R A P).PosSemidef := by
  rw [ppUpdateMatrix_eq_congruence hM hR A P, ← conjTranspose_eq_transpose_of_trivial]
  exact hP.conjTranspose_mul_mul_same (A * R⁻¹)

/-- Observation-dimension rank bound: the rank of `ppUpdateMatrix M R A P` is at most the number
of observations `q`. -/
theorem rank_ppUpdateMatrix_le {n q : ℕ} {M R : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (hR : IsUnit R.det)
    (A : Matrix (Fin q) (Fin n) ℝ) (P : Matrix (Fin q) (Fin q) ℝ) :
    (ppUpdateMatrix M R A P).rank ≤ q := by
  rw [ppUpdateMatrix_eq_congruence hM hR A P]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans
    ((Matrix.rank_le_card_width P).trans_eq (Fintype.card_fin q)))

/-- Prior-preconditioned factorization of the exact posterior precision matrix:
`Q_post = δ^2 • ((M⁻¹ * Rᵀ) * (1 + (1 / (σ^2 * δ^2)) • ppUpdateMatrix M R A P) * R)`. -/
theorem ppExactPrecision_eq_factorization {n q : ℕ} {M R : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (hR : IsUnit R.det)
    (A : Matrix (Fin q) (Fin n) ℝ) (P : Matrix (Fin q) (Fin q) ℝ)
    {δ σ : ℝ} (hδ : δ ≠ 0) (hσ : σ ≠ 0) :
    ppExactPrecision M R A P δ σ =
      (δ ^ 2) • ((M⁻¹ * Rᵀ) * (1 + (1 / (σ ^ 2 * δ ^ 2)) • ppUpdateMatrix M R A P) * R) := by
  have hRt : IsUnit (M⁻¹ * Rᵀ).det := isUnit_det_inv_mul_transpose hM hR
  rw [ppExactPrecision_def, ppPriorPrecision_def, ppUpdateMatrix_def,
    Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, smul_add]
  congr 1
  have hscalar : δ ^ 2 * (1 / (σ ^ 2 * δ ^ 2)) = 1 / σ ^ 2 := by field_simp [hδ, hσ]
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hscalar]
  congr 1
  calc
    M⁻¹ * Aᵀ * P * A = (M⁻¹ * Rᵀ * (M⁻¹ * Rᵀ)⁻¹) * (M⁻¹ * Aᵀ * P * A) * (R⁻¹ * R) := by
      rw [Matrix.mul_nonsing_inv _ hRt, Matrix.nonsing_inv_mul _ hR, Matrix.one_mul, Matrix.mul_one]
    _ = M⁻¹ * Rᵀ * ((M⁻¹ * Rᵀ)⁻¹ * (M⁻¹ * Aᵀ * P * A) * R⁻¹) * R := by simp [Matrix.mul_assoc]

/-- Rank-`r` prior-preconditioned approximate posterior precision matrix
`Q_{post,r} = δ^2 • ((M⁻¹ * Rᵀ) * (1 + (1 / (σ^2 * δ^2)) • (V_r * Λ_r * V_rᵀ)) * R)`. -/
noncomputable def ppApproxPrecision {n : ℕ} (M R : Matrix (Fin n) (Fin n) ℝ)
    (δ σ : ℝ) (r : ℕ) (V : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (δ ^ 2) • ((M⁻¹ * Rᵀ) * (1 + (1 / (σ ^ 2 * δ ^ 2)) • truncSpectralApprox r V lam) * R)

/-- Explicit definition of `ppApproxPrecision`. -/
theorem ppApproxPrecision_def {n : ℕ} (M R : Matrix (Fin n) (Fin n) ℝ)
    (δ σ : ℝ) (r : ℕ) (V : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) :
    ppApproxPrecision M R δ σ r V lam =
      (δ ^ 2) • ((M⁻¹ * Rᵀ) * (1 + (1 / (σ ^ 2 * δ ^ 2)) • truncSpectralApprox r V lam) * R) := by
  rfl

/-- Diagonal entries `D_{ii} = λ_i / (λ_i + σ^2 * δ^2)` appearing in the Sherman–Morrison–Woodbury
posterior covariance formula. -/
noncomputable def ppWoodburyDiag {n : ℕ} (σ δ : ℝ) (lam : Fin n → ℝ) (i : Fin n) : ℝ :=
  lam i / (lam i + σ ^ 2 * δ ^ 2)

/-- Explicit definition of `ppWoodburyDiag`. -/
theorem ppWoodburyDiag_def {n : ℕ} (σ δ : ℝ) (lam : Fin n → ℝ) :
    ppWoodburyDiag σ δ lam = fun i ↦ lam i / (lam i + σ ^ 2 * δ ^ 2) := by rfl

/-- Entrywise evaluation of `ppWoodburyDiag`. -/
@[simp, grind =]
theorem ppWoodburyDiag_apply {n : ℕ} (σ δ : ℝ) (lam : Fin n → ℝ) (i : Fin n) :
    ppWoodburyDiag σ δ lam i = lam i / (lam i + σ ^ 2 * δ ^ 2) := by rfl

/-- Nonnegativity of `ppWoodburyDiag` when `0 ≤ lam i`. -/
theorem ppWoodburyDiag_nonneg {n : ℕ} (σ δ : ℝ) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (i : Fin n) :
    0 ≤ ppWoodburyDiag σ δ lam i := by
  rw [ppWoodburyDiag_apply]
  exact div_nonneg (hlam i) (add_nonneg (hlam i) (mul_nonneg (sq_nonneg σ) (sq_nonneg δ)))

/-- Antitonicity of `ppWoodburyDiag` when `lam` is antitone, `0 ≤ lam`, and `σ, δ ≠ 0`. -/
theorem ppWoodburyDiag_antitone {n : ℕ} {σ δ : ℝ} (hσ : σ ≠ 0) (hδ : δ ≠ 0)
    {lam : Fin n → ℝ} (hAnti : Antitone lam) (hlam : ∀ i, 0 ≤ lam i) :
    Antitone (ppWoodburyDiag σ δ lam) := by
  intro i j hij
  simp only [ppWoodburyDiag_apply]
  have hc : 0 < σ ^ 2 * δ ^ 2 := mul_pos (sq_pos_of_ne_zero hσ) (sq_pos_of_ne_zero hδ)
  have hli : 0 < lam i + σ ^ 2 * δ ^ 2 := add_pos_of_nonneg_of_pos (hlam i) hc
  have hlj : 0 < lam j + σ ^ 2 * δ ^ 2 := add_pos_of_nonneg_of_pos (hlam j) hc
  rw [div_le_div_iff₀ hlj hli]
  have hle : lam j ≤ lam i := hAnti hij
  nlinarith

/-- Rank-`r` Sherman–Morrison–Woodbury approximate posterior covariance
`(δ^2)⁻¹ • (R⁻¹ * (1 - V_r * D_r * V_rᵀ) * (M⁻¹ * Rᵀ)⁻¹)`. -/
noncomputable def ppApproxCovariance {n : ℕ} (M R : Matrix (Fin n) (Fin n) ℝ)
    (δ σ : ℝ) (r : ℕ) (V : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (δ ^ 2)⁻¹ • (R⁻¹ * (1 - truncSpectralApprox r V (ppWoodburyDiag σ δ lam)) * (M⁻¹ * Rᵀ)⁻¹)

/-- Explicit definition of `ppApproxCovariance`. -/
theorem ppApproxCovariance_def {n : ℕ} (M R : Matrix (Fin n) (Fin n) ℝ)
    (δ σ : ℝ) (r : ℕ) (V : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) :
    ppApproxCovariance M R δ σ r V lam =
      (δ ^ 2)⁻¹ •
        (R⁻¹ * (1 - truncSpectralApprox r V (ppWoodburyDiag σ δ lam)) * (M⁻¹ * Rᵀ)⁻¹) := by
  rfl

private theorem one_add_smul_spectral_eq {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hVtV : Vᵀ * V = 1) (μ : Fin n → ℝ) (c : ℝ) :
    1 + c • (V * Matrix.diagonal μ * Vᵀ) =
      V * Matrix.diagonal (fun i ↦ 1 + c * μ i) * Vᵀ := by
  have hVVt : V * Vᵀ = 1 := mul_transpose_self_of_transpose_mul_self hVtV
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = V * Matrix.diagonal (fun _ ↦ (1 : ℝ)) * Vᵀ := by
    rw [Matrix.diagonal_one, Matrix.mul_one, hVVt]
  have hsmul : c • (V * Matrix.diagonal μ * Vᵀ) =
      V * Matrix.diagonal (fun i ↦ c * μ i) * Vᵀ := by
    calc
      c • (V * Matrix.diagonal μ * Vᵀ)
        = (c • (V * Matrix.diagonal μ)) * Vᵀ := (Matrix.smul_mul c _ _).symm
      _ = (V * (c • Matrix.diagonal μ)) * Vᵀ := by rw [Matrix.mul_smul]
      _ = V * Matrix.diagonal (fun i ↦ c * μ i) * Vᵀ := by
          congr 2; ext i j; simp [Matrix.diagonal]
  conv_lhs => rw [h1, hsmul]
  rw [← Matrix.add_mul, ← Matrix.mul_add]
  congr 2
  ext i j
  by_cases hij : i = j <;> simp [Matrix.diagonal, hij]

private theorem woodbury_core_mul {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ} (hVtV : Vᵀ * V = 1)
    {μ : Fin n → ℝ} (hμ : ∀ i, 0 ≤ μ i) {σ δ : ℝ} (hσ : σ ≠ 0) (hδ : δ ≠ 0) :
    (1 + (1 / (σ ^ 2 * δ ^ 2)) • (V * Matrix.diagonal μ * Vᵀ)) *
      (1 - V * Matrix.diagonal (ppWoodburyDiag σ δ μ) * Vᵀ) = 1 := by
  have hVVt : V * Vᵀ = 1 := mul_transpose_self_of_transpose_mul_self hVtV
  have hc : 0 < σ ^ 2 * δ ^ 2 := mul_pos (sq_pos_of_ne_zero hσ) (sq_pos_of_ne_zero hδ)
  have hL := one_add_smul_spectral_eq hVtV μ (1 / (σ ^ 2 * δ ^ 2))
  have hR_mat : 1 - V * Matrix.diagonal (ppWoodburyDiag σ δ μ) * Vᵀ =
      V * Matrix.diagonal (fun i ↦ 1 - ppWoodburyDiag σ δ μ i) * Vᵀ := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ (V * Matrix.diagonal (ppWoodburyDiag σ δ μ) * Vᵀ),
      one_add_smul_spectral_eq hVtV (ppWoodburyDiag σ δ μ) (-1)]
    congr 2
    ext i j
    simp [Matrix.diagonal, sub_eq_add_neg]
  rw [hL, hR_mat]
  have hdiag_eq : (fun i : Fin n ↦
      (1 + 1 / (σ ^ 2 * δ ^ 2) * μ i) * (1 - ppWoodburyDiag σ δ μ i)) = fun _ ↦ (1 : ℝ) := by
    ext i
    rw [ppWoodburyDiag_apply]
    have hden : μ i + σ ^ 2 * δ ^ 2 ≠ 0 := (add_pos_of_nonneg_of_pos (hμ i) hc).ne'
    have hc' : σ ^ 2 * δ ^ 2 ≠ 0 := hc.ne'
    field_simp [hden, hc']
    ring
  calc
    (V * Matrix.diagonal (fun i ↦ 1 + 1 / (σ ^ 2 * δ ^ 2) * μ i) * Vᵀ) *
        (V * Matrix.diagonal (fun i ↦ 1 - ppWoodburyDiag σ δ μ i) * Vᵀ)
      = V * (Matrix.diagonal (fun i ↦ 1 + 1 / (σ ^ 2 * δ ^ 2) * μ i) * (Vᵀ * V) *
          Matrix.diagonal (fun i ↦ 1 - ppWoodburyDiag σ δ μ i)) * Vᵀ := by simp [Matrix.mul_assoc]
    _ = V * Matrix.diagonal (fun i ↦
          (1 + 1 / (σ ^ 2 * δ ^ 2) * μ i) * (1 - ppWoodburyDiag σ δ μ i)) * Vᵀ := by
        rw [hVtV, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    _ = V * Matrix.diagonal (fun _ ↦ (1 : ℝ)) * Vᵀ := by rw [hdiag_eq]
    _ = 1 := by rw [Matrix.diagonal_one, Matrix.mul_one, hVVt]

private theorem truncDiag_ppWoodburyDiag {n : ℕ} (r : ℕ) (σ δ : ℝ) (lam : Fin n → ℝ) :
    truncDiag r (ppWoodburyDiag σ δ lam) = ppWoodburyDiag σ δ (truncDiag r lam) := by
  ext i
  simp only [truncDiag_apply, ppWoodburyDiag_apply]
  split_ifs <;> simp

/-- Exact Sherman–Morrison–Woodbury inverse identity for the rank-`r` approximate precision:
`(ppApproxPrecision M R δ σ r V lam)⁻¹ = ppApproxCovariance M R δ σ r V lam`. -/
theorem ppApproxPrecision_inv {n : ℕ} {M R : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (hR : IsUnit R.det) {δ σ : ℝ} (hδ : δ ≠ 0) (hσ : σ ≠ 0)
    (r : ℕ) {V : Matrix (Fin n) (Fin n) ℝ} (hVtV : Vᵀ * V = 1)
    {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    (ppApproxPrecision M R δ σ r V lam)⁻¹ = ppApproxCovariance M R δ σ r V lam := by
  have hRt : IsUnit (M⁻¹ * Rᵀ).det := isUnit_det_inv_mul_transpose hM hR
  refine Matrix.inv_eq_right_inv ?_
  rw [ppApproxPrecision_def, ppApproxCovariance_def, truncSpectralApprox_eq_diagonal r V lam,
    truncSpectralApprox_eq_diagonal r V (ppWoodburyDiag σ δ lam),
    truncDiag_ppWoodburyDiag r σ δ lam]
  have hlam' : ∀ i, 0 ≤ truncDiag r lam i := fun i ↦ by
    simp only [truncDiag_apply]
    split_ifs
    · exact hlam i
    · exact le_rfl
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hδ), one_smul]
  have hmid : ((1 + (1 / (σ ^ 2 * δ ^ 2)) • (V * Matrix.diagonal (truncDiag r lam) * Vᵀ)) * R) *
      (R⁻¹ * (1 - V * Matrix.diagonal (ppWoodburyDiag σ δ (truncDiag r lam)) * Vᵀ)) = 1 := by
    calc
      ((1 + (1 / (σ ^ 2 * δ ^ 2)) • (V * Matrix.diagonal (truncDiag r lam) * Vᵀ)) * R) *
          (R⁻¹ * (1 - V * Matrix.diagonal (ppWoodburyDiag σ δ (truncDiag r lam)) * Vᵀ))
        = (1 + (1 / (σ ^ 2 * δ ^ 2)) • (V * Matrix.diagonal (truncDiag r lam) * Vᵀ)) * (R * R⁻¹) *
            (1 - V * Matrix.diagonal (ppWoodburyDiag σ δ (truncDiag r lam)) * Vᵀ) := by
          simp [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv R hR, Matrix.mul_one, woodbury_core_mul hVtV hlam' hσ hδ]
  calc
    (M⁻¹ * Rᵀ * (1 + (1 / (σ ^ 2 * δ ^ 2)) • (V * Matrix.diagonal (truncDiag r lam) * Vᵀ)) * R) *
        (R⁻¹ * (1 - V * Matrix.diagonal (ppWoodburyDiag σ δ (truncDiag r lam)) * Vᵀ) *
          (M⁻¹ * Rᵀ)⁻¹)
      = M⁻¹ * Rᵀ * (((1 + (1 / (σ ^ 2 * δ ^ 2)) • (V * Matrix.diagonal (truncDiag r lam) * Vᵀ)) *
          R) * (R⁻¹ * (1 - V * Matrix.diagonal (ppWoodburyDiag σ δ (truncDiag r lam)) * Vᵀ))) *
            (M⁻¹ * Rᵀ)⁻¹ := by simp [Matrix.mul_assoc]
    _ = 1 := by rw [hmid, Matrix.mul_one, Matrix.mul_nonsing_inv _ hRt]

/-- Exact full posterior covariance decomposition via Sherman–Morrison–Woodbury:
`(ppExactPrecision M R A P δ σ)⁻¹ =
  (δ^2)⁻¹ • (R⁻¹ * (1 - V_r D_r V_rᵀ - V_{r+} D_{r+} V_{r+}ᵀ) * (M⁻¹ * Rᵀ)⁻¹)`. -/
theorem ppExactPrecision_inv {n q : ℕ} {M R : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (hR : IsUnit R.det)
    {A : Matrix (Fin q) (Fin n) ℝ} {P : Matrix (Fin q) (Fin q) ℝ}
    {δ σ : ℝ} (hδ : δ ≠ 0) (hσ : σ ≠ 0)
    (r : ℕ) {V : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hEig : IsDescendingEigenbasis (ppUpdateMatrix M R A P) V lam) (hlam : ∀ i, 0 ≤ lam i) :
    (ppExactPrecision M R A P δ σ)⁻¹ =
      (δ ^ 2)⁻¹ • (R⁻¹ * (1 - truncSpectralApprox r V (ppWoodburyDiag σ δ lam) -
        remSpectralApprox r V (ppWoodburyDiag σ δ lam)) * (M⁻¹ * Rᵀ)⁻¹) := by
  have hRt : IsUnit (M⁻¹ * Rᵀ).det := isUnit_det_inv_mul_transpose hM hR
  refine Matrix.inv_eq_right_inv ?_
  rw [ppExactPrecision_eq_factorization hM hR A P hδ hσ, hEig.2.2,
    sub_sub, truncSpectralApprox_add_remSpectralApprox r V (ppWoodburyDiag σ δ lam),
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hδ), one_smul]
  calc
    (M⁻¹ * Rᵀ * (1 + (1 / (σ ^ 2 * δ ^ 2)) • (V * Matrix.diagonal lam * Vᵀ)) * R) *
        (R⁻¹ * (1 - V * Matrix.diagonal (ppWoodburyDiag σ δ lam) * Vᵀ) * (M⁻¹ * Rᵀ)⁻¹)
      = M⁻¹ * Rᵀ * ((1 + (1 / (σ ^ 2 * δ ^ 2)) • (V * Matrix.diagonal lam * Vᵀ)) * (R * R⁻¹) *
          (1 - V * Matrix.diagonal (ppWoodburyDiag σ δ lam) * Vᵀ)) * (M⁻¹ * Rᵀ)⁻¹ := by
        simp [Matrix.mul_assoc]
    _ = 1 := by
        rw [Matrix.mul_nonsing_inv R hR, Matrix.mul_one, woodbury_core_mul hEig.1 hlam hσ hδ,
          Matrix.mul_one, Matrix.mul_nonsing_inv _ hRt]

/-- Exact covariance difference identity:
`(ppApproxPrecision ...)⁻¹ - (ppExactPrecision ...)⁻¹ =
  (δ^2)⁻¹ • (R⁻¹ * (V_{r+} * D_{r+} * V_{r+}ᵀ) * (M⁻¹ * Rᵀ)⁻¹)`. -/
theorem ppApproxPrecision_inv_sub_ppExactPrecision_inv {n q : ℕ}
    {M R : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det) (hR : IsUnit R.det)
    {A : Matrix (Fin q) (Fin n) ℝ} {P : Matrix (Fin q) (Fin q) ℝ}
    {δ σ : ℝ} (hδ : δ ≠ 0) (hσ : σ ≠ 0)
    (r : ℕ) {V : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hEig : IsDescendingEigenbasis (ppUpdateMatrix M R A P) V lam) (hlam : ∀ i, 0 ≤ lam i) :
    (ppApproxPrecision M R δ σ r V lam)⁻¹ - (ppExactPrecision M R A P δ σ)⁻¹ =
      (δ ^ 2)⁻¹ • (R⁻¹ * remSpectralApprox r V (ppWoodburyDiag σ δ lam) * (M⁻¹ * Rᵀ)⁻¹) := by
  rw [ppApproxPrecision_inv hM hR hδ hσ r hEig.1 hlam, ppApproxCovariance_def,
    ppExactPrecision_inv hM hR hδ hσ r hEig hlam, ← smul_sub]
  congr 1
  have hsub : (1 - truncSpectralApprox r V (ppWoodburyDiag σ δ lam)) -
      (1 - truncSpectralApprox r V (ppWoodburyDiag σ δ lam) -
        remSpectralApprox r V (ppWoodburyDiag σ δ lam)) =
      remSpectralApprox r V (ppWoodburyDiag σ δ lam) := by abel
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, hsub]

/-- Prior covariance inverse formula
`(ppPriorPrecision M R δ)⁻¹ = (δ^2)⁻¹ • (R⁻¹ * (M⁻¹ * Rᵀ)⁻¹)`. -/
theorem ppPriorPrecision_inv {n : ℕ} {M R : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (hR : IsUnit R.det) {δ : ℝ} (hδ : δ ≠ 0) :
    (ppPriorPrecision M R δ)⁻¹ = (δ ^ 2)⁻¹ • (R⁻¹ * (M⁻¹ * Rᵀ)⁻¹) := by
  have hRt : IsUnit (M⁻¹ * Rᵀ).det := isUnit_det_inv_mul_transpose hM hR
  refine Matrix.inv_eq_right_inv ?_
  rw [ppPriorPrecision_def, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 2 hδ), one_smul]
  calc
    (M⁻¹ * Rᵀ * R) * (R⁻¹ * (M⁻¹ * Rᵀ)⁻¹)
      = M⁻¹ * Rᵀ * (R * R⁻¹) * (M⁻¹ * Rᵀ)⁻¹ := by simp [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_nonsing_inv R hR, Matrix.mul_one, Matrix.mul_nonsing_inv _ hRt]

/-! ### Determinant Ratios and Log-Determinant Error `e_1` -/

private theorem det_prior_scaled_pencil {n : ℕ} {M R : Matrix (Fin n) (Fin n) ℝ}
    {δ : ℝ} {V : Matrix (Fin n) (Fin n) ℝ} (hVtV : Vᵀ * V = 1) (μ : Fin n → ℝ) (c : ℝ) :
    ((δ ^ 2) • ((M⁻¹ * Rᵀ) * (1 + c • (V * Matrix.diagonal μ * Vᵀ)) * R)).det =
      (ppPriorPrecision M R δ).det * ∏ i : Fin n, (1 + c * μ i) := by
  have hVVt : V * Vᵀ = 1 := mul_transpose_self_of_transpose_mul_self hVtV
  have hpencil := one_add_smul_spectral_eq hVtV μ c
  have hdet_pencil : (1 + c • (V * Matrix.diagonal μ * Vᵀ)).det = ∏ i : Fin n, (1 + c * μ i) := by
    rw [hpencil, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
      hVVt, Matrix.det_one, one_mul, Matrix.det_diagonal]
  rw [ppPriorPrecision_def]
  simp only [Matrix.det_smul, Matrix.det_mul, hdet_pencil]
  ring

private theorem det_ppPriorPrecision_ne_zero {n : ℕ} {M R : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (hR : IsUnit R.det) {δ : ℝ} (hδ : δ ≠ 0) :
    (ppPriorPrecision M R δ).det ≠ 0 := by
  have hRt : IsUnit (M⁻¹ * Rᵀ).det := isUnit_det_inv_mul_transpose hM hR
  rw [ppPriorPrecision_def, Matrix.det_smul, Matrix.det_mul]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero 2 hδ)) (mul_ne_zero hRt.ne_zero hR.ne_zero)

/-- Exact determinant-ratio log identity:
`-log (det Q_pr / det Q_post) = ∑ i : Fin n, log (1 + λ_i / (σ^2 * δ^2))`. -/
theorem neg_log_det_ratio_ppExactPrecision {n q : ℕ} {M R : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (hR : IsUnit R.det)
    {A : Matrix (Fin q) (Fin n) ℝ} {P : Matrix (Fin q) (Fin q) ℝ}
    {δ σ : ℝ} (hδ : δ ≠ 0) (hσ : σ ≠ 0)
    {V : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hEig : IsDescendingEigenbasis (ppUpdateMatrix M R A P) V lam) (hlam : ∀ i, 0 ≤ lam i) :
    -Real.log ((ppPriorPrecision M R δ).det / (ppExactPrecision M R A P δ σ).det) =
      ∑ i : Fin n, Real.log (1 + lam i / (σ ^ 2 * δ ^ 2)) := by
  have hQpr : (ppPriorPrecision M R δ).det ≠ 0 := det_ppPriorPrecision_ne_zero hM hR hδ
  have hc : 0 < σ ^ 2 * δ ^ 2 := mul_pos (sq_pos_of_ne_zero hσ) (sq_pos_of_ne_zero hδ)
  have hpos : ∀ i : Fin n, 0 < 1 + (1 / (σ ^ 2 * δ ^ 2)) * lam i := fun i ↦
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (one_div_nonneg.mpr hc.le) (hlam i))
  rw [ppExactPrecision_eq_factorization hM hR A P hδ hσ, hEig.2.2,
    det_prior_scaled_pencil hEig.1 lam (1 / (σ ^ 2 * δ ^ 2)),
    div_mul_eq_div_div, div_self hQpr, one_div, Real.log_inv, neg_neg,
    Real.log_prod (fun i _ ↦ (hpos i).ne')]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [one_div_mul_eq_div]

/-- Approximate determinant-ratio log identity:
`-log (det Q_pr / det Q_{post,r}) = ∑ i ∈ filter (< r), log (1 + λ_i / (σ^2 * δ^2))`. -/
theorem neg_log_det_ratio_ppApproxPrecision {n : ℕ} {M R : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (hR : IsUnit R.det) {δ σ : ℝ} (hδ : δ ≠ 0) (hσ : σ ≠ 0)
    (r : ℕ) {V : Matrix (Fin n) (Fin n) ℝ} (hVtV : Vᵀ * V = 1)
    {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    -Real.log ((ppPriorPrecision M R δ).det / (ppApproxPrecision M R δ σ r V lam).det) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r),
        Real.log (1 + lam i / (σ ^ 2 * δ ^ 2)) := by
  have hQpr : (ppPriorPrecision M R δ).det ≠ 0 := det_ppPriorPrecision_ne_zero hM hR hδ
  have hc : 0 < σ ^ 2 * δ ^ 2 := mul_pos (sq_pos_of_ne_zero hσ) (sq_pos_of_ne_zero hδ)
  have hlam' : ∀ i, 0 ≤ truncDiag r lam i := fun i ↦ by
    simp only [truncDiag_apply]
    split_ifs
    · exact hlam i
    · exact le_rfl
  have hpos : ∀ i : Fin n, 0 < 1 + (1 / (σ ^ 2 * δ ^ 2)) * truncDiag r lam i := fun i ↦
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (one_div_nonneg.mpr hc.le) (hlam' i))
  rw [ppApproxPrecision_def, truncSpectralApprox_eq_diagonal r V lam,
    det_prior_scaled_pencil hVtV (truncDiag r lam) (1 / (σ ^ 2 * δ ^ 2)),
    div_mul_eq_div_div, div_self hQpr, one_div, Real.log_inv, neg_neg,
    Real.log_prod (fun i _ ↦ (hpos i).ne'),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < r)]
  have htail : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬(i : ℕ) < r),
      Real.log (1 + (1 / (σ ^ 2 * δ ^ 2)) * truncDiag r lam i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [truncDiag_apply, hi]
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rw [truncDiag_apply]
  split_ifs
  rw [one_div_mul_eq_div]

/-- Log-determinant truncation error `e_1` between an exact precision `Q_post` and an approximate
precision `Q_approx` relative to `Q_pr`:
`e_1 = -(1 / 2) * log (det Q_pr / det Q_post) + (1 / 2) * log (det Q_pr / det Q_approx)`. -/
noncomputable def ppLogDetError {n : ℕ} (Q_pr Q_post Q_approx : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  -(1 / 2) * Real.log (Q_pr.det / Q_post.det) + (1 / 2) * Real.log (Q_pr.det / Q_approx.det)

/-- Explicit definition of `ppLogDetError`. -/
theorem ppLogDetError_def {n : ℕ} (Q_pr Q_post Q_approx : Matrix (Fin n) (Fin n) ℝ) :
    ppLogDetError Q_pr Q_post Q_approx =
      -(1 / 2) * Real.log (Q_pr.det / Q_post.det) +
        (1 / 2) * Real.log (Q_pr.det / Q_approx.det) := by rfl

/-- Direct ratio form `e_1 = (1 / 2) * log (det Q_post / det Q_approx)` when `det Q_pr`,
`det Q_post`, and `det Q_approx` are nonzero. -/
theorem ppLogDetError_eq_half_log_ratio {n : ℕ}
    {Q_pr Q_post Q_approx : Matrix (Fin n) (Fin n) ℝ}
    (hpr : Q_pr.det ≠ 0) (hpost : Q_post.det ≠ 0) (happrox : Q_approx.det ≠ 0) :
    ppLogDetError Q_pr Q_post Q_approx = (1 / 2) * Real.log (Q_post.det / Q_approx.det) := by
  rw [ppLogDetError_def, Real.log_div hpr hpost, Real.log_div hpr happrox,
    Real.log_div hpost happrox]
  ring

/-- Exact spectral tail formula for the PP log-determinant error:
`e_1 = (1 / 2) * ∑ i ∈ filter (r ≤ ·), log (1 + λ_i / (σ^2 * δ^2))`. -/
theorem ppLogDetError_ppApproxPrecision_eq {n q : ℕ} {M R : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (hR : IsUnit R.det)
    {A : Matrix (Fin q) (Fin n) ℝ} {P : Matrix (Fin q) (Fin q) ℝ}
    {δ σ : ℝ} (hδ : δ ≠ 0) (hσ : σ ≠ 0)
    (r : ℕ) {V : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hEig : IsDescendingEigenbasis (ppUpdateMatrix M R A P) V lam) (hlam : ∀ i, 0 ≤ lam i) :
    ppLogDetError (ppPriorPrecision M R δ) (ppExactPrecision M R A P δ σ)
        (ppApproxPrecision M R δ σ r V lam) =
      (1 / 2) * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ (i : ℕ)),
        Real.log (1 + lam i / (σ ^ 2 * δ ^ 2)) := by
  have h1 := neg_log_det_ratio_ppExactPrecision hM hR hδ hσ hEig hlam
  have h2 := neg_log_det_ratio_ppApproxPrecision hM hR hδ hσ r hEig.1 hlam
  have hexpr : ppLogDetError (ppPriorPrecision M R δ) (ppExactPrecision M R A P δ σ)
      (ppApproxPrecision M R δ σ r V lam) =
      (1 / 2) * (-Real.log ((ppPriorPrecision M R δ).det / (ppExactPrecision M R A P δ σ).det) -
        (-Real.log ((ppPriorPrecision M R δ).det / (ppApproxPrecision M R δ σ r V lam).det))) := by
    rw [ppLogDetError_def]; ring
  rw [hexpr, h1, h2]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < r)]
  have hnot : Finset.univ.filter (fun i : Fin n ↦ ¬(i : ℕ) < r) =
      Finset.univ.filter (fun i : Fin n ↦ r ≤ (i : ℕ)) := by ext i; simp
  rw [hnot]; ring

/-- Upper bound on the PP log-determinant error:
`e_1 ≤ (1 / (2 * σ^2 * δ^2)) * ∑ i ∈ filter (r ≤ ·), λ_i`. -/
theorem ppLogDetError_ppApproxPrecision_le {n q : ℕ} {M R : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (hR : IsUnit R.det)
    {A : Matrix (Fin q) (Fin n) ℝ} {P : Matrix (Fin q) (Fin q) ℝ}
    {δ σ : ℝ} (hδ : δ ≠ 0) (hσ : σ ≠ 0)
    (r : ℕ) {V : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hEig : IsDescendingEigenbasis (ppUpdateMatrix M R A P) V lam) (hlam : ∀ i, 0 ≤ lam i) :
    ppLogDetError (ppPriorPrecision M R δ) (ppExactPrecision M R A P δ σ)
        (ppApproxPrecision M R δ σ r V lam) ≤
      (1 / (2 * σ ^ 2 * δ ^ 2)) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ (i : ℕ)), lam i := by
  rw [ppLogDetError_ppApproxPrecision_eq hM hR hδ hσ r hEig hlam]
  have hc : 0 < σ ^ 2 * δ ^ 2 := mul_pos (sq_pos_of_ne_zero hσ) (sq_pos_of_ne_zero hδ)
  have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ (i : ℕ)),
      Real.log (1 + lam i / (σ ^ 2 * δ ^ 2)) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ (i : ℕ)), lam i / (σ ^ 2 * δ ^ 2) :=
    Finset.sum_le_sum fun i _ ↦
      (Real.log_le_sub_one_of_pos
        (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (hlam i) hc.le))).trans_eq (by ring)
  calc
    (1 / 2) * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ (i : ℕ)),
        Real.log (1 + lam i / (σ ^ 2 * δ ^ 2))
      ≤ (1 / 2) * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ (i : ℕ)),
          lam i / (σ ^ 2 * δ ^ 2) := by linarith
    _ = (1 / (2 * σ ^ 2 * δ ^ 2)) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ (i : ℕ)), lam i := by
        simp_rw [div_eq_inv_mul (lam _)]
        rw [← Finset.mul_sum]; ring

/-! ### Rayleigh Quotient Attainment and Posterior-Mean Quadratic Error `e_2` -/

/-- Posterior-mean quadratic-form error `e_2 = (1 / 2) * (g ⬝ᵥ (M * (Q_approx⁻¹ - Q_post⁻¹) *ᵥ g))`,
representing `-(1/2) ‖μ_post‖²_{M Q_post} + (1/2) ‖μ_{post,r}‖²_{M Q_{post,r}}` for right-hand side
vector `g = Q_pr μ_pr + A^♯ Q_ε y`. -/
noncomputable def ppMeanError {n : ℕ} (M Q_post Q_approx : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) : ℝ :=
  (1 / 2) * (g ⬝ᵥ ((M * (Q_approx⁻¹ - Q_post⁻¹)) *ᵥ g))

/-- Explicit definition of `ppMeanError`. -/
theorem ppMeanError_def {n : ℕ} (M Q_post Q_approx : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) :
    ppMeanError M Q_post Q_approx g =
      (1 / 2) * (g ⬝ᵥ ((M * (Q_approx⁻¹ - Q_post⁻¹)) *ᵥ g)) := by rfl

private theorem dotProduct_transpose_mul_mulVec {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) :
    g ⬝ᵥ ((Xᵀ * Y * X) *ᵥ g) = (X *ᵥ g) ⬝ᵥ (Y *ᵥ (X *ᵥ g)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private theorem dotProduct_transpose_mul_self_mulVec {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) :
    g ⬝ᵥ ((Xᵀ * X) *ᵥ g) = (X *ᵥ g) ⬝ᵥ (X *ᵥ g) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Equivalence between the posterior-mean quadratic difference
`-(1/2) (μ_post ⬝ᵥ (M * Q_post *ᵥ μ_post)) + (1/2) (μ_approx ⬝ᵥ (M * Q_approx *ᵥ μ_approx))`
and `ppMeanError M Q_post Q_approx g` when `μ_post = Q_post⁻¹ *ᵥ g` and
`μ_approx = Q_approx⁻¹ *ᵥ g` with symmetric `M` (`M.IsHermitian`) and symmetric `M * Q_post`,
`M * Q_approx`. -/
theorem ppMeanError_eq_norm_sq_diff {n : ℕ} {M Q_post Q_approx : Matrix (Fin n) (Fin n) ℝ}
    (hMsym : M.IsHermitian) (hQpost : IsUnit Q_post.det) (hQapprox : IsUnit Q_approx.det)
    (hSymPost : (M * Q_post).IsHermitian) (hSymApprox : (M * Q_approx).IsHermitian)
    (g : Fin n → ℝ) :
    -(1 / 2) * ((Q_post⁻¹ *ᵥ g) ⬝ᵥ ((M * Q_post) *ᵥ (Q_post⁻¹ *ᵥ g))) +
      (1 / 2) * ((Q_approx⁻¹ *ᵥ g) ⬝ᵥ ((M * Q_approx) *ᵥ (Q_approx⁻¹ *ᵥ g))) =
      ppMeanError M Q_post Q_approx g := by
  have hMt : Mᵀ = M := by simpa [conjTranspose_eq_transpose_of_trivial] using hMsym.eq
  have hcancel : ∀ Q : Matrix (Fin n) (Fin n) ℝ, IsUnit Q.det → (M * Q) *ᵥ (Q⁻¹ *ᵥ g) = M *ᵥ g :=
    fun Q hQ ↦ by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ,
      Matrix.mul_one]
  have hq : ∀ Q : Matrix (Fin n) (Fin n) ℝ, IsUnit Q.det → (M * Q).IsHermitian →
      (Q⁻¹ *ᵥ g) ⬝ᵥ (M *ᵥ g) = g ⬝ᵥ ((M * Q⁻¹) *ᵥ g) := fun Q hQ hMQ ↦ by
    have hMQ' : Qᵀ * M = M * Q := by
      simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, hMt] using hMQ
    have hsym_inv : Q⁻¹ᵀ * M = M * Q⁻¹ := by
      calc
        Q⁻¹ᵀ * M = Q⁻¹ᵀ * M * (Q * Q⁻¹) := by rw [Matrix.mul_nonsing_inv _ hQ, Matrix.mul_one]
        _ = Q⁻¹ᵀ * (M * Q) * Q⁻¹ := by simp [Matrix.mul_assoc]
        _ = Q⁻¹ᵀ * (Qᵀ * M) * Q⁻¹ := by rw [hMQ']
        _ = (Q * Q⁻¹)ᵀ * M * Q⁻¹ := by rw [← Matrix.mul_assoc Q⁻¹ᵀ Qᵀ M, ← Matrix.transpose_mul]
        _ = M * Q⁻¹ := by rw [Matrix.mul_nonsing_inv _ hQ, Matrix.transpose_one, Matrix.one_mul]
    calc
      (Q⁻¹ *ᵥ g) ⬝ᵥ (M *ᵥ g) = (M *ᵥ g) ⬝ᵥ ((Q⁻¹ᵀ)ᵀ *ᵥ g) := by
        rw [dotProduct_comm, Matrix.transpose_transpose]
      _ = (Q⁻¹ᵀ *ᵥ (M *ᵥ g)) ⬝ᵥ g := by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = g ⬝ᵥ ((M * Q⁻¹) *ᵥ g) := by rw [dotProduct_comm, Matrix.mulVec_mulVec, hsym_inv]
  rw [hcancel Q_post hQpost, hcancel Q_approx hQapprox, hq Q_post hQpost hSymPost,
    hq Q_approx hQapprox hSymApprox, ppMeanError_def, Matrix.mul_sub, Matrix.sub_mulVec,
    dotProduct_sub]
  ring

/-- Exact quadratic-form identity for the PP covariance difference:
`g ⬝ᵥ (M * (Q_{post,r}⁻¹ - Q_post⁻¹) *ᵥ g) =
  (1 / δ^2) * (((M⁻¹ * Rᵀ)⁻¹ *ᵥ g) ⬝ᵥ ((V_{r+} * D_{r+} * V_{r+}ᵀ) *ᵥ ((M⁻¹ * Rᵀ)⁻¹ *ᵥ g)))`. -/
theorem ppCovarianceDiff_quadForm_eq {n q : ℕ} {M R : Matrix (Fin n) (Fin n) ℝ}
    (hMsym : M.IsHermitian) (hM : IsUnit M.det) (hR : IsUnit R.det)
    {A : Matrix (Fin q) (Fin n) ℝ} {P : Matrix (Fin q) (Fin q) ℝ}
    {δ σ : ℝ} (hδ : δ ≠ 0) (hσ : σ ≠ 0)
    (r : ℕ) {V : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hEig : IsDescendingEigenbasis (ppUpdateMatrix M R A P) V lam)
    (hlam : ∀ i, 0 ≤ lam i) (g : Fin n → ℝ) :
    g ⬝ᵥ ((M * ((ppApproxPrecision M R δ σ r V lam)⁻¹ -
        (ppExactPrecision M R A P δ σ)⁻¹)) *ᵥ g) =
      (1 / δ ^ 2) * (((M⁻¹ * Rᵀ)⁻¹ *ᵥ g) ⬝ᵥ
        (remSpectralApprox r V (ppWoodburyDiag σ δ lam) *ᵥ ((M⁻¹ * Rᵀ)⁻¹ *ᵥ g))) := by
  have hMt : Mᵀ = M := by simpa [conjTranspose_eq_transpose_of_trivial] using hMsym.eq
  have hMRinvT : ((M⁻¹ * Rᵀ)⁻¹)ᵀ = M * R⁻¹ := by
    rw [inv_inv_mul_transpose hM hR, Matrix.transpose_mul, Matrix.transpose_transpose, hMt]
  rw [ppApproxPrecision_inv_sub_ppExactPrecision_inv hM hR hδ hσ r hEig hlam,
    Matrix.mul_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, one_div]
  congr 1
  have hassoc : M * (R⁻¹ * remSpectralApprox r V (ppWoodburyDiag σ δ lam) * (M⁻¹ * Rᵀ)⁻¹) =
      ((M⁻¹ * Rᵀ)⁻¹)ᵀ * remSpectralApprox r V (ppWoodburyDiag σ δ lam) * (M⁻¹ * Rᵀ)⁻¹ := by
    rw [hMRinvT]; simp [Matrix.mul_assoc]
  rw [hassoc, dotProduct_transpose_mul_mulVec]

/-- Prior covariance quadratic-form identity:
`g ⬝ᵥ (M * Q_pr⁻¹ *ᵥ g) = (1 / δ^2) * (((M⁻¹ * Rᵀ)⁻¹ *ᵥ g) ⬝ᵥ ((M⁻¹ * Rᵀ)⁻¹ *ᵥ g))`. -/
theorem ppPriorPrecision_inv_quadForm_eq {n : ℕ} {M R : Matrix (Fin n) (Fin n) ℝ}
    (hMsym : M.IsHermitian) (hM : IsUnit M.det) (hR : IsUnit R.det)
    {δ : ℝ} (hδ : δ ≠ 0) (g : Fin n → ℝ) :
    g ⬝ᵥ ((M * (ppPriorPrecision M R δ)⁻¹) *ᵥ g) =
      (1 / δ ^ 2) * (((M⁻¹ * Rᵀ)⁻¹ *ᵥ g) ⬝ᵥ ((M⁻¹ * Rᵀ)⁻¹ *ᵥ g)) := by
  have hMt : Mᵀ = M := by simpa [conjTranspose_eq_transpose_of_trivial] using hMsym.eq
  have hMRinvT : ((M⁻¹ * Rᵀ)⁻¹)ᵀ = M * R⁻¹ := by
    rw [inv_inv_mul_transpose hM hR, Matrix.transpose_mul, Matrix.transpose_transpose, hMt]
  rw [ppPriorPrecision_inv hM hR hδ, Matrix.mul_smul, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, one_div]
  congr 1
  have hassoc : M * (R⁻¹ * (M⁻¹ * Rᵀ)⁻¹) = ((M⁻¹ * Rᵀ)⁻¹)ᵀ * (M⁻¹ * Rᵀ)⁻¹ := by
    rw [hMRinvT]; simp [Matrix.mul_assoc]
  rw [hassoc, dotProduct_transpose_mul_self_mulVec]

private theorem norm_sq_mulVec_transpose_of_orthogonal {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hVtV : Vᵀ * V = 1) (x : Fin n → ℝ) : (Vᵀ *ᵥ x) ⬝ᵥ (Vᵀ *ᵥ x) = x ⬝ᵥ x := by
  rw [← dotProduct_transpose_mul_self_mulVec Vᵀ x, Matrix.transpose_transpose,
    mul_transpose_self_of_transpose_mul_self hVtV, Matrix.one_mulVec]

/-- Sharp Rayleigh quotient upper bound for the Woodbury remainder `V_{r+} * D_{r+} * V_{r+}ᵀ`:
for `r < n`, descending `lam ≥ 0`, and `σ, δ ≠ 0`, every vector `x : Fin n → ℝ` satisfies
`x ⬝ᵥ ((V_{r+} * D_{r+} * V_{r+}ᵀ) *ᵥ x) ≤ (lam ⟨r, hr⟩ / (lam ⟨r, hr⟩ + σ^2 * δ^2)) * (x ⬝ᵥ x)`.
(In `0`-based indexing `Fin n`, `lam ⟨r, hr⟩` is the `(r+1)`-st eigenvalue `λ_{r+1}` of the
`1`-based indexing in the source paper.) -/
theorem remSpectralApprox_woodbury_quadForm_le {n : ℕ} {r : ℕ} (hr : r < n)
    {V : Matrix (Fin n) (Fin n) ℝ} (hVtV : Vᵀ * V = 1)
    {lam : Fin n → ℝ} (hAnti : Antitone lam) (hlam : ∀ i, 0 ≤ lam i)
    {σ δ : ℝ} (hσ : σ ≠ 0) (hδ : δ ≠ 0) (x : Fin n → ℝ) :
    x ⬝ᵥ (remSpectralApprox r V (ppWoodburyDiag σ δ lam) *ᵥ x) ≤
      (lam ⟨r, hr⟩ / (lam ⟨r, hr⟩ + σ ^ 2 * δ ^ 2)) * (x ⬝ᵥ x) := by
  have hDanti : Antitone (ppWoodburyDiag σ δ lam) := ppWoodburyDiag_antitone hσ hδ hAnti hlam
  have hDnonneg := ppWoodburyDiag_nonneg σ δ hlam
  let y := Vᵀ *ᵥ x
  have hquad : x ⬝ᵥ (remSpectralApprox r V (ppWoodburyDiag σ δ lam) *ᵥ x) =
      ∑ i : Fin n, remDiag r (ppWoodburyDiag σ δ lam) i * (y i * y i) := by
    rw [remSpectralApprox_eq_diagonal]
    have htr : V * Matrix.diagonal (remDiag r (ppWoodburyDiag σ δ lam)) * Vᵀ =
        (Vᵀ)ᵀ * Matrix.diagonal (remDiag r (ppWoodburyDiag σ δ lam)) * Vᵀ := by
      rw [Matrix.transpose_transpose]
    rw [htr, dotProduct_transpose_mul_mulVec]
    change y ⬝ᵥ (Matrix.diagonal (remDiag r (ppWoodburyDiag σ δ lam)) *ᵥ y) = _
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnorm : x ⬝ᵥ x = ∑ i : Fin n, y i * y i := by
    rw [← norm_sq_mulVec_transpose_of_orthogonal hVtV x]; rfl
  rw [hquad, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hy2 : 0 ≤ y i * y i := mul_self_nonneg (y i)
  simp only [remDiag_apply]
  split_ifs with hi
  · rw [zero_mul]
    exact mul_nonneg (hDnonneg ⟨r, hr⟩) hy2
  · have hri : (⟨r, hr⟩ : Fin n) ≤ i := Fin.le_def.mpr (not_lt.mp hi)
    exact mul_le_mul_of_nonneg_right (by simpa [ppWoodburyDiag_apply] using hDanti hri) hy2

/-- Exact attainment of the Rayleigh quotient maximum of `V_{r+} * D_{r+} * V_{r+}ᵀ` at the
`(r+1)`-st unit eigenvector `x = V *ᵥ Pi.single ⟨r, hr⟩ 1` (`0`-based index `⟨r, hr⟩`). -/
theorem remSpectralApprox_woodbury_quadForm_attained {n : ℕ} {r : ℕ} (hr : r < n)
    {V : Matrix (Fin n) (Fin n) ℝ} (hVtV : Vᵀ * V = 1) (lam : Fin n → ℝ) (σ δ : ℝ) :
    let idx : Fin n := ⟨r, hr⟩
    let v := V *ᵥ Pi.single idx (1 : ℝ)
    v ⬝ᵥ v = 1 ∧
      v ⬝ᵥ (remSpectralApprox r V (ppWoodburyDiag σ δ lam) *ᵥ v) =
        lam idx / (lam idx + σ ^ 2 * δ ^ 2) := by
  intro idx v
  have hv_coord : Vᵀ *ᵥ v = Pi.single idx (1 : ℝ) := by
    simp only [v, Matrix.mulVec_mulVec, hVtV, Matrix.one_mulVec]
  refine ⟨by rw [← norm_sq_mulVec_transpose_of_orthogonal hVtV v, hv_coord]; simp, ?_⟩
  rw [remSpectralApprox_eq_diagonal]
  have htr : V * Matrix.diagonal (remDiag r (ppWoodburyDiag σ δ lam)) * Vᵀ =
      (Vᵀ)ᵀ * Matrix.diagonal (remDiag r (ppWoodburyDiag σ δ lam)) * Vᵀ := by
    rw [Matrix.transpose_transpose]
  rw [htr, dotProduct_transpose_mul_mulVec, hv_coord, Matrix.diagonal_mulVec_single, mul_one]
  simp [idx, remDiag_apply, ppWoodburyDiag_apply]

/-- Conjugate-gradient-free posterior-mean error bound for PP (`r < n`):
`e_2 ≤ (λ_{r+1} / (2 * (λ_{r+1} + σ^2 * δ^2))) * (g ⬝ᵥ (M * Q_pr⁻¹ *ᵥ g))`,
where `λ_{r+1}` is `lam ⟨r, hr⟩` in `0`-based indexing. -/
theorem ppMeanError_ppApproxPrecision_le {n q : ℕ} {M R : Matrix (Fin n) (Fin n) ℝ}
    (hMsym : M.IsHermitian) (hM : IsUnit M.det) (hR : IsUnit R.det)
    {A : Matrix (Fin q) (Fin n) ℝ} {P : Matrix (Fin q) (Fin q) ℝ}
    {δ σ : ℝ} (hδ : δ ≠ 0) (hσ : σ ≠ 0)
    {r : ℕ} (hr : r < n) {V : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hEig : IsDescendingEigenbasis (ppUpdateMatrix M R A P) V lam)
    (hlam : ∀ i, 0 ≤ lam i) (g : Fin n → ℝ) :
    ppMeanError M (ppExactPrecision M R A P δ σ) (ppApproxPrecision M R δ σ r V lam) g ≤
      (lam ⟨r, hr⟩ / (2 * (lam ⟨r, hr⟩ + σ ^ 2 * δ ^ 2))) *
        (g ⬝ᵥ ((M * (ppPriorPrecision M R δ)⁻¹) *ᵥ g)) := by
  rw [ppMeanError_def, ppCovarianceDiff_quadForm_eq hMsym hM hR hδ hσ r hEig hlam g,
    ppPriorPrecision_inv_quadForm_eq hMsym hM hR hδ g]
  have hray := remSpectralApprox_woodbury_quadForm_le hr hEig.1 hEig.2.1 hlam hσ hδ
    ((M⁻¹ * Rᵀ)⁻¹ *ᵥ g)
  have hd2 : 0 ≤ (1 / 2 : ℝ) * (1 / δ ^ 2) := by positivity
  have hc : 0 < σ ^ 2 * δ ^ 2 := mul_pos (sq_pos_of_ne_zero hσ) (sq_pos_of_ne_zero hδ)
  have hden : lam ⟨r, hr⟩ + σ ^ 2 * δ ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (hlam ⟨r, hr⟩) hc).ne'
  calc
    (1 / 2) * ((1 / δ ^ 2) * (((M⁻¹ * Rᵀ)⁻¹ *ᵥ g) ⬝ᵥ
        (remSpectralApprox r V (ppWoodburyDiag σ δ lam) *ᵥ ((M⁻¹ * Rᵀ)⁻¹ *ᵥ g))))
      = ((1 / 2) * (1 / δ ^ 2)) * (((M⁻¹ * Rᵀ)⁻¹ *ᵥ g) ⬝ᵥ
          (remSpectralApprox r V (ppWoodburyDiag σ δ lam) *ᵥ ((M⁻¹ * Rᵀ)⁻¹ *ᵥ g))) := by ring
    _ ≤ ((1 / 2) * (1 / δ ^ 2)) *
          ((lam ⟨r, hr⟩ / (lam ⟨r, hr⟩ + σ ^ 2 * δ ^ 2)) *
            (((M⁻¹ * Rᵀ)⁻¹ *ᵥ g) ⬝ᵥ ((M⁻¹ * Rᵀ)⁻¹ *ᵥ g))) :=
        mul_le_mul_of_nonneg_left hray hd2
    _ = (lam ⟨r, hr⟩ / (2 * (lam ⟨r, hr⟩ + σ ^ 2 * δ ^ 2))) *
          ((1 / δ ^ 2) * (((M⁻¹ * Rᵀ)⁻¹ *ᵥ g) ⬝ᵥ ((M⁻¹ * Rᵀ)⁻¹ *ᵥ g))) := by
        field_simp [hδ, hden]

/-! ### Exactness for Full Rank (`n ≤ r`) and Observation-Bounded Rank (`q ≤ r`) -/

/-- Exactness of the PP precision, log-determinant error `e_1 = 0`, and mean error `e_2 = 0`
whenever all eigenvalues `lam i` at `0`-based indices `r ≤ i` vanish. -/
theorem ppApproxPrecision_exact_of_tail_eq_zero {n q : ℕ} {M R : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (hR : IsUnit R.det)
    {A : Matrix (Fin q) (Fin n) ℝ} {P : Matrix (Fin q) (Fin q) ℝ}
    {δ σ : ℝ} (hδ : δ ≠ 0) (hσ : σ ≠ 0)
    (r : ℕ) {V : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hEig : IsDescendingEigenbasis (ppUpdateMatrix M R A P) V lam)
    (htail : ∀ i : Fin n, r ≤ (i : ℕ) → lam i = 0) (g : Fin n → ℝ) :
    ppApproxPrecision M R δ σ r V lam = ppExactPrecision M R A P δ σ ∧
      ppLogDetError (ppPriorPrecision M R δ) (ppExactPrecision M R A P δ σ)
        (ppApproxPrecision M R δ σ r V lam) = 0 ∧
      ppMeanError M (ppExactPrecision M R A P δ σ) (ppApproxPrecision M R δ σ r V lam) g = 0 := by
  have heq : ppApproxPrecision M R δ σ r V lam = ppExactPrecision M R A P δ σ := by
    rw [ppApproxPrecision_def, ppExactPrecision_eq_factorization hM hR A P hδ hσ, hEig.2.2,
      truncSpectralApprox_eq_full_of_tail_eq_zero r V htail]
  refine ⟨heq, by rw [heq, ppLogDetError_def]; ring, ?_⟩
  rw [heq, ppMeanError_def, sub_self, Matrix.mul_zero, Matrix.zero_mulVec, dotProduct_zero,
    mul_zero]

/-- Full-rank exactness: when `n ≤ r`, `ppApproxPrecision` equals `ppExactPrecision`, and both
truncation errors `e_1` and `e_2` vanish. -/
theorem ppApproxPrecision_exact_of_dim_le {n q : ℕ} {M R : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (hR : IsUnit R.det)
    {A : Matrix (Fin q) (Fin n) ℝ} {P : Matrix (Fin q) (Fin q) ℝ}
    {δ σ : ℝ} (hδ : δ ≠ 0) (hσ : σ ≠ 0)
    {r : ℕ} (hr : n ≤ r) {V : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hEig : IsDescendingEigenbasis (ppUpdateMatrix M R A P) V lam) (g : Fin n → ℝ) :
    ppApproxPrecision M R δ σ r V lam = ppExactPrecision M R A P δ σ ∧
      ppLogDetError (ppPriorPrecision M R δ) (ppExactPrecision M R A P δ σ)
        (ppApproxPrecision M R δ σ r V lam) = 0 ∧
      ppMeanError M (ppExactPrecision M R A P δ σ) (ppApproxPrecision M R δ σ r V lam) g = 0 :=
  ppApproxPrecision_exact_of_tail_eq_zero hM hR hδ hσ r hEig
    (fun i hi ↦ absurd (lt_of_lt_of_le i.2 hr) (not_lt.mpr hi)) g

/-- Observation-rank exactness: when `P` is positive semidefinite and the truncation rank `r` is at
least the number of observations `q` (`q ≤ r`), every eigenvalue `lam i` with `r ≤ i` vanishes, so
`ppApproxPrecision` equals `ppExactPrecision` with zero truncation error (`e_1 = 0` and `e_2 = 0`),
even when `r < n`. -/
theorem ppApproxPrecision_exact_of_obs_le {n q : ℕ} {M R : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (hR : IsUnit R.det)
    {A : Matrix (Fin q) (Fin n) ℝ} {P : Matrix (Fin q) (Fin q) ℝ} (hP : P.PosSemidef)
    {δ σ : ℝ} (hδ : δ ≠ 0) (hσ : σ ≠ 0)
    {r : ℕ} (hr : q ≤ r) {V : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hEig : IsDescendingEigenbasis (ppUpdateMatrix M R A P) V lam) (g : Fin n → ℝ) :
    (∀ i : Fin n, r ≤ (i : ℕ) → lam i = 0) ∧
      ppApproxPrecision M R δ σ r V lam = ppExactPrecision M R A P δ σ ∧
      ppLogDetError (ppPriorPrecision M R δ) (ppExactPrecision M R A P δ σ)
        (ppApproxPrecision M R δ σ r V lam) = 0 ∧
      ppMeanError M (ppExactPrecision M R A P δ σ) (ppApproxPrecision M R δ σ r V lam) g = 0 := by
  have hPSD : (ppUpdateMatrix M R A P).PosSemidef := posSemidef_ppUpdateMatrix hM hR A hP
  have hrank : (ppUpdateMatrix M R A P).rank ≤ r := (rank_ppUpdateMatrix_le hM hR A P).trans hr
  have htail : ∀ i : Fin n, r ≤ (i : ℕ) → lam i = 0 := fun i hi ↦ by
    rw [hEig.eq_sortedEigenvalues hPSD.isHermitian i]
    exact sortedEigenvalues_eq_zero_of_rank_le hPSD hrank i hi
  exact ⟨htail, ppApproxPrecision_exact_of_tail_eq_zero hM hR hδ hσ r hEig htail g⟩

end Papers.arxiv_2607_03355
