module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raquel Bosch-Romeu, Antonio Falcó,
   osé-Antonio Rodríguez-Gallego, "Density-Matrix Spectral Embeddings for Categorical Data:
   Operator Structure and Stability", arXiv:2603.01975 (v1), https://arxiv.org/abs/2603.01975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_01975.CategoricalData
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Basic.Real.Basic

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Low-Dimensional Spectral Embeddings, Gram Equivalence, and Complexity

This module formalizes Sections 4 and 7 of `arXiv:2603.01975v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Section 4 (`sec:surrogate`)**: sorted spectral representation of `ρ_D` via orthonormal top
  eigenvectors, normalized survey vectors `x̃ = x / √q`, spectral coordinates `λ_i(x̃) = U_iᵀ x̃`
  and truncated embedding `π_r(x)`, the unit-ball support constraint `‖π_r(x)‖₂ ≤ 1`, and
  the surrogate training set `D̃_r = {π_r(x^(j)) ⊗ e_{y^(j)}}`.
- **Section 7 (`sec:algorithm`)**:
  - `prop:gram_spectrum_equivalence`: PSD structure, identical nonzero eigenvalue multisets (with
    algebraic multiplicities) and matching top sorted eigenvalues, rank chain
    `rank(X Xᵀ) = rank(Xᵀ X) = rank(X) ≤ k`, and forward/backward positive eigenvector lifts;
  - `cor:rho_from_gram`: eigenpair and orthonormal-family lifting from `G` to `ρ_D`, plus the
    reconstruction `X Xᵀ = U_s Λ_s U_sᵀ`;
  - `alg:dmm` & `subsec:complexity`: canonical DMM projection via direct and Gram routes, exact
    sparsity counts (`vecNnz`, `matrixNnz`), algebraic complexity inequalities, and a rank-2
    non-vacuity witness on `sampleWitnessDataset`.

## Source correspondence

- `\label{sec:surrogate}` (`DMM_paper_v1.tex:418-472`): `sortedEigenvectorMatrix`,
  `topEigenvectors`, `densityMatrix_spectral_decomp`, `normalizedVec`, `normalizedSurveyVec`,
  `norm_normalizedSurveyVec`, `spectralCoord`, `latentMap`, `latentEmbed`,
  `norm_sq_spectralCoord_add_compl`, `norm_latentEmbed_le_one`, `SurrogateSample`,
  `surrogateDataset`, `surrogateTensorSet`.
- `\label{sec:algorithm}` (`DMM_paper_v1.tex:1350-1534`): `\label{alg:dmm}`
  (`dmmTopEigenvectors`, `dmmGramTopEigenvectors`, `dmmProjection`),
  `\label{prop:gram_spectrum_equivalence}` (`transpose_mul_posSemidef`,
  `filter_map_eigenvalues_transpose_mul_self`, `sortedEigenvalue_mul_transpose_eq_transpose_mul`,
  `rank_mul_transpose_eq_rank_transpose_mul`, `mul_transpose_mulVec_of_gram_eigenvector`,
  `dotProduct_mulVec_of_gram_eigenvector`, `norm_sq_mulVec_of_gram_eigenvector`,
  `mulVec_ne_zero_of_gram_eigenvector`, `transpose_mul_mulVec_of_eigenvector`,
  `norm_sq_transpose_mulVec_of_eigenvector`, `transpose_mulVec_ne_zero_of_eigenvector`),
  `\label{subsec:complexity}`.

## Formalization Notes

None (routine eigenvector nondegeneracy `v ≠ 0` / `u ≠ 0` is made explicit where nonzero
lifted vectors are asserted in `prop:gram_spectrum_equivalence`).
-/

@[expose] public section

namespace Papers.arxiv_2603_01975

open scoped BigOperators Matrix

/-! ### Sorted Spectral Representation of Real Hermitian and PSD Matrices -/

/-- Reordering `Fin d ≃ Fin d` aligning `eigenvalues` with descending `eigenvalues₀`. -/
noncomputable def sortedEigEquiv (d : ℕ) : Fin d ≃ Fin d :=
  (finCongr (Fintype.card_fin d).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d))))

/-- Unfolding lemma for `sortedEigEquiv`. -/
theorem sortedEigEquiv_def (d : ℕ) :
    sortedEigEquiv d =
      (finCongr (Fintype.card_fin d).symm).trans
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))) := rfl

/-- The `j`-th descending eigenvalue of a real Hermitian matrix `A : Matrix (Fin d) (Fin d) ℝ`. -/
noncomputable def sortedEigenvalue {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (j : Fin d) : ℝ :=
  hA.eigenvalues₀ (finCongr (Fintype.card_fin d).symm j)

/-- Unfolding lemma for `sortedEigenvalue`. -/
theorem sortedEigenvalue_def {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (j : Fin d) :
    sortedEigenvalue hA j = hA.eigenvalues₀ (finCongr (Fintype.card_fin d).symm j) := rfl

/-- `sortedEigenvalue hA` coincides with `hA.eigenvalues ∘ sortedEigEquiv d`. -/
theorem sortedEigenvalue_eq_eigenvalues {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (j : Fin d) :
    sortedEigenvalue hA j = hA.eigenvalues (sortedEigEquiv d j) := by
  rw [sortedEigenvalue_def, sortedEigEquiv_def, Equiv.trans_apply]
  exact (hA.eigenvalues_apply_equivOfCardEq (finCongr (Fintype.card_fin d).symm j)).symm

/-- `sortedEigenvalue hA` is antitone on `Fin d`. -/
theorem sortedEigenvalue_antitone {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) : Antitone (sortedEigenvalue hA) :=
  fun _ _ hij ↦ hA.eigenvalues₀_antitone hij

/-- For a PSD matrix `A`, `sortedEigenvalue hA.isHermitian j ≥ 0`. -/
theorem sortedEigenvalue_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (j : Fin d) : 0 ≤ sortedEigenvalue hA.isHermitian j :=
  hA.eigenvalues₀_nonneg _

/-- Strictly positive sorted eigenvalues of a PSD matrix `A` are precisely `(j : ℕ) < A.rank`. -/
theorem sortedEigenvalue_pos_iff_lt_rank {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (j : Fin d) :
    0 < sortedEigenvalue hA.isHermitian j ↔ (j : ℕ) < A.rank := by
  have hzero : ∀ i : Fin (Fintype.card (Fin d)),
      A.rank ≤ (i : ℕ) → hA.isHermitian.eigenvalues₀ i = 0 :=
    fun i hi ↦ hA.eigenvalues₀_eq_zero_of_rank_le le_rfl i hi
  refine ⟨fun hpos ↦ by_contra fun hnot ↦
      hpos.ne' (hzero _ (by simpa using Nat.le_of_not_lt hnot)), fun hj ↦ ?_⟩
  refine lt_of_le_of_ne (sortedEigenvalue_nonneg hA j) ?_
  symm
  have hcard_le : A.rank ≤ Fintype.card (Fin d) := by
    simpa only [Fintype.card_fin] using Matrix.rank_le_card_height A
  let eSub : {p : Fin (Fintype.card (Fin d)) // (p : ℕ) < A.rank} ≃ Fin A.rank :=
    { toFun := fun p ↦ ⟨p.1.1, p.2⟩
      invFun := fun p ↦ ⟨⟨p.1, lt_of_lt_of_le p.2 hcard_le⟩, p.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  let f : {p : Fin (Fintype.card (Fin d)) // hA.isHermitian.eigenvalues₀ p ≠ 0} →
      {p : Fin (Fintype.card (Fin d)) // (p : ℕ) < A.rank} :=
    fun p ↦ ⟨p.1, lt_of_not_ge fun hge ↦ p.2 (hzero p.1 hge)⟩
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ h ↦ Subtype.ext (congrArg (fun q ↦ q.1) h),
      by rw [← hA.isHermitian.rank_eq_card_non_zero_eigenvalues₀,
        Fintype.card_congr eSub, Fintype.card_fin]⟩
  obtain ⟨p, hp⟩ := hbij.2 ⟨finCongr (Fintype.card_fin d).symm j, by simpa using hj⟩
  rw [sortedEigenvalue_def, ← show p.1 = finCongr (Fintype.card_fin d).symm j from
    congrArg (fun q ↦ q.1) hp]
  exact p.2

/-- Full orthonormal eigenbasis matrix of `A` with columns ordered by descending eigenvalue. -/
noncomputable def sortedEigenvectorMatrix {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) i (sortedEigEquiv d j)

/-- Unfolding lemma for `sortedEigenvectorMatrix`. -/
theorem sortedEigenvectorMatrix_def {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) :
    sortedEigenvectorMatrix hA =
      Matrix.of fun i j ↦
        (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) i (sortedEigEquiv d j) := rfl

/-- Entrywise evaluation of `sortedEigenvectorMatrix`. -/
@[simp, grind =]
theorem sortedEigenvectorMatrix_apply {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (i j : Fin d) :
    sortedEigenvectorMatrix hA i j =
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) i (sortedEigEquiv d j) := rfl

/-- `sortedEigenvectorMatrix hA` has orthonormal columns. -/
theorem sortedEigenvectorMatrix_isOrthonormalCols {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) : (sortedEigenvectorMatrix hA).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext j₁ j₂
  have hunit := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.prop
  have hmul : (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ *
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) = 1 := by
    rwa [← Matrix.conjTranspose_eq_transpose_of_trivial]
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg
    (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M (sortedEigEquiv d j₁) (sortedEigEquiv d j₂)) hmul

/-- Column `j` of `sortedEigenvectorMatrix hA` is an eigenvector of `A` with eigenvalue
`sortedEigenvalue hA j`. -/
theorem mulVec_sortedEigenvectorMatrix_col {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (j : Fin d) :
    A *ᵥ (fun i ↦ sortedEigenvectorMatrix hA i j) =
      sortedEigenvalue hA j • (fun i ↦ sortedEigenvectorMatrix hA i j) := by
  have hcol : (fun i ↦ sortedEigenvectorMatrix hA i j) =
      ⇑(hA.eigenvectorBasis (sortedEigEquiv d j)) := by ext i; simp
  rw [hcol, sortedEigenvalue_eq_eigenvalues]
  exact hA.mulVec_eigenvectorBasis (sortedEigEquiv d j)

/-- Top-`r` orthonormal eigenvector matrix `U_r ∈ ℝ^{d × r}` of `A` for `r ≤ d`. -/
noncomputable def topEigenvectors {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (r : ℕ) (hr : r ≤ d) : Matrix (Fin d) (Fin r) ℝ :=
  Matrix.of fun i j ↦ sortedEigenvectorMatrix hA i ⟨j.1, lt_of_lt_of_le j.2 hr⟩

/-- Unfolding lemma for `topEigenvectors`. -/
theorem topEigenvectors_def {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (r : ℕ) (hr : r ≤ d) :
    topEigenvectors hA r hr =
      Matrix.of fun i j ↦ sortedEigenvectorMatrix hA i ⟨j.1, lt_of_lt_of_le j.2 hr⟩ := rfl

/-- Entrywise evaluation of `topEigenvectors`. -/
@[simp, grind =]
theorem topEigenvectors_apply {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (r : ℕ) (hr : r ≤ d) (i : Fin d) (j : Fin r) :
    topEigenvectors hA r hr i j =
      sortedEigenvectorMatrix hA i ⟨j.1, lt_of_lt_of_le j.2 hr⟩ := rfl

/-- `topEigenvectors hA r hr` has orthonormal columns. -/
theorem topEigenvectors_isOrthonormalCols {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (r : ℕ) (hr : r ≤ d) :
    (topEigenvectors hA r hr).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext j₁ j₂
  have hfull := Matrix.isOrthonormalCols_iff.mp (sortedEigenvectorMatrix_isOrthonormalCols hA)
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using congrArg
    (fun M : Matrix (Fin d) (Fin d) ℝ ↦
      M ⟨j₁.1, lt_of_lt_of_le j₁.2 hr⟩ ⟨j₂.1, lt_of_lt_of_le j₂.2 hr⟩) hfull

/-- Matrix eigen-equation `A * U_r = U_r * diag(σ_1, ..., σ_r)` for `topEigenvectors`. -/
theorem mul_topEigenvectors {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (r : ℕ) (hr : r ≤ d) :
    A * topEigenvectors hA r hr =
      topEigenvectors hA r hr *
        Matrix.diagonal (fun j : Fin r ↦ sortedEigenvalue hA ⟨j.1, lt_of_lt_of_le j.2 hr⟩) := by
  ext i j
  rw [Matrix.mul_diagonal]
  have hcol := congrFun (mulVec_sortedEigenvectorMatrix_col hA ⟨j.1, lt_of_lt_of_le j.2 hr⟩) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using hcol

/-- Rank-`r_*` spectral decomposition `A = U_{r_*} * diag(σ) * U_{r_*}ᵀ` with `σ p > 0`. -/
theorem spectral_decomp_of_posSemidef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) :
    let rStar := A.rank
    let hr : rStar ≤ d := by simpa only [Fintype.card_fin] using Matrix.rank_le_card_height A
    let U := topEigenvectors hA.isHermitian rStar hr
    let σ : Fin rStar → ℝ := fun p ↦ sortedEigenvalue hA.isHermitian ⟨p.1, lt_of_lt_of_le p.2 hr⟩
    U.IsOrthonormalCols ∧ (∀ p : Fin rStar, 0 < σ p) ∧ A = U * Matrix.diagonal σ * Uᵀ := by
  intro rStar hr U σ
  refine ⟨topEigenvectors_isOrthonormalCols hA.isHermitian rStar hr,
    fun p ↦ (sortedEigenvalue_pos_iff_lt_rank hA _).mpr p.2, ?_⟩
  ext i j
  have happly : A i j = ∑ q : Fin d, sortedEigenvalue hA.isHermitian q *
      sortedEigenvectorMatrix hA.isHermitian i q *
      sortedEigenvectorMatrix hA.isHermitian j q := by
    have h0 := hA.isHermitian.apply_eq_sum_eigenvalues i j
    rw [← (sortedEigEquiv d).sum_comp] at h0
    exact h0.trans (Finset.sum_congr rfl fun q _ ↦ by simp [sortedEigenvalue_eq_eigenvalues])
  rw [happly, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun q : Fin d ↦ (q : ℕ) < rStar)]
  have htail : ∑ q ∈ Finset.univ.filter (fun q : Fin d ↦ ¬ (q : ℕ) < rStar),
      sortedEigenvalue hA.isHermitian q *
        sortedEigenvectorMatrix hA.isHermitian i q * sortedEigenvectorMatrix hA.isHermitian j q =
      0 := Finset.sum_eq_zero fun q hq ↦ by
    have hq0 : sortedEigenvalue hA.isHermitian q = 0 := by
      rw [sortedEigenvalue_def]
      exact hA.eigenvalues₀_eq_zero_of_rank_le le_rfl _
        (by simpa using Nat.le_of_not_lt (Finset.mem_filter.mp hq).2)
    simp [hq0]
  rw [htail, add_zero]
  have hbij : (Finset.univ.filter (fun q : Fin d ↦ (q : ℕ) < rStar)).sum
      (fun q ↦ sortedEigenvalue hA.isHermitian q *
        sortedEigenvectorMatrix hA.isHermitian i q *
        sortedEigenvectorMatrix hA.isHermitian j q) = ∑ p : Fin rStar, σ p * U i p * U j p :=
    Finset.sum_bij (fun q hq ↦ ⟨q.1, (Finset.mem_filter.mp hq).2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ hab ↦ Fin.ext (Fin.mk.inj hab))
      (fun p _ ↦ ⟨⟨p.1, lt_of_lt_of_le p.2 hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩,
        rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, U, σ, topEigenvectors_apply]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- Rank-`r_*` spectral decomposition specialized to `densityMatrix X` (`r_* ≤ k`). -/
theorem densityMatrix_spectral_decomp {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℝ) :
    let ρ := densityMatrix X
    let rStar := ρ.rank
    let hr : rStar ≤ d := by simpa only [Fintype.card_fin] using Matrix.rank_le_card_height ρ
    let U := topEigenvectors (densityMatrix_isHermitian X) rStar hr
    let σ : Fin rStar → ℝ := fun p ↦
      sortedEigenvalue (densityMatrix_isHermitian X) ⟨p.1, lt_of_lt_of_le p.2 hr⟩
    rStar ≤ k ∧ U.IsOrthonormalCols ∧ (∀ p : Fin rStar, 0 < σ p) ∧
      ρ = U * Matrix.diagonal σ * Uᵀ :=
  ⟨densityMatrix_rank_le X, spectral_decomp_of_posSemidef (densityMatrix_posSemidef X)⟩

/-! ### Section 4: Normalized Survey Vectors, Spectral Coordinates, Support Constraint -/

/-- Euclidean normalization `x̃ := x / √q` for vectors in `ℝ^d` (`def:normalized_survey`). -/
noncomputable def normalizedVec {d : ℕ} (q : ℕ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun idx ↦ x idx / Real.sqrt (q : ℝ)

/-- Unfolding lemma for `normalizedVec`. -/
theorem normalizedVec_def {d : ℕ} (q : ℕ) (x : Fin d → ℝ) :
    normalizedVec q x = fun idx ↦ x idx / Real.sqrt (q : ℝ) := rfl

/-- Entrywise evaluation of `normalizedVec`. -/
@[simp, grind =]
theorem normalizedVec_apply {d : ℕ} (q : ℕ) (x : Fin d → ℝ) (idx : Fin d) :
    normalizedVec q x idx = x idx / Real.sqrt (q : ℝ) := rfl

/-- Normalized survey vector `x̃ := x / √q` in `ℝ^d` for `d = surveyDim m`. -/
noncomputable def normalizedSurveyVec {q : ℕ} (m : Fin q → ℕ)
    (x : Fin (surveyDim m) → ℝ) : Fin (surveyDim m) → ℝ :=
  normalizedVec q x

/-- Unfolding lemma for `normalizedSurveyVec`. -/
theorem normalizedSurveyVec_def {q : ℕ} (m : Fin q → ℕ) (x : Fin (surveyDim m) → ℝ) :
    normalizedSurveyVec m x = normalizedVec q x := rfl

/-- Entrywise evaluation of `normalizedSurveyVec`. -/
@[simp, grind =]
theorem normalizedSurveyVec_apply {q : ℕ} (m : Fin q → ℕ)
    (x : Fin (surveyDim m) → ℝ) (idx : Fin (surveyDim m)) :
    normalizedSurveyVec m x idx = x idx / Real.sqrt (q : ℝ) := rfl

/-- For `x ∈ surveyConcatSpace m`, `normalizedSurveyVec m x` equals `x / ‖x‖₂`. -/
theorem normalizedSurveyVec_eq_div_norm {q : ℕ} {m : Fin q → ℕ}
    {x : Fin (surveyDim m) → ℝ} (hx : x ∈ surveyConcatSpace m) (idx : Fin (surveyDim m)) :
    normalizedSurveyVec m x idx = x idx / ‖WithLp.toLp 2 x‖ := by
  rw [normalizedSurveyVec_apply, norm_surveyConcatSpace hx]

/-- Squared Euclidean norm `‖x̃‖₂² = 1` when `x ∈ surveyConcatSpace m` and `0 < q`. -/
theorem norm_sq_normalizedSurveyVec {q : ℕ} {m : Fin q → ℕ}
    {x : Fin (surveyDim m) → ℝ} (hx : x ∈ surveyConcatSpace m) (hq : 0 < q) :
    ‖WithLp.toLp 2 (normalizedSurveyVec m x)‖ ^ 2 = 1 := by
  have htoLp : WithLp.toLp 2 (normalizedSurveyVec m x) =
      (Real.sqrt (q : ℝ))⁻¹ • WithLp.toLp 2 x := by ext i; simp [div_eq_inv_mul]
  rw [htoLp, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg q), norm_sq_surveyConcatSpace hx]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hq.ne')

/-- Unit Euclidean norm `‖x̃‖₂ = 1` for `x ∈ surveyConcatSpace m` and `0 < q`. -/
theorem norm_normalizedSurveyVec {q : ℕ} {m : Fin q → ℕ}
    {x : Fin (surveyDim m) → ℝ} (hx : x ∈ surveyConcatSpace m) (hq : 0 < q) :
    ‖WithLp.toLp 2 (normalizedSurveyVec m x)‖ = 1 := by
  have hsq := norm_sq_normalizedSurveyVec hx hq
  nlinarith [norm_nonneg (WithLp.toLp 2 (normalizedSurveyVec m x))]

/-- Squared Euclidean norm bound `‖x̃‖₂² ≤ 1` for all `q : ℕ` when `x ∈ surveyConcatSpace m`. -/
theorem norm_sq_normalizedSurveyVec_le_one {q : ℕ} {m : Fin q → ℕ}
    {x : Fin (surveyDim m) → ℝ} (hx : x ∈ surveyConcatSpace m) :
    ‖WithLp.toLp 2 (normalizedSurveyVec m x)‖ ^ 2 ≤ 1 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have h0 : WithLp.toLp 2 (normalizedSurveyVec m x) = 0 := by ext i; simp
    simp [h0]
  · exact (norm_sq_normalizedSurveyVec hx hq).le

/-- Spectral coordinates `λ(x̃) := Uᵀ x̃ ∈ ℝ^r` (`def:spectral_coords`). -/
def spectralCoord {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (xTilde : Fin d → ℝ) : Fin r → ℝ :=
  Uᵀ *ᵥ xTilde

/-- Unfolding lemma for `spectralCoord`. -/
theorem spectralCoord_def {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (xTilde : Fin d → ℝ) :
    spectralCoord U xTilde = Uᵀ *ᵥ xTilde := rfl

/-- Entrywise evaluation `λ_i(x̃) = ∑ j, U j i * x̃ j` of `spectralCoord`. -/
@[simp, grind =]
theorem spectralCoord_apply {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (xTilde : Fin d → ℝ) (i : Fin r) :
    spectralCoord U xTilde i = ∑ j : Fin d, U j i * xTilde j := by
  simp [spectralCoord, Matrix.mulVec, dotProduct]

/-- General latent coordinate map `π_r(x) := Uᵀ (x / √q)` on `ℝ^d`. -/
noncomputable def latentMap {d r : ℕ} (q : ℕ) (U : Matrix (Fin d) (Fin r) ℝ)
    (x : Fin d → ℝ) : Fin r → ℝ :=
  spectralCoord U (normalizedVec q x)

/-- Unfolding lemma for `latentMap`. -/
theorem latentMap_def {d r : ℕ} (q : ℕ) (U : Matrix (Fin d) (Fin r) ℝ) (x : Fin d → ℝ) :
    latentMap q U x = spectralCoord U (normalizedVec q x) := rfl

/-- Entrywise evaluation of `latentMap`. -/
@[simp, grind =]
theorem latentMap_apply {d r : ℕ} (q : ℕ) (U : Matrix (Fin d) (Fin r) ℝ)
    (x : Fin d → ℝ) (i : Fin r) :
    latentMap q U x i = ∑ j : Fin d, U j i * (x j / Real.sqrt (q : ℝ)) := by
  simp [latentMap]

/-- Survey latent coordinate map `π_r(x) := Uᵀ (x / √q)` (`def:spectral_coords`). -/
noncomputable def latentEmbed {q : ℕ} (m : Fin q → ℕ) {r : ℕ}
    (U : Matrix (Fin (surveyDim m)) (Fin r) ℝ) (x : Fin (surveyDim m) → ℝ) : Fin r → ℝ :=
  latentMap q U x

/-- Unfolding lemma for `latentEmbed`. -/
theorem latentEmbed_def {q : ℕ} (m : Fin q → ℕ) {r : ℕ}
    (U : Matrix (Fin (surveyDim m)) (Fin r) ℝ) (x : Fin (surveyDim m) → ℝ) :
    latentEmbed m U x = spectralCoord U (normalizedSurveyVec m x) := rfl

/-- Entrywise evaluation of `latentEmbed`. -/
@[simp, grind =]
theorem latentEmbed_apply {q : ℕ} (m : Fin q → ℕ) {r : ℕ}
    (U : Matrix (Fin (surveyDim m)) (Fin r) ℝ) (x : Fin (surveyDim m) → ℝ) (i : Fin r) :
    latentEmbed m U x i = ∑ j : Fin (surveyDim m), U j i * (x j / Real.sqrt (q : ℝ)) := by
  simp [latentEmbed]

private theorem norm_sq_toLp_eq_dot {n : ℕ} (w : Fin n → ℝ) :
    ‖WithLp.toLp 2 w‖ ^ 2 = w ⬝ᵥ w := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp, star_trivial]

/-- Pythagorean decomposition `‖Uᵀ v‖₂² + ‖U_perpᵀ v‖₂² = ‖v‖₂²` via orthogonal complement. -/
theorem norm_sq_spectralCoord_add_compl {d r : ℕ} {U : Matrix (Fin d) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (v : Fin d → ℝ) :
    ∃ U_perp : Matrix (Fin d) (Fin (d - r)) ℝ, U_perp.IsOrthonormalCols ∧
      ‖WithLp.toLp 2 (spectralCoord U v)‖ ^ 2 +
        ‖WithLp.toLp 2 (spectralCoord U_perp v)‖ ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
  obtain ⟨U_perp, hUp, _, hsum⟩ := Matrix.exists_isOrthonormalCols_compl hU
  refine ⟨U_perp, hUp, ?_⟩
  rw [norm_sq_toLp_eq_dot, norm_sq_toLp_eq_dot, norm_sq_toLp_eq_dot,
    spectralCoord_def, spectralCoord_def]
  have h1 : (Uᵀ *ᵥ v) ⬝ᵥ (Uᵀ *ᵥ v) = v ⬝ᵥ ((U * Uᵀ) *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
  have h2 : (U_perpᵀ *ᵥ v) ⬝ᵥ (U_perpᵀ *ᵥ v) = v ⬝ᵥ ((U_perp * U_perpᵀ) *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
  rw [h1, h2, ← dotProduct_add, ← Matrix.add_mulVec, hsum, Matrix.one_mulVec]

/-- Bessel inequality `‖Uᵀ v‖₂² ≤ ‖v‖₂²` for orthonormal columns. -/
theorem norm_sq_spectralCoord_le {d r : ℕ} {U : Matrix (Fin d) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (v : Fin d → ℝ) :
    ‖WithLp.toLp 2 (spectralCoord U v)‖ ^ 2 ≤ ‖WithLp.toLp 2 v‖ ^ 2 := by
  obtain ⟨U_perp, _, heq⟩ := norm_sq_spectralCoord_add_compl hU v
  linarith [sq_nonneg ‖WithLp.toLp 2 (spectralCoord U_perp v)‖]

/-- Proposition (Support constraint, `L449-459`): for `x ∈ surveyConcatSpace m` and
`U.IsOrthonormalCols`, `‖π_r(x)‖₂ ≤ 1`. -/
theorem norm_latentEmbed_le_one {q : ℕ} {m : Fin q → ℕ} {r : ℕ}
    {U : Matrix (Fin (surveyDim m)) (Fin r) ℝ} (hU : U.IsOrthonormalCols)
    {x : Fin (surveyDim m) → ℝ} (hx : x ∈ surveyConcatSpace m) :
    ‖WithLp.toLp 2 (latentEmbed m U x)‖ ≤ 1 := by
  have hsq : ‖WithLp.toLp 2 (latentEmbed m U x)‖ ^ 2 ≤ 1 := by
    rw [latentEmbed_def]
    exact (norm_sq_spectralCoord_le hU _).trans (norm_sq_normalizedSurveyVec_le_one hx)
  nlinarith [norm_nonneg (WithLp.toLp 2 (latentEmbed m U x))]

/-- Unit-ball membership form of the support constraint: `π_r(x) ∈ B_1^r(0)`. -/
theorem latentEmbed_mem_closedBall {q : ℕ} {m : Fin q → ℕ} {r : ℕ}
    {U : Matrix (Fin (surveyDim m)) (Fin r) ℝ} (hU : U.IsOrthonormalCols)
    {x : Fin (surveyDim m) → ℝ} (hx : x ∈ surveyConcatSpace m) :
    WithLp.toLp 2 (latentEmbed m U x) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) 1 := by
  simpa [Metric.mem_closedBall, dist_zero_right] using norm_latentEmbed_le_one hU hx

/-- Surrogate training sample `(z, y) ∈ ℝ^r × Fin k` representing `z ⊗ e_y`. -/
@[ext]
structure SurrogateSample (r k : ℕ) where
  /-- Latent coordinate vector `π_r(x^(j)) ∈ ℝ^r`. -/
  coord : Fin r → ℝ
  /-- Discrete class label `y^(j) ∈ Fin k`. -/
  label : Fin k

/-- Outer-product tensor `z ⊗ e_y ∈ ℝ^{r × k}` of a surrogate sample. -/
def SurrogateSample.tensor {r k : ℕ} (s : SurrogateSample r k) : Matrix (Fin r) (Fin k) ℝ :=
  tensorEncode s.coord s.label

/-- Unfolding lemma for `SurrogateSample.tensor`. -/
theorem SurrogateSample.tensor_def {r k : ℕ} (s : SurrogateSample r k) :
    s.tensor = tensorEncode s.coord s.label := rfl

/-- Entrywise evaluation of `SurrogateSample.tensor`. -/
@[simp, grind =]
theorem SurrogateSample.tensor_apply {r k : ℕ} (s : SurrogateSample r k) (i : Fin r) (j : Fin k) :
    s.tensor i j = if j = s.label then s.coord i else 0 :=
  tensorEncode_apply s.coord s.label i j

/-- Embedded surrogate dataset as a `LabeledDataset r k`. -/
noncomputable def surrogateDataset {q k r : ℕ} (m : Fin q → ℕ)
    (U : Matrix (Fin (surveyDim m)) (Fin r) ℝ) (D : LabeledDataset (surveyDim m) k) :
    LabeledDataset r k where
  size := D.size
  features := fun j ↦ latentEmbed m U (D.features j)
  labels := D.labels

/-- Size of `surrogateDataset m U D`. -/
@[simp, grind =]
theorem surrogateDataset_size {q k r : ℕ} (m : Fin q → ℕ)
    (U : Matrix (Fin (surveyDim m)) (Fin r) ℝ) (D : LabeledDataset (surveyDim m) k) :
    (surrogateDataset m U D).size = D.size := rfl

/-- Features of `surrogateDataset m U D`. -/
@[simp, grind =]
theorem surrogateDataset_features {q k r : ℕ} (m : Fin q → ℕ)
    (U : Matrix (Fin (surveyDim m)) (Fin r) ℝ) (D : LabeledDataset (surveyDim m) k)
    (j : Fin D.size) :
    (surrogateDataset m U D).features j = latentEmbed m U (D.features j) := rfl

/-- Labels of `surrogateDataset m U D`. -/
@[simp, grind =]
theorem surrogateDataset_labels {q k r : ℕ} (m : Fin q → ℕ)
    (U : Matrix (Fin (surveyDim m)) (Fin r) ℝ) (D : LabeledDataset (surveyDim m) k)
    (j : Fin D.size) :
    (surrogateDataset m U D).labels j = D.labels j := rfl

/-- Outer-product tensor sample `π_r(x^(j)) ⊗ e_{y^(j)} ∈ ℝ^{r × k}`. -/
noncomputable def surrogateTensorSample {q k r : ℕ} (m : Fin q → ℕ)
    (U : Matrix (Fin (surveyDim m)) (Fin r) ℝ) (D : LabeledDataset (surveyDim m) k)
    (j : Fin D.size) : Matrix (Fin r) (Fin k) ℝ :=
  tensorEncode (latentEmbed m U (D.features j)) (D.labels j)

/-- Unfolding lemma for `surrogateTensorSample`. -/
theorem surrogateTensorSample_def {q k r : ℕ} (m : Fin q → ℕ)
    (U : Matrix (Fin (surveyDim m)) (Fin r) ℝ) (D : LabeledDataset (surveyDim m) k)
    (j : Fin D.size) :
    surrogateTensorSample m U D j = tensorEncode (latentEmbed m U (D.features j)) (D.labels j) :=
  rfl

/-- `surrogateTensorSample m U D j` equals `(surrogateDataset m U D).tensorSample j`. -/
theorem surrogateTensorSample_eq_tensorSample {q k r : ℕ} (m : Fin q → ℕ)
    (U : Matrix (Fin (surveyDim m)) (Fin r) ℝ) (D : LabeledDataset (surveyDim m) k)
    (j : Fin D.size) :
    surrogateTensorSample m U D j = (surrogateDataset m U D).tensorSample j := rfl

/-- Surrogate training set `D̃_r := {π_r(x^(j)) ⊗ e_{y^(j)} : 1 ≤ j ≤ n} ⊂ ℝ^r ⊗ 𝒴_k`. -/
noncomputable def surrogateTensorSet {q k r : ℕ} (m : Fin q → ℕ)
    (U : Matrix (Fin (surveyDim m)) (Fin r) ℝ) (D : LabeledDataset (surveyDim m) k) :
    Set (Matrix (Fin r) (Fin k) ℝ) :=
  Set.range (surrogateTensorSample m U D)

/-- Membership characterization for `surrogateTensorSet`. -/
@[simp, grind =]
theorem mem_surrogateTensorSet_iff {q k r : ℕ} (m : Fin q → ℕ)
    (U : Matrix (Fin (surveyDim m)) (Fin r) ℝ) (D : LabeledDataset (surveyDim m) k)
    (M : Matrix (Fin r) (Fin k) ℝ) :
    M ∈ surrogateTensorSet m U D ↔ ∃ j : Fin D.size, surrogateTensorSample m U D j = M :=
  Iff.rfl

/-- Every feature in `surrogateDataset m U D` lies in the closed unit ball when `D.ValidSurvey m`
and `U.IsOrthonormalCols`. -/
theorem norm_surrogateDataset_features_le_one {q k r : ℕ} {m : Fin q → ℕ}
    {U : Matrix (Fin (surveyDim m)) (Fin r) ℝ} (hU : U.IsOrthonormalCols)
    {D : LabeledDataset (surveyDim m) k} (hD : D.ValidSurvey m) (j : Fin D.size) :
    ‖WithLp.toLp 2 ((surrogateDataset m U D).features j)‖ ≤ 1 :=
  norm_latentEmbed_le_one hU (hD j)

/-! ### Section 7: Gram Spectrum Equivalence and `cor:rho_from_gram` -/

/-- `G := Xᵀ * X` is symmetric. -/
theorem transpose_mul_isSymm {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℝ) : (Xᵀ * X).IsSymm := by
  ext i j; simp [Matrix.mul_apply, mul_comm]

/-- `G := Xᵀ * X` is positive semidefinite (`prop:gram_spectrum_equivalence`, (1)). -/
theorem transpose_mul_posSemidef {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℝ) :
    (Xᵀ * X).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self X

/-- Proposition `prop:gram_spectrum_equivalence` (1): `G = Xᵀ * X` and `A = X * Xᵀ` have the exact
same multiset of nonzero eigenvalues (counting algebraic multiplicities). -/
theorem filter_map_eigenvalues_transpose_mul_self {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℝ) :
    (Finset.univ.val.map (transpose_mul_posSemidef X).isHermitian.eigenvalues).filter (· ≠ 0) =
      (Finset.univ.val.map (mul_transpose_posSemidef X).isHermitian.eigenvalues).filter
        (· ≠ 0) := by
  have hG : (transpose_mul_posSemidef X).isHermitian.eigenvalues =
      (Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues := by
    rw [Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff]
    simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hA : (mul_transpose_posSemidef X).isHermitian.eigenvalues =
      (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues := by
    rw [Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff]
    simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hG, hA]
  exact Matrix.filter_map_eigenvalues_conjTranspose_mul_self X

private theorem map_eigenvalues_eq_map_eigenvalues₀ {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) :
    Finset.univ.val.map hM.eigenvalues = Finset.univ.val.map hM.eigenvalues₀ := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  rw [← congrArg Finset.val (Finset.map_univ_equiv e), Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ ↦ hM.eigenvalues_apply_equivOfCardEq i

private theorem list_ofFn_eigenvalues₀_of_charpoly {a b : ℕ}
    {A : Matrix (Fin a) (Fin a) ℝ} {B : Matrix (Fin b) (Fin b) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hchar : A.charpoly = Polynomial.X ^ (Fintype.card (Fin a) - Fintype.card (Fin b)) *
      B.charpoly) :
    List.ofFn hA.isHermitian.eigenvalues₀ =
      List.ofFn hB.isHermitian.eigenvalues₀ ++ List.replicate (a - b) (0 : ℝ) := by
  have hmap := hA.isHermitian.map_eigenvalues_of_charpoly_eq_X_pow_mul hB.isHermitian hchar
  rw [map_eigenvalues_eq_map_eigenvalues₀ hA.isHermitian,
    map_eigenvalues_eq_map_eigenvalues₀ hB.isHermitian] at hmap
  have hperm : List.Perm (List.ofFn hA.isHermitian.eigenvalues₀)
      (List.ofFn hB.isHermitian.eigenvalues₀ ++ List.replicate (a - b) (0 : ℝ)) := by
    rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, Multiset.coe_replicate,
      List.ofFn_eq_map, ← Multiset.map_coe, List.ofFn_eq_map, ← Multiset.map_coe]
    simpa [Fin.univ_def, Fintype.card_fin, add_comm] using hmap
  have hp1 : List.Pairwise (· ≥ ·) (List.ofFn hA.isHermitian.eigenvalues₀) :=
    List.pairwise_ofFn.mpr fun _ _ hij ↦ hA.isHermitian.eigenvalues₀_antitone hij.le
  have hp2 : List.Pairwise (· ≥ ·)
      (List.ofFn hB.isHermitian.eigenvalues₀ ++ List.replicate (a - b) (0 : ℝ)) := by
    refine List.pairwise_append.mpr ⟨
      List.pairwise_ofFn.mpr fun _ _ hij ↦ hB.isHermitian.eigenvalues₀_antitone hij.le,
      List.pairwise_replicate.mpr (Or.inr le_rfl), fun x hx y hy ↦ ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    rw [(List.mem_replicate.mp hy).2]
    exact hB.eigenvalues₀_nonneg i
  exact hperm.eq_of_pairwise' hp1 hp2

/-- Sorted-eigenvalue list characterization for `k ≤ d`: descending eigenvalues of `X Xᵀ` equal
those of `Xᵀ X` followed by `d - k` zeros. -/
theorem list_ofFn_eigenvalues₀_mul_transpose_of_le {d k : ℕ}
    (X : Matrix (Fin d) (Fin k) ℝ) (hle : k ≤ d) :
    List.ofFn (mul_transpose_posSemidef X).isHermitian.eigenvalues₀ =
      List.ofFn (transpose_mul_posSemidef X).isHermitian.eigenvalues₀ ++
        List.replicate (d - k) (0 : ℝ) :=
  list_ofFn_eigenvalues₀_of_charpoly (mul_transpose_posSemidef X) (transpose_mul_posSemidef X)
    (Matrix.charpoly_mul_comm_of_le X Xᵀ (by simpa using hle))

/-- Sorted-eigenvalue list characterization for `d ≤ k`: descending eigenvalues of `Xᵀ X` equal
those of `X Xᵀ` followed by `k - d` zeros. -/
theorem list_ofFn_eigenvalues₀_transpose_mul_of_le {d k : ℕ}
    (X : Matrix (Fin d) (Fin k) ℝ) (hle : d ≤ k) :
    List.ofFn (transpose_mul_posSemidef X).isHermitian.eigenvalues₀ =
      List.ofFn (mul_transpose_posSemidef X).isHermitian.eigenvalues₀ ++
        List.replicate (k - d) (0 : ℝ) :=
  list_ofFn_eigenvalues₀_of_charpoly (transpose_mul_posSemidef X) (mul_transpose_posSemidef X)
    (Matrix.charpoly_mul_comm_of_le Xᵀ X (by simpa using hle))

/-- Top `min d k` sorted eigenvalues of `A = X Xᵀ` and `G = Xᵀ X` coincide identically. -/
theorem sortedEigenvalue_mul_transpose_eq_transpose_mul {d k : ℕ}
    (X : Matrix (Fin d) (Fin k) ℝ) {i : ℕ} (hi : i < min d k) :
    sortedEigenvalue (mul_transpose_posSemidef X).isHermitian
        ⟨i, lt_of_lt_of_le hi (min_le_left _ _)⟩ =
      sortedEigenvalue (transpose_mul_posSemidef X).isHermitian
        ⟨i, lt_of_lt_of_le hi (min_le_right _ _)⟩ := by
  have hd : i < d := lt_of_lt_of_le hi (min_le_left _ _)
  have hk : i < k := lt_of_lt_of_le hi (min_le_right _ _)
  have hgetFn : ∀ {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) (hn : i < n),
      (List.ofFn hM.eigenvalues₀)[i]? = some (sortedEigenvalue hM ⟨i, hn⟩) := by
    intro n M hM hn
    rw [List.getElem?_eq_getElem (by simpa [Fintype.card_fin] using hn), List.getElem_ofFn,
      sortedEigenvalue_def]
    exact congrArg (fun p ↦ some (hM.eigenvalues₀ p)) (Fin.ext rfl)
  rcases le_total k d with hle | hle
  · have hget := congrArg (fun l : List ℝ ↦ l[i]?)
      (list_ofFn_eigenvalues₀_mul_transpose_of_le X hle)
    rw [hgetFn _ hd, List.getElem?_append_left (by simpa [Fintype.card_fin] using hk),
      hgetFn _ hk] at hget
    exact Option.some.inj hget
  · have hget := congrArg (fun l : List ℝ ↦ l[i]?)
      (list_ofFn_eigenvalues₀_transpose_mul_of_le X hle)
    rw [hgetFn _ hk, List.getElem?_append_left (by simpa [Fintype.card_fin] using hd),
      hgetFn _ hd] at hget
    exact (Option.some.inj hget).symm

/-- Proposition `prop:gram_spectrum_equivalence` (1, rank chain):
`rank(X Xᵀ) = rank(Xᵀ X) = rank(X) ≤ k`. -/
theorem rank_mul_transpose_eq_rank_transpose_mul {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℝ) :
    (X * Xᵀ).rank = (Xᵀ * X).rank ∧ (Xᵀ * X).rank = X.rank ∧ X.rank ≤ k := by
  have hG : (Xᵀ * X).rank = X.rank := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.rank_conjTranspose_mul_self X
  have hA : (X * Xᵀ).rank = X.rank := by
    have h1 : (Xᵀᴴ * Xᵀ).rank = Xᵀ.rank := Matrix.rank_conjTranspose_mul_self Xᵀ
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      Matrix.rank_transpose] using h1
  exact ⟨hA.trans hG.symm, hG,
    by simpa only [Fintype.card_fin] using Matrix.rank_le_card_width X⟩

/-- Proposition `prop:gram_spectrum_equivalence` (2, eigenvector equation):
if `(Xᵀ * X) *ᵥ v = μ • v`, then `(X * Xᵀ) *ᵥ (X *ᵥ v) = μ • (X *ᵥ v)`. -/
theorem mul_transpose_mulVec_of_gram_eigenvector {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℝ)
    {v : Fin k → ℝ} {μ : ℝ} (hv : (Xᵀ * X) *ᵥ v = μ • v) :
    (X * Xᵀ) *ᵥ (X *ᵥ v) = μ • (X *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc X Xᵀ X, ← Matrix.mulVec_mulVec, hv,
    Matrix.mulVec_smul]

/-- Proposition `prop:gram_spectrum_equivalence` (2, orthogonality preservation):
if `(Xᵀ * X) *ᵥ v₁ = μ • v₁`, then `(X *ᵥ v₁) ⬝ᵥ (X *ᵥ v₂) = μ * (v₁ ⬝ᵥ v₂)`. -/
theorem dotProduct_mulVec_of_gram_eigenvector {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℝ)
    {v₁ v₂ : Fin k → ℝ} {μ : ℝ} (hv₁ : (Xᵀ * X) *ᵥ v₁ = μ • v₁) :
    (X *ᵥ v₁) ⬝ᵥ (X *ᵥ v₂) = μ * (v₁ ⬝ᵥ v₂) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hv₁,
    smul_dotProduct, smul_eq_mul]

/-- Proposition `prop:gram_spectrum_equivalence` (2, norm identity):
if `(Xᵀ * X) *ᵥ v = μ • v`, then `‖X *ᵥ v‖₂² = μ * ‖v‖₂²`. -/
theorem norm_sq_mulVec_of_gram_eigenvector {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℝ)
    {v : Fin k → ℝ} {μ : ℝ} (hv : (Xᵀ * X) *ᵥ v = μ • v) :
    ‖WithLp.toLp 2 (X *ᵥ v)‖ ^ 2 = μ * ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [norm_sq_toLp_eq_dot, norm_sq_toLp_eq_dot]
  exact dotProduct_mulVec_of_gram_eigenvector X hv

/-- Proposition `prop:gram_spectrum_equivalence` (2, nonvanishing):
if `(Xᵀ * X) *ᵥ v = μ • v` with `0 < μ` and `v ≠ 0`, then `X *ᵥ v ≠ 0`. -/
theorem mulVec_ne_zero_of_gram_eigenvector {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℝ)
    {v : Fin k → ℝ} {μ : ℝ} (hv : (Xᵀ * X) *ᵥ v = μ • v) (hμ : 0 < μ) (hv0 : v ≠ 0) :
    X *ᵥ v ≠ 0 := by
  intro hzero
  have hsq := norm_sq_mulVec_of_gram_eigenvector X hv
  have hv_toLp : WithLp.toLp 2 v ≠ 0 := fun h ↦ hv0 (congrArg WithLp.ofLp h)
  have hpos : 0 < μ * ‖WithLp.toLp 2 v‖ ^ 2 :=
    mul_pos hμ (sq_pos_of_pos (norm_pos_iff.mpr hv_toLp))
  have h0 : WithLp.toLp 2 (X *ᵥ v) = 0 := by rw [hzero]; rfl
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  linarith

/-- Proposition `prop:gram_spectrum_equivalence` (3, backward eigenvector equation):
if `(X * Xᵀ) *ᵥ u = μ • u`, then `(Xᵀ * X) *ᵥ (Xᵀ *ᵥ u) = μ • (Xᵀ *ᵥ u)`. -/
theorem transpose_mul_mulVec_of_eigenvector {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℝ)
    {u : Fin d → ℝ} {μ : ℝ} (hu : (X * Xᵀ) *ᵥ u = μ • u) :
    (Xᵀ * X) *ᵥ (Xᵀ *ᵥ u) = μ • (Xᵀ *ᵥ u) := by
  simpa only [Matrix.transpose_transpose] using mul_transpose_mulVec_of_gram_eigenvector Xᵀ hu

/-- Proposition `prop:gram_spectrum_equivalence` (3, norm identity):
if `(X * Xᵀ) *ᵥ u = μ • u`, then `‖Xᵀ *ᵥ u‖₂² = μ * ‖u‖₂²`. -/
theorem norm_sq_transpose_mulVec_of_eigenvector {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℝ)
    {u : Fin d → ℝ} {μ : ℝ} (hu : (X * Xᵀ) *ᵥ u = μ • u) :
    ‖WithLp.toLp 2 (Xᵀ *ᵥ u)‖ ^ 2 = μ * ‖WithLp.toLp 2 u‖ ^ 2 := by
  simpa only [Matrix.transpose_transpose] using norm_sq_mulVec_of_gram_eigenvector Xᵀ hu

/-- Proposition `prop:gram_spectrum_equivalence` (3, nonvanishing):
if `(X * Xᵀ) *ᵥ u = μ • u` with `0 < μ` and `u ≠ 0`, then `Xᵀ *ᵥ u ≠ 0`. -/
theorem transpose_mulVec_ne_zero_of_eigenvector {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℝ)
    {u : Fin d → ℝ} {μ : ℝ} (hu : (X * Xᵀ) *ᵥ u = μ • u) (hμ : 0 < μ) (hu0 : u ≠ 0) :
    Xᵀ *ᵥ u ≠ 0 := by
  simpa only [Matrix.transpose_transpose] using mulVec_ne_zero_of_gram_eigenvector Xᵀ hu hμ hu0

/-- Corollary `cor:rho_from_gram`: lifting a unit-norm positive eigenpair `(μ, v)` of
`G = Xᵀ * X` to a unit-norm positive eigenpair of `ρ = densityMatrix X`. -/
theorem densityMatrix_eigenpair_of_gram {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℝ)
    {v : Fin k → ℝ} {μ : ℝ} (hv : (Xᵀ * X) *ᵥ v = μ • v) (hμ : 0 < μ)
    (hv_norm : ‖WithLp.toLp 2 v‖ = 1) :
    let σ := μ / (X * Xᵀ).trace
    let u := (Real.sqrt μ)⁻¹ • (X *ᵥ v)
    0 < (X * Xᵀ).trace ∧ 0 < σ ∧ densityMatrix X *ᵥ u = σ • u ∧ ‖WithLp.toLp 2 u‖ = 1 := by
  intro σ u
  have hsq : ‖WithLp.toLp 2 (X *ᵥ v)‖ ^ 2 = μ := by
    rw [norm_sq_mulVec_of_gram_eigenvector X hv, hv_norm, one_pow, mul_one]
  have hXne : X ≠ 0 := fun h0 ↦ by
    have hzero : WithLp.toLp 2 (X *ᵥ v) = 0 := by rw [h0, Matrix.zero_mulVec]; rfl
    rw [hzero, norm_zero, zero_pow two_ne_zero] at hsq; linarith
  have htr : 0 < (X * Xᵀ).trace := trace_mul_transpose_pos hXne
  have heig : densityMatrix X *ᵥ u = σ • u := by
    calc densityMatrix X *ᵥ u
        = (X * Xᵀ).trace⁻¹ • ((X * Xᵀ) *ᵥ ((Real.sqrt μ)⁻¹ • (X *ᵥ v))) := by
            rw [densityMatrix_def, Matrix.smul_mulVec]
      _ = (X * Xᵀ).trace⁻¹ • ((Real.sqrt μ)⁻¹ • (μ • (X *ᵥ v))) := by
            rw [Matrix.mulVec_smul, mul_transpose_mulVec_of_gram_eigenvector X hv]
      _ = σ • u := by simp only [σ, u, smul_smul, div_eq_inv_mul]; congr 1; ring
  have hunorm : ‖WithLp.toLp 2 u‖ = 1 := by
    have hu_sq : ‖WithLp.toLp 2 u‖ ^ 2 = 1 := by
      have htoLp : WithLp.toLp 2 u = (Real.sqrt μ)⁻¹ • WithLp.toLp 2 (X *ᵥ v) := rfl
      rw [htoLp, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt hμ.le, hsq, inv_mul_cancel₀ hμ.ne']
    nlinarith [norm_nonneg (WithLp.toLp 2 u)]
  exact ⟨htr, div_pos hμ htr, heig, hunorm⟩

/-- Orthonormal-family form of `cor:rho_from_gram`. -/
theorem densityMatrix_orthonormal_family_of_gram {d k s : ℕ} (X : Matrix (Fin d) (Fin k) ℝ)
    {V : Fin s → (Fin k → ℝ)} {μ : Fin s → ℝ}
    (hV_orth : ∀ i j : Fin s, V i ⬝ᵥ V j = if i = j then 1 else 0)
    (hV_eig : ∀ i : Fin s, (Xᵀ * X) *ᵥ V i = μ i • V i) (hμ : ∀ i : Fin s, 0 < μ i) :
    let u : Fin s → (Fin d → ℝ) := fun i ↦ (Real.sqrt (μ i))⁻¹ • (X *ᵥ V i)
    (∀ i j : Fin s, u i ⬝ᵥ u j = if i = j then 1 else 0) ∧
      (∀ i : Fin s, densityMatrix X *ᵥ u i = (μ i / (X * Xᵀ).trace) • u i) := by
  intro u
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · simp only [u, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_mulVec_of_gram_eigenvector X (hV_eig i), hV_orth i j]
    split_ifs with hij
    · subst hij
      rw [mul_one, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (hμ i).le, inv_mul_cancel₀ (hμ i).ne']
    · ring
  · have hV_norm : ‖WithLp.toLp 2 (V i)‖ = 1 := by
      have hsq : ‖WithLp.toLp 2 (V i)‖ ^ 2 = 1 := by
        rw [norm_sq_toLp_eq_dot]; simpa using hV_orth i i
      nlinarith [norm_nonneg (WithLp.toLp 2 (V i))]
    exact (densityMatrix_eigenpair_of_gram X (hV_eig i) (hμ i) hV_norm).2.2.1

/-- Matrix Gram-lifted basis `U_s := X * V_s * Λ_s^{-1/2}` (`L1476`). -/
noncomputable def gramLiftBasis {d k s : ℕ} (X : Matrix (Fin d) (Fin k) ℝ)
    (V : Matrix (Fin k) (Fin s) ℝ) (μ : Fin s → ℝ) : Matrix (Fin d) (Fin s) ℝ :=
  X * V * Matrix.diagonal (fun i ↦ (Real.sqrt (μ i))⁻¹)

/-- Unfolding lemma for `gramLiftBasis`. -/
theorem gramLiftBasis_def {d k s : ℕ} (X : Matrix (Fin d) (Fin k) ℝ)
    (V : Matrix (Fin k) (Fin s) ℝ) (μ : Fin s → ℝ) :
    gramLiftBasis X V μ = X * V * Matrix.diagonal (fun i ↦ (Real.sqrt (μ i))⁻¹) := rfl

/-- Entrywise evaluation of `gramLiftBasis`. -/
@[simp, grind =]
theorem gramLiftBasis_apply {d k s : ℕ} (X : Matrix (Fin d) (Fin k) ℝ)
    (V : Matrix (Fin k) (Fin s) ℝ) (μ : Fin s → ℝ) (i : Fin d) (j : Fin s) :
    gramLiftBasis X V μ i j = (X * V) i j * (Real.sqrt (μ j))⁻¹ := by simp [gramLiftBasis]

/-- `gramLiftBasis X V μ` has orthonormal columns. -/
theorem gramLiftBasis_isOrthonormalCols {d k s : ℕ} (X : Matrix (Fin d) (Fin k) ℝ)
    {V : Matrix (Fin k) (Fin s) ℝ} {μ : Fin s → ℝ} (hV : V.IsOrthonormalCols)
    (heig : (Xᵀ * X) * V = V * Matrix.diagonal μ) (hμ : ∀ i : Fin s, 0 < μ i) :
    (gramLiftBasis X V μ).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, gramLiftBasis_def]
  have h1 : (X * V * Matrix.diagonal (fun i ↦ (Real.sqrt (μ i))⁻¹))ᵀ *
      (X * V * Matrix.diagonal (fun i ↦ (Real.sqrt (μ i))⁻¹)) =
      Matrix.diagonal (fun i ↦ (Real.sqrt (μ i))⁻¹) * (Vᵀ * ((Xᵀ * X) * V)) *
        Matrix.diagonal (fun i ↦ (Real.sqrt (μ i))⁻¹) := by
    simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  rw [h1, heig, ← Matrix.mul_assoc Vᵀ V, Matrix.isOrthonormalCols_iff.mp hV, Matrix.one_mul,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij
    rw [mul_right_comm, ← sq, inv_pow, Real.sq_sqrt (hμ i).le, inv_mul_cancel₀ (hμ i).ne']
  · rfl

/-- `gramLiftBasis X V μ` satisfies `(X * Xᵀ) * U = U * diag μ` and
`ρ * U = U * diag (μ / tr)`. -/
theorem densityMatrix_mul_gramLiftBasis {d k s : ℕ} (X : Matrix (Fin d) (Fin k) ℝ)
    {V : Matrix (Fin k) (Fin s) ℝ} {μ : Fin s → ℝ}
    (heig : (Xᵀ * X) * V = V * Matrix.diagonal μ) :
    (X * Xᵀ) * gramLiftBasis X V μ = gramLiftBasis X V μ * Matrix.diagonal μ ∧
      densityMatrix X * gramLiftBasis X V μ =
        gramLiftBasis X V μ * Matrix.diagonal (fun i ↦ μ i / (X * Xᵀ).trace) := by
  have hA : (X * Xᵀ) * gramLiftBasis X V μ = gramLiftBasis X V μ * Matrix.diagonal μ := by
    rw [gramLiftBasis_def]
    calc
      (X * Xᵀ) * (X * V * Matrix.diagonal (fun i ↦ (Real.sqrt (μ i))⁻¹))
        = X * ((Xᵀ * X) * V) * Matrix.diagonal (fun i ↦ (Real.sqrt (μ i))⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = X * V * (Matrix.diagonal μ * Matrix.diagonal (fun i ↦ (Real.sqrt (μ i))⁻¹)) := by
          rw [heig]; simp only [Matrix.mul_assoc]
      _ = X * V * (Matrix.diagonal (fun i ↦ (Real.sqrt (μ i))⁻¹) * Matrix.diagonal μ) := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          congr 2; ext i; exact mul_comm _ _
      _ = X * V * Matrix.diagonal (fun i ↦ (Real.sqrt (μ i))⁻¹) * Matrix.diagonal μ := by
          simp only [Matrix.mul_assoc]
  refine ⟨hA, ?_⟩
  rw [densityMatrix_def, Matrix.smul_mul, hA, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
  congr 2; ext i; simp [div_eq_inv_mul]

/-- Spectral reconstruction `X * Xᵀ = U_s * Λ_s * U_sᵀ` (`L1478`) whenever `G = V_s * Λ_s * V_sᵀ`.
-/
theorem mul_transpose_eq_gramLiftBasis_recon {d k s : ℕ} (X : Matrix (Fin d) (Fin k) ℝ)
    {V : Matrix (Fin k) (Fin s) ℝ} {μ : Fin s → ℝ} (hV : V.IsOrthonormalCols)
    (hG : Xᵀ * X = V * Matrix.diagonal μ * Vᵀ) (hμ : ∀ i : Fin s, 0 < μ i) :
    X * Xᵀ = gramLiftBasis X V μ * Matrix.diagonal μ * (gramLiftBasis X V μ)ᵀ := by
  let P : Matrix (Fin k) (Fin k) ℝ := V * Vᵀ
  let R : Matrix (Fin d) (Fin k) ℝ := X * (1 - P)
  have h1PV : (1 - P) * V = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, show P * V = V * (Vᵀ * V) from Matrix.mul_assoc V Vᵀ V,
      Matrix.isOrthonormalCols_iff.mp hV, Matrix.mul_one, sub_self]
  have hRTR : Rᵀ * R = 0 := by
    have hPt : (1 - P)ᵀ = 1 - P := by simp [P, Matrix.transpose_sub, Matrix.transpose_mul]
    calc Rᵀ * R = (1 - P) * (Xᵀ * X) * (1 - P) := by
          simp only [R, Matrix.transpose_mul, hPt, Matrix.mul_assoc]
      _ = (1 - P) * V * Matrix.diagonal μ * Vᵀ * (1 - P) := by
          rw [hG]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h1PV]; simp
  have hR0 : R = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp <| by
    simp [Matrix.conjTranspose_eq_transpose_of_trivial, hRTR]
  have hXP : X = X * V * Vᵀ := sub_eq_zero.mp <| by
    simpa only [R, P, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc] using hR0
  have hdiag : Matrix.diagonal (fun i ↦ (Real.sqrt (μ i))⁻¹) * Matrix.diagonal μ *
      Matrix.diagonal (fun i ↦ (Real.sqrt (μ i))⁻¹) =
      Matrix.diagonal (fun _ : Fin s ↦ (1 : ℝ)) := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; rw [mul_right_comm, ← sq, inv_pow, Real.sq_sqrt (hμ i).le,
      inv_mul_cancel₀ (hμ i).ne']
  rw [gramLiftBasis_def]
  calc
    X * Xᵀ = (X * V * Vᵀ) * (X * V * Vᵀ)ᵀ := by conv_lhs => rw [hXP]
    _ = X * V * (Vᵀ * V) * Vᵀ * Xᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = X * V * Matrix.diagonal (fun _ : Fin s ↦ (1 : ℝ)) * Vᵀ * Xᵀ := by
        rw [Matrix.isOrthonormalCols_iff.mp hV, Matrix.diagonal_one, Matrix.mul_one]
    _ = X * V * Matrix.diagonal (fun i ↦ (Real.sqrt (μ i))⁻¹) * Matrix.diagonal μ *
        (X * V * Matrix.diagonal (fun i ↦ (Real.sqrt (μ i))⁻¹))ᵀ := by
        rw [← hdiag]
        simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-! ### Section 7.1: Algorithm `alg:dmm` Pipeline and Gram Route -/

/-- Amplitude matrix `X := √F` of dataset `D` (`alg:dmm`, Line 4). -/
noncomputable def dmmAmplitudeMatrix {d k : ℕ} (D : LabeledDataset d k) :
    Matrix (Fin d) (Fin k) ℝ :=
  amplitudeMatrix (freqMatrix D)

/-- Unfolding lemma for `dmmAmplitudeMatrix`. -/
theorem dmmAmplitudeMatrix_def {d k : ℕ} (D : LabeledDataset d k) :
    dmmAmplitudeMatrix D = amplitudeMatrix (freqMatrix D) := rfl

/-- Gram matrix `G := Xᵀ * X ∈ ℝ^{k × k}` of dataset `D`. -/
noncomputable def dmmGramMatrix {d k : ℕ} (D : LabeledDataset d k) : Matrix (Fin k) (Fin k) ℝ :=
  (dmmAmplitudeMatrix D)ᵀ * dmmAmplitudeMatrix D

/-- Unfolding lemma for `dmmGramMatrix`. -/
theorem dmmGramMatrix_def {d k : ℕ} (D : LabeledDataset d k) :
    dmmGramMatrix D = (dmmAmplitudeMatrix D)ᵀ * dmmAmplitudeMatrix D := rfl

/-- Canonical top-`r` eigenvectors `U_r ∈ ℝ^{d × r}` of `datasetDensityMatrix D`. -/
noncomputable def dmmTopEigenvectors {d k : ℕ} (D : LabeledDataset d k)
    (r : ℕ) (hr : r ≤ d) : Matrix (Fin d) (Fin r) ℝ :=
  topEigenvectors (densityMatrix_isHermitian (dmmAmplitudeMatrix D)) r hr

/-- Unfolding lemma for `dmmTopEigenvectors`. -/
theorem dmmTopEigenvectors_def {d k : ℕ} (D : LabeledDataset d k) (r : ℕ) (hr : r ≤ d) :
    dmmTopEigenvectors D r hr =
      topEigenvectors (densityMatrix_isHermitian (dmmAmplitudeMatrix D)) r hr := rfl

/-- `dmmTopEigenvectors D r hr` has orthonormal columns. -/
theorem dmmTopEigenvectors_isOrthonormalCols {d k : ℕ} (D : LabeledDataset d k)
    (r : ℕ) (hr : r ≤ d) : (dmmTopEigenvectors D r hr).IsOrthonormalCols :=
  topEigenvectors_isOrthonormalCols _ r hr

/-- Canonical DMM spectral projection `π_r(x) = U_rᵀ (x / √q)` (`alg:dmm`, Line 7). -/
noncomputable def dmmProjection {q k : ℕ} (m : Fin q → ℕ) (D : LabeledDataset (surveyDim m) k)
    (r : ℕ) (hr : r ≤ surveyDim m) (x : Fin (surveyDim m) → ℝ) : Fin r → ℝ :=
  latentEmbed m (dmmTopEigenvectors D r hr) x

/-- Unfolding lemma for `dmmProjection`. -/
theorem dmmProjection_def {q k : ℕ} (m : Fin q → ℕ) (D : LabeledDataset (surveyDim m) k)
    (r : ℕ) (hr : r ≤ surveyDim m) (x : Fin (surveyDim m) → ℝ) :
    dmmProjection m D r hr x = latentEmbed m (dmmTopEigenvectors D r hr) x := rfl

/-- Support constraint for `dmmProjection`: `x ∈ surveyConcatSpace m` implies `‖π_r(x)‖₂ ≤ 1`. -/
theorem norm_dmmProjection_le_one {q k : ℕ} {m : Fin q → ℕ}
    (D : LabeledDataset (surveyDim m) k) (r : ℕ) (hr : r ≤ surveyDim m)
    {x : Fin (surveyDim m) → ℝ} (hx : x ∈ surveyConcatSpace m) :
    ‖WithLp.toLp 2 (dmmProjection m D r hr x)‖ ≤ 1 :=
  norm_latentEmbed_le_one (dmmTopEigenvectors_isOrthonormalCols D r hr) hx

/-- Top-`r` eigenvectors of `datasetDensityMatrix D` via `G = Xᵀ X` for `r ≤ X.rank`. -/
noncomputable def dmmGramTopEigenvectors {d k : ℕ} (D : LabeledDataset d k) (r : ℕ)
    (hr : r ≤ (dmmAmplitudeMatrix D).rank) : Matrix (Fin d) (Fin r) ℝ :=
  let X := dmmAmplitudeMatrix D
  let hrk : r ≤ k := hr.trans (rank_mul_transpose_eq_rank_transpose_mul X).2.2
  let hG := (transpose_mul_posSemidef X).isHermitian
  gramLiftBasis X (topEigenvectors hG r hrk)
    (fun j ↦ sortedEigenvalue hG ⟨j.1, lt_of_lt_of_le j.2 hrk⟩)

/-- `dmmGramTopEigenvectors D r hr` has orthonormal columns and diagonalizes
`datasetDensityMatrix D`. -/
theorem dmmGramTopEigenvectors_props {d k : ℕ} (D : LabeledDataset d k) (r : ℕ)
    (hr : r ≤ (dmmAmplitudeMatrix D).rank) :
    let X := dmmAmplitudeMatrix D
    let hrk : r ≤ k := hr.trans (rank_mul_transpose_eq_rank_transpose_mul X).2.2
    let hG := (transpose_mul_posSemidef X).isHermitian
    let μ : Fin r → ℝ := fun j ↦ sortedEigenvalue hG ⟨j.1, lt_of_lt_of_le j.2 hrk⟩
    (dmmGramTopEigenvectors D r hr).IsOrthonormalCols ∧ (∀ j : Fin r, 0 < μ j) ∧
      datasetDensityMatrix D * dmmGramTopEigenvectors D r hr =
        dmmGramTopEigenvectors D r hr * Matrix.diagonal (fun j ↦ μ j / (X * Xᵀ).trace) := by
  intro X hrk hG μ
  have hrG : r ≤ (Xᵀ * X).rank := by
    rw [(rank_mul_transpose_eq_rank_transpose_mul X).2.1]; exact hr
  have hμ : ∀ j : Fin r, 0 < μ j := fun j ↦
    (sortedEigenvalue_pos_iff_lt_rank (transpose_mul_posSemidef X) _).mpr (lt_of_lt_of_le j.2 hrG)
  have heig := mul_topEigenvectors hG r hrk
  refine ⟨gramLiftBasis_isOrthonormalCols X (topEigenvectors_isOrthonormalCols hG r hrk) heig hμ,
    hμ, ?_⟩
  rw [datasetDensityMatrix_def, ← dmmAmplitudeMatrix_def]
  exact (densityMatrix_mul_gramLiftBasis X heig).2

/-! ### Section 7.3: Sparsity Counts and Computational Complexity Identities -/

/-- Number of nonzero entries `nnz(x)` of a vector `x : Fin d → ℝ`. -/
noncomputable def vecNnz {d : ℕ} (x : Fin d → ℝ) : ℕ :=
  Nat.card {i : Fin d // x i ≠ 0}

/-- Unfolding lemma for `vecNnz`. -/
theorem vecNnz_def {d : ℕ} (x : Fin d → ℝ) : vecNnz x = Nat.card {i : Fin d // x i ≠ 0} := rfl

/-- Number of nonzero entries `nnz(M)` of a matrix `M : Matrix (Fin d) (Fin k) ℝ`. -/
noncomputable def matrixNnz {d k : ℕ} (M : Matrix (Fin d) (Fin k) ℝ) : ℕ :=
  Nat.card {p : Fin d × Fin k // M p.1 p.2 ≠ 0}

/-- Unfolding lemma for `matrixNnz`. -/
theorem matrixNnz_def {d k : ℕ} (M : Matrix (Fin d) (Fin k) ℝ) :
    matrixNnz M = Nat.card {p : Fin d × Fin k // M p.1 p.2 ≠ 0} := rfl

/-- Dense upper bound `nnz(x) ≤ d`. -/
theorem vecNnz_le {d : ℕ} (x : Fin d → ℝ) : vecNnz x ≤ d := by
  rw [vecNnz_def, Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin d)

/-- Dense upper bound `nnz(M) ≤ d * k`. -/
theorem matrixNnz_le {d k : ℕ} (M : Matrix (Fin d) (Fin k) ℝ) : matrixNnz M ≤ d * k := by
  rw [matrixNnz_def, Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype_le _).trans_eq (by simp [Fintype.card_prod])

/-- Every `x ∈ surveyConcatSpace m` has exactly one active modality per question block:
`nnz(x) = q`. -/
theorem vecNnz_surveyConcatSpace {q : ℕ} {m : Fin q → ℕ}
    {x : Fin (surveyDim m) → ℝ} (hx : x ∈ surveyConcatSpace m) : vecNnz x = q := by
  obtain ⟨h01, hblock⟩ := (mem_surveyConcatSpace_iff x).mp hx
  have hex_uniq : ∀ i : Fin q, ∃! j : Fin (m i), x (surveyIndexEquiv m ⟨i, j⟩) ≠ 0 := by
    intro i
    obtain ⟨j, hj⟩ : ∃ j : Fin (m i), x (surveyIndexEquiv m ⟨i, j⟩) ≠ 0 := by
      by_contra hnone; push Not at hnone
      have hs := hblock i; rw [Finset.sum_eq_zero fun j _ ↦ hnone j] at hs; exact zero_ne_one hs
    refine ⟨j, hj, fun j' hj' ↦ by_contra fun hne ↦ ?_⟩
    have hxj := (h01 (surveyIndexEquiv m ⟨i, j⟩)).resolve_left hj
    have hxj' := (h01 (surveyIndexEquiv m ⟨i, j'⟩)).resolve_left hj'
    have hnonneg : ∀ k ∈ Finset.univ, 0 ≤ x (surveyIndexEquiv m ⟨i, k⟩) := fun k _ ↦ by
      rcases h01 (surveyIndexEquiv m ⟨i, k⟩) with h | h <;> linarith
    have hadd := Finset.add_sum_erase Finset.univ
      (fun k ↦ x (surveyIndexEquiv m ⟨i, k⟩)) (Finset.mem_univ j)
    have hle := Finset.single_le_sum (fun k hk ↦ hnonneg k (Finset.mem_of_mem_erase hk))
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j'⟩)
    linarith [hblock i]
  let equiv : {idx : Fin (surveyDim m) // x idx ≠ 0} ≃ Fin q :=
    { toFun := fun p ↦ ((surveyIndexEquiv m).symm p.1).1
      invFun := fun i ↦
        ⟨surveyIndexEquiv m ⟨i, Classical.choose (hex_uniq i)⟩,
          (Classical.choose_spec (hex_uniq i)).1⟩
      left_inv := fun p ↦ Subtype.ext <| by
        set s := (surveyIndexEquiv m).symm p.1
        have hp_eq : surveyIndexEquiv m s = p.1 := (surveyIndexEquiv m).apply_symm_apply p.1
        have hs_ne : x (surveyIndexEquiv m ⟨s.1, s.2⟩) ≠ 0 := by simpa [hp_eq] using p.2
        have huniq := (Classical.choose_spec (hex_uniq s.1)).2 s.2 hs_ne
        change surveyIndexEquiv m ⟨s.1, Classical.choose (hex_uniq s.1)⟩ = p.1
        rw [← huniq, ← hp_eq]
      right_inv := fun i ↦ by
        change ((surveyIndexEquiv m).symm (surveyIndexEquiv m ⟨i, _⟩)).1 = i
        rw [Equiv.symm_apply_apply] }
  rw [vecNnz_def, Nat.card_congr equiv, Nat.card_fin]

/-- Any nonempty `surveyConcatSpace m` guarantees `q ≤ surveyDim m`. -/
theorem le_surveyDim_of_mem_surveyConcatSpace {q : ℕ} {m : Fin q → ℕ}
    {x : Fin (surveyDim m) → ℝ} (hx : x ∈ surveyConcatSpace m) : q ≤ surveyDim m := by
  have h1 := vecNnz_surveyConcatSpace hx; have h2 := vecNnz_le x; omega

/-- Valid survey datasets with `0 < D.size` satisfy `q ≤ surveyDim m`. -/
theorem le_surveyDim_of_validSurvey {q k : ℕ} {m : Fin q → ℕ}
    {D : LabeledDataset (surveyDim m) k} (hD : D.ValidSurvey m) (hn : 0 < D.size) :
    q ≤ surveyDim m :=
  le_surveyDim_of_mem_surveyConcatSpace (hD ⟨0, hn⟩)

/-- Sparse embedding evaluation identity (`subsec:complexity`, Step 4): `spectralCoord U x`
reduces to a sum over the `q` active coordinates of `x ∈ surveyConcatSpace m`. -/
theorem spectralCoord_surveyConcatSpace_eq_sum {q r : ℕ} {m : Fin q → ℕ}
    (U : Matrix (Fin (surveyDim m)) (Fin r) ℝ) {x : Fin (surveyDim m) → ℝ}
    (hx : x ∈ surveyConcatSpace m) :
    ∃ c : (i : Fin q) → Fin (m i), x = surveyVecOfChoices m c ∧
      ∀ l : Fin r, spectralCoord U x l = ∑ i : Fin q, U (surveyIndexEquiv m ⟨i, c i⟩) l := by
  rcases hx with ⟨X, hX, rfl⟩
  have hc : ∀ i : Fin q, ∃ c_i : Fin (m i), X i = oneHot c_i := fun i ↦
    (mem_surveyBlockSpace_iff (X i)).mp ((mem_surveyOutcomeSpace_iff X).mp hX i)
  let c : (i : Fin q) → Fin (m i) := fun i ↦ Classical.choose (hc i)
  have hc_eq : ∀ i : Fin q, X i = oneHot (c i) := fun i ↦ Classical.choose_spec (hc i)
  refine ⟨c, ?_, fun l ↦ ?_⟩
  · ext idx
    set p := (surveyIndexEquiv m).symm idx
    have hidx : idx = surveyIndexEquiv m ⟨p.1, p.2⟩ :=
      ((surveyIndexEquiv m).apply_symm_apply idx).symm
    have h1 : surveyConcat m X idx = surveyConcat m X (surveyIndexEquiv m ⟨p.1, p.2⟩) := by
      rw [← hidx]
    have h2 : surveyVecOfChoices m c idx =
        surveyConcat m (fun i ↦ oneHot (c i)) (surveyIndexEquiv m ⟨p.1, p.2⟩) := by
      rw [← hidx]; rfl
    rw [h1, h2, surveyConcat_apply_equiv, surveyConcat_apply_equiv]
    exact congrFun (hc_eq p.1) p.2
  · rw [spectralCoord_apply, ← (surveyIndexEquiv m).sum_comp, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcol : ∀ y : Fin (m i),
        U (surveyIndexEquiv m ⟨i, y⟩) l * X i y =
          if y = c i then U (surveyIndexEquiv m ⟨i, y⟩) l else 0 := fun y ↦ by
      rw [hc_eq i, oneHot_apply]; split_ifs <;> ring
    simp [hcol]

/-- Frequency matrix sparsity bound (`subsec:complexity`, Step 1–2):
`nnz(freqMatrix D) ≤ q * D.size` for valid survey datasets. -/
theorem matrixNnz_freqMatrix_le {q k : ℕ} {m : Fin q → ℕ}
    {D : LabeledDataset (surveyDim m) k} (hD : D.ValidSurvey m) :
    matrixNnz (freqMatrix D) ≤ q * D.size := by
  classical
  have hex : ∀ p : {p : Fin (surveyDim m) × Fin k // freqMatrix D p.1 p.2 ≠ 0},
      ∃ j : Fin D.size, D.labels j = p.1.2 ∧ D.features j p.1.1 ≠ 0 := by
    rintro ⟨⟨i, y⟩, hne⟩; rw [freqMatrix_apply, freqVector_apply] at hne
    by_contra hnone; push Not at hnone; apply hne
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hlab
    · exact hnone j hlab
    · rfl
  let f : {p : Fin (surveyDim m) × Fin k // freqMatrix D p.1 p.2 ≠ 0} →
      Σ j : Fin D.size, {i : Fin (surveyDim m) // D.features j i ≠ 0} :=
    fun p ↦ ⟨Classical.choose (hex p), ⟨p.1.1, (Classical.choose_spec (hex p)).2⟩⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hj : Classical.choose (hex a) = Classical.choose (hex b) := congrArg Sigma.fst hab
    have hi : a.1.1 = b.1.1 := by
      have h1 : ∀ {j₁ j₂ : Fin D.size} (hjj : j₁ = j₂)
          {x₁ : {i // D.features j₁ i ≠ 0}} {x₂ : {i // D.features j₂ i ≠ 0}},
          HEq x₁ x₂ → x₁.1 = x₂.1 := by
        rintro j₁ _ rfl ⟨_, _⟩ ⟨_, _⟩ h; exact congrArg Subtype.val (eq_of_heq h)
      exact h1 hj (Sigma.ext_iff.mp hab).2
    have hy : a.1.2 = b.1.2 := by
      rw [← (Classical.choose_spec (hex a)).1, ← (Classical.choose_spec (hex b)).1, hj]
    exact Subtype.ext (Prod.ext hi hy)
  calc matrixNnz (freqMatrix D)
      ≤ Nat.card (Σ j : Fin D.size, {i : Fin (surveyDim m) // D.features j i ≠ 0}) :=
        Nat.card_le_card_of_injective f hf_inj
    _ = q * D.size := by
        rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
        have hfeat : ∀ j : Fin D.size,
            Fintype.card {i : Fin (surveyDim m) // D.features j i ≠ 0} = q := fun j ↦ by
          rw [← Nat.card_eq_fintype_card, ← vecNnz_def]; exact vecNnz_surveyConcatSpace (hD j)
        simp [hfeat, mul_comm]

/-- Entrywise square-root preserves sparsity counts on nonnegative frequency matrices. -/
theorem matrixNnz_amplitudeMatrix_freqMatrix {q k : ℕ} {m : Fin q → ℕ}
    {D : LabeledDataset (surveyDim m) k} (hD : D.ValidSurvey m) :
    matrixNnz (amplitudeMatrix (freqMatrix D)) = matrixNnz (freqMatrix D) := by
  rw [matrixNnz_def, matrixNnz_def]
  exact Nat.card_congr <| Equiv.subtypeEquivRight fun p ↦ by
    rw [amplitudeMatrix_apply, ne_eq, ne_eq, Real.sqrt_eq_zero (freqMatrix_nonneg hD p.1 p.2)]

/-- Dense spectral decomposition operation count `d^2 * k + d^3` (`L1465`). -/
def denseSpectralCost (d k : ℕ) : ℕ := d ^ 2 * k + d ^ 3

/-- Gram-route spectral decomposition operation count `d * k^2 + k^3` (`L1483`). -/
def gramSpectralCost (d k : ℕ) : ℕ := d * k ^ 2 + k ^ 3

/-- Total sparse training operation count `n * q + (d * k^2 + k^3) + n * q * r` (`L1515`). -/
def trainingSparseCost (n d q k r : ℕ) : ℕ := n * q + gramSpectralCost d k + n * (q * r)

/-- Total dense training operation count `n * d + (d^2 * k + d^3) + n * d * r`. -/
def trainingDenseCost (n d k r : ℕ) : ℕ := n * d + denseSpectralCost d k + n * (d * r)

/-- Sparse per-query total operation count `q * r + n * r` (`L1517`). -/
def querySparseCost (q n r : ℕ) : ℕ := q * r + n * r

/-- Dense per-query total operation count `d * r + n * r`. -/
def queryDenseCost (d n r : ℕ) : ℕ := d * r + n * r

/-- Gram spectral cost is dominated by dense spectral cost whenever `k ≤ d`. -/
theorem gramSpectralCost_le_dense {d k : ℕ} (hkd : k ≤ d) :
    gramSpectralCost d k ≤ denseSpectralCost d k := by
  rw [gramSpectralCost, denseSpectralCost]
  have h1 : d * k ^ 2 ≤ d ^ 2 * k := by
    calc d * k ^ 2 = (d * k) * k := by ring
      _ ≤ (d * k) * d := Nat.mul_le_mul_left (d * k) hkd
      _ = d ^ 2 * k := by ring
  exact Nat.add_le_add h1 (Nat.pow_le_pow_left hkd 3)

/-- Strict speedup of Gram spectral route whenever `0 < d` and `k < d`. -/
theorem gramSpectralCost_lt_dense_of_lt {d k : ℕ} (hd : 0 < d) (hkd : k < d) :
    gramSpectralCost d k < denseSpectralCost d k := by
  rw [gramSpectralCost, denseSpectralCost]
  have h1 : d * k ^ 2 ≤ d ^ 2 * k := by
    calc d * k ^ 2 = (d * k) * k := by ring
      _ ≤ (d * k) * d := Nat.mul_le_mul_left (d * k) hkd.le
      _ = d ^ 2 * k := by ring
  have h2 : k ^ 3 < d ^ 3 := by
    rw [show k ^ 3 = k ^ 2 * k by ring, show d ^ 3 = d ^ 2 * d by ring]
    exact Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left hkd.le 2) hkd (Nat.pow_pos hd)
  exact Nat.add_lt_add_of_le_of_lt h1 h2

/-- Total sparse training cost is bounded by dense training cost when `q ≤ d` and `k ≤ d`. -/
theorem trainingSparseCost_le_dense (n r : ℕ) {d q k : ℕ} (hqd : q ≤ d) (hkd : k ≤ d) :
    trainingSparseCost n d q k r ≤ trainingDenseCost n d k r := by
  rw [trainingSparseCost, trainingDenseCost]
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left n hqd) (gramSpectralCost_le_dense hkd))
    (Nat.mul_le_mul_left n (Nat.mul_le_mul_right r hqd))

/-- Sparse query cost is bounded by dense query cost whenever `q ≤ d`. -/
theorem querySparseCost_le_dense (n r : ℕ) {q d : ℕ} (hqd : q ≤ d) :
    querySparseCost q n r ≤ queryDenseCost d n r := by
  rw [querySparseCost, queryDenseCost]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right r hqd) (n * r)

/-! ### Joint Non-Vacuity Witness on `sampleWitnessDataset` -/

private theorem sampleWitness_amp_entries :
    (∀ y : Fin 2, dmmAmplitudeMatrix sampleWitnessDataset ⟨0, by decide⟩ y =
      if y = 0 then 1 else 0) ∧
    (∀ y : Fin 2, dmmAmplitudeMatrix sampleWitnessDataset ⟨1, by decide⟩ y =
      if y = 1 then 1 else 0) ∧
    (∀ y : Fin 2, dmmAmplitudeMatrix sampleWitnessDataset ⟨2, by decide⟩ y = 1) ∧
    (∀ y : Fin 2, dmmAmplitudeMatrix sampleWitnessDataset ⟨3, by decide⟩ y = 0) := by
  have hsum2 : ∀ g : Fin sampleWitnessDataset.size → ℝ,
      (∑ j, g j) = g ⟨0, by decide⟩ + g ⟨1, by decide⟩ := fun g ↦ by
    change ∑ j : Fin 2, g j = g ⟨0, by decide⟩ + g ⟨1, by decide⟩
    exact Fin.sum_univ_two g
  have hl0 : sampleWitnessDataset.labels ⟨0, by decide⟩ = 0 := rfl
  have hl1 : sampleWitnessDataset.labels ⟨1, by decide⟩ = 1 := rfl
  let f0 : (i : Fin 2) → Fin (binarySurveyDims i) → ℝ := fun _ ↦ oneHot (0 : Fin 2)
  let f1 : (i : Fin 2) → Fin (binarySurveyDims i) → ℝ := fun i ↦
    oneHot (match i with | ⟨0, _⟩ => (1 : Fin 2) | ⟨1, _⟩ => (0 : Fin 2))
  have hi0 : (⟨0, by decide⟩ : Fin (surveyDim binarySurveyDims)) =
      surveyIndexEquiv binarySurveyDims ⟨0, ⟨0, by decide⟩⟩ := rfl
  have hi1 : (⟨1, by decide⟩ : Fin (surveyDim binarySurveyDims)) =
      surveyIndexEquiv binarySurveyDims ⟨0, ⟨1, by decide⟩⟩ := rfl
  have hi2 : (⟨2, by decide⟩ : Fin (surveyDim binarySurveyDims)) =
      surveyIndexEquiv binarySurveyDims ⟨1, ⟨0, by decide⟩⟩ := rfl
  have hi3 : (⟨3, by decide⟩ : Fin (surveyDim binarySurveyDims)) =
      surveyIndexEquiv binarySurveyDims ⟨1, ⟨1, by decide⟩⟩ := rfl
  have hf0_eq : sampleWitnessDataset.features ⟨0, by decide⟩ =
      surveyConcat binarySurveyDims f0 := rfl
  have hf1_eq : sampleWitnessDataset.features ⟨1, by decide⟩ =
      surveyConcat binarySurveyDims f1 := rfl
  have hf00 : sampleWitnessDataset.features ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 := by
    rw [hi0, hf0_eq, surveyConcat_apply_equiv]
    change oneHot (0 : Fin 2) 0 = 1; rw [oneHot_apply]; norm_num
  have hf01 : sampleWitnessDataset.features ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 := by
    rw [hi1, hf0_eq, surveyConcat_apply_equiv]
    change oneHot (0 : Fin 2) 1 = 0; rw [oneHot_apply]; norm_num
  have hf02 : sampleWitnessDataset.features ⟨0, by decide⟩ ⟨2, by decide⟩ = 1 := by
    rw [hi2, hf0_eq, surveyConcat_apply_equiv]
    change oneHot (0 : Fin 2) 0 = 1; rw [oneHot_apply]; norm_num
  have hf03 : sampleWitnessDataset.features ⟨0, by decide⟩ ⟨3, by decide⟩ = 0 := by
    rw [hi3, hf0_eq, surveyConcat_apply_equiv]
    change oneHot (0 : Fin 2) 1 = 0; rw [oneHot_apply]; norm_num
  have hf10 : sampleWitnessDataset.features ⟨1, by decide⟩ ⟨0, by decide⟩ = 0 := by
    rw [hi0, hf1_eq, surveyConcat_apply_equiv]
    change oneHot (1 : Fin 2) 0 = 0; rw [oneHot_apply]; norm_num
  have hf11 : sampleWitnessDataset.features ⟨1, by decide⟩ ⟨1, by decide⟩ = 1 := by
    rw [hi1, hf1_eq, surveyConcat_apply_equiv]
    change oneHot (1 : Fin 2) 1 = 1; rw [oneHot_apply]; norm_num
  have hf12 : sampleWitnessDataset.features ⟨1, by decide⟩ ⟨2, by decide⟩ = 1 := by
    rw [hi2, hf1_eq, surveyConcat_apply_equiv]
    change oneHot (0 : Fin 2) 0 = 1; rw [oneHot_apply]; norm_num
  have hf13 : sampleWitnessDataset.features ⟨1, by decide⟩ ⟨3, by decide⟩ = 0 := by
    rw [hi3, hf1_eq, surveyConcat_apply_equiv]
    change oneHot (0 : Fin 2) 1 = 0; rw [oneHot_apply]; norm_num
  refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩ <;>
    · rw [dmmAmplitudeMatrix_def, amplitudeMatrix_apply, freqMatrix_apply, freqVector_apply,
        hsum2, hl0, hl1]
      fin_cases y <;>
        simp [hf00, hf01, hf02, hf03, hf10, hf11, hf12, hf13]

/-- Exact Gram matrix `G = [[2, 1], [1, 2]]` for `sampleWitnessDataset`. -/
theorem sampleWitnessDataset_gram_eq :
    dmmGramMatrix sampleWitnessDataset =
      Matrix.of (fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1) := by
  obtain ⟨h0, h1, h2, h3⟩ := sampleWitness_amp_entries
  have hdim : surveyDim binarySurveyDims = 4 := by rw [surveyDim_def, Fin.sum_univ_two]; rfl
  have hsum4 : ∀ g : Fin (surveyDim binarySurveyDims) → ℝ,
      (∑ k, g k) = g ⟨0, by decide⟩ + g ⟨1, by decide⟩ +
        g ⟨2, by decide⟩ + g ⟨3, by decide⟩ := fun g ↦ by
    rw [← (finCongr hdim).symm.sum_comp, Fin.sum_univ_four]
    rfl
  ext i j
  rw [dmmGramMatrix_def, Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  rw [hsum4]
  fin_cases i <;> fin_cases j <;> simp [h0, h1, h2, h3] <;> norm_num

/-- Non-degenerate rank-2 witness on `sampleWitnessDataset`: `rank(X) = 2`, Gram eigenpair
`(3, (1/√2, 1/√2))` lifts to a unit eigenvector of `datasetDensityMatrix` with eigenvalue `3 / 4`,
`vecNnz = 2`, `matrixNnz ≤ 4`, and `‖π_r(x^(0))‖₂ ≤ 1`. -/
theorem sampleWitnessDataset_spectral_and_complexity_witness :
    (dmmAmplitudeMatrix sampleWitnessDataset).rank = 2 ∧
      (∃ v : Fin 2 → ℝ,
        dmmGramMatrix sampleWitnessDataset *ᵥ v = (3 : ℝ) • v ∧
          ‖WithLp.toLp 2 v‖ = 1 ∧
          datasetDensityMatrix sampleWitnessDataset *ᵥ
              ((Real.sqrt 3)⁻¹ • (dmmAmplitudeMatrix sampleWitnessDataset *ᵥ v)) =
            ((3 : ℝ) / 4) • ((Real.sqrt 3)⁻¹ • (dmmAmplitudeMatrix sampleWitnessDataset *ᵥ v)) ∧
          ‖WithLp.toLp 2 ((Real.sqrt 3)⁻¹ • (dmmAmplitudeMatrix sampleWitnessDataset *ᵥ v))‖ =
            1) ∧
      vecNnz (sampleWitnessDataset.features ⟨0, by decide⟩) = 2 ∧
      matrixNnz (freqMatrix sampleWitnessDataset) ≤ 4 ∧
      ∀ (r : ℕ) (hr : r ≤ surveyDim binarySurveyDims),
        ‖WithLp.toLp 2 (dmmProjection binarySurveyDims sampleWitnessDataset r hr
          (sampleWitnessDataset.features ⟨0, by decide⟩))‖ ≤ 1 := by
  have hG := sampleWitnessDataset_gram_eq
  have hdet : (dmmGramMatrix sampleWitnessDataset).det ≠ 0 := by
    rw [hG, Matrix.det_fin_two]; norm_num
  have hGrank : (dmmGramMatrix sampleWitnessDataset).rank = 2 := by
    rw [(Matrix.rank_eq_card_iff_mulVec_injective _).mpr
      (Matrix.mulVec_injective_of_det_ne_zero hdet)]
    simp
  have hXrank : (dmmAmplitudeMatrix sampleWitnessDataset).rank = 2 := by
    have hrank_eq :=
      (rank_mul_transpose_eq_rank_transpose_mul (dmmAmplitudeMatrix sampleWitnessDataset)).2.1
    rw [← hrank_eq, ← dmmGramMatrix_def, hGrank]
  have hvalid : sampleWitnessDataset.ValidSurvey binarySurveyDims :=
    sampleWitnessDataset_valid_and_density.1
  let v : Fin 2 → ℝ := fun _ ↦ (Real.sqrt 2)⁻¹
  have hv_eig : dmmGramMatrix sampleWitnessDataset *ᵥ v = (3 : ℝ) • v := by
    rw [hG]; ext i; fin_cases i <;> simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hv_norm : ‖WithLp.toLp 2 v‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 v‖ ^ 2 = 1 := by
      rw [norm_sq_toLp_eq_dot, dotProduct, Fin.sum_univ_two]
      simp [v, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 v)]
  have hlift := densityMatrix_eigenpair_of_gram (dmmAmplitudeMatrix sampleWitnessDataset)
    hv_eig (by norm_num) hv_norm
  have htr : (dmmAmplitudeMatrix sampleWitnessDataset *
      (dmmAmplitudeMatrix sampleWitnessDataset)ᵀ).trace = 4 := by
    rw [dmmAmplitudeMatrix_def, trace_amplitudeMatrix_freqMatrix hvalid]
    change (2 : ℝ) * ((2 : ℕ) : ℝ) = 4
    norm_num
  refine ⟨hXrank, ⟨v, hv_eig, hv_norm, ?_, hlift.2.2.2⟩,
    vecNnz_surveyConcatSpace (hvalid ⟨0, by decide⟩), matrixNnz_freqMatrix_le hvalid,
    fun r hr ↦ norm_dmmProjection_le_one sampleWitnessDataset r hr (hvalid ⟨0, by decide⟩)⟩
  simpa only [datasetDensityMatrix_def, ← dmmAmplitudeMatrix_def, htr] using hlift.2.2.1

end Papers.arxiv_2603_01975
