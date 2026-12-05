module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohit Sinha, "Finite-Precision Symmetric Krylov Methods: Exact Rounding Examples, Block Paige
Identities, and a Variable-Block Lanczos Model", arXiv:2609.08066,
https://arxiv.org/abs/2609.08066. Original paper copyright (c) 2026 Mohit Sinha, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2609_08066.BlockGlobalDefs
public import Papers.arxiv_2609_08066.SpectralEnvelope
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Exact-Arithmetic Block Ritz Clusters, Deflation, and A Posteriori Ritz Bounds

Formalizes the spectral probability measure `ν_Q(Ω) = (1 / d) tr(Qᵀ E_A(Ω) Q)`, the symmetric
tridiagonal Jacobi three-term recurrence for `L²(ν_Q)`-orthonormal polynomials, Proposition
`\label{prop:exact-clusters-deflation}` (`\label{eq:polynomial-block-recurrence}`–
`\label{eq:next-block-schur-complement}` and repeated eigenvalues `J.charpoly ^ d` when `C = 0`),
and the Weyl / a posteriori Ritz bound (`\label{eq:ritz-posteriori}`) from `arXiv:2609.08066` under
standard Lean axioms.

## Main declarations

- `charpoly_kronecker_one`, `rootMultiplicity_charpoly_kronecker_one`, `spectrum_kronecker_one`.
- `spectralProjector`, `spectralBlockMeasure`, `spectralBlockMeasure_apply`,
  `isProbabilityMeasure_spectralBlockMeasure`, `integral_eval_spectralBlockMeasure`,
  `exists_jacobi_recurrence_of_orthonormal_poly`.
- `polyBlockBasis`, `polyBlockNext`, `polyBlockBoundary`, `exact_clusters_deflation`,
  `exact_clusters_deflation_of_spectral_measure`.
- `weyl_interval_of_enlarged_lanczos`, `ritz_posteriori_of_enlarged_lanczos`,
  `weyl_and_posteriori_of_enlarged_lanczos`, `weyl_interval_spectrum_of_enlarged_lanczos`.
- `exact_clusters_fin_four_witness`, `exact_clusters_nonzero_schur_witness`,
  `ritz_posteriori_enlarged_witness`.

## Source correspondence

- `main.tex` (`arXiv:2609.08066`), Section 6.3:
  - Spectral measure `ν_Q` and orthonormal polynomial recurrence: `spectralProjector`,
    `spectralBlockMeasure`, `exists_jacobi_recurrence_of_orthonormal_poly`.
  - Proposition `\label{prop:exact-clusters-deflation}`,
    `\label{eq:polynomial-block-recurrence}`, `\label{eq:block-ritz-boundary-correction}`,
    `\label{eq:next-block-schur-complement}`: `exact_clusters_deflation`,
    `exact_clusters_deflation_of_spectral_measure`.
  - Weyl interval and a posteriori Ritz residual bound (`\label{eq:ritz-posteriori}`):
    `weyl_interval_of_enlarged_lanczos`, `ritz_posteriori_of_enlarged_lanczos`,
    `weyl_and_posteriori_of_enlarged_lanczos`, `weyl_interval_spectrum_of_enlarged_lanczos`.
-/

public section

namespace Papers.arxiv_2609_08066

open scoped InnerProductSpace Kronecker Matrix Matrix.Norms.L2Operator Polynomial

/-! ### Characteristic polynomial, multiplicity, and spectrum of `J ⊗ₖ I_d` -/

section KroneckerCharpoly

private noncomputable def prodSndSliceEquiv (m ι : Type*) (a : ι) :
    {p : m × ι // p.2 = a} ≃ m where
  toFun p := p.1.1
  invFun i := ⟨(i, a), rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl (by simpa using p.2.symm))
  right_inv _ := rfl

/-- The characteristic polynomial of `J ⊗ₖ (1 : Matrix ι ι R)` equals `J.charpoly ^ card ι`
over any commutative ring `R`. -/
theorem charpoly_kronecker_one {R m ι : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    [Fintype ι] [DecidableEq ι] (J : Matrix m m R) :
    (J ⊗ₖ (1 : Matrix ι ι R)).charpoly = J.charpoly ^ Fintype.card ι := by
  let e := Fintype.equivFin ι
  let M : Matrix (m × Fin (Fintype.card ι)) (m × Fin (Fintype.card ι)) R :=
    J ⊗ₖ (1 : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) R)
  have hre : (J ⊗ₖ (1 : Matrix ι ι R)) =
      Matrix.reindex (Equiv.prodCongr (Equiv.refl m) e.symm)
        (Equiv.prodCongr (Equiv.refl m) e.symm) M := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp [M, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
  rw [hre, Matrix.charpoly_reindex]
  have htri : M.BlockTriangular Prod.snd := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hlt
    simp [M, Matrix.kroneckerMap_apply, ne_of_gt hlt]
  rw [Matrix.charpoly, htri.charmatrix.det_fintype]
  have hblk : ∀ a : Fin (Fintype.card ι),
      (M.charmatrix.toSquareBlock Prod.snd a).det = J.charpoly := by
    intro a
    let ea := prodSndSliceEquiv m (Fin (Fintype.card ι)) a
    have hmat : M.toSquareBlock Prod.snd a = Matrix.reindex ea.symm ea.symm J := by
      ext ⟨⟨i₁, j₁⟩, hj₁⟩ ⟨⟨i₂, j₂⟩, hj₂⟩
      dsimp only [M, Matrix.toSquareBlock_def, Matrix.reindex_apply, Matrix.submatrix_apply, ea]
      rw [Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd (hj₁.trans hj₂.symm) h, mul_one]
      rfl
    rw [← Matrix.charmatrix_toSquareBlock, hmat]
    exact Matrix.charpoly_reindex ea.symm J
  simp [hblk]

/-- Root multiplicity of `p ^ d` multiplies the root multiplicity of nonzero `p` by `d`. -/
theorem rootMultiplicity_pow_of_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {p : Polynomial R} (hp : p ≠ 0) (a : R) (d : ℕ) :
    (p ^ d).rootMultiplicity a = d * p.rootMultiplicity a := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero d hp) hp),
      ih, Nat.succ_mul]

/-- Every eigenvalue `θ` has multiplicity in `J ⊗ₖ (1 : Matrix ι ι K)` equal to
`Fintype.card ι * J.charpoly.rootMultiplicity θ`. -/
theorem rootMultiplicity_charpoly_kronecker_one {K m ι : Type*} [Field K] [Fintype m]
    [DecidableEq m] [Fintype ι] [DecidableEq ι] (J : Matrix m m K) (θ : K) :
    (J ⊗ₖ (1 : Matrix ι ι K)).charpoly.rootMultiplicity θ =
      Fintype.card ι * J.charpoly.rootMultiplicity θ := by
  rw [charpoly_kronecker_one]
  exact rootMultiplicity_pow_of_ne_zero J.charpoly_monic.ne_zero θ (Fintype.card ι)

/-- When `ι` is nonempty, `J ⊗ₖ (1 : Matrix ι ι K)` and `J` have the same spectrum. -/
theorem spectrum_kronecker_one {K m ι : Type*} [Field K] [Fintype m] [DecidableEq m]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (J : Matrix m m K) :
    spectrum K (J ⊗ₖ (1 : Matrix ι ι K)) = spectrum K J := by
  ext θ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly,
    charpoly_kronecker_one, Polynomial.IsRoot, Polynomial.eval_pow,
    pow_eq_zero_iff Fintype.card_ne_zero]
  rfl

/-- Over `ℝ`, invertibility of the Gram matrix `Xᵀ * X` forces `X` to have full column rank and
injective `X.mulVec`. -/
theorem rank_transpose_mul_self_eq_card_of_isUnit {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (X : Matrix m n ℝ) (hS : IsUnit (Xᵀ * X)) :
    X.rank = Fintype.card n ∧ Function.Injective X.mulVec := by
  have hSrank : (Xᵀ * X).rank = Fintype.card n := Matrix.rank_of_isUnit _ hS
  rw [Matrix.rank_transpose_mul_self] at hSrank
  exact ⟨hSrank, (Matrix.rank_eq_card_iff_mulVec_injective X).mp hSrank⟩

end KroneckerCharpoly

/-! ### Spectral projector `E_A(Ω)` and scalar spectral probability measure `ν_Q` -/

section SpectralBlockMeasure

/-- Spectral orthogonal projector `E_A(Ω)` associated to real symmetric `A` and `Ω ⊆ ℝ`. -/
noncomputable def spectralProjector {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (Ω : Set ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  U * Matrix.diagonal (fun l ↦ Set.indicator Ω (fun _ ↦ (1 : ℝ)) (hA.eigenvalues l)) * Uᵀ

theorem spectralProjector_def {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (Ω : Set ℝ) :
    spectralProjector hA Ω =
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun l ↦ Set.indicator Ω (fun _ ↦ (1 : ℝ)) (hA.eigenvalues l)) *
        (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by rfl

theorem spectralProjector_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (Ω : Set ℝ) : (spectralProjector hA Ω).IsSymm := by
  rw [spectralProjector_def]
  simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

theorem spectralProjector_mul_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (Ω : Set ℝ) : spectralProjector hA Ω * spectralProjector hA Ω = spectralProjector hA Ω := by
  classical
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_left : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [spectralProjector_def]
  calc (U * Matrix.diagonal (fun l ↦ Ω.indicator (fun _ ↦ (1 : ℝ)) (hA.eigenvalues l)) * Uᵀ) *
        (U * Matrix.diagonal (fun l ↦ Ω.indicator (fun _ ↦ (1 : ℝ)) (hA.eigenvalues l)) * Uᵀ)
      = U * (Matrix.diagonal (fun l ↦ Ω.indicator (fun _ ↦ (1 : ℝ)) (hA.eigenvalues l)) *
          (Uᵀ * U) *
          Matrix.diagonal (fun l ↦ Ω.indicator (fun _ ↦ (1 : ℝ)) (hA.eigenvalues l))) * Uᵀ := by
        simp only [Matrix.mul_assoc, U]
    _ = U * Matrix.diagonal (fun l ↦ Ω.indicator (fun _ ↦ (1 : ℝ)) (hA.eigenvalues l)) * Uᵀ := by
        rw [hU_left, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        congr 2; congr 1; ext l; by_cases hl : hA.eigenvalues l ∈ Ω <;> simp [hl]

theorem spectralProjector_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (Ω : Set ℝ) : (spectralProjector hA Ω).PosSemidef := by
  have hsymm : (spectralProjector hA Ω).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (spectralProjector_isSymm hA Ω)
  have hfac : spectralProjector hA Ω = (spectralProjector hA Ω)ᵀ * spectralProjector hA Ω := by
    rw [(spectralProjector_isSymm hA Ω).eq, spectralProjector_mul_self]
  rw [hfac]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (spectralProjector hA Ω)

@[simp] theorem spectralProjector_univ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : spectralProjector hA Set.univ = 1 := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_right : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hA.eigenvectorUnitary
  rw [spectralProjector_def]
  simp only [Set.indicator_univ, Matrix.diagonal_one, Matrix.mul_one, U, hU_right]

@[simp] theorem spectralProjector_empty {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : spectralProjector hA ∅ = 0 := by
  rw [spectralProjector_def]
  simp

/-- Scalar spectral measure `ν_Q(Ω) = (1 / d) tr(Qᵀ E_A(Ω) Q)` associated to symmetric `A` and
`Q : Matrix (Fin n) (Fin d) ℝ`. -/
noncomputable def spectralBlockMeasure {n d : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (Q : Matrix (Fin n) (Fin d) ℝ) : MeasureTheory.Measure ℝ :=
  ENNReal.ofReal (d : ℝ)⁻¹ •
    ∑ l : Fin n,
      ENNReal.ofReal ((Qᵀ *ᵥ (hA.eigenvectorBasis l).ofLp) ⬝ᵥ
        (Qᵀ *ᵥ (hA.eigenvectorBasis l).ofLp)) •
        MeasureTheory.Measure.dirac (hA.eigenvalues l)

theorem spectralBlockMeasure_def {n d : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (Q : Matrix (Fin n) (Fin d) ℝ) :
    spectralBlockMeasure hA Q =
      ENNReal.ofReal (d : ℝ)⁻¹ •
        ∑ l : Fin n,
          ENNReal.ofReal ((Qᵀ *ᵥ (hA.eigenvectorBasis l).ofLp) ⬝ᵥ
            (Qᵀ *ᵥ (hA.eigenvectorBasis l).ofLp)) •
            MeasureTheory.Measure.dirac (hA.eigenvalues l) := by rfl

private lemma spectralWeight_nonneg {n d : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (Q : Matrix (Fin n) (Fin d) ℝ) (l : Fin n) :
    0 ≤ (Qᵀ *ᵥ (hA.eigenvectorBasis l).ofLp) ⬝ᵥ (Qᵀ *ᵥ (hA.eigenvectorBasis l).ofLp) := by
  rw [dotProduct]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

private lemma trace_transpose_mul_diagonal_mul {n d : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (Q : Matrix (Fin n) (Fin d) ℝ) (f : Fin n → ℝ) :
    let U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    (Qᵀ * (U * Matrix.diagonal f * Uᵀ) * Q).trace =
      ∑ l : Fin n, f l * ((Qᵀ *ᵥ (hA.eigenvectorBasis l).ofLp) ⬝ᵥ
        (Qᵀ *ᵥ (hA.eigenvectorBasis l).ofLp)) := by
  classical
  dsimp only
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hQtr : (Qᵀ * U)ᵀ = Uᵀ * Q := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hcol : ∀ l : Fin n, (fun a ↦ (Qᵀ * U) a l) = Qᵀ *ᵥ (hA.eigenvectorBasis l).ofLp := by
    intro l; ext a
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [U, Matrix.IsHermitian.eigenvectorUnitary_apply]
  calc (Qᵀ * (U * Matrix.diagonal f * Uᵀ) * Q).trace
      = ((Qᵀ * U) * (Matrix.diagonal f * (Uᵀ * Q))).trace := by simp only [Matrix.mul_assoc, U]
    _ = ((Matrix.diagonal f * (Uᵀ * Q)) * (Qᵀ * U)).trace :=
        Matrix.trace_mul_comm (Qᵀ * U) (Matrix.diagonal f * (Uᵀ * Q))
    _ = (Matrix.diagonal f * ((Qᵀ * U)ᵀ * (Qᵀ * U))).trace := by
        rw [hQtr, Matrix.mul_assoc]
    _ = ∑ l : Fin n, f l * ∑ a : Fin d, ((Qᵀ * U) a l) * ((Qᵀ * U) a l) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
          zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply]
    _ = ∑ l : Fin n, f l * ((Qᵀ *ᵥ (hA.eigenvectorBasis l).ofLp) ⬝ᵥ
          (Qᵀ *ᵥ (hA.eigenvectorBasis l).ofLp)) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← hcol l, dotProduct]

/-- Evaluation of `spectralBlockMeasure hA Q` on any Borel set `Ω`:
`ν_Q(Ω) = (1 / d) tr(Qᵀ E_A(Ω) Q)`. -/
theorem spectralBlockMeasure_apply {n d : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (Q : Matrix (Fin n) (Fin d) ℝ) {Ω : Set ℝ} (hΩ : MeasurableSet Ω) :
    spectralBlockMeasure hA Q Ω =
      ENNReal.ofReal ((d : ℝ)⁻¹ * (Qᵀ * spectralProjector hA Ω * Q).trace) := by
  classical
  rw [spectralBlockMeasure_def, smul_apply, smul_eq_mul,
    FunLike.coe_sum, Finset.sum_apply]
  simp only [smul_apply, smul_eq_mul,
    MeasureTheory.Measure.dirac_apply' _ hΩ]
  have hsum : ∑ l : Fin n,
      ENNReal.ofReal ((Qᵀ *ᵥ (hA.eigenvectorBasis l).ofLp) ⬝ᵥ
        (Qᵀ *ᵥ (hA.eigenvectorBasis l).ofLp)) *
        Ω.indicator 1 (hA.eigenvalues l) =
      ENNReal.ofReal (∑ l : Fin n,
        Ω.indicator (fun _ ↦ (1 : ℝ)) (hA.eigenvalues l) *
          ((Qᵀ *ᵥ (hA.eigenvectorBasis l).ofLp) ⬝ᵥ
            (Qᵀ *ᵥ (hA.eigenvectorBasis l).ofLp))) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun l _ ↦ mul_nonneg (by
      by_cases hl : hA.eigenvalues l ∈ Ω <;> simp [hl]) (spectralWeight_nonneg hA Q l))]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl : hA.eigenvalues l ∈ Ω <;> simp [hl]
  rw [hsum, ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg d)), spectralProjector_def,
    trace_transpose_mul_diagonal_mul]

/-- When `0 < d` and `Qᵀ * Q = 1`, `ν_Q` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_spectralBlockMeasure {n d : ℕ} (hd : 0 < d)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {Q : Matrix (Fin n) (Fin d) ℝ}
    (hQ : Q.IsOrthonormalCols) :
    MeasureTheory.IsProbabilityMeasure (spectralBlockMeasure hA Q) := by
  refine ⟨?_⟩
  rw [spectralBlockMeasure_apply hA Q MeasurableSet.univ, spectralProjector_univ, Matrix.mul_one,
    Matrix.isOrthonormalCols_iff.mp hQ, Matrix.trace_one, Fintype.card_fin,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd.ne'), ENNReal.ofReal_one]

/-- Integrability of any real function against the finitely supported `spectralBlockMeasure`. -/
theorem integrable_spectralBlockMeasure {n d : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (Q : Matrix (Fin n) (Fin d) ℝ) (f : ℝ → ℝ) :
    MeasureTheory.Integrable f (spectralBlockMeasure hA Q) := by
  refine (MeasureTheory.integrable_finsetSum_measure.mpr fun l _ ↦
    (MeasureTheory.integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).smul_measure
      ENNReal.ofReal_ne_top

/-- Polynomial moment identity:
`∫ x, p.eval x ∂ν_Q = (1 / d) tr(Qᵀ p(A) Q)` for every `p : ℝ[X]`. -/
theorem integral_eval_spectralBlockMeasure {n d : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (Q : Matrix (Fin n) (Fin d) ℝ) (p : ℝ[X]) :
    ∫ x, p.eval x ∂(spectralBlockMeasure hA Q) =
      (d : ℝ)⁻¹ * (Qᵀ * Polynomial.aeval A p * Q).trace := by
  have hAe : Polynomial.aeval A p =
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun l ↦ p.eval (hA.eigenvalues l)) *
        (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    let U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp,
        Matrix.mul_assoc] using hA.spectral_theorem
    have hU_left : Uᵀ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self hA.eigenvectorUnitary
    have hU_right : U * Uᵀ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_mul_star_self hA.eigenvectorUnitary
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      simp only [map_add, ih₁, ih₂, Polynomial.eval_add]
      rw [← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
    | monomial m a =>
      have hpow : A ^ m = U * Matrix.diagonal (fun l ↦ hA.eigenvalues l ^ m) * Uᵀ := by
        induction m with
        | zero => simp [pow_zero, hU_right]
        | succ m ihm =>
          rw [pow_succ, ihm]
          conv_lhs => rhs; rw [hspec]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᵀ, hU_left, Matrix.one_mul,
            ← Matrix.mul_assoc (Matrix.diagonal (fun l ↦ hA.eigenvalues l ^ m)),
            Matrix.diagonal_mul_diagonal]
          simp [pow_succ]
      simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul, hpow]
      rw [← smul_mul_assoc, ← mul_smul_comm, ← Matrix.diagonal_smul]
      rfl
  rw [hAe, trace_transpose_mul_diagonal_mul hA Q, spectralBlockMeasure_def,
    MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_finsetSum_measure (fun l _ ↦
      (MeasureTheory.integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg d)), smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac,
    ENNReal.toReal_ofReal (spectralWeight_nonneg hA Q l), smul_eq_mul, mul_comm]

private lemma span_orthonormal_poly {k : ℕ} (φ : Fin (k + 1) → ℝ[X])
    (hdeg : ∀ j : Fin (k + 1), (φ j).natDegree = (j : ℕ))
    (hne : ∀ j : Fin (k + 1), φ j ≠ 0) :
    ∀ (m : ℕ) (hm : m ≤ k) (p : ℝ[X]), p.natDegree ≤ m →
      ∃ c : Fin (m + 1) → ℝ, p = ∑ i : Fin (m + 1), c i • φ ⟨i.1, by omega⟩ := by
  intro m hm
  induction m with
  | zero =>
    intro p hp
    have hφ0 : (φ 0).natDegree = 0 := hdeg 0
    have hlead0 : (φ 0).coeff 0 ≠ 0 := by
      simpa [← hφ0, Polynomial.coeff_natDegree] using
        Polynomial.leadingCoeff_ne_zero.mpr (hne 0)
    refine ⟨fun _ ↦ p.coeff 0 / (φ 0).coeff 0, ?_⟩
    rw [Fin.sum_univ_one]
    have hp_eq : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hp
    have hφ_eq : φ 0 = Polynomial.C ((φ 0).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hφ0
    have h0 : φ ⟨(0 : Fin 1).1, by omega⟩ = φ 0 := rfl
    rw [h0]
    have hprod :
        (fun _ : Fin 1 ↦ p.coeff 0 / (φ 0).coeff 0) 0 • φ 0 = Polynomial.C (p.coeff 0) := by
      conv_lhs => arg 2; rw [hφ_eq]
      rw [Polynomial.smul_C, smul_eq_mul, div_mul_cancel₀ _ hlead0]
    conv_lhs => rw [hp_eq]
    exact hprod.symm
  | succ m ih =>
    intro p hp
    let jm1 : Fin (k + 1) := ⟨m + 1, by omega⟩
    have hφ_deg : (φ jm1).natDegree = m + 1 := hdeg jm1
    have hlead : (φ jm1).coeff (m + 1) ≠ 0 := by
      simpa [← hφ_deg, Polynomial.coeff_natDegree] using
        Polynomial.leadingCoeff_ne_zero.mpr (hne jm1)
    let α : ℝ := p.coeff (m + 1) / (φ jm1).coeff (m + 1)
    let q : ℝ[X] := p - α • φ jm1
    have hq_le : q.natDegree ≤ m + 1 := by
      refine (Polynomial.natDegree_sub_le p (α • φ jm1)).trans (max_le hp ?_)
      exact (Polynomial.natDegree_smul_le α (φ jm1)).trans (le_of_eq hφ_deg)
    have hq_coeff : q.coeff (m + 1) = 0 := by
      simp [q, α, div_mul_cancel₀ _ hlead]
    have hq_m : q.natDegree ≤ m := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · have hne_deg : q.natDegree ≠ m + 1 := fun h ↦ by
          have := Polynomial.leadingCoeff_ne_zero.mpr hq0
          rw [← Polynomial.coeff_natDegree, h, hq_coeff] at this
          exact this rfl
        omega
    obtain ⟨c₀, hc₀⟩ := ih (by omega) q hq_m
    refine ⟨Fin.snoc (α := fun _ ↦ ℝ) c₀ α, ?_⟩
    rw [Fin.sum_univ_castSucc]
    have hsum : (∑ i : Fin (m + 1),
        Fin.snoc (α := fun _ ↦ ℝ) c₀ α i.castSucc • φ ⟨i.castSucc.1, by omega⟩) = q := by
      rw [hc₀]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Fin.snoc_castSucc]
    rw [hsum, Fin.snoc_last]
    have hlast : (⟨(Fin.last (m + 1)).1, by omega⟩ : Fin (k + 1)) = jm1 := rfl
    rw [hlast]
    simp [q]

/-- Orthonormal polynomials `φ_0, …, φ_k` for `ν_Q` with positive leading coefficients satisfy a
symmetric tridiagonal Jacobi three-term recurrence `X * φ_j = ∑ i, J i j • φ_i + δ_{j,k-1} β_k φ_k`
with `0 < β_k`. -/
theorem exists_jacobi_recurrence_of_orthonormal_poly {n d k : ℕ} (hk : 0 < k)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (Q : Matrix (Fin n) (Fin d) ℝ)
    (φ : Fin (k + 1) → ℝ[X])
    (hdeg : ∀ j : Fin (k + 1), (φ j).natDegree = (j : ℕ))
    (hlead : ∀ j : Fin (k + 1), 0 < (φ j).leadingCoeff)
    (horth : ∀ i j : Fin (k + 1),
      ∫ x, (φ i).eval x * (φ j).eval x ∂(spectralBlockMeasure hA Q) = if i = j then 1 else 0) :
    ∃ (J : Matrix (Fin k) (Fin k) ℝ) (betaK : ℝ), J.IsSymm ∧
      (∀ i j : Fin k, (i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ) → J i j = 0) ∧
      0 < betaK ∧
      ∀ j : Fin k,
        Polynomial.X * φ ⟨j.1, Nat.lt_succ_of_lt j.2⟩ =
          (∑ i : Fin k, J i j • φ ⟨i.1, Nat.lt_succ_of_lt i.2⟩) +
            if (j : ℕ) = k - 1 then betaK • φ ⟨k, Nat.lt_succ_self k⟩ else 0 := by
  let μ := spectralBlockMeasure hA Q
  have hne : ∀ j : Fin (k + 1), φ j ≠ 0 := fun j h0 ↦ by
    have hpos := hlead j; rw [h0, Polynomial.leadingCoeff_zero] at hpos; exact lt_irrefl 0 hpos
  let c : Fin (k + 1) → Fin k → ℝ := fun i j ↦
    ∫ x, (φ i).eval x * (x * (φ ⟨j.1, Nat.lt_succ_of_lt j.2⟩).eval x) ∂μ
  let J : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ c ⟨i.1, Nat.lt_succ_of_lt i.2⟩ j
  let betaK : ℝ := c ⟨k, Nat.lt_succ_self k⟩ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  have hc_exp : ∀ j : Fin k,
      Polynomial.X * φ ⟨j.1, Nat.lt_succ_of_lt j.2⟩ = ∑ i : Fin (k + 1), c i j • φ i ∧
      ∀ i : Fin (k + 1), (j : ℕ) + 1 < (i : ℕ) → c i j = 0 := by
    intro j
    have hp_deg : (Polynomial.X * φ ⟨j.1, Nat.lt_succ_of_lt j.2⟩).natDegree ≤ j.1 + 1 :=
      (Polynomial.natDegree_X_mul (hne _)).le.trans (by rw [hdeg])
    obtain ⟨d₀, hd₀⟩ := span_orthonormal_poly φ hdeg hne (j.1 + 1) j.2
      (Polynomial.X * φ ⟨j.1, Nat.lt_succ_of_lt j.2⟩) hp_deg
    let d : Fin (k + 1) → ℝ := fun i ↦ if hi : (i : ℕ) < j.1 + 2 then d₀ ⟨i.1, hi⟩ else 0
    have hd_eq : Polynomial.X * φ ⟨j.1, Nat.lt_succ_of_lt j.2⟩ = ∑ i : Fin (k + 1), d i • φ i := by
      rw [hd₀]
      let emb : Fin (j.1 + 2) ↪ Fin (k + 1) :=
        ⟨fun r ↦ ⟨r.1, by omega⟩, fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩
      have hsub : (∑ r : Fin (j.1 + 2), d₀ r • φ ⟨r.1, by omega⟩) =
          ∑ i ∈ Finset.univ.map emb, d i • φ i := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp only [emb, d]
        split_ifs with hlt
        · rfl
        · exact absurd r.2 hlt
      rw [hsub]
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      have hnot : ¬ (i : ℕ) < j.1 + 2 := fun hlt ↦ hi (Finset.mem_map.mpr
        ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [d, hnot]
    have hc_eq : ∀ l : Fin (k + 1), c l j = d l := fun l ↦ by
      have hfx : (fun x ↦ (φ l).eval x * (x * (φ ⟨j.1, Nat.lt_succ_of_lt j.2⟩).eval x)) =
          fun x ↦ ∑ i : Fin (k + 1), d i * ((φ l).eval x * (φ i).eval x) := by
        ext x
        have hev := congrArg (Polynomial.eval x) hd_eq
        simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_finsetSum,
          Polynomial.eval_smul, smul_eq_mul] at hev
        rw [hev, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      change ∫ x, (φ l).eval x * (x * (φ ⟨j.1, Nat.lt_succ_of_lt j.2⟩).eval x) ∂μ = d l
      rw [hfx, MeasureTheory.integral_finsetSum _ fun i _ ↦ integrable_spectralBlockMeasure hA Q _]
      simp only [MeasureTheory.integral_const_mul, horth l _, mul_ite, mul_one, mul_zero]
      simp
    refine ⟨?_, fun i hi ↦ ?_⟩
    · rw [hd_eq]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hc_eq i]
    · rw [hc_eq i]; simp [d, show ¬ (i : ℕ) < j.1 + 2 by omega]
  refine ⟨J, betaK, ?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [J, Matrix.transpose_apply, Matrix.of_apply, c]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    ring
  · intro i j hij
    rcases hij with h1 | h2
    · have : c ⟨j.1, Nat.lt_succ_of_lt j.2⟩ i = 0 := (hc_exp i).2 ⟨j.1, Nat.lt_succ_of_lt j.2⟩ h1
      have hsym : c ⟨i.1, Nat.lt_succ_of_lt i.2⟩ j = c ⟨j.1, Nat.lt_succ_of_lt j.2⟩ i := by
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); ring
      simp [J, hsym, this]
    · exact (hc_exp j).2 ⟨i.1, Nat.lt_succ_of_lt i.2⟩ h2
  · let jLast : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
    have hexp := (hc_exp jLast).1
    have hX_coeff :
        (Polynomial.X * φ ⟨jLast.1, Nat.lt_succ_of_lt jLast.2⟩).coeff k =
          (φ ⟨jLast.1, Nat.lt_succ_of_lt jLast.2⟩).leadingCoeff := by
      have hdeg_j : (φ ⟨jLast.1, Nat.lt_succ_of_lt jLast.2⟩).natDegree = k - 1 := hdeg _
      calc (Polynomial.X * φ ⟨jLast.1, Nat.lt_succ_of_lt jLast.2⟩).coeff k
          = (Polynomial.X * φ ⟨jLast.1, Nat.lt_succ_of_lt jLast.2⟩).coeff ((k - 1) + 1) := by
            rw [Nat.sub_add_cancel hk]
        _ = (φ ⟨jLast.1, Nat.lt_succ_of_lt jLast.2⟩).coeff (k - 1) := Polynomial.coeff_X_mul _ _
        _ = (φ ⟨jLast.1, Nat.lt_succ_of_lt jLast.2⟩).leadingCoeff := by
            rw [← hdeg_j, Polynomial.coeff_natDegree]
    have hrhs_coeff : (∑ i : Fin (k + 1), c i jLast • φ i).coeff k =
        betaK * (φ ⟨k, Nat.lt_succ_self k⟩).leadingCoeff := by
      rw [Fin.sum_univ_castSucc, Polynomial.coeff_add, Polynomial.finsetSum_coeff]
      have hzero : ∑ i : Fin k, (c i.castSucc jLast • φ i.castSucc).coeff k = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact i.2), mul_zero]
      rw [hzero, zero_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      have hlast : (Fin.last k : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := rfl
      rw [hlast, show c ⟨k, Nat.lt_succ_self k⟩ jLast = betaK from rfl]
      congr 1
      rw [← Polynomial.coeff_natDegree, hdeg ⟨k, Nat.lt_succ_self k⟩]
    have hcoeff_eq := congrArg (fun p : ℝ[X] ↦ p.coeff k) hexp
    rw [hX_coeff, hrhs_coeff] at hcoeff_eq
    have hL1 := hlead ⟨jLast.1, Nat.lt_succ_of_lt jLast.2⟩
    have hL2 := hlead ⟨k, Nat.lt_succ_self k⟩
    nlinarith
  · intro j
    rw [(hc_exp j).1, Fin.sum_univ_castSucc]
    congr 1
    have hlast : (Fin.last k : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := rfl
    rw [hlast]
    split_ifs with hj
    · have : j = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := Fin.ext hj
      subst this; rfl
    · rw [(hc_exp j).2 ⟨k, Nat.lt_succ_self k⟩ (by dsimp; omega), zero_smul]

end SpectralBlockMeasure

/-! ### Proposition `prop:exact-clusters-deflation`: Block Ritz Clusters and Deflation -/

section ExactClusters

/-- Concatenated polynomial Krylov block `X = [φ_0(A) Q ⋯ φ_{k-1}(A) Q]`. -/
noncomputable def polyBlockBasis {n d k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin d) ℝ) (φ : Fin (k + 1) → ℝ[X]) :
    Matrix (Fin n) (Fin k × Fin d) ℝ :=
  Matrix.of fun r p ↦ (Polynomial.aeval A (φ ⟨p.1.1, Nat.lt_succ_of_lt p.1.2⟩) * Q) r p.2

theorem polyBlockBasis_def {n d k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin d) ℝ) (φ : Fin (k + 1) → ℝ[X]) :
    polyBlockBasis A Q φ =
      Matrix.of fun r p ↦ (Polynomial.aeval A (φ ⟨p.1.1, Nat.lt_succ_of_lt p.1.2⟩) * Q) r p.2 :=
  by rfl

@[simp, grind =]
theorem polyBlockBasis_apply {n d k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin d) ℝ) (φ : Fin (k + 1) → ℝ[X]) (r : Fin n) (p : Fin k × Fin d) :
    polyBlockBasis A Q φ r p =
      (Polynomial.aeval A (φ ⟨p.1.1, Nat.lt_succ_of_lt p.1.2⟩) * Q) r p.2 :=
  by rfl

/-- Degree-`k` polynomial block `Y = φ_k(A) Q`. -/
noncomputable def polyBlockNext {n d k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin d) ℝ) (φ : Fin (k + 1) → ℝ[X]) : Matrix (Fin n) (Fin d) ℝ :=
  Polynomial.aeval A (φ ⟨k, Nat.lt_succ_self k⟩) * Q

theorem polyBlockNext_def {n d k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin d) ℝ) (φ : Fin (k + 1) → ℝ[X]) :
    polyBlockNext A Q φ = Polynomial.aeval A (φ ⟨k, Nat.lt_succ_self k⟩) * Q := by rfl

/-- Boundary coupling `ℬ_k = β_k (e_kᵀ ⊗ I_d) : Matrix (Fin d) (Fin k × Fin d) ℝ`. -/
def polyBlockBoundary {k : ℕ} (hk : 0 < k) (d : ℕ) (betaK : ℝ) :
    Matrix (Fin d) (Fin k × Fin d) ℝ :=
  (betaK • (Matrix.of (fun (_ : Unit) (j : Fin k) ↦
      if j = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ then (1 : ℝ) else 0) ⊗ₖ
    (1 : Matrix (Fin d) (Fin d) ℝ))).submatrix (Equiv.punitProd (Fin d)).symm id

theorem polyBlockBoundary_def {k : ℕ} (hk : 0 < k) (d : ℕ) (betaK : ℝ) :
    polyBlockBoundary hk d betaK =
      (betaK • (Matrix.of (fun (_ : Unit) (j : Fin k) ↦
          if j = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ then (1 : ℝ) else 0) ⊗ₖ
        (1 : Matrix (Fin d) (Fin d) ℝ))).submatrix (Equiv.punitProd (Fin d)).symm id := by rfl

@[simp, grind =]
theorem polyBlockBoundary_apply {k : ℕ} (hk : 0 < k) (d : ℕ) (betaK : ℝ)
    (a : Fin d) (p : Fin k × Fin d) :
    polyBlockBoundary hk d betaK a p =
      if p.1 = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ ∧ a = p.2 then betaK else 0 := by
  simp only [polyBlockBoundary_def, Matrix.submatrix_apply, Equiv.punitProd_symm_apply, id_eq,
    Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h1 : p.1 = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ <;> by_cases h2 : a = p.2 <;>
    simp [h1, h2]

/-- **Proposition `\label{prop:exact-clusters-deflation}`**: given the Jacobi three-term recurrence
for `φ_0, …, φ_k` with `S = Xᵀ X` invertible, proves `\label{eq:polynomial-block-recurrence}`,
`\label{eq:block-ritz-boundary-correction}`, `\label{eq:next-block-schur-complement}`,
`rank(Y_⊥) = rank(D - Cᵀ S⁻¹ C)`, full column rank of `X`, and when `C = 0`, exact eigenvalue
multiplicity `d` in `S⁻¹ Xᵀ A X = J ⊗ I_d` with independent lifted Ritz vectors. -/
theorem exact_clusters_deflation {n d k : ℕ} (hk : 0 < k)
    (A : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin d) ℝ)
    (φ : Fin (k + 1) → ℝ[X]) (J : Matrix (Fin k) (Fin k) ℝ) (betaK : ℝ)
    (hRec : ∀ j : Fin k,
      Polynomial.X * φ ⟨j.1, Nat.lt_succ_of_lt j.2⟩ =
        (∑ i : Fin k, J i j • φ ⟨i.1, Nat.lt_succ_of_lt i.2⟩) +
          if (j : ℕ) = k - 1 then betaK • φ ⟨k, Nat.lt_succ_self k⟩ else 0)
    (hS : IsUnit ((polyBlockBasis A Q φ)ᵀ * polyBlockBasis A Q φ)) :
    let X := polyBlockBasis A Q φ
    let Y := polyBlockNext A Q φ
    let S := Xᵀ * X
    let C := Xᵀ * Y
    let D := Yᵀ * Y
    let Bk := polyBlockBoundary hk d betaK
    let PX := X * S⁻¹ * Xᵀ
    let Yperp := (1 - PX) * Y
    (A * X = X * (J ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) + Y * Bk) ∧
      (S⁻¹ * Xᵀ * A * X = J ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) + S⁻¹ * C * Bk) ∧
      (PXᵀ = PX ∧ PX * PX = PX ∧ Yperpᵀ * Yperp = D - Cᵀ * S⁻¹ * C ∧
        Yperp.rank = (D - Cᵀ * S⁻¹ * C).rank) ∧
      (X.rank = k * d ∧ Function.Injective X.mulVec) ∧
      (C = 0 →
        S⁻¹ * Xᵀ * A * X = J ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) ∧
        (S⁻¹ * Xᵀ * A * X).charpoly = J.charpoly ^ d ∧
        (∀ θ : ℝ, (S⁻¹ * Xᵀ * A * X).charpoly.rootMultiplicity θ =
          d * J.charpoly.rootMultiplicity θ) ∧
        (0 < d → spectrum ℝ (S⁻¹ * Xᵀ * A * X) = spectrum ℝ J) ∧
        ∀ (θ : ℝ) (z : Fin k → ℝ), J *ᵥ z = θ • z → z ≠ 0 →
          LinearIndependent ℝ (fun b : Fin d ↦ X *ᵥ fun p : Fin k × Fin d ↦
            z p.1 * if p.2 = b then 1 else 0) ∧
          ∀ b : Fin d, (S⁻¹ * Xᵀ * A * X) *ᵥ (fun p : Fin k × Fin d ↦
              z p.1 * if p.2 = b then 1 else 0) =
            θ • (fun p : Fin k × Fin d ↦ z p.1 * if p.2 = b then 1 else 0)) := by
  dsimp only
  set X := polyBlockBasis A Q φ
  set Y := polyBlockNext A Q φ
  set S := Xᵀ * X
  set C := Xᵀ * Y
  set D := Yᵀ * Y
  set Bk := polyBlockBoundary hk d betaK
  set PX := X * S⁻¹ * Xᵀ
  set Yperp := (1 - PX) * Y
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hPolyRec : A * X = X * (J ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) + Y * Bk := by
    ext r ⟨j, b⟩
    have hrec_j := congrArg (fun p ↦ (Polynomial.aeval A p * Q) r b) (hRec j)
    rw [map_mul, Polynomial.aeval_X, Matrix.mul_assoc] at hrec_j
    rw [Matrix.add_apply]
    have hL : (A * X) r (j, b) =
        (A * (Polynomial.aeval A (φ ⟨j.1, Nat.lt_succ_of_lt j.2⟩) * Q)) r b := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun t _ ↦ by simp only [X, polyBlockBasis_apply]
    have hR1 : (X * (J ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))) r (j, b) =
        ∑ i : Fin k, J i j * (Polynomial.aeval A (φ ⟨i.1, Nat.lt_succ_of_lt i.2⟩) * Q) r b := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single b]
      · simp [X, Matrix.kroneckerMap_apply, mul_comm]
      · intro a _ hab; simp [Matrix.kroneckerMap_apply, hab]
      · intro hb; exact False.elim (hb (Finset.mem_univ _))
    have hR2 : (Y * Bk) r (j, b) =
        if (j : ℕ) = k - 1 then betaK * Y r b else 0 := by
      rw [Matrix.mul_apply]
      by_cases hj : (j : ℕ) = k - 1
      · have hj' : j = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := Fin.ext hj
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, Finset.sum_eq_single b]
        · simp [Bk, hj', mul_comm]
        · intro a _ hab; simp [Bk, hab]
        · intro hb; exact False.elim (hb (Finset.mem_univ _))
      · have hj' : j ≠ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := fun h ↦ hj (congrArg Fin.val h)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
        exact Finset.sum_eq_zero fun a _ ↦ by simp [Bk, hj']
    rw [hL, hR1, hR2, hrec_j]
    have hsum_eval :
        (Polynomial.aeval A (∑ i : Fin k, J i j • φ ⟨i.1, Nat.lt_succ_of_lt i.2⟩) * Q) r b =
        ∑ i : Fin k, J i j * (Polynomial.aeval A (φ ⟨i.1, Nat.lt_succ_of_lt i.2⟩) * Q) r b := by
      simp only [map_sum, map_smul, Matrix.sum_mul, Matrix.smul_mul, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul]
    by_cases hj : (j : ℕ) = k - 1
    · simp only [hj, ↓reduceIte, map_add, Matrix.add_mul, Matrix.add_apply] at hrec_j ⊢
      rw [hsum_eval]
      simp only [map_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Y, polyBlockNext_def]
    · simp only [hj, ↓reduceIte, add_zero] at hrec_j ⊢
      rw [hsum_eval]
  have hRitz : S⁻¹ * Xᵀ * A * X = J ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) + S⁻¹ * C * Bk := by
    calc S⁻¹ * Xᵀ * A * X = S⁻¹ * (Xᵀ * (A * X)) := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ * (Xᵀ * (X * (J ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) + Y * Bk)) := by rw [hPolyRec]
      _ = (S⁻¹ * S) * (J ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) + S⁻¹ * C * Bk := by
          simp only [Matrix.mul_add, Matrix.mul_assoc, S, C]
      _ = J ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) + S⁻¹ * C * Bk := by
          rw [Matrix.nonsing_inv_mul S hS_det, Matrix.one_mul]
  have hPX_symm : PXᵀ = PX := by
    have hS_symm : Sᵀ = S := by simp [S]
    have hSinv_symm : (S⁻¹)ᵀ = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hS_symm]
    simp only [PX, Matrix.transpose_mul, Matrix.transpose_transpose, hSinv_symm, Matrix.mul_assoc]
  have hPX_idem : PX * PX = PX := by
    calc PX * PX = X * S⁻¹ * (S * S⁻¹) * Xᵀ := by simp only [PX, S, Matrix.mul_assoc]
      _ = PX := by rw [Matrix.mul_nonsing_inv S hS_det, Matrix.mul_one]
  have hYperp_gram : Yperpᵀ * Yperp = D - Cᵀ * S⁻¹ * C := by
    have h1PX : (1 - PX)ᵀ * (1 - PX) = 1 - PX := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, hPX_symm, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_sub, Matrix.mul_one, hPX_idem]
      abel
    calc Yperpᵀ * Yperp = Yᵀ * ((1 - PX)ᵀ * (1 - PX)) * Y := by
          simp only [Yperp, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Yᵀ * (1 - PX) * Y := by rw [h1PX]
      _ = Yᵀ * Y - (Yᵀ * X) * S⁻¹ * (Xᵀ * Y) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, PX, Matrix.mul_assoc]
      _ = D - Cᵀ * S⁻¹ * C := by
          simp only [D, C, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hYperp_rank : Yperp.rank = (D - Cᵀ * S⁻¹ * C).rank := by
    rw [← hYperp_gram, Matrix.rank_transpose_mul_self]
  have hX_rank : X.rank = k * d ∧ Function.Injective X.mulVec := by
    simpa [Fintype.card_prod, Fintype.card_fin] using
      rank_transpose_mul_self_eq_card_of_isUnit X hS
  refine ⟨hPolyRec, hRitz, ⟨hPX_symm, hPX_idem, hYperp_gram, hYperp_rank⟩, hX_rank, fun hC ↦ ?_⟩
  have hRitz0 : S⁻¹ * Xᵀ * A * X = J ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [hRitz, hC, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  have hchar : (S⁻¹ * Xᵀ * A * X).charpoly = J.charpoly ^ d := by
    rw [hRitz0, charpoly_kronecker_one, Fintype.card_fin]
  have hmult : ∀ θ : ℝ,
      (S⁻¹ * Xᵀ * A * X).charpoly.rootMultiplicity θ = d * J.charpoly.rootMultiplicity θ := by
    intro θ
    rw [hRitz0, rootMultiplicity_charpoly_kronecker_one, Fintype.card_fin]
  have hspec : 0 < d → spectrum ℝ (S⁻¹ * Xᵀ * A * X) = spectrum ℝ J := fun hd ↦ by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    rw [hRitz0, spectrum_kronecker_one]
  refine ⟨hRitz0, hchar, hmult, hspec, fun θ z hz hz0 ↦ ?_⟩
  let v : Fin d → Fin k × Fin d → ℝ := fun b p ↦ z p.1 * if p.2 = b then 1 else 0
  have hv_lin : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha b
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, z i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hz0 (funext hall)
    have hpb := congrFun ha (i₀, b)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, mul_ite, mul_one, mul_zero] at hpb
    rw [Finset.sum_eq_single b (fun x _ hx ↦ by simp [Ne.symm hx])
      (fun h ↦ absurd (Finset.mem_univ _) h)] at hpb
    simp only [↓reduceIte] at hpb
    exact (mul_eq_zero.mp hpb).resolve_right hi₀
  have hXv_lin : LinearIndependent ℝ (fun b : Fin d ↦ X *ᵥ v b) :=
    hv_lin.map' X.mulVecLin (LinearMap.ker_eq_bot.mpr hX_rank.2)
  refine ⟨hXv_lin, fun b ↦ ?_⟩
  rw [hRitz0]
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ (fun a : Fin d ↦ if a = b then (1 : ℝ) else 0) =
      (1 : ℝ) • fun a : Fin d ↦ if a = b then 1 else 0 := by
    rw [Matrix.one_mulVec, one_smul]
  simpa only [v, mul_one] using
    Matrix.kronecker_mulVec_mul_of_mulVec_eq_smul hz h1

/-- End-to-end corollary of `prop:exact-clusters-deflation` starting from `ν_Q`-orthonormal
polynomials `φ_0, …, φ_k` and an orthonormal block `Q : Matrix (Fin n) (Fin d) ℝ`. -/
theorem exact_clusters_deflation_of_spectral_measure {n d k : ℕ} (hk : 0 < k) (hd : 0 < d)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {Q : Matrix (Fin n) (Fin d) ℝ} (hQ : Q.IsOrthonormalCols)
    (φ : Fin (k + 1) → ℝ[X])
    (hdeg : ∀ j : Fin (k + 1), (φ j).natDegree = (j : ℕ))
    (hlead : ∀ j : Fin (k + 1), 0 < (φ j).leadingCoeff)
    (horth : ∀ i j : Fin (k + 1),
      ∫ x, (φ i).eval x * (φ j).eval x ∂(spectralBlockMeasure hA Q) = if i = j then 1 else 0)
    (hS : IsUnit ((polyBlockBasis A Q φ)ᵀ * polyBlockBasis A Q φ)) :
    MeasureTheory.IsProbabilityMeasure (spectralBlockMeasure hA Q) ∧
      ∃ (J : Matrix (Fin k) (Fin k) ℝ) (betaK : ℝ), J.IsSymm ∧
        (∀ i j : Fin k, (i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ) → J i j = 0) ∧
        0 < betaK ∧
        let X := polyBlockBasis A Q φ
        let Y := polyBlockNext A Q φ
        let S := Xᵀ * X
        let C := Xᵀ * Y
        let D := Yᵀ * Y
        let Bk := polyBlockBoundary hk d betaK
        let PX := X * S⁻¹ * Xᵀ
        let Yperp := (1 - PX) * Y
        (A * X = X * (J ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) + Y * Bk) ∧
        (S⁻¹ * Xᵀ * A * X = J ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) + S⁻¹ * C * Bk) ∧
        (Yperpᵀ * Yperp = D - Cᵀ * S⁻¹ * C ∧ Yperp.rank = (D - Cᵀ * S⁻¹ * C).rank) ∧
        (X.rank = k * d ∧ Function.Injective X.mulVec) ∧
        (C = 0 →
          (S⁻¹ * Xᵀ * A * X).charpoly = J.charpoly ^ d ∧
          spectrum ℝ (S⁻¹ * Xᵀ * A * X) = spectrum ℝ J) := by
  obtain ⟨J, betaK, hJsymm, hJtri, hbeta, hRec⟩ :=
    exists_jacobi_recurrence_of_orthonormal_poly hk hA Q φ hdeg hlead horth
  obtain ⟨h1, h2, ⟨_, _, h3a, h3b⟩, h4, h5⟩ :=
    exact_clusters_deflation hk A Q φ J betaK hRec hS
  refine ⟨isProbabilityMeasure_spectralBlockMeasure hd hA hQ, J, betaK, hJsymm, hJtri, hbeta,
    h1, h2, ⟨h3a, h3b⟩, h4, fun hC ↦ ?_⟩
  obtain ⟨_, hch, _, hsp, _⟩ := h5 hC
  exact ⟨hch, hsp hd⟩

end ExactClusters

/-! ### Weyl Containment Interval and A Posteriori Ritz Bound (`\label{eq:ritz-posteriori}`) -/

section WeylAndPosteriori

private lemma dotProduct_self_eq_norm_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    v ⬝ᵥ v = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

private lemma mulVec_dotProduct {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M : Matrix ι₁ ι₂ ℝ) (x : ι₂ → ℝ) (z : ι₁ → ℝ) :
    (M *ᵥ x) ⬝ᵥ z = x ⬝ᵥ (Mᵀ *ᵥ z) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma dotProduct_kronecker_one_bounds {n k : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (x : Fin k × Fin n → ℝ) :
    let hAh := Matrix.isHermitian_iff_isSymm.mpr hA
    hAh.minEigenvalue * (x ⬝ᵥ x) ≤ x ⬝ᵥ (((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ A) *ᵥ x) ∧
      x ⬝ᵥ (((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ A) *ᵥ x) ≤ hAh.maxEigenvalue * (x ⬝ᵥ x) := by
  dsimp only
  let hAh := Matrix.isHermitian_iff_isSymm.mpr hA
  have hsum_xx : x ⬝ᵥ x = ∑ i : Fin k, (fun a ↦ x (i, a)) ⬝ᵥ (fun a ↦ x (i, a)) := by
    simp only [dotProduct, Fintype.sum_prod_type]
  have hsum_Ax : x ⬝ᵥ (((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ A) *ᵥ x) =
      ∑ i : Fin k, (fun a ↦ x (i, a)) ⬝ᵥ (A *ᵥ fun a ↦ x (i, a)) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [Matrix.kroneckerMap_apply]
    · intro l _ hli; simp [Matrix.kroneckerMap_apply, Ne.symm hli]
    · intro hi; exact False.elim (hi (Finset.mem_univ _))
  rw [hsum_xx, hsum_Ax, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ ↦ hAh.minEigenvalue_mul_dotProduct_le _,
    Finset.sum_le_sum fun i _ ↦ hAh.dotProduct_le_maxEigenvalue_mul _⟩

private lemma kronecker_one_minMax_eigenvalues {n k : ℕ} [NeZero n] [NeZero k]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    let hAh := Matrix.isHermitian_iff_isSymm.mpr hA
    let h1A : ((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ A).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr
        (by rw [Matrix.IsSymm, Matrix.transpose_kronecker, Matrix.transpose_one, hA.eq])
    hAh.minEigenvalue ≤ h1A.minEigenvalue ∧ h1A.maxEigenvalue ≤ hAh.maxEigenvalue := by
  let hAh := Matrix.isHermitian_iff_isSymm.mpr hA
  let h1A : ((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ A).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr
      (by rw [Matrix.IsSymm, Matrix.transpose_kronecker, Matrix.transpose_one, hA.eq])
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp⟩ := h1A.isLeast_range_eigenvalues_minEigenvalue.1
    let v := (h1A.eigenvectorBasis p).ofLp
    have hv1 : v ⬝ᵥ v = 1 := by
      have hn := h1A.eigenvectorBasis.orthonormal.1 p
      rw [dotProduct_self_eq_norm_sq]
      simp [v, hn]
    have hv_eig : ((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ A) *ᵥ v = h1A.eigenvalues p • v :=
      h1A.mulVec_eigenvectorBasis p
    have hq : v ⬝ᵥ (((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ A) *ᵥ v) = h1A.eigenvalues p := by
      rw [hv_eig, dotProduct_smul, hv1, smul_eq_mul, mul_one]
    have hlo := (dotProduct_kronecker_one_bounds hA v).1
    rw [hv1, mul_one, hq, hp] at hlo
    exact hlo
  · obtain ⟨p, hp⟩ := h1A.isGreatest_range_eigenvalues_maxEigenvalue.1
    let v := (h1A.eigenvectorBasis p).ofLp
    have hv1 : v ⬝ᵥ v = 1 := by
      have hn := h1A.eigenvectorBasis.orthonormal.1 p
      rw [dotProduct_self_eq_norm_sq]
      simp [v, hn]
    have hv_eig : ((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ A) *ᵥ v = h1A.eigenvalues p • v :=
      h1A.mulVec_eigenvectorBasis p
    have hq : v ⬝ᵥ (((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ A) *ᵥ v) = h1A.eigenvalues p := by
      rw [hv_eig, dotProduct_smul, hv1, smul_eq_mul, mul_one]
    have hhi := (dotProduct_kronecker_one_bounds hA v).2
    rw [hv1, mul_one, hq, hp] at hhi
    exact hhi

/-- Weyl eigenvalue containment interval for any unit Ritz pair `(θ, y)` of `T` under the
enlarged symmetric relation `((1 ⊗ₖ A + Δ) * VHat = VHat * T + WHat * H * E_kᵀ)`. -/
theorem weyl_interval_of_enlarged_lanczos {n k s : ℕ} [NeZero n] (hk : 0 < k)
    {r : Fin k → ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {Delta : Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ} (hDelta : Delta.IsSymm)
    {T : Matrix (BlockIdx r) (BlockIdx r) ℝ}
    {VHat : Matrix (Fin k × Fin n) (BlockIdx r) ℝ} (hVHat : VHat.IsOrthonormalCols)
    {WHat : Matrix (Fin k × Fin n) (Fin s) ℝ} (hVW : VHatᵀ * WHat = 0)
    {H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ}
    (hModel : ((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ A + Delta) * VHat =
      VHat * T + WHat * H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ)
    {θ : ℝ} {y : BlockIdx r → ℝ} (hy_eig : T *ᵥ y = θ • y)
    (hy_norm : ‖WithLp.toLp 2 y‖ = 1) :
    let hAh := Matrix.isHermitian_iff_isSymm.mpr hA
    hAh.minEigenvalue - Matrix.spectralNorm Delta ≤ θ ∧
      θ ≤ hAh.maxEigenvalue + Matrix.spectralNorm Delta := by
  dsimp only
  have : NeZero k := ⟨hk.ne'⟩
  let hAh := Matrix.isHermitian_iff_isSymm.mpr hA
  let h1A : ((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ A).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr
      (by rw [Matrix.IsSymm, Matrix.transpose_kronecker, Matrix.transpose_one, hA.eq])
  let hDh := Matrix.isHermitian_iff_isSymm.mpr hDelta
  let hEnl : (((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ A) + Delta).IsHermitian := h1A.add hDh
  have h1A_bounds := kronecker_one_minMax_eigenvalues (k := k) hA
  have hD_norm : ‖Delta‖ = Matrix.spectralNorm Delta := (Matrix.spectralNorm_eq_l2OpNorm Delta).symm
  have hD_eig := hDh.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue
  rw [hD_norm] at hD_eig
  have hD_min : -Matrix.spectralNorm Delta ≤ hDh.minEigenvalue := by
    have := abs_le.mp ((le_max_left _ _).trans_eq hD_eig.symm); exact this.1
  have hD_max : hDh.maxEigenvalue ≤ Matrix.spectralNorm Delta := by
    have := abs_le.mp ((le_max_right _ _).trans_eq hD_eig.symm); exact this.2
  have hWeyl_min : hAh.minEigenvalue - Matrix.spectralNorm Delta ≤ hEnl.minEigenvalue := by
    linarith [h1A.le_minEigenvalue_add hDh, h1A_bounds.1]
  have hWeyl_max : hEnl.maxEigenvalue ≤ hAh.maxEigenvalue + Matrix.spectralNorm Delta := by
    linarith [h1A.maxEigenvalue_add_le hDh, h1A_bounds.2]
  let yHat := VHat *ᵥ y
  have hy1 : y ⬝ᵥ y = 1 := by
    rw [dotProduct_self_eq_norm_sq, hy_norm, one_pow]
  have hyHat1 : yHat ⬝ᵥ yHat = 1 := by
    rw [show yHat ⬝ᵥ yHat = y ⬝ᵥ ((VHatᵀ * VHat) *ᵥ y) by
      dsimp only [yHat]; rw [mulVec_dotProduct, Matrix.mulVec_mulVec],
      Matrix.isOrthonormalCols_iff.mp hVHat, Matrix.one_mulVec, hy1]
  have hyHat_quad : yHat ⬝ᵥ ((((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ A) + Delta) *ᵥ yHat) = θ := by
    have hM := congrArg (· *ᵥ y) hModel
    rw [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hy_eig, Matrix.mulVec_smul] at hM
    dsimp only [yHat]
    rw [← Matrix.add_mulVec] at hM
    rw [hM, dotProduct_add,
      show (VHat *ᵥ y) ⬝ᵥ (θ • (VHat *ᵥ y)) = θ * (yHat ⬝ᵥ yHat) by
        rw [dotProduct_smul, smul_eq_mul], hyHat1, mul_one,
      show (VHat *ᵥ y) ⬝ᵥ ((WHat * H) *ᵥ ((blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ *ᵥ y)) =
        y ⬝ᵥ ((VHatᵀ * WHat) *ᵥ ((H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ) *ᵥ y)) by
        rw [mulVec_dotProduct]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc],
      hVW, Matrix.zero_mulVec, dotProduct_zero, add_zero]
  have hlo := hEnl.minEigenvalue_mul_dotProduct_le yHat
  have hhi := hEnl.dotProduct_le_maxEigenvalue_mul yHat
  rw [hyHat1, mul_one, hyHat_quad] at hlo hhi
  exact ⟨hWeyl_min.trans hlo, hhi.trans hWeyl_max⟩

/-- **A posteriori Ritz residual bound (`\label{eq:ritz-posteriori}`)**:
for `T *ᵥ y = θ • y` with `‖WithLp.toLp 2 y‖ = 1` under the enlarged model
`((1 ⊗ₖ A + Δ) * VHat = VHat * T + WHat * H * E_kᵀ)`,
`Metric.infDist θ (spectrum ℝ A) ≤ ‖WithLp.toLp 2 ((H * E_kᵀ) *ᵥ y)‖ + ‖Δ‖_2`. -/
theorem ritz_posteriori_of_enlarged_lanczos {n k s : ℕ} [NeZero n] (hk : 0 < k)
    {r : Fin k → ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {Delta : Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ}
    {T : Matrix (BlockIdx r) (BlockIdx r) ℝ}
    {VHat : Matrix (Fin k × Fin n) (BlockIdx r) ℝ} (hVHat : VHat.IsOrthonormalCols)
    {WHat : Matrix (Fin k × Fin n) (Fin s) ℝ} (hWHat : Matrix.spectralNorm WHat ≤ 1)
    {H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ}
    (hModel : ((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ A + Delta) * VHat =
      VHat * T + WHat * H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ)
    {θ : ℝ} {y : BlockIdx r → ℝ} (hy_eig : T *ᵥ y = θ • y)
    (hy_norm : ‖WithLp.toLp 2 y‖ = 1) :
    Metric.infDist θ (spectrum ℝ A) ≤
      ‖(WithLp.toLp 2 ((H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ) *ᵥ y) :
        EuclideanSpace ℝ (Fin s))‖ + Matrix.spectralNorm Delta := by
  let hAh := Matrix.isHermitian_iff_isSymm.mpr hA
  let yHat := VHat *ᵥ y
  let resHat := ((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ A - θ • (1 : Matrix (Fin k × Fin n) _ ℝ)) *ᵥ yHat
  have hyHat_norm : ‖(WithLp.toLp 2 yHat : EuclideanSpace ℝ (Fin k × Fin n))‖ = 1 := by
    have hy1 : y ⬝ᵥ y = 1 := by
      rw [dotProduct_self_eq_norm_sq, hy_norm, one_pow]
    have hsq : ‖(WithLp.toLp 2 yHat : EuclideanSpace ℝ (Fin k × Fin n))‖ ^ 2 = 1 := by
      rw [← dotProduct_self_eq_norm_sq]
      rw [show yHat ⬝ᵥ yHat = y ⬝ᵥ ((VHatᵀ * VHat) *ᵥ y) by
        dsimp only [yHat]; rw [mulVec_dotProduct, Matrix.mulVec_mulVec],
        Matrix.isOrthonormalCols_iff.mp hVHat, Matrix.one_mulVec, hy1]
    nlinarith [norm_nonneg (WithLp.toLp 2 yHat : EuclideanSpace ℝ (Fin k × Fin n))]
  have hlower_sq :
      (Metric.infDist θ (spectrum ℝ A) *
        ‖(WithLp.toLp 2 yHat : EuclideanSpace ℝ (Fin k × Fin n))‖) ^ 2 ≤
      ‖(WithLp.toLp 2 resHat : EuclideanSpace ℝ (Fin k × Fin n))‖ ^ 2 := by
    let u : Fin k → EuclideanSpace ℝ (Fin n) := fun i ↦ WithLp.toLp 2 (fun a ↦ yHat (i, a))
    have hyHat_sq : ‖(WithLp.toLp 2 yHat : EuclideanSpace ℝ (Fin k × Fin n))‖ ^ 2 =
        ∑ i : Fin k, ‖u i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq]
    have hrow : ∀ (i : Fin k) (a : Fin n),
        (((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ A) *ᵥ yHat) (i, a) =
          (A *ᵥ fun b ↦ yHat (i, b)) a := fun i a ↦ by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single i]
      · simp [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply]
      · intro l _ hli
        exact Finset.sum_eq_zero fun b _ ↦ by
          simp [Matrix.kroneckerMap_apply, Ne.symm hli]
      · intro hi; exact False.elim (hi (Finset.mem_univ _))
    have hres_sq : ‖(WithLp.toLp 2 resHat : EuclideanSpace ℝ (Fin k × Fin n))‖ ^ 2 =
        ∑ i : Fin k, ‖(A - θ • 1).toEuclideanLin (u i)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      congr 2
      change resHat (i, a) = ((A - θ • 1) *ᵥ (u i).ofLp) a
      simp only [resHat, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, hrow i a]
      rfl
    rw [mul_pow, hyHat_sq, Finset.mul_sum, hres_sq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg Metric.infDist_nonneg (norm_nonneg _))
      (infDist_spectrum_mul_norm_le hAh θ (u i)).1 2
  have hlower : Metric.infDist θ (spectrum ℝ A) ≤
      ‖(WithLp.toLp 2 resHat : EuclideanSpace ℝ (Fin k × Fin n))‖ := by
    have hle := (sq_le_sq₀ (mul_nonneg Metric.infDist_nonneg (norm_nonneg _))
      (norm_nonneg _)).mp hlower_sq
    simpa [hyHat_norm] using hle
  have hres_eq : (WithLp.toLp 2 resHat : EuclideanSpace ℝ (Fin k × Fin n)) =
      WHat.toEuclideanLin
          (WithLp.toLp 2 ((H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ) *ᵥ y)) -
        Delta.toEuclideanLin (WithLp.toLp 2 yHat) := by
    apply WithLp.ofLp_injective 2
    ext p
    have hM := congrFun (congrArg (· *ᵥ y) hModel) p
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.add_mulVec,
      ← Matrix.mulVec_mulVec, hy_eig, Matrix.mulVec_smul, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec] at hM
    change resHat p =
      (WHat *ᵥ ((H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ) *ᵥ y)) p -
        (Delta *ᵥ yHat) p
    have hres_p : resHat p =
        (((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ A) *ᵥ yHat) p - θ * yHat p := by
      simp [resHat, Matrix.sub_mulVec, Matrix.smul_mulVec]
    rw [hres_p]
    simp only [yHat, Matrix.mulVec_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hM ⊢
    linarith
  have hupper : ‖(WithLp.toLp 2 resHat : EuclideanSpace ℝ (Fin k × Fin n))‖ ≤
      ‖(WithLp.toLp 2 ((H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ) *ᵥ y) :
        EuclideanSpace ℝ (Fin s))‖ + Matrix.spectralNorm Delta := by
    rw [hres_eq]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · have h := WHat.norm_toEuclideanLin_le_spectralNorm
        (WithLp.toLp 2 ((H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ) *ᵥ y))
      exact h.trans (mul_le_of_le_one_left (norm_nonneg _) hWHat)
    · have h := Delta.norm_toEuclideanLin_le_spectralNorm (WithLp.toLp 2 yHat)
      exact h.trans_eq (by rw [hyHat_norm, mul_one])
  exact hlower.trans hupper

/-- Combined Weyl interval and a posteriori Ritz bound (`\label{eq:ritz-posteriori}`) for any
unit eigenpair `(θ, y)` of `T`. -/
theorem weyl_and_posteriori_of_enlarged_lanczos {n k s : ℕ} [NeZero n] (hk : 0 < k)
    {r : Fin k → ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {Delta : Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ} (hDelta : Delta.IsSymm)
    {T : Matrix (BlockIdx r) (BlockIdx r) ℝ}
    {VHat : Matrix (Fin k × Fin n) (BlockIdx r) ℝ} (hVHat : VHat.IsOrthonormalCols)
    {WHat : Matrix (Fin k × Fin n) (Fin s) ℝ} (hVW : VHatᵀ * WHat = 0)
    (hWHat : Matrix.spectralNorm WHat ≤ 1)
    {H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ}
    (hModel : ((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ A + Delta) * VHat =
      VHat * T + WHat * H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ)
    {θ : ℝ} {y : BlockIdx r → ℝ} (hy_eig : T *ᵥ y = θ • y)
    (hy_norm : ‖WithLp.toLp 2 y‖ = 1) :
    let hAh := Matrix.isHermitian_iff_isSymm.mpr hA
    hAh.minEigenvalue - Matrix.spectralNorm Delta ≤ θ ∧
      θ ≤ hAh.maxEigenvalue + Matrix.spectralNorm Delta ∧
      Metric.infDist θ (spectrum ℝ A) ≤
        ‖(WithLp.toLp 2 ((H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ) *ᵥ y) :
          EuclideanSpace ℝ (Fin s))‖ + Matrix.spectralNorm Delta :=
  let hw := weyl_interval_of_enlarged_lanczos hk hA hDelta hVHat hVW hModel hy_eig hy_norm
  ⟨hw.1, hw.2, ritz_posteriori_of_enlarged_lanczos hk hA hVHat hWHat hModel hy_eig hy_norm⟩

/-- Every eigenvalue `θ ∈ spectrum ℝ T` of symmetric `T` lies in
`[λ_min(A) - ‖Δ‖_2, λ_max(A) + ‖Δ‖_2]`. -/
theorem weyl_interval_spectrum_of_enlarged_lanczos {n k s : ℕ} [NeZero n] (hk : 0 < k)
    {r : Fin k → ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {Delta : Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ} (hDelta : Delta.IsSymm)
    {T : Matrix (BlockIdx r) (BlockIdx r) ℝ} (hT : T.IsSymm)
    {VHat : Matrix (Fin k × Fin n) (BlockIdx r) ℝ} (hVHat : VHat.IsOrthonormalCols)
    {WHat : Matrix (Fin k × Fin n) (Fin s) ℝ} (hVW : VHatᵀ * WHat = 0)
    {H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ}
    (hModel : ((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ A + Delta) * VHat =
      VHat * T + WHat * H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ)
    {θ : ℝ} (hθ : θ ∈ spectrum ℝ T) :
    let hAh := Matrix.isHermitian_iff_isSymm.mpr hA
    hAh.minEigenvalue - Matrix.spectralNorm Delta ≤ θ ∧
      θ ≤ hAh.maxEigenvalue + Matrix.spectralNorm Delta := by
  let hTh := Matrix.isHermitian_iff_isSymm.mpr hT
  rw [hTh.spectrum_real_eq_range_eigenvalues] at hθ
  obtain ⟨i, rfl⟩ := hθ
  exact weyl_interval_of_enlarged_lanczos hk hA hDelta hVHat hVW hModel
    (hTh.mulVec_eigenvectorBasis i) (hTh.eigenvectorBasis.orthonormal.1 i)

end WeylAndPosteriori

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete `n = 4, d = 2, k = 2` witness instantiating `prop:exact-clusters-deflation`
with `C = 0`, repeated eigenvalues `±1` of multiplicity `2` in `(J ⊗ I_2)` (`charpoly = (X² - 1)²`),
and full column rank `X.rank = 4`. -/
theorem exact_clusters_fin_four_witness :
    let A : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]
    let Q : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 0, 0; 0, 1; 0, 0]
    let φ : Fin 3 → ℝ[X] := ![1, Polynomial.X, Polynomial.X ^ 2 - 1]
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let S := (polyBlockBasis A Q φ)ᵀ * polyBlockBasis A Q φ
    let C := (polyBlockBasis A Q φ)ᵀ * polyBlockNext A Q φ
    A.IsSymm ∧ Q.IsOrthonormalCols ∧
      IsUnit S ∧ C = 0 ∧
      (polyBlockBasis A Q φ).rank = 4 ∧
      (S⁻¹ * (polyBlockBasis A Q φ)ᵀ * A * polyBlockBasis A Q φ).charpoly = J.charpoly ^ 2 ∧
      (S⁻¹ * (polyBlockBasis A Q φ)ᵀ * A * polyBlockBasis A Q φ).charpoly.rootMultiplicity 1 =
        2 := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]
  let Q : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 0, 0; 0, 1; 0, 0]
  let φ : Fin 3 → ℝ[X] := ![1, Polynomial.X, Polynomial.X ^ 2 - 1]
  let J : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  let X := polyBlockBasis A Q φ
  let S := Xᵀ * X
  have hA : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hQ : Q.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_four]
  have hφ0 : φ ⟨0, by decide⟩ = 1 := rfl
  have hφ1 : φ ⟨1, by decide⟩ = Polynomial.X := rfl
  have hφ2 : φ ⟨2, Nat.lt_succ_self 2⟩ = Polynomial.X ^ 2 - 1 := rfl
  have hRec : ∀ j : Fin 2,
      Polynomial.X * φ ⟨j.1, Nat.lt_succ_of_lt j.2⟩ =
        (∑ i : Fin 2, J i j • φ ⟨i.1, Nat.lt_succ_of_lt i.2⟩) +
          if (j : ℕ) = 1 then (1 : ℝ) • φ ⟨2, Nat.lt_succ_self 2⟩ else 0 := by
    intro j; fin_cases j
    · change Polynomial.X * 1 = (∑ i : Fin 2, J i 0 • φ ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + 0
      rw [add_zero, Fin.sum_univ_two]
      simp [J, φ]
    · change Polynomial.X * Polynomial.X =
          (∑ i : Fin 2, J i 1 • φ ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + (1 : ℝ) • (Polynomial.X ^ 2 - 1)
      rw [Fin.sum_univ_two]
      simp [J, φ]
      ring
  have hS_eq : S = 1 := by
    ext p q
    rcases p with ⟨ip, ap⟩; rcases q with ⟨iq, aq⟩
    dsimp only [S]
    rw [Matrix.mul_apply, Matrix.one_apply]
    fin_cases ip <;> fin_cases iq <;> fin_cases ap <;> fin_cases aq <;>
      simp [X, polyBlockBasis, A, Q, φ, Fin.sum_univ_four]
  have hS : IsUnit S := by
    rw [hS_eq]; exact isUnit_one
  have hA2 : A * A = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_four]
  have hY : polyBlockNext A Q φ = 0 := by
    rw [polyBlockNext_def, hφ2, map_sub, map_pow, map_one, Polynomial.aeval_X,
      show A ^ 2 = A * A from sq A, hA2, sub_self, Matrix.zero_mul]
  have hC : Xᵀ * polyBlockNext A Q φ = 0 := by rw [hY, Matrix.mul_zero]
  obtain ⟨_, _, _, hrank, h5⟩ := exact_clusters_deflation (by norm_num : 0 < 2) A Q φ J 1 hRec hS
  obtain ⟨_, hchar, hmult, _, _⟩ := h5 hC
  have hJchar : J.charpoly = Polynomial.X ^ 2 - 1 := by
    rw [Matrix.charpoly_fin_two]
    simp [J, Matrix.trace, Matrix.det_fin_two]
    ring
  have hmult1 :
      (S⁻¹ * Xᵀ * A * X).charpoly.rootMultiplicity 1 = 2 := by
    rw [hmult 1, hJchar]
    have hfac : Polynomial.X ^ 2 - (1 : ℝ[X]) =
        (Polynomial.X - Polynomial.C 1) * (Polynomial.X + Polynomial.C 1) := by
      simp only [map_one]; ring
    have hne1 : Polynomial.X + Polynomial.C (1 : ℝ) ≠ 0 := fun h ↦ by
      have := congrArg (Polynomial.eval 0) h
      simp at this
    rw [hfac, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 1) hne1),
      Polynomial.rootMultiplicity_X_sub_C]
    have hne0 : (Polynomial.X + Polynomial.C (1 : ℝ)).rootMultiplicity 1 = 0 :=
      Polynomial.rootMultiplicity_eq_zero (by simp)
    rw [hne0]
    norm_num
  exact ⟨hA, hQ, hS, hC, by simpa using hrank.1, hchar, hmult1⟩

/-- Concrete `n = 4, d = 2, k = 1` witness with `C ≠ 0` and nonzero Schur complement
`(D - Cᵀ S⁻¹ C).rank = 2` (showing `rank(Y_⊥) = rank(D - Cᵀ S⁻¹ C) = 2`). -/
theorem exact_clusters_nonzero_schur_witness :
    let A : Matrix (Fin 4) (Fin 4) ℝ := !![3, 4, 0, 0; 4, 3, 0, 0; 0, 0, -3, 4; 0, 0, 4, -3]
    let Q : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 0, 0; 0, 1; 0, 0]
    let φ : Fin 2 → ℝ[X] := ![1, ((1 / 5 : ℝ) • Polynomial.X)]
    let X := polyBlockBasis A Q φ
    let Y := polyBlockNext A Q φ
    let S := Xᵀ * X
    let C := Xᵀ * Y
    let D := Yᵀ * Y
    let Yperp := (1 - X * S⁻¹ * Xᵀ) * Y
    A.IsSymm ∧ Q.IsOrthonormalCols ∧ IsUnit S ∧ C ≠ 0 ∧
      Yperp.rank = 2 ∧ (D - Cᵀ * S⁻¹ * C).rank = 2 := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := !![3, 4, 0, 0; 4, 3, 0, 0; 0, 0, -3, 4; 0, 0, 4, -3]
  let Q : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 0, 0; 0, 1; 0, 0]
  let φ : Fin 2 → ℝ[X] := ![1, ((1 / 5 : ℝ) • Polynomial.X)]
  let J : Matrix (Fin 1) (Fin 1) ℝ := 0
  have hA : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hQ : Q.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_four]
  have hφ0 : φ ⟨0, by decide⟩ = 1 := rfl
  have hφ1 : φ ⟨1, by decide⟩ = (1 / 5 : ℝ) • Polynomial.X := rfl
  have hRec : ∀ j : Fin 1,
      Polynomial.X * φ ⟨j.1, Nat.lt_succ_of_lt j.2⟩ =
        (∑ i : Fin 1, J i j • φ ⟨i.1, Nat.lt_succ_of_lt i.2⟩) +
          if (j : ℕ) = 0 then (5 : ℝ) • φ ⟨1, Nat.lt_succ_self 1⟩ else 0 := by
    intro j; fin_cases j
    simp only [↓reduceIte, Fin.sum_univ_one, hφ0, hφ1, J, Matrix.zero_apply, zero_smul, zero_add,
      mul_one, smul_smul]
    norm_num
  have hX_eq : ∀ r p, polyBlockBasis A Q φ r p = Q r p.2 := fun r p ↦ by
    rcases p with ⟨ip, ap⟩; fin_cases ip
    rw [polyBlockBasis_apply, hφ0, map_one, Matrix.one_mul]
  have hX_ent : polyBlockBasis A Q φ = Matrix.of fun r p ↦ Q r p.2 := Matrix.ext hX_eq
  have hY_eq : polyBlockNext A Q φ = !![3 / 5, 0; 4 / 5, 0; 0, -3 / 5; 0, 4 / 5] := by
    rw [polyBlockNext_def, hφ1, map_smul, Polynomial.aeval_X, Matrix.smul_mul]
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [A, Q, Matrix.mul_apply, Fin.sum_univ_four]
  have hS_eq : (polyBlockBasis A Q φ)ᵀ * polyBlockBasis A Q φ = 1 := by
    ext ⟨ip, ap⟩ ⟨iq, aq⟩
    fin_cases ip; fin_cases iq
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, hX_eq]
    fin_cases ap <;> fin_cases aq <;> simp [Q, Fin.sum_univ_four]
  have hS : IsUnit ((polyBlockBasis A Q φ)ᵀ * polyBlockBasis A Q φ) := by
    rw [hS_eq]; exact isUnit_one
  have hC_ne : (polyBlockBasis A Q φ)ᵀ * polyBlockNext A Q φ ≠ 0 := by
    intro h0
    have he := congrFun (congrFun h0 (0, 0)) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hX_eq, hY_eq, Matrix.zero_apply,
      Fin.sum_univ_four, Q] at he
    norm_num at he
  obtain ⟨_, _, ⟨_, _, _, hrank_eq⟩, _, _⟩ :=
    exact_clusters_deflation (by norm_num : 0 < 1) A Q φ J 5 hRec hS
  have hSchur_eq : (polyBlockNext A Q φ)ᵀ * polyBlockNext A Q φ -
      ((polyBlockBasis A Q φ)ᵀ * polyBlockNext A Q φ)ᵀ *
        ((polyBlockBasis A Q φ)ᵀ * polyBlockBasis A Q φ)⁻¹ *
        ((polyBlockBasis A Q φ)ᵀ * polyBlockNext A Q φ) =
      Matrix.diagonal ![(16 / 25 : ℝ), 16 / 25] := by
    rw [hS_eq, inv_one, Matrix.mul_one, hX_ent, hY_eq]
    ext a b
    fin_cases a <;> fin_cases b <;>
      (simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.diagonal_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two,
        Fin.sum_univ_four]
       norm_num [Q])
  have hSchur_unit : IsUnit (Matrix.diagonal ![(16 / 25 : ℝ), 16 / 25]) :=
    Matrix.isUnit_iff_isUnit_det _ |>.mpr (by rw [Matrix.det_diagonal]; norm_num)
  have hSchur_rank : (Matrix.diagonal ![(16 / 25 : ℝ), 16 / 25]).rank = 2 := by
    simpa using Matrix.rank_of_isUnit _ hSchur_unit
  rw [hSchur_eq] at hrank_eq
  refine ⟨hA, hQ, hS, hC_ne, ?_, by rw [hSchur_eq]; exact hSchur_rank⟩
  rw [hrank_eq, hSchur_rank]

/-- Concrete `n = 2, k = 1` witness instantiating `weyl_and_posteriori_of_enlarged_lanczos`
with `Δ ≠ 0` and nontrivial boundary coupling `H = 1`. -/
theorem ritz_posteriori_enlarged_witness :
    let r : Fin 1 → ℕ := fun _ ↦ 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let Delta : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ :=
      Matrix.of fun p q ↦ if p = ((0 : Fin 1), (1 : Fin 2)) ∧ q = (0, 1) then 1 else 0
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let y : BlockIdx r → ℝ := fun _ ↦ 1
    let hAh := (Matrix.isHermitian_iff_isSymm (A := A)).mpr
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [A])
    Delta ≠ 0 ∧
      hAh.minEigenvalue - Matrix.spectralNorm Delta ≤ 2 ∧
      2 ≤ hAh.maxEigenvalue + Matrix.spectralNorm Delta ∧
      Metric.infDist 2 (spectrum ℝ A) ≤
        ‖(WithLp.toLp 2 ((H * (blockInj r 0)ᵀ) *ᵥ y) : EuclideanSpace ℝ (Fin 1))‖ +
          Matrix.spectralNorm Delta := by
  let r : Fin 1 → ℕ := fun _ ↦ 1
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
  let Delta : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ :=
    Matrix.of fun p q ↦ if p = ((0 : Fin 1), (1 : Fin 2)) ∧ q = (0, 1) then 1 else 0
  let T : Matrix (BlockIdx r) (BlockIdx r) ℝ := Matrix.of fun _ _ ↦ 2
  let VHat : Matrix (Fin 1 × Fin 2) (BlockIdx r) ℝ :=
    Matrix.of fun p _ ↦ if p = (0, 0) then 1 else 0
  let WHat : Matrix (Fin 1 × Fin 2) (Fin 1) ℝ :=
    Matrix.of fun p _ ↦ if p = (0, 1) then 1 else 0
  let H : Matrix (Fin 1) (Fin 1) ℝ := 1
  let y : BlockIdx r → ℝ := fun _ ↦ 1
  have hA : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hDelta : Delta.IsSymm := by
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i; fin_cases j; fin_cases a <;> fin_cases b <;> simp [Delta]
  have hVHat : VHat.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr <| by
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i; fin_cases j; fin_cases a; fin_cases b
    simp [VHat, Matrix.mul_apply]
  have hVW : VHatᵀ * WHat = 0 := by
    ext ⟨i, a⟩ j
    fin_cases i; fin_cases a; fin_cases j
    simp [VHat, WHat, Matrix.mul_apply]
  have hWHat : Matrix.spectralNorm WHat ≤ 1 :=
    (Matrix.isOrthonormalCols_iff.mpr <| by
      ext i j; fin_cases i; fin_cases j
      simp [WHat, Matrix.mul_apply]).spectralNorm_le_one
  have hModel : ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ A + Delta) * VHat =
      VHat * T + WHat * H * (blockInj r 0)ᵀ := by
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i; fin_cases j; fin_cases a <;> fin_cases b <;>
      simp [A, Delta, T, VHat, WHat, H, Matrix.mul_apply, blockInj_apply]
  have hy_eig : T *ᵥ y = (2 : ℝ) • y := by
    ext ⟨i, a⟩; fin_cases i; fin_cases a; simp [T, y, Matrix.mulVec, dotProduct]
  have hy_norm : ‖WithLp.toLp 2 y‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [y]
  have hD_ne : Delta ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h (0, 1)) (0, 1)
    simp [Delta] at this
  have hw := weyl_and_posteriori_of_enlarged_lanczos (by norm_num : 0 < 1) hA hDelta hVHat hVW hWHat
    hModel hy_eig hy_norm
  exact ⟨hD_ne, hw.1, hw.2.1, hw.2.2⟩

end Witnesses

end Papers.arxiv_2609_08066
