module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Hrobat, Yuji Nakatsukasa, "Matrix
   Perturbation Theory in the Tangent Space of Isospectral Matrices", arXiv:2602.22084,
   https://arxiv.org/abs/2602.22084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.JordanWielandtSpectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2602_22084.HermitianPerturbation
public import TauCeti.Analysis.Matrix.SingularValues

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Singular Values in the Constant-Singular-Value Tangent Space

This module formalizes the first part of Section 7 (`sec:svd`) of Francesco Hrobat and Yuji
Nakatsukasa, *Matrix Perturbation Theory in the Tangent Space of Isospectral Matrices*
(`arXiv:2602.22084`):

1. **Section 7.1 — SVD tangent space and first-order annihilation**: the tangent space predicate
   `IsSVDTangent` (`E = S₁ * A + A * S₂` with `S₁ᴴ = -S₁`, `S₂ᴴ = -S₂`) and first-order singular
   value annihilation `re_inner_svdTangent_eq_zero`.
2. **Section 7.2 — Explicit SVD tangent partners**: skew-Hermitian left and right generators
   `svdTangentLeftPartner` and `svdTangentRightPartner` for rectangular diagonal matrices
   `[diagonal σ; 0]` with pairwise distinct nonzero singular values.
3. **Section 7.3 — Non-asymptotic unitary-flow SVD tangent bound**: exact unitary-flow estimate
   `abs_singularValues_sub_svdTangent_le` bounding
   `|(A + E).toEuclideanLin.singularValues k - A.toEuclideanLin.singularValues k|` by
   `(1 / 2) * ‖S₁ ^ 2 * A + (2 : 𝕜) • (S₁ * A * S₂) + A * S₂ ^ 2‖ ≤ (1 / 2) * ‖E‖ * (‖S₁‖ + ‖S₂‖)`.
4. **Section 7.4 — Jordan–Wielandt unitary block reduction**: the Hermitian unitary `3 × 3` block
   matrix `jordanWielandtUnitary`, the exact conjugation identity
   `jordanWielandtUnitary_conj_blockDilation`, and the explicit specialization to SVD tangent
   perturbations `E = S₁ * D₀ + D₀ * S₂` (`svdTangent_fromBlocks_fromRows_eq`,
   `jordanWielandtUnitary_conj_blockDilation_svdTangent`, and
   `diag_add_conjTranspose_svdTangent_eq_zero`).

## Main declarations

- `IsSVDTangent`, `isSVDTangent_def`, `isSVDTangent_iff`, `isSVDTangent_zero`,
  `re_inner_svdTangent_eq_zero`, `re_inner_isSVDTangent_eq_zero`: SVD tangent space predicate and
  first-order singular value annihilation.
- `svdTangentLeftPartner`, `svdTangentLeftPartner_def`, `svdTangentRightPartner`,
  `svdTangentRightPartner_def`, `svdTangentRightPartner_apply`,
  `svdTangentLeftPartner_conjTranspose`, `svdTangentRightPartner_conjTranspose`,
  `svdTangentPartner_mul_add_mul`: explicit skew-Hermitian SVD tangent partners.
- `abs_singularValues_sub_svdTangent_le`: non-asymptotic unitary-flow singular value perturbation
  bound.
- `jordanWielandtUnitary`, `jordanWielandtUnitary_def`, `jordanWielandtUnitary_apply`,
  `jordanWielandtUnitary_conjTranspose`, `jordanWielandtUnitary_conjTranspose_mul_self`,
  `jordanWielandtUnitary_mul_conjTranspose`, `jordanWielandtPermEquiv`,
  `jordanWielandtPermEquiv_inl_inl`, `jordanWielandtPermEquiv_inl_inr`,
  `jordanWielandtPermEquiv_inr`, `jordanWielandtUnitary_conj_blockDilation`,
  `svdTangent_fromBlocks_fromRows_eq`, `diag_add_conjTranspose_svdTangent_eq_zero`,
  `jordanWielandtUnitary_conj_blockDilation_svdTangent`: Jordan–Wielandt `3 × 3` unitary block
  reduction and its SVD-tangent specialization.

## Source correspondence

- Section 7 (`sec:svd`, `main.tex`, lines 1068–1160):
  - Tangent space and first-order annihilation (lines 1068–1086): `IsSVDTangent`,
    `re_inner_svdTangent_eq_zero`, `re_inner_isSVDTangent_eq_zero`.
  - Remark (lines 1088–1097): `svdTangentLeftPartner`, `svdTangentRightPartner`,
    `svdTangentLeftPartner_conjTranspose`, `svdTangentRightPartner_conjTranspose`,
    `svdTangentPartner_mul_add_mul`.
  - Unitary-flow bound (lines 1099–1115): `abs_singularValues_sub_svdTangent_le`.
  - Jordan–Wielandt `3 × 3` reduction and `E₁, E₂` tangent specialization (lines 1118–1160):
    `jordanWielandtUnitary`, `jordanWielandtUnitary_conj_blockDilation`,
    `svdTangent_fromBlocks_fromRows_eq`, `diag_add_conjTranspose_svdTangent_eq_zero`,
    `jordanWielandtUnitary_conj_blockDilation_svdTangent`.

## Formalization Notes

1. **Remark in Section 7 (`main.tex`, lines 1090–1091)**: For complex matrices, the formulas for
   `S₁(i, j)` and `S₂(i, j)` print `E(j, i)` instead of `\overline{E(j, i)}`, so `S₁` and `S₂`
   fail to be skew-Hermitian when `E(j, i)` is non-real. Conjugating `E(j, i)`
   (`star (E (Sum.inl j) i)`) makes both partners skew-Hermitian over `ℝ` and `ℂ` while
   preserving `S₁ * D₀ + D₀ * S₂ = E`.
2. **Non-asymptotic SVD tangent bound (`main.tex`, line 1114)**: The printed norm
   `‖S₁^2 * A + S₁ * A * S₂ + S₂ * A * S₁ + A * S₂^2‖` replaces the second `S₁ * A * S₂` (from
   line 1109) with `S₂ * A * S₁`, which is ill-typed when `m ≠ n` and fails even when `m = n = 2`
   (witnessed by `svdTangent_bound_printed_counterexample` in
   `Papers/arxiv_2602_22084/SVDJordanErrataWitnesses.lean`). The repaired expression
   `S₁^2 * A + (2 : 𝕜) • (S₁ * A * S₂) + A * S₂^2` holds for all `m, n`.
-/

@[expose] public section

noncomputable section

open Filter Metric Topology
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2602_22084

/-! ### Section 7.1: SVD Tangent Space and First-Order Annihilation -/

section SVDTangent

/-- A perturbation `E : Matrix m n 𝕜` lies in the tangent space of the constant-singular-value
manifold at `A` when `E = S₁ * A + A * S₂` for skew-Hermitian `S₁` and `S₂`. -/
def IsSVDTangent {m n 𝕜 : Type*} [Fintype m] [Fintype n] [Ring 𝕜] [StarRing 𝕜]
    (A E : Matrix m n 𝕜) : Prop :=
  ∃ (S₁ : Matrix m m 𝕜) (S₂ : Matrix n n 𝕜), S₁ᴴ = -S₁ ∧ S₂ᴴ = -S₂ ∧ E = S₁ * A + A * S₂

/-- Definitional characterization of `IsSVDTangent`. -/
theorem isSVDTangent_def {m n 𝕜 : Type*} [Fintype m] [Fintype n] [Ring 𝕜] [StarRing 𝕜]
    (A E : Matrix m n 𝕜) :
    IsSVDTangent A E ↔
      ∃ (S₁ : Matrix m m 𝕜) (S₂ : Matrix n n 𝕜), S₁ᴴ = -S₁ ∧ S₂ᴴ = -S₂ ∧ E = S₁ * A + A * S₂ :=
  Iff.rfl

/-- Characterization of `IsSVDTangent A E`. -/
@[simp, grind =]
theorem isSVDTangent_iff {m n 𝕜 : Type*} [Fintype m] [Fintype n] [Ring 𝕜] [StarRing 𝕜]
    (A E : Matrix m n 𝕜) :
    IsSVDTangent A E ↔
      ∃ (S₁ : Matrix m m 𝕜) (S₂ : Matrix n n 𝕜), S₁ᴴ = -S₁ ∧ S₂ᴴ = -S₂ ∧ E = S₁ * A + A * S₂ :=
  Iff.rfl

/-- The zero matrix lies in the SVD tangent space of every matrix `A`. -/
theorem isSVDTangent_zero {m n 𝕜 : Type*} [Fintype m] [Fintype n] [Ring 𝕜] [StarRing 𝕜]
    (A : Matrix m n 𝕜) : IsSVDTangent A 0 :=
  ⟨0, 0, by simp, by simp, by simp⟩

/-- First-order singular value annihilation: if `A *ᵥ v = σ • u` and `Aᴴ *ᵥ u = σ • v` (`σ : ℝ`)
and `S₁, S₂` are skew-Hermitian, then `Re ⟪u, (S₁ * A + A * S₂) *ᵥ v⟫_𝕜 = 0`. -/
theorem re_inner_svdTangent_eq_zero {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {A : Matrix m n 𝕜} {S₁ : Matrix m m 𝕜} {S₂ : Matrix n n 𝕜}
    (hS₁ : S₁ᴴ = -S₁) (hS₂ : S₂ᴴ = -S₂) {σ : ℝ}
    {u : EuclideanSpace 𝕜 m} {v : EuclideanSpace 𝕜 n}
    (hAv : A *ᵥ v.ofLp = (σ : 𝕜) • u.ofLp) (hAu : Aᴴ *ᵥ u.ofLp = (σ : 𝕜) • v.ofLp) :
    RCLike.re ⟪u, WithLp.toLp 2 ((S₁ * A + A * S₂) *ᵥ v.ofLp)⟫_𝕜 = 0 := by
  classical
  have hsplit : WithLp.toLp 2 ((S₁ * A + A * S₂) *ᵥ v.ofLp) =
      (σ : 𝕜) • WithLp.toLp 2 (S₁ *ᵥ u.ofLp) +
        A.toEuclideanLin (WithLp.toLp 2 (S₂ *ᵥ v.ofLp)) := by
    ext i
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_smul,
      PiLp.add_apply, PiLp.smul_apply, Matrix.toLpLin_apply, smul_eq_mul, Pi.add_apply,
      Pi.smul_apply]
  have h1 : RCLike.re ⟪u, (σ : 𝕜) • WithLp.toLp 2 (S₁ *ᵥ u.ofLp)⟫_𝕜 = 0 := by
    rw [inner_smul_right, RCLike.re_ofReal_mul, re_inner_skewHermitian_self hS₁ u, mul_zero]
  have h2 : RCLike.re ⟪u, A.toEuclideanLin (WithLp.toLp 2 (S₂ *ᵥ v.ofLp))⟫_𝕜 = 0 := by
    have hadj : ⟪u, A.toEuclideanLin (WithLp.toLp 2 (S₂ *ᵥ v.ofLp))⟫_𝕜 =
        (σ : 𝕜) * ⟪v, WithLp.toLp 2 (S₂ *ᵥ v.ofLp)⟫_𝕜 := by
      rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      have hAu' : Aᴴ.toEuclideanLin u = (σ : 𝕜) • v := by
        ext j; exact congrFun hAu j
      rw [hAu', inner_smul_left, RCLike.conj_ofReal]
    rw [hadj, RCLike.re_ofReal_mul, re_inner_skewHermitian_self hS₂ v, mul_zero]
  rw [hsplit, inner_add_right, map_add, h1, h2, add_zero]

/-- Corollary of `re_inner_svdTangent_eq_zero` for any `E` satisfying `IsSVDTangent A E`. -/
theorem re_inner_isSVDTangent_eq_zero {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {A E : Matrix m n 𝕜} (hE : IsSVDTangent A E) {σ : ℝ}
    {u : EuclideanSpace 𝕜 m} {v : EuclideanSpace 𝕜 n}
    (hAv : A *ᵥ v.ofLp = (σ : 𝕜) • u.ofLp) (hAu : Aᴴ *ᵥ u.ofLp = (σ : 𝕜) • v.ofLp) :
    RCLike.re ⟪u, WithLp.toLp 2 (E *ᵥ v.ofLp)⟫_𝕜 = 0 := by
  obtain ⟨S₁, S₂, hS₁, hS₂, rfl⟩ := hE
  exact re_inner_svdTangent_eq_zero hS₁ hS₂ hAv hAu

end SVDTangent

/-! ### Section 7.2: Explicit SVD Tangent Partners -/

section SVDTangentPartners

/-- Explicit skew-Hermitian left tangent partner `S₁ : Matrix (n ⊕ p) (n ⊕ p) 𝕜` for a diagonal
rectangular matrix `[diagonal σ; 0]` and perturbation `E : Matrix (n ⊕ p) n 𝕜` with zero top
diagonal and arbitrary skew-Hermitian lower-right block `S₁₂₂`. -/
def svdTangentLeftPartner {n p 𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]
    (σ : n → ℝ) (E : Matrix (n ⊕ p) n 𝕜) (S₁₂₂ : Matrix p p 𝕜) :
    Matrix (n ⊕ p) (n ⊕ p) 𝕜 :=
  Matrix.fromBlocks
    (Matrix.of fun i j ↦ if i = j then 0 else
      ((σ j : 𝕜) * E (Sum.inl i) j + (σ i : 𝕜) * star (E (Sum.inl j) i)) /
        ((σ j : 𝕜) ^ 2 - (σ i : 𝕜) ^ 2))
    (-(Matrix.of fun (k : p) (j : n) ↦ E (Sum.inr k) j / (σ j : 𝕜))ᴴ)
    (Matrix.of fun (k : p) (j : n) ↦ E (Sum.inr k) j / (σ j : 𝕜))
    S₁₂₂

/-- Definitional unfolding of `svdTangentLeftPartner`. -/
theorem svdTangentLeftPartner_def {n p 𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]
    (σ : n → ℝ) (E : Matrix (n ⊕ p) n 𝕜) (S₁₂₂ : Matrix p p 𝕜) :
    svdTangentLeftPartner σ E S₁₂₂ = Matrix.fromBlocks
      (Matrix.of fun i j ↦ if i = j then 0 else
        ((σ j : 𝕜) * E (Sum.inl i) j + (σ i : 𝕜) * star (E (Sum.inl j) i)) /
          ((σ j : 𝕜) ^ 2 - (σ i : 𝕜) ^ 2))
      (-(Matrix.of fun (k : p) (j : n) ↦ E (Sum.inr k) j / (σ j : 𝕜))ᴴ)
      (Matrix.of fun (k : p) (j : n) ↦ E (Sum.inr k) j / (σ j : 𝕜))
      S₁₂₂ := rfl

/-- Explicit skew-Hermitian right tangent partner `S₂ : Matrix n n 𝕜` for a diagonal rectangular
matrix `[diagonal σ; 0]` and perturbation `E : Matrix (n ⊕ p) n 𝕜` with zero top diagonal. -/
def svdTangentRightPartner {n p 𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]
    (σ : n → ℝ) (E : Matrix (n ⊕ p) n 𝕜) : Matrix n n 𝕜 :=
  Matrix.of fun i j ↦ if i = j then 0 else
    -(((σ j : 𝕜) * star (E (Sum.inl j) i) + (σ i : 𝕜) * E (Sum.inl i) j) /
      ((σ j : 𝕜) ^ 2 - (σ i : 𝕜) ^ 2))

/-- Definitional unfolding of `svdTangentRightPartner`. -/
theorem svdTangentRightPartner_def {n p 𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]
    (σ : n → ℝ) (E : Matrix (n ⊕ p) n 𝕜) :
    svdTangentRightPartner σ E = Matrix.of fun i j ↦ if i = j then 0 else
      -(((σ j : 𝕜) * star (E (Sum.inl j) i) + (σ i : 𝕜) * E (Sum.inl i) j) /
        ((σ j : 𝕜) ^ 2 - (σ i : 𝕜) ^ 2)) := rfl

/-- Entrywise evaluation of `svdTangentRightPartner`. -/
@[simp, grind =]
theorem svdTangentRightPartner_apply {n p 𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]
    (σ : n → ℝ) (E : Matrix (n ⊕ p) n 𝕜) (i j : n) :
    svdTangentRightPartner σ E i j = if i = j then 0 else
      -(((σ j : 𝕜) * star (E (Sum.inl j) i) + (σ i : 𝕜) * E (Sum.inl i) j) /
        ((σ j : 𝕜) ^ 2 - (σ i : 𝕜) ^ 2)) := rfl

/-- `svdTangentLeftPartner σ E S₁₂₂` is skew-Hermitian whenever `S₁₂₂` is skew-Hermitian. -/
theorem svdTangentLeftPartner_conjTranspose {n p 𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]
    (σ : n → ℝ) (E : Matrix (n ⊕ p) n 𝕜) {S₁₂₂ : Matrix p p 𝕜} (hS₁₂₂ : S₁₂₂ᴴ = -S₁₂₂) :
    (svdTangentLeftPartner σ E S₁₂₂)ᴴ = -svdTangentLeftPartner σ E S₁₂₂ := by
  ext (i | k) (j | l) <;>
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, svdTangentLeftPartner,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
  · by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, Ne.symm hij, ↓reduceIte, map_div₀, map_add, map_mul, map_sub, map_pow,
        RCLike.star_def, RCLike.conj_ofReal, starRingEnd_self_apply]
      rw [← neg_sub ((σ j : 𝕜) ^ 2) ((σ i : 𝕜) ^ 2), div_neg, add_comm]
  · simp
  · simp
  · exact congrFun (congrFun hS₁₂₂ k) l

/-- `svdTangentRightPartner σ E` is skew-Hermitian. -/
theorem svdTangentRightPartner_conjTranspose {n p 𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]
    (σ : n → ℝ) (E : Matrix (n ⊕ p) n 𝕜) :
    (svdTangentRightPartner σ E)ᴴ = -svdTangentRightPartner σ E := by
  ext i j; simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, svdTangentRightPartner_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, Ne.symm hij, ↓reduceIte, map_neg, map_div₀, map_add, map_mul, map_sub,
      map_pow, RCLike.star_def, RCLike.conj_ofReal, starRingEnd_self_apply]
    rw [← neg_sub ((σ j : 𝕜) ^ 2) ((σ i : 𝕜) ^ 2), div_neg, add_comm]

/-- For nonzero singular values `σ` with pairwise distinct squares and `E` with zero top diagonal,
`S₁ * D₀ + D₀ * S₂ = E`. -/
theorem svdTangentPartner_mul_add_mul {n p 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Fintype p]
    {σ : n → ℝ} (hσ0 : ∀ j, σ j ≠ 0) (hσ_pair : Pairwise (fun i j ↦ σ i ^ 2 ≠ σ j ^ 2))
    {E : Matrix (n ⊕ p) n 𝕜} (hE : ∀ i, E (Sum.inl i) i = 0)
    (S₁₂₂ : Matrix p p 𝕜) :
    let D₀ : Matrix (n ⊕ p) n 𝕜 := Matrix.fromRows (Matrix.diagonal (fun i ↦ (σ i : 𝕜))) 0
    svdTangentLeftPartner σ E S₁₂₂ * D₀ + D₀ * svdTangentRightPartner σ E = E := by
  intro D₀
  rw [show svdTangentLeftPartner σ E S₁₂₂ * D₀ = Matrix.fromRows
      ((Matrix.of fun i j ↦ if i = j then 0 else
          ((σ j : 𝕜) * E (Sum.inl i) j + (σ i : 𝕜) * star (E (Sum.inl j) i)) /
            ((σ j : 𝕜) ^ 2 - (σ i : 𝕜) ^ 2)) *
        Matrix.diagonal (fun i ↦ (σ i : 𝕜)))
      ((Matrix.of fun (k : p) (j : n) ↦ E (Sum.inr k) j / (σ j : 𝕜)) *
        Matrix.diagonal (fun i ↦ (σ i : 𝕜))) from by
    simp only [svdTangentLeftPartner, D₀, Matrix.fromBlocks_mul_fromRows, Matrix.mul_zero,
      add_zero]]
  rw [show D₀ * svdTangentRightPartner σ E = Matrix.fromRows
      (Matrix.diagonal (fun i ↦ (σ i : 𝕜)) * svdTangentRightPartner σ E) 0 from by
    simp only [D₀, Matrix.fromRows_mul, Matrix.zero_mul]]
  ext (i | k) j
  · simp only [Matrix.add_apply, Matrix.fromRows_apply_inl, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.of_apply, svdTangentRightPartner_apply]
    by_cases hij : i = j
    · subst hij; simp [hE i]
    · have hden : ((σ j : 𝕜) ^ 2 - (σ i : 𝕜) ^ 2) ≠ 0 := by
        rw [← RCLike.ofReal_pow, ← RCLike.ofReal_pow, ← RCLike.ofReal_sub, RCLike.ofReal_ne_zero]
        exact sub_ne_zero.mpr (hσ_pair (Ne.symm hij))
      simp only [hij, ↓reduceIte]; field_simp [hden]; ring
  · simp only [Matrix.add_apply, Matrix.fromRows_apply_inr, Matrix.mul_diagonal, Matrix.of_apply,
      Matrix.zero_apply, add_zero]
    exact div_mul_cancel₀ _ (RCLike.ofReal_ne_zero.mpr (hσ0 j))

end SVDTangentPartners

/-! ### Section 7.3: Non-Asymptotic Unitary-Flow SVD Tangent Bound -/

section SVDTangentBound

private noncomputable abbrev l2OpNormedSpaceReal (m n 𝕜 : Type*) [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] :
    NormedSpace ℝ (Matrix m n 𝕜) where
  norm_smul_le r A := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) r A]
    exact (norm_smul_le _ _).trans_eq (by rw [RCLike.norm_ofReal, Real.norm_eq_abs])

private noncomputable def matrixMulBil (m k n 𝕜 : Type*) [RCLike 𝕜] [Fintype k] :
    Matrix m k 𝕜 →ₗ[ℝ] Matrix k n 𝕜 →ₗ[ℝ] Matrix m n 𝕜 where
  toFun M :=
    { toFun := fun N ↦ M * N
      map_add' := fun N₁ N₂ ↦ Matrix.mul_add M N₁ N₂
      map_smul' := fun r N ↦ by
        change M * (r • N) = r • (M * N)
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) r N,
          RCLike.real_smul_eq_coe_smul (K := 𝕜) r (M * N), Matrix.mul_smul] }
  map_add' M₁ M₂ := by ext N i j; simp [Matrix.add_mul]
  map_smul' r M := by
    ext N i j
    change ((r • M) * N) i j = (r • (M * N)) i j
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) r M,
      RCLike.real_smul_eq_coe_smul (K := 𝕜) r (M * N), Matrix.smul_mul]

private lemma hasDerivAt_bilinear {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) {f : ℝ → E} {g : ℝ → F} {f' : E} {g' : F} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ B (f s) (g s)) (B f' (g t) + B (f t) g') t := by
  have hf' : HasDerivAt (fun s ↦ B (f s)) (B f') t := B.hasFDerivAt.comp_hasDerivAt t hf
  simpa only [add_comm] using hf'.clm_apply hg

private lemma continuous_bilinear {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) {f : ℝ → E} {g : ℝ → F}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun s ↦ B (f s) (g s)) :=
  (B.continuous.comp hf).clm_apply hg

private lemma hasDerivAt_matrix_mul {m k n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype k] [DecidableEq k] [Fintype n] [DecidableEq n]
    {f : ℝ → Matrix m k 𝕜} {g : ℝ → Matrix k n 𝕜} {f' : Matrix m k 𝕜} {g' : Matrix k n 𝕜}
    {t : ℝ}
    (hf : @HasDerivAt ℝ _ (Matrix m k 𝕜)
      (inferInstance : NormedAddCommGroup (Matrix m k 𝕜)).toAddCommGroup
      (l2OpNormedSpaceReal m k 𝕜).toModule
      (inferInstance : NormedAddCommGroup (Matrix m k 𝕜)).toUniformSpace.toTopologicalSpace _
      f f' t)
    (hg : @HasDerivAt ℝ _ (Matrix k n 𝕜)
      (inferInstance : NormedAddCommGroup (Matrix k n 𝕜)).toAddCommGroup
      (l2OpNormedSpaceReal k n 𝕜).toModule
      (inferInstance : NormedAddCommGroup (Matrix k n 𝕜)).toUniformSpace.toTopologicalSpace _
      g g' t) :
    @HasDerivAt ℝ _ (Matrix m n 𝕜)
      (inferInstance : NormedAddCommGroup (Matrix m n 𝕜)).toAddCommGroup
      (l2OpNormedSpaceReal m n 𝕜).toModule
      (inferInstance : NormedAddCommGroup (Matrix m n 𝕜)).toUniformSpace.toTopologicalSpace _
      (fun s ↦ f s * g s) (f' * g t + f t * g') t := by
  let _instNS₁ : NormedSpace ℝ (Matrix m k 𝕜) := l2OpNormedSpaceReal m k 𝕜
  let _instNS₂ : NormedSpace ℝ (Matrix k n 𝕜) := l2OpNormedSpaceReal k n 𝕜
  let _instNS₃ : NormedSpace ℝ (Matrix m n 𝕜) := l2OpNormedSpaceReal m n 𝕜
  let B := LinearMap.mkContinuous₂ (matrixMulBil m k n 𝕜) 1 fun M N ↦ by
    change ‖M * N‖ ≤ 1 * ‖M‖ * ‖N‖
    simpa only [one_mul] using Matrix.l2_opNorm_mul M N
  exact hasDerivAt_bilinear B hf hg

private lemma continuous_matrix_mul {m k n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype k] [DecidableEq k] [Fintype n] [DecidableEq n]
    {f : ℝ → Matrix m k 𝕜} {g : ℝ → Matrix k n 𝕜}
    (hf : @Continuous ℝ (Matrix m k 𝕜) _
      (inferInstance : NormedAddCommGroup (Matrix m k 𝕜)).toUniformSpace.toTopologicalSpace f)
    (hg : @Continuous ℝ (Matrix k n 𝕜) _
      (inferInstance : NormedAddCommGroup (Matrix k n 𝕜)).toUniformSpace.toTopologicalSpace g) :
    @Continuous ℝ (Matrix m n 𝕜) _
      (inferInstance : NormedAddCommGroup (Matrix m n 𝕜)).toUniformSpace.toTopologicalSpace
      (fun s ↦ f s * g s) := by
  let _instNS₁ : NormedSpace ℝ (Matrix m k 𝕜) := l2OpNormedSpaceReal m k 𝕜
  let _instNS₂ : NormedSpace ℝ (Matrix k n 𝕜) := l2OpNormedSpaceReal k n 𝕜
  let _instNS₃ : NormedSpace ℝ (Matrix m n 𝕜) := l2OpNormedSpaceReal m n 𝕜
  let B := LinearMap.mkContinuous₂ (matrixMulBil m k n 𝕜) 1 fun M N ↦ by
    change ‖M * N‖ ≤ 1 * ‖M‖ * ‖N‖
    simpa only [one_mul] using Matrix.l2_opNorm_mul M N
  exact continuous_bilinear B hf hg

private lemma hasDerivAt_add_smul_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A E : F) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ A + s • E) E t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const E).const_add A

private lemma exp_neg_smul_skewHermitian_unitary {m 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] {S : Matrix m m 𝕜} (hS : Sᴴ = -S) (t : ℝ) :
    let instNACG : NormedAddCommGroup (Matrix m m 𝕜) := inferInstance
    let instTS : TopologicalSpace (Matrix m m 𝕜) := instNACG.toUniformSpace.toTopologicalSpace
    let U := @NormedSpace.exp (Matrix m m 𝕜) _ instTS _ ((-t) • S)
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ‖U‖ ≤ 1 := by
  intro instNACG instTS U
  let instReal : NormedAlgebra ℝ (Matrix m m 𝕜) := Matrix.l2OpNormedAlgebraReal
  let instRat : NormedAlgebra ℚ (Matrix m m 𝕜) := NormedAlgebra.restrictScalars ℚ ℝ (Matrix m m 𝕜)
  have hU_star : Uᴴ = @NormedSpace.exp (Matrix m m 𝕜) _ instTS _ (t • S) := by
    change (@NormedSpace.exp (Matrix m m 𝕜) _ instTS _ ((-t) • S))ᴴ = _
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, star_trivial, hS,
      smul_neg, neg_smul, neg_neg]
  have hU1 : Uᴴ * U = 1 := by
    rw [hU_star]
    rw [← NormedSpace.exp_add_of_commute (((Commute.refl S).smul_left t).smul_right (-t))]
    simp
  have hU2 : U * Uᴴ = 1 := by
    rw [hU_star]
    rw [← NormedSpace.exp_add_of_commute (((Commute.refl S).smul_left (-t)).smul_right t)]
    simp
  refine ⟨hU1, hU2, ?_⟩
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_; rw [one_mul]
  have hmul : Uᴴ.toEuclideanLin (U.toEuclideanLin x) = x := by
    ext j; simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
    rw [Matrix.mulVec_mulVec x.ofLp Uᴴ U, hU1, Matrix.one_mulVec]
  have hinner : ⟪U.toEuclideanLin x, U.toEuclideanLin x⟫_𝕜 = ⟪x, x⟫_𝕜 := by
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hmul]
  exact (by simpa only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re] using
    congrArg RCLike.re hinner : ‖U.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2).le

private lemma hasDerivAt_exp_neg_smul_left {m 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] (S : Matrix m m 𝕜) (t : ℝ) :
    let instNACG : NormedAddCommGroup (Matrix m m 𝕜) := inferInstance
    let instTS : TopologicalSpace (Matrix m m 𝕜) := instNACG.toUniformSpace.toTopologicalSpace
    let instReal : NormedAlgebra ℝ (Matrix m m 𝕜) := Matrix.l2OpNormedAlgebraReal
    @HasDerivAt ℝ _ (Matrix m m 𝕜) instNACG.toAddCommGroup instReal.toNormedSpace.toModule instTS _
      (fun s : ℝ ↦ @NormedSpace.exp (Matrix m m 𝕜) _ instTS _ ((-s) • S))
      ((-S) * @NormedSpace.exp (Matrix m m 𝕜) _ instTS _ ((-t) • S)) t := by
  intro instNACG instTS instReal
  let instRat : NormedAlgebra ℚ (Matrix m m 𝕜) := NormedAlgebra.restrictScalars ℚ ℝ (Matrix m m 𝕜)
  simpa only [smul_neg, neg_smul] using hasDerivAt_exp_smul_const' (-S) t

private lemma hasDerivAt_exp_neg_smul_right {m 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] (S : Matrix m m 𝕜) (t : ℝ) :
    let instNACG : NormedAddCommGroup (Matrix m m 𝕜) := inferInstance
    let instTS : TopologicalSpace (Matrix m m 𝕜) := instNACG.toUniformSpace.toTopologicalSpace
    let instReal : NormedAlgebra ℝ (Matrix m m 𝕜) := Matrix.l2OpNormedAlgebraReal
    @HasDerivAt ℝ _ (Matrix m m 𝕜) instNACG.toAddCommGroup instReal.toNormedSpace.toModule instTS _
      (fun s : ℝ ↦ @NormedSpace.exp (Matrix m m 𝕜) _ instTS _ ((-s) • S))
      (@NormedSpace.exp (Matrix m m 𝕜) _ instTS _ ((-t) • S) * (-S)) t := by
  intro instNACG instTS instReal
  let instRat : NormedAlgebra ℚ (Matrix m m 𝕜) := NormedAlgebra.restrictScalars ℚ ℝ (Matrix m m 𝕜)
  simpa only [smul_neg, neg_smul] using hasDerivAt_exp_smul_const (-S) t

/-- Non-asymptotic singular value perturbation bound in the SVD tangent space:
for `E = S₁ * A + A * S₂` with `S₁ᴴ = -S₁` and `S₂ᴴ = -S₂`,
`|(A + E).toEuclideanLin.singularValues k - A.toEuclideanLin.singularValues k|` is bounded by
`(1 / 2) * ‖S₁ ^ 2 * A + (2 : 𝕜) • (S₁ * A * S₂) + A * S₂ ^ 2‖ ≤ (1 / 2) * ‖E‖ * (‖S₁‖ + ‖S₂‖)`. -/
theorem abs_singularValues_sub_svdTangent_le {m n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) {S₁ : Matrix m m 𝕜} {S₂ : Matrix n n 𝕜}
    (hS₁ : S₁ᴴ = -S₁) (hS₂ : S₂ᴴ = -S₂) (k : ℕ) :
    let E := S₁ * A + A * S₂
    |(A + E).toEuclideanLin.singularValues k - A.toEuclideanLin.singularValues k| ≤
        (1 / 2) * ‖S₁ ^ 2 * A + (2 : 𝕜) • (S₁ * A * S₂) + A * S₂ ^ 2‖ ∧
      (1 / 2) * ‖S₁ ^ 2 * A + (2 : 𝕜) • (S₁ * A * S₂) + A * S₂ ^ 2‖ ≤
        (1 / 2) * ‖E‖ * (‖S₁‖ + ‖S₂‖) := by
  intro E
  set F : Matrix m n 𝕜 := S₁ ^ 2 * A + (2 : 𝕜) • (S₁ * A * S₂) + A * S₂ ^ 2
  have hF_eq : F = S₁ * E + E * S₂ := by
    simp only [F, E, sq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, two_smul, add_assoc]
  have hsecond : (1 / 2) * ‖F‖ ≤ (1 / 2) * ‖E‖ * (‖S₁‖ + ‖S₂‖) := by
    rw [hF_eq]
    have h1 := (norm_add_le (S₁ * E) (E * S₂)).trans
      (add_le_add (Matrix.l2_opNorm_mul S₁ E) (Matrix.l2_opNorm_mul E S₂))
    linarith
  refine ⟨?_, hsecond⟩
  let instNACGm : NormedAddCommGroup (Matrix m m 𝕜) := inferInstance
  let instTSm : TopologicalSpace (Matrix m m 𝕜) := instNACGm.toUniformSpace.toTopologicalSpace
  let instRealm : NormedAlgebra ℝ (Matrix m m 𝕜) := Matrix.l2OpNormedAlgebraReal
  let instNSm : NormedSpace ℝ (Matrix m m 𝕜) := instRealm.toNormedSpace
  let instNACGn : NormedAddCommGroup (Matrix n n 𝕜) := inferInstance
  let instTSn : TopologicalSpace (Matrix n n 𝕜) := instNACGn.toUniformSpace.toTopologicalSpace
  let instRealn : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  let instNSn : NormedSpace ℝ (Matrix n n 𝕜) := instRealn.toNormedSpace
  let instNACGmn : NormedAddCommGroup (Matrix m n 𝕜) := inferInstance
  let instTSmn : TopologicalSpace (Matrix m n 𝕜) := instNACGmn.toUniformSpace.toTopologicalSpace
  let instNSmn : NormedSpace ℝ (Matrix m n 𝕜) := l2OpNormedSpaceReal m n 𝕜
  let U₁ : ℝ → Matrix m m 𝕜 := fun t ↦ @NormedSpace.exp (Matrix m m 𝕜) _ instTSm _ ((-t) • S₁)
  let U₂ : ℝ → Matrix n n 𝕜 := fun t ↦ @NormedSpace.exp (Matrix n n 𝕜) _ instTSn _ ((-t) • S₂)
  let W : ℝ → Matrix m n 𝕜 := fun t ↦ U₁ t * (A + t • E) * U₂ t
  have hU₁_unit : ∀ t : ℝ, (U₁ t)ᴴ * U₁ t = 1 ∧ U₁ t * (U₁ t)ᴴ = 1 ∧ ‖U₁ t‖ ≤ 1 :=
    fun t ↦ exp_neg_smul_skewHermitian_unitary hS₁ t
  have hU₂_unit : ∀ t : ℝ, (U₂ t)ᴴ * U₂ t = 1 ∧ U₂ t * (U₂ t)ᴴ = 1 ∧ ‖U₂ t‖ ≤ 1 :=
    fun t ↦ exp_neg_smul_skewHermitian_unitary hS₂ t
  have hW0 : W 0 = A := by simp [W, U₁, U₂]
  have hW1_sv : (W 1).toEuclideanLin.singularValues k =
      (A + E).toEuclideanLin.singularValues k := by
    let V₁ : Matrix.unitaryGroup m 𝕜 :=
      ⟨U₁ 1, Matrix.mem_unitaryGroup_iff.mpr (hU₁_unit 1).2.1⟩
    let V₂ : Matrix.unitaryGroup n 𝕜 :=
      ⟨U₂ 1, Matrix.mem_unitaryGroup_iff.mpr (hU₂_unit 1).2.1⟩
    change ((V₁ : Matrix m m 𝕜) * (A + (1 : ℝ) • E) *
      (V₂ : Matrix n n 𝕜)).toEuclideanLin.singularValues k = _
    rw [one_smul, Matrix.singularValues_toEuclideanLin_mul_unitary,
      Matrix.singularValues_toEuclideanLin_unitary_mul]
  have hweyl : |(A + E).toEuclideanLin.singularValues k - A.toEuclideanLin.singularValues k| ≤
      ‖W 1 - W 0‖ := by
    rw [← hW1_sv, ← hW0, Matrix.l2_opNorm_def]
    have h := LinearMap.abs_singularValues_sub_singularValues_le
      (W 1).toEuclideanLin (W 0).toEuclideanLin k
    have hlin : (W 1).toEuclideanLin - (W 0).toEuclideanLin = (W 1 - W 0).toEuclideanLin := by
      ext x i; simp [Matrix.toLpLin_apply]
    rwa [hlin] at h
  have hW_deriv : ∀ t : ℝ,
      @HasDerivAt ℝ _ (Matrix m n 𝕜) instNACGmn.toAddCommGroup instNSmn.toModule instTSmn _
        W ((-t) • (U₁ t * F * U₂ t)) t := by
    intro t
    have hd1 := hasDerivAt_exp_neg_smul_right S₁ t
    have hd2 := @hasDerivAt_add_smul_const (Matrix m n 𝕜) instNACGmn instNSmn A E t
    have hd3 := hasDerivAt_exp_neg_smul_left S₂ t
    have hd12 := hasDerivAt_matrix_mul hd1 hd2
    have hd123 := hasDerivAt_matrix_mul hd12 hd3
    convert hd123 using 1
    have halg : (-S₁) * (A + t • E) + E - (A + t • E) * S₂ = -(t • F) := by
      have h1 : (-S₁) * (A + t • E) = -(S₁ * A) - t • (S₁ * E) := by
        rw [Matrix.neg_mul, Matrix.mul_add, Matrix.mul_smul]; abel
      have h2 : (A + t • E) * S₂ = A * S₂ + t • (E * S₂) := by
        rw [Matrix.add_mul, Matrix.smul_mul]
      rw [h1, h2, hF_eq, smul_add]
      have hE' : -(S₁ * A) + E - A * S₂ = 0 := by simp [E]
      calc -(S₁ * A) - t • (S₁ * E) + E - (A * S₂ + t • (E * S₂))
          = (-(S₁ * A) + E - A * S₂) - (t • (S₁ * E) + t • (E * S₂)) := by abel
        _ = -(t • (S₁ * E) + t • (E * S₂)) := by rw [hE', zero_sub]
    calc (-t) • (U₁ t * F * U₂ t)
        = U₁ t * (-(t • F)) * U₂ t := by
          rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, neg_smul]
      _ = U₁ t * ((-S₁) * (A + t • E) + E - (A + t • E) * S₂) * U₂ t := by rw [halg]
      _ = (U₁ t * (-S₁) * (A + t • E) + U₁ t * E) * U₂ t +
            U₁ t * (A + t • E) * ((-S₂) * U₂ t) := by
          simp only [sub_eq_add_neg, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul,
            Matrix.mul_neg, Matrix.mul_assoc]
  have hcont : @Continuous ℝ (Matrix m n 𝕜) _ instTSmn
      (fun t : ℝ ↦ (-t) • (U₁ t * F * U₂ t)) := by
    have hc1 : @Continuous ℝ (Matrix m m 𝕜) _ instTSm U₁ :=
      (@continuous_iff_continuousAt ℝ (Matrix m m 𝕜) _ instTSm U₁).mpr
        fun t ↦ (hasDerivAt_exp_neg_smul_right S₁ t).continuousAt
    have hc2 : @Continuous ℝ (Matrix n n 𝕜) _ instTSn U₂ :=
      (@continuous_iff_continuousAt ℝ (Matrix n n 𝕜) _ instTSn U₂).mpr
        fun t ↦ (hasDerivAt_exp_neg_smul_left S₂ t).continuousAt
    have hmul1 : @Continuous ℝ (Matrix m n 𝕜) _ instTSmn (fun t : ℝ ↦ U₁ t * F) :=
      continuous_matrix_mul hc1 (@continuous_const _ _ _ instTSmn F)
    have hmul : @Continuous ℝ (Matrix m n 𝕜) _ instTSmn (fun t : ℝ ↦ U₁ t * F * U₂ t) :=
      continuous_matrix_mul hmul1 hc2
    exact continuous_neg.smul hmul
  have hint : ∫ t in (0 : ℝ)..1, (-t) • (U₁ t * F * U₂ t) = W 1 - W 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hW_deriv t)
      (Continuous.intervalIntegrable hcont 0 1)
  have hnorm_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(-t) • (U₁ t * F * U₂ t)‖ ≤ ‖F‖ * t := by
    intro t ht
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), norm_smul, RCLike.norm_ofReal, abs_neg,
      abs_of_nonneg ht.1]
    have hmul : ‖U₁ t * F * U₂ t‖ ≤ ‖F‖ :=
      calc ‖U₁ t * F * U₂ t‖ ≤ ‖U₁ t‖ * ‖F‖ * ‖U₂ t‖ :=
            (Matrix.l2_opNorm_mul _ _).trans
              (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
        _ ≤ 1 * ‖F‖ * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hU₁_unit t).2.2 (norm_nonneg _))
              (hU₂_unit t).2.2 (norm_nonneg _) (by positivity)
        _ = ‖F‖ := by ring
    exact (mul_le_mul_of_nonneg_left hmul ht.1).trans_eq (mul_comm t ‖F‖)
  have hW_le : ‖W 1 - W 0‖ ≤ (1 / 2) * ‖F‖ := by
    rw [← hint]
    calc ‖∫ t in (0 : ℝ)..1, (-t) • (U₁ t * F * U₂ t)‖
        ≤ ∫ t in (0 : ℝ)..1, ‖F‖ * t := intervalIntegral.norm_integral_le_of_norm_le
          zero_le_one (Filter.Eventually.of_forall fun t ht ↦ hnorm_bd t ⟨ht.1.le, ht.2⟩)
          (Continuous.intervalIntegrable (continuous_const.mul continuous_id) 0 1)
      _ = (1 / 2) * ‖F‖ := by rw [intervalIntegral.integral_const_mul, integral_id]; norm_num; ring
  exact hweyl.trans hW_le

end SVDTangentBound

/-! ### Section 7.4: Jordan–Wielandt Unitary Block Reduction -/

section JordanWielandtReduction

/-- Orthogonal/unitary `3 × 3` block matrix `Q` on `(n ⊕ n) ⊕ p` diagonalizing the unperturbed
Jordan–Wielandt block dilation. -/
def jordanWielandtUnitary (𝕜 n p : Type*) [RCLike 𝕜] [DecidableEq n] [DecidableEq p] :
    Matrix ((n ⊕ n) ⊕ p) ((n ⊕ n) ⊕ p) 𝕜 :=
  Matrix.fromBlocks
    (((Real.sqrt 2 : ℝ) : 𝕜)⁻¹ • Matrix.fromBlocks (1 : Matrix n n 𝕜) 1 1 (-1))
    0 0 (1 : Matrix p p 𝕜)

/-- Definitional unfolding of `jordanWielandtUnitary`. -/
theorem jordanWielandtUnitary_def (𝕜 n p : Type*) [RCLike 𝕜] [DecidableEq n] [DecidableEq p] :
    jordanWielandtUnitary 𝕜 n p = Matrix.fromBlocks
      (((Real.sqrt 2 : ℝ) : 𝕜)⁻¹ • Matrix.fromBlocks (1 : Matrix n n 𝕜) 1 1 (-1))
      0 0 (1 : Matrix p p 𝕜) := rfl

/-- Entrywise evaluation of `jordanWielandtUnitary`. -/
@[simp, grind =]
theorem jordanWielandtUnitary_apply (𝕜 n p : Type*) [RCLike 𝕜] [DecidableEq n] [DecidableEq p]
    (a b : (n ⊕ n) ⊕ p) :
    jordanWielandtUnitary 𝕜 n p a b = Matrix.fromBlocks
      (((Real.sqrt 2 : ℝ) : 𝕜)⁻¹ • Matrix.fromBlocks (1 : Matrix n n 𝕜) 1 1 (-1))
      0 0 (1 : Matrix p p 𝕜) a b := rfl

private lemma inv_sqrt_two_mul_self (𝕜 : Type*) [RCLike 𝕜] :
    ((Real.sqrt 2 : ℝ) : 𝕜)⁻¹ * ((Real.sqrt 2 : ℝ) : 𝕜)⁻¹ = (1 / 2 : 𝕜) := by
  rw [← mul_inv, ← RCLike.ofReal_mul, Real.mul_self_sqrt (by positivity), RCLike.ofReal_ofNat,
    one_div]

/-- `jordanWielandtUnitary 𝕜 n p` is Hermitian (hence real symmetric). -/
theorem jordanWielandtUnitary_conjTranspose (𝕜 n p : Type*) [RCLike 𝕜]
    [DecidableEq n] [DecidableEq p] :
    (jordanWielandtUnitary 𝕜 n p)ᴴ = jordanWielandtUnitary 𝕜 n p := by
  ext ((i | i) | k) ((j | j) | l) <;>
    simp only [jordanWielandtUnitary_def, Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.smul_apply, Matrix.neg_apply, Matrix.zero_apply, Matrix.one_apply, smul_eq_mul,
      star_zero, star_neg, star_mul', RCLike.star_def, eq_comm] <;>
    split_ifs <;> simp

/-- `Qᴴ * Q = 1` for `Q = jordanWielandtUnitary 𝕜 n p`. -/
theorem jordanWielandtUnitary_conjTranspose_mul_self (𝕜 n p : Type*) [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] :
    (jordanWielandtUnitary 𝕜 n p)ᴴ * jordanWielandtUnitary 𝕜 n p = 1 := by
  rw [jordanWielandtUnitary_conjTranspose, jordanWielandtUnitary_def, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul]
  congr 1
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt_two_mul_self,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg, add_neg_cancel]
  ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [Matrix.one_apply, hij] <;> norm_num

/-- `Q * Qᴴ = 1` for `Q = jordanWielandtUnitary 𝕜 n p`. -/
theorem jordanWielandtUnitary_mul_conjTranspose (𝕜 n p : Type*) [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] :
    jordanWielandtUnitary 𝕜 n p * (jordanWielandtUnitary 𝕜 n p)ᴴ = 1 := by
  rw [jordanWielandtUnitary_conjTranspose]
  simpa only [jordanWielandtUnitary_conjTranspose] using
    jordanWielandtUnitary_conjTranspose_mul_self 𝕜 n p

/-- Block reindexing equivalence `((n ⊕ n) ⊕ p) ≃ ((n ⊕ p) ⊕ n)` aligning
`Matrix.blockDilation` with `jordanWielandtUnitary`. -/
def jordanWielandtPermEquiv (n p : Type*) : ((n ⊕ n) ⊕ p) ≃ ((n ⊕ p) ⊕ n) :=
  (Equiv.sumAssoc n n p).trans
    ((Equiv.sumCongr (Equiv.refl n) (Equiv.sumComm n p)).trans (Equiv.sumAssoc n p n).symm)

/-- Evaluation of `jordanWielandtPermEquiv` on the first `n`-block. -/
@[simp, grind =]
theorem jordanWielandtPermEquiv_inl_inl (n p : Type*) (i : n) :
    jordanWielandtPermEquiv n p (Sum.inl (Sum.inl i)) = Sum.inl (Sum.inl i) := rfl

/-- Evaluation of `jordanWielandtPermEquiv` on the second `n`-block. -/
@[simp, grind =]
theorem jordanWielandtPermEquiv_inl_inr (n p : Type*) (j : n) :
    jordanWielandtPermEquiv n p (Sum.inl (Sum.inr j)) = Sum.inr j := rfl

/-- Evaluation of `jordanWielandtPermEquiv` on the `p`-block. -/
@[simp, grind =]
theorem jordanWielandtPermEquiv_inr (n p : Type*) (k : p) :
    jordanWielandtPermEquiv n p (Sum.inr k) = Sum.inl (Sum.inr k) := rfl

private lemma submatrix_blockDilation_fromRows {n p 𝕜 : Type*} [Zero 𝕜] [Star 𝕜]
    (X : Matrix n n 𝕜) (Y : Matrix p n 𝕜) :
    (Matrix.blockDilation (Matrix.fromRows X Y)).submatrix
        (jordanWielandtPermEquiv n p) (jordanWielandtPermEquiv n p) =
      Matrix.fromBlocks (Matrix.fromBlocks 0 X Xᴴ 0)
        (Matrix.fromRows 0 Yᴴ) (Matrix.fromCols 0 Y) 0 := by
  ext ((i | i) | k) ((j | j) | l) <;> simp [Matrix.blockDilation_def]

/-- Exact `3 × 3` block reduction of `Qᴴ * M * Q` for `M = blockDilation (A + E)` with
`A = fromRows (diagonal σ) 0` and `E = fromRows E₁ E₂`. -/
theorem jordanWielandtUnitary_conj_blockDilation {n p 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (σ : n → ℝ) (E₁ : Matrix n n 𝕜) (E₂ : Matrix p n 𝕜) :
    let A : Matrix (n ⊕ p) n 𝕜 := Matrix.fromRows (Matrix.diagonal (fun i ↦ (σ i : 𝕜))) 0
    let E : Matrix (n ⊕ p) n 𝕜 := Matrix.fromRows E₁ E₂
    let M : Matrix ((n ⊕ n) ⊕ p) ((n ⊕ n) ⊕ p) 𝕜 :=
      (Matrix.blockDilation (A + E)).submatrix
        (jordanWielandtPermEquiv n p) (jordanWielandtPermEquiv n p)
    (jordanWielandtUnitary 𝕜 n p)ᴴ * M * jordanWielandtUnitary 𝕜 n p =
      Matrix.fromBlocks
        (Matrix.fromBlocks
          (Matrix.diagonal (fun i ↦ (σ i : 𝕜)) + (1 / 2 : 𝕜) • (E₁ + E₁ᴴ))
          ((1 / 2 : 𝕜) • (-E₁ + E₁ᴴ))
          ((1 / 2 : 𝕜) • (E₁ - E₁ᴴ))
          (-Matrix.diagonal (fun i ↦ (σ i : 𝕜)) - (1 / 2 : 𝕜) • (E₁ + E₁ᴴ)))
        (Matrix.fromRows
          (((Real.sqrt 2 : ℝ) : 𝕜)⁻¹ • E₂ᴴ)
          (-(((Real.sqrt 2 : ℝ) : 𝕜)⁻¹ • E₂ᴴ)))
        (Matrix.fromCols
          (((Real.sqrt 2 : ℝ) : 𝕜)⁻¹ • E₂)
          (-(((Real.sqrt 2 : ℝ) : 𝕜)⁻¹ • E₂)))
        0 := by
  intro A E M
  set D : Matrix n n 𝕜 := Matrix.diagonal (fun i ↦ (σ i : 𝕜))
  set H : Matrix (n ⊕ n) (n ⊕ n) 𝕜 :=
    ((Real.sqrt 2 : ℝ) : 𝕜)⁻¹ • Matrix.fromBlocks (1 : Matrix n n 𝕜) 1 1 (-1)
  have hAE : A + E = Matrix.fromRows (D + E₁) E₂ := by
    ext (i | k) j <;> simp [A, E, D]
  have hM : M = Matrix.fromBlocks (Matrix.fromBlocks 0 (D + E₁) (D + E₁)ᴴ 0)
      (Matrix.fromRows 0 E₂ᴴ) (Matrix.fromCols 0 E₂) 0 := by
    rw [show M = (Matrix.blockDilation (Matrix.fromRows (D + E₁) E₂)).submatrix
      (jordanWielandtPermEquiv n p) (jordanWielandtPermEquiv n p) from by dsimp only [M]; rw [hAE]]
    exact submatrix_blockDilation_fromRows (D + E₁) E₂
  have hQ : jordanWielandtUnitary 𝕜 n p = Matrix.fromBlocks H 0 0 (1 : Matrix p p 𝕜) := rfl
  rw [jordanWielandtUnitary_conjTranspose, hQ, hM, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
  have hD : Dᴴ = D := by
    ext i j; by_cases hij : i = j <;> simp [D, hij, eq_comm]
  have h11 : H * Matrix.fromBlocks 0 (D + E₁) (D + E₁)ᴴ 0 * H =
      Matrix.fromBlocks
        (D + (1 / 2 : 𝕜) • (E₁ + E₁ᴴ))
        ((1 / 2 : 𝕜) • (-E₁ + E₁ᴴ))
        ((1 / 2 : 𝕜) • (E₁ - E₁ᴴ))
        (-D - (1 / 2 : 𝕜) • (E₁ + E₁ᴴ)) := by
    simp only [H, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt_two_mul_self,
      Matrix.fromBlocks_multiply, Matrix.conjTranspose_add, hD]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.neg_mul,
      Matrix.mul_neg, add_zero, zero_add]
    ext (i | i) (j | j) <;> simp [sub_eq_add_neg, smul_add, smul_neg] <;> ring
  have h12 : H * Matrix.fromRows (0 : Matrix n p 𝕜) E₂ᴴ =
      Matrix.fromRows (((Real.sqrt 2 : ℝ) : 𝕜)⁻¹ • E₂ᴴ)
        (-(((Real.sqrt 2 : ℝ) : 𝕜)⁻¹ • E₂ᴴ)) := by
    ext (i | i) k <;> simp [H, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have h21 : Matrix.fromCols (0 : Matrix p n 𝕜) E₂ * H =
      Matrix.fromCols (((Real.sqrt 2 : ℝ) : 𝕜)⁻¹ • E₂)
        (-(((Real.sqrt 2 : ℝ) : 𝕜)⁻¹ • E₂)) := by
    ext k (j | j) <;> simp [H, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, mul_comm]
  rw [h11, h12, h21]

/-- Row-block decomposition of an SVD tangent perturbation (`main.tex`, line 1159): for
`D₀ = Matrix.fromRows (Matrix.diagonal (fun i ↦ (σ i : 𝕜))) 0` and block-partitioned
`S₁ = Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂`, the perturbation `E = S₁ * D₀ + D₀ * S₂` splits into
`Matrix.fromRows E₁ E₂` with `E₁ = S₁₁ * diagonal σ + diagonal σ * S₂` and
`E₂ = S₂₁ * diagonal σ`. -/
theorem svdTangent_fromBlocks_fromRows_eq {n p 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Fintype p]
    (σ : n → ℝ) (S₁₁ : Matrix n n 𝕜) (S₁₂ : Matrix n p 𝕜)
    (S₂₁ : Matrix p n 𝕜) (S₂₂ : Matrix p p 𝕜) (S₂ : Matrix n n 𝕜) :
    let D₀ : Matrix (n ⊕ p) n 𝕜 := Matrix.fromRows (Matrix.diagonal (fun i ↦ (σ i : 𝕜))) 0
    let S₁ : Matrix (n ⊕ p) (n ⊕ p) 𝕜 := Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂
    let E₁ : Matrix n n 𝕜 :=
      S₁₁ * Matrix.diagonal (fun i ↦ (σ i : 𝕜)) + Matrix.diagonal (fun i ↦ (σ i : 𝕜)) * S₂
    let E₂ : Matrix p n 𝕜 := S₂₁ * Matrix.diagonal (fun i ↦ (σ i : 𝕜))
    S₁ * D₀ + D₀ * S₂ = Matrix.fromRows E₁ E₂ := by
  intro D₀ S₁ E₁ E₂
  rw [show S₁ * D₀ = Matrix.fromRows (S₁₁ * Matrix.diagonal (fun i ↦ (σ i : 𝕜))) E₂ from by
    simp only [S₁, D₀, E₂, Matrix.fromBlocks_mul_fromRows, Matrix.mul_zero, add_zero]]
  rw [show D₀ * S₂ = Matrix.fromRows (Matrix.diagonal (fun i ↦ (σ i : 𝕜)) * S₂) 0 from by
    simp only [D₀, Matrix.fromRows_mul, Matrix.zero_mul]]
  ext (i | k) j <;> simp [E₁]

/-- When `S₁₁` and `S₂` are skew-Hermitian, the Hermitian part `E₁ + E₁ᴴ` of the top block
`E₁ = S₁₁ * diagonal σ + diagonal σ * S₂` has zero diagonal, confirming that the Jordan–Wielandt
perturbation in `Qᴴ * M * Q` is strictly off-diagonal (`main.tex`, line 1160). -/
theorem diag_add_conjTranspose_svdTangent_eq_zero {n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] (σ : n → ℝ) {S₁₁ S₂ : Matrix n n 𝕜}
    (hS₁₁ : S₁₁ᴴ = -S₁₁) (hS₂ : S₂ᴴ = -S₂) (i : n) :
    let E₁ : Matrix n n 𝕜 :=
      S₁₁ * Matrix.diagonal (fun j ↦ (σ j : 𝕜)) + Matrix.diagonal (fun j ↦ (σ j : 𝕜)) * S₂
    (E₁ + E₁ᴴ) i i = 0 := by
  intro E₁
  have h1 : star (S₁₁ i i) = -S₁₁ i i := congrFun (congrFun hS₁₁ i) i
  have h2 : star (S₂ i i) = -S₂ i i := congrFun (congrFun hS₂ i) i
  simp only [E₁, Matrix.add_apply, Matrix.conjTranspose_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, star_add, star_mul', RCLike.star_def, RCLike.conj_ofReal]
  rw [← RCLike.star_def, h1, h2]; ring

/-- Specialization of `jordanWielandtUnitary_conj_blockDilation` to an SVD tangent perturbation
`E = S₁ * D₀ + D₀ * S₂` with `S₁ = Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂` (`main.tex`,
lines 1149–1160). -/
theorem jordanWielandtUnitary_conj_blockDilation_svdTangent {n p 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (σ : n → ℝ) (S₁₁ : Matrix n n 𝕜) (S₁₂ : Matrix n p 𝕜)
    (S₂₁ : Matrix p n 𝕜) (S₂₂ : Matrix p p 𝕜) (S₂ : Matrix n n 𝕜) :
    let D₀ : Matrix (n ⊕ p) n 𝕜 := Matrix.fromRows (Matrix.diagonal (fun i ↦ (σ i : 𝕜))) 0
    let S₁ : Matrix (n ⊕ p) (n ⊕ p) 𝕜 := Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂
    let E₁ : Matrix n n 𝕜 :=
      S₁₁ * Matrix.diagonal (fun i ↦ (σ i : 𝕜)) + Matrix.diagonal (fun i ↦ (σ i : 𝕜)) * S₂
    let E₂ : Matrix p n 𝕜 := S₂₁ * Matrix.diagonal (fun i ↦ (σ i : 𝕜))
    let M : Matrix ((n ⊕ n) ⊕ p) ((n ⊕ n) ⊕ p) 𝕜 :=
      (Matrix.blockDilation (D₀ + (S₁ * D₀ + D₀ * S₂))).submatrix
        (jordanWielandtPermEquiv n p) (jordanWielandtPermEquiv n p)
    (jordanWielandtUnitary 𝕜 n p)ᴴ * M * jordanWielandtUnitary 𝕜 n p =
      Matrix.fromBlocks
        (Matrix.fromBlocks
          (Matrix.diagonal (fun i ↦ (σ i : 𝕜)) + (1 / 2 : 𝕜) • (E₁ + E₁ᴴ))
          ((1 / 2 : 𝕜) • (-E₁ + E₁ᴴ))
          ((1 / 2 : 𝕜) • (E₁ - E₁ᴴ))
          (-Matrix.diagonal (fun i ↦ (σ i : 𝕜)) - (1 / 2 : 𝕜) • (E₁ + E₁ᴴ)))
        (Matrix.fromRows
          (((Real.sqrt 2 : ℝ) : 𝕜)⁻¹ • E₂ᴴ)
          (-(((Real.sqrt 2 : ℝ) : 𝕜)⁻¹ • E₂ᴴ)))
        (Matrix.fromCols
          (((Real.sqrt 2 : ℝ) : 𝕜)⁻¹ • E₂)
          (-(((Real.sqrt 2 : ℝ) : 𝕜)⁻¹ • E₂)))
        0 := by
  intro D₀ S₁ E₁ E₂ M
  have hE : S₁ * D₀ + D₀ * S₂ = Matrix.fromRows E₁ E₂ :=
    svdTangent_fromBlocks_fromRows_eq σ S₁₁ S₁₂ S₂₁ S₂₂ S₂
  simpa only [M, hE] using jordanWielandtUnitary_conj_blockDilation σ E₁ E₂

end JordanWielandtReduction

end Papers.arxiv_2602_22084
