module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian E. Häggblom, "Gaussian
   Critical-Threshold Instability in Real Phase Retrieval", arXiv:2609.28198,
   https://arxiv.org/abs/2609.28198. Original paper copyright (c) 2026 Christian E. Häggblom,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import PaperLib.Probability.RandomMatrix.HaarOrthogonalMinors
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Function.AEMeasurableOrder
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Shared Definitions for Critical-Threshold Real Phase Retrieval

Canonical definitions and basic API lemmas for Christian E. Häggblom,
"Gaussian Critical-Threshold Instability in Real Phase Retrieval" (`arXiv:2609.28198`).

All objects are defined on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers inside
`namespace Papers.arxiv_2609_28198`, using standard Lean axioms.

## Main declarations

* Row submatrices and least singular value: `rowSubmatrix`, `rowSubmatrixFin`, `sigmaMin`,
  `minEigenvalueGram`.
* Phase retrieval setup (Section 2): `IsFullSpark`, `omega`, `phaselessMap`, `quotientDist`,
  `lowerLipschitz`, `upperLipschitz`, `deltaParam`, `condNumber`, `maxRowNorm`.
* Gaussian counting, overlap, hard-edge, and high-probability quantities (Sections 4–6 and 9):
  `K_M`, `badMinorEvent`, `badMinorCount`, `overlapCount`, `singleMinorProb`, `vertStack`,
  `condBadCompletionProb`, `pairOverlapProb`, `muRect`, `gammaCoeff`, `haarSphereMeasure`,
  `haarRowNormMean`, `inverseTailProb`, `centralOverlapSet`, `thetaCoeff`.
-/

public section

open scoped ENNReal InnerProductSpace Matrix Real
open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2609_28198

/-! ### 1. Row Submatrices, Least Singular Value, and Gram Minimum Eigenvalue -/

section RowSubmatricesAndSingularValues

private theorem toEuclideanLin_coord {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) (i : ι) :
    (A.toEuclideanLin x).ofLp i = (A *ᵥ x.ofLp) i := rfl

/-- Row submatrix `A_S` indexed by a finite subset `S ⊆ Fin N` of row indices. -/
def rowSubmatrix {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) (S : Finset (Fin N)) :
    Matrix S (Fin M) ℝ :=
  A.submatrix (fun i : S ↦ i.1) id

/-- Definitional expansion of `rowSubmatrix`. -/
theorem rowSubmatrix_def {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) (S : Finset (Fin N)) :
    rowSubmatrix A S = A.submatrix (fun i : S ↦ i.1) id := by rfl

/-- Entrywise evaluation of `rowSubmatrix`. -/
@[simp] theorem rowSubmatrix_apply {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ)
    (S : Finset (Fin N)) (i : S) (j : Fin M) :
    rowSubmatrix A S i j = A i.1 j := by rfl

/-- Order-preserving `Fin k`-indexed row submatrix `A_S` when `S.card = k`. -/
def rowSubmatrixFin {N M k : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) (S : Finset (Fin N))
    (hS : S.card = k) : Matrix (Fin k) (Fin M) ℝ :=
  A.submatrix (S.orderEmbOfFin hS) id

/-- Definitional expansion of `rowSubmatrixFin`. -/
theorem rowSubmatrixFin_def {N M k : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) (S : Finset (Fin N))
    (hS : S.card = k) :
    rowSubmatrixFin A S hS = A.submatrix (S.orderEmbOfFin hS) id := by rfl

/-- Entrywise evaluation of `rowSubmatrixFin`. -/
@[simp] theorem rowSubmatrixFin_apply {N M k : ℕ} (A : Matrix (Fin N) (Fin M) ℝ)
    (S : Finset (Fin N)) (hS : S.card = k) (i : Fin k) (j : Fin M) :
    rowSubmatrixFin A S hS i j = A (S.orderEmbOfFin hS i) j := by rfl

/-- `rowSubmatrixFin A S hS` is obtained from `rowSubmatrix A S` by reindexing rows along the
canonical order isomorphism `Fin k ≃ S`. -/
theorem rowSubmatrixFin_eq_submatrix_rowSubmatrix {N M k : ℕ} (A : Matrix (Fin N) (Fin M) ℝ)
    (S : Finset (Fin N)) (hS : S.card = k) :
    rowSubmatrixFin A S hS =
      (rowSubmatrix A S).submatrix (S.orderIsoOfFin hS).toEquiv id := by
  ext i j
  rfl

/-- `rowSubmatrix A S` depends continuously on `A`. -/
theorem continuous_rowSubmatrix {N M : ℕ} (S : Finset (Fin N)) :
    Continuous (fun A : Matrix (Fin N) (Fin M) ℝ ↦ rowSubmatrix A S) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply j).comp (continuous_apply i.1)

/-- `rowSubmatrix A S` is measurable in `A`. -/
theorem measurable_rowSubmatrix {N M : ℕ} (S : Finset (Fin N)) :
    Measurable (fun A : Matrix (Fin N) (Fin M) ℝ ↦ rowSubmatrix A S) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (measurable_pi_apply j).comp (measurable_pi_apply i.1)

/-- `rowSubmatrixFin A S hS` depends continuously on `A`. -/
theorem continuous_rowSubmatrixFin {N M k : ℕ} (S : Finset (Fin N)) (hS : S.card = k) :
    Continuous (fun A : Matrix (Fin N) (Fin M) ℝ ↦ rowSubmatrixFin A S hS) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply j).comp (continuous_apply (S.orderEmbOfFin hS i))

/-- Euclidean norm squared of `(rowSubmatrix A S).toEuclideanLin x` as a sum over `S`. -/
theorem norm_sq_rowSubmatrix_toEuclideanLin {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ)
    (S : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin M)) :
    ‖(rowSubmatrix A S).toEuclideanLin x‖ ^ 2 = ∑ i ∈ S, ((A.toEuclideanLin x) i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hsum :
      ∑ i : S, ‖((rowSubmatrix A S).toEuclideanLin x) i‖ ^ 2 =
        ∑ i ∈ S.attach, ((A.toEuclideanLin x) i.1) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    have hcoord : ((rowSubmatrix A S).toEuclideanLin x) i = (A.toEuclideanLin x) i.1 := by
      change ((rowSubmatrix A S) *ᵥ x.ofLp) i = (A *ᵥ x.ofLp) i.1
      simp [Matrix.mulVec, dotProduct]
    rw [hcoord]
  rw [hsum]
  exact Finset.sum_attach S (fun i ↦ ((A.toEuclideanLin x) i) ^ 2)

/-- The `M`-th (least) singular value `σ_M(B)` of an `ι × Fin M` real matrix `B`, defined as
`B.singularValue (M - 1)` for `1 ≤ M` and `0` when `M = 0`. -/
noncomputable def sigmaMin {ι : Type*} [Fintype ι] {M : ℕ} (B : Matrix ι (Fin M) ℝ) : ℝ :=
  if M = 0 then 0 else B.singularValue (M - 1)

/-- Definitional expansion of `sigmaMin`. -/
theorem sigmaMin_def {ι : Type*} [Fintype ι] {M : ℕ} (B : Matrix ι (Fin M) ℝ) :
    sigmaMin B = if M = 0 then 0 else B.singularValue (M - 1) := by rfl

/-- `sigmaMin` vanishes when `M = 0`. -/
@[simp] theorem sigmaMin_zero_cols {ι : Type*} [Fintype ι] (B : Matrix ι (Fin 0) ℝ) :
    sigmaMin B = 0 := by
  simp [sigmaMin_def]

/-- For `1 ≤ M`, `sigmaMin B` equals `B.singularValue (M - 1)`. -/
theorem sigmaMin_eq_singularValue {ι : Type*} [Fintype ι] {M : ℕ} (hM : 1 ≤ M)
    (B : Matrix ι (Fin M) ℝ) :
    sigmaMin B = B.singularValue (M - 1) := by
  rw [sigmaMin_def, ite_eq_right_iff.mpr (fun h ↦ by omega)]

/-- `sigmaMin B` is always nonnegative. -/
theorem sigmaMin_nonneg {ι : Type*} [Fintype ι] {M : ℕ} (B : Matrix ι (Fin M) ℝ) :
    0 ≤ sigmaMin B := by
  rw [sigmaMin_def]
  split_ifs
  · exact le_rfl
  · exact Matrix.singularValue_nonneg B (M - 1)

/-- For `1 ≤ M`, `sigmaMin B = 0` if and only if `B.rank < M`. -/
theorem sigmaMin_eq_zero_iff {ι : Type*} [Fintype ι] {M : ℕ} (hM : 1 ≤ M)
    (B : Matrix ι (Fin M) ℝ) :
    sigmaMin B = 0 ↔ B.rank < M := by
  rw [sigmaMin_eq_singularValue hM, Matrix.singularValue_eq_zero_iff]
  omega

/-- For `1 ≤ M`, `0 < sigmaMin B` if and only if `B.rank = M`. -/
theorem sigmaMin_pos_iff {ι : Type*} [Fintype ι] {M : ℕ} (hM : 1 ≤ M)
    (B : Matrix ι (Fin M) ℝ) :
    0 < sigmaMin B ↔ B.rank = M := by
  rw [sigmaMin_eq_singularValue hM, Matrix.singularValue_pos_iff]
  have hle : B.rank ≤ M := by
    simpa using Matrix.rank_le_card_width B
  omega

/-- Lower stretch bound `sigmaMin B * ‖x‖ ≤ ‖B.toEuclideanLin x‖`. -/
theorem sigmaMin_mul_norm_le {ι : Type*} [Fintype ι] {M : ℕ} (B : Matrix ι (Fin M) ℝ)
    (x : EuclideanSpace ℝ (Fin M)) :
    sigmaMin B * ‖x‖ ≤ ‖B.toEuclideanLin x‖ := by
  by_cases hM : M = 0
  · subst hM
    simp [sigmaMin_zero_cols]
  · rw [sigmaMin_eq_singularValue (by omega)]
    exact Matrix.singularValue_min_mul_norm_le_norm_apply (by omega) B x

/-- For a unit vector `x`, `sigmaMin B ≤ ‖B.toEuclideanLin x‖`. -/
theorem sigmaMin_le_norm_apply_of_norm_eq_one {ι : Type*} [Fintype ι] {M : ℕ}
    (B : Matrix ι (Fin M) ℝ) {x : EuclideanSpace ℝ (Fin M)} (hx : ‖x‖ = 1) :
    sigmaMin B ≤ ‖B.toEuclideanLin x‖ := by
  simpa [hx] using sigmaMin_mul_norm_le B x

/-- For `1 ≤ M`, there exists a unit vector attaining `sigmaMin B`. -/
theorem exists_unit_norm_apply_eq_sigmaMin {ι : Type*} [Fintype ι] {M : ℕ} (hM : 1 ≤ M)
    (B : Matrix ι (Fin M) ℝ) :
    ∃ x : EuclideanSpace ℝ (Fin M), ‖x‖ = 1 ∧ ‖B.toEuclideanLin x‖ = sigmaMin B := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin M)) = M := by
    simp [finrank_euclideanSpace]
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin M))) := ⟨M - 1, by omega⟩
  refine ⟨B.toEuclideanLin.rightSingularBasis idx,
    B.toEuclideanLin.rightSingularBasis.orthonormal.1 idx, ?_⟩
  rw [sigmaMin_eq_singularValue hM, Matrix.singularValue_def]
  simp [idx, B.toEuclideanLin.norm_apply_rightSingularBasis idx]

/-- Reindexing rows by an equivalence preserves `sigmaMin`. -/
theorem sigmaMin_submatrix_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι'] {M : ℕ}
    (B : Matrix ι (Fin M) ℝ) (e : ι' ≃ ι) :
    sigmaMin (B.submatrix e id) = sigmaMin B := by
  by_cases hM : M = 0
  · subst hM
    simp [sigmaMin_zero_cols]
  · rw [sigmaMin_eq_singularValue (by omega), sigmaMin_eq_singularValue (by omega),
      Matrix.singularValue_def, Matrix.singularValue_def]
    have hnorm : ∀ x : EuclideanSpace ℝ (Fin M),
        ‖(B.submatrix e id).toEuclideanLin x‖ = ‖B.toEuclideanLin x‖ := by
      intro x
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Fintype.sum_equiv e _ _ fun i ↦ ?_
      have hcoord : ((B.submatrix e id).toEuclideanLin x) i = (B.toEuclideanLin x) (e i) := by
        change ((B.submatrix e id) *ᵥ x.ofLp) i = (B *ᵥ x.ofLp) (e i)
        simp [Matrix.mulVec, dotProduct]
      rw [hcoord]
    exact DFunLike.congr_fun (LinearMap.singularValues_eq_of_norm_apply_eq hnorm) (M - 1)

/-- `sigmaMin (rowSubmatrixFin A S hS)` equals `sigmaMin (rowSubmatrix A S)`. -/
theorem sigmaMin_rowSubmatrixFin_eq {N M k : ℕ} (A : Matrix (Fin N) (Fin M) ℝ)
    (S : Finset (Fin N)) (hS : S.card = k) :
    sigmaMin (rowSubmatrixFin A S hS) = sigmaMin (rowSubmatrix A S) := by
  rw [rowSubmatrixFin_eq_submatrix_rowSubmatrix]
  exact sigmaMin_submatrix_equiv (rowSubmatrix A S) (S.orderIsoOfFin hS).toEquiv

/-- Weyl perturbation bound for `sigmaMin`. -/
theorem abs_sigmaMin_sub_le {ι : Type*} [Fintype ι] {M : ℕ}
    (B C : Matrix ι (Fin M) ℝ) :
    |sigmaMin B - sigmaMin C| ≤ Matrix.spectralNorm (B - C) := by
  by_cases hM : M = 0
  · subst hM
    simp [sigmaMin_zero_cols, Matrix.spectralNorm_nonneg]
  · rw [sigmaMin_eq_singularValue (by omega), sigmaMin_eq_singularValue (by omega)]
    exact Matrix.abs_singularValue_sub_le B C (M - 1)

/-- `Matrix.spectralNorm` is continuous on finite real matrices. -/
theorem continuous_spectralNorm {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] :
    Continuous (fun B : Matrix ι κ ℝ ↦ Matrix.spectralNorm B) := by
  let L : (ι → κ → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι) :=
    { toFun := fun B ↦ LinearMap.toContinuousLinearMap (Matrix.of B).toEuclideanLin
      map_add' := fun A B ↦ by
        ext x i
        change (Matrix.of (A + B) *ᵥ x.ofLp) i =
          (Matrix.of A *ᵥ x.ofLp) i + (Matrix.of B *ᵥ x.ofLp) i
        simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c A ↦ by
        ext x i
        change (Matrix.of (c • A) *ᵥ x.ofLp) i = c * (Matrix.of A *ᵥ x.ofLp) i
        simp [Matrix.mulVec, dotProduct, mul_assoc, Finset.mul_sum] }
  have hcont : Continuous (fun B : ι → κ → ℝ ↦ ‖L B‖) :=
    continuous_norm.comp L.continuous_of_finiteDimensional
  exact hcont

/-- `B.singularValue k` is continuous on finite real matrices. -/
theorem continuous_singularValue {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (k : ℕ) :
    Continuous (fun B : Matrix ι κ ℝ ↦ B.singularValue k) := by
  change Continuous (fun B : ι → κ → ℝ ↦ (Matrix.of B).singularValue k)
  rw [Metric.continuous_iff]
  intro B ε hε
  have hspec0 : Continuous (fun A : ι → κ → ℝ ↦ (Matrix.of A).spectralNorm) :=
    continuous_spectralNorm (ι := ι) (κ := κ)
  rcases Metric.continuous_iff.mp hspec0 0 ε hε with ⟨δ, hδ, hspec⟩
  refine ⟨δ, hδ, fun A hA ↦ ?_⟩
  rw [Real.dist_eq]
  have hsub : dist (A - B) 0 < δ := by simpa [dist_eq_norm] using hA
  have hlt := hspec (A - B) hsub
  simp only [show Matrix.of (0 : ι → κ → ℝ) = 0 from rfl, Matrix.spectralNorm_zero,
    Real.dist_eq, sub_zero, abs_of_nonneg (Matrix.spectralNorm_nonneg _)] at hlt
  exact (Matrix.abs_singularValue_sub_le (Matrix.of A) (Matrix.of B) k).trans_lt hlt

/-- `sigmaMin` is continuous on finite real matrices. -/
theorem continuous_sigmaMin {ι : Type*} [Fintype ι] {M : ℕ} :
    Continuous (fun B : Matrix ι (Fin M) ℝ ↦ sigmaMin B) := by
  by_cases hM : M = 0
  · subst hM
    simpa [sigmaMin_zero_cols] using continuous_const
  · have h : (fun B : Matrix ι (Fin M) ℝ ↦ sigmaMin B) =
        fun B ↦ B.singularValue (M - 1) := by
      ext B
      exact sigmaMin_eq_singularValue (by omega) B
    rw [h]
    exact continuous_singularValue (M - 1)

/-- `sigmaMin` is measurable on finite real matrices. -/
theorem measurable_sigmaMin {ι : Type*} [Fintype ι] {M : ℕ} :
    Measurable (fun B : Matrix ι (Fin M) ℝ ↦ sigmaMin B) :=
  continuous_sigmaMin.measurable

/-- The least eigenvalue `λ_min(Bᵀ B)` of the Gram matrix `Bᵀ B`, equal to `(sigmaMin B) ^ 2`. -/
noncomputable def minEigenvalueGram {ι : Type*} [Fintype ι] {M : ℕ} (B : Matrix ι (Fin M) ℝ) :
    ℝ :=
  (sigmaMin B) ^ 2

/-- Definitional expansion of `minEigenvalueGram`. -/
theorem minEigenvalueGram_def {ι : Type*} [Fintype ι] {M : ℕ} (B : Matrix ι (Fin M) ℝ) :
    minEigenvalueGram B = (sigmaMin B) ^ 2 := by rfl

/-- `minEigenvalueGram B` is nonnegative. -/
theorem minEigenvalueGram_nonneg {ι : Type*} [Fintype ι] {M : ℕ} (B : Matrix ι (Fin M) ℝ) :
    0 ≤ minEigenvalueGram B :=
  sq_nonneg _

/-- Quadratic form identity `⟪x, (Bᵀ * B).toEuclideanLin x⟫_ℝ = ‖B.toEuclideanLin x‖ ^ 2`. -/
theorem inner_gram_eq_norm_sq {ι : Type*} [Fintype ι] {M : ℕ} (B : Matrix ι (Fin M) ℝ)
    (x : EuclideanSpace ℝ (Fin M)) :
    ⟪x, (Bᵀ * B).toEuclideanLin x⟫_ℝ = ‖B.toEuclideanLin x‖ ^ 2 := by
  classical
  have hconj : Bᴴ = Bᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
  have h1 : ⟪B.toEuclideanLin x, (1 : Matrix ι ι ℝ).toEuclideanLin (B.toEuclideanLin x)⟫_ℝ =
      ⟪x, (Bᴴ * (1 : Matrix ι ι ℝ) * B).toEuclideanLin x⟫_ℝ :=
    Matrix.inner_toEuclideanLin_toEuclideanLin B (1 : Matrix ι ι ℝ) x
  have h2 : (1 : Matrix ι ι ℝ).toEuclideanLin (B.toEuclideanLin x) = B.toEuclideanLin x := by
    ext i
    change ((1 : Matrix ι ι ℝ) *ᵥ (B.toEuclideanLin x).ofLp) i = (B.toEuclideanLin x).ofLp i
    simp
  rw [h2, Matrix.mul_one, hconj, real_inner_self_eq_norm_sq] at h1
  exact h1.symm

/-- Rayleigh lower bound `minEigenvalueGram B * ‖x‖ ^ 2 ≤ ‖B.toEuclideanLin x‖ ^ 2`. -/
theorem minEigenvalueGram_mul_norm_sq_le {ι : Type*} [Fintype ι] {M : ℕ}
    (B : Matrix ι (Fin M) ℝ) (x : EuclideanSpace ℝ (Fin M)) :
    minEigenvalueGram B * ‖x‖ ^ 2 ≤ ‖B.toEuclideanLin x‖ ^ 2 := by
  rw [minEigenvalueGram_def, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (sigmaMin_nonneg B) (norm_nonneg x))
    (sigmaMin_mul_norm_le B x) 2

/-- Unit-sphere Rayleigh lower bound `minEigenvalueGram B ≤ ‖B.toEuclideanLin x‖ ^ 2`. -/
theorem minEigenvalueGram_le_rayleigh {ι : Type*} [Fintype ι] {M : ℕ}
    (B : Matrix ι (Fin M) ℝ) {x : EuclideanSpace ℝ (Fin M)} (hx : ‖x‖ = 1) :
    minEigenvalueGram B ≤ ‖B.toEuclideanLin x‖ ^ 2 := by
  simpa [hx] using minEigenvalueGram_mul_norm_sq_le B x

/-- For `1 ≤ M`, there exists a unit vector attaining `minEigenvalueGram B`. -/
theorem exists_unit_rayleigh_eq_minEigenvalueGram {ι : Type*} [Fintype ι] {M : ℕ} (hM : 1 ≤ M)
    (B : Matrix ι (Fin M) ℝ) :
    ∃ x : EuclideanSpace ℝ (Fin M), ‖x‖ = 1 ∧ ‖B.toEuclideanLin x‖ ^ 2 = minEigenvalueGram B := by
  rcases exists_unit_norm_apply_eq_sigmaMin hM B with ⟨x, hx, hBx⟩
  exact ⟨x, hx, by rw [minEigenvalueGram_def, hBx]⟩

/-- Variational (Rayleigh infimum) characterization of `sigmaMin B ^ 2`. -/
theorem sigmaMin_sq_eq_sInf_rayleigh {ι : Type*} [Fintype ι] {M : ℕ} (hM : 1 ≤ M)
    (B : Matrix ι (Fin M) ℝ) :
    sigmaMin B ^ 2 =
      sInf {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin M), ‖x‖ = 1 ∧ r = ‖B.toEuclideanLin x‖ ^ 2} := by
  rcases exists_unit_rayleigh_eq_minEigenvalueGram hM B with ⟨x₀, hx₀, hBx₀⟩
  have hne : {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin M),
      ‖x‖ = 1 ∧ r = ‖B.toEuclideanLin x‖ ^ 2}.Nonempty :=
    ⟨‖B.toEuclideanLin x₀‖ ^ 2, x₀, hx₀, rfl⟩
  have hbdd : BddBelow {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin M),
      ‖x‖ = 1 ∧ r = ‖B.toEuclideanLin x‖ ^ 2} :=
    ⟨sigmaMin B ^ 2, by rintro r ⟨x, hx, rfl⟩; exact minEigenvalueGram_le_rayleigh B hx⟩
  refine le_antisymm ?_ ?_
  · exact le_csInf hne fun r ⟨x, hx, hr⟩ ↦ hr ▸ minEigenvalueGram_le_rayleigh B hx
  · exact (csInf_le hbdd ⟨x₀, hx₀, rfl⟩).trans_eq hBx₀

/-- For `1 ≤ M`, `(sigmaMin B) ^ 2` equals the smallest eigenvalue of `Bᴴ * B` (`= Bᵀ * B`). -/
theorem sigmaMin_sq_eq_min_eigenvalue_gram {ι : Type*} [Fintype ι] {M : ℕ} (hM : 1 ≤ M)
    (B : Matrix ι (Fin M) ℝ) :
    (sigmaMin B) ^ 2 =
      (Matrix.isHermitian_conjTranspose_mul_self B).eigenvalues₀
        ⟨M - 1, by simp [Fintype.card_fin]; omega⟩ := by
  have hH := Matrix.isHermitian_conjTranspose_mul_self B
  classical
  have hcard : Fintype.card (Fin M) = M := Fintype.card_fin M
  let eqv₁ : Fin (Fintype.card (Fin M)) ≃ Fin M :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin M)))
  let eqv₂ : Fin (Fintype.card (Fin M)) ≃ Fin M := finCongr hcard
  let e : OrthonormalBasis (Fin M) ℝ (EuclideanSpace ℝ (Fin M)) :=
    hH.eigenvectorBasis.reindex (eqv₁.symm.trans eqv₂)
  have hanti : Antitone (fun i : Fin M ↦ hH.eigenvalues₀ (eqv₂.symm i)) := by
    intro i j hij
    exact hH.eigenvalues₀_antitone (by simpa [eqv₂] using hij)
  have hadj : LinearMap.adjoint B.toEuclideanLin ∘ₗ B.toEuclideanLin =
      (Bᴴ * B).toEuclideanLin := by
    ext x j
    rw [LinearMap.comp_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change (Bᴴ *ᵥ (B *ᵥ x.ofLp)) j = ((Bᴴ * B) *ᵥ x.ofLp) j
    exact (congrFun (Matrix.mulVec_mulVec x.ofLp Bᴴ B) j)
  have he : ∀ i : Fin M,
      (LinearMap.adjoint B.toEuclideanLin ∘ₗ B.toEuclideanLin) (e i) =
        ((hH.eigenvalues₀ (eqv₂.symm i) : ℝ) : ℝ) • e i := by
    intro i
    rw [hadj]
    have hmul := hH.mulVec_eigenvectorBasis (eqv₁ (eqv₂.symm i))
    have heig : hH.eigenvalues (eqv₁ (eqv₂.symm i)) = hH.eigenvalues₀ (eqv₂.symm i) := by
      change hH.eigenvalues₀ (eqv₁.symm (eqv₁ (eqv₂.symm i))) = hH.eigenvalues₀ (eqv₂.symm i)
      simp
    rw [heig] at hmul
    ext j
    have hmulj := congrFun hmul j
    simpa [e, toEuclideanLin_coord] using hmulj
  have hsq := LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    B.toEuclideanLin e hanti he ⟨M - 1, by omega⟩
  rw [sigmaMin_eq_singularValue hM, Matrix.singularValue_def]
  simpa [eqv₂] using hsq

/-- If `Fintype.card ι < M`, then `minEigenvalueGram B = 0`. -/
theorem minEigenvalueGram_eq_zero_of_card_lt {ι : Type*} [Fintype ι] {M : ℕ}
    (B : Matrix ι (Fin M) ℝ) (hcard : Fintype.card ι < M) :
    minEigenvalueGram B = 0 := by
  have hM : 1 ≤ M := by omega
  have hrank : B.rank < M := lt_of_le_of_lt (Matrix.rank_le_card_height B) hcard
  rw [minEigenvalueGram_def, (sigmaMin_eq_zero_iff hM B).mpr hrank, zero_pow two_ne_zero]

end RowSubmatricesAndSingularValues

/-! ### 2. Section 2: Phase Retrieval Setup -/

section PhaseRetrievalSetup

/-- A matrix `A ∈ ℝ^{N × M}` is full spark if every `M`-row submatrix has full rank `M`. -/
def IsFullSpark {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) : Prop :=
  ∀ T : Finset (Fin N), T.card = M → (rowSubmatrix A T).rank = M

/-- Definitional unfolding of `IsFullSpark`. -/
theorem isFullSpark_def {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    IsFullSpark A ↔ ∀ T : Finset (Fin N), T.card = M → (rowSubmatrix A T).rank = M := by rfl

/-- The Balan–Wang subset stability quantity
`ω(A) := min_{S ⊂ [N] : rank(A_S) < M} σ_M(A_{Sᶜ})` (defined as `0` for `M = 0`). -/
noncomputable def omega {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) : ℝ :=
  if hM : 1 ≤ M then
    let badSets := (Finset.univ : Finset (Finset (Fin N))).filter
      (fun S ↦ (rowSubmatrix A S).rank < M)
    have hne : badSets.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have h0 : (rowSubmatrix A ∅).rank ≤ 0 := by
        simpa using Matrix.rank_le_card_height (rowSubmatrix A ∅)
      omega⟩⟩
    badSets.inf' hne (fun S ↦ sigmaMin (rowSubmatrix A Sᶜ))
  else 0

/-- Definitional expansion of `omega` for `1 ≤ M`. -/
theorem omega_eq_inf' {N M : ℕ} (hM : 1 ≤ M) (A : Matrix (Fin N) (Fin M) ℝ)
    (hne : ((Finset.univ : Finset (Finset (Fin N))).filter
      (fun S ↦ (rowSubmatrix A S).rank < M)).Nonempty) :
    omega A =
      ((Finset.univ : Finset (Finset (Fin N))).filter
        (fun S ↦ (rowSubmatrix A S).rank < M)).inf' hne
        (fun S ↦ sigmaMin (rowSubmatrix A Sᶜ)) := by
  rw [omega]
  split_ifs
  rfl

/-- `omega A` is nonnegative. -/
theorem omega_nonneg {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) : 0 ≤ omega A := by
  by_cases hM : 1 ≤ M
  · have hne : ((Finset.univ : Finset (Finset (Fin N))).filter
        (fun S ↦ (rowSubmatrix A S).rank < M)).Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h0 : (rowSubmatrix A ∅).rank ≤ 0 := by
          simpa using Matrix.rank_le_card_height (rowSubmatrix A ∅)
        omega⟩⟩
    rw [omega_eq_inf' hM A hne, Finset.le_inf'_iff]
    intro S _
    exact sigmaMin_nonneg _
  · rw [omega, dite_eq_right_iff.mpr (fun h ↦ False.elim (hM h))]

/-- `omega A ≤ sigmaMin (rowSubmatrix A Sᶜ)` whenever `(rowSubmatrix A S).rank < M` (`1 ≤ M`). -/
theorem omega_le_sigmaMin_compl {N M : ℕ} (hM : 1 ≤ M) (A : Matrix (Fin N) (Fin M) ℝ)
    {S : Finset (Fin N)} (hS : (rowSubmatrix A S).rank < M) :
    omega A ≤ sigmaMin (rowSubmatrix A Sᶜ) := by
  have hmem : S ∈ (Finset.univ : Finset (Finset (Fin N))).filter
      (fun S ↦ (rowSubmatrix A S).rank < M) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩
  rw [omega_eq_inf' hM A ⟨S, hmem⟩]
  exact Finset.inf'_le _ hmem

/-- The real phaseless measurement map `Φ_A(x) = |Ax|`. -/
noncomputable def phaselessMap {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ)
    (x : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i ↦ |(A.toEuclideanLin x) i|)

/-- Definitional expansion of `phaselessMap`. -/
theorem phaselessMap_def {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ)
    (x : EuclideanSpace ℝ (Fin M)) :
    phaselessMap A x = WithLp.toLp 2 (fun i ↦ |(A.toEuclideanLin x) i|) := by rfl

/-- Coordinatewise evaluation of `phaselessMap`. -/
@[simp] theorem phaselessMap_apply {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ)
    (x : EuclideanSpace ℝ (Fin M)) (i : Fin N) :
    (phaselessMap A x) i = |(A.toEuclideanLin x) i| := by rfl

/-- `phaselessMap A 0 = 0`. -/
@[simp] theorem phaselessMap_zero {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    phaselessMap A 0 = 0 := by
  ext i
  simp

/-- The quotient metric `dist(x, y) = min(‖x - y‖, ‖x + y‖)` on `ℝ^M / {±1}`. -/
noncomputable def quotientDist {M : ℕ} (x y : EuclideanSpace ℝ (Fin M)) : ℝ :=
  min ‖x - y‖ ‖x + y‖

/-- Definitional expansion of `quotientDist`. -/
theorem quotientDist_def {M : ℕ} (x y : EuclideanSpace ℝ (Fin M)) :
    quotientDist x y = min ‖x - y‖ ‖x + y‖ := by rfl

/-- `quotientDist x y` is nonnegative. -/
theorem quotientDist_nonneg {M : ℕ} (x y : EuclideanSpace ℝ (Fin M)) :
    0 ≤ quotientDist x y :=
  le_min (norm_nonneg _) (norm_nonneg _)

/-- `quotientDist x 0 = ‖x‖`. -/
@[simp] theorem quotientDist_zero_right {M : ℕ} (x : EuclideanSpace ℝ (Fin M)) :
    quotientDist x 0 = ‖x‖ := by
  simp [quotientDist_def]

/-- Optimal lower Lipschitz constant `L_A` of `Φ_A` with respect to `quotientDist`. -/
noncomputable def lowerLipschitz {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) : ℝ :=
  sInf {r : ℝ | ∃ x y : EuclideanSpace ℝ (Fin M),
    quotientDist x y ≠ 0 ∧ r = ‖phaselessMap A x - phaselessMap A y‖ / quotientDist x y}

/-- Definitional expansion of `lowerLipschitz`. -/
theorem lowerLipschitz_def {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    lowerLipschitz A = sInf {r : ℝ | ∃ x y : EuclideanSpace ℝ (Fin M),
      quotientDist x y ≠ 0 ∧ r = ‖phaselessMap A x - phaselessMap A y‖ / quotientDist x y} := by
  rfl

/-- Optimal upper Lipschitz constant `U_A` of `Φ_A` with respect to `quotientDist`. -/
noncomputable def upperLipschitz {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x y : EuclideanSpace ℝ (Fin M),
    quotientDist x y ≠ 0 ∧ r = ‖phaselessMap A x - phaselessMap A y‖ / quotientDist x y}

/-- Definitional expansion of `upperLipschitz`. -/
theorem upperLipschitz_def {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    upperLipschitz A = sSup {r : ℝ | ∃ x y : EuclideanSpace ℝ (Fin M),
      quotientDist x y ≠ 0 ∧ r = ‖phaselessMap A x - phaselessMap A y‖ / quotientDist x y} := by
  rfl

/-- The Balan–Wang partition stability parameter
`Δ_A := min_{I ⊂ [N]} √(λ_min(A_Iᵀ A_I) + λ_min(A_{Iᶜ}ᵀ A_{Iᶜ}))`. -/
noncomputable def deltaParam {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun I : Finset (Fin N) ↦
    Real.sqrt (minEigenvalueGram (rowSubmatrix A I) + minEigenvalueGram (rowSubmatrix A Iᶜ)))

/-- Definitional expansion of `deltaParam`. -/
theorem deltaParam_def {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    deltaParam A = Finset.univ.inf' Finset.univ_nonempty (fun I : Finset (Fin N) ↦
      Real.sqrt (minEigenvalueGram (rowSubmatrix A I) +
        minEigenvalueGram (rowSubmatrix A Iᶜ))) := by rfl

/-- `deltaParam A` is nonnegative. -/
theorem deltaParam_nonneg {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) : 0 ≤ deltaParam A := by
  rw [deltaParam_def, Finset.le_inf'_iff]
  intro I _
  exact Real.sqrt_nonneg _

/-- The phase-retrieval condition number `β_A := U_A / L_A` in `ℝ≥0∞`, with `β_A = ⊤` when
`L_A = 0`. -/
noncomputable def condNumber {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) : ℝ≥0∞ :=
  if lowerLipschitz A = 0 then ⊤ else ENNReal.ofReal (upperLipschitz A / lowerLipschitz A)

/-- Definitional expansion of `condNumber`. -/
theorem condNumber_def {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    condNumber A =
      if lowerLipschitz A = 0 then ⊤ else ENNReal.ofReal (upperLipschitz A / lowerLipschitz A) :=
  by rfl

/-- Maximum Euclidean row norm `max_k ‖A_k‖_2` of `A ∈ ℝ^{N × M}` (defined as `0` if `N = 0`). -/
noncomputable def maxRowNorm {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) : ℝ :=
  if hN : 0 < N then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
      (fun k : Fin N ↦ ‖WithLp.toLp 2 (A k)‖)
  else 0

/-- Definitional expansion of `maxRowNorm` when `0 < N`. -/
theorem maxRowNorm_eq_sup' {N M : ℕ} (hN : 0 < N) (A : Matrix (Fin N) (Fin M) ℝ) :
    maxRowNorm A = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
      (fun k : Fin N ↦ ‖WithLp.toLp 2 (A k)‖) := by
  rw [maxRowNorm]
  split_ifs
  rfl

/-- `maxRowNorm A` is nonnegative. -/
theorem maxRowNorm_nonneg {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) : 0 ≤ maxRowNorm A := by
  by_cases hN : 0 < N
  · rw [maxRowNorm_eq_sup' hN]
    exact le_trans (norm_nonneg _)
      (Finset.le_sup' (fun k : Fin N ↦ ‖WithLp.toLp 2 (A k)‖) (Finset.mem_univ ⟨0, hN⟩))
  · rw [maxRowNorm, dite_eq_right_iff.mpr (fun h ↦ False.elim (hN h))]

/-- Each row norm is bounded by `maxRowNorm A`. -/
theorem norm_row_le_maxRowNorm {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) (k : Fin N) :
    ‖WithLp.toLp 2 (A k)‖ ≤ maxRowNorm A := by
  have hN : 0 < N := Fin.pos k
  rw [maxRowNorm_eq_sup' hN]
  exact Finset.le_sup' (fun i : Fin N ↦ ‖WithLp.toLp 2 (A i)‖) (Finset.mem_univ k)

end PhaseRetrievalSetup

/-! ### 3. Sections 4–6 and 9: Gaussian Counting, Overlap, Hard-Edge, and Linearization -/

section GaussianCountingAndOverlap

/-- Number of `M`-element subsets of `[2M - 1]`: `K_M := C(2M - 1, M)`. -/
def K_M (M : ℕ) : ℕ :=
  (2 * M - 1).choose M

/-- Definitional expansion of `K_M`. -/
theorem K_M_def (M : ℕ) : K_M M = (2 * M - 1).choose M := by rfl

/-- Bad-minor event `E_T(t) := {A | σ_min(A_T) ≤ t / √M}`. -/
def badMinorEvent {M : ℕ} (T : Finset (Fin (2 * M - 1))) (t : ℝ) :
    Set (Matrix (Fin (2 * M - 1)) (Fin M) ℝ) :=
  {A | sigmaMin (rowSubmatrix A T) ≤ t / Real.sqrt (M : ℝ)}

/-- Definitional expansion of `badMinorEvent`. -/
theorem badMinorEvent_def {M : ℕ} (T : Finset (Fin (2 * M - 1))) (t : ℝ) :
    badMinorEvent T t = {A | sigmaMin (rowSubmatrix A T) ≤ t / Real.sqrt (M : ℝ)} := by rfl

/-- Membership characterization of `badMinorEvent`. -/
@[simp] theorem mem_badMinorEvent {M : ℕ} (T : Finset (Fin (2 * M - 1))) (t : ℝ)
    (A : Matrix (Fin (2 * M - 1)) (Fin M) ℝ) :
    A ∈ badMinorEvent T t ↔ sigmaMin (rowSubmatrix A T) ≤ t / Real.sqrt (M : ℝ) := by rfl

/-- `badMinorEvent T t` is measurable (in fact closed). -/
theorem measurableSet_badMinorEvent {M : ℕ} (T : Finset (Fin (2 * M - 1))) (t : ℝ) :
    MeasurableSet (badMinorEvent T t) :=
  measurableSet_le (measurable_sigmaMin.comp (measurable_rowSubmatrix T)) measurable_const

/-- Count of bad `M`-minors `Z_t(A) := ∑_{|T| = M} 1_{E_T(t)}(A)`. -/
noncomputable def badMinorCount (M : ℕ) (t : ℝ) (A : Matrix (Fin (2 * M - 1)) (Fin M) ℝ) : ℝ :=
  ∑ T ∈ (Finset.univ : Finset (Fin (2 * M - 1))).powersetCard M,
    (badMinorEvent T t).indicator (fun _ ↦ (1 : ℝ)) A

/-- Definitional expansion of `badMinorCount`. -/
theorem badMinorCount_def (M : ℕ) (t : ℝ) (A : Matrix (Fin (2 * M - 1)) (Fin M) ℝ) :
    badMinorCount M t A =
      ∑ T ∈ (Finset.univ : Finset (Fin (2 * M - 1))).powersetCard M,
        (badMinorEvent T t).indicator (fun _ ↦ (1 : ℝ)) A := by rfl

/-- `badMinorCount M t A` is nonnegative. -/
theorem badMinorCount_nonneg (M : ℕ) (t : ℝ) (A : Matrix (Fin (2 * M - 1)) (Fin M) ℝ) :
    0 ≤ badMinorCount M t A := by
  rw [badMinorCount_def]
  exact Finset.sum_nonneg fun T _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) A

/-- `badMinorCount M t` is measurable. -/
theorem measurable_badMinorCount (M : ℕ) (t : ℝ) :
    Measurable (badMinorCount M t) := by
  unfold badMinorCount
  exact Finset.measurable_sum _ fun T _ ↦
    measurable_const.indicator (measurableSet_badMinorEvent T t)

/-- Number `a_s := C(M, s) * C(M - 1, s)` of `M`-subsets `U` with `|T \ U| = s` for fixed `T`. -/
def overlapCount (M s : ℕ) : ℕ :=
  M.choose s * (M - 1).choose s

/-- Definitional expansion of `overlapCount`. -/
theorem overlapCount_def (M s : ℕ) : overlapCount M s = M.choose s * (M - 1).choose s := by rfl

/-- Single square minor bad-tail probability `p_M(t) := P(σ_min(G) ≤ t / √M)` for
`G ~ stdGaussianMatrix M M`. -/
noncomputable def singleMinorProb (M : ℕ) (t : ℝ) : ℝ :=
  (stdGaussianMatrix M M).real {G | sigmaMin G ≤ t / Real.sqrt (M : ℝ)}

/-- Definitional expansion of `singleMinorProb`. -/
theorem singleMinorProb_def (M : ℕ) (t : ℝ) :
    singleMinorProb M t =
      (stdGaussianMatrix M M).real {G | sigmaMin G ≤ t / Real.sqrt (M : ℝ)} := by rfl

/-- `singleMinorProb M t` is nonnegative. -/
theorem singleMinorProb_nonneg (M : ℕ) (t : ℝ) : 0 ≤ singleMinorProb M t :=
  measureReal_nonneg

/-- `singleMinorProb M t ≤ 1`. -/
theorem singleMinorProb_le_one (M : ℕ) (t : ℝ) : singleMinorProb M t ≤ 1 := by
  rw [singleMinorProb_def, Measure.real_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- Vertical concatenation `[C; G]` of an `m₁ × M` matrix `C` and an `m₂ × M` matrix `G`. -/
def vertStack {m₁ m₂ M : ℕ} (C : Matrix (Fin m₁) (Fin M) ℝ) (G : Matrix (Fin m₂) (Fin M) ℝ) :
    Matrix (Fin (m₁ + m₂)) (Fin M) ℝ :=
  Matrix.of (Fin.append C G)

/-- Definitional expansion of `vertStack`. -/
theorem vertStack_def {m₁ m₂ M : ℕ} (C : Matrix (Fin m₁) (Fin M) ℝ)
    (G : Matrix (Fin m₂) (Fin M) ℝ) :
    vertStack C G = Matrix.of (Fin.append C G) := by rfl

/-- Top block evaluation of `vertStack`. -/
@[simp] theorem vertStack_castAdd {m₁ m₂ M : ℕ} (C : Matrix (Fin m₁) (Fin M) ℝ)
    (G : Matrix (Fin m₂) (Fin M) ℝ) (i : Fin m₁) (j : Fin M) :
    vertStack C G (Fin.castAdd m₂ i) j = C i j := by
  rw [vertStack_def, Matrix.of_apply]
  exact congrFun (Fin.append_left C G i) j

/-- Bottom block evaluation of `vertStack`. -/
@[simp] theorem vertStack_natAdd {m₁ m₂ M : ℕ} (C : Matrix (Fin m₁) (Fin M) ℝ)
    (G : Matrix (Fin m₂) (Fin M) ℝ) (i : Fin m₂) (j : Fin M) :
    vertStack C G (Fin.natAdd m₁ i) j = G i j := by
  rw [vertStack_def, Matrix.of_apply]
  exact congrFun (Fin.append_right C G i) j

/-- Extracting the top `m₁` rows of `vertStack C G` recovers `C`. -/
@[simp] theorem submatrix_castAdd_vertStack {m₁ m₂ M : ℕ} (C : Matrix (Fin m₁) (Fin M) ℝ)
    (G : Matrix (Fin m₂) (Fin M) ℝ) :
    (vertStack C G).submatrix (Fin.castAdd m₂) id = C := by
  ext i j
  exact vertStack_castAdd C G i j

/-- Extracting the bottom `m₂` rows of `vertStack C G` recovers `G`. -/
@[simp] theorem submatrix_natAdd_vertStack {m₁ m₂ M : ℕ} (C : Matrix (Fin m₁) (Fin M) ℝ)
    (G : Matrix (Fin m₂) (Fin M) ℝ) :
    (vertStack C G).submatrix (Fin.natAdd m₁) id = G := by
  ext i j
  exact vertStack_natAdd C G i j

/-- `vertStack` is jointly continuous in `(C, G)`. -/
theorem continuous_vertStack {m₁ m₂ M : ℕ} :
    Continuous (fun p : Matrix (Fin m₁) (Fin M) ℝ × Matrix (Fin m₂) (Fin M) ℝ ↦
      vertStack p.1 p.2) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
  · have h : (fun p : Matrix (Fin m₁) (Fin M) ℝ × Matrix (Fin m₂) (Fin M) ℝ ↦
        vertStack p.1 p.2 (Fin.castAdd m₂ i₁) j) = fun p ↦ p.1 i₁ j := by
      ext p; exact vertStack_castAdd p.1 p.2 i₁ j
    rw [h]
    exact (continuous_apply j).comp ((continuous_apply i₁).comp continuous_fst)
  · have h : (fun p : Matrix (Fin m₁) (Fin M) ℝ × Matrix (Fin m₂) (Fin M) ℝ ↦
        vertStack p.1 p.2 (Fin.natAdd m₁ i₂) j) = fun p ↦ p.2 i₂ j := by
      ext p; exact vertStack_natAdd p.1 p.2 i₂ j
    rw [h]
    exact (continuous_apply j).comp ((continuous_apply i₂).comp continuous_snd)

/-- `vertStack` is jointly measurable in `(C, G)`. -/
theorem measurable_vertStack {m₁ m₂ M : ℕ} :
    Measurable (fun p : Matrix (Fin m₁) (Fin M) ℝ × Matrix (Fin m₂) (Fin M) ℝ ↦
      vertStack p.1 p.2) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
  · have h : (fun p : Matrix (Fin m₁) (Fin M) ℝ × Matrix (Fin m₂) (Fin M) ℝ ↦
        vertStack p.1 p.2 (Fin.castAdd m₂ i₁) j) = fun p ↦ p.1 i₁ j := by
      ext p; exact vertStack_castAdd p.1 p.2 i₁ j
    rw [h]
    exact (measurable_pi_apply j).comp ((measurable_pi_apply i₁).comp measurable_fst)
  · have h : (fun p : Matrix (Fin m₁) (Fin M) ℝ × Matrix (Fin m₂) (Fin M) ℝ ↦
        vertStack p.1 p.2 (Fin.natAdd m₁ i₂) j) = fun p ↦ p.2 i₂ j := by
      ext p; exact vertStack_natAdd p.1 p.2 i₂ j
    rw [h]
    exact (measurable_pi_apply j).comp ((measurable_pi_apply i₂).comp measurable_snd)

/-- Conditional bad-completion probability
`q_C(t) := P_G(σ_min([C; G]) ≤ t / √M)` for `G ~ stdGaussianMatrix s M`. -/
noncomputable def condBadCompletionProb {M s : ℕ} (C : Matrix (Fin (M - s)) (Fin M) ℝ) (t : ℝ) :
    ℝ :=
  (stdGaussianMatrix s M).real {G | sigmaMin (vertStack C G) ≤ t / Real.sqrt (M : ℝ)}

/-- Definitional expansion of `condBadCompletionProb`. -/
theorem condBadCompletionProb_def {M s : ℕ} (C : Matrix (Fin (M - s)) (Fin M) ℝ) (t : ℝ) :
    condBadCompletionProb (M := M) (s := s) C t =
      (stdGaussianMatrix s M).real {G | sigmaMin (vertStack C G) ≤ t / Real.sqrt (M : ℝ)} := by
  rfl

/-- `condBadCompletionProb C t` is nonnegative. -/
theorem condBadCompletionProb_nonneg {M s : ℕ} (C : Matrix (Fin (M - s)) (Fin M) ℝ) (t : ℝ) :
    0 ≤ condBadCompletionProb (M := M) (s := s) C t :=
  measureReal_nonneg

/-- `condBadCompletionProb C t ≤ 1`. -/
theorem condBadCompletionProb_le_one {M s : ℕ} (C : Matrix (Fin (M - s)) (Fin M) ℝ) (t : ℝ) :
    condBadCompletionProb (M := M) (s := s) C t ≤ 1 := by
  rw [condBadCompletionProb_def, Measure.real_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- `condBadCompletionProb · t` is measurable in the shared block `C`. -/
theorem measurable_condBadCompletionProb (M s : ℕ) (t : ℝ) :
    Measurable (fun C : Matrix (Fin (M - s)) (Fin M) ℝ ↦
      condBadCompletionProb (M := M) (s := s) C t) := by
  have hset : MeasurableSet
      {p : Matrix (Fin (M - s)) (Fin M) ℝ × Matrix (Fin s) (Fin M) ℝ |
        sigmaMin (vertStack p.1 p.2) ≤ t / Real.sqrt (M : ℝ)} :=
    measurableSet_le (measurable_sigmaMin.comp measurable_vertStack) measurable_const
  have hmeas_enn : Measurable fun C : Matrix (Fin (M - s)) (Fin M) ℝ ↦
      (stdGaussianMatrix s M) {G | sigmaMin (vertStack C G) ≤ t / Real.sqrt (M : ℝ)} :=
    measurable_measure_prodMk_left hset
  exact ENNReal.measurable_toReal.comp hmeas_enn

/-- Pair-overlap probability `q_{M,s}(t) := E_C[q_C(t)^2]` for `C ~ stdGaussianMatrix (M - s) M`. -/
noncomputable def pairOverlapProb (M s : ℕ) (t : ℝ) : ℝ :=
  ∫ C, (condBadCompletionProb (M := M) (s := s) C t) ^ 2 ∂(stdGaussianMatrix (M - s) M)

/-- Definitional expansion of `pairOverlapProb`. -/
theorem pairOverlapProb_def (M s : ℕ) (t : ℝ) :
    pairOverlapProb M s t =
      ∫ C, (condBadCompletionProb (M := M) (s := s) C t) ^ 2 ∂(stdGaussianMatrix (M - s) M) := by
  rfl

/-- `pairOverlapProb M s t` is nonnegative. -/
theorem pairOverlapProb_nonneg (M s : ℕ) (t : ℝ) : 0 ≤ pairOverlapProb M s t :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Smallest nonzero singular value `μ_s(C) := σ_{M - s}(C)` of `C ∈ ℝ^{(M - s) × M}`
(defined as `0` when `M - s = 0`). -/
noncomputable def muRect {M s : ℕ} (C : Matrix (Fin (M - s)) (Fin M) ℝ) : ℝ :=
  if M - s = 0 then 0 else C.singularValue (M - s - 1)

/-- Definitional expansion of `muRect`. -/
theorem muRect_def {M s : ℕ} (C : Matrix (Fin (M - s)) (Fin M) ℝ) :
    muRect (M := M) (s := s) C = if M - s = 0 then 0 else C.singularValue (M - s - 1) := by rfl

/-- `muRect C` is nonnegative. -/
theorem muRect_nonneg {M s : ℕ} (C : Matrix (Fin (M - s)) (Fin M) ℝ) :
    0 ≤ muRect (M := M) (s := s) C := by
  rw [muRect_def]
  split_ifs
  · exact le_rfl
  · exact Matrix.singularValue_nonneg C (M - s - 1)

/-- `muRect` is continuous in `C`. -/
theorem continuous_muRect (M s : ℕ) :
    Continuous (fun C : Matrix (Fin (M - s)) (Fin M) ℝ ↦ muRect (M := M) (s := s) C) := by
  by_cases h : M - s = 0
  · simp [muRect_def, h, continuous_const]
  · simp [muRect_def, h, continuous_singularValue]

/-- `muRect` is measurable in `C`. -/
theorem measurable_muRect (M s : ℕ) :
    Measurable (fun C : Matrix (Fin (M - s)) (Fin M) ℝ ↦ muRect (M := M) (s := s) C) :=
  (continuous_muRect M s).measurable

/-- Density-at-zero coefficient `γ_s := (s / √2) * Γ((s + 1)/2) / Γ((s + 2)/2)` for the least
singular value of an `s × s` real standard Gaussian matrix. -/
noncomputable def gammaCoeff (s : ℕ) : ℝ :=
  (s : ℝ) / Real.sqrt 2 * (Real.Gamma (((s : ℝ) + 1) / 2) / Real.Gamma (((s : ℝ) + 2) / 2))

/-- Definitional expansion of `gammaCoeff`. -/
theorem gammaCoeff_def (s : ℕ) :
    gammaCoeff s =
      (s : ℝ) / Real.sqrt 2 *
        (Real.Gamma (((s : ℝ) + 1) / 2) / Real.Gamma (((s : ℝ) + 2) / 2)) := by rfl

/-- `gammaCoeff s` is nonnegative for every `s : ℕ`. -/
theorem gammaCoeff_nonneg (s : ℕ) : 0 ≤ gammaCoeff s := by
  rw [gammaCoeff_def]
  have h1 : 0 < Real.Gamma (((s : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Real.Gamma (((s : ℝ) + 2) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- `gammaCoeff s` is strictly positive for `1 ≤ s`. -/
theorem gammaCoeff_pos {s : ℕ} (hs : 1 ≤ s) : 0 < gammaCoeff s := by
  rw [gammaCoeff_def]
  have hs' : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : 0 < Real.Gamma (((s : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Real.Gamma (((s : ℝ) + 2) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Haar-uniform probability measure on the unit sphere `S^{s - 1} ⊂ ℝ^s`, pushed forward from
`ProbabilityTheory.haarOrthogonalMeasure s` via `Q ↦ Q e_0` (and `Measure.dirac 0` when `s = 0`). -/
noncomputable def haarSphereMeasure (s : ℕ) : Measure (Fin s → ℝ) :=
  (haarOrthogonalMeasure s).map (fun Q : Matrix.orthogonalGroup (Fin s) ℝ ↦
    if hs : 0 < s then (Q : Matrix (Fin s) (Fin s) ℝ) *ᵥ Pi.single (M := fun _ ↦ ℝ) ⟨0, hs⟩ 1
    else 0)

/-- Definitional expansion of `haarSphereMeasure`. -/
theorem haarSphereMeasure_def (s : ℕ) :
    haarSphereMeasure s = (haarOrthogonalMeasure s).map (fun Q : Matrix.orthogonalGroup (Fin s) ℝ ↦
      if hs : 0 < s then (Q : Matrix (Fin s) (Fin s) ℝ) *ᵥ Pi.single (M := fun _ ↦ ℝ) ⟨0, hs⟩ 1
      else 0) := by rfl

/-- For `0 < s`, `haarSphereMeasure s` is the pushforward of `haarOrthogonalMeasure s` along
`Q ↦ Q *ᵥ e_0`. -/
theorem haarSphereMeasure_eq_map_of_pos {s : ℕ} (hs : 0 < s) :
    haarSphereMeasure s = (haarOrthogonalMeasure s).map (fun Q : Matrix.orthogonalGroup (Fin s) ℝ ↦
      (Q : Matrix (Fin s) (Fin s) ℝ) *ᵥ Pi.single (M := fun _ ↦ ℝ) ⟨0, hs⟩ 1) := by
  simp [haarSphereMeasure_def, hs]

/-- For `[NeZero s]`, `haarSphereMeasure s` is the pushforward of `haarOrthogonalMeasure s` along
`Q ↦ Q *ᵥ Pi.single 0 1`. -/
theorem haarSphereMeasure_eq_map (s : ℕ) [NeZero s] :
    haarSphereMeasure s = (haarOrthogonalMeasure s).map (fun Q : Matrix.orthogonalGroup (Fin s) ℝ ↦
      (Q : Matrix (Fin s) (Fin s) ℝ) *ᵥ Pi.single (M := fun _ ↦ ℝ) 0 1) := by
  have hs : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  rw [haarSphereMeasure_eq_map_of_pos hs]
  rfl

/-- `haarSphereMeasure s` is a probability measure for every `s : ℕ`. -/
instance isProbabilityMeasure_haarSphereMeasure (s : ℕ) :
    IsProbabilityMeasure (haarSphereMeasure s) := by
  rw [haarSphereMeasure_def]
  have hcont : Continuous (fun Q : Matrix.orthogonalGroup (Fin s) ℝ ↦
      if hs : 0 < s then (Q : Matrix (Fin s) (Fin s) ℝ) *ᵥ Pi.single (M := fun _ ↦ ℝ) ⟨0, hs⟩ 1
      else 0) := by
    by_cases hs : 0 < s
    · have h : (fun Q : Matrix.orthogonalGroup (Fin s) ℝ ↦
          if hs' : 0 < s then
            (Q : Matrix (Fin s) (Fin s) ℝ) *ᵥ Pi.single (M := fun _ ↦ ℝ) ⟨0, hs'⟩ 1
          else 0) = fun Q : Matrix.orthogonalGroup (Fin s) ℝ ↦
            (Q : Matrix (Fin s) (Fin s) ℝ) *ᵥ Pi.single (M := fun _ ↦ ℝ) ⟨0, hs⟩ 1 := by
        ext Q i
        split_ifs
        rfl
      rw [h]
      refine continuous_pi fun i ↦ ?_
      have hcol : (fun Q : Matrix.orthogonalGroup (Fin s) ℝ ↦
          ((Q : Matrix (Fin s) (Fin s) ℝ) *ᵥ Pi.single (M := fun _ ↦ ℝ) ⟨0, hs⟩ 1) i) =
          fun Q : Matrix.orthogonalGroup (Fin s) ℝ ↦
            (Q : Matrix (Fin s) (Fin s) ℝ) i ⟨0, hs⟩ := by
        ext Q
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hcol]
      exact (continuous_apply (⟨0, hs⟩ : Fin s)).comp
        ((continuous_apply i).comp continuous_subtype_val)
    · have h : (fun Q : Matrix.orthogonalGroup (Fin s) ℝ ↦
          if hs' : 0 < s then
            (Q : Matrix (Fin s) (Fin s) ℝ) *ᵥ Pi.single (M := fun _ ↦ ℝ) ⟨0, hs'⟩ 1
          else 0) = fun _ ↦ 0 := by
        ext Q i
        rw [dite_eq_right_iff.mpr (fun h ↦ False.elim (hs h))]
      rw [h]
      exact continuous_const
  exact (Measure.isProbabilityMeasure_map_iff hcont.measurable.aemeasurable).mpr inferInstance

/-- Average row norm `a_s(K) := E_u ‖uᵀ K‖_2` over a Haar-uniform unit vector `u ∈ S^{s-1}`. -/
noncomputable def haarRowNormMean {s n : ℕ} (K : Matrix (Fin s) (Fin n) ℝ) : ℝ :=
  ∫ u, ‖WithLp.toLp 2 (Kᵀ *ᵥ u)‖ ∂(haarSphereMeasure s)

/-- Definitional expansion of `haarRowNormMean`. -/
theorem haarRowNormMean_def {s n : ℕ} (K : Matrix (Fin s) (Fin n) ℝ) :
    haarRowNormMean K = ∫ u, ‖WithLp.toLp 2 (Kᵀ *ᵥ u)‖ ∂(haarSphereMeasure s) := by rfl

/-- `haarRowNormMean K` is nonnegative. -/
theorem haarRowNormMean_nonneg {s n : ℕ} (K : Matrix (Fin s) (Fin n) ℝ) :
    0 ≤ haarRowNormMean K :=
  integral_nonneg fun _ ↦ norm_nonneg _

/-- Equivalent Euclidean-operator form of `haarRowNormMean`. -/
theorem haarRowNormMean_eq_integral_toEuclideanLin {s n : ℕ} (K : Matrix (Fin s) (Fin n) ℝ) :
    haarRowNormMean K = ∫ u, ‖Kᵀ.toEuclideanLin (WithLp.toLp 2 u)‖ ∂(haarSphereMeasure s) := by
  rw [haarRowNormMean_def]
  rfl

/-- Inverse-tail probability `Ψ_s(K; r) := P_{X_s}(‖X_s⁻¹ K‖_2 ≥ r)` for `r > 0`, with the
convention `Ψ_s(K; r) = 1` for `r ≤ 0`. -/
noncomputable def inverseTailProb {s n : ℕ} (K : Matrix (Fin s) (Fin n) ℝ) (r : ℝ) : ℝ :=
  if r ≤ 0 then 1
  else (stdGaussianMatrix s s).real {X | r ≤ Matrix.spectralNorm (X⁻¹ * K)}

/-- Definitional expansion of `inverseTailProb`. -/
theorem inverseTailProb_def {s n : ℕ} (K : Matrix (Fin s) (Fin n) ℝ) (r : ℝ) :
    inverseTailProb K r =
      if r ≤ 0 then 1
      else (stdGaussianMatrix s s).real {X | r ≤ Matrix.spectralNorm (X⁻¹ * K)} := by rfl

/-- `inverseTailProb K r = 1` whenever `r ≤ 0`. -/
theorem inverseTailProb_of_nonpos {s n : ℕ} (K : Matrix (Fin s) (Fin n) ℝ) {r : ℝ} (hr : r ≤ 0) :
    inverseTailProb K r = 1 := by
  rw [inverseTailProb_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hr))]

/-- `inverseTailProb K r` for `0 < r`. -/
theorem inverseTailProb_of_pos {s n : ℕ} (K : Matrix (Fin s) (Fin n) ℝ) {r : ℝ} (hr : 0 < r) :
    inverseTailProb K r =
      (stdGaussianMatrix s s).real {X | r ≤ Matrix.spectralNorm (X⁻¹ * K)} := by
  rw [inverseTailProb_def, ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_le.mpr hr) h))]

/-- `inverseTailProb K r` is nonnegative. -/
theorem inverseTailProb_nonneg {s n : ℕ} (K : Matrix (Fin s) (Fin n) ℝ) (r : ℝ) :
    0 ≤ inverseTailProb K r := by
  rw [inverseTailProb_def]
  split_ifs
  · exact zero_le_one
  · exact measureReal_nonneg

/-- `inverseTailProb K r ≤ 1`. -/
theorem inverseTailProb_le_one {s n : ℕ} (K : Matrix (Fin s) (Fin n) ℝ) (r : ℝ) :
    inverseTailProb K r ≤ 1 := by
  rw [inverseTailProb_def]
  split_ifs
  · exact le_rfl
  · rw [Measure.real_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- Central overlap index set `C_{η, M} := {s : ℕ | η M ≤ s ≤ (1 - η) M}`. -/
def centralOverlapSet (η : ℝ) (M : ℕ) : Set ℕ :=
  {s : ℕ | η * (M : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ (1 - η) * (M : ℝ)}

/-- Definitional expansion of `centralOverlapSet`. -/
theorem centralOverlapSet_def (η : ℝ) (M : ℕ) :
    centralOverlapSet η M =
      {s : ℕ | η * (M : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ (1 - η) * (M : ℝ)} := by rfl

/-- Membership characterization of `centralOverlapSet`. -/
@[simp] theorem mem_centralOverlapSet {η : ℝ} {M s : ℕ} :
    s ∈ centralOverlapSet η M ↔
      η * (M : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ (1 - η) * (M : ℝ) := by rfl

/-- Conditional linearization coefficient
`Θ_{M, s}(C) := (γ_s / √M) * E_z √(1 + zᵀ (C Cᵀ)⁻¹ z)` for `z ~ N(0, I_{M-s})`. -/
noncomputable def thetaCoeff (M s : ℕ) (C : Matrix (Fin (M - s)) (Fin M) ℝ) : ℝ :=
  (gammaCoeff s / Real.sqrt (M : ℝ)) *
    ∫ z : EuclideanSpace ℝ (Fin (M - s)),
      Real.sqrt (1 + z.ofLp ⬝ᵥ ((C * Cᵀ)⁻¹ *ᵥ z.ofLp))
      ∂(stdGaussian (EuclideanSpace ℝ (Fin (M - s))))

/-- Definitional expansion of `thetaCoeff`. -/
theorem thetaCoeff_def (M s : ℕ) (C : Matrix (Fin (M - s)) (Fin M) ℝ) :
    thetaCoeff M s C =
      (gammaCoeff s / Real.sqrt (M : ℝ)) *
        ∫ z : EuclideanSpace ℝ (Fin (M - s)),
          Real.sqrt (1 + z.ofLp ⬝ᵥ ((C * Cᵀ)⁻¹ *ᵥ z.ofLp))
          ∂(stdGaussian (EuclideanSpace ℝ (Fin (M - s)))) := by rfl

/-- `thetaCoeff M s C` is nonnegative. -/
theorem thetaCoeff_nonneg (M s : ℕ) (C : Matrix (Fin (M - s)) (Fin M) ℝ) :
    0 ≤ thetaCoeff M s C := by
  rw [thetaCoeff_def]
  exact mul_nonneg (div_nonneg (gammaCoeff_nonneg s) (Real.sqrt_nonneg _))
    (integral_nonneg fun _ ↦ Real.sqrt_nonneg _)

end GaussianCountingAndOverlap

end Papers.arxiv_2609_28198
