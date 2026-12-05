/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Zhang, Jia-Yin Peng, Bing-Zhao Li,
   "Graph Fractional Fourier Transform: A Unified and Efficient Sampling Theory",
   arXiv:2605.26180 (v1), https://arxiv.org/abs/2605.26180v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_26180.SamplingRecovery
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.Rank
import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm

/-!
# Localized Basis Sampling Criteria: MinPinv, MaxSig, and MaxVol

Localized-basis reconstruction error factorization, Frobenius pseudoinverse and singular-value
identities, and equivalence of the MinPinv, MaxSig, and MaxVol vertex-selection criteria with
localized A-optimal, T-optimal, and D-optimal experimental designs from Section 4.3 and Table 1
(Rows 4–6) of *Graph Fractional Fourier Transform: A Unified and Efficient Sampling Theory*
(`arXiv:2605.26180v1`) under standard Lean axioms.

## Main declarations

* `frobNorm`, `frobNorm_def`, `frobNorm_nonneg`, `frobNorm_conjTranspose`, `frobNorm_mul_le`,
  `frobNorm_sq_eq_sum_norm_sq`, `frobNorm_sq_eq_re_trace`, `frobNorm_sq_eq_sum_sq_singularValues`.
* `mpReconMatrix_eq_sandwich_pinv_mul_vertexLimiting`,
  `mpReconMatrix_eq_spectralLimiting_sandwich_pinv`,
  `sandwich_pinv_mul_vertexLimiting_eq_unitary_mul`, `frobNorm_localizedBasis_error_le`.
* `singularValues_vertexLimiting_mul_mul_vertexLimiting`, `minPinv_frobNorm_sq_chain`,
  `minPinv_le_iff_trace_pinv_le`, `minPinv_le_iff_sum_inv_sq_le`, `minPinv_le_iff_trace_inv_le`,
  `minPinv_greedy_le_iff`.
* `maxSig_frobNorm_sq_chain`, `maxSig_le_iff_trace_le`, `maxSig_le_iff_sum_sq_le`,
  `re_trace_submatrixSlice_insert`, `maxSig_greedy_le_iff`,
  `submatrixSlice_conjTranspose_mul_submatrixSlice_eq`, `det_submatrixSlice_conjTranspose_mul_eq`,
  `posDef_submatrixSlice_spectralLimiting`, `re_det_submatrixSlice_spectralLimiting_pos`,
  `re_det_inv_submatrixSlice_spectralLimiting`, `maxVol_le_iff_det_inv_le`, `maxVol_greedy_det_eq`,
  `det_submatrixSlice_spectralLimiting_eq_zero_of_card_lt`, `maxVol_greedy_le_iff`.

## Source correspondence

* `elsarticle-template.tex`: Section 4.3 (`\label{Sec:4.3}`, lines 760–980, Eqs. `\eqref{SJ3}`,
  `\eqref{y3}`, `\eqref{S3}`, `\eqref{SJ4}`, `\eqref{y4}`, `\eqref{S4}`, `\eqref{SJ5}`,
  `\eqref{y5}`, `\eqref{S5}`) and Table 1 (`\label{SMOFLO}`, Rows 4–6).

## Formalization Notes

In Eqs. `\eqref{SJ3}`, `\eqref{y3}`, `\eqref{S3}`, `\eqref{SJ4}`, `\eqref{y4}` and Table 1 Rows
4–5, the squared Frobenius norm equals the sum of squared (or reciprocal squared) singular values
rather than unsquared singular values, and `(T^\alpha_S)^\dagger` replaces `(T^\alpha_S)^{-1}` for
`|S| > |F|`. In `\eqref{SJ5}` (`MaxVol`), the factor `F^{\alpha}_{S F}` is transposed as
`F^{\alpha}_{F S}`, and `\det(T^\alpha_S) = 0` for `|S| > |F|`. See
`README.md#formalization-notes`.
-/

public section
noncomputable section

open Complex Matrix
open scoped ComplexOrder InnerProductSpace

namespace Papers.arxiv_2605_26180

/-! ### 1. Frobenius Matrix Norm Calculus and Isometric Singular-Value Invariance -/

section FrobeniusNorm

open scoped Matrix.Norms.Frobenius

/-- Frobenius norm `‖M‖_F` of a rectangular complex matrix via `frobeniusNormedAddCommGroup`. -/
def frobNorm {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) : ℝ :=
  (@Norm.norm (Matrix m n ℂ) Matrix.frobeniusNormedAddCommGroup.toNorm) M

/-- Definitional expansion of `frobNorm`. -/
theorem frobNorm_def {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
    frobNorm M = (@Norm.norm (Matrix m n ℂ) Matrix.frobeniusNormedAddCommGroup.toNorm) M := by
  rw [frobNorm]

/-- The Frobenius norm of any complex matrix is nonnegative. -/
theorem frobNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
    0 ≤ frobNorm M := by exact norm_nonneg M

/-- The Frobenius norm is invariant under conjugate transposition. -/
@[simp] theorem frobNorm_conjTranspose {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
    frobNorm Mᴴ = frobNorm M := by exact Matrix.frobenius_norm_conjTranspose M

/-- Submultiplicativity of the Frobenius norm under matrix multiplication. -/
theorem frobNorm_mul_le {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℂ) (B : Matrix m n ℂ) : frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  exact Matrix.frobenius_norm_mul A B

/-- The squared Frobenius norm equals the sum of squared entry norms. -/
theorem frobNorm_sq_eq_sum_norm_sq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
    frobNorm M ^ 2 = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  change ‖M‖ ^ 2 = _; rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Complex.normSq_eq_norm_sq (M i j)

/-- The squared Frobenius norm equals the real part of `(M * Mᴴ).trace`. -/
theorem frobNorm_sq_eq_re_trace {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
    frobNorm M ^ 2 = RCLike.re (M * Mᴴ).trace := by
  rw [frobNorm_sq_eq_sum_norm_sq, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.re_eq_complex_re, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

private lemma frobNorm_sq_eq_re_trace_conjTranspose_mul {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) : frobNorm M ^ 2 = RCLike.re (Mᴴ * M).trace := by
  rw [← frobNorm_conjTranspose, frobNorm_sq_eq_re_trace, conjTranspose_conjTranspose]

private lemma frobNorm_eq_unitarilyInvariant_frobenius {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℂ) :
    frobNorm M = TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ
      (EuclideanSpace ℂ n) (EuclideanSpace ℂ m) M.toEuclideanLin := by
  classical
  have hmat : LinearMap.toMatrix (EuclideanSpace.basisFun n ℂ).toBasis
      (EuclideanSpace.basisFun m ℂ).toBasis M.toEuclideanLin = M := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  simpa only [frobNorm, hmat] using LinearMap.frobenius_norm_toMatrix M.toEuclideanLin
    (EuclideanSpace.basisFun n ℂ) (EuclideanSpace.basisFun m ℂ)

/-- The squared Frobenius norm equals the sum of squared singular values of `M.toEuclideanLin`. -/
theorem frobNorm_sq_eq_sum_sq_singularValues {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℂ) :
    frobNorm M ^ 2 = ∑ i : Fin (Fintype.card n), (M.toEuclideanLin.singularValues i) ^ 2 := by
  rw [frobNorm_eq_unitarilyInvariant_frobenius,
    LinearMap.sq_frobenius_apply_eq_sum_sq_singularValues]
  exact Finset.sum_equiv (finCongr (finrank_euclideanSpace (𝕜 := ℂ) (ι := n))) (by simp)
    (fun _ _ ↦ rfl)

private lemma frobNorm_eq_of_singularValues_eq {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [Fintype n₁]
    [Fintype m₂] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    {A : Matrix m₁ n₁ ℂ} {B : Matrix m₂ n₂ ℂ}
    (h : A.toEuclideanLin.singularValues = B.toEuclideanLin.singularValues) :
    frobNorm A = frobNorm B := by
  have hsq : frobNorm A ^ 2 = frobNorm B ^ 2 := by
    rw [frobNorm_eq_unitarilyInvariant_frobenius, frobNorm_eq_unitarilyInvariant_frobenius,
      LinearMap.sq_frobenius_apply_eq_sum_sq_singularValues,
      LinearMap.sq_frobenius_apply_eq_sum_sq_singularValues,
      LinearMap.sum_fin_singularValues A.toEuclideanLin (fun s ↦ s ^ 2) (by norm_num),
      LinearMap.sum_fin_singularValues B.toEuclideanLin (fun s ↦ s ^ 2) (by norm_num), h]
  nlinarith [frobNorm_nonneg A, frobNorm_nonneg B]

private lemma frobNorm_unitary_conjTranspose_mul {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (U : unitaryGroup m ℂ) (M : Matrix m n ℂ) :
    frobNorm ((U : Matrix m m ℂ)ᴴ * M) = frobNorm M := by
  have hUUh : (U : Matrix m m ℂ) * (U : Matrix m m ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  have hsq : frobNorm ((U : Matrix m m ℂ)ᴴ * M) ^ 2 = frobNorm M ^ 2 := by
    rw [frobNorm_sq_eq_re_trace_conjTranspose_mul, frobNorm_sq_eq_re_trace_conjTranspose_mul,
      conjTranspose_mul, conjTranspose_conjTranspose]
    have hassoc : Mᴴ * (U : Matrix m m ℂ) * ((U : Matrix m m ℂ)ᴴ * M) =
        Mᴴ * ((U : Matrix m m ℂ) * (U : Matrix m m ℂ)ᴴ) * M := by simp only [Matrix.mul_assoc]
    rw [hassoc, hUUh, Matrix.mul_one]
  nlinarith [frobNorm_nonneg ((U : Matrix m m ℂ)ᴴ * M), frobNorm_nonneg M]

private lemma adjoint_toEuclideanLin {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) :
    LinearMap.adjoint A.toEuclideanLin = Aᴴ.toEuclideanLin := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_conjTranspose]

private lemma singularValues_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) :
    Aᴴ.toEuclideanLin.singularValues = A.toEuclideanLin.singularValues := by
  rw [← adjoint_toEuclideanLin, LinearMap.singularValues_adjoint]

private lemma linearIsometry_of_conjTranspose_mul_self {m p : Type*} [Fintype m] [Fintype p]
    [DecidableEq p] {L : Matrix m p ℂ} (hL : Lᴴ * L = 1) :
    ∃ W : EuclideanSpace ℂ p →ₗᵢ[ℂ] EuclideanSpace ℂ m, W.toLinearMap = L.toEuclideanLin := by
  classical
  refine ⟨{ L.toEuclideanLin with norm_map' := fun x ↦ ?_ }, rfl⟩
  have hinner : ⟪L.toEuclideanLin x, L.toEuclideanLin x⟫_ℂ = ⟪x, x⟫_ℂ := by
    calc ⟪L.toEuclideanLin x, L.toEuclideanLin x⟫_ℂ
        = ⟪L.toEuclideanLin x, (1 : Matrix m m ℂ).toEuclideanLin (L.toEuclideanLin x)⟫_ℂ := by
          rw [Matrix.toLpLin_one]; rfl
      _ = ⟪x, (Lᴴ * (1 : Matrix m m ℂ) * L).toEuclideanLin x⟫_ℂ :=
          Matrix.inner_toEuclideanLin_toEuclideanLin L (1 : Matrix m m ℂ) x
      _ = ⟪x, x⟫_ℂ := by rw [Matrix.mul_one, hL, Matrix.toLpLin_one]; rfl
  have hsq : ‖L.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    simpa only [inner_self_eq_norm_sq] using congrArg RCLike.re hinner
  nlinarith [norm_nonneg (L.toEuclideanLin x), norm_nonneg x]

private lemma singularValues_isometry_mul_mul_conjTranspose {m n p q : Type*} [Fintype m]
    [Fintype n] [Fintype p] [Fintype q] [DecidableEq n] [DecidableEq p] [DecidableEq q]
    {L : Matrix m p ℂ} {M : Matrix p q ℂ} {R₀ : Matrix n q ℂ}
    (hL : Lᴴ * L = 1) (hR : R₀ᴴ * R₀ = 1) :
    (L * M * R₀ᴴ).toEuclideanLin.singularValues = M.toEuclideanLin.singularValues := by
  obtain ⟨WL, hWL⟩ := linearIsometry_of_conjTranspose_mul_self hL
  obtain ⟨WR, hWR⟩ := linearIsometry_of_conjTranspose_mul_self hR
  have hcomp : (L * M * R₀ᴴ).toEuclideanLin =
      WL.toLinearMap ∘ₗ (M.toEuclideanLin ∘ₗ LinearMap.adjoint WR.toLinearMap) := by
    rw [hWL, hWR, adjoint_toEuclideanLin, ← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same,
      Matrix.mul_assoc]
  rw [hcomp, LinearMap.singularValues_linearIsometry_comp,
    LinearMap.singularValues_comp_adjoint_linearIsometry]

private lemma pinv_isometry_mul_mul_conjTranspose {m n p q : Type*} [Fintype m] [Fintype n]
    [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    {L : Matrix m p ℂ} {M : Matrix p q ℂ} {R₀ : Matrix n q ℂ}
    (hL : Lᴴ * L = 1) (hR : R₀ᴴ * R₀ = 1) : (L * M * R₀ᴴ).pinv = R₀ * M.pinv * Lᴴ := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have hAG : (L * M * R₀ᴴ) * (R₀ * M.pinv * Lᴴ) = L * (M * M.pinv) * Lᴴ := by
    calc (L * M * R₀ᴴ) * (R₀ * M.pinv * Lᴴ) = L * M * (R₀ᴴ * R₀) * M.pinv * Lᴴ := by
          simp only [Matrix.mul_assoc]
      _ = L * (M * M.pinv) * Lᴴ := by rw [hR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hGA : (R₀ * M.pinv * Lᴴ) * (L * M * R₀ᴴ) = R₀ * (M.pinv * M) * R₀ᴴ := by
    calc (R₀ * M.pinv * Lᴴ) * (L * M * R₀ᴴ) = R₀ * M.pinv * (Lᴴ * L) * M * R₀ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = R₀ * (M.pinv * M) * R₀ᴴ := by rw [hL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, hAG ▸ Matrix.isHermitian_mul_mul_conjTranspose L (Matrix.isHermitian_mul_pinv M),
    hGA ▸ Matrix.isHermitian_mul_mul_conjTranspose R₀ (Matrix.isHermitian_pinv_mul M)⟩
  · calc (L * M * R₀ᴴ) * (R₀ * M.pinv * Lᴴ) * (L * M * R₀ᴴ)
        = L * (M * M.pinv) * (Lᴴ * L) * M * R₀ᴴ := by rw [hAG]; simp only [Matrix.mul_assoc]
      _ = L * (M * M.pinv * M) * R₀ᴴ := by rw [hL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = L * M * R₀ᴴ := by rw [Matrix.mul_pinv_mul_self]
  · calc (R₀ * M.pinv * Lᴴ) * (L * M * R₀ᴴ) * (R₀ * M.pinv * Lᴴ)
        = R₀ * (M.pinv * M) * (R₀ᴴ * R₀) * M.pinv * Lᴴ := by rw [hGA]; simp only [Matrix.mul_assoc]
      _ = R₀ * (M.pinv * M * M.pinv) * Lᴴ := by
          rw [hR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = R₀ * M.pinv * Lᴴ := by rw [Matrix.pinv_mul_self_mul_pinv]

private lemma pinv_self_mul_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : (A * Aᴴ).pinv = (A.pinv)ᴴ * A.pinv := by
  have h1 : (A * Aᴴ).pinv * A = (A.pinv)ᴴ := by
    simpa only [conjTranspose_conjTranspose, Matrix.pinv_conjTranspose] using
      Matrix.pinv_conjTranspose_mul_self_mul_conjTranspose Aᴴ
  have hH : (A * Aᴴ).pinvᴴ = (A * Aᴴ).pinv := by
    rw [← Matrix.pinv_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  calc (A * Aᴴ).pinv = (A * Aᴴ).pinv * (A * Aᴴ) * (A * Aᴴ).pinv :=
        (Matrix.pinv_mul_self_mul_pinv (A * Aᴴ)).symm
    _ = ((A * Aᴴ).pinv * A) * ((A * Aᴴ).pinv * A)ᴴ := by
        simp only [conjTranspose_mul, hH, Matrix.mul_assoc]
    _ = (A.pinv)ᴴ * A.pinv := by rw [h1, conjTranspose_conjTranspose]

end FrobeniusNorm

section Criteria

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 2. Localized Basis Reconstruction Identity and Frobenius Error Bound -/

private lemma spectralBasis_isometry (Fα : unitaryGroup V ℂ) (F : Finset V) :
    ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F)ᴴ * ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F) = 1 := by
  have hFFh : (Fα : Matrix V V ℂ) * (Fα : Matrix V V ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp Fα.2
  calc ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F)ᴴ * ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F)
      = (inclMatrix F)ᴴ * ((Fα : Matrix V V ℂ) * (Fα : Matrix V V ℂ)ᴴ) * inclMatrix F := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = 1 := by rw [hFFh, Matrix.mul_one, inclMatrix_conjTranspose_mul_self]

private lemma spectralLimiting_eq_basis_mul_conjTranspose (Fα : unitaryGroup V ℂ) (F : Finset V) :
    spectralLimiting Fα F =
      ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F) * ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F)ᴴ := by
  rw [spectralLimiting_def, vertexLimiting_eq_inclMatrix_mul_conjTranspose, conjTranspose_mul,
    conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]

private lemma vertexLimiting_mul_unitary_mul_vertexLimiting_factor (Fα : unitaryGroup V ℂ)
    (S F : Finset V) : vertexLimiting F * (Fα : Matrix V V ℂ) * vertexLimiting S =
      inclMatrix F * (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F)ᴴ * (inclMatrix S)ᴴ := by
  rw [vertexLimiting_eq_inclMatrix_mul_conjTranspose F,
    vertexLimiting_eq_inclMatrix_mul_conjTranspose S, submatrixSlice_conjTranspose,
    conjTranspose_conjTranspose, ← inclMatrix_conjTranspose_mul_mul_inclMatrix]
  simp only [Matrix.mul_assoc]

private lemma spectralLimiting_mul_inclMatrix_factor (Fα : unitaryGroup V ℂ) (S F : Finset V) :
    spectralLimiting Fα F * inclMatrix S = ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F) *
      (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F)ᴴ * (1 : Matrix S S ℂ)ᴴ := by
  let U : Matrix V F ℂ := (Fα : Matrix V V ℂ)ᴴ * inclMatrix F
  have hSU : (inclMatrix S)ᴴ * U = submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F := by
    simp only [U, ← Matrix.mul_assoc, inclMatrix_conjTranspose_mul_mul_inclMatrix]
  have hUS : Uᴴ * inclMatrix S = (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F)ᴴ := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose hSU
  rw [conjTranspose_one, Matrix.mul_one, spectralLimiting_eq_basis_mul_conjTranspose,
    Matrix.mul_assoc, hUS]

/-- Unconditional localized-basis identity `(D_S * B_F^α)† = (B_F^α * D_S * B_F^α)† * D_S`. -/
theorem mpReconMatrix_eq_sandwich_pinv_mul_vertexLimiting (Fα : unitaryGroup V ℂ)
    (S F : Finset V) : (vertexLimiting S * spectralLimiting Fα F).pinv =
      (spectralLimiting Fα F * vertexLimiting S * spectralLimiting Fα F).pinv *
        vertexLimiting S := by
  let U : Matrix V F ℂ := (Fα : Matrix V V ℂ)ᴴ * inclMatrix F
  let A : Matrix S F ℂ := submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F
  have hUU : Uᴴ * U = 1 := spectralBasis_isometry Fα F
  have hSU : (inclMatrix S)ᴴ * U = A := by
    simp only [U, A, ← Matrix.mul_assoc, inclMatrix_conjTranspose_mul_mul_inclMatrix]
  have hUS : Uᴴ * inclMatrix S = Aᴴ := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose hSU
  have hsand : spectralLimiting Fα F * vertexLimiting S * spectralLimiting Fα F =
      U * (Aᴴ * A) * Uᴴ := by
    rw [spectralLimiting_eq_basis_mul_conjTranspose, vertexLimiting_eq_inclMatrix_mul_conjTranspose]
    calc (U * Uᴴ) * (inclMatrix S * (inclMatrix S)ᴴ) * (U * Uᴴ)
        = U * ((Uᴴ * inclMatrix S) * ((inclMatrix S)ᴴ * U)) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Aᴴ * A) * Uᴴ := by rw [hUS, hSU]
  rw [← mpReconMatrix_def, mpReconMatrix_eq_mul_inclMatrix_submatrixSlice_pinv, hsand,
    pinv_isometry_mul_mul_conjTranspose hUU hUU, vertexLimiting_eq_inclMatrix_mul_conjTranspose]
  calc U * A.pinv * (inclMatrix S)ᴴ = U * ((Aᴴ * A).pinv * Aᴴ) * (inclMatrix S)ᴴ := by
        rw [Matrix.pinv_conjTranspose_mul_self_mul_conjTranspose]
    _ = U * (Aᴴ * A).pinv * Uᴴ * (inclMatrix S * (inclMatrix S)ᴴ) := by
        rw [← hUS]; simp only [Matrix.mul_assoc]

/-- Localized-basis expression for `mpReconMatrix Fα S F`. -/
theorem mpReconMatrix_eq_spectralLimiting_sandwich_pinv (Fα : unitaryGroup V ℂ) (S F : Finset V) :
    mpReconMatrix Fα S F = (spectralLimiting Fα F * vertexLimiting S *
      spectralLimiting Fα F).pinv * vertexLimiting S := by
  rw [mpReconMatrix_def, mpReconMatrix_eq_sandwich_pinv_mul_vertexLimiting]

/-- Unitary factorization of the localized-basis operator via `((Σ_F * F^α * D_S)†)ᴴ`. -/
theorem sandwich_pinv_mul_vertexLimiting_eq_unitary_mul (Fα : unitaryGroup V ℂ) (S F : Finset V) :
    (spectralLimiting Fα F * vertexLimiting S * spectralLimiting Fα F).pinv * vertexLimiting S =
      (Fα : Matrix V V ℂ)ᴴ *
        ((vertexLimiting F * (Fα : Matrix V V ℂ) * vertexLimiting S).pinv)ᴴ *
        vertexLimiting S := by
  let A : Matrix S F ℂ := submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F
  have hMpinv : (vertexLimiting F * (Fα : Matrix V V ℂ) * vertexLimiting S).pinv =
      inclMatrix S * (A.pinv)ᴴ * (inclMatrix F)ᴴ := by
    rw [vertexLimiting_mul_unitary_mul_vertexLimiting_factor,
      pinv_isometry_mul_mul_conjTranspose (inclMatrix_conjTranspose_mul_self F)
        (inclMatrix_conjTranspose_mul_self S), Matrix.pinv_conjTranspose]
  have hS : (inclMatrix S)ᴴ * (inclMatrix S * (inclMatrix S)ᴴ) = (inclMatrix S)ᴴ := by
    rw [← Matrix.mul_assoc, inclMatrix_conjTranspose_mul_self, Matrix.one_mul]
  rw [← mpReconMatrix_eq_sandwich_pinv_mul_vertexLimiting, ← mpReconMatrix_def,
    mpReconMatrix_eq_mul_inclMatrix_submatrixSlice_pinv, hMpinv,
    vertexLimiting_eq_inclMatrix_mul_conjTranspose]
  simp only [A, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, hS]

/-- Frobenius norm upper bound on the localized-basis reconstruction error for any matrix `Ξ`. -/
theorem frobNorm_localizedBasis_error_le {k : Type*} [Fintype k] (Fα : unitaryGroup V ℂ)
    (S F : Finset V) (Ξ : Matrix V k ℂ) :
    frobNorm ((spectralLimiting Fα F * vertexLimiting S * spectralLimiting Fα F).pinv *
        vertexLimiting S * Ξ) ≤
      frobNorm ((vertexLimiting F * (Fα : Matrix V V ℂ) * vertexLimiting S).pinv) *
        frobNorm (vertexLimiting S * Ξ) := by
  rw [sandwich_pinv_mul_vertexLimiting_eq_unitary_mul]
  let P := (vertexLimiting F * (Fα : Matrix V V ℂ) * vertexLimiting S).pinv
  have hassoc : (Fα : Matrix V V ℂ)ᴴ * Pᴴ * vertexLimiting S * Ξ =
      (Fα : Matrix V V ℂ)ᴴ * (Pᴴ * (vertexLimiting S * Ξ)) := by simp only [Matrix.mul_assoc]
  rw [hassoc, frobNorm_unitary_conjTranspose_mul]
  exact (frobNorm_mul_le Pᴴ (vertexLimiting S * Ξ)).trans_eq (by rw [frobNorm_conjTranspose])

/-! ### 3. Criterion 4 — MinPinv: Squared-Singular-Value & Localized A-Optimal Equivalence -/

/-- Gram factorization `F^{-α}_{S F} * F^α_{F S} = (B_F^α)_S` on `S`. -/
theorem submatrixSlice_conjTranspose_mul_submatrixSlice_eq (Fα : unitaryGroup V ℂ)
    (S F : Finset V) : submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F *
      submatrixSlice (Fα : Matrix V V ℂ) F S = submatrixSlice (spectralLimiting Fα F) S S := by
  rw [← inclMatrix_conjTranspose_mul_mul_inclMatrix (spectralLimiting Fα F) S S,
    spectralLimiting_eq_basis_mul_conjTranspose]
  have h1 : (inclMatrix S)ᴴ * ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F) =
      submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F := by
    rw [← Matrix.mul_assoc, inclMatrix_conjTranspose_mul_mul_inclMatrix]
  have h2 : ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F)ᴴ * inclMatrix S =
      submatrixSlice (Fα : Matrix V V ℂ) F S := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, submatrixSlice_conjTranspose]
      using congrArg Matrix.conjTranspose h1
  calc submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F * submatrixSlice (Fα : Matrix V V ℂ) F S
      = ((inclMatrix S)ᴴ * ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F)) *
          (((Fα : Matrix V V ℂ)ᴴ * inclMatrix F)ᴴ * inclMatrix S) := by rw [h1, h2]
    _ = (inclMatrix S)ᴴ * (((Fα : Matrix V V ℂ)ᴴ * inclMatrix F) *
          ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F)ᴴ) * inclMatrix S := by simp only [Matrix.mul_assoc]

private lemma submatrixSlice_spectralLimiting_eq_mul_conjTranspose (Fα : unitaryGroup V ℂ)
    (S F : Finset V) : submatrixSlice (spectralLimiting Fα F) S S =
      submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F * (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F)ᴴ := by
  rw [← submatrixSlice_conjTranspose_mul_submatrixSlice_eq, submatrixSlice_conjTranspose,
    conjTranspose_conjTranspose]

/-- The singular values of `Σ_F * F^α * D_S` coincide with those of `F^{-α}_{S F}`. -/
theorem singularValues_vertexLimiting_mul_mul_vertexLimiting (Fα : unitaryGroup V ℂ)
    (S F : Finset V) :
    (vertexLimiting F * (Fα : Matrix V V ℂ) * vertexLimiting S).toEuclideanLin.singularValues =
      (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F).toEuclideanLin.singularValues := by
  rw [vertexLimiting_mul_unitary_mul_vertexLimiting_factor,
    singularValues_isometry_mul_mul_conjTranspose (inclMatrix_conjTranspose_mul_self F)
      (inclMatrix_conjTranspose_mul_self S), singularValues_conjTranspose]

private lemma singularValues_spectralLimiting_mul_inclMatrix (Fα : unitaryGroup V ℂ)
    (S F : Finset V) :
    (spectralLimiting Fα F * inclMatrix S).toEuclideanLin.singularValues =
      (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F).toEuclideanLin.singularValues := by
  rw [spectralLimiting_mul_inclMatrix_factor,
    singularValues_isometry_mul_mul_conjTranspose (spectralBasis_isometry Fα F)
      (by rw [conjTranspose_one, Matrix.mul_one]), singularValues_conjTranspose]

/-- All singular values of `Σ_F * F^α * D_S` at indices `i ≥ F.card` vanish. -/
theorem singularValues_vertexLimiting_mul_eq_zero_of_le (Fα : unitaryGroup V ℂ) (S F : Finset V)
    {i : ℕ} (hi : F.card ≤ i) : (vertexLimiting F * (Fα : Matrix V V ℂ) *
      vertexLimiting S).toEuclideanLin.singularValues i = 0 := by
  rw [singularValues_vertexLimiting_mul_mul_vertexLimiting]
  exact LinearMap.singularValues_of_finrank_le _ (by rwa [finrank_euclideanSpace, Fintype.card_coe])

/-- Under `PermitsPerfectRecovery Fα S F`, the first `F.card` singular values are positive. -/
theorem singularValues_vertexLimiting_mul_pos {Fα : unitaryGroup V ℂ} {S F : Finset V}
    (hrec : PermitsPerfectRecovery Fα S F) {i : ℕ} (hi : i < F.card) :
    0 < (vertexLimiting F * (Fα : Matrix V V ℂ) *
      vertexLimiting S).toEuclideanLin.singularValues i := by
  rw [singularValues_vertexLimiting_mul_mul_vertexLimiting]
  have hinj := (permitsPerfectRecovery_iff_injective_submatrixSlice_toEuclideanLin Fα S F).mp hrec
  rw [LinearMap.injective_iff_forall_lt_finrank_singularValues_pos, finrank_euclideanSpace,
    Fintype.card_coe] at hinj; exact hinj i hi

/-- `PermitsPerfectRecovery Fα S F` holds iff the first `F.card` singular values are positive. -/
theorem permitsPerfectRecovery_iff_forall_singularValues_pos (Fα : unitaryGroup V ℂ)
    (S F : Finset V) : PermitsPerfectRecovery Fα S F ↔ ∀ i < F.card,
      0 < (vertexLimiting F * (Fα : Matrix V V ℂ) *
        vertexLimiting S).toEuclideanLin.singularValues i := by
  rw [permitsPerfectRecovery_iff_injective_submatrixSlice_toEuclideanLin,
    LinearMap.injective_iff_forall_lt_finrank_singularValues_pos, finrank_euclideanSpace,
    Fintype.card_coe, singularValues_vertexLimiting_mul_mul_vertexLimiting]

private lemma frobNorm_pinv_vertexLimiting_mul_eq_submatrixSlice (Fα : unitaryGroup V ℂ)
    (S F : Finset V) : frobNorm (vertexLimiting F * (Fα : Matrix V V ℂ) * vertexLimiting S).pinv =
      frobNorm (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F).pinv := by
  refine frobNorm_eq_of_singularValues_eq ?_
  rw [vertexLimiting_mul_unitary_mul_vertexLimiting_factor,
    pinv_isometry_mul_mul_conjTranspose (inclMatrix_conjTranspose_mul_self F)
      (inclMatrix_conjTranspose_mul_self S), Matrix.pinv_conjTranspose,
    singularValues_isometry_mul_mul_conjTranspose (inclMatrix_conjTranspose_mul_self S)
      (inclMatrix_conjTranspose_mul_self F), singularValues_conjTranspose]

/-- Frobenius norm coincidence between `(Σ_F * F^α * D_S)†` and `(B_F^α * inclMatrix S)†`. -/
theorem frobNorm_pinv_vertexLimiting_mul_eq_frobNorm_pinv_spectralLimiting_mul
    (Fα : unitaryGroup V ℂ) (S F : Finset V) :
    frobNorm (vertexLimiting F * (Fα : Matrix V V ℂ) * vertexLimiting S).pinv =
      frobNorm (spectralLimiting Fα F * inclMatrix S).pinv := by
  rw [frobNorm_pinv_vertexLimiting_mul_eq_submatrixSlice]; symm
  refine frobNorm_eq_of_singularValues_eq ?_
  rw [spectralLimiting_mul_inclMatrix_factor,
    pinv_isometry_mul_mul_conjTranspose (spectralBasis_isometry Fα F)
      (by rw [conjTranspose_one, Matrix.mul_one]), Matrix.pinv_conjTranspose,
    singularValues_isometry_mul_mul_conjTranspose (by rw [conjTranspose_one, Matrix.mul_one])
      (spectralBasis_isometry Fα F), singularValues_conjTranspose]

/-- Squared Frobenius norm of `(Σ_F * F^α * D_S)†` as the trace of `((B_F^α)_S)†`. -/
theorem frobNorm_sq_pinv_vertexLimiting_mul_eq_re_trace_pinv (Fα : unitaryGroup V ℂ)
    (S F : Finset V) :
    frobNorm (vertexLimiting F * (Fα : Matrix V V ℂ) * vertexLimiting S).pinv ^ 2 =
      RCLike.re ((submatrixSlice (spectralLimiting Fα F) S S).pinv).trace := by
  rw [frobNorm_pinv_vertexLimiting_mul_eq_submatrixSlice,
    submatrixSlice_spectralLimiting_eq_mul_conjTranspose, pinv_self_mul_conjTranspose,
    frobNorm_sq_eq_re_trace_conjTranspose_mul]

/-- Squared Frobenius norm of `(Σ_F * F^α * D_S)†` as reciprocal squared singular values. -/
theorem frobNorm_sq_pinv_vertexLimiting_mul_eq_sum_inv_sq {Fα : unitaryGroup V ℂ} {S F : Finset V}
    (hrec : PermitsPerfectRecovery Fα S F) :
    frobNorm (vertexLimiting F * (Fα : Matrix V V ℂ) * vertexLimiting S).pinv ^ 2 =
      ∑ i : Fin F.card, ((vertexLimiting F * (Fα : Matrix V V ℂ) *
        vertexLimiting S).toEuclideanLin.singularValues i)⁻¹ ^ 2 := by
  let A : Matrix S F ℂ := submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F
  let T := A.toEuclideanLin; let e := T.rightSingularBasis
  have hinj := (permitsPerfectRecovery_iff_injective_submatrixSlice Fα S F).mp hrec
  have hpos := (LinearMap.injective_iff_forall_lt_finrank_singularValues_pos (T := T)).mp
    ((permitsPerfectRecovery_iff_injective_submatrixSlice_toEuclideanLin Fα S F).mp hrec)
  have hdet : IsUnit (Aᴴ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp
    ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mpr hinj)
  have hpinvH : (A.pinv)ᴴ = A * (Aᴴ * A)⁻¹ := by
    rw [Matrix.pinv_eq_of_mulVec_injective hinj, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.conjTranspose_nonsing_inv, (Matrix.isHermitian_conjTranspose_mul_self A).eq]
  rw [frobNorm_pinv_vertexLimiting_mul_eq_submatrixSlice, ← frobNorm_conjTranspose A.pinv,
    frobNorm_eq_unitarilyInvariant_frobenius,
    TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply e,
    singularValues_vertexLimiting_mul_mul_vertexLimiting]
  refine Finset.sum_equiv
      (finCongr (by rw [finrank_euclideanSpace, Fintype.card_coe])) (by simp) fun i _ ↦ ?_
  have hσ_pos : 0 < T.singularValues i := hpos i.1 i.2
  have hσ2_ne : ((T.singularValues i ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 hσ_pos.ne'
  have heig : (Aᴴ * A).toEuclideanLin (e i) = ((T.singularValues i ^ 2 : ℝ) : ℂ) • e i := by
    rw [Matrix.toLpLin_mul_same, ← adjoint_toEuclideanLin]
    exact T.adjoint_comp_self_rightSingularBasis i
  have hinv_ei : ((Aᴴ * A)⁻¹).toEuclideanLin (e i) =
      ((T.singularValues i ^ 2 : ℝ) : ℂ)⁻¹ • e i := by
    have hmul : ((Aᴴ * A)⁻¹).toEuclideanLin ((Aᴴ * A).toEuclideanLin (e i)) = e i := by
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, (Aᴴ * A).nonsing_inv_mul hdet,
        Matrix.toLpLin_one, LinearMap.id_apply]
    rw [heig, map_smul] at hmul
    have h1 := congrArg (fun v ↦ ((T.singularValues i ^ 2 : ℝ) : ℂ)⁻¹ • v) hmul
    rwa [inv_smul_smul₀ hσ2_ne] at h1
  have happly : (A.pinv)ᴴ.toEuclideanLin (e i) =
      ((T.singularValues i ^ 2 : ℝ) : ℂ)⁻¹ • T (e i) := by
    rw [hpinvH, Matrix.toLpLin_mul_same, LinearMap.comp_apply, hinv_ei, map_smul]
  have hnorm : ‖(A.pinv)ᴴ.toEuclideanLin (e i)‖ = (T.singularValues i)⁻¹ := by
    rw [happly, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      LinearMap.norm_apply_rightSingularBasis]; field_simp [hσ_pos.ne']
  rw [hnorm]; rfl

/-- Under `PermitsPerfectRecovery Fα S F` and `S.card = F.card`, `(B_F^α)_S` is invertible. -/
theorem isUnit_submatrixSlice_spectralLimiting {Fα : unitaryGroup V ℂ} {S F : Finset V}
    (hcard : S.card = F.card) (hrec : PermitsPerfectRecovery Fα S F) :
    IsUnit (submatrixSlice (spectralLimiting Fα F) S S) := by
  let A : Matrix S F ℂ := submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F
  have hinj := (permitsPerfectRecovery_iff_injective_submatrixSlice Fα S F).mp hrec
  have hrank : A.rank = Fintype.card S := by
    rw [(Matrix.rank_eq_card_iff_mulVec_injective A).mpr hinj, Fintype.card_coe,
      Fintype.card_coe, hcard]
  rw [submatrixSlice_spectralLimiting_eq_mul_conjTranspose]
  exact (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card A).mpr hrank

/-- Minimal-cardinality MinPinv identity with nonsingular inverse `((B_F^α)_S)⁻¹`. -/
theorem frobNorm_sq_pinv_vertexLimiting_mul_eq_re_trace_inv {Fα : unitaryGroup V ℂ}
    {S F : Finset V} (hcard : S.card = F.card) (hrec : PermitsPerfectRecovery Fα S F) :
    frobNorm (vertexLimiting F * (Fα : Matrix V V ℂ) * vertexLimiting S).pinv ^ 2 =
      RCLike.re ((submatrixSlice (spectralLimiting Fα F) S S)⁻¹).trace := by
  rw [frobNorm_sq_pinv_vertexLimiting_mul_eq_re_trace_pinv,
    (isUnit_submatrixSlice_spectralLimiting hcard hrec).pinv_eq_inv]

/-- Complete MinPinv identity chain linking `frobNorm M.pinv ^ 2` to reciprocal squared singular
values, `(spectralLimiting Fα F * inclMatrix S).pinv`, and localized trace. -/
theorem minPinv_frobNorm_sq_chain {Fα : unitaryGroup V ℂ} {S F : Finset V}
    (hrec : PermitsPerfectRecovery Fα S F) :
    let M := vertexLimiting F * (Fα : Matrix V V ℂ) * vertexLimiting S
    frobNorm M.pinv ^ 2 = ∑ i : Fin F.card, (M.toEuclideanLin.singularValues i)⁻¹ ^ 2 ∧
      frobNorm M.pinv ^ 2 = frobNorm (spectralLimiting Fα F * inclMatrix S).pinv ^ 2 ∧
      frobNorm M.pinv ^ 2 = RCLike.re ((submatrixSlice (spectralLimiting Fα F) S S).pinv).trace ∧
      (S.card = F.card → frobNorm M.pinv ^ 2 =
        RCLike.re ((submatrixSlice (spectralLimiting Fα F) S S)⁻¹).trace) := by
  exact ⟨frobNorm_sq_pinv_vertexLimiting_mul_eq_sum_inv_sq hrec,
    by rw [frobNorm_pinv_vertexLimiting_mul_eq_frobNorm_pinv_spectralLimiting_mul],
    frobNorm_sq_pinv_vertexLimiting_mul_eq_re_trace_pinv Fα S F,
    fun hcard ↦ frobNorm_sq_pinv_vertexLimiting_mul_eq_re_trace_inv hcard hrec⟩

/-- Order equivalence between MinPinv and the localized A-optimal pseudoinverse trace objective. -/
theorem minPinv_le_iff_trace_pinv_le (Fα : unitaryGroup V ℂ) (S₁ S₂ F : Finset V) :
    frobNorm (vertexLimiting F * (Fα : Matrix V V ℂ) * vertexLimiting S₁).pinv ≤
        frobNorm (vertexLimiting F * (Fα : Matrix V V ℂ) * vertexLimiting S₂).pinv ↔
      RCLike.re ((submatrixSlice (spectralLimiting Fα F) S₁ S₁).pinv).trace ≤
        RCLike.re ((submatrixSlice (spectralLimiting Fα F) S₂ S₂).pinv).trace := by
  rw [← sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _),
    frobNorm_sq_pinv_vertexLimiting_mul_eq_re_trace_pinv,
    frobNorm_sq_pinv_vertexLimiting_mul_eq_re_trace_pinv]

/-- Equivalence of MinPinv comparison with reciprocal squared singular-value sums. -/
theorem minPinv_le_iff_sum_inv_sq_le {Fα : unitaryGroup V ℂ} {S₁ S₂ F : Finset V}
    (hrec₁ : PermitsPerfectRecovery Fα S₁ F) (hrec₂ : PermitsPerfectRecovery Fα S₂ F) :
    frobNorm (vertexLimiting F * (Fα : Matrix V V ℂ) * vertexLimiting S₁).pinv ≤
        frobNorm (vertexLimiting F * (Fα : Matrix V V ℂ) * vertexLimiting S₂).pinv ↔
      ∑ i : Fin F.card, ((vertexLimiting F * (Fα : Matrix V V ℂ) *
          vertexLimiting S₁).toEuclideanLin.singularValues i)⁻¹ ^ 2 ≤
        ∑ i : Fin F.card, ((vertexLimiting F * (Fα : Matrix V V ℂ) *
          vertexLimiting S₂).toEuclideanLin.singularValues i)⁻¹ ^ 2 := by
  rw [← sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _),
    frobNorm_sq_pinv_vertexLimiting_mul_eq_sum_inv_sq hrec₁,
    frobNorm_sq_pinv_vertexLimiting_mul_eq_sum_inv_sq hrec₂]

/-- Minimal-cardinality equivalence of MinPinv with A-optimal inverse trace comparison. -/
theorem minPinv_le_iff_trace_inv_le {Fα : unitaryGroup V ℂ} {S₁ S₂ F : Finset V}
    (hcard₁ : S₁.card = F.card) (hcard₂ : S₂.card = F.card)
    (hrec₁ : PermitsPerfectRecovery Fα S₁ F) (hrec₂ : PermitsPerfectRecovery Fα S₂ F) :
    frobNorm (vertexLimiting F * (Fα : Matrix V V ℂ) * vertexLimiting S₁).pinv ≤
        frobNorm (vertexLimiting F * (Fα : Matrix V V ℂ) * vertexLimiting S₂).pinv ↔
      RCLike.re ((submatrixSlice (spectralLimiting Fα F) S₁ S₁)⁻¹).trace ≤
        RCLike.re ((submatrixSlice (spectralLimiting Fα F) S₂ S₂)⁻¹).trace := by
  rw [minPinv_le_iff_trace_pinv_le,
    (isUnit_submatrixSlice_spectralLimiting hcard₁ hrec₁).pinv_eq_inv,
    (isUnit_submatrixSlice_spectralLimiting hcard₂ hrec₂).pinv_eq_inv]

/-- Greedy vertex-selection equivalence for MinPinv when augmenting `S_m` by `y₁` vs. `y₂`. -/
theorem minPinv_greedy_le_iff {Fα : unitaryGroup V ℂ} {S_m F : Finset V} {y₁ y₂ : V}
    (hrec₁ : PermitsPerfectRecovery Fα (insert y₁ S_m) F)
    (hrec₂ : PermitsPerfectRecovery Fα (insert y₂ S_m) F) :
    ∑ i : Fin F.card, ((vertexLimiting F * (Fα : Matrix V V ℂ) *
        vertexLimiting (insert y₁ S_m)).toEuclideanLin.singularValues i)⁻¹ ^ 2 ≤
      ∑ i : Fin F.card, ((vertexLimiting F * (Fα : Matrix V V ℂ) *
        vertexLimiting (insert y₂ S_m)).toEuclideanLin.singularValues i)⁻¹ ^ 2 ↔
      RCLike.re ((submatrixSlice (spectralLimiting Fα F)
          (insert y₁ S_m) (insert y₁ S_m)).pinv).trace ≤
        RCLike.re ((submatrixSlice (spectralLimiting Fα F)
          (insert y₂ S_m) (insert y₂ S_m)).pinv).trace := by
  rw [← minPinv_le_iff_sum_inv_sq_le hrec₁ hrec₂, minPinv_le_iff_trace_pinv_le]

/-! ### 4. Criterion 5 — MaxSig: Squared-Singular-Value & Localized T-Optimal Equivalence -/

/-- Squared Frobenius norm of `Σ_F * F^α * D_S` as the sum of its first `F.card` squared singular
values. -/
theorem frobNorm_sq_vertexLimiting_mul_eq_sum_sq (Fα : unitaryGroup V ℂ) (S F : Finset V) :
    frobNorm (vertexLimiting F * (Fα : Matrix V V ℂ) * vertexLimiting S) ^ 2 =
      ∑ i : Fin F.card, ((vertexLimiting F * (Fα : Matrix V V ℂ) *
        vertexLimiting S).toEuclideanLin.singularValues i) ^ 2 := by
  have hsvd := singularValues_vertexLimiting_mul_mul_vertexLimiting Fα S F
  rw [frobNorm_eq_of_singularValues_eq hsvd, frobNorm_sq_eq_sum_sq_singularValues, hsvd]
  exact Finset.sum_equiv (finCongr (Fintype.card_coe F)) (by simp) (fun _ _ ↦ rfl)

/-- Frobenius norm coincidence between `Σ_F * F^α * D_S` and `B_F^α * inclMatrix S`. -/
theorem frobNorm_vertexLimiting_mul_eq_frobNorm_spectralLimiting_mul (Fα : unitaryGroup V ℂ)
    (S F : Finset V) : frobNorm (vertexLimiting F * (Fα : Matrix V V ℂ) * vertexLimiting S) =
      frobNorm (spectralLimiting Fα F * inclMatrix S) := by
  refine frobNorm_eq_of_singularValues_eq ?_
  rw [singularValues_vertexLimiting_mul_mul_vertexLimiting,
    singularValues_spectralLimiting_mul_inclMatrix]

/-- Unconditionally, `frobNorm (Σ_F * F^α * D_S) ^ 2` equals `RCLike.re ((B_F^α)_S).trace`. -/
theorem frobNorm_sq_vertexLimiting_mul_eq_re_trace (Fα : unitaryGroup V ℂ) (S F : Finset V) :
    frobNorm (vertexLimiting F * (Fα : Matrix V V ℂ) * vertexLimiting S) ^ 2 =
      RCLike.re (submatrixSlice (spectralLimiting Fα F) S S).trace := by
  rw [frobNorm_eq_of_singularValues_eq
      (singularValues_vertexLimiting_mul_mul_vertexLimiting Fα S F),
    submatrixSlice_spectralLimiting_eq_mul_conjTranspose, frobNorm_sq_eq_re_trace]

/-- Complete unconditional MaxSig identity chain linking `frobNorm M ^ 2` to squared singular
values, `spectralLimiting Fα F * inclMatrix S`, and localized trace. -/
theorem maxSig_frobNorm_sq_chain (Fα : unitaryGroup V ℂ) (S F : Finset V) :
    let M := vertexLimiting F * (Fα : Matrix V V ℂ) * vertexLimiting S
    frobNorm M ^ 2 = ∑ i : Fin F.card, (M.toEuclideanLin.singularValues i) ^ 2 ∧
      frobNorm M ^ 2 = frobNorm (spectralLimiting Fα F * inclMatrix S) ^ 2 ∧
      frobNorm M ^ 2 = RCLike.re (submatrixSlice (spectralLimiting Fα F) S S).trace := by
  exact ⟨frobNorm_sq_vertexLimiting_mul_eq_sum_sq Fα S F,
    by rw [frobNorm_vertexLimiting_mul_eq_frobNorm_spectralLimiting_mul],
    frobNorm_sq_vertexLimiting_mul_eq_re_trace Fα S F⟩

/-- Unconditional order equivalence between MaxSig and the localized T-optimal trace objective. -/
theorem maxSig_le_iff_trace_le (Fα : unitaryGroup V ℂ) (S₁ S₂ F : Finset V) :
    frobNorm (vertexLimiting F * (Fα : Matrix V V ℂ) * vertexLimiting S₁) ≤
        frobNorm (vertexLimiting F * (Fα : Matrix V V ℂ) * vertexLimiting S₂) ↔
      RCLike.re (submatrixSlice (spectralLimiting Fα F) S₁ S₁).trace ≤
        RCLike.re (submatrixSlice (spectralLimiting Fα F) S₂ S₂).trace := by
  rw [← sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _),
    frobNorm_sq_vertexLimiting_mul_eq_re_trace, frobNorm_sq_vertexLimiting_mul_eq_re_trace]

/-- Unconditional order equivalence between MaxSig and the sum of squared singular values. -/
theorem maxSig_le_iff_sum_sq_le (Fα : unitaryGroup V ℂ) (S₁ S₂ F : Finset V) :
    frobNorm (vertexLimiting F * (Fα : Matrix V V ℂ) * vertexLimiting S₁) ≤
        frobNorm (vertexLimiting F * (Fα : Matrix V V ℂ) * vertexLimiting S₂) ↔
      ∑ i : Fin F.card, ((vertexLimiting F * (Fα : Matrix V V ℂ) *
          vertexLimiting S₁).toEuclideanLin.singularValues i) ^ 2 ≤
        ∑ i : Fin F.card, ((vertexLimiting F * (Fα : Matrix V V ℂ) *
          vertexLimiting S₂).toEuclideanLin.singularValues i) ^ 2 := by
  rw [← sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _),
    frobNorm_sq_vertexLimiting_mul_eq_sum_sq, frobNorm_sq_vertexLimiting_mul_eq_sum_sq]

omit [Fintype V] in
/-- Additive trace decomposition when inserting `y ∉ S_m` into a principal submatrix slice. -/
theorem re_trace_submatrixSlice_insert (A : Matrix V V ℂ) {S_m : Finset V} {y : V} (hy : y ∉ S_m) :
    RCLike.re (submatrixSlice A (insert y S_m) (insert y S_m)).trace =
      RCLike.re (A y y) + RCLike.re (submatrixSlice A S_m S_m).trace := by
  have htr : ∀ T : Finset V, (submatrixSlice A T T).trace = ∑ v ∈ T, A v v := fun T ↦ by
    rw [Matrix.trace, Finset.univ_eq_attach]
    simpa only [Matrix.diag_apply, submatrixSlice_apply] using (Finset.sum_attach T fun v ↦ A v v)
  rw [htr, htr, Finset.sum_insert hy, map_add]

/-- Greedy step equivalence for MaxSig reducing candidate comparison to diagonal entries. -/
theorem maxSig_greedy_le_iff (Fα : unitaryGroup V ℂ) {S_m : Finset V} (F : Finset V)
    {y₁ y₂ : V} (hy₁ : y₁ ∉ S_m) (hy₂ : y₂ ∉ S_m) :
    ∑ i : Fin F.card, ((vertexLimiting F * (Fα : Matrix V V ℂ) *
        vertexLimiting (insert y₁ S_m)).toEuclideanLin.singularValues i) ^ 2 ≤
      ∑ i : Fin F.card, ((vertexLimiting F * (Fα : Matrix V V ℂ) *
        vertexLimiting (insert y₂ S_m)).toEuclideanLin.singularValues i) ^ 2 ↔
      RCLike.re (spectralLimiting Fα F y₁ y₁) ≤ RCLike.re (spectralLimiting Fα F y₂ y₂) := by
  rw [← maxSig_le_iff_sum_sq_le, maxSig_le_iff_trace_le,
    re_trace_submatrixSlice_insert _ hy₁, re_trace_submatrixSlice_insert _ hy₂,
    add_le_add_iff_right]

/-! ### 5. Criterion 6 — MaxVol: Determinant & Localized D-Optimal Equivalence -/

private lemma posDef_re_det_and_inv {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosDef) :
    M.det = (RCLike.re M.det : ℂ) ∧ 0 < RCLike.re M.det ∧
      RCLike.re (M⁻¹).det = (RCLike.re M.det)⁻¹ := by
  let r : ℝ := ∏ i, hM.1.eigenvalues i
  have hdet : M.det = (r : ℂ) := by
    rw [hM.1.det_eq_prod_eigenvalues]; exact (Complex.ofReal_prod Finset.univ _).symm
  have hre : RCLike.re M.det = r := by rw [hdet]; exact Complex.ofReal_re r
  have hinv : (M⁻¹).det = ((r⁻¹ : ℝ) : ℂ) := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hdet, Complex.ofReal_inv]
  refine ⟨by rw [hre, hdet], ?_, by rw [hre, hinv]; exact Complex.ofReal_re r⁻¹⟩
  rw [hre]; exact Finset.prod_pos fun i _ ↦ hM.eigenvalues_pos i

/-- Unconditional determinant identity `(F^{-α}_{S F} * F^α_{F S}).det = ((B_F^α)_S).det`. -/
theorem det_submatrixSlice_conjTranspose_mul_eq (Fα : unitaryGroup V ℂ) (S F : Finset V) :
    (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F * submatrixSlice (Fα : Matrix V V ℂ) F S).det =
      (submatrixSlice (spectralLimiting Fα F) S S).det := by
  rw [submatrixSlice_conjTranspose_mul_submatrixSlice_eq]

/-- Greedy vertex-selection determinant identity for MaxVol when augmenting `S_m` by `y`. -/
theorem maxVol_greedy_det_eq (Fα : unitaryGroup V ℂ) (S_m F : Finset V) (y : V) :
    (submatrixSlice (Fα : Matrix V V ℂ)ᴴ (insert y S_m) F *
        submatrixSlice (Fα : Matrix V V ℂ) F (insert y S_m)).det =
      (submatrixSlice (spectralLimiting Fα F) (insert y S_m) (insert y S_m)).det := by
  exact det_submatrixSlice_conjTranspose_mul_eq Fα (insert y S_m) F

/-- Under `S.card = F.card` and `PermitsPerfectRecovery Fα S F`, `(B_F^α)_S` is positive definite.
-/
theorem posDef_submatrixSlice_spectralLimiting {Fα : unitaryGroup V ℂ} {S F : Finset V}
    (hcard : S.card = F.card) (hrec : PermitsPerfectRecovery Fα S F) :
    (submatrixSlice (spectralLimiting Fα F) S S).PosDef := by
  have hpsd : (submatrixSlice (spectralLimiting Fα F) S S).PosSemidef := by
    rw [submatrixSlice_spectralLimiting_eq_mul_conjTranspose]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  exact hpsd.posDef_iff_isUnit.mpr (isUnit_submatrixSlice_spectralLimiting hcard hrec)

/-- Under `S.card = F.card` and `PermitsPerfectRecovery Fα S F`, `((B_F^α)_S).det` is purely real.
-/
theorem det_submatrixSlice_spectralLimiting_eq_ofReal_re {Fα : unitaryGroup V ℂ} {S F : Finset V}
    (hcard : S.card = F.card) (hrec : PermitsPerfectRecovery Fα S F) :
    (submatrixSlice (spectralLimiting Fα F) S S).det =
      (RCLike.re (submatrixSlice (spectralLimiting Fα F) S S).det : ℂ) := by
  exact (posDef_re_det_and_inv (posDef_submatrixSlice_spectralLimiting hcard hrec)).1

/-- Under `S.card = F.card` and `PermitsPerfectRecovery Fα S F`, `RCLike.re ((B_F^α)_S).det > 0`. -/
theorem re_det_submatrixSlice_spectralLimiting_pos {Fα : unitaryGroup V ℂ} {S F : Finset V}
    (hcard : S.card = F.card) (hrec : PermitsPerfectRecovery Fα S F) :
    0 < RCLike.re (submatrixSlice (spectralLimiting Fα F) S S).det := by
  exact (posDef_re_det_and_inv (posDef_submatrixSlice_spectralLimiting hcard hrec)).2.1

/-- Real determinant of the inverse principal submatrix as the reciprocal of the determinant. -/
theorem re_det_inv_submatrixSlice_spectralLimiting {Fα : unitaryGroup V ℂ} {S F : Finset V}
    (hcard : S.card = F.card) (hrec : PermitsPerfectRecovery Fα S F) :
    RCLike.re ((submatrixSlice (spectralLimiting Fα F) S S)⁻¹).det =
      (RCLike.re (submatrixSlice (spectralLimiting Fα F) S S).det)⁻¹ := by
  exact (posDef_re_det_and_inv (posDef_submatrixSlice_spectralLimiting hcard hrec)).2.2

/-- Equivalence of MaxVol maximization and D-optimal inverse-determinant minimization. -/
theorem maxVol_le_iff_det_inv_le {Fα : unitaryGroup V ℂ} {S₁ S₂ F : Finset V}
    (hcard₁ : S₁.card = F.card) (hrec₁ : PermitsPerfectRecovery Fα S₁ F)
    (hcard₂ : S₂.card = F.card) (hrec₂ : PermitsPerfectRecovery Fα S₂ F) :
    RCLike.re (submatrixSlice (spectralLimiting Fα F) S₁ S₁).det ≤
        RCLike.re (submatrixSlice (spectralLimiting Fα F) S₂ S₂).det ↔
      RCLike.re ((submatrixSlice (spectralLimiting Fα F) S₂ S₂)⁻¹).det ≤
        RCLike.re ((submatrixSlice (spectralLimiting Fα F) S₁ S₁)⁻¹).det := by
  rw [re_det_inv_submatrixSlice_spectralLimiting hcard₁ hrec₁,
    re_det_inv_submatrixSlice_spectralLimiting hcard₂ hrec₂]
  exact (inv_le_inv₀ (re_det_submatrixSlice_spectralLimiting_pos hcard₂ hrec₂)
    (re_det_submatrixSlice_spectralLimiting_pos hcard₁ hrec₁)).symm

/-- Whenever `F.card < S.card`, the principal submatrix `(B_F^α)_S` is rank-deficient and has
determinant `0`. -/
theorem det_submatrixSlice_spectralLimiting_eq_zero_of_card_lt {Fα : unitaryGroup V ℂ}
    {S F : Finset V} (hcard : F.card < S.card) :
    (submatrixSlice (spectralLimiting Fα F) S S).det = 0 := by
  have hrank : (submatrixSlice (spectralLimiting Fα F) S S).rank < Fintype.card S := by
    rw [submatrixSlice_spectralLimiting_eq_mul_conjTranspose, Fintype.card_coe]
    exact (Matrix.rank_mul_le_left _ _).trans_lt
      ((Matrix.rank_le_card_width _).trans_lt (by simpa only [Fintype.card_coe] using hcard))
  by_contra hdet
  have hunit : IsUnit (submatrixSlice (spectralLimiting Fα F) S S) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet)
  have hinj : Function.Injective (submatrixSlice (spectralLimiting Fα F) S S).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr hunit
  exact hrank.ne ((Matrix.rank_eq_card_iff_mulVec_injective _).mpr hinj)

/-- Greedy vertex-selection equivalence for MaxVol (`\eqref{y5}`): comparing
`RCLike.re ((F^{-α}_{(insert y S_m) F} * F^α_{F (insert y S_m)}).det)` across candidates `y₁, y₂`
reduces to D-optimal inverse-determinant minimization when `(insert y S_m).card = F.card`. -/
theorem maxVol_greedy_le_iff {Fα : unitaryGroup V ℂ} {S_m F : Finset V} {y₁ y₂ : V}
    (hcard₁ : (insert y₁ S_m).card = F.card)
    (hrec₁ : PermitsPerfectRecovery Fα (insert y₁ S_m) F)
    (hcard₂ : (insert y₂ S_m).card = F.card)
    (hrec₂ : PermitsPerfectRecovery Fα (insert y₂ S_m) F) :
    RCLike.re (submatrixSlice (Fα : Matrix V V ℂ)ᴴ (insert y₁ S_m) F *
        submatrixSlice (Fα : Matrix V V ℂ) F (insert y₁ S_m)).det ≤
      RCLike.re (submatrixSlice (Fα : Matrix V V ℂ)ᴴ (insert y₂ S_m) F *
          submatrixSlice (Fα : Matrix V V ℂ) F (insert y₂ S_m)).det ↔
      RCLike.re ((submatrixSlice (spectralLimiting Fα F)
          (insert y₂ S_m) (insert y₂ S_m))⁻¹).det ≤
        RCLike.re ((submatrixSlice (spectralLimiting Fα F)
          (insert y₁ S_m) (insert y₁ S_m))⁻¹).det := by
  rw [maxVol_greedy_det_eq, maxVol_greedy_det_eq,
    maxVol_le_iff_det_inv_le hcard₁ hrec₁ hcard₂ hrec₂]

end Criteria

end Papers.arxiv_2605_26180
