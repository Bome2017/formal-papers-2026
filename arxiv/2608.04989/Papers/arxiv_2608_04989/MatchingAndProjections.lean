module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Druskin, Shari Moskow, Mikhail
   Zaslavsky, "Data generated internal solutions for the plasma wave equation: error bounds and
   numerical experiments in two dimensions", arXiv:2608.04989, https://arxiv.org/abs/2608.04989.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Papers.arxiv_2608_04989.Defs

import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Exact Mass-Matrix Matching, Sequential Causal Projections, and Diagonal Positivity

Exact mass-matrix matching and Cholesky uniqueness for data-generated internal solutions,
admissible Cholesky representations and stacked-to-Frobenius norm identities, quadrature-weighted
sequential causal projections and Gram–Schmidt orthonormalizations, Cholesky pivot distance
characterizations, and asymptotic diagonal positivity for MIMO plasma wavefield reconstruction,
formalized under standard Lean axioms.

## Main declarations

- **Exact matching and norm identities**: `massMatrix_dataGeneratedSolutions`,
  `stackedNorm_dataGeneratedSolutions`, `prop_matching`, `prop_matching_of_linearIndependent`,
  `posDef_massMatrix_of_isAdmissible`, `admissibleCoeff_eq_choleskyFactor_mul_inv`,
  `stackedNorm_dataGeneratedSolutions_sub_eq_frobenius`.
- **Causal projections and orthonormalization**: `weightedEuclideanEquiv`, `causalSubspace`,
  `precedingSubspace`, `causalProjection`, `sequentialOrthonormal`,
  `choleskyFactor_mul_sequentialOrthonormal`, `causalCoeff`, `causalCoeff_diag_eq_one_add`.
- **Diagonal positivity**: `maxScatteredRowNorm`, `minBackgroundPivot`, `scatteredToPivotRatio`,
  `abs_causalCoeff_diag_sub_one_le`, `lem_positivity`, `lem_positivity_nhdsWithin_zero`.

## Source correspondence

`plasma_internal_solutions_2d_updated.tex` (`arXiv:2608.04989`):
- Section 3, Proposition 1 (`\label{prop:matching}`, lines 155–176).
- Section 4, eqs. `\label{eq:causal-projection}` and
  `\label{eq:norm-identity}`, Remark 2, Cholesky pivots, and Lemma 1 (`\label{lem:positivity}`,
  lines 194–203, 226–282).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_04989
open scoped InnerProductSpace Matrix

/-! ### Exact Mass-Matrix Matching and Admissible Cholesky Norm Identities -/

section MatchingAndNormIdentity
open scoped Matrix.Norms.Frobenius in
private lemma sqrt_trace_mul_transpose_eq_frobenius {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    Real.sqrt (A * Aᵀ).trace = ‖A‖ := by
  have hsq : ‖A‖ ^ 2 = (A * Aᵀ).trace := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm]
  rw [← hsq, Real.sqrt_sq (norm_nonneg A)]
open scoped Matrix.Norms.Frobenius in
private lemma sqrt_trace_eq_frobenius_cholesky {ι : Type*} [Fintype ι] [LinearOrder ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) : Real.sqrt M.trace = ‖choleskyFactor hM‖ := by
  rw [congr_arg Matrix.trace (choleskyFactor_mul_transpose hM).symm,
    sqrt_trace_mul_transpose_eq_frobenius]
private lemma posDef_mul_transpose_of_isPosDiagLowerTriangular {ι : Type*} [Fintype ι]
    [LinearOrder ι] {L : Matrix ι ι ℝ} (hL : L.IsPosDiagLowerTriangular) : (L * Lᵀ).PosDef := by
  have hinj : Function.Injective L.vecMul := fun x y hxy ↦ by
    have hinv := congr_arg (fun z ↦ z ᵥ* L⁻¹) hxy; dsimp only at hinv
    rwa [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv L hL.isUnit_det,
      Matrix.vecMul_one, Matrix.vecMul_one] at hinv
  simpa only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosDef.one (n := ι) (R := ℝ)).mul_mul_conjTranspose_same hinj

variable {ι P : Type*} [Fintype ι] [LinearOrder ι] [Fintype P] [DecidableEq P]

/-- Exact mass-matrix matching $\mathbf{U} W \mathbf{U}^\top = M$ when `massMatrix W U₀ = M₀`. -/
theorem massMatrix_dataGeneratedSolutions (W : P → ℝ) (U₀ : Matrix ι P ℝ) {M M₀ : Matrix ι ι ℝ}
    (hM : M.PosDef) (hM₀ : M₀.PosDef) (hM₀_eq : massMatrix W U₀ = M₀) :
    massMatrix W (dataGeneratedSolutions U₀ hM hM₀) = M := by
  have h := congr_arg (fun X ↦ choleskyFactor hM * X * (choleskyFactor hM)ᵀ)
    (inv_choleskyFactor_mul_self_mul_inv_transpose hM₀)
  rw [dataGeneratedSolutions_def, massMatrix_mul_left, hM₀_eq, Matrix.transpose_mul]
  simpa only [Matrix.mul_assoc, Matrix.mul_one, choleskyFactor_mul_transpose] using h
open scoped Matrix.Norms.Frobenius in
/-- Identity $\|\mathbf{U}\|_2 = \|L\|_F$ for `dataGeneratedSolutions U₀ hM hM₀`. -/
theorem stackedNorm_dataGeneratedSolutions_eq_frobenius (W : P → ℝ) (U₀ : Matrix ι P ℝ)
    {M M₀ : Matrix ι ι ℝ} (hM : M.PosDef) (hM₀ : M₀.PosDef) (hM₀_eq : massMatrix W U₀ = M₀) :
    stackedNorm W (dataGeneratedSolutions U₀ hM hM₀) = ‖choleskyFactor hM‖ := by
  rw [stackedNorm_def, massMatrix_dataGeneratedSolutions W U₀ hM hM₀ hM₀_eq,
    sqrt_trace_eq_frobenius_cholesky hM]
open scoped Matrix.Norms.Frobenius in
/-- Identity $\|U\|_2 = \|L\|_F$ whenever `massMatrix W U = M` with `hM : M.PosDef`. -/
theorem stackedNorm_eq_frobenius_choleskyFactor (W : P → ℝ) (U : Matrix ι P ℝ)
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (hM_eq : massMatrix W U = M) :
    stackedNorm W U = ‖choleskyFactor hM‖ := by
  rw [stackedNorm_def, hM_eq, sqrt_trace_eq_frobenius_cholesky hM]
/-- Equality of stacked norms $\|\mathbf{U}\|_2 = \|U\|_2$ when `massMatrix W U = M` and
`massMatrix W U₀ = M₀`. -/
theorem stackedNorm_dataGeneratedSolutions (W : P → ℝ) (U U₀ : Matrix ι P ℝ) {M M₀ : Matrix ι ι ℝ}
    (hM : M.PosDef) (hM₀ : M₀.PosDef) (hM_eq : massMatrix W U = M)
    (hM₀_eq : massMatrix W U₀ = M₀) :
    stackedNorm W (dataGeneratedSolutions U₀ hM hM₀) = stackedNorm W U := by
  rw [stackedNorm_def, stackedNorm_def, massMatrix_dataGeneratedSolutions W U₀ hM hM₀ hM₀_eq,
    hM_eq]

/-- Cholesky uniqueness for positive-diagonal lower-triangular row transformations: if
`S.IsPosDiagLowerTriangular` and `massMatrix W (S * U₀) = M`, then `S * L₀ = L` and
`S = L * L₀⁻¹`. -/
theorem eq_choleskyFactor_mul_inv_of_isPosDiagLowerTriangular {W : P → ℝ} {U₀ : Matrix ι P ℝ}
    {M M₀ : Matrix ι ι ℝ} (hM : M.PosDef) (hM₀ : M₀.PosDef) (hM₀_eq : massMatrix W U₀ = M₀)
    {S : Matrix ι ι ℝ} (hS : S.IsPosDiagLowerTriangular) (hMB : massMatrix W (S * U₀) = M) :
    S * choleskyFactor hM₀ = choleskyFactor hM ∧
      S = choleskyFactor hM * (choleskyFactor hM₀)⁻¹ := by
  have hSL₀ : S * choleskyFactor hM₀ = choleskyFactor hM := by
    refine eq_choleskyFactor_of_isPosDiagLowerTriangular hM
      (hS.mul (isPosDiagLowerTriangular_choleskyFactor hM₀)) ?_
    calc (S * choleskyFactor hM₀) * (S * choleskyFactor hM₀)ᵀ
        = S * (choleskyFactor hM₀ * (choleskyFactor hM₀)ᵀ) * Sᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = M := by rw [choleskyFactor_mul_transpose, ← hM₀_eq, ← massMatrix_mul_left, hMB]
  exact ⟨hSL₀, by rw [← hSL₀, Matrix.mul_assoc, choleskyFactor_mul_inv, Matrix.mul_one]⟩
/-- Uniqueness of the admissible family with prescribed mass matrix `M`. -/
theorem eq_dataGeneratedSolutions_of_isAdmissible_of_massMatrix_eq {W : P → ℝ}
    {U₀ B : Matrix ι P ℝ} {M M₀ : Matrix ι ι ℝ} (hM : M.PosDef) (hM₀ : M₀.PosDef)
    (hM₀_eq : massMatrix W U₀ = M₀) (hB : IsAdmissible U₀ B) (hMB : massMatrix W B = M) :
    B = dataGeneratedSolutions U₀ hM hM₀ := by
  rcases isAdmissible_iff.mp hB with ⟨S, hS, rfl⟩
  rw [(eq_choleskyFactor_mul_inv_of_isPosDiagLowerTriangular hM hM₀ hM₀_eq hS hMB).2,
    ← dataGeneratedSolutions_def]
/-- **Exact matching**: `dataGeneratedSolutions U₀ hM hM₀` is admissible, has mass matrix `M`, and
is the unique admissible family relative to `U₀` with mass matrix `M`. -/
theorem prop_matching (W : P → ℝ) (U₀ : Matrix ι P ℝ) {M M₀ : Matrix ι ι ℝ} (hM : M.PosDef)
    (hM₀ : M₀.PosDef) (hM₀_eq : massMatrix W U₀ = M₀) :
    IsAdmissible U₀ (dataGeneratedSolutions U₀ hM hM₀) ∧
      massMatrix W (dataGeneratedSolutions U₀ hM hM₀) = M ∧
      ∃! B : Matrix ι P ℝ, IsAdmissible U₀ B ∧ massMatrix W B = M :=
  ⟨isAdmissible_dataGeneratedSolutions U₀ hM hM₀,
    massMatrix_dataGeneratedSolutions W U₀ hM hM₀ hM₀_eq,
    ⟨dataGeneratedSolutions U₀ hM hM₀, ⟨isAdmissible_dataGeneratedSolutions U₀ hM hM₀,
      massMatrix_dataGeneratedSolutions W U₀ hM hM₀ hM₀_eq⟩,
      fun _ ⟨hB, hMB⟩ ↦ eq_dataGeneratedSolutions_of_isAdmissible_of_massMatrix_eq hM hM₀
        hM₀_eq hB hMB⟩⟩
/-- Specialization of `prop_matching` from `W > 0` and row linear independence of `U` and `U₀`. -/
theorem prop_matching_of_linearIndependent {W : P → ℝ} (hW : ∀ p, 0 < W p) {U U₀ : Matrix ι P ℝ}
    (hU : LinearIndependent ℝ (fun i : ι ↦ U i)) (hU₀ : LinearIndependent ℝ (fun i : ι ↦ U₀ i)) :
    IsAdmissible U₀ (dataGeneratedSolutions U₀ ((posDef_massMatrix_iff hW U).mpr hU)
        ((posDef_massMatrix_iff hW U₀).mpr hU₀)) ∧
      massMatrix W (dataGeneratedSolutions U₀ ((posDef_massMatrix_iff hW U).mpr hU)
        ((posDef_massMatrix_iff hW U₀).mpr hU₀)) = massMatrix W U ∧
      ∃! B : Matrix ι P ℝ, IsAdmissible U₀ B ∧ massMatrix W B = massMatrix W U :=
  prop_matching W U₀ ((posDef_massMatrix_iff hW U).mpr hU)
    ((posDef_massMatrix_iff hW U₀).mpr hU₀) rfl

/-- Every admissible approximation `B` relative to `U₀` with `(massMatrix W U₀).PosDef` has a
positive definite mass matrix `(massMatrix W B).PosDef`. -/
theorem posDef_massMatrix_of_isAdmissible {W : P → ℝ} {U₀ B : Matrix ι P ℝ}
    (hM₀ : (massMatrix W U₀).PosDef) (hB : IsAdmissible U₀ B) : (massMatrix W B).PosDef := by
  rcases isAdmissible_iff.mp hB with ⟨S, hS, rfl⟩
  have hgram : massMatrix W (S * U₀) = (S * choleskyFactor hM₀) * (S * choleskyFactor hM₀)ᵀ := by
    rw [massMatrix_mul_left, Matrix.transpose_mul,
      congr_arg (fun X ↦ S * X * Sᵀ) (choleskyFactor_mul_transpose hM₀).symm]
    simp only [Matrix.mul_assoc]
  rw [hgram]
  exact posDef_mul_transpose_of_isPosDiagLowerTriangular
    (hS.mul (isPosDiagLowerTriangular_choleskyFactor hM₀))

/-- Cholesky product representation $S = \widehat{L} L_0^{-1}$ of `admissibleCoeff hB` and
reconstruction identity `B = dataGeneratedSolutions U₀ hMB hM₀`. -/
theorem admissibleCoeff_eq_choleskyFactor_mul_inv {W : P → ℝ} {U₀ B : Matrix ι P ℝ}
    (hM₀ : (massMatrix W U₀).PosDef) (hB : IsAdmissible U₀ B)
    (hMB : (massMatrix W B).PosDef := posDef_massMatrix_of_isAdmissible hM₀ hB) :
    admissibleCoeff hB * choleskyFactor hM₀ = choleskyFactor hMB ∧
      admissibleCoeff hB = choleskyFactor hMB * (choleskyFactor hM₀)⁻¹ ∧
      B = dataGeneratedSolutions U₀ hMB hM₀ := by
  have hcoeff := eq_choleskyFactor_mul_inv_of_isPosDiagLowerTriangular hMB hM₀ rfl
    (isPosDiagLowerTriangular_admissibleCoeff hB) (by rw [admissibleCoeff_mul])
  exact ⟨hcoeff.1, hcoeff.2,
    eq_dataGeneratedSolutions_of_isAdmissible_of_massMatrix_eq hMB hM₀ rfl hB rfl⟩

/-- Exact mass-matrix difference identity $(\mathbf{U} - B) W (\mathbf{U} - B)^\top =
(L - \widehat{L}) (L - \widehat{L})^\top$ for any positive definite `M` and admissible `B`. -/
theorem massMatrix_dataGeneratedSolutions_sub {W : P → ℝ} {U₀ B : Matrix ι P ℝ}
    {M M₀ : Matrix ι ι ℝ} (hM : M.PosDef) (hM₀ : M₀.PosDef) (hM₀_eq : massMatrix W U₀ = M₀)
    (hB : IsAdmissible U₀ B) (hMB : (massMatrix W B).PosDef) :
    massMatrix W (dataGeneratedSolutions U₀ hM hM₀ - B) =
      (choleskyFactor hM - choleskyFactor hMB) * (choleskyFactor hM - choleskyFactor hMB)ᵀ := by
  have hB_eq := eq_dataGeneratedSolutions_of_isAdmissible_of_massMatrix_eq hMB hM₀ hM₀_eq hB rfl
  have hdiff : dataGeneratedSolutions U₀ hM hM₀ - B =
      ((choleskyFactor hM - choleskyFactor hMB) * (choleskyFactor hM₀)⁻¹) * U₀ := by
    conv_lhs => rw [hB_eq]
    rw [dataGeneratedSolutions_def, dataGeneratedSolutions_def, ← Matrix.sub_mul, ← Matrix.sub_mul]
  have h := congr_arg (fun X ↦ (choleskyFactor hM - choleskyFactor hMB) * X *
    (choleskyFactor hM - choleskyFactor hMB)ᵀ) (inv_choleskyFactor_mul_self_mul_inv_transpose hM₀)
  rw [hdiff, massMatrix_mul_left, hM₀_eq, Matrix.transpose_mul]
  simpa only [Matrix.mul_assoc, Matrix.mul_one] using h

open scoped Matrix.Norms.Frobenius in
/-- **Stacked-to-Frobenius norm identity**: for any positive definite `M` (exact or regularized)
and admissible `B`, $\|\mathbf{U} - B\|_2 = \|L - \widehat{L}\|_F$. -/
theorem stackedNorm_dataGeneratedSolutions_sub_eq_frobenius {W : P → ℝ} {U₀ B : Matrix ι P ℝ}
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (hM₀ : (massMatrix W U₀).PosDef) (hB : IsAdmissible U₀ B) :
    stackedNorm W (dataGeneratedSolutions U₀ hM hM₀ - B) =
      ‖choleskyFactor hM - choleskyFactor (posDef_massMatrix_of_isAdmissible hM₀ hB)‖ := by
  rw [stackedNorm_def, massMatrix_dataGeneratedSolutions_sub hM hM₀ rfl hB
    (posDef_massMatrix_of_isAdmissible hM₀ hB), sqrt_trace_mul_transpose_eq_frobenius]
end MatchingAndNormIdentity

/-! ### Weighted Causal Subspaces, Sequential Causal Projections, and Orthonormalization -/

section CausalProjectionsAndOrthonormal
/-- Isometric linear equivalence `(P → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ P` scaling coordinate `p` by
`√(W p)` for strictly positive quadrature weights `W > 0`. -/
noncomputable def weightedEuclideanEquiv {P : Type*} {W : P → ℝ} (hW : ∀ p, 0 < W p) :
    (P → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ P where
  toFun u := WithLp.toLp 2 fun p ↦ Real.sqrt (W p) * u p
  map_add' u v := by ext p; simp [mul_add]
  map_smul' c u := by ext p; simp [mul_left_comm]
  invFun v p := (Real.sqrt (W p))⁻¹ * v.ofLp p
  left_inv u := by ext p; simp [inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (hW p)).ne']
  right_inv v := by ext p; simp [mul_inv_cancel_left₀ (Real.sqrt_pos.mpr (hW p)).ne']
theorem weightedEuclideanEquiv_def {P : Type*} {W : P → ℝ} (hW : ∀ p, 0 < W p) (u : P → ℝ) :
    weightedEuclideanEquiv hW u = WithLp.toLp 2 fun p ↦ Real.sqrt (W p) * u p := by rfl
@[simp, grind =] theorem ofLp_weightedEuclideanEquiv_apply {P : Type*} {W : P → ℝ}
    (hW : ∀ p, 0 < W p) (u : P → ℝ) (p : P) :
    (weightedEuclideanEquiv hW u).ofLp p = Real.sqrt (W p) * u p := by rfl
@[simp, grind =] theorem weightedEuclideanEquiv_symm_apply {P : Type*} {W : P → ℝ}
    (hW : ∀ p, 0 < W p) (v : EuclideanSpace ℝ P) (p : P) :
    (weightedEuclideanEquiv hW).symm v p = (Real.sqrt (W p))⁻¹ * v.ofLp p := by rfl
/-- `weightedEuclideanEquiv hW` carries `weightedRowInner W` to the Euclidean inner product. -/
@[simp, grind =] theorem inner_weightedEuclideanEquiv {P : Type*} [Fintype P] {W : P → ℝ}
    (hW : ∀ p, 0 < W p) (u v : P → ℝ) :
    ⟪weightedEuclideanEquiv hW u, weightedEuclideanEquiv hW v⟫_ℝ = weightedRowInner W u v := by
  rw [PiLp.inner_apply, weightedRowInner_def]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [ofLp_weightedEuclideanEquiv_apply, RCLike.inner_apply, conj_trivial]
  rw [show (Real.sqrt (W p) * v p) * (Real.sqrt (W p) * u p) =
      (Real.sqrt (W p) * Real.sqrt (W p)) * u p * v p by ring, Real.mul_self_sqrt (hW p).le]
/-- `weightedEuclideanEquiv hW` carries `weightedRowNorm W` to the Euclidean norm. -/
@[simp, grind =] theorem norm_weightedEuclideanEquiv {P : Type*} [Fintype P] {W : P → ℝ}
    (hW : ∀ p, 0 < W p) (u : P → ℝ) :
    ‖weightedEuclideanEquiv hW u‖ = weightedRowNorm W u := by
  rw [norm_eq_sqrt_real_inner, inner_weightedEuclideanEquiv, weightedRowNorm_def]

section PreorderSubspace
variable {ι P : Type*} [Preorder ι]
/-- Causal background subspace $\mathrm{span}\{ (U_0)_k : k \le i \}$. -/
def causalSubspace (U₀ : Matrix ι P ℝ) (i : ι) : Submodule ℝ (P → ℝ) :=
  Submodule.span ℝ ((fun k ↦ U₀ k) '' Set.Iic i)
theorem causalSubspace_def (U₀ : Matrix ι P ℝ) (i : ι) :
    causalSubspace U₀ i = Submodule.span ℝ ((fun k ↦ U₀ k) '' Set.Iic i) := by rfl
/-- Strictly preceding background subspace $\mathrm{span}\{ (U_0)_k : k < i \}$. -/
def precedingSubspace (U₀ : Matrix ι P ℝ) (i : ι) : Submodule ℝ (P → ℝ) :=
  Submodule.span ℝ ((fun k ↦ U₀ k) '' Set.Iio i)
theorem precedingSubspace_def (U₀ : Matrix ι P ℝ) (i : ι) :
    precedingSubspace U₀ i = Submodule.span ℝ ((fun k ↦ U₀ k) '' Set.Iio i) := by rfl
theorem row_mem_causalSubspace (U₀ : Matrix ι P ℝ) {k i : ι} (hki : k ≤ i) :
    U₀ k ∈ causalSubspace U₀ i := Submodule.subset_span ⟨k, hki, rfl⟩
theorem row_mem_precedingSubspace (U₀ : Matrix ι P ℝ) {k i : ι} (hki : k < i) :
    U₀ k ∈ precedingSubspace U₀ i := Submodule.subset_span ⟨k, hki, rfl⟩
end PreorderSubspace

theorem mul_row_mem_causalSubspace_of_isLowerTriangular {ι P : Type*} [Fintype ι] [LinearOrder ι]
    {S : Matrix ι ι ℝ} (hS : S.IsLowerTriangular) (U₀ : Matrix ι P ℝ) (i : ι) :
    (S * U₀) i ∈ causalSubspace U₀ i := by
  rw [mul_row_eq_sum_le_of_isLowerTriangular hS U₀ i]
  exact Submodule.sum_mem _ fun k hk ↦
    Submodule.smul_mem _ _ (row_mem_causalSubspace U₀ (Finset.mem_filter.mp hk).2)

private lemma span_le_of_mul_eq_of_isLowerTriangular {ι P : Type*} [Fintype ι] [LinearOrder ι]
    {A B : Matrix ι P ℝ} {L : Matrix ι ι ℝ} (hL : L.IsLowerTriangular) (hAB : A = L * B)
    {s : Set ι} (hs : ∀ k ∈ s, ∀ m ≤ k, m ∈ s) :
    Submodule.span ℝ ((fun k ↦ A k) '' s) ≤ Submodule.span ℝ ((fun k ↦ B k) '' s) := by
  refine Submodule.span_le.mpr ?_; rintro _ ⟨k, hk, rfl⟩; dsimp only
  rw [show A k = (L * B) k from congr_fun hAB k, mul_row_eq_sum_le_of_isLowerTriangular hL B k]
  exact Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨m, hs k hk m (Finset.mem_filter.mp hm).2, rfl⟩)
private lemma weightedRowNorm_sub_sq_eq_add_of_orth {P : Type*} [Fintype P] {W : P → ℝ}
    (hW : ∀ p, 0 < W p) {v p z : P → ℝ} (horth : weightedRowInner W (v - p) (p - z) = 0) :
    weightedRowNorm W (v - z) ^ 2 =
      weightedRowNorm W (v - p) ^ 2 + weightedRowNorm W (p - z) ^ 2 := by
  have hW0 : ∀ q, 0 ≤ W q := fun q ↦ (hW q).le
  rw [show v - z = (v - p) + (p - z) by abel, weightedRowNorm_sq hW0, weightedRowInner_add_left,
    weightedRowInner_add_right, weightedRowInner_add_right,
    weightedRowInner_comm W (p - z) (v - p), horth, ← weightedRowNorm_sq hW0,
    ← weightedRowNorm_sq hW0]; ring
private lemma weightedRowInner_sum_left {κ P : Type*} [Fintype P] (W : P → ℝ) (s : Finset κ)
    (g : κ → P → ℝ) (v : P → ℝ) :
    weightedRowInner W (∑ k ∈ s, g k) v = ∑ k ∈ s, weightedRowInner W (g k) v := by
  classical
  exact Finset.induction_on s (by simp) fun a s ha ih ↦ by
    rw [Finset.sum_insert ha, weightedRowInner_add_left, ih, Finset.sum_insert ha]
private lemma weightedRowInner_eq_zero_of_mem_span {κ P : Type*} [Fintype P] (W : P → ℝ)
    (v : P → ℝ) {g : κ → P → ℝ} {s : Set κ} (h0 : ∀ k ∈ s, weightedRowInner W v (g k) = 0)
    {z : P → ℝ} (hz : z ∈ Submodule.span ℝ (g '' s)) : weightedRowInner W v z = 0 :=
  Submodule.span_induction (fun _ ⟨k, hk, hkg⟩ ↦ hkg ▸ h0 k hk) (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [weightedRowInner_add_right, hx, hy, add_zero])
    (fun _ _ _ hx ↦ by rw [weightedRowInner_smul_right, hx, mul_zero]) hz

section RowProjection
variable {ι P : Type*} [Preorder ι] [Fintype P] {W : P → ℝ}
/-- Quadrature-weighted $L^2$ orthogonal projection $P_i v$ onto `causalSubspace U₀ i`. -/
noncomputable def causalProjectionRow (hW : ∀ p, 0 < W p) (U₀ : Matrix ι P ℝ) (i : ι)
    (v : P → ℝ) : P → ℝ :=
  (weightedEuclideanEquiv hW).symm ((Submodule.map (weightedEuclideanEquiv hW).toLinearMap
    (causalSubspace U₀ i)).starProjection (weightedEuclideanEquiv hW v))
theorem causalProjectionRow_def (hW : ∀ p, 0 < W p) (U₀ : Matrix ι P ℝ) (i : ι) (v : P → ℝ) :
    causalProjectionRow hW U₀ i v = (weightedEuclideanEquiv hW).symm
      ((Submodule.map (weightedEuclideanEquiv hW).toLinearMap
        (causalSubspace U₀ i)).starProjection (weightedEuclideanEquiv hW v)) := by rfl
/-- Stacked snapshot matrix $\widehat{U}$ of sequential causal projections
$\widehat{U}_i = P_i U_i$. -/
noncomputable def causalProjection (hW : ∀ p, 0 < W p) (U₀ U : Matrix ι P ℝ) : Matrix ι P ℝ :=
  Matrix.of fun i p ↦ causalProjectionRow hW U₀ i (U i) p
theorem causalProjection_def (hW : ∀ p, 0 < W p) (U₀ U : Matrix ι P ℝ) :
    causalProjection hW U₀ U = Matrix.of fun i p ↦ causalProjectionRow hW U₀ i (U i) p := by rfl
@[simp, grind =] theorem causalProjection_apply (hW : ∀ p, 0 < W p) (U₀ U : Matrix ι P ℝ)
    (i : ι) (p : P) : causalProjection hW U₀ U i p = causalProjectionRow hW U₀ i (U i) p := by rfl
theorem causalProjection_row (hW : ∀ p, 0 < W p) (U₀ U : Matrix ι P ℝ) (i : ι) :
    causalProjection hW U₀ U i = causalProjectionRow hW U₀ i (U i) := by rfl
private lemma causalProjectionRow_mem (hW : ∀ p, 0 < W p) (U₀ : Matrix ι P ℝ) (i : ι)
    (v : P → ℝ) : causalProjectionRow hW U₀ i v ∈ causalSubspace U₀ i := by
  rcases Submodule.mem_map.mp (Submodule.starProjection_apply_mem
    (Submodule.map (weightedEuclideanEquiv hW).toLinearMap (causalSubspace U₀ i))
    (weightedEuclideanEquiv hW v)) with ⟨z, hz, hzeq⟩
  rw [causalProjectionRow_def, ← hzeq]; simpa using hz
private lemma weightedRowInner_sub_causalProjectionRow (hW : ∀ p, 0 < W p) (U₀ : Matrix ι P ℝ)
    (i : ι) (v : P → ℝ) {z : P → ℝ} (hz : z ∈ causalSubspace U₀ i) :
    weightedRowInner W (v - causalProjectionRow hW U₀ i v) z = 0 := by
  rw [← inner_weightedEuclideanEquiv hW, map_sub, causalProjectionRow_def,
    LinearEquiv.apply_symm_apply]
  exact Submodule.starProjection_inner_eq_zero (weightedEuclideanEquiv hW v)
    (weightedEuclideanEquiv hW z) (Submodule.mem_map_of_mem hz)
private lemma eq_causalProjectionRow_of_mem_of_orth (hW : ∀ p, 0 < W p) (U₀ : Matrix ι P ℝ)
    (i : ι) (v : P → ℝ) {w : P → ℝ} (hw : w ∈ causalSubspace U₀ i)
    (horth : ∀ z ∈ causalSubspace U₀ i, weightedRowInner W (v - w) z = 0) :
    causalProjectionRow hW U₀ i v = w := by
  apply (weightedEuclideanEquiv hW).injective
  rw [causalProjectionRow_def, LinearEquiv.apply_symm_apply]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.mem_map_of_mem hw) ?_
  rintro _ ⟨z, hz, rfl⟩
  change ⟪weightedEuclideanEquiv hW v - weightedEuclideanEquiv hW w,
    weightedEuclideanEquiv hW z⟫_ℝ = 0
  rw [← map_sub, inner_weightedEuclideanEquiv]; exact horth z hz
/-- Row `i` of `causalProjection hW U₀ U` belongs to `causalSubspace U₀ i`. -/
theorem causalProjection_row_mem_causalSubspace (hW : ∀ p, 0 < W p) (U₀ U : Matrix ι P ℝ)
    (i : ι) : causalProjection hW U₀ U i ∈ causalSubspace U₀ i :=
  causalProjectionRow_mem hW U₀ i _
/-- Row-wise orthogonality of `U i - causalProjection hW U₀ U i` to `causalSubspace U₀ i`. -/
theorem weightedRowInner_sub_causalProjection_eq_zero (hW : ∀ p, 0 < W p) (U₀ U : Matrix ι P ℝ)
    (i : ι) {z : P → ℝ} (hz : z ∈ causalSubspace U₀ i) :
    weightedRowInner W (U i - causalProjection hW U₀ U i) z = 0 :=
  weightedRowInner_sub_causalProjectionRow hW U₀ i (U i) hz
end RowProjection

section StackedAndOrthonormal
variable {ι P : Type*} [Fintype ι] [LinearOrder ι] [Fintype P]
/-- Stacked Pythagorean identity $\|U - S U_0\|_2^2 = \|U - \widehat{U}\|_2^2 +
\|\widehat{U} - S U_0\|_2^2$ for every lower-triangular matrix `S`. -/
theorem stackedNorm_sub_mul_sq_eq_add [DecidableEq P] {W : P → ℝ} (hW : ∀ p, 0 < W p)
    (U₀ U : Matrix ι P ℝ) {S : Matrix ι ι ℝ} (hS : S.IsLowerTriangular) :
    stackedNorm W (U - S * U₀) ^ 2 = stackedNorm W (U - causalProjection hW U₀ U) ^ 2 +
      stackedNorm W (causalProjection hW U₀ U - S * U₀) ^ 2 := by
  simp only [stackedNorm_sq_eq_sum_weightedRowNorm_sq (fun p ↦ (hW p).le),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ weightedRowNorm_sub_sq_eq_add_of_orth hW
    (weightedRowInner_sub_causalProjectionRow hW U₀ i (U i)
      (Submodule.sub_mem _ (causalProjectionRow_mem hW U₀ i (U i))
        (mul_row_mem_causalSubspace_of_isLowerTriangular hS U₀ i)))
/-- Optimality of `causalProjection hW U₀ U` over all lower-triangular combinations `S * U₀`. -/
theorem stackedNorm_sub_causalProjection_le_of_isLowerTriangular [DecidableEq P] {W : P → ℝ}
    (hW : ∀ p, 0 < W p) (U₀ U : Matrix ι P ℝ) {S : Matrix ι ι ℝ} (hS : S.IsLowerTriangular) :
    stackedNorm W (U - causalProjection hW U₀ U) ≤ stackedNorm W (U - S * U₀) := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (stackedNorm_nonneg W _) ?_
  rw [stackedNorm_sub_mul_sq_eq_add hW U₀ U hS]; exact le_add_of_nonneg_right (sq_nonneg _)
/-- Equality in `stackedNorm_sub_causalProjection_le_of_isLowerTriangular` holds iff
`S * U₀ = causalProjection hW U₀ U`. -/
theorem stackedNorm_sub_causalProjection_eq_iff_of_isLowerTriangular [DecidableEq P] {W : P → ℝ}
    (hW : ∀ p, 0 < W p) (U₀ U : Matrix ι P ℝ) {S : Matrix ι ι ℝ} (hS : S.IsLowerTriangular) :
    stackedNorm W (U - S * U₀) = stackedNorm W (U - causalProjection hW U₀ U) ↔
      S * U₀ = causalProjection hW U₀ U := by
  refine ⟨fun heq ↦ ?_, fun hSU ↦ by rw [hSU]⟩
  have hsq := stackedNorm_sub_mul_sq_eq_add hW U₀ U hS; rw [heq] at hsq
  have hzero : stackedNorm W (causalProjection hW U₀ U - S * U₀) = 0 :=
    sq_eq_zero_iff.mp (add_left_cancel (hsq.symm.trans (add_zero _).symm))
  exact (sub_eq_zero.mp ((stackedNorm_eq_zero_iff hW _).mp hzero)).symm
/-- Optimality of `causalProjection hW U₀ U` against every admissible approximation `B`. -/
theorem stackedNorm_sub_causalProjection_le_of_isAdmissible [DecidableEq P] {W : P → ℝ}
    (hW : ∀ p, 0 < W p) (U₀ U : Matrix ι P ℝ) {B : Matrix ι P ℝ} (hB : IsAdmissible U₀ B) :
    stackedNorm W (U - causalProjection hW U₀ U) ≤ stackedNorm W (U - B) := by
  rcases isAdmissible_iff.mp hB with ⟨S, hS, rfl⟩
  exact stackedNorm_sub_causalProjection_le_of_isLowerTriangular hW U₀ U hS.isLowerTriangular

@[instance_reducible]
private def fintypeOrderBot (κ : Type*) [Fintype κ] [LinearOrder κ] : LocallyFiniteOrderBot κ :=
  LocallyFiniteOrderBot.ofIic' κ (fun a ↦ Finset.univ.filter (· ≤ a)) (by simp)

/-- Sequential `W`-weighted Gram–Schmidt orthonormalization $\bar{U}_0$ (rows $\bar{u}^0_i$) of
the background snapshots `U₀` along the linear order on `ι`. -/
noncomputable def sequentialOrthonormal {W : P → ℝ} (hW : ∀ p, 0 < W p)
    (U₀ : Matrix ι P ℝ) : Matrix ι P ℝ :=
  let _ := LocallyFiniteOrderBot.ofIic' ι (fun a ↦ Finset.univ.filter (· ≤ a)) (by simp)
  Matrix.of fun i p ↦ (weightedEuclideanEquiv hW).symm
    (InnerProductSpace.gramSchmidtNormed ℝ (fun k ↦ weightedEuclideanEquiv hW (U₀ k)) i) p
theorem sequentialOrthonormal_def {W : P → ℝ} (hW : ∀ p, 0 < W p) (U₀ : Matrix ι P ℝ) :
    sequentialOrthonormal hW U₀ =
      let _ := LocallyFiniteOrderBot.ofIic' ι (fun a ↦ Finset.univ.filter (· ≤ a)) (by simp)
      Matrix.of fun i p ↦ (weightedEuclideanEquiv hW).symm
        (InnerProductSpace.gramSchmidtNormed ℝ
          (fun k ↦ weightedEuclideanEquiv hW (U₀ k)) i) p := by rfl
private lemma weightedEuclideanEquiv_sequentialOrthonormal_row {W : P → ℝ} (hW : ∀ p, 0 < W p)
    (U₀ : Matrix ι P ℝ) (i : ι) :
    let _ := fintypeOrderBot ι
    weightedEuclideanEquiv hW (sequentialOrthonormal hW U₀ i) =
      InnerProductSpace.gramSchmidtNormed ℝ (fun k ↦ weightedEuclideanEquiv hW (U₀ k)) i := by
  let _ := fintypeOrderBot ι; exact LinearEquiv.apply_symm_apply (weightedEuclideanEquiv hW) _

/-- `W`-orthonormality $\langle \bar{u}^0_i, \bar{u}^0_j \rangle_W = \delta_{ij}$ of
`sequentialOrthonormal hW U₀` when `U₀` has linearly independent rows. -/
theorem weightedRowInner_sequentialOrthonormal {W : P → ℝ} (hW : ∀ p, 0 < W p)
    {U₀ : Matrix ι P ℝ} (hU₀ : LinearIndependent ℝ (fun i : ι ↦ U₀ i)) (i j : ι) :
    weightedRowInner W (sequentialOrthonormal hW U₀ i) (sequentialOrthonormal hW U₀ j) =
      if i = j then 1 else 0 := by
  let _ := fintypeOrderBot ι
  have hf : LinearIndependent ℝ (fun k : ι ↦ weightedEuclideanEquiv hW (U₀ k)) :=
    hU₀.map' (weightedEuclideanEquiv hW).toLinearMap (LinearEquiv.ker _)
  rw [← inner_weightedEuclideanEquiv hW, weightedEuclideanEquiv_sequentialOrthonormal_row,
    weightedEuclideanEquiv_sequentialOrthonormal_row]
  exact orthonormal_iff_ite.mp (InnerProductSpace.gramSchmidtNormed_orthonormal hf) i j
@[simp, grind =] theorem weightedRowNorm_sequentialOrthonormal {W : P → ℝ} (hW : ∀ p, 0 < W p)
    {U₀ : Matrix ι P ℝ} (hU₀ : LinearIndependent ℝ (fun i : ι ↦ U₀ i)) (i : ι) :
    weightedRowNorm W (sequentialOrthonormal hW U₀ i) = 1 := by
  rw [weightedRowNorm_def, weightedRowInner_sequentialOrthonormal hW hU₀]; simp
@[simp, grind =] theorem massMatrix_sequentialOrthonormal [DecidableEq P] {W : P → ℝ}
    (hW : ∀ p, 0 < W p) {U₀ : Matrix ι P ℝ} (hU₀ : LinearIndependent ℝ (fun i : ι ↦ U₀ i)) :
    massMatrix W (sequentialOrthonormal hW U₀) = 1 := by
  ext i j; rw [massMatrix_apply, weightedRowInner_sequentialOrthonormal hW hU₀, Matrix.one_apply]

private lemma isLowerTriangular_causalOrthonormal {W : P → ℝ} (hW : ∀ p, 0 < W p)
    (U₀ U : Matrix ι P ℝ) :
    (Matrix.of fun i k ↦
      if k ≤ i then weightedRowInner W (U i) (sequentialOrthonormal hW U₀ k) else 0
    ).IsLowerTriangular := fun i k hik ↦ by simp [not_le.mpr (show i < k from hik)]
private lemma choleskyFactor_eq_gramSchmidtMatrix [DecidableEq P] {W : P → ℝ} (hW : ∀ p, 0 < W p)
    {U₀ : Matrix ι P ℝ} (hU₀ : LinearIndependent ℝ (fun i : ι ↦ U₀ i)) :
    choleskyFactor ((posDef_massMatrix_iff hW U₀).mpr hU₀) =
      (Matrix.of fun i k ↦ weightedRowInner W (sequentialOrthonormal hW U₀ k) (U₀ i)) ∧
    (Matrix.of fun i k ↦ weightedRowInner W (sequentialOrthonormal hW U₀ k) (U₀ i)) *
      sequentialOrthonormal hW U₀ = U₀ := by
  let _ := fintypeOrderBot ι
  let f : ι → EuclideanSpace ℝ P := fun k ↦ weightedEuclideanEquiv hW (U₀ k)
  let u : ι → EuclideanSpace ℝ P := InnerProductSpace.gramSchmidtNormed ℝ f
  have hf : LinearIndependent ℝ f :=
    hU₀.map' (weightedEuclideanEquiv hW).toLinearMap (LinearEquiv.ker _)
  let R := Matrix.of fun i k ↦ weightedRowInner W (sequentialOrthonormal hW U₀ k) (U₀ i)
  have hR (i k : ι) : R i k = ⟪u k, f i⟫_ℝ := by
    change weightedRowInner W (sequentialOrthonormal hW U₀ k) (U₀ i) = ⟪u k, f i⟫_ℝ
    rw [← inner_weightedEuclideanEquiv hW, weightedEuclideanEquiv_sequentialOrthonormal_row]
  have hR_pos : R.IsPosDiagLowerTriangular := ⟨fun i k hik ↦ by
      rw [hR]; simp only [u, InnerProductSpace.gramSchmidtNormed, inner_smul_left,
        InnerProductSpace.gramSchmidt_inv_triangular ℝ f (show i < k from hik), mul_zero],
    fun i ↦ by
      rw [hR]; simp only [u, InnerProductSpace.inner_gramSchmidtNormed_eq_norm,
        RCLike.ofReal_real_eq_id, id_eq]
      exact norm_pos_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero i hf)⟩
  have hRU : R * sequentialOrthonormal hW U₀ = U₀ := by
    ext i p; refine congr_fun ((weightedEuclideanEquiv hW).injective ?_) p
    have hsum : (R * sequentialOrthonormal hW U₀) i =
        ∑ k : ι, R i k • sequentialOrthonormal hW U₀ k := by ext q; simp [Matrix.mul_apply]
    rw [hsum, map_sum]; simp_rw [map_smul, hR, weightedEuclideanEquiv_sequentialOrthonormal_row]
    exact InnerProductSpace.gramSchmidt_sum_univ_eq (𝕜 := ℝ) f i
  have hgram : R * Rᵀ = massMatrix W U₀ := by
    rw [← hRU, massMatrix_mul_left, massMatrix_sequentialOrthonormal hW hU₀, Matrix.mul_one]
  exact ⟨(eq_choleskyFactor_of_isPosDiagLowerTriangular
    ((posDef_massMatrix_iff hW U₀).mpr hU₀) hR_pos hgram).symm, hRU⟩

/-- Entrywise formula $(L_0)_{ik} = \langle (U_0)_i, \bar{u}^0_k \rangle_W$ for the background
Cholesky factor. -/
theorem choleskyFactor_apply_eq_weightedRowInner [DecidableEq P] {W : P → ℝ} (hW : ∀ p, 0 < W p)
    {U₀ : Matrix ι P ℝ} (hU₀ : LinearIndependent ℝ (fun i : ι ↦ U₀ i)) (i k : ι) :
    choleskyFactor ((posDef_massMatrix_iff hW U₀).mpr hU₀) i k =
      weightedRowInner W (U₀ i) (sequentialOrthonormal hW U₀ k) := by
  rw [(choleskyFactor_eq_gramSchmidtMatrix hW hU₀).1, Matrix.of_apply, weightedRowInner_comm]
/-- Exact Cholesky–Gram–Schmidt factorization $L_0 \bar{U}_0 = U_0$. -/
@[simp, grind =] theorem choleskyFactor_mul_sequentialOrthonormal [DecidableEq P] {W : P → ℝ}
    (hW : ∀ p, 0 < W p) {U₀ : Matrix ι P ℝ} (hU₀ : LinearIndependent ℝ (fun i : ι ↦ U₀ i)) :
    choleskyFactor ((posDef_massMatrix_iff hW U₀).mpr hU₀) *
      sequentialOrthonormal hW U₀ = U₀ := by
  obtain ⟨hL, hRU⟩ := choleskyFactor_eq_gramSchmidtMatrix hW hU₀; rwa [hL]
/-- Whitening identity $\bar{U}_0 = L_0^{-1} U_0$. -/
theorem sequentialOrthonormal_eq_inv_choleskyFactor_mul [DecidableEq P] {W : P → ℝ}
    (hW : ∀ p, 0 < W p) {U₀ : Matrix ι P ℝ} (hU₀ : LinearIndependent ℝ (fun i : ι ↦ U₀ i)) :
    sequentialOrthonormal hW U₀ =
      (choleskyFactor ((posDef_massMatrix_iff hW U₀).mpr hU₀))⁻¹ * U₀ := by
  let hM₀ := (posDef_massMatrix_iff hW U₀).mpr hU₀
  calc sequentialOrthonormal hW U₀
      = (choleskyFactor hM₀)⁻¹ * (choleskyFactor hM₀ * sequentialOrthonormal hW U₀) := by
        rw [← Matrix.mul_assoc, inv_mul_choleskyFactor, Matrix.one_mul]
    _ = (choleskyFactor hM₀)⁻¹ * U₀ := by rw [choleskyFactor_mul_sequentialOrthonormal hW hU₀]
/-- Background Cholesky pivot identity $(L_0)_{ii} = \langle (U_0)_i, \bar{u}^0_i \rangle_W$. -/
theorem choleskyFactor_diag_eq_weightedRowInner [DecidableEq P] {W : P → ℝ} (hW : ∀ p, 0 < W p)
    {U₀ : Matrix ι P ℝ} (hU₀ : LinearIndependent ℝ (fun i : ι ↦ U₀ i)) (i : ι) :
    choleskyFactor ((posDef_massMatrix_iff hW U₀).mpr hU₀) i i =
      weightedRowInner W (U₀ i) (sequentialOrthonormal hW U₀ i) :=
  choleskyFactor_apply_eq_weightedRowInner hW hU₀ i i

private lemma span_sequentialOrthonormal_eq {W : P → ℝ} (hW : ∀ p, 0 < W p)
    {U₀ : Matrix ι P ℝ} (hU₀ : LinearIndependent ℝ (fun i : ι ↦ U₀ i)) {s : Set ι}
    (hs : ∀ k ∈ s, ∀ m ≤ k, m ∈ s) :
    Submodule.span ℝ ((fun k ↦ sequentialOrthonormal hW U₀ k) '' s) =
      Submodule.span ℝ ((fun k ↦ U₀ k) '' s) := by
  classical
  let hM₀ := (posDef_massMatrix_iff hW U₀).mpr hU₀
  exact le_antisymm
    (span_le_of_mul_eq_of_isLowerTriangular
      (isPosDiagLowerTriangular_choleskyFactor hM₀).inv.isLowerTriangular
      (sequentialOrthonormal_eq_inv_choleskyFactor_mul hW hU₀) hs)
    (span_le_of_mul_eq_of_isLowerTriangular (isLowerTriangular_choleskyFactor hM₀)
      (choleskyFactor_mul_sequentialOrthonormal hW hU₀).symm hs)
private lemma causalSubspace_sequentialOrthonormal_eq {W : P → ℝ} (hW : ∀ p, 0 < W p)
    {U₀ : Matrix ι P ℝ} (hU₀ : LinearIndependent ℝ (fun i : ι ↦ U₀ i)) (i : ι) :
    causalSubspace (sequentialOrthonormal hW U₀) i = causalSubspace U₀ i :=
  span_sequentialOrthonormal_eq hW hU₀ fun _ hk _ hm ↦ hm.trans hk
private lemma precedingSubspace_sequentialOrthonormal_eq {W : P → ℝ} (hW : ∀ p, 0 < W p)
    {U₀ : Matrix ι P ℝ} (hU₀ : LinearIndependent ℝ (fun i : ι ↦ U₀ i)) (i : ι) :
    precedingSubspace (sequentialOrthonormal hW U₀) i = precedingSubspace U₀ i :=
  span_sequentialOrthonormal_eq hW hU₀ fun _ hk _ hm ↦ hm.trans_lt hk

section PivotsAndCausalCoeff
variable [DecidableEq P]
/-- Attainment of the background Cholesky pivot as the orthogonal distance from `U₀ i` to
`precedingSubspace U₀ i`. -/
theorem exists_mem_precedingSubspace_choleskyFactor_diag_eq {W : P → ℝ} (hW : ∀ p, 0 < W p)
    {U₀ : Matrix ι P ℝ} (hU₀ : LinearIndependent ℝ (fun i : ι ↦ U₀ i)) (i : ι) :
    ∃ w ∈ precedingSubspace U₀ i,
      (∀ z ∈ precedingSubspace U₀ i, weightedRowInner W (U₀ i - w) z = 0) ∧
        choleskyFactor ((posDef_massMatrix_iff hW U₀).mpr hU₀) i i =
          weightedRowNorm W (U₀ i - w) := by
  let hM₀ := (posDef_massMatrix_iff hW U₀).mpr hU₀
  let w : P → ℝ := ∑ k ∈ Finset.univ.filter (· < i),
    choleskyFactor hM₀ i k • sequentialOrthonormal hW U₀ k
  have hw_mem : w ∈ precedingSubspace U₀ i := by
    rw [← precedingSubspace_sequentialOrthonormal_eq hW hU₀ i]
    exact Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _
      (row_mem_precedingSubspace _ (Finset.mem_filter.mp hk).2)
  have hsub : U₀ i - w = choleskyFactor hM₀ i i • sequentialOrthonormal hW U₀ i := by
    have hfilt : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
      ext k; simp [le_iff_eq_or_lt]
    rw [show U₀ i = (choleskyFactor hM₀ * sequentialOrthonormal hW U₀) i from
        congr_fun (choleskyFactor_mul_sequentialOrthonormal hW hU₀).symm i,
      mul_row_eq_sum_le_of_isLowerTriangular (isLowerTriangular_choleskyFactor hM₀),
      hfilt, Finset.sum_insert (by simp)]; abel
  refine ⟨w, hw_mem, fun z hz ↦ ?_, ?_⟩
  · rw [← precedingSubspace_sequentialOrthonormal_eq hW hU₀ i, precedingSubspace_def] at hz
    rw [hsub]; exact weightedRowInner_eq_zero_of_mem_span W _ (fun k hk ↦ by
      rw [weightedRowInner_smul_left, weightedRowInner_sequentialOrthonormal hW hU₀,
        ite_eq_right_iff.mpr fun (hik : i = k) ↦ absurd (hik ▸ hk) (lt_irrefl i), mul_zero]) hz
  · rw [hsub, weightedRowNorm_smul, abs_of_pos (choleskyFactor_diag_pos hM₀ i),
      weightedRowNorm_sequentialOrthonormal hW hU₀ i, mul_one]
/-- Every `z ∈ precedingSubspace U₀ i` satisfies `(L₀)_{ii} ≤ weightedRowNorm W (U₀ i - z)`. -/
theorem choleskyFactor_diag_le_weightedRowNorm_sub {W : P → ℝ} (hW : ∀ p, 0 < W p)
    {U₀ : Matrix ι P ℝ} (hU₀ : LinearIndependent ℝ (fun i : ι ↦ U₀ i)) (i : ι) {z : P → ℝ}
    (hz : z ∈ precedingSubspace U₀ i) :
    choleskyFactor ((posDef_massMatrix_iff hW U₀).mpr hU₀) i i ≤
      weightedRowNorm W (U₀ i - z) := by
  obtain ⟨w, hw_mem, horth, hpiv⟩ := exists_mem_precedingSubspace_choleskyFactor_diag_eq hW hU₀ i
  rw [hpiv]; refine le_of_pow_le_pow_left₀ two_ne_zero (weightedRowNorm_nonneg W (U₀ i - z)) ?_
  rw [weightedRowNorm_sub_sq_eq_add_of_orth hW (horth (w - z) (Submodule.sub_mem _ hw_mem hz))]
  exact le_add_of_nonneg_right (sq_nonneg _)
/-- Upper bound `(L₀)_{ii} ≤ weightedRowNorm W (U₀ i)` on every background Cholesky pivot. -/
theorem choleskyFactor_diag_le_weightedRowNorm {W : P → ℝ} (hW : ∀ p, 0 < W p)
    {U₀ : Matrix ι P ℝ} (hU₀ : LinearIndependent ℝ (fun i : ι ↦ U₀ i)) (i : ι) :
    choleskyFactor ((posDef_massMatrix_iff hW U₀).mpr hU₀) i i ≤ weightedRowNorm W (U₀ i) := by
  simpa using choleskyFactor_diag_le_weightedRowNorm_sub hW hU₀ i (Submodule.zero_mem _)
/-- Equality `(L₀)_{ii} = weightedRowNorm W (U₀ i)` when `U₀ i` is orthogonal to earlier rows. -/
theorem choleskyFactor_diag_eq_weightedRowNorm_of_ortho {W : P → ℝ} (hW : ∀ p, 0 < W p)
    {U₀ : Matrix ι P ℝ} (hU₀ : LinearIndependent ℝ (fun i : ι ↦ U₀ i)) {i : ι}
    (horth : ∀ j < i, weightedRowInner W (U₀ i) (U₀ j) = 0) :
    choleskyFactor ((posDef_massMatrix_iff hW U₀).mpr hU₀) i i = weightedRowNorm W (U₀ i) := by
  obtain ⟨w, hw_mem, hsub_orth, hpiv⟩ :=
    exists_mem_precedingSubspace_choleskyFactor_diag_eq hW hU₀ i
  have hw0 : w = 0 := (weightedRowInner_self_eq_zero_iff hW w).mp <| by
    have h := hsub_orth w hw_mem
    rw [weightedRowInner_sub_left, weightedRowInner_eq_zero_of_mem_span W (U₀ i) horth hw_mem,
      zero_sub, neg_eq_zero] at h; exact h
  rw [hpiv, hw0, sub_zero]

/-- Unique lower-triangular causal expansion matrix $\widehat{S}$ satisfying
$\widehat{S} U_0 = \widehat{U}$ for linearly independent background snapshots `U₀`. -/
noncomputable def causalCoeff {W : P → ℝ} (hW : ∀ p, 0 < W p) {U₀ : Matrix ι P ℝ}
    (hU₀ : LinearIndependent ℝ (fun i : ι ↦ U₀ i)) (U : Matrix ι P ℝ) : Matrix ι ι ℝ :=
  (Matrix.of fun i k ↦
      if k ≤ i then weightedRowInner W (U i) (sequentialOrthonormal hW U₀ k) else 0) *
    (choleskyFactor ((posDef_massMatrix_iff hW U₀).mpr hU₀))⁻¹
theorem causalCoeff_def {W : P → ℝ} (hW : ∀ p, 0 < W p) {U₀ : Matrix ι P ℝ}
    (hU₀ : LinearIndependent ℝ (fun i : ι ↦ U₀ i)) (U : Matrix ι P ℝ) :
    causalCoeff hW hU₀ U = (Matrix.of fun i k ↦
        if k ≤ i then weightedRowInner W (U i) (sequentialOrthonormal hW U₀ k) else 0) *
      (choleskyFactor ((posDef_massMatrix_iff hW U₀).mpr hU₀))⁻¹ := by rfl
theorem isLowerTriangular_causalCoeff {W : P → ℝ} (hW : ∀ p, 0 < W p) {U₀ : Matrix ι P ℝ}
    (hU₀ : LinearIndependent ℝ (fun i : ι ↦ U₀ i)) (U : Matrix ι P ℝ) :
    (causalCoeff hW hU₀ U).IsLowerTriangular :=
  (isLowerTriangular_causalOrthonormal hW U₀ U).mul
    (isPosDiagLowerTriangular_choleskyFactor _).inv.isLowerTriangular
/-- Causal expansion identity $\widehat{S} U_0 = \widehat{U}$. -/
@[simp, grind =] theorem causalCoeff_mul_eq_causalProjection {W : P → ℝ} (hW : ∀ p, 0 < W p)
    {U₀ : Matrix ι P ℝ} (hU₀ : LinearIndependent ℝ (fun i : ι ↦ U₀ i)) (U : Matrix ι P ℝ) :
    causalCoeff hW hU₀ U * U₀ = causalProjection hW U₀ U := by
  let A : Matrix ι ι ℝ := Matrix.of fun i k ↦
    if k ≤ i then weightedRowInner W (U i) (sequentialOrthonormal hW U₀ k) else 0
  have hA : A.IsLowerTriangular := isLowerTriangular_causalOrthonormal hW U₀ U
  rw [causalCoeff_def, Matrix.mul_assoc, ← sequentialOrthonormal_eq_inv_choleskyFactor_mul hW hU₀]
  ext i p; rw [causalProjection_apply]
  refine congr_fun (eq_causalProjectionRow_of_mem_of_orth hW U₀ i (U i) ?_ ?_).symm p
  · rw [← causalSubspace_sequentialOrthonormal_eq hW hU₀ i]
    exact mul_row_mem_causalSubspace_of_isLowerTriangular hA (sequentialOrthonormal hW U₀) i
  · intro z hz
    rw [← causalSubspace_sequentialOrthonormal_eq hW hU₀ i, causalSubspace_def] at hz
    refine weightedRowInner_eq_zero_of_mem_span W _ (fun j (hj : j ≤ i) ↦ ?_) hz
    rw [weightedRowInner_sub_left, mul_row_eq_sum_le_of_isLowerTriangular hA _ i,
      weightedRowInner_sum_left]
    simp_rw [weightedRowInner_smul_left, A, Matrix.of_apply,
      weightedRowInner_sequentialOrthonormal hW hU₀]
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
      (fun hj_not ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) hj_not)]; simp [hj]
theorem eq_causalCoeff_of_mul_eq {W : P → ℝ} (hW : ∀ p, 0 < W p) {U₀ : Matrix ι P ℝ}
    (hU₀ : LinearIndependent ℝ (fun i : ι ↦ U₀ i)) (U : Matrix ι P ℝ) {S : Matrix ι ι ℝ}
    (hS : S * U₀ = causalProjection hW U₀ U) : S = causalCoeff hW hU₀ U :=
  eq_of_mul_eq_of_linearIndependent hU₀
    (hS.trans (causalCoeff_mul_eq_causalProjection hW hU₀ U).symm)
/-- `causalProjection hW U₀ U` is admissible iff every diagonal entry of `causalCoeff hW hU₀ U`
is strictly positive. -/
theorem isAdmissible_causalProjection_iff {W : P → ℝ} (hW : ∀ p, 0 < W p)
    {U₀ : Matrix ι P ℝ} (hU₀ : LinearIndependent ℝ (fun i : ι ↦ U₀ i)) (U : Matrix ι P ℝ) :
    IsAdmissible U₀ (causalProjection hW U₀ U) ↔ ∀ i, 0 < causalCoeff hW hU₀ U i i := by
  refine ⟨fun hAdm i ↦ ?_, fun hpos ↦ isAdmissible_iff.mpr ⟨causalCoeff hW hU₀ U,
      ⟨isLowerTriangular_causalCoeff hW hU₀ U, hpos⟩,
      (causalCoeff_mul_eq_causalProjection hW hU₀ U).symm⟩⟩
  rcases isAdmissible_iff.mp hAdm with ⟨S, hS, hSU⟩
  rw [← eq_causalCoeff_of_mul_eq hW hU₀ U hSU.symm]; exact hS.diag_pos i
/-- Exact diagonal entry formula $\widehat{S}_{ii} = \langle U_i, \bar{u}^0_i \rangle_W /
(L_0)_{ii}$. -/
theorem causalCoeff_diag {W : P → ℝ} (hW : ∀ p, 0 < W p) {U₀ : Matrix ι P ℝ}
    (hU₀ : LinearIndependent ℝ (fun i : ι ↦ U₀ i)) (U : Matrix ι P ℝ) (i : ι) :
    causalCoeff hW hU₀ U i i = weightedRowInner W (U i) (sequentialOrthonormal hW U₀ i) /
      choleskyFactor ((posDef_massMatrix_iff hW U₀).mpr hU₀) i i := by
  let hM₀ := (posDef_massMatrix_iff hW U₀).mpr hU₀
  rw [causalCoeff_def,
    Matrix.mul_apply_diag_of_isLowerTriangular (isLowerTriangular_causalOrthonormal hW U₀ U)
      (isPosDiagLowerTriangular_choleskyFactor hM₀).inv.isLowerTriangular,
    Matrix.of_apply, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
    (isPosDiagLowerTriangular_choleskyFactor hM₀).inv_apply_diag, div_eq_mul_inv]
/-- Perturbative diagonal entry identity
$\widehat{S}_{ii} = 1 + \langle U_i - (U_0)_i, \bar{u}^0_i \rangle_W / (L_0)_{ii}$. -/
theorem causalCoeff_diag_eq_one_add {W : P → ℝ} (hW : ∀ p, 0 < W p) {U₀ : Matrix ι P ℝ}
    (hU₀ : LinearIndependent ℝ (fun i : ι ↦ U₀ i)) (U : Matrix ι P ℝ) (i : ι) :
    causalCoeff hW hU₀ U i i =
      1 + weightedRowInner W (U i - U₀ i) (sequentialOrthonormal hW U₀ i) /
        choleskyFactor ((posDef_massMatrix_iff hW U₀).mpr hU₀) i i := by
  let hM₀ := (posDef_massMatrix_iff hW U₀).mpr hU₀
  have hinner : weightedRowInner W (U i) (sequentialOrthonormal hW U₀ i) = choleskyFactor hM₀ i i +
      weightedRowInner W (U i - U₀ i) (sequentialOrthonormal hW U₀ i) := by
    rw [weightedRowInner_sub_left, ← choleskyFactor_diag_eq_weightedRowInner hW hU₀ i]; ring
  rw [causalCoeff_diag hW hU₀ U i, hinner, add_div, div_self (choleskyFactor_diag_pos hM₀ i).ne']
end PivotsAndCausalCoeff
end StackedAndOrthonormal
end CausalProjectionsAndOrthonormal

/-! ### Diagonal Entry Bounds, Scattered-to-Pivot Ratio, and Asymptotic Positivity -/

section DiagonalPositivity
section MaxScattered
variable {ι P : Type*} [Fintype ι] [Nonempty ι] [Fintype P]
/-- Maximum quadrature-weighted scattered-field row norm $\max_i \|U_i - (U_0)_i\|_W$. -/
noncomputable def maxScatteredRowNorm (W : P → ℝ) (U U₀ : Matrix ι P ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ weightedRowNorm W (U i - U₀ i)
theorem maxScatteredRowNorm_def (W : P → ℝ) (U U₀ : Matrix ι P ℝ) : maxScatteredRowNorm W U U₀ =
    Finset.univ.sup' Finset.univ_nonempty fun i ↦ weightedRowNorm W (U i - U₀ i) := by rfl
theorem weightedRowNorm_sub_le_maxScatteredRowNorm (W : P → ℝ) (U U₀ : Matrix ι P ℝ) (i : ι) :
    weightedRowNorm W (U i - U₀ i) ≤ maxScatteredRowNorm W U U₀ :=
  Finset.le_sup' (fun j ↦ weightedRowNorm W (U j - U₀ j)) (Finset.mem_univ i)
theorem maxScatteredRowNorm_nonneg (W : P → ℝ) (U U₀ : Matrix ι P ℝ) :
    0 ≤ maxScatteredRowNorm W U U₀ :=
  let ⟨i⟩ := ‹Nonempty ι›
  (weightedRowNorm_nonneg W _).trans (weightedRowNorm_sub_le_maxScatteredRowNorm W U U₀ i)
end MaxScattered

section MinPivot
variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
/-- Minimum background Cholesky pivot $\min_i (L_0)_{ii}$ of a positive definite matrix `M₀`. -/
noncomputable def minBackgroundPivot {M₀ : Matrix ι ι ℝ} (hM₀ : M₀.PosDef) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ choleskyFactor hM₀ i i
theorem minBackgroundPivot_def {M₀ : Matrix ι ι ℝ} (hM₀ : M₀.PosDef) : minBackgroundPivot hM₀ =
    Finset.univ.inf' Finset.univ_nonempty fun i ↦ choleskyFactor hM₀ i i := by rfl
theorem minBackgroundPivot_le_choleskyFactor_diag {M₀ : Matrix ι ι ℝ} (hM₀ : M₀.PosDef) (i : ι) :
    minBackgroundPivot hM₀ ≤ choleskyFactor hM₀ i i :=
  Finset.inf'_le (fun j ↦ choleskyFactor hM₀ j j) (Finset.mem_univ i)
/-- Strict positivity of the minimum background Cholesky pivot $\min_i (L_0)_{ii} > 0$. -/
theorem minBackgroundPivot_pos {M₀ : Matrix ι ι ℝ} (hM₀ : M₀.PosDef) :
    0 < minBackgroundPivot hM₀ :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ choleskyFactor_diag_pos hM₀ i
end MinPivot

section FixedProblemBounds
variable {ι P : Type*} [Fintype ι] [LinearOrder ι] [Fintype P] [DecidableEq P]
/-- Row-wise diagonal perturbation bound
$|\widehat{S}_{ii} - 1| \le \|U_i - (U_0)_i\|_W / (L_0)_{ii}$. -/
theorem abs_causalCoeff_diag_sub_one_le_row {W : P → ℝ} (hW : ∀ p, 0 < W p)
    {U₀ : Matrix ι P ℝ} (hU₀ : LinearIndependent ℝ (fun i : ι ↦ U₀ i))
    (U : Matrix ι P ℝ) (i : ι) :
    |causalCoeff hW hU₀ U i i - 1| ≤ weightedRowNorm W (U i - U₀ i) /
      choleskyFactor ((posDef_massMatrix_iff hW U₀).mpr hU₀) i i := by
  let hM₀ := (posDef_massMatrix_iff hW U₀).mpr hU₀
  have hpiv_pos : 0 < choleskyFactor hM₀ i i := choleskyFactor_diag_pos hM₀ i
  have hsub : causalCoeff hW hU₀ U i i - 1 =
      weightedRowInner W (U i - U₀ i) (sequentialOrthonormal hW U₀ i) /
        choleskyFactor hM₀ i i := by rw [causalCoeff_diag_eq_one_add hW hU₀ U i]; ring
  rw [hsub, abs_div, abs_of_pos hpiv_pos]; refine div_le_div_of_nonneg_right ?_ hpiv_pos.le
  simpa only [weightedRowNorm_sequentialOrthonormal hW hU₀ i, mul_one] using
    abs_weightedRowInner_le (fun p ↦ (hW p).le) (U i - U₀ i) (sequentialOrthonormal hW U₀ i)

/-- Scattered-field-to-pivot ratio $r = (\max_i \|U_i - (U_0)_i\|_W) / (\min_i (L_0)_{ii})$. -/
noncomputable def scatteredToPivotRatio [Nonempty ι] {W : P → ℝ} (hW : ∀ p, 0 < W p)
    {U₀ : Matrix ι P ℝ} (hU₀ : LinearIndependent ℝ (fun i : ι ↦ U₀ i)) (U : Matrix ι P ℝ) : ℝ :=
  maxScatteredRowNorm W U U₀ / minBackgroundPivot ((posDef_massMatrix_iff hW U₀).mpr hU₀)
theorem scatteredToPivotRatio_def [Nonempty ι] {W : P → ℝ} (hW : ∀ p, 0 < W p)
    {U₀ : Matrix ι P ℝ} (hU₀ : LinearIndependent ℝ (fun i : ι ↦ U₀ i)) (U : Matrix ι P ℝ) :
    scatteredToPivotRatio hW hU₀ U = maxScatteredRowNorm W U U₀ /
      minBackgroundPivot ((posDef_massMatrix_iff hW U₀).mpr hU₀) := by rfl
theorem scatteredToPivotRatio_nonneg [Nonempty ι] {W : P → ℝ} (hW : ∀ p, 0 < W p)
    {U₀ : Matrix ι P ℝ} (hU₀ : LinearIndependent ℝ (fun i : ι ↦ U₀ i)) (U : Matrix ι P ℝ) :
    0 ≤ scatteredToPivotRatio hW hU₀ U :=
  div_nonneg (maxScatteredRowNorm_nonneg W U U₀) (minBackgroundPivot_pos _).le
/-- Uniform diagonal perturbation bound $|\widehat{S}_{ii} - 1| \le r$. -/
theorem abs_causalCoeff_diag_sub_one_le [Nonempty ι] {W : P → ℝ} (hW : ∀ p, 0 < W p)
    {U₀ : Matrix ι P ℝ} (hU₀ : LinearIndependent ℝ (fun i : ι ↦ U₀ i))
    (U : Matrix ι P ℝ) (i : ι) :
    |causalCoeff hW hU₀ U i i - 1| ≤ scatteredToPivotRatio hW hU₀ U := by
  let hM₀ := (posDef_massMatrix_iff hW U₀).mpr hU₀
  refine (abs_causalCoeff_diag_sub_one_le_row hW hU₀ U i).trans ?_
  rw [scatteredToPivotRatio_def]
  exact div_le_div₀ (maxScatteredRowNorm_nonneg W U U₀)
    (weightedRowNorm_sub_le_maxScatteredRowNorm W U U₀ i)
    (minBackgroundPivot_pos hM₀) (minBackgroundPivot_le_choleskyFactor_diag hM₀ i)
/-- Whenever `scatteredToPivotRatio hW hU₀ U < 1`, all diagonal entries of `causalCoeff hW hU₀ U`
are strictly positive and `causalProjection hW U₀ U` is admissible. -/
theorem isAdmissible_causalProjection_of_scatteredToPivotRatio_lt_one [Nonempty ι]
    {W : P → ℝ} (hW : ∀ p, 0 < W p) {U₀ : Matrix ι P ℝ}
    (hU₀ : LinearIndependent ℝ (fun i : ι ↦ U₀ i)) (U : Matrix ι P ℝ)
    (hr : scatteredToPivotRatio hW hU₀ U < 1) :
    (∀ i, 0 < causalCoeff hW hU₀ U i i) ∧ IsAdmissible U₀ (causalProjection hW U₀ U) := by
  have hpos : ∀ i, 0 < causalCoeff hW hU₀ U i i := fun i ↦ by
    linarith [(abs_lt.mp ((abs_causalCoeff_diag_sub_one_le hW hU₀ U i).trans_lt hr)).1]
  exact ⟨hpos, (isAdmissible_causalProjection_iff hW hU₀ U).mpr hpos⟩
end FixedProblemBounds

/-- **Positivity of the diagonal entries**: for any family of problems indexed by `τ : Τ` along a
filter `l` with `scatteredToPivotRatio → 0`, `|\widehat{S}_{ii}(τ) - 1| ≤ r(τ)` holds for all `τ`
and `i`, and eventually along `l` all diagonal entries of `causalCoeff` are strictly positive and
`causalProjection` is admissible. -/
theorem lem_positivity {Τ : Type*} {l : Filter Τ} {ι : Τ → Type*} {P : Τ → Type*}
    [∀ τ, Fintype (ι τ)] [∀ τ, LinearOrder (ι τ)] [∀ τ, Nonempty (ι τ)]
    [∀ τ, Fintype (P τ)] [∀ τ, DecidableEq (P τ)]
    {W : ∀ τ, P τ → ℝ} (hW : ∀ τ p, 0 < W τ p) (U U₀ : ∀ τ, Matrix (ι τ) (P τ) ℝ)
    (hU₀ : ∀ τ, LinearIndependent ℝ (fun i : ι τ ↦ U₀ τ i))
    (hr : Filter.Tendsto (fun τ ↦ scatteredToPivotRatio (hW τ) (hU₀ τ) (U τ)) l (nhds 0)) :
    (∀ τ i, |causalCoeff (hW τ) (hU₀ τ) (U τ) i i - 1| ≤
        scatteredToPivotRatio (hW τ) (hU₀ τ) (U τ)) ∧
      ∀ᶠ τ in l, (∀ i, 0 < causalCoeff (hW τ) (hU₀ τ) (U τ) i i) ∧
        IsAdmissible (U₀ τ) (causalProjection (hW τ) (U₀ τ) (U τ)) :=
  ⟨fun τ i ↦ abs_causalCoeff_diag_sub_one_le (hW τ) (hU₀ τ) (U τ) i,
    (hr.eventually (Iio_mem_nhds zero_lt_one)).mono fun τ hτ ↦
      isAdmissible_causalProjection_of_scatteredToPivotRatio_lt_one (hW τ) (hU₀ τ) (U τ) hτ⟩

/-- Specialization of `lem_positivity` to real parameters `τ → 0⁺`
(`nhdsWithin 0 (Set.Ioi 0)`). -/
theorem lem_positivity_nhdsWithin_zero {ι : ℝ → Type*} {P : ℝ → Type*}
    [∀ τ, Fintype (ι τ)] [∀ τ, LinearOrder (ι τ)] [∀ τ, Nonempty (ι τ)]
    [∀ τ, Fintype (P τ)] [∀ τ, DecidableEq (P τ)]
    {W : ∀ τ, P τ → ℝ} (hW : ∀ τ p, 0 < W τ p) (U U₀ : ∀ τ, Matrix (ι τ) (P τ) ℝ)
    (hU₀ : ∀ τ, LinearIndependent ℝ (fun i : ι τ ↦ U₀ τ i))
    (hr : Filter.Tendsto (fun τ ↦ scatteredToPivotRatio (hW τ) (hU₀ τ) (U τ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    (∀ τ i, |causalCoeff (hW τ) (hU₀ τ) (U τ) i i - 1| ≤
        scatteredToPivotRatio (hW τ) (hU₀ τ) (U τ)) ∧
      ∀ᶠ τ in nhdsWithin 0 (Set.Ioi 0), (∀ i, 0 < causalCoeff (hW τ) (hU₀ τ) (U τ) i i) ∧
        IsAdmissible (U₀ τ) (causalProjection (hW τ) (U₀ τ) (U τ)) :=
  lem_positivity hW U U₀ hU₀ hr
end DiagonalPositivity
end Papers.arxiv_2608_04989
