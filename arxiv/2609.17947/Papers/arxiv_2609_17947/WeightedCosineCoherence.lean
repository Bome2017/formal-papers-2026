module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Loe, Longxiu Huang, Deanna Needell,
   "A Geometric View of Adaptive Cross Approximation via Exterior Algebra", arXiv:2609.17947,
   https://arxiv.org/abs/2609.17947. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2609_17947.PositiveSemidefinite
public import Papers.arxiv_2609_17947.RankOneAndAlgorithms
public import Papers.arxiv_2609_17947.WeightedExterior

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Weighted Cosine Coherence and Cosine-Squared Pivot Sampling

This module develops the relationship between the Frobenius norm of the singular-value-weighted
cosine matrix `C_Σ(U, V)`, singular-vector coherence, orthogonal frame stationarity, and
cosine-squared randomized rank-one pivot sampling.

## Main declarations

- `weightedCosMatrix`: matrix `C_Σ(U, V)` of weighted cosines `cos ∠_σ(u_i, v_j)` between
  rows of orthogonal matrices `U` and `V`.
- `effSpectralDim`: effective spectral dimension `‖σ‖₁^2 / ‖σ‖₂^2`.
- `frobeniusNormSq_weightedCosMatrix_one_left`: identity-frame identity `‖C_Σ(I, U)‖_F^2 = n`.
- `frobeniusNormSq_weightedCosMatrix_hadamard`: Hadamard-frame formula
  `‖C_Σ(H, H)‖_F^2 = n^2 / γ`.
- `frobeniusNormSq_weightedCosMatrix_ge_of_incoherent`: incoherence lower bound
  `‖C_Σ(U, V)‖_F^2 ≥ (μ^4 γ)⁻¹`.
- `n_le_frobeniusNormSq_weightedCosMatrix_self`, `frobeniusNormSq_weightedCosMatrix_one_eq`,
  `hasDerivAt_frobeniusNormSq_weightedCosMatrix_of_skew_tangent`,
  `hasDerivAt_frobeniusNormSq_exp_skew_hadamard`: global minimum `n` at `U = I` and
  orthogonal-group stationarity at Hadamard frames `H`.
- `cosineSamplingProb`, `cosineSamplingPMF`,
  `sum_cosineSamplingProb_mul_rankOneResidual_sq_le`,
  `sum_cosineSamplingProb_mul_frobeniusNormSq_rankOneResidual_le`:
  cosine-squared pivot distribution and expected entrywise/Frobenius rank-one residual bounds.
- `hadamardTwo`, `exists_hadamard_stationarity_witness`: explicit `2 × 2` Hadamard non-vacuity
  witness for the Hadamard-frame formula and orthogonal-group stationarity.

## Source correspondence

Formalizes Appendix A (`apx:cosine_vs_coherence`, including `prop:cos-identity-frame`,
`prop:avg_cos_hadamard`, `prop:avg_cos_incoh`, `thm:min_max_weighted_cos_sym`,
`prop:cosine-sampling-entry`, and `corr:cosine-sampling-incoherent`) of `arXiv:2609.17947` under
standard Lean axioms. Note that the global Hadamard maximization bound `‖C_Σ(U, V)‖_F^2 ≤ n^2 / γ`
is stated in the source only as an unproven numerical conjecture and is omitted here.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_17947

open scoped BigOperators Matrix
open MeasureTheory

public section

section Definitions

/-- Matrix `C_Σ(U, V)` of pairwise singular-value-weighted cosines between the rows of `U` and
the rows of `V`. -/
@[expose] noncomputable def weightedCosMatrix {n : ℕ} (σ : Fin n → ℝ)
    (U V : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ weightedCos σ (U i) (V j)

theorem weightedCosMatrix_def {n : ℕ} (σ : Fin n → ℝ)
    (U V : Matrix (Fin n) (Fin n) ℝ) :
    weightedCosMatrix σ U V = Matrix.of fun i j ↦ weightedCos σ (U i) (V j) := rfl

@[simp]
theorem weightedCosMatrix_apply {n : ℕ} (σ : Fin n → ℝ)
    (U V : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    weightedCosMatrix σ U V i j = weightedCos σ (U i) (V j) := rfl

theorem weightedCosMatrix_transpose {n : ℕ} (σ : Fin n → ℝ)
    (U V : Matrix (Fin n) (Fin n) ℝ) :
    (weightedCosMatrix σ U V)ᵀ = weightedCosMatrix σ V U := by
  ext i j
  simp [weightedCos_comm]

theorem frobeniusNormSq_transpose {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusNormSq Mᵀ = frobeniusNormSq M := by
  rw [frobeniusNormSq_def, frobeniusNormSq_def, Finset.sum_comm]
  rfl

theorem frobeniusNormSq_eq_trace_mul_transpose {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusNormSq M = (M * Mᵀ).trace := by
  rw [frobeniusNormSq_def, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.mul_apply, sq]

theorem frobeniusNormSq_eq_trace_transpose_mul {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusNormSq M = (Mᵀ * M).trace := by
  rw [← frobeniusNormSq_transpose, frobeniusNormSq_eq_trace_mul_transpose,
    Matrix.transpose_transpose]

theorem frobeniusNormSq_mul_orthogonal_left {n m : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusNormSq (U * A) = frobeniusNormSq A := by
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU
  rw [frobeniusNormSq_eq_trace_transpose_mul, frobeniusNormSq_eq_trace_transpose_mul,
    Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U A, hUtU, Matrix.one_mul]

theorem frobeniusNormSq_mul_orthogonal_right {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (V : Matrix (Fin m) (Fin m) ℝ) (hV : V ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    frobeniusNormSq (A * Vᵀ) = frobeniusNormSq A := by
  rw [← frobeniusNormSq_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
    frobeniusNormSq_mul_orthogonal_left V hV, frobeniusNormSq_transpose]

theorem frobeniusNormSq_diagonal {n : ℕ} (σ : Fin n → ℝ) :
    frobeniusNormSq (Matrix.diagonal σ) = ∑ q : Fin n, σ q ^ 2 := by
  rw [frobeniusNormSq_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.diagonal_apply]

theorem frobeniusNormSq_mul_diagonal_mul_transpose {n : ℕ} (σ : Fin n → ℝ)
    (U V : Matrix (Fin n) (Fin n) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    frobeniusNormSq (U * Matrix.diagonal σ * Vᵀ) = ∑ q : Fin n, σ q ^ 2 := by
  rw [frobeniusNormSq_mul_orthogonal_right _ V hV, frobeniusNormSq_mul_orthogonal_left U hU,
    frobeniusNormSq_diagonal]

/-- Effective spectral dimension `γ = (∑ q, |σ q|)^2 / (∑ q, σ q ^ 2)`. -/
@[expose] noncomputable def effSpectralDim {n : ℕ} (σ : Fin n → ℝ) : ℝ :=
  (∑ q : Fin n, |σ q|) ^ 2 / ∑ q : Fin n, σ q ^ 2

theorem effSpectralDim_def {n : ℕ} (σ : Fin n → ℝ) :
    effSpectralDim σ = (∑ q : Fin n, |σ q|) ^ 2 / ∑ q : Fin n, σ q ^ 2 := rfl

theorem effSpectralDim_eq_of_nonneg {n : ℕ} {σ : Fin n → ℝ} (hσ : ∀ q, 0 ≤ σ q) :
    effSpectralDim σ = (∑ q : Fin n, σ q) ^ 2 / ∑ q : Fin n, σ q ^ 2 := by
  rw [effSpectralDim_def]
  congr 2
  exact Finset.sum_congr rfl fun q _ ↦ abs_of_nonneg (hσ q)

theorem sum_sq_le_sq_sum_of_nonneg {n : ℕ} {σ : Fin n → ℝ} (hσ : ∀ q, 0 ≤ σ q) :
    (∑ q : Fin n, σ q ^ 2) ≤ (∑ q : Fin n, σ q) ^ 2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  rw [sq, Finset.mul_sum]
  exact Finset.single_le_sum (fun p _ ↦ mul_nonneg (hσ q) (hσ p)) (Finset.mem_univ q)

theorem one_le_effSpectralDim {n : ℕ} (hn : 0 < n) {σ : Fin n → ℝ} (hσ : ∀ q, 0 < σ q) :
    1 ≤ effSpectralDim σ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hden : 0 < ∑ q : Fin n, σ q ^ 2 :=
    Finset.sum_pos (fun q _ ↦ sq_pos_of_pos (hσ q)) Finset.univ_nonempty
  rw [effSpectralDim_eq_of_nonneg fun q ↦ (hσ q).le, one_le_div hden]
  exact sum_sq_le_sq_sum_of_nonneg fun q ↦ (hσ q).le

theorem effSpectralDim_pos {n : ℕ} (hn : 0 < n) {σ : Fin n → ℝ} (hσ : ∀ q, 0 < σ q) :
    0 < effSpectralDim σ :=
  lt_of_lt_of_le zero_lt_one (one_le_effSpectralDim hn hσ)

theorem effSpectralDim_le {n : ℕ} (σ : Fin n → ℝ) :
    effSpectralDim σ ≤ n := by
  rw [effSpectralDim_def]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ ↦ (1 : ℝ)) (fun q ↦ |σ q|)
  have hcs' : (∑ q : Fin n, |σ q|) ^ 2 ≤ (n : ℝ) * ∑ q : Fin n, σ q ^ 2 := by
    simpa [sq_abs] using hcs
  have hden : 0 ≤ ∑ q : Fin n, σ q ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hden with h0 | hpos
  · rw [← h0, div_zero]
    positivity
  · exact (div_le_iff₀ hpos).mpr hcs'

end Definitions

section OrthogonalFrameHelpers

theorem row_sum_sq_eq_one_of_mem_orthogonalGroup {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (i : Fin n) :
    (∑ q : Fin n, U i q ^ 2) = 1 := by
  have hUt : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hU
  have hii := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i i) hUt
  simpa [Matrix.mul_apply, sq] using hii

theorem weightedNormSq_pos_of_mem_orthogonalGroup {n : ℕ} {σ : Fin n → ℝ}
    (hσ : ∀ q, 0 < σ q) {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (i : Fin n) :
    0 < weightedNormSq σ (U i) := by
  rw [weightedNormSq_eq_sum]
  have hsum : (∑ q : Fin n, U i q ^ 2) = 1 := row_sum_sq_eq_one_of_mem_orthogonalGroup hU i
  have hex : ∃ q : Fin n, U i q ^ 2 ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : (∑ q : Fin n, U i q ^ 2) = 0 := Finset.sum_eq_zero fun q _ ↦ h q
    linarith
  obtain ⟨q₀, hq₀⟩ := hex
  have hq₀_pos : 0 < σ q₀ * U i q₀ ^ 2 :=
    mul_pos (hσ q₀) (lt_of_le_of_ne (sq_nonneg _) hq₀.symm)
  exact Finset.sum_pos' (fun q _ ↦ mul_nonneg (hσ q).le (sq_nonneg _))
    ⟨q₀, Finset.mem_univ q₀, hq₀_pos⟩

theorem weightedNorm_pos_of_mem_orthogonalGroup {n : ℕ} {σ : Fin n → ℝ}
    (hσ : ∀ q, 0 < σ q) {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (i : Fin n) :
    0 < weightedNorm σ (U i) := by
  rw [weightedNorm_def]
  exact Real.sqrt_pos.mpr (weightedNormSq_pos_of_mem_orthogonalGroup hσ hU i)

theorem weightedNorm_ne_zero_of_mem_orthogonalGroup {n : ℕ} {σ : Fin n → ℝ}
    (hσ : ∀ q, 0 < σ q) {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (i : Fin n) :
    weightedNorm σ (U i) ≠ 0 :=
  (weightedNorm_pos_of_mem_orthogonalGroup hσ hU i).ne'

theorem weightedCos_sq_eq_weightedInner_sq_div {r : ℕ} {σ : Fin r → ℝ}
    (hσ : ∀ q, 0 ≤ σ q) (x y : Fin r → ℝ) :
    weightedCos σ x y ^ 2 =
      weightedInner σ x y ^ 2 / (weightedNormSq σ x * weightedNormSq σ y) := by
  rw [weightedCos_def, div_pow, mul_pow, weightedNorm_sq hσ x, weightedNorm_sq hσ y]

theorem crossMul_diagonal_mul_transpose_apply {n : ℕ} (σ : Fin n → ℝ)
    (U V : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (U * Matrix.diagonal σ * Vᵀ) i j = weightedInner σ (U i) (V j) := by
  rw [Matrix.mul_apply, weightedInner_def]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply]
  ring

theorem inv_n_le_sq_of_incoherent {n : ℕ} (hn : 0 < n) {U : Matrix (Fin n) (Fin n) ℝ}
    (hU_orth : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) {μ : ℝ}
    (hU : ∀ i q, |U i q| ≤ μ) :
    (n : ℝ)⁻¹ ≤ μ ^ 2 := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hsum := row_sum_sq_eq_one_of_mem_orthogonalGroup hU_orth i₀
  have hle : (∑ q : Fin n, U i₀ q ^ 2) ≤ (n : ℝ) * μ ^ 2 := by
    calc
      (∑ q : Fin n, U i₀ q ^ 2) = ∑ q : Fin n, |U i₀ q| ^ 2 := by
          refine Finset.sum_congr rfl fun q _ ↦ (sq_abs _).symm
      _ ≤ ∑ _q : Fin n, μ ^ 2 := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          exact pow_le_pow_left₀ (abs_nonneg _) (hU i₀ q) 2
      _ = (n : ℝ) * μ ^ 2 := by simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [inv_le_iff_one_le_mul₀ hn_pos]
  linarith

theorem pos_of_incoherent {n : ℕ} (hn : 0 < n) {U : Matrix (Fin n) (Fin n) ℝ}
    (hU_orth : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) {μ : ℝ}
    (hU : ∀ i q, |U i q| ≤ μ) :
    0 < μ := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hnn : 0 ≤ μ := (abs_nonneg (U i₀ i₀)).trans (hU i₀ i₀)
  have hsq : 0 < μ ^ 2 :=
    lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr hn)) (inv_n_le_sq_of_incoherent hn hU_orth hU)
  exact lt_of_le_of_ne hnn (by rintro rfl; norm_num at hsq)

end OrthogonalFrameHelpers

section CoherenceBounds

/-- Proposition `prop:cos-identity-frame`: for every orthogonal matrix `U ∈ O(n)` and strictly
positive singular values `σ`, `‖C_Σ(I, U)‖_F^2 = n`. -/
theorem frobeniusNormSq_weightedCosMatrix_one_left {n : ℕ} (σ : Fin n → ℝ) (hσ : ∀ q, 0 < σ q)
    (U : Matrix (Fin n) (Fin n) ℝ) (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    frobeniusNormSq (weightedCosMatrix σ 1 U) = n := by
  rw [frobeniusNormSq_def, Finset.sum_comm]
  have hcol : ∀ j : Fin n, (∑ i : Fin n, weightedCosMatrix σ 1 U i j ^ 2) = 1 := by
    intro j
    have hnormU : weightedNormSq σ (U j) ≠ 0 :=
      (weightedNormSq_pos_of_mem_orthogonalGroup hσ hU j).ne'
    have hterm : ∀ i : Fin n,
        weightedCosMatrix σ 1 U i j ^ 2 = σ i * U j i ^ 2 / weightedNormSq σ (U j) := by
      intro i
      rw [weightedCosMatrix_apply, weightedCos_sq_eq_weightedInner_sq_div fun q ↦ (hσ q).le]
      have hinner : weightedInner σ ((1 : Matrix (Fin n) (Fin n) ℝ) i) (U j) = σ i * U j i := by
        rw [weightedInner_def]
        simp [Matrix.one_apply]
      have hnorm1 : weightedNormSq σ ((1 : Matrix (Fin n) (Fin n) ℝ) i) = σ i := by
        rw [weightedNormSq_eq_sum]
        simp [Matrix.one_apply]
      rw [hinner, hnorm1]
      have hσi : σ i ≠ 0 := (hσ i).ne'
      field_simp
    simp_rw [hterm]
    rw [← Finset.sum_div, ← weightedNormSq_eq_sum, div_self hnormU]
  simp_rw [hcol]
  simp

theorem frobeniusNormSq_weightedCosMatrix_one_right {n : ℕ} (σ : Fin n → ℝ) (hσ : ∀ q, 0 < σ q)
    (U : Matrix (Fin n) (Fin n) ℝ) (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    frobeniusNormSq (weightedCosMatrix σ U 1) = n := by
  rw [← frobeniusNormSq_transpose, weightedCosMatrix_transpose]
  exact frobeniusNormSq_weightedCosMatrix_one_left σ hσ U hU

theorem weightedNormSq_hadamard_row {n : ℕ} (σ : Fin n → ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH_entry : ∀ i q, |H i q| = (Real.sqrt n)⁻¹) (i : Fin n) :
    weightedNormSq σ (H i) = (∑ q : Fin n, σ q) / n := by
  rw [weightedNormSq_eq_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hsq : H i q ^ 2 = (n : ℝ)⁻¹ := by
    rw [← sq_abs, hH_entry i q, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [hsq]

/-- Proposition `prop:avg_cos_hadamard`: for an orthogonally scaled Hadamard matrix `H ∈ O(n)`
with `|H_{iq}| = n^{-1/2}`, `‖C_Σ(H, H)‖_F^2 = n^2 / γ`. -/
theorem frobeniusNormSq_weightedCosMatrix_hadamard {n : ℕ} (hn : 0 < n) (σ : Fin n → ℝ)
    (hσ : ∀ q, 0 < σ q) (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hH_entry : ∀ i q, |H i q| = (Real.sqrt n)⁻¹) :
    frobeniusNormSq (weightedCosMatrix σ H H) = (n : ℝ) ^ 2 / effSpectralDim σ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hsum_pos : 0 < ∑ q : Fin n, σ q := Finset.sum_pos (fun q _ ↦ hσ q) Finset.univ_nonempty
  have hsum_sq_pos : 0 < ∑ q : Fin n, σ q ^ 2 :=
    Finset.sum_pos (fun q _ ↦ sq_pos_of_pos (hσ q)) Finset.univ_nonempty
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hf : frobeniusNormSq (weightedCosMatrix σ H H) =
      (∑ i : Fin n, ∑ j : Fin n, weightedInner σ (H i) (H j) ^ 2) /
        (((∑ q : Fin n, σ q) / n) ^ 2) := by
    rw [frobeniusNormSq_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [weightedCosMatrix_apply, weightedCos_sq_eq_weightedInner_sq_div fun q ↦ (hσ q).le,
      weightedNormSq_hadamard_row σ hH_entry i,
      weightedNormSq_hadamard_row σ hH_entry j, ← sq]
  have hinner_sum : (∑ i : Fin n, ∑ j : Fin n, weightedInner σ (H i) (H j) ^ 2) =
      ∑ q : Fin n, σ q ^ 2 := by
    have hmat : (∑ i : Fin n, ∑ j : Fin n, weightedInner σ (H i) (H j) ^ 2) =
        frobeniusNormSq (H * Matrix.diagonal σ * Hᵀ) := by
      rw [frobeniusNormSq_def]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [crossMul_diagonal_mul_transpose_apply]
    rw [hmat, frobeniusNormSq_mul_diagonal_mul_transpose σ H H hH hH]
  rw [hf, hinner_sum, effSpectralDim_eq_of_nonneg fun q ↦ (hσ q).le]
  field_simp

theorem frobeniusNormSq_weightedCosMatrix_hadamard_eq_mul_div {n : ℕ} (hn : 0 < n) (σ : Fin n → ℝ)
    (hσ : ∀ q, 0 < σ q) (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hH_entry : ∀ i q, |H i q| = (Real.sqrt n)⁻¹) :
    frobeniusNormSq (weightedCosMatrix σ H H) =
      (n : ℝ) ^ 2 * (∑ q : Fin n, σ q ^ 2) / (∑ q : Fin n, σ q) ^ 2 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hsum_pos : 0 < ∑ q : Fin n, σ q := Finset.sum_pos (fun q _ ↦ hσ q) Finset.univ_nonempty
  have hsum_sq_pos : 0 < ∑ q : Fin n, σ q ^ 2 :=
    Finset.sum_pos (fun q _ ↦ sq_pos_of_pos (hσ q)) Finset.univ_nonempty
  rw [frobeniusNormSq_weightedCosMatrix_hadamard hn σ hσ H hH hH_entry,
    effSpectralDim_eq_of_nonneg fun q ↦ (hσ q).le]
  field_simp

theorem weightedNormSq_le_sq_mul_sum_of_incoherent {n : ℕ} {σ : Fin n → ℝ}
    (hσ : ∀ q, 0 ≤ σ q) {U : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ}
    (hU : ∀ i q, |U i q| ≤ μ) (i : Fin n) :
    weightedNormSq σ (U i) ≤ μ ^ 2 * ∑ q : Fin n, σ q := by
  rw [weightedNormSq_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  have hsq : U i q ^ 2 ≤ μ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hU i q) 2
  calc
    σ q * U i q ^ 2 ≤ σ q * μ ^ 2 := mul_le_mul_of_nonneg_left hsq (hσ q)
    _ = μ ^ 2 * σ q := mul_comm _ _

/-- Proposition `prop:avg_cos_incoh`: if `U, V ∈ O(n)` are `μ`-incoherent in the entrywise sense,
then `‖C_Σ(U, V)‖_F^2 ≥ (μ^4 γ)⁻¹`. -/
theorem frobeniusNormSq_weightedCosMatrix_ge_of_incoherent {n : ℕ} (hn : 0 < n) (σ : Fin n → ℝ)
    (hσ : ∀ q, 0 < σ q) (U V : Matrix (Fin n) (Fin n) ℝ)
    (hU_orth : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hV_orth : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) {μ : ℝ}
    (hU : ∀ i q, |U i q| ≤ μ) (hV : ∀ j q, |V j q| ≤ μ) :
    (μ ^ 4 * effSpectralDim σ)⁻¹ ≤ frobeniusNormSq (weightedCosMatrix σ U V) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hμ : 0 < μ := pos_of_incoherent hn hU_orth hU
  have hsum_pos : 0 < ∑ q : Fin n, σ q := Finset.sum_pos (fun q _ ↦ hσ q) Finset.univ_nonempty
  have hsum_sq_pos : 0 < ∑ q : Fin n, σ q ^ 2 :=
    Finset.sum_pos (fun q _ ↦ sq_pos_of_pos (hσ q)) Finset.univ_nonempty
  have hden_pos : 0 < μ ^ 4 * (∑ q : Fin n, σ q) ^ 2 := by positivity
  have hterm : ∀ i j : Fin n,
      weightedInner σ (U i) (V j) ^ 2 / (μ ^ 4 * (∑ q : Fin n, σ q) ^ 2) ≤
        weightedCosMatrix σ U V i j ^ 2 := by
    intro i j
    rw [weightedCosMatrix_apply, weightedCos_sq_eq_weightedInner_sq_div fun q ↦ (hσ q).le]
    have hui_pos : 0 < weightedNormSq σ (U i) :=
      weightedNormSq_pos_of_mem_orthogonalGroup hσ hU_orth i
    have hvj_pos : 0 < weightedNormSq σ (V j) :=
      weightedNormSq_pos_of_mem_orthogonalGroup hσ hV_orth j
    have hprod_pos : 0 < weightedNormSq σ (U i) * weightedNormSq σ (V j) :=
      mul_pos hui_pos hvj_pos
    have hprod_le : weightedNormSq σ (U i) * weightedNormSq σ (V j) ≤
        μ ^ 4 * (∑ q : Fin n, σ q) ^ 2 := by
      have hu_le := weightedNormSq_le_sq_mul_sum_of_incoherent (fun q ↦ (hσ q).le) hU i
      have hv_le := weightedNormSq_le_sq_mul_sum_of_incoherent (fun q ↦ (hσ q).le) hV j
      calc
        weightedNormSq σ (U i) * weightedNormSq σ (V j)
            ≤ (μ ^ 2 * ∑ q : Fin n, σ q) * (μ ^ 2 * ∑ q : Fin n, σ q) :=
              mul_le_mul hu_le hv_le hvj_pos.le (by positivity)
        _ = μ ^ 4 * (∑ q : Fin n, σ q) ^ 2 := by ring
    exact div_le_div_of_nonneg_left (sq_nonneg _) hprod_pos hprod_le
  have hsum_le :
      (∑ i : Fin n, ∑ j : Fin n, weightedInner σ (U i) (V j) ^ 2) /
          (μ ^ 4 * (∑ q : Fin n, σ q) ^ 2) ≤
        frobeniusNormSq (weightedCosMatrix σ U V) := by
    rw [frobeniusNormSq_def, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun j _ ↦ hterm i j
  have hinner_sum : (∑ i : Fin n, ∑ j : Fin n, weightedInner σ (U i) (V j) ^ 2) =
      ∑ q : Fin n, σ q ^ 2 := by
    have hmat : (∑ i : Fin n, ∑ j : Fin n, weightedInner σ (U i) (V j) ^ 2) =
        frobeniusNormSq (U * Matrix.diagonal σ * Vᵀ) := by
      rw [frobeniusNormSq_def]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [crossMul_diagonal_mul_transpose_apply]
    rw [hmat, frobeniusNormSq_mul_diagonal_mul_transpose σ U V hU_orth hV_orth]
  have heq : (μ ^ 4 * effSpectralDim σ)⁻¹ =
      (∑ q : Fin n, σ q ^ 2) / (μ ^ 4 * (∑ q : Fin n, σ q) ^ 2) := by
    rw [effSpectralDim_eq_of_nonneg fun q ↦ (hσ q).le]
    field_simp
  rw [heq, ← hinner_sum]
  exact hsum_le

theorem frobeniusNormSq_weightedCosMatrix_ge_of_incoherent' {n : ℕ} (hn : 0 < n) (σ : Fin n → ℝ)
    (hσ : ∀ q, 0 < σ q) (U V : Matrix (Fin n) (Fin n) ℝ)
    (hU_orth : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hV_orth : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) {μ : ℝ}
    (hU : ∀ i q, |U i q| ≤ μ) (hV : ∀ j q, |V j q| ≤ μ) :
    (∑ q : Fin n, σ q ^ 2) / (μ ^ 4 * (∑ q : Fin n, σ q) ^ 2) ≤
      frobeniusNormSq (weightedCosMatrix σ U V) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hμ : 0 < μ := pos_of_incoherent hn hU_orth hU
  have hsum_pos : 0 < ∑ q : Fin n, σ q := Finset.sum_pos (fun q _ ↦ hσ q) Finset.univ_nonempty
  have hsum_sq_pos : 0 < ∑ q : Fin n, σ q ^ 2 :=
    Finset.sum_pos (fun q _ ↦ sq_pos_of_pos (hσ q)) Finset.univ_nonempty
  have h := frobeniusNormSq_weightedCosMatrix_ge_of_incoherent hn σ hσ U V hU_orth hV_orth hU hV
  have heq : (μ ^ 4 * effSpectralDim σ)⁻¹ =
      (∑ q : Fin n, σ q ^ 2) / (μ ^ 4 * (∑ q : Fin n, σ q) ^ 2) := by
    rw [effSpectralDim_eq_of_nonneg fun q ↦ (hσ q).le]
    field_simp
  rwa [← heq]

end CoherenceBounds

section Stationarity

/-- First part of Theorem `thm:min_max_weighted_cos_sym`: for every `U ∈ O(n)`,
`‖C_Σ(U, U)‖_F^2 ≥ n`. -/
theorem n_le_frobeniusNormSq_weightedCosMatrix_self {n : ℕ} (σ : Fin n → ℝ) (hσ : ∀ q, 0 < σ q)
    (U : Matrix (Fin n) (Fin n) ℝ) (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    (n : ℝ) ≤ frobeniusNormSq (weightedCosMatrix σ U U) := by
  rw [frobeniusNormSq_def]
  have hrow : ∀ i : Fin n, (1 : ℝ) ≤ ∑ j : Fin n, weightedCosMatrix σ U U i j ^ 2 := by
    intro i
    have hdiag : weightedCosMatrix σ U U i i ^ 2 = 1 := by
      rw [weightedCosMatrix_apply,
        weightedCos_self (fun q ↦ (hσ q).le)
          (weightedNorm_ne_zero_of_mem_orthogonalGroup hσ hU i),
        one_pow]
    rw [← hdiag]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  calc
    (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, weightedCosMatrix σ U U i j ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hrow i

/-- Equality attainment in Theorem `thm:min_max_weighted_cos_sym`: `‖C_Σ(I, I)‖_F^2 = n`. -/
theorem frobeniusNormSq_weightedCosMatrix_one_eq {n : ℕ} (σ : Fin n → ℝ) (hσ : ∀ q, 0 < σ q) :
    frobeniusNormSq (weightedCosMatrix σ 1 1) = n :=
  frobeniusNormSq_weightedCosMatrix_one_left σ hσ 1 (Submonoid.one_mem _)

private lemma frobeniusNormSq_weightedCosMatrix_self_eq_sum_div {n : ℕ} {σ : Fin n → ℝ}
    (hσ : ∀ q, 0 ≤ σ q) (U : Matrix (Fin n) (Fin n) ℝ) :
    let B := U * Matrix.diagonal σ * Uᵀ
    frobeniusNormSq (weightedCosMatrix σ U U) =
      ∑ i : Fin n, ∑ j : Fin n, B i j ^ 2 / (B i i * B j j) := by
  intro B
  dsimp only [B]
  rw [frobeniusNormSq_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [weightedCosMatrix_apply, weightedCos_sq_eq_weightedInner_sq_div hσ,
    crossMul_diagonal_mul_transpose_apply, crossMul_diagonal_mul_transpose_apply,
    crossMul_diagonal_mul_transpose_apply, weightedNormSq_def, weightedNormSq_def]

private lemma hadamard_gram_diag {n : ℕ} (σ : Fin n → ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH_entry : ∀ i q, |H i q| = (Real.sqrt n)⁻¹) (i : Fin n) :
    (H * Matrix.diagonal σ * Hᵀ) i i = (∑ q : Fin n, σ q) / n := by
  rw [crossMul_diagonal_mul_transpose_apply]
  exact weightedNormSq_hadamard_row σ hH_entry i

private lemma hadamard_gram_sq_diag {n : ℕ} (σ : Fin n → ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hH_entry : ∀ i q, |H i q| = (Real.sqrt n)⁻¹) (i : Fin n) :
    (∑ j : Fin n, (H * Matrix.diagonal σ * Hᵀ) i j ^ 2) = (∑ q : Fin n, σ q ^ 2) / n := by
  let B := H * Matrix.diagonal σ * Hᵀ
  have hB_sym : Bᵀ = B := by
    simp [B, Matrix.mul_assoc, Matrix.transpose_mul]
  have hHtH : Hᵀ * H = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hH
  have hB2 : B * B = H * Matrix.diagonal (fun q ↦ σ q ^ 2) * Hᵀ := by
    calc
      (H * Matrix.diagonal σ * Hᵀ) * (H * Matrix.diagonal σ * Hᵀ)
          = H * Matrix.diagonal σ * (Hᵀ * H) * Matrix.diagonal σ * Hᵀ := by
              simp only [Matrix.mul_assoc]
      _ = H * Matrix.diagonal σ * Matrix.diagonal σ * Hᵀ := by
              rw [hHtH, Matrix.mul_one]
      _ = H * Matrix.diagonal (fun q ↦ σ q ^ 2) * Hᵀ := by
              rw [Matrix.mul_assoc H (Matrix.diagonal σ) (Matrix.diagonal σ),
                Matrix.diagonal_mul_diagonal]
              have hsq : (fun q : Fin n ↦ σ q * σ q) = fun q ↦ σ q ^ 2 := by
                ext q
                ring
              rw [hsq]
  have hsum : (∑ j : Fin n, B i j ^ 2) = (B * B) i i := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : B j i = B i j := by
      have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hB_sym
      simpa [Matrix.transpose_apply] using this
    rw [hij, sq]
  rw [hsum, hB2]
  exact hadamard_gram_diag (fun q ↦ σ q ^ 2) hH_entry i

/-- General tangent-curve stationarity in Theorem `thm:min_max_weighted_cos_sym`: for any curve
`t ↦ U_curve t` with `U_curve 0 = H` and tangent `d/dt|_{t=0} U_curve t = K * H` for a
skew-symmetric `K`, the directional derivative of `t ↦ ‖C_Σ(U_curve t, U_curve t)‖_F^2` at
`t = 0` is zero. -/
theorem hasDerivAt_frobeniusNormSq_weightedCosMatrix_of_skew_tangent {n : ℕ} (σ : Fin n → ℝ)
    (hσ : ∀ q, 0 < σ q) (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hH_entry : ∀ i q, |H i q| = (Real.sqrt n)⁻¹)
    (K : Matrix (Fin n) (Fin n) ℝ) (hK : Kᵀ = -K)
    (U_curve : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hU0 : U_curve 0 = H)
    (hUd : ∀ i j : Fin n, HasDerivAt (fun t ↦ U_curve t i j) ((K * H) i j) 0) :
    HasDerivAt (fun t ↦ frobeniusNormSq (weightedCosMatrix σ (U_curve t) (U_curve t))) 0 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hconst :
        (fun t ↦ frobeniusNormSq (weightedCosMatrix σ (U_curve t) (U_curve t))) = fun _ ↦ 0 := by
      ext t
      simp [frobeniusNormSq_def]
    rw [hconst]
    exact hasDerivAt_const 0 0
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have hfun : (fun t ↦ frobeniusNormSq (weightedCosMatrix σ (U_curve t) (U_curve t))) =
        fun t ↦ ∑ i : Fin n, ∑ j : Fin n,
          (U_curve t * Matrix.diagonal σ * (U_curve t)ᵀ) i j ^ 2 /
            ((U_curve t * Matrix.diagonal σ * (U_curve t)ᵀ) i i *
              (U_curve t * Matrix.diagonal σ * (U_curve t)ᵀ) j j) := by
      ext t
      exact frobeniusNormSq_weightedCosMatrix_self_eq_sum_div (fun q ↦ (hσ q).le) (U_curve t)
    rw [hfun]
    let B : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ U_curve t * Matrix.diagonal σ * (U_curve t)ᵀ
    let B0 : Matrix (Fin n) (Fin n) ℝ := H * Matrix.diagonal σ * Hᵀ
    let Bdot : Matrix (Fin n) (Fin n) ℝ := K * B0 - B0 * K
    have hB0 : B 0 = B0 := by simp [B, B0, hU0]
    have hB_deriv : ∀ i j : Fin n, HasDerivAt (fun t ↦ B t i j) (Bdot i j) 0 := by
      intro i j
      have hB_eq : (fun t ↦ B t i j) =
          fun t ↦ ∑ q : Fin n, σ q * (U_curve t i q * U_curve t j q) := by
        ext t
        dsimp only [B]
        rw [crossMul_diagonal_mul_transpose_apply, weightedInner_def]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        ring
      have hsum_deriv : HasDerivAt
          (fun t ↦ ∑ q : Fin n, σ q * (U_curve t i q * U_curve t j q))
          (∑ q : Fin n, σ q * ((K * H) i q * H j q + H i q * (K * H) j q)) 0 := by
        refine HasDerivAt.fun_sum fun q _ ↦ ?_
        refine HasDerivAt.const_mul (σ q) ?_
        have hmul := (hUd i q).fun_mul (hUd j q)
        simpa [hU0] using hmul
      have hdot_eq : (∑ q : Fin n, σ q * ((K * H) i q * H j q + H i q * (K * H) j q)) =
          Bdot i j := by
        have h1 : (∑ q : Fin n, σ q * (K * H) i q * H j q) = (K * B0) i j := by
          have hKH : (K * B0) i j = ((K * H) * Matrix.diagonal σ * Hᵀ) i j := by
            simp only [B0, Matrix.mul_assoc]
          rw [hKH, crossMul_diagonal_mul_transpose_apply, weightedInner_def]
        have h2 : (∑ q : Fin n, σ q * H i q * (K * H) j q) = -(B0 * K) i j := by
          have hHK : (H * Matrix.diagonal σ * (K * H)ᵀ) i j = -(B0 * K) i j := by
            simp only [B0, Matrix.transpose_mul, hK, Matrix.mul_neg, Matrix.mul_assoc]
            rfl
          rw [← hHK, crossMul_diagonal_mul_transpose_apply, weightedInner_def]
        calc
          (∑ q : Fin n, σ q * ((K * H) i q * H j q + H i q * (K * H) j q))
              = (∑ q : Fin n, σ q * (K * H) i q * H j q) +
                  (∑ q : Fin n, σ q * H i q * (K * H) j q) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun q _ ↦ ?_
                ring
          _ = (K * B0) i j + -(B0 * K) i j := by rw [h1, h2]
          _ = Bdot i j := by simp [Bdot, sub_eq_add_neg]
      rw [hB_eq, ← hdot_eq]
      exact hsum_deriv
    let c : ℝ := (∑ q : Fin n, σ q) / n
    let r : ℝ := (∑ q : Fin n, σ q ^ 2) / n
    have hc_pos : 0 < c := by
      have hsum_pos : 0 < ∑ q : Fin n, σ q := Finset.sum_pos (fun q _ ↦ hσ q) Finset.univ_nonempty
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      exact div_pos hsum_pos hn_pos
    have hB0_diag : ∀ i : Fin n, B 0 i i = c := fun i ↦ by
      rw [hB0]
      exact hadamard_gram_diag σ hH_entry i
    have hterm_deriv : ∀ i j : Fin n,
        HasDerivAt (fun t ↦ B t i j ^ 2 / (B t i i * B t j j))
          ((2 / c ^ 2) * (B0 i j * Bdot i j) -
            (1 / c ^ 3) * (B0 i j ^ 2 * Bdot i i + B0 i j ^ 2 * Bdot j j)) 0 := by
      intro i j
      have hnum : HasDerivAt (fun t ↦ B t i j ^ 2) (2 * B0 i j * Bdot i j) 0 := by
        have h := (hB_deriv i j).fun_mul (hB_deriv i j)
        have hfun : (fun t ↦ B t i j * B t i j) = fun t ↦ B t i j ^ 2 := by
          ext t
          ring
        have hder : Bdot i j * B 0 i j + B 0 i j * Bdot i j = 2 * B0 i j * Bdot i j := by
          rw [hB0]
          ring
        rwa [hfun, hder] at h
      have hden : HasDerivAt (fun t ↦ B t i i * B t j j) (Bdot i i * c + c * Bdot j j) 0 := by
        have h := (hB_deriv i i).fun_mul (hB_deriv j j)
        convert h using 2 <;> simp [hB0_diag i, hB0_diag j]
      have hden_ne : B 0 i i * B 0 j j ≠ 0 := by
        rw [hB0_diag i, hB0_diag j]
        exact mul_ne_zero hc_pos.ne' hc_pos.ne'
      have hdiv := hnum.fun_div hden hden_ne
      have hval_eq :
          ((2 * B0 i j * Bdot i j * (B 0 i i * B 0 j j) -
            B 0 i j ^ 2 * (Bdot i i * c + c * Bdot j j)) / (B 0 i i * B 0 j j) ^ 2) =
          (2 / c ^ 2) * (B0 i j * Bdot i j) -
            (1 / c ^ 3) * (B0 i j ^ 2 * Bdot i i + B0 i j ^ 2 * Bdot j j) := by
        rw [hB0_diag i, hB0_diag j, hB0]
        have hc_ne : c ≠ 0 := hc_pos.ne'
        field_simp
      rwa [hval_eq] at hdiv
    have htotal : HasDerivAt
        (fun t ↦ ∑ i : Fin n, ∑ j : Fin n, B t i j ^ 2 / (B t i i * B t j j))
        (∑ i : Fin n, ∑ j : Fin n,
          ((2 / c ^ 2) * (B0 i j * Bdot i j) -
            (1 / c ^ 3) * (B0 i j ^ 2 * Bdot i i + B0 i j ^ 2 * Bdot j j))) 0 :=
      HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ hterm_deriv i j
    have hB0_sym : ∀ i j : Fin n, B0 i j = B0 j i := fun i j ↦ by
      have hsym : B0ᵀ = B0 := by simp [B0, Matrix.mul_assoc, Matrix.transpose_mul]
      have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M j i) hsym
      simpa [Matrix.transpose_apply] using this
    have hfirst : (∑ i : Fin n, ∑ j : Fin n, B0 i j * Bdot i j) = 0 := by
      have htr : (∑ i : Fin n, ∑ j : Fin n, B0 i j * Bdot i j) = (B0 * Bdot).trace := by
        rw [Finset.sum_comm, Matrix.trace]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.diag_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hB0_sym i j]
      have htr0 : (B0 * Bdot).trace = 0 := by
        have hmul : B0 * Bdot = B0 * K * B0 - B0 * B0 * K := by
          simp only [Bdot, Matrix.mul_sub, Matrix.mul_assoc]
        have hcomm : (B0 * K * B0).trace = (B0 * B0 * K).trace := by
          calc
            (B0 * K * B0).trace = (B0 * (B0 * K)).trace := Matrix.trace_mul_comm (B0 * K) B0
            _ = (B0 * B0 * K).trace := by rw [Matrix.mul_assoc B0 B0 K]
        rw [hmul, Matrix.trace_sub, hcomm, sub_self]
      rw [htr, htr0]
    have htrace_Bdot : (∑ i : Fin n, Bdot i i) = 0 := by
      have htr : (∑ i : Fin n, Bdot i i) = Bdot.trace := rfl
      rw [htr]
      simp only [Bdot, Matrix.trace_sub, Matrix.trace_mul_comm K B0, sub_self]
    have hrow_r : ∀ i : Fin n, (∑ j : Fin n, B0 i j ^ 2) = r :=
      fun i ↦ hadamard_gram_sq_diag σ H hH hH_entry i
    have hcol_r : ∀ j : Fin n, (∑ i : Fin n, B0 i j ^ 2) = r := by
      intro j
      calc
        (∑ i : Fin n, B0 i j ^ 2) = ∑ i : Fin n, B0 j i ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hB0_sym i j]
        _ = r := hrow_r j
    have hsecond : (∑ i : Fin n, ∑ j : Fin n, (B0 i j ^ 2 * Bdot i i + B0 i j ^ 2 * Bdot j j)) =
        0 := by
      calc
        (∑ i : Fin n, ∑ j : Fin n, (B0 i j ^ 2 * Bdot i i + B0 i j ^ 2 * Bdot j j))
            = (∑ i : Fin n, ∑ j : Fin n, B0 i j ^ 2 * Bdot i i) +
                (∑ i : Fin n, ∑ j : Fin n, B0 i j ^ 2 * Bdot j j) := by
              simp only [Finset.sum_add_distrib]
        _ = (∑ i : Fin n, (∑ j : Fin n, B0 i j ^ 2) * Bdot i i) +
              (∑ j : Fin n, (∑ i : Fin n, B0 i j ^ 2) * Bdot j j) := by
              congr 1
              · refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
        _ = (∑ i : Fin n, r * Bdot i i) + (∑ j : Fin n, r * Bdot j j) := by
              simp_rw [hrow_r, hcol_r]
        _ = 0 := by simp_rw [← Finset.mul_sum, htrace_Bdot, mul_zero, add_zero]
    have hsum_zero :
        (∑ i : Fin n, ∑ j : Fin n,
          ((2 / c ^ 2) * (B0 i j * Bdot i j) -
            (1 / c ^ 3) * (B0 i j ^ 2 * Bdot i i + B0 i j ^ 2 * Bdot j j))) = 0 := by
      calc
        (∑ i : Fin n, ∑ j : Fin n,
          ((2 / c ^ 2) * (B0 i j * Bdot i j) -
            (1 / c ^ 3) * (B0 i j ^ 2 * Bdot i i + B0 i j ^ 2 * Bdot j j)))
            = (2 / c ^ 2) * (∑ i : Fin n, ∑ j : Fin n, B0 i j * Bdot i j) -
                (1 / c ^ 3) * (∑ i : Fin n, ∑ j : Fin n,
                  (B0 i j ^ 2 * Bdot i i + B0 i j ^ 2 * Bdot j j)) := by
              simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = 0 := by rw [hfirst, hsecond, mul_zero, mul_zero, sub_zero]
    rwa [hsum_zero] at htotal

theorem exp_skew_mem_orthogonalGroup {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (hK : Kᵀ = -K)
    (t : ℝ) :
    NormedSpace.exp (t • K) ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, ← Matrix.exp_transpose, Matrix.transpose_smul, hK,
    smul_neg, Matrix.exp_mul_exp_neg]

open scoped Matrix.Norms.Frobenius in
private lemma hasDerivAt_exp_smul_mul_apply {n : ℕ} (K H : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    HasDerivAt (fun t : ℝ ↦ (NormedSpace.exp (t • K) * H) i j) ((K * H) i j) 0 := by
  have hexp : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • K))
      (NormedSpace.exp ((0 : ℝ) • K) * K) 0 := hasDerivAt_exp_smul_const K 0
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at hexp
  have hmul : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • K) * H) (K * H) 0 :=
    hexp.mul_const H
  let eval : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_apply_apply i j }
  exact eval.hasFDerivAt.comp_hasDerivAt 0 hmul

/-- Smooth-curve stationarity in Theorem `thm:min_max_weighted_cos_sym`: along the orthogonal
exponential curve `t ↦ exp(t K) H` generated by any skew-symmetric matrix `Kᵀ = -K`, the
derivative of `t ↦ ‖C_Σ(exp(t K) H, exp(t K) H)‖_F^2` at `t = 0` is zero. -/
theorem hasDerivAt_frobeniusNormSq_exp_skew_hadamard {n : ℕ} (σ : Fin n → ℝ) (hσ : ∀ q, 0 < σ q)
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hH_entry : ∀ i q, |H i q| = (Real.sqrt n)⁻¹)
    (K : Matrix (Fin n) (Fin n) ℝ) (hK : Kᵀ = -K) :
    HasDerivAt
      (fun t : ℝ ↦
        frobeniusNormSq (weightedCosMatrix σ (NormedSpace.exp (t • K) * H)
          (NormedSpace.exp (t • K) * H)))
      0 0 :=
  hasDerivAt_frobeniusNormSq_weightedCosMatrix_of_skew_tangent σ hσ H hH hH_entry K hK
    (fun t ↦ NormedSpace.exp (t • K) * H)
    (by rw [zero_smul, NormedSpace.exp_zero, one_mul])
    (fun i j ↦ hasDerivAt_exp_smul_mul_apply K H i j)

end Stationarity

section CosineSampling

/-- Cosine-squared pivot sampling probability `C_Σ(U, V)_{ij}^2 / ‖C_Σ(U, V)‖_F^2`. -/
@[expose] noncomputable def cosineSamplingProb {n : ℕ} (σ : Fin n → ℝ)
    (U V : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  weightedCosMatrix σ U V i j ^ 2 / frobeniusNormSq (weightedCosMatrix σ U V)

theorem cosineSamplingProb_def {n : ℕ} (σ : Fin n → ℝ)
    (U V : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    cosineSamplingProb σ U V i j =
      weightedCosMatrix σ U V i j ^ 2 / frobeniusNormSq (weightedCosMatrix σ U V) := rfl

theorem cosineSamplingProb_nonneg {n : ℕ} (σ : Fin n → ℝ)
    (U V : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    0 ≤ cosineSamplingProb σ U V i j :=
  div_nonneg (sq_nonneg _) (frobeniusNormSq_nonneg _)

theorem cosineSamplingProb_eq_zero_of_weightedCos_eq_zero {n : ℕ} (σ : Fin n → ℝ)
    (U V : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n}
    (h0 : weightedCosMatrix σ U V i j = 0) :
    cosineSamplingProb σ U V i j = 0 := by
  rw [cosineSamplingProb_def, h0, zero_pow two_ne_zero, zero_div]

theorem frobeniusNormSq_weightedCosMatrix_pos {n : ℕ} (hn : 0 < n) (σ : Fin n → ℝ)
    (hσ : ∀ q, 0 < σ q) (U V : Matrix (Fin n) (Fin n) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    0 < frobeniusNormSq (weightedCosMatrix σ U V) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hnn : 0 ≤ frobeniusNormSq (weightedCosMatrix σ U V) := frobeniusNormSq_nonneg _
  refine lt_of_le_of_ne hnn ?_
  intro hzero
  have hzero' : (∑ i : Fin n, ∑ j : Fin n, weightedCosMatrix σ U V i j ^ 2) = 0 :=
    hzero.symm
  have hentry : ∀ i j : Fin n, weightedCosMatrix σ U V i j = 0 := by
    intro i j
    have hi : (∑ j' : Fin n, weightedCosMatrix σ U V i j' ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hzero' i (Finset.mem_univ i)
    have hij : weightedCosMatrix σ U V i j ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  have hinner0 : ∀ i j : Fin n, weightedInner σ (U i) (V j) = 0 := by
    intro i j
    have hcos := hentry i j
    rw [weightedCosMatrix_apply, weightedCos_def, div_eq_zero_iff] at hcos
    rcases hcos with h0 | hden
    · exact h0
    · exfalso
      exact mul_ne_zero (weightedNorm_ne_zero_of_mem_orthogonalGroup hσ hU i)
        (weightedNorm_ne_zero_of_mem_orthogonalGroup hσ hV j) hden
  have hA0 : frobeniusNormSq (U * Matrix.diagonal σ * Vᵀ) = 0 := by
    rw [frobeniusNormSq_def]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [crossMul_diagonal_mul_transpose_apply, hinner0 i j, zero_pow two_ne_zero]
  rw [frobeniusNormSq_mul_diagonal_mul_transpose σ U V hU hV] at hA0
  have hsum_pos : 0 < ∑ q : Fin n, σ q ^ 2 :=
    Finset.sum_pos (fun q _ ↦ sq_pos_of_pos (hσ q)) Finset.univ_nonempty
  linarith

theorem sum_cosineSamplingProb_eq_one {n : ℕ} (hn : 0 < n) (σ : Fin n → ℝ)
    (hσ : ∀ q, 0 < σ q) (U V : Matrix (Fin n) (Fin n) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, cosineSamplingProb σ U V i j) = 1 := by
  have hpos : 0 < frobeniusNormSq (weightedCosMatrix σ U V) :=
    frobeniusNormSq_weightedCosMatrix_pos hn σ hσ U V hU hV
  simp_rw [cosineSamplingProb_def, ← Finset.sum_div]
  rw [← frobeniusNormSq_def, div_self hpos.ne']

/-- Canonical `PMF (Fin n × Fin n)` for cosine-squared pivot sampling. -/
@[expose] noncomputable def cosineSamplingPMF {n : ℕ} (hn : 0 < n) (σ : Fin n → ℝ)
    (hσ : ∀ q, 0 < σ q) (U V : Matrix (Fin n) (Fin n) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) : PMF (Fin n × Fin n) :=
  PMF.ofFintype (fun p : Fin n × Fin n ↦ ENNReal.ofReal (cosineSamplingProb σ U V p.1 p.2))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun p _ ↦ cosineSamplingProb_nonneg σ U V p.1 p.2,
        Fintype.sum_prod_type, sum_cosineSamplingProb_eq_one hn σ hσ U V hU hV,
        ENNReal.ofReal_one])

@[simp]
theorem cosineSamplingPMF_apply {n : ℕ} (hn : 0 < n) (σ : Fin n → ℝ) (hσ : ∀ q, 0 < σ q)
    (U V : Matrix (Fin n) (Fin n) ℝ) (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) (p : Fin n × Fin n) :
    cosineSamplingPMF hn σ hσ U V hU hV p = ENNReal.ofReal (cosineSamplingProb σ U V p.1 p.2) :=
  PMF.ofFintype_apply _ p

theorem cosineSamplingPMF_toMeasure_real_singleton {n : ℕ} (hn : 0 < n) (σ : Fin n → ℝ)
    (hσ : ∀ q, 0 < σ q) (U V : Matrix (Fin n) (Fin n) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) (p : Fin n × Fin n) :
    (cosineSamplingPMF hn σ hσ U V hU hV).toMeasure.real {p} =
      cosineSamplingProb σ U V p.1 p.2 := by
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton p),
    cosineSamplingPMF_apply, ENNReal.toReal_ofReal (cosineSamplingProb_nonneg σ U V p.1 p.2)]

/-- Proposition `prop:cosine-sampling-entry`: under cosine-squared pivot sampling on
`A = U Σ Vᵀ`, the expected squared residual at entry `(ℓ, p)` satisfies the separated
sine-squared factorization bound. -/
theorem sum_cosineSamplingProb_mul_rankOneResidual_sq_le {n : ℕ} (hn : 0 < n) (σ : Fin n → ℝ)
    (hσ : ∀ q, 0 < σ q) (U V : Matrix (Fin n) (Fin n) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A = U * Matrix.diagonal σ * Vᵀ)
    (ℓ p : Fin n) :
    (∑ i : Fin n, ∑ j : Fin n,
        cosineSamplingProb σ U V i j * rankOneResidual A i j ℓ p ^ 2) ≤
      (weightedNorm σ (U ℓ) ^ 2 * weightedNorm σ (V p) ^ 2 /
          frobeniusNormSq (weightedCosMatrix σ U V)) *
        (∑ i : Fin n, Real.sin (weightedAngle σ (U ℓ) (U i)) ^ 2) *
        (∑ j : Fin n, Real.sin (weightedAngle σ (V p) (V j)) ^ 2) := by
  have hA_apply : ∀ i j : Fin n, A i j = weightedInner σ (U i) (V j) := by
    intro i j
    rw [hA, crossMul_diagonal_mul_transpose_apply]
  have hfrob_pos : 0 < frobeniusNormSq (weightedCosMatrix σ U V) :=
    frobeniusNormSq_weightedCosMatrix_pos hn σ hσ U V hU hV
  have hterm : ∀ i j : Fin n,
      cosineSamplingProb σ U V i j * rankOneResidual A i j ℓ p ^ 2 ≤
        (weightedNorm σ (U ℓ) ^ 2 * weightedNorm σ (V p) ^ 2 /
            frobeniusNormSq (weightedCosMatrix σ U V)) *
          Real.sin (weightedAngle σ (U ℓ) (U i)) ^ 2 *
          Real.sin (weightedAngle σ (V p) (V j)) ^ 2 := by
    intro i j
    by_cases hAij : A i j = 0
    · have hcos0 : weightedCosMatrix σ U V i j = 0 := by
        rw [weightedCosMatrix_apply, weightedCos_def, ← hA_apply i j, hAij, zero_div]
      rw [cosineSamplingProb_eq_zero_of_weightedCos_eq_zero σ U V hcos0, zero_mul]
      exact mul_nonneg (mul_nonneg
        (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hfrob_pos.le)
        (sq_nonneg _)) (sq_nonneg _)
    · have hcos_ne : weightedCosMatrix σ U V i j ≠ 0 := by
        rw [weightedCosMatrix_apply, weightedCos_def, ← hA_apply i j]
        exact div_ne_zero hAij
          (mul_ne_zero (weightedNorm_ne_zero_of_mem_orthogonalGroup hσ hU i)
            (weightedNorm_ne_zero_of_mem_orthogonalGroup hσ hV j))
      have hres := abs_rankOneResidual_le' σ (fun q ↦ (hσ q).le) U V A hA_apply i j hAij ℓ p
      have hsq := sq_le_sq' (by linarith [abs_nonneg (rankOneResidual A i j ℓ p)]) hres
      rw [sq_abs, div_pow, mul_pow, mul_pow, sq_abs, sq_abs, mul_pow,
        cos_weightedAngle (fun q ↦ (hσ q).le)] at hsq
      have hmul := mul_le_mul_of_nonneg_left hsq (cosineSamplingProb_nonneg σ U V i j)
      have hcancel :
          cosineSamplingProb σ U V i j *
            (weightedNorm σ (U ℓ) ^ 2 * weightedNorm σ (V p) ^ 2 *
              (Real.sin (weightedAngle σ (U ℓ) (U i)) ^ 2 *
                Real.sin (weightedAngle σ (V p) (V j)) ^ 2) /
              weightedCos σ (U i) (V j) ^ 2) =
          (weightedNorm σ (U ℓ) ^ 2 * weightedNorm σ (V p) ^ 2 /
              frobeniusNormSq (weightedCosMatrix σ U V)) *
            Real.sin (weightedAngle σ (U ℓ) (U i)) ^ 2 *
            Real.sin (weightedAngle σ (V p) (V j)) ^ 2 := by
        rw [cosineSamplingProb_def, weightedCosMatrix_apply]
        have hcos' : weightedCos σ (U i) (V j) ≠ 0 := hcos_ne
        field_simp
      rwa [hcancel] at hmul
  calc
    (∑ i : Fin n, ∑ j : Fin n,
        cosineSamplingProb σ U V i j * rankOneResidual A i j ℓ p ^ 2)
        ≤ ∑ i : Fin n, ∑ j : Fin n,
            (weightedNorm σ (U ℓ) ^ 2 * weightedNorm σ (V p) ^ 2 /
                frobeniusNormSq (weightedCosMatrix σ U V)) *
              Real.sin (weightedAngle σ (U ℓ) (U i)) ^ 2 *
              Real.sin (weightedAngle σ (V p) (V j)) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = (weightedNorm σ (U ℓ) ^ 2 * weightedNorm σ (V p) ^ 2 /
            frobeniusNormSq (weightedCosMatrix σ U V)) *
          (∑ i : Fin n, Real.sin (weightedAngle σ (U ℓ) (U i)) ^ 2) *
          (∑ j : Fin n, Real.sin (weightedAngle σ (V p) (V j)) ^ 2) := by
          have hinner : ∀ i : Fin n,
              (∑ j : Fin n,
                (weightedNorm σ (U ℓ) ^ 2 * weightedNorm σ (V p) ^ 2 /
                    frobeniusNormSq (weightedCosMatrix σ U V)) *
                  Real.sin (weightedAngle σ (U ℓ) (U i)) ^ 2 *
                  Real.sin (weightedAngle σ (V p) (V j)) ^ 2) =
              ((weightedNorm σ (U ℓ) ^ 2 * weightedNorm σ (V p) ^ 2 /
                  frobeniusNormSq (weightedCosMatrix σ U V)) *
                Real.sin (weightedAngle σ (U ℓ) (U i)) ^ 2) *
                (∑ j : Fin n, Real.sin (weightedAngle σ (V p) (V j)) ^ 2) :=
            fun i ↦ (Finset.mul_sum _ _ _).symm
          simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum]

theorem integral_cosineSamplingPMF_rankOneResidual_sq_le {n : ℕ} (hn : 0 < n) (σ : Fin n → ℝ)
    (hσ : ∀ q, 0 < σ q) (U V : Matrix (Fin n) (Fin n) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A = U * Matrix.diagonal σ * Vᵀ)
    (ℓ p : Fin n) :
    (∫ q : Fin n × Fin n, rankOneResidual A q.1 q.2 ℓ p ^ 2
        ∂(cosineSamplingPMF hn σ hσ U V hU hV).toMeasure) ≤
      (weightedNorm σ (U ℓ) ^ 2 * weightedNorm σ (V p) ^ 2 /
          frobeniusNormSq (weightedCosMatrix σ U V)) *
        (∑ i : Fin n, Real.sin (weightedAngle σ (U ℓ) (U i)) ^ 2) *
        (∑ j : Fin n, Real.sin (weightedAngle σ (V p) (V j)) ^ 2) := by
  let μ := (cosineSamplingPMF hn σ hσ U V hU hV).toMeasure
  have hint : Integrable (fun q : Fin n × Fin n ↦ rankOneResidual A q.1 q.2 ℓ p ^ 2) μ :=
    Integrable.of_finite
  rw [integral_fintype hint, Fintype.sum_prod_type]
  have hrew : (∑ i : Fin n, ∑ j : Fin n,
        μ.real {(i, j)} • rankOneResidual A i j ℓ p ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n,
        cosineSamplingProb σ U V i j * rankOneResidual A i j ℓ p ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_eq_mul, cosineSamplingPMF_toMeasure_real_singleton]
  rw [hrew]
  exact sum_cosineSamplingProb_mul_rankOneResidual_sq_le hn σ hσ U V hU hV A hA ℓ p

private lemma sum_sin_weightedAngle_sq_eq {n : ℕ} {σ : Fin n → ℝ} (hσ : ∀ q, 0 ≤ σ q)
    (U : Matrix (Fin n) (Fin n) ℝ) :
    (∑ ℓ : Fin n, ∑ i : Fin n, Real.sin (weightedAngle σ (U ℓ) (U i)) ^ 2) =
      (n : ℝ) ^ 2 - frobeniusNormSq (weightedCosMatrix σ U U) := by
  have hterm : ∀ ℓ i : Fin n,
      Real.sin (weightedAngle σ (U ℓ) (U i)) ^ 2 = 1 - weightedCosMatrix σ U U ℓ i ^ 2 :=
    fun ℓ i ↦ sin_weightedAngle_sq hσ (U ℓ) (U i)
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_one, ← frobeniusNormSq_def]
  ring

/-- Corollary `corr:cosine-sampling-incoherent`: if `U, V ∈ O(n)` are `μ`-incoherent and
`η = √n * μ`, then under cosine-squared pivot sampling on `A = U Σ Vᵀ`,
`E ‖E^{(i, j)}‖_F^2 ≤ (η^4 γ - 1)^2 ‖A‖_F^2`. -/
theorem sum_cosineSamplingProb_mul_frobeniusNormSq_rankOneResidual_le {n : ℕ} (hn : 0 < n)
    (σ : Fin n → ℝ) (hσ : ∀ q, 0 < σ q) (U V : Matrix (Fin n) (Fin n) ℝ)
    (hU_orth : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hV_orth : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A = U * Matrix.diagonal σ * Vᵀ)
    {μ : ℝ} (hU : ∀ i q, |U i q| ≤ μ) (hV : ∀ j q, |V j q| ≤ μ) :
    let η := Real.sqrt n * μ
    (∑ i : Fin n, ∑ j : Fin n,
        cosineSamplingProb σ U V i j * frobeniusNormSq (rankOneResidual A i j)) ≤
      (η ^ 4 * effSpectralDim σ - 1) ^ 2 * frobeniusNormSq A := by
  intro η
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hμ : 0 < μ := pos_of_incoherent hn hU_orth hU
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_pos : 0 < ∑ q : Fin n, σ q := Finset.sum_pos (fun q _ ↦ hσ q) Finset.univ_nonempty
  have hsum_sq_pos : 0 < ∑ q : Fin n, σ q ^ 2 :=
    Finset.sum_pos (fun q _ ↦ sq_pos_of_pos (hσ q)) Finset.univ_nonempty
  have hγ_pos : 0 < effSpectralDim σ := effSpectralDim_pos hn hσ
  have hη_sq : η ^ 2 = (n : ℝ) * μ ^ 2 := by
    dsimp [η]
    rw [mul_pow, Real.sq_sqrt hn_pos.le]
  have hη_four : η ^ 4 = (n : ℝ) ^ 2 * μ ^ 4 := by
    calc
      η ^ 4 = (η ^ 2) ^ 2 := by ring
      _ = ((n : ℝ) * μ ^ 2) ^ 2 := by rw [hη_sq]
      _ = (n : ℝ) ^ 2 * μ ^ 4 := by ring
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n,
          cosineSamplingProb σ U V i j * frobeniusNormSq (rankOneResidual A i j)) =
        ∑ ℓ : Fin n, ∑ p : Fin n,
          ∑ i : Fin n, ∑ j : Fin n,
            cosineSamplingProb σ U V i j * rankOneResidual A i j ℓ p ^ 2 := by
    simp_rw [frobeniusNormSq_def, Finset.mul_sum]
    have h1 : ∀ i : Fin n,
        (∑ j : Fin n, ∑ ℓ : Fin n, ∑ p : Fin n,
            cosineSamplingProb σ U V i j * rankOneResidual A i j ℓ p ^ 2) =
          ∑ ℓ : Fin n, ∑ j : Fin n, ∑ p : Fin n,
            cosineSamplingProb σ U V i j * rankOneResidual A i j ℓ p ^ 2 :=
      fun i ↦ Finset.sum_comm
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have h2 : ∀ i : Fin n,
        (∑ j : Fin n, ∑ p : Fin n,
            cosineSamplingProb σ U V i j * rankOneResidual A i j ℓ p ^ 2) =
          ∑ p : Fin n, ∑ j : Fin n,
            cosineSamplingProb σ U V i j * rankOneResidual A i j ℓ p ^ 2 :=
      fun i ↦ Finset.sum_comm
    simp_rw [h2]
    exact Finset.sum_comm
  have hbound_lp : ∀ ℓ p : Fin n,
      (∑ i : Fin n, ∑ j : Fin n,
          cosineSamplingProb σ U V i j * rankOneResidual A i j ℓ p ^ 2) ≤
        (μ ^ 4 * (∑ q : Fin n, σ q) ^ 2 / frobeniusNormSq (weightedCosMatrix σ U V)) *
          (∑ i : Fin n, Real.sin (weightedAngle σ (U ℓ) (U i)) ^ 2) *
          (∑ j : Fin n, Real.sin (weightedAngle σ (V p) (V j)) ^ 2) := by
    intro ℓ p
    refine (sum_cosineSamplingProb_mul_rankOneResidual_sq_le hn σ hσ U V hU_orth hV_orth A hA ℓ
      p).trans ?_
    have hfrob_pos : 0 < frobeniusNormSq (weightedCosMatrix σ U V) :=
      frobeniusNormSq_weightedCosMatrix_pos hn σ hσ U V hU_orth hV_orth
    have hsu_nn : 0 ≤ ∑ i : Fin n, Real.sin (weightedAngle σ (U ℓ) (U i)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsv_nn : 0 ≤ ∑ j : Fin n, Real.sin (weightedAngle σ (V p) (V j)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hu_sq : weightedNorm σ (U ℓ) ^ 2 ≤ μ ^ 2 * ∑ q : Fin n, σ q := by
      rw [weightedNorm_sq (fun q ↦ (hσ q).le)]
      exact weightedNormSq_le_sq_mul_sum_of_incoherent (fun q ↦ (hσ q).le) hU ℓ
    have hv_sq : weightedNorm σ (V p) ^ 2 ≤ μ ^ 2 * ∑ q : Fin n, σ q := by
      rw [weightedNorm_sq (fun q ↦ (hσ q).le)]
      exact weightedNormSq_le_sq_mul_sum_of_incoherent (fun q ↦ (hσ q).le) hV p
    have hnorm_prod :
        weightedNorm σ (U ℓ) ^ 2 * weightedNorm σ (V p) ^ 2 ≤
          μ ^ 4 * (∑ q : Fin n, σ q) ^ 2 := by
      calc
        weightedNorm σ (U ℓ) ^ 2 * weightedNorm σ (V p) ^ 2
            ≤ (μ ^ 2 * ∑ q : Fin n, σ q) * (μ ^ 2 * ∑ q : Fin n, σ q) :=
              mul_le_mul hu_sq hv_sq (sq_nonneg _) (by positivity)
        _ = μ ^ 4 * (∑ q : Fin n, σ q) ^ 2 := by ring
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnorm_prod hfrob_pos.le) hsu_nn)
      hsv_nn
  have hsep :
      (∑ ℓ : Fin n, ∑ p : Fin n,
          (μ ^ 4 * (∑ q : Fin n, σ q) ^ 2 / frobeniusNormSq (weightedCosMatrix σ U V)) *
            (∑ i : Fin n, Real.sin (weightedAngle σ (U ℓ) (U i)) ^ 2) *
            (∑ j : Fin n, Real.sin (weightedAngle σ (V p) (V j)) ^ 2)) =
        (μ ^ 4 * (∑ q : Fin n, σ q) ^ 2 / frobeniusNormSq (weightedCosMatrix σ U V)) *
          ((n : ℝ) ^ 2 - frobeniusNormSq (weightedCosMatrix σ U U)) *
          ((n : ℝ) ^ 2 - frobeniusNormSq (weightedCosMatrix σ V V)) := by
    have hrow : ∀ ℓ : Fin n,
        (∑ p : Fin n,
          (μ ^ 4 * (∑ q : Fin n, σ q) ^ 2 / frobeniusNormSq (weightedCosMatrix σ U V)) *
            (∑ i : Fin n, Real.sin (weightedAngle σ (U ℓ) (U i)) ^ 2) *
            (∑ j : Fin n, Real.sin (weightedAngle σ (V p) (V j)) ^ 2)) =
          ((μ ^ 4 * (∑ q : Fin n, σ q) ^ 2 / frobeniusNormSq (weightedCosMatrix σ U V)) *
            (∑ i : Fin n, Real.sin (weightedAngle σ (U ℓ) (U i)) ^ 2)) *
            ((n : ℝ) ^ 2 - frobeniusNormSq (weightedCosMatrix σ V V)) := by
      intro ℓ
      rw [← Finset.mul_sum, sum_sin_weightedAngle_sq_eq (fun q ↦ (hσ q).le) V]
    simp_rw [hrow, ← Finset.sum_mul, ← Finset.mul_sum,
      sum_sin_weightedAngle_sq_eq (fun q ↦ (hσ q).le) U]
  have hUV_lb :
      (n : ℝ) ^ 2 / (η ^ 4 * effSpectralDim σ) ≤ frobeniusNormSq (weightedCosMatrix σ U V) := by
    have h := frobeniusNormSq_weightedCosMatrix_ge_of_incoherent hn σ hσ U V hU_orth hV_orth hU hV
    have heq : (μ ^ 4 * effSpectralDim σ)⁻¹ = (n : ℝ) ^ 2 / (η ^ 4 * effSpectralDim σ) := by
      rw [hη_four]
      field_simp
    rwa [← heq]
  have hUU_lb :
      (n : ℝ) ^ 2 / (η ^ 4 * effSpectralDim σ) ≤ frobeniusNormSq (weightedCosMatrix σ U U) := by
    have h := frobeniusNormSq_weightedCosMatrix_ge_of_incoherent hn σ hσ U U hU_orth hU_orth hU hU
    have heq : (μ ^ 4 * effSpectralDim σ)⁻¹ = (n : ℝ) ^ 2 / (η ^ 4 * effSpectralDim σ) := by
      rw [hη_four]
      field_simp
    rwa [← heq]
  have hVV_lb :
      (n : ℝ) ^ 2 / (η ^ 4 * effSpectralDim σ) ≤ frobeniusNormSq (weightedCosMatrix σ V V) := by
    have h := frobeniusNormSq_weightedCosMatrix_ge_of_incoherent hn σ hσ V V hV_orth hV_orth hV hV
    have heq : (μ ^ 4 * effSpectralDim σ)⁻¹ = (n : ℝ) ^ 2 / (η ^ 4 * effSpectralDim σ) := by
      rw [hη_four]
      field_simp
    rwa [← heq]
  have hU_gap_nn : 0 ≤ (n : ℝ) ^ 2 - frobeniusNormSq (weightedCosMatrix σ U U) := by
    rw [← sum_sin_weightedAngle_sq_eq (fun q ↦ (hσ q).le) U]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hV_gap_nn : 0 ≤ (n : ℝ) ^ 2 - frobeniusNormSq (weightedCosMatrix σ V V) := by
    rw [← sum_sin_weightedAngle_sq_eq (fun q ↦ (hσ q).le) V]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hU_gap_ub : (n : ℝ) ^ 2 - frobeniusNormSq (weightedCosMatrix σ U U) ≤
      (n : ℝ) ^ 2 * (1 - (η ^ 4 * effSpectralDim σ)⁻¹) := by
    linarith [show (n : ℝ) ^ 2 * (1 - (η ^ 4 * effSpectralDim σ)⁻¹) =
      (n : ℝ) ^ 2 - (n : ℝ) ^ 2 / (η ^ 4 * effSpectralDim σ) by ring]
  have hV_gap_ub : (n : ℝ) ^ 2 - frobeniusNormSq (weightedCosMatrix σ V V) ≤
      (n : ℝ) ^ 2 * (1 - (η ^ 4 * effSpectralDim σ)⁻¹) := by
    linarith [show (n : ℝ) ^ 2 * (1 - (η ^ 4 * effSpectralDim σ)⁻¹) =
      (n : ℝ) ^ 2 - (n : ℝ) ^ 2 / (η ^ 4 * effSpectralDim σ) by ring]
  have hgap_rhs_nn : 0 ≤ (n : ℝ) ^ 2 * (1 - (η ^ 4 * effSpectralDim σ)⁻¹) :=
    le_trans hU_gap_nn hU_gap_ub
  have hinv_ub :
      (frobeniusNormSq (weightedCosMatrix σ U V))⁻¹ ≤ η ^ 4 * effSpectralDim σ / (n : ℝ) ^ 2 := by
    have h1 : 0 < (n : ℝ) ^ 2 / (η ^ 4 * effSpectralDim σ) := by positivity
    simpa [inv_div] using (inv_anti₀ h1 hUV_lb)
  have hcoef_ub :
      μ ^ 4 * (∑ q : Fin n, σ q) ^ 2 / frobeniusNormSq (weightedCosMatrix σ U V) ≤
        μ ^ 4 * (∑ q : Fin n, σ q) ^ 2 * (η ^ 4 * effSpectralDim σ / (n : ℝ) ^ 2) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv_ub (by positivity)
  have hRHS_eq :
      (μ ^ 4 * (∑ q : Fin n, σ q) ^ 2 * (η ^ 4 * effSpectralDim σ / (n : ℝ) ^ 2)) *
          ((n : ℝ) ^ 2 * (1 - (η ^ 4 * effSpectralDim σ)⁻¹)) *
          ((n : ℝ) ^ 2 * (1 - (η ^ 4 * effSpectralDim σ)⁻¹)) =
        (η ^ 4 * effSpectralDim σ - 1) ^ 2 * frobeniusNormSq A := by
    have hfrobA : frobeniusNormSq A = ∑ q : Fin n, σ q ^ 2 := by
      rw [hA, frobeniusNormSq_mul_diagonal_mul_transpose σ U V hU_orth hV_orth]
    have hsum_sq_eq : (∑ q : Fin n, σ q) ^ 2 = effSpectralDim σ * ∑ q : Fin n, σ q ^ 2 := by
      rw [effSpectralDim_eq_of_nonneg fun q ↦ (hσ q).le, div_mul_cancel₀ _ hsum_sq_pos.ne']
    rw [hfrobA, hsum_sq_eq, hη_four]
    field_simp
  calc
    (∑ i : Fin n, ∑ j : Fin n,
        cosineSamplingProb σ U V i j * frobeniusNormSq (rankOneResidual A i j))
        = ∑ ℓ : Fin n, ∑ p : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            cosineSamplingProb σ U V i j * rankOneResidual A i j ℓ p ^ 2 := hswap
    _ ≤ ∑ ℓ : Fin n, ∑ p : Fin n,
          (μ ^ 4 * (∑ q : Fin n, σ q) ^ 2 / frobeniusNormSq (weightedCosMatrix σ U V)) *
            (∑ i : Fin n, Real.sin (weightedAngle σ (U ℓ) (U i)) ^ 2) *
            (∑ j : Fin n, Real.sin (weightedAngle σ (V p) (V j)) ^ 2) :=
          Finset.sum_le_sum fun ℓ _ ↦ Finset.sum_le_sum fun p _ ↦ hbound_lp ℓ p
    _ = (μ ^ 4 * (∑ q : Fin n, σ q) ^ 2 / frobeniusNormSq (weightedCosMatrix σ U V)) *
          ((n : ℝ) ^ 2 - frobeniusNormSq (weightedCosMatrix σ U U)) *
          ((n : ℝ) ^ 2 - frobeniusNormSq (weightedCosMatrix σ V V)) := hsep
    _ ≤ (μ ^ 4 * (∑ q : Fin n, σ q) ^ 2 * (η ^ 4 * effSpectralDim σ / (n : ℝ) ^ 2)) *
          ((n : ℝ) ^ 2 * (1 - (η ^ 4 * effSpectralDim σ)⁻¹)) *
          ((n : ℝ) ^ 2 * (1 - (η ^ 4 * effSpectralDim σ)⁻¹)) := by
          refine mul_le_mul ?_ hV_gap_ub hV_gap_nn (mul_nonneg (by positivity) hgap_rhs_nn)
          exact mul_le_mul hcoef_ub hU_gap_ub hU_gap_nn (by positivity)
    _ = (η ^ 4 * effSpectralDim σ - 1) ^ 2 * frobeniusNormSq A := hRHS_eq

theorem integral_cosineSamplingPMF_frobeniusNormSq_rankOneResidual_le {n : ℕ} (hn : 0 < n)
    (σ : Fin n → ℝ) (hσ : ∀ q, 0 < σ q) (U V : Matrix (Fin n) (Fin n) ℝ)
    (hU_orth : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hV_orth : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A = U * Matrix.diagonal σ * Vᵀ)
    {μ : ℝ} (hU : ∀ i q, |U i q| ≤ μ) (hV : ∀ j q, |V j q| ≤ μ) :
    let η := Real.sqrt n * μ
    (∫ q : Fin n × Fin n, frobeniusNormSq (rankOneResidual A q.1 q.2)
        ∂(cosineSamplingPMF hn σ hσ U V hU_orth hV_orth).toMeasure) ≤
      (η ^ 4 * effSpectralDim σ - 1) ^ 2 * frobeniusNormSq A := by
  let μ_meas := (cosineSamplingPMF hn σ hσ U V hU_orth hV_orth).toMeasure
  have hint :
      Integrable (fun q : Fin n × Fin n ↦ frobeniusNormSq (rankOneResidual A q.1 q.2)) μ_meas :=
    Integrable.of_finite
  rw [integral_fintype hint, Fintype.sum_prod_type]
  have hrew : (∑ i : Fin n, ∑ j : Fin n,
        μ_meas.real {(i, j)} • frobeniusNormSq (rankOneResidual A i j)) =
      ∑ i : Fin n, ∑ j : Fin n,
        cosineSamplingProb σ U V i j * frobeniusNormSq (rankOneResidual A i j) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_eq_mul, cosineSamplingPMF_toMeasure_real_singleton]
  rw [hrew]
  exact sum_cosineSamplingProb_mul_frobeniusNormSq_rankOneResidual_le
    hn σ hσ U V hU_orth hV_orth A hA hU hV

end CosineSampling

section WorkedHadamardWitness

/-- Explicit `2 × 2` orthogonally scaled Hadamard matrix `2^{-1/2} [[1, 1], [1, -1]]`. -/
@[expose] noncomputable def hadamardTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt 2)⁻¹ • !![(1 : ℝ), 1; 1, -1]

theorem hadamardTwo_def :
    hadamardTwo = (Real.sqrt 2)⁻¹ • !![(1 : ℝ), 1; 1, -1] := rfl

theorem hadamardTwo_mem_orthogonalGroup :
    hadamardTwo ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardTwo, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;>
    norm_num

theorem abs_hadamardTwo_apply (i q : Fin 2) :
    |hadamardTwo i q| = (Real.sqrt (2 : ℕ))⁻¹ := by
  have hs : 0 ≤ (Real.sqrt 2)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg 2)
  fin_cases i <;> fin_cases q <;>
    simp [hadamardTwo, abs_of_nonneg hs, abs_neg]

/-- Non-vacuity witness for the Hadamard-frame formula and orthogonal-group stationarity on
`2 × 2` matrices with `σ = ![2, 1]`. -/
theorem exists_hadamard_stationarity_witness :
    ∃ (H K : Matrix (Fin 2) (Fin 2) ℝ) (σ : Fin 2 → ℝ),
      (∀ q, 0 < σ q) ∧
      H ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      (∀ i q, |H i q| = (Real.sqrt (2 : ℕ))⁻¹) ∧
      Kᵀ = -K ∧ K ≠ 0 ∧
      (∀ t : ℝ, NormedSpace.exp (t • K) * H ∈ Matrix.orthogonalGroup (Fin 2) ℝ) ∧
      frobeniusNormSq (weightedCosMatrix σ H H) = (2 : ℝ) ^ 2 / effSpectralDim σ ∧
      HasDerivAt
        (fun t : ℝ ↦
          frobeniusNormSq (weightedCosMatrix σ (NormedSpace.exp (t • K) * H)
            (NormedSpace.exp (t • K) * H)))
        0 0 := by
  let σ : Fin 2 → ℝ := ![2, 1]
  let K : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
  have hσ : ∀ q, 0 < σ q := fun q ↦ by fin_cases q <;> norm_num [σ]
  have hK : Kᵀ = -K := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K]
  have hK_ne : K ≠ 0 := by
    intro h0
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h0
    simp [K] at this
  refine ⟨hadamardTwo, K, σ, hσ, hadamardTwo_mem_orthogonalGroup, abs_hadamardTwo_apply, hK,
    hK_ne, fun t ↦ Submonoid.mul_mem _ (exp_skew_mem_orthogonalGroup K hK t)
      hadamardTwo_mem_orthogonalGroup,
    frobeniusNormSq_weightedCosMatrix_hadamard (by norm_num) σ hσ hadamardTwo
      hadamardTwo_mem_orthogonalGroup abs_hadamardTwo_apply,
    hasDerivAt_frobeniusNormSq_exp_skew_hadamard σ hσ hadamardTwo hadamardTwo_mem_orthogonalGroup
      abs_hadamardTwo_apply K hK⟩

end WorkedHadamardWitness

end

end Papers.arxiv_2609_17947
