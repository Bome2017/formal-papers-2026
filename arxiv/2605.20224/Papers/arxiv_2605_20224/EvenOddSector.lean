module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akiva Groskin, "High-Precision
   Approximation of Riemann Zeros via the Truncated Weil Form", arXiv:2605.20224,
   https://arxiv.org/abs/2605.20224. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.GapBound
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2605_20224.GalerkinMatrix
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Even/Odd Parity Sector Decomposition, Spectral Perturbation, and Brody Spacing Law

This module formalizes the orthogonal even/odd parity block-diagonalization of the Connes–van
Suijlekom (`CvS`) Galerkin matrix, the distinction between the overall minimum eigenvalue and the
smallest positive eigenvalue in the presence of a negative-eigenvalue block, backward-error
eigenvalue and Davis–Kahan eigenvector stability bounds, effective eigenvector support and chordal
overlap identities, bulk spectral invariants (Frobenius norm, trace, log-determinant, and
heat-kernel trace), and the Brody nearest-neighbor spacing distribution in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2605_20224.parityOrthogonal`,
  `Papers.arxiv_2605_20224.transpose_parityOrthogonal_mul_self`,
  `Papers.arxiv_2605_20224.parityOrthogonal_mul_transpose_self`,
  `Papers.arxiv_2605_20224.cvsEvenSectorMatrix`,
  `Papers.arxiv_2605_20224.cvsOddSectorMatrix`,
  `Papers.arxiv_2605_20224.parityOrthogonal_conj_cvsGalerkinMatrix`,
  `Papers.arxiv_2605_20224.det_cvsGalerkinMatrix_eq_mul`,
  `Papers.arxiv_2605_20224.trace_cvsGalerkinMatrix_eq_add`,
  `Papers.arxiv_2605_20224.evenSectorLift`,
  `Papers.arxiv_2605_20224.cvsGalerkinMatrix_mulVec_evenSectorLift`:
  orthogonal parity basis, zero off-diagonal parity error, determinant/trace splitting, and
  even-eigenvector lifting.
* `Papers.arxiv_2605_20224.minEigenvalue`,
  `Papers.arxiv_2605_20224.posEigenvalueSet`,
  `Papers.arxiv_2605_20224.smallestPosEigenvalue`,
  `Papers.arxiv_2605_20224.negEigenvalueCount`,
  `Papers.arxiv_2605_20224.smallestPosEigenvalue_eq_minEigenvalue_of_posDef`,
  `Papers.arxiv_2605_20224.minEigenvalue_lt_zero_and_lt_smallestPosEigenvalue`:
  coincidence in the positive-definite regime and strict separation in the negative-block regime.
* `Papers.arxiv_2605_20224.abs_eigenvalues₀_sub_le_backwardError`,
  `Papers.arxiv_2605_20224.abs_eigenvalues₀_sub_le_floor80`,
  `Papers.arxiv_2605_20224.sin_vecAngle_eigenvector_le_div_eigengap`,
  `Papers.arxiv_2605_20224.sin_vecAngle_eigenvector_le_backwardError_div_eigengap`:
  Weyl backward-error floor and Davis–Kahan–Parlett eigenvector stability.
* `Papers.arxiv_2605_20224.cumulativeWeight`, `Papers.arxiv_2605_20224.effectiveSupport`,
  `Papers.arxiv_2605_20224.eigenvectorOverlap`,
  `Papers.arxiv_2605_20224.frobenius_norm_sq_eq_sum_eigenvalues_sq`,
  `Papers.arxiv_2605_20224.log_abs_det_eq_sum_log_abs_eigenvalues`,
  `Papers.arxiv_2605_20224.trace_exp_neg_smul_eq_sum_exp`,
  `Papers.arxiv_2605_20224.brodyScale`, `Papers.arxiv_2605_20224.brodyDensity`,
  `Papers.arxiv_2605_20224.integral_brodyDensity_Ioi`,
  `Papers.arxiv_2605_20224.integral_mul_brodyDensity_Ioi`:
  effective support `k_eff`, chordal overlap, bulk spectral identities, and Brody spacing law.

## Source correspondence

* `\label{sec:eigensolver}`: `parityOrthogonal`, `transpose_parityOrthogonal_mul_self`,
  `parityOrthogonal_mul_transpose_self`, `cvsEvenSectorMatrix`, `cvsOddSectorMatrix`,
  `isSymm_cvsEvenSectorMatrix`, `isHermitian_cvsEvenSectorMatrix`, `isSymm_cvsOddSectorMatrix`,
  `isHermitian_cvsOddSectorMatrix`, `parityOrthogonal_conj_cvsGalerkinMatrix`,
  `parityOrthogonal_even_odd_block_eq_zero`, `parityOrthogonal_odd_even_block_eq_zero`,
  `det_cvsGalerkinMatrix_eq_mul`, `trace_cvsGalerkinMatrix_eq_add`, `evenSectorLift`,
  `evenSectorLift_rev`, `sum_sq_evenSectorLift`, `cvsGalerkinMatrix_mulVec_evenSectorLift`.
* `\label{rem:ccm-hyp-c100}`, `\label{sec:c100-doublets}`: `minEigenvalue`, `posEigenvalueSet`,
  `smallestPosEigenvalue`, `negEigenvalueCount`, `negEigenvalueCount_eq_zero_of_posDef`,
  `posEigenvalueSet_nonempty_of_posDef`, `smallestPosEigenvalue_pos_of_posDef`,
  `smallestPosEigenvalue_eq_minEigenvalue_of_posDef`,
  `minEigenvalue_lt_zero_and_lt_smallestPosEigenvalue`.
* `\label{sec:precision}`, `\label{eq:floor-80}`:
  `abs_eigenvalues₀_sub_le_backwardError`, `abs_eigenvalues₀_sub_le_floor80`,
  `sin_vecAngle_eigenvector_le_div_eigengap`,
  `sin_vecAngle_eigenvector_le_backwardError_div_eigengap`.
* `\label{sec:structural-obs}`: `cumulativeWeight`, `effectiveSupport`, `effectiveSupport_le`,
  `one_sub_cumulativeWeight_effectiveSupport_lt`, `one_le_effectiveSupport`,
  `effectiveSupport_antitone`, `eigenvectorOverlap`, `min_norm_sub_sq_norm_add_sq_eq`.
* `\label{eq:logdet}`, `\label{eq:heat-kernel}`: `frobenius_norm_sq_eq_sum_eigenvalues_sq`,
  `trace_eq_sum_eigenvalues_real`, `log_abs_det_eq_sum_log_abs_eigenvalues`,
  `trace_exp_neg_smul_eq_sum_exp`, `trace_exp_neg_smul_pos`.
* `\label{sec:rmt}`: `brodyScale`, `brodyDensity`, `brodyDensity_nonneg`, `brodyDensity_zero`,
  `brodyDensity_one`, `integral_brodyDensity_Ioi`, `integral_mul_brodyDensity_Ioi`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Matrix
open scoped Real Interval Topology

namespace Papers.arxiv_2605_20224

/-! ### 1. Orthogonal even/odd parity block-diagonalization of `cvsGalerkinMatrix` -/

private def centerIdx (N : ℕ) : Fin (2 * N + 1) := ⟨N, by omega⟩
private def posModeIdx (N : ℕ) (k : Fin N) : Fin (2 * N + 1) := ⟨N + (k.val + 1), by omega⟩
private def negModeIdx (N : ℕ) (k : Fin N) : Fin (2 * N + 1) := ⟨N - (k.val + 1), by omega⟩

private lemma posModeIdx_ne_negModeIdx (N : ℕ) (j k : Fin N) :
    posModeIdx N j ≠ negModeIdx N k := fun h ↦ by
  have hv := congrArg Fin.val h; dsimp [posModeIdx, negModeIdx] at hv; omega

private lemma centerIdx_ne_posModeIdx (N : ℕ) (k : Fin N) :
    centerIdx N ≠ posModeIdx N k := fun h ↦ by
  have hv := congrArg Fin.val h; dsimp [centerIdx, posModeIdx] at hv; omega

private lemma centerIdx_ne_negModeIdx (N : ℕ) (k : Fin N) :
    centerIdx N ≠ negModeIdx N k := fun h ↦ by
  have hv := congrArg Fin.val h; dsimp [centerIdx, negModeIdx] at hv; omega

private lemma posModeIdx_inj (N : ℕ) {j k : Fin N}
    (h : posModeIdx N j = posModeIdx N k) : j = k := by
  have hv := congrArg Fin.val h; dsimp [posModeIdx] at hv; ext; omega

private lemma negModeIdx_inj (N : ℕ) {j k : Fin N}
    (h : negModeIdx N j = negModeIdx N k) : j = k := by
  have hv := congrArg Fin.val h; dsimp [negModeIdx] at hv; ext; omega

private lemma fourierMode_posModeIdx (N : ℕ) (k : Fin N) :
    fourierMode N (posModeIdx N k) = ((k.val + 1 : ℕ) : ℤ) := by
  rw [fourierMode_def]; dsimp [posModeIdx]; omega

private lemma fourierMode_negModeIdx (N : ℕ) (k : Fin N) :
    fourierMode N (negModeIdx N k) = -((k.val + 1 : ℕ) : ℤ) := by
  rw [fourierMode_def]; dsimp [negModeIdx]; omega

private lemma rev_centerIdx (N : ℕ) : (centerIdx N).rev = centerIdx N := by
  ext; simp [centerIdx, Fin.val_rev]; omega

private lemma rev_posModeIdx (N : ℕ) (k : Fin N) : (posModeIdx N k).rev = negModeIdx N k := by
  ext; simp [posModeIdx, negModeIdx, Fin.val_rev]; omega

private lemma rev_negModeIdx (N : ℕ) (k : Fin N) : (negModeIdx N k).rev = posModeIdx N k := by
  ext; simp [posModeIdx, negModeIdx, Fin.val_rev]; omega

/-- Orthogonal `(2N + 1) × ((N + 1) ⊕ N)` parity change-of-basis matrix decomposing the symmetric
Fourier basis `{-N, …, N}` into the `N + 1` even modes (`k = 0` constant mode followed by
`(e_m + e_{-m}) / √2` for `m = 1, …, N`) and the `N` odd modes `(e_m - e_{-m}) / √2` for
`m = 1, …, N`. -/
def parityOrthogonal (N : ℕ) : Matrix (Fin (2 * N + 1)) (Fin (N + 1) ⊕ Fin N) ℝ :=
  Matrix.of fun i col ↦
    match col with
    | Sum.inl j =>
      Fin.cases (if i = ⟨N, by omega⟩ then 1 else 0)
        (fun k ↦
          if i = ⟨N + (k.val + 1), by omega⟩ then (Real.sqrt 2)⁻¹
          else if i = ⟨N - (k.val + 1), by omega⟩ then (Real.sqrt 2)⁻¹ else 0) j
    | Sum.inr k =>
      if i = ⟨N + (k.val + 1), by omega⟩ then (Real.sqrt 2)⁻¹
      else if i = ⟨N - (k.val + 1), by omega⟩ then -(Real.sqrt 2)⁻¹ else 0

/-- Definitional expansion of `parityOrthogonal`. -/
theorem parityOrthogonal_def (N : ℕ) :
    parityOrthogonal N =
      Matrix.of fun i col ↦
        match col with
        | Sum.inl j =>
          Fin.cases (if i = ⟨N, by omega⟩ then 1 else 0)
            (fun k ↦
              if i = ⟨N + (k.val + 1), by omega⟩ then (Real.sqrt 2)⁻¹
              else if i = ⟨N - (k.val + 1), by omega⟩ then (Real.sqrt 2)⁻¹ else 0) j
        | Sum.inr k =>
          if i = ⟨N + (k.val + 1), by omega⟩ then (Real.sqrt 2)⁻¹
          else if i = ⟨N - (k.val + 1), by omega⟩ then -(Real.sqrt 2)⁻¹ else 0 := rfl

/-- Constant (`k = 0`) even-sector column `Sum.inl 0` of `parityOrthogonal N`. -/
@[simp, grind =]
theorem parityOrthogonal_inl_zero (N : ℕ) (i : Fin (2 * N + 1)) :
    parityOrthogonal N i (Sum.inl 0) = if i = ⟨N, by omega⟩ then 1 else 0 := rfl

/-- Cosine-type even-sector column `Sum.inl k.succ` (`m = k + 1`) of `parityOrthogonal N`. -/
@[simp, grind =]
theorem parityOrthogonal_inl_succ (N : ℕ) (i : Fin (2 * N + 1)) (k : Fin N) :
    parityOrthogonal N i (Sum.inl k.succ) =
      if i = ⟨N + (k.val + 1), by omega⟩ then (Real.sqrt 2)⁻¹
      else if i = ⟨N - (k.val + 1), by omega⟩ then (Real.sqrt 2)⁻¹ else 0 := rfl

/-- Sine-type odd-sector column `Sum.inr k` (`m = k + 1`) of `parityOrthogonal N`. -/
@[simp, grind =]
theorem parityOrthogonal_inr (N : ℕ) (i : Fin (2 * N + 1)) (k : Fin N) :
    parityOrthogonal N i (Sum.inr k) =
      if i = ⟨N + (k.val + 1), by omega⟩ then (Real.sqrt 2)⁻¹
      else if i = ⟨N - (k.val + 1), by omega⟩ then -(Real.sqrt 2)⁻¹ else 0 := rfl

private lemma parityOrthogonal_inl_succ_eq (N : ℕ) (i : Fin (2 * N + 1)) (k : Fin N) :
    parityOrthogonal N i (Sum.inl k.succ) =
      (Real.sqrt 2)⁻¹ *
        ((if i = posModeIdx N k then 1 else 0) + (if i = negModeIdx N k then 1 else 0)) := by
  rw [parityOrthogonal_inl_succ]
  change (if i = posModeIdx N k then (Real.sqrt 2)⁻¹
    else if i = negModeIdx N k then (Real.sqrt 2)⁻¹ else 0) = _
  by_cases hp : i = posModeIdx N k
  · subst hp; simp [posModeIdx_ne_negModeIdx N k k]
  · by_cases hn : i = negModeIdx N k
    · subst hn; simp [(posModeIdx_ne_negModeIdx N k k).symm]
    · simp [hp, hn]

private lemma parityOrthogonal_inr_eq (N : ℕ) (i : Fin (2 * N + 1)) (k : Fin N) :
    parityOrthogonal N i (Sum.inr k) =
      (Real.sqrt 2)⁻¹ *
        ((if i = posModeIdx N k then 1 else 0) - (if i = negModeIdx N k then 1 else 0)) := by
  rw [parityOrthogonal_inr]
  change (if i = posModeIdx N k then (Real.sqrt 2)⁻¹
    else if i = negModeIdx N k then -(Real.sqrt 2)⁻¹ else 0) = _
  by_cases hp : i = posModeIdx N k
  · subst hp; simp [posModeIdx_ne_negModeIdx N k k]
  · by_cases hn : i = negModeIdx N k
    · subst hn; simp [(posModeIdx_ne_negModeIdx N k k).symm]
    · simp [hp, hn]

private lemma sum_parityOrthogonal_inl_zero_mul (N : ℕ) (f : Fin (2 * N + 1) → ℝ) :
    (∑ i : Fin (2 * N + 1), parityOrthogonal N i (Sum.inl 0) * f i) = f (centerIdx N) := by
  simp [parityOrthogonal_inl_zero, centerIdx]

private lemma sum_parityOrthogonal_inl_succ_mul (N : ℕ) (k : Fin N) (f : Fin (2 * N + 1) → ℝ) :
    (∑ i : Fin (2 * N + 1), parityOrthogonal N i (Sum.inl k.succ) * f i) =
      (Real.sqrt 2)⁻¹ * (f (posModeIdx N k) + f (negModeIdx N k)) := by
  simp_rw [parityOrthogonal_inl_succ_eq, mul_assoc, ← Finset.mul_sum, add_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma sum_parityOrthogonal_inr_mul (N : ℕ) (k : Fin N) (f : Fin (2 * N + 1) → ℝ) :
    (∑ i : Fin (2 * N + 1), parityOrthogonal N i (Sum.inr k) * f i) =
      (Real.sqrt 2)⁻¹ * (f (posModeIdx N k) - f (negModeIdx N k)) := by
  simp_rw [parityOrthogonal_inr_eq, mul_assoc, ← Finset.mul_sum, sub_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma inv_sqrt_two_mul_two_mul_inv_sqrt_two :
    (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹) = 1 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]; linarith

private lemma inv_sqrt_two_mul_two : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]; linarith

/-- Column orthonormality `(parityOrthogonal N)ᵀ * parityOrthogonal N = 1`. -/
@[simp, grind =]
theorem transpose_parityOrthogonal_mul_self (N : ℕ) :
    (parityOrthogonal N)ᵀ * parityOrthogonal N = 1 := by
  ext c₁ c₂; rw [Matrix.mul_apply, Matrix.one_apply]; simp_rw [Matrix.transpose_apply]
  rcases c₁ with j₁ | k₁ <;> rcases c₂ with j₂ | k₂
  · refine Fin.cases ?_ (fun j₁' ↦ ?_) j₁ <;> refine Fin.cases ?_ (fun j₂' ↦ ?_) j₂
    · rw [sum_parityOrthogonal_inl_zero_mul]; simp [centerIdx]
    · rw [sum_parityOrthogonal_inl_zero_mul, parityOrthogonal_inl_succ_eq]
      simp [centerIdx_ne_posModeIdx, centerIdx_ne_negModeIdx, (Fin.succ_ne_zero j₂').symm]
    · rw [sum_parityOrthogonal_inl_succ_mul]
      have hp : posModeIdx N j₁' ≠ ⟨N, by omega⟩ := (centerIdx_ne_posModeIdx N j₁').symm
      have hn : negModeIdx N j₁' ≠ ⟨N, by omega⟩ := (centerIdx_ne_negModeIdx N j₁').symm
      simp [parityOrthogonal_inl_zero, hp, hn]
    · rw [sum_parityOrthogonal_inl_succ_mul, parityOrthogonal_inl_succ_eq,
        parityOrthogonal_inl_succ_eq]
      by_cases hjk : j₁' = j₂'
      · subst hjk; simp [posModeIdx_ne_negModeIdx, (posModeIdx_ne_negModeIdx N j₁' j₁').symm]
        linarith [inv_sqrt_two_mul_two_mul_inv_sqrt_two]
      · have hp : posModeIdx N j₁' ≠ posModeIdx N j₂' := fun h ↦ hjk (posModeIdx_inj N h)
        have hn : negModeIdx N j₁' ≠ negModeIdx N j₂' := fun h ↦ hjk (negModeIdx_inj N h)
        simp [hjk, hp, hn, posModeIdx_ne_negModeIdx, (posModeIdx_ne_negModeIdx N j₂' j₁').symm]
  · refine Fin.cases ?_ (fun j₁' ↦ ?_) j₁
    · rw [sum_parityOrthogonal_inl_zero_mul, parityOrthogonal_inr_eq]
      simp [centerIdx_ne_posModeIdx, centerIdx_ne_negModeIdx]
    · rw [sum_parityOrthogonal_inl_succ_mul, parityOrthogonal_inr_eq, parityOrthogonal_inr_eq]
      by_cases hjk : j₁' = k₂
      · subst hjk; simp [posModeIdx_ne_negModeIdx, (posModeIdx_ne_negModeIdx N j₁' j₁').symm]
      · have hp : posModeIdx N j₁' ≠ posModeIdx N k₂ := fun h ↦ hjk (posModeIdx_inj N h)
        have hn : negModeIdx N j₁' ≠ negModeIdx N k₂ := fun h ↦ hjk (negModeIdx_inj N h)
        simp [hp, hn, posModeIdx_ne_negModeIdx, (posModeIdx_ne_negModeIdx N k₂ j₁').symm]
  · refine Fin.cases ?_ (fun j₂' ↦ ?_) j₂
    · rw [sum_parityOrthogonal_inr_mul]
      have hp : posModeIdx N k₁ ≠ ⟨N, by omega⟩ := (centerIdx_ne_posModeIdx N k₁).symm
      have hn : negModeIdx N k₁ ≠ ⟨N, by omega⟩ := (centerIdx_ne_negModeIdx N k₁).symm
      simp [parityOrthogonal_inl_zero, hp, hn]
    · rw [sum_parityOrthogonal_inr_mul, parityOrthogonal_inl_succ_eq, parityOrthogonal_inl_succ_eq]
      by_cases hjk : k₁ = j₂'
      · subst hjk; simp [posModeIdx_ne_negModeIdx, (posModeIdx_ne_negModeIdx N k₁ k₁).symm]
      · have hp : posModeIdx N k₁ ≠ posModeIdx N j₂' := fun h ↦ hjk (posModeIdx_inj N h)
        have hn : negModeIdx N k₁ ≠ negModeIdx N j₂' := fun h ↦ hjk (negModeIdx_inj N h)
        simp [hp, hn, posModeIdx_ne_negModeIdx, (posModeIdx_ne_negModeIdx N j₂' k₁).symm]
  · rw [sum_parityOrthogonal_inr_mul, parityOrthogonal_inr_eq, parityOrthogonal_inr_eq]
    by_cases hjk : k₁ = k₂
    · subst hjk; simp [posModeIdx_ne_negModeIdx, (posModeIdx_ne_negModeIdx N k₁ k₁).symm]
      linarith [inv_sqrt_two_mul_two_mul_inv_sqrt_two]
    · have hp : posModeIdx N k₁ ≠ posModeIdx N k₂ := fun h ↦ hjk (posModeIdx_inj N h)
      have hn : negModeIdx N k₁ ≠ negModeIdx N k₂ := fun h ↦ hjk (negModeIdx_inj N h)
      simp [hjk, hp, hn, posModeIdx_ne_negModeIdx, (posModeIdx_ne_negModeIdx N k₂ k₁).symm]

/-- Row orthonormality `parityOrthogonal N * (parityOrthogonal N)ᵀ = 1`. -/
@[simp, grind =]
theorem parityOrthogonal_mul_transpose_self (N : ℕ) :
    parityOrthogonal N * (parityOrthogonal N)ᵀ = 1 := by
  let e : Fin (N + 1) ⊕ Fin N ≃ Fin (2 * N + 1) := Fintype.equivOfCardEq (by simp; omega)
  let Q : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ := (parityOrthogonal N).submatrix id e.symm
  have hQtQ : Qᵀ * Q = 1 := Matrix.ext fun a b ↦ by
    have h1 := congrFun (congrFun (transpose_parityOrthogonal_mul_self N) (e.symm a)) (e.symm b)
    simpa [Q, Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff] using h1
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQtQ
  ext i₁ i₂
  have h2 := congrFun (congrFun hQQt i₁) i₂
  rw [Matrix.mul_apply] at h2 ⊢; rw [← e.symm.sum_comp]; exact h2

/-- The `(N + 1) × (N + 1)` even-sector Connes–van Suijlekom Galerkin matrix `Q^{\mathrm{even}}`
representing the restriction of `cvsGalerkinMatrix N L D` to the constant mode `k = 0` and the `N`
cosine combinations `(e_m + e_{-m}) / √2` (`m = 1, …, N`). -/
def cvsEvenSectorMatrix (N : ℕ) (L : ℝ) (D : ℝ → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun j k ↦
    Fin.cases
      (Fin.cases (cvsEntry L D 0 0)
        (fun k' ↦ Real.sqrt 2 * cvsEntry L D 0 ((k'.val + 1 : ℕ) : ℤ)) k)
      (fun j' ↦
        Fin.cases (Real.sqrt 2 * cvsEntry L D 0 ((j'.val + 1 : ℕ) : ℤ))
          (fun k' ↦
            cvsEntry L D ((j'.val + 1 : ℕ) : ℤ) ((k'.val + 1 : ℕ) : ℤ) +
              cvsEntry L D ((j'.val + 1 : ℕ) : ℤ) (-((k'.val + 1 : ℕ) : ℤ))) k) j

/-- Definitional expansion of `cvsEvenSectorMatrix`. -/
theorem cvsEvenSectorMatrix_def (N : ℕ) (L : ℝ) (D : ℝ → ℝ) :
    cvsEvenSectorMatrix N L D =
      Matrix.of fun j k ↦
        Fin.cases
          (Fin.cases (cvsEntry L D 0 0)
            (fun k' ↦ Real.sqrt 2 * cvsEntry L D 0 ((k'.val + 1 : ℕ) : ℤ)) k)
          (fun j' ↦
            Fin.cases (Real.sqrt 2 * cvsEntry L D 0 ((j'.val + 1 : ℕ) : ℤ))
              (fun k' ↦
                cvsEntry L D ((j'.val + 1 : ℕ) : ℤ) ((k'.val + 1 : ℕ) : ℤ) +
                  cvsEntry L D ((j'.val + 1 : ℕ) : ℤ) (-((k'.val + 1 : ℕ) : ℤ))) k) j := rfl

/-- `(0, 0)` constant-mode entry of `cvsEvenSectorMatrix N L D`. -/
@[simp, grind =]
theorem cvsEvenSectorMatrix_zero_zero (N : ℕ) (L : ℝ) (D : ℝ → ℝ) :
    cvsEvenSectorMatrix N L D 0 0 = cvsEntry L D 0 0 := rfl

/-- `(0, k.succ)` entry of `cvsEvenSectorMatrix N L D`. -/
@[simp, grind =]
theorem cvsEvenSectorMatrix_zero_succ (N : ℕ) (L : ℝ) (D : ℝ → ℝ) (k : Fin N) :
    cvsEvenSectorMatrix N L D 0 k.succ =
      Real.sqrt 2 * cvsEntry L D 0 ((k.val + 1 : ℕ) : ℤ) := rfl

/-- `(j.succ, 0)` entry of `cvsEvenSectorMatrix N L D`. -/
@[simp, grind =]
theorem cvsEvenSectorMatrix_succ_zero (N : ℕ) (L : ℝ) (D : ℝ → ℝ) (j : Fin N) :
    cvsEvenSectorMatrix N L D j.succ 0 =
      Real.sqrt 2 * cvsEntry L D 0 ((j.val + 1 : ℕ) : ℤ) := rfl

/-- `(j.succ, k.succ)` cosine-mode entry of `cvsEvenSectorMatrix N L D`. -/
@[simp, grind =]
theorem cvsEvenSectorMatrix_succ_succ (N : ℕ) (L : ℝ) (D : ℝ → ℝ) (j k : Fin N) :
    cvsEvenSectorMatrix N L D j.succ k.succ =
      cvsEntry L D ((j.val + 1 : ℕ) : ℤ) ((k.val + 1 : ℕ) : ℤ) +
        cvsEntry L D ((j.val + 1 : ℕ) : ℤ) (-((k.val + 1 : ℕ) : ℤ)) := rfl

/-- The `N × N` odd-sector Connes–van Suijlekom Galerkin matrix `Q^{\mathrm{odd}}` representing the
restriction of `cvsGalerkinMatrix N L D` to the `N` sine combinations `(e_m - e_{-m}) / √2`
(`m = 1, …, N`). -/
def cvsOddSectorMatrix (N : ℕ) (L : ℝ) (D : ℝ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k ↦
    cvsEntry L D ((j.val + 1 : ℕ) : ℤ) ((k.val + 1 : ℕ) : ℤ) -
      cvsEntry L D ((j.val + 1 : ℕ) : ℤ) (-((k.val + 1 : ℕ) : ℤ))

/-- Definitional expansion of `cvsOddSectorMatrix`. -/
theorem cvsOddSectorMatrix_def (N : ℕ) (L : ℝ) (D : ℝ → ℝ) :
    cvsOddSectorMatrix N L D =
      Matrix.of fun j k ↦
        cvsEntry L D ((j.val + 1 : ℕ) : ℤ) ((k.val + 1 : ℕ) : ℤ) -
          cvsEntry L D ((j.val + 1 : ℕ) : ℤ) (-((k.val + 1 : ℕ) : ℤ)) := rfl

/-- Entrywise evaluation of `cvsOddSectorMatrix N L D`. -/
@[simp, grind =]
theorem cvsOddSectorMatrix_apply (N : ℕ) (L : ℝ) (D : ℝ → ℝ) (j k : Fin N) :
    cvsOddSectorMatrix N L D j k =
      cvsEntry L D ((j.val + 1 : ℕ) : ℤ) ((k.val + 1 : ℕ) : ℤ) -
        cvsEntry L D ((j.val + 1 : ℕ) : ℤ) (-((k.val + 1 : ℕ) : ℤ)) := rfl

private lemma cvsEntry_neg_left_eq_neg_right (L : ℝ) (D : ℝ → ℝ) (a b : ℤ) :
    cvsEntry L D (-a) b = cvsEntry L D a (-b) := by simpa using cvsEntry_neg_neg L D a (-b)

private lemma cvsEntry_zero_neg (L : ℝ) (D : ℝ → ℝ) (b : ℤ) :
    cvsEntry L D 0 (-b) = cvsEntry L D 0 b := by simpa using cvsEntry_neg_neg L D 0 b

/-- Real symmetry of `cvsEvenSectorMatrix N L D`. -/
theorem isSymm_cvsEvenSectorMatrix (N : ℕ) (L : ℝ) (D : ℝ → ℝ) :
    (cvsEvenSectorMatrix N L D).IsSymm := by
  ext j k; rw [Matrix.transpose_apply]
  refine Fin.cases ?_ (fun j' ↦ ?_) j <;> refine Fin.cases ?_ (fun k' ↦ ?_) k
  · rfl
  · simp
  · simp
  · simp only [cvsEvenSectorMatrix_succ_succ]
    rw [cvsEntry_symm L D ((k'.val + 1 : ℕ) : ℤ) ((j'.val + 1 : ℕ) : ℤ),
      cvsEntry_symm L D ((k'.val + 1 : ℕ) : ℤ) (-((j'.val + 1 : ℕ) : ℤ)),
      cvsEntry_neg_left_eq_neg_right]

/-- Self-adjointness (`Matrix.IsHermitian`) of `cvsEvenSectorMatrix N L D`. -/
theorem isHermitian_cvsEvenSectorMatrix (N : ℕ) (L : ℝ) (D : ℝ → ℝ) :
    (cvsEvenSectorMatrix N L D).IsHermitian :=
  Matrix.IsHermitian.ext fun j k ↦ by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (isSymm_cvsEvenSectorMatrix N L D) j) k

/-- Real symmetry of `cvsOddSectorMatrix N L D`. -/
theorem isSymm_cvsOddSectorMatrix (N : ℕ) (L : ℝ) (D : ℝ → ℝ) :
    (cvsOddSectorMatrix N L D).IsSymm := by
  ext j k; simp only [Matrix.transpose_apply, cvsOddSectorMatrix_apply]
  rw [cvsEntry_symm L D ((k.val + 1 : ℕ) : ℤ) ((j.val + 1 : ℕ) : ℤ),
    cvsEntry_symm L D ((k.val + 1 : ℕ) : ℤ) (-((j.val + 1 : ℕ) : ℤ)),
    cvsEntry_neg_left_eq_neg_right]

/-- Self-adjointness (`Matrix.IsHermitian`) of `cvsOddSectorMatrix N L D`. -/
theorem isHermitian_cvsOddSectorMatrix (N : ℕ) (L : ℝ) (D : ℝ → ℝ) :
    (cvsOddSectorMatrix N L D).IsHermitian :=
  Matrix.IsHermitian.ext fun j k ↦ by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (isSymm_cvsOddSectorMatrix N L D) j) k

private lemma cvsGalerkinMatrix_mul_parityOrthogonal_inl_zero
    (N : ℕ) (L : ℝ) (D : ℝ → ℝ) (i : Fin (2 * N + 1)) :
    (cvsGalerkinMatrix N L D * parityOrthogonal N) i (Sum.inl 0) =
      cvsEntry L D (fourierMode N i) 0 := by
  rw [Matrix.mul_apply]; simp_rw [mul_comm (cvsGalerkinMatrix N L D i _)]
  rw [sum_parityOrthogonal_inl_zero_mul, cvsGalerkinMatrix_apply]; simp [centerIdx]

private lemma cvsGalerkinMatrix_mul_parityOrthogonal_inl_succ
    (N : ℕ) (L : ℝ) (D : ℝ → ℝ) (i : Fin (2 * N + 1)) (k : Fin N) :
    (cvsGalerkinMatrix N L D * parityOrthogonal N) i (Sum.inl k.succ) =
      (Real.sqrt 2)⁻¹ *
        (cvsEntry L D (fourierMode N i) ((k.val + 1 : ℕ) : ℤ) +
          cvsEntry L D (fourierMode N i) (-((k.val + 1 : ℕ) : ℤ))) := by
  rw [Matrix.mul_apply]; simp_rw [mul_comm (cvsGalerkinMatrix N L D i _)]
  rw [sum_parityOrthogonal_inl_succ_mul, cvsGalerkinMatrix_apply, cvsGalerkinMatrix_apply,
    fourierMode_posModeIdx, fourierMode_negModeIdx]

private lemma cvsGalerkinMatrix_mul_parityOrthogonal_inr
    (N : ℕ) (L : ℝ) (D : ℝ → ℝ) (i : Fin (2 * N + 1)) (k : Fin N) :
    (cvsGalerkinMatrix N L D * parityOrthogonal N) i (Sum.inr k) =
      (Real.sqrt 2)⁻¹ *
        (cvsEntry L D (fourierMode N i) ((k.val + 1 : ℕ) : ℤ) -
          cvsEntry L D (fourierMode N i) (-((k.val + 1 : ℕ) : ℤ))) := by
  rw [Matrix.mul_apply]; simp_rw [mul_comm (cvsGalerkinMatrix N L D i _)]
  rw [sum_parityOrthogonal_inr_mul, cvsGalerkinMatrix_apply, cvsGalerkinMatrix_apply,
    fourierMode_posModeIdx, fourierMode_negModeIdx]

/-- **Zero parity-error block-diagonalization theorem**: for every truncation order `N : ℕ`,
interval length `L : ℝ`, and real kernel `D : ℝ → ℝ`, conjugating `cvsGalerkinMatrix N L D` by
`parityOrthogonal N` block-diagonalizes it into `cvsEvenSectorMatrix N L D` and
`cvsOddSectorMatrix N L D` with identically zero off-diagonal coupling blocks. -/
theorem parityOrthogonal_conj_cvsGalerkinMatrix (N : ℕ) (L : ℝ) (D : ℝ → ℝ) :
    (parityOrthogonal N)ᵀ * cvsGalerkinMatrix N L D * parityOrthogonal N =
      Matrix.fromBlocks (cvsEvenSectorMatrix N L D) 0 0 (cvsOddSectorMatrix N L D) := by
  ext c₁ c₂; rw [Matrix.mul_assoc, Matrix.mul_apply]; simp_rw [Matrix.transpose_apply]
  rcases c₁ with j₁ | k₁ <;> rcases c₂ with j₂ | k₂
  · simp only [Matrix.fromBlocks_apply₁₁]
    refine Fin.cases ?_ (fun j₁' ↦ ?_) j₁ <;> refine Fin.cases ?_ (fun j₂' ↦ ?_) j₂
    · simp_rw [cvsGalerkinMatrix_mul_parityOrthogonal_inl_zero]
      rw [sum_parityOrthogonal_inl_zero_mul]; simp [centerIdx]
    · simp_rw [cvsGalerkinMatrix_mul_parityOrthogonal_inl_succ]
      rw [sum_parityOrthogonal_inl_zero_mul, cvsEvenSectorMatrix_zero_succ]
      simp only [centerIdx, fourierMode_center]
      rw [cvsEntry_zero_neg, ← two_mul, ← mul_assoc, inv_sqrt_two_mul_two]
    · simp_rw [cvsGalerkinMatrix_mul_parityOrthogonal_inl_zero]
      rw [sum_parityOrthogonal_inl_succ_mul, fourierMode_posModeIdx, fourierMode_negModeIdx,
        cvsEvenSectorMatrix_succ_zero, cvsEntry_symm L D (-((j₁'.val + 1 : ℕ) : ℤ)) 0,
        cvsEntry_zero_neg, cvsEntry_symm L D ((j₁'.val + 1 : ℕ) : ℤ) 0, ← two_mul, ← mul_assoc,
        inv_sqrt_two_mul_two]
    · simp_rw [cvsGalerkinMatrix_mul_parityOrthogonal_inl_succ]
      rw [sum_parityOrthogonal_inl_succ_mul, fourierMode_posModeIdx, fourierMode_negModeIdx,
        cvsEvenSectorMatrix_succ_succ]
      set a : ℤ := ((j₁'.val + 1 : ℕ) : ℤ); set b : ℤ := ((j₂'.val + 1 : ℕ) : ℤ)
      rw [cvsEntry_neg_left_eq_neg_right L D a b, cvsEntry_neg_neg L D a b]
      have htwo : (Real.sqrt 2)⁻¹ *
          ((Real.sqrt 2)⁻¹ * (cvsEntry L D a b + cvsEntry L D a (-b)) +
            (Real.sqrt 2)⁻¹ * (cvsEntry L D a (-b) + cvsEntry L D a b)) =
          ((Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹)) *
            (cvsEntry L D a b + cvsEntry L D a (-b)) := by ring
      rw [htwo, inv_sqrt_two_mul_two_mul_inv_sqrt_two, one_mul]
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    refine Fin.cases ?_ (fun j₁' ↦ ?_) j₁
    · simp_rw [cvsGalerkinMatrix_mul_parityOrthogonal_inr]
      rw [sum_parityOrthogonal_inl_zero_mul]
      have hc : fourierMode N (centerIdx N) = 0 := fourierMode_center N
      rw [hc, cvsEntry_zero_neg, sub_self, mul_zero]
    · simp_rw [cvsGalerkinMatrix_mul_parityOrthogonal_inr]
      rw [sum_parityOrthogonal_inl_succ_mul, fourierMode_posModeIdx, fourierMode_negModeIdx]
      set a : ℤ := ((j₁'.val + 1 : ℕ) : ℤ); set b : ℤ := ((k₂.val + 1 : ℕ) : ℤ)
      rw [cvsEntry_neg_left_eq_neg_right L D a b, cvsEntry_neg_neg L D a b]; ring
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    refine Fin.cases ?_ (fun j₂' ↦ ?_) j₂
    · simp_rw [cvsGalerkinMatrix_mul_parityOrthogonal_inl_zero]
      rw [sum_parityOrthogonal_inr_mul, fourierMode_posModeIdx, fourierMode_negModeIdx]
      set a : ℤ := ((k₁.val + 1 : ℕ) : ℤ)
      rw [cvsEntry_symm L D (-a) 0, cvsEntry_zero_neg, cvsEntry_symm L D a 0]; ring
    · simp_rw [cvsGalerkinMatrix_mul_parityOrthogonal_inl_succ]
      rw [sum_parityOrthogonal_inr_mul, fourierMode_posModeIdx, fourierMode_negModeIdx]
      set a : ℤ := ((k₁.val + 1 : ℕ) : ℤ); set b : ℤ := ((j₂'.val + 1 : ℕ) : ℤ)
      rw [cvsEntry_neg_left_eq_neg_right L D a b, cvsEntry_neg_neg L D a b]; ring
  · simp only [Matrix.fromBlocks_apply₂₂]
    simp_rw [cvsGalerkinMatrix_mul_parityOrthogonal_inr]
    rw [sum_parityOrthogonal_inr_mul, fourierMode_posModeIdx, fourierMode_negModeIdx,
      cvsOddSectorMatrix_apply]
    set a : ℤ := ((k₁.val + 1 : ℕ) : ℤ); set b : ℤ := ((k₂.val + 1 : ℕ) : ℤ)
    rw [cvsEntry_neg_left_eq_neg_right L D a b, cvsEntry_neg_neg L D a b]
    have htwo : (Real.sqrt 2)⁻¹ *
        ((Real.sqrt 2)⁻¹ * (cvsEntry L D a b - cvsEntry L D a (-b)) -
          (Real.sqrt 2)⁻¹ * (cvsEntry L D a (-b) - cvsEntry L D a b)) =
        ((Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹)) *
          (cvsEntry L D a b - cvsEntry L D a (-b)) := by ring
    rw [htwo, inv_sqrt_two_mul_two_mul_inv_sqrt_two, one_mul]

/-- The `(1, 2)` even-to-odd off-diagonal block of `(parityOrthogonal N)ᵀ * Q * parityOrthogonal N`
vanishes identically. -/
@[simp, grind =]
theorem parityOrthogonal_even_odd_block_eq_zero
    (N : ℕ) (L : ℝ) (D : ℝ → ℝ) (j : Fin (N + 1)) (k : Fin N) :
    ((parityOrthogonal N)ᵀ * cvsGalerkinMatrix N L D * parityOrthogonal N)
      (Sum.inl j) (Sum.inr k) = 0 := by
  rw [parityOrthogonal_conj_cvsGalerkinMatrix]; rfl

/-- The `(2, 1)` odd-to-even off-diagonal block of `(parityOrthogonal N)ᵀ * Q * parityOrthogonal N`
vanishes identically. -/
@[simp, grind =]
theorem parityOrthogonal_odd_even_block_eq_zero
    (N : ℕ) (L : ℝ) (D : ℝ → ℝ) (j : Fin N) (k : Fin (N + 1)) :
    ((parityOrthogonal N)ᵀ * cvsGalerkinMatrix N L D * parityOrthogonal N)
      (Sum.inr j) (Sum.inl k) = 0 := by
  rw [parityOrthogonal_conj_cvsGalerkinMatrix]; rfl

/-- Determinant factorization across the even and odd parity sectors:
`det (cvsGalerkinMatrix N L D) = det (cvsEvenSectorMatrix N L D) * det (cvsOddSectorMatrix N L D)`.
-/
theorem det_cvsGalerkinMatrix_eq_mul (N : ℕ) (L : ℝ) (D : ℝ → ℝ) :
    (cvsGalerkinMatrix N L D).det =
      (cvsEvenSectorMatrix N L D).det * (cvsOddSectorMatrix N L D).det := by
  let e : Fin (N + 1) ⊕ Fin N ≃ Fin (2 * N + 1) := Fintype.equivOfCardEq (by simp; omega)
  let Q : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ := (parityOrthogonal N).submatrix id e.symm
  let B : Matrix (Fin (N + 1) ⊕ Fin N) (Fin (N + 1) ⊕ Fin N) ℝ :=
    Matrix.fromBlocks (cvsEvenSectorMatrix N L D) 0 0 (cvsOddSectorMatrix N L D)
  have hQtQ : Qᵀ * Q = 1 := Matrix.ext fun a b ↦ by
    have h1 := congrFun (congrFun (transpose_parityOrthogonal_mul_self N) (e.symm a)) (e.symm b)
    simpa [Q, Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff] using h1
  have hdetQ : Qᵀ.det * Q.det = 1 := by rw [← Matrix.det_mul, hQtQ, Matrix.det_one]
  have hconj : Qᵀ * cvsGalerkinMatrix N L D * Q = B.submatrix e.symm e.symm :=
    Matrix.ext fun a b ↦ by
      have h := congrFun
        (congrFun (parityOrthogonal_conj_cvsGalerkinMatrix N L D) (e.symm a)) (e.symm b)
      simpa [Q, B, Matrix.mul_apply] using h
  have hdet := congrArg Matrix.det hconj
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdetQ, one_mul,
    Matrix.det_submatrix_equiv_self e.symm B] at hdet
  rw [hdet]
  exact Matrix.det_fromBlocks_zero₂₁ (cvsEvenSectorMatrix N L D) 0 (cvsOddSectorMatrix N L D)

/-- Trace additivity across the even and odd parity sectors:
`trace (cvsGalerkinMatrix N L D) = trace (cvsEvenSectorMatrix N L D) +
trace (cvsOddSectorMatrix N L D)`. -/
theorem trace_cvsGalerkinMatrix_eq_add (N : ℕ) (L : ℝ) (D : ℝ → ℝ) :
    (cvsGalerkinMatrix N L D).trace =
      (cvsEvenSectorMatrix N L D).trace + (cvsOddSectorMatrix N L D).trace := by
  have htr := congrArg Matrix.trace (parityOrthogonal_conj_cvsGalerkinMatrix N L D)
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, parityOrthogonal_mul_transpose_self,
    Matrix.one_mul] at htr
  rw [htr]; simp [Matrix.trace]

/-- Isometric lifting `v ↦ parityOrthogonal N *ᵥ Sum.elim v 0` of an even-sector vector
`v : Fin (N + 1) → ℝ` into the full `(2N + 1)`-dimensional Fourier mode space. -/
def evenSectorLift (N : ℕ) (v : Fin (N + 1) → ℝ) : Fin (2 * N + 1) → ℝ :=
  parityOrthogonal N *ᵥ Sum.elim v (0 : Fin N → ℝ)

/-- Definitional expansion of `evenSectorLift`. -/
theorem evenSectorLift_def (N : ℕ) (v : Fin (N + 1) → ℝ) :
    evenSectorLift N v = parityOrthogonal N *ᵥ Sum.elim v (0 : Fin N → ℝ) := rfl

private lemma parityOrthogonal_rev_inl (N : ℕ) (i : Fin (2 * N + 1)) (j : Fin (N + 1)) :
    parityOrthogonal N i.rev (Sum.inl j) = parityOrthogonal N i (Sum.inl j) := by
  have hrev_center : i.rev = centerIdx N ↔ i = centerIdx N :=
    ⟨fun h ↦ by simpa [rev_centerIdx] using congrArg Fin.rev h,
      fun h ↦ by rw [h, rev_centerIdx]⟩
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp only [parityOrthogonal_inl_zero]
    exact ite_congr (propext hrev_center) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · rw [parityOrthogonal_inl_succ_eq, parityOrthogonal_inl_succ_eq]
    have hp : i.rev = posModeIdx N k ↔ i = negModeIdx N k :=
      ⟨fun h ↦ by simpa [rev_posModeIdx] using congrArg Fin.rev h,
        fun h ↦ by rw [h, rev_negModeIdx]⟩
    have hn : i.rev = negModeIdx N k ↔ i = posModeIdx N k :=
      ⟨fun h ↦ by simpa [rev_negModeIdx] using congrArg Fin.rev h,
        fun h ↦ by rw [h, rev_posModeIdx]⟩
    congr 1
    rw [ite_congr (propext hp) (fun _ ↦ rfl) (fun _ ↦ rfl),
      ite_congr (propext hn) (fun _ ↦ rfl) (fun _ ↦ rfl), add_comm]

/-- Every vector lifted from the even sector is symmetric under `Fin.rev` (`i ↦ 2N - i`). -/
@[simp, grind =]
theorem evenSectorLift_rev (N : ℕ) (v : Fin (N + 1) → ℝ) (i : Fin (2 * N + 1)) :
    evenSectorLift N v i.rev = evenSectorLift N v i := by
  rw [evenSectorLift_def]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [parityOrthogonal_rev_inl]

/-- Euclidean norm preservation `∑ i, (evenSectorLift N v i)^2 = ∑ j, (v j)^2` under
`evenSectorLift`. -/
theorem sum_sq_evenSectorLift (N : ℕ) (v : Fin (N + 1) → ℝ) :
    (∑ i : Fin (2 * N + 1), (evenSectorLift N v i) ^ 2) = ∑ j : Fin (N + 1), (v j) ^ 2 := by
  have hdot : (evenSectorLift N v) ⬝ᵥ (evenSectorLift N v) =
      (Sum.elim v (0 : Fin N → ℝ)) ⬝ᵥ (Sum.elim v (0 : Fin N → ℝ)) := by
    rw [evenSectorLift_def, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
      transpose_parityOrthogonal_mul_self, Matrix.vecMul_one]
  simpa [dotProduct, sq] using hdot

/-- Every eigenvector `v` of `cvsEvenSectorMatrix N L D` with eigenvalue `μ` lifts via
`evenSectorLift N v` to an exact even-parity eigenvector of `cvsGalerkinMatrix N L D` with the
same eigenvalue `μ`. -/
theorem cvsGalerkinMatrix_mulVec_evenSectorLift
    (N : ℕ) (L : ℝ) (D : ℝ → ℝ) {v : Fin (N + 1) → ℝ} {μ : ℝ}
    (hv : cvsEvenSectorMatrix N L D *ᵥ v = μ • v) :
    cvsGalerkinMatrix N L D *ᵥ evenSectorLift N v = μ • evenSectorLift N v := by
  have hintertwine :
      cvsGalerkinMatrix N L D * parityOrthogonal N =
        parityOrthogonal N *
          Matrix.fromBlocks (cvsEvenSectorMatrix N L D) 0 0 (cvsOddSectorMatrix N L D) := by
    calc
      cvsGalerkinMatrix N L D * parityOrthogonal N =
          (parityOrthogonal N * (parityOrthogonal N)ᵀ) *
            (cvsGalerkinMatrix N L D * parityOrthogonal N) := by
        rw [parityOrthogonal_mul_transpose_self, Matrix.one_mul]
      _ = parityOrthogonal N *
            ((parityOrthogonal N)ᵀ * cvsGalerkinMatrix N L D * parityOrthogonal N) := by
        simp only [Matrix.mul_assoc]
      _ = parityOrthogonal N *
            Matrix.fromBlocks (cvsEvenSectorMatrix N L D) 0 0 (cvsOddSectorMatrix N L D) := by
        rw [parityOrthogonal_conj_cvsGalerkinMatrix]
  rw [evenSectorLift_def, Matrix.mulVec_mulVec, hintertwine, ← Matrix.mulVec_mulVec,
    Matrix.fromBlocks_mulVec, ← Matrix.mulVec_smul]
  congr 1; ext x; rcases x with j | k <;> simp [hv]

/-! ### 2. Smallest eigenvalue versus smallest-positive eigenvalue -/

section SmallestPosEigenvalue
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

/-- The overall smallest eigenvalue `inf_i λ_i` of a real symmetric (`IsHermitian`) matrix `A`. -/
def minEigenvalue (hA : A.IsHermitian) : ℝ := sInf (Set.range hA.eigenvalues)

/-- Definitional expansion of `minEigenvalue`. -/
theorem minEigenvalue_def (hA : A.IsHermitian) :
    minEigenvalue hA = sInf (Set.range hA.eigenvalues) := rfl

/-- The set `{μ ∈ range (hA.eigenvalues) | 0 < μ}` of strictly positive eigenvalues of `A`. -/
def posEigenvalueSet (hA : A.IsHermitian) : Set ℝ := {μ ∈ Set.range hA.eigenvalues | 0 < μ}

/-- Definitional expansion of `posEigenvalueSet`. -/
theorem posEigenvalueSet_def (hA : A.IsHermitian) :
    posEigenvalueSet hA = {μ ∈ Set.range hA.eigenvalues | 0 < μ} := rfl

/-- The smallest strictly positive eigenvalue `inf {λ_i | 0 < λ_i}` of `A`. -/
def smallestPosEigenvalue (hA : A.IsHermitian) : ℝ := sInf (posEigenvalueSet hA)

/-- Definitional expansion of `smallestPosEigenvalue`. -/
theorem smallestPosEigenvalue_def (hA : A.IsHermitian) :
    smallestPosEigenvalue hA = sInf (posEigenvalueSet hA) := rfl

/-- Number of strictly negative eigenvalues of `A`, counted with multiplicity across `ι`. -/
def negEigenvalueCount (hA : A.IsHermitian) : ℕ :=
  (Finset.univ.filter fun i ↦ hA.eigenvalues i < 0).card

/-- Definitional expansion of `negEigenvalueCount`. -/
theorem negEigenvalueCount_def (hA : A.IsHermitian) :
    negEigenvalueCount hA = (Finset.univ.filter fun i ↦ hA.eigenvalues i < 0).card := rfl

/-- A positive-definite real symmetric matrix has zero negative eigenvalues. -/
theorem negEigenvalueCount_eq_zero_of_posDef (hA : A.IsHermitian) (hpos : A.PosDef) :
    negEigenvalueCount hA = 0 := by
  rw [negEigenvalueCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun i _ ↦ not_lt_of_gt (hpos.eigenvalues_pos i)

/-- On a nonempty index type, a positive-definite matrix has a nonempty positive eigenvalue set. -/
theorem posEigenvalueSet_nonempty_of_posDef [Nonempty ι] (hA : A.IsHermitian) (hpos : A.PosDef) :
    (posEigenvalueSet hA).Nonempty :=
  let ⟨i₀⟩ := ‹Nonempty ι›; ⟨hA.eigenvalues i₀, ⟨i₀, rfl⟩, hpos.eigenvalues_pos i₀⟩

/-- Whenever `posEigenvalueSet hA` is nonempty, `0 < smallestPosEigenvalue hA`. -/
theorem smallestPosEigenvalue_pos_of_nonempty (hA : A.IsHermitian)
    (hne : (posEigenvalueSet hA).Nonempty) : 0 < smallestPosEigenvalue hA := by
  have hfin : (posEigenvalueSet hA).Finite :=
    (Set.finite_range hA.eigenvalues).subset fun _ h ↦ h.1
  have hmem : smallestPosEigenvalue hA ∈ closure (posEigenvalueSet hA) :=
    csInf_mem_closure hne hfin.bddBelow
  rw [hfin.isClosed.closure_eq] at hmem; exact hmem.2

/-- On a nonempty index type, `0 < smallestPosEigenvalue hA` for every positive-definite `A`. -/
theorem smallestPosEigenvalue_pos_of_posDef [Nonempty ι] (hA : A.IsHermitian) (hpos : A.PosDef) :
    0 < smallestPosEigenvalue hA :=
  smallestPosEigenvalue_pos_of_nonempty hA (posEigenvalueSet_nonempty_of_posDef hA hpos)

/-- **Matrix-positive regime**: when `A` is positive definite, `smallestPosEigenvalue =
minEigenvalue`. -/
theorem smallestPosEigenvalue_eq_minEigenvalue_of_posDef
    (hA : A.IsHermitian) (hpos : A.PosDef) : smallestPosEigenvalue hA = minEigenvalue hA := by
  rw [smallestPosEigenvalue_def, minEigenvalue_def]; congr 1; ext μ
  simp only [posEigenvalueSet_def, Set.mem_sep_iff, and_iff_left_iff_imp]
  rintro ⟨i, rfl⟩; exact hpos.eigenvalues_pos i

/-- **Negative-block regime**: when `0 < negEigenvalueCount hA` and `posEigenvalueSet hA` is
nonempty, `minEigenvalue hA < 0`, `0 < smallestPosEigenvalue hA`, and the two differ. -/
theorem minEigenvalue_lt_zero_and_lt_smallestPosEigenvalue
    (hA : A.IsHermitian) (hneg : 0 < negEigenvalueCount hA)
    (hpos : (posEigenvalueSet hA).Nonempty) :
    minEigenvalue hA < 0 ∧ 0 < smallestPosEigenvalue hA ∧
      smallestPosEigenvalue hA ≠ minEigenvalue hA := by
  rw [negEigenvalueCount_def, Finset.card_pos] at hneg; obtain ⟨i, hi⟩ := hneg
  have hmin_neg : minEigenvalue hA < 0 :=
    (csInf_le (Set.finite_range hA.eigenvalues).bddBelow ⟨i, rfl⟩).trans_lt
      (Finset.mem_filter.mp hi).2
  have hsmall_pos : 0 < smallestPosEigenvalue hA := smallestPosEigenvalue_pos_of_nonempty hA hpos
  exact ⟨hmin_neg, hsmall_pos, (hmin_neg.trans hsmall_pos).ne'⟩

/-- Under `0 < negEigenvalueCount hA` and `(posEigenvalueSet hA).Nonempty`,
`smallestPosEigenvalue hA ≠ minEigenvalue hA`. -/
theorem smallestPosEigenvalue_ne_minEigenvalue_of_negEigenvalueCount_pos
    (hA : A.IsHermitian) (hneg : 0 < negEigenvalueCount hA)
    (hpos : (posEigenvalueSet hA).Nonempty) : smallestPosEigenvalue hA ≠ minEigenvalue hA :=
  (minEigenvalue_lt_zero_and_lt_smallestPosEigenvalue hA hneg hpos).2.2

end SmallestPosEigenvalue

/-! ### 3. Backward-error eigenvalue floor and Davis–Kahan eigenvector stability -/

section BackwardErrorAndGap
open scoped Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Backward-error eigenvalue perturbation bound**: if `‖Q' - Q‖ ≤ ε * ‖Q‖`, every sorted
eigenvalue shifts by at most `ε * ‖Q‖`. -/
theorem abs_eigenvalues₀_sub_le_backwardError
    {Q Q' : Matrix ι ι ℝ} (hQ : Q.IsHermitian) (hQ' : Q'.IsHermitian) {ε : ℝ}
    (herr : ‖Q' - Q‖ ≤ ε * ‖Q‖) (k : Fin (Fintype.card ι)) :
    |hQ'.eigenvalues₀ k - hQ.eigenvalues₀ k| ≤ ε * ‖Q‖ :=
  (hQ'.abs_eigenvalues₀_sub_le_norm hQ k).trans herr

/-- Concrete specialization at unit roundoff `ε ≤ 10^{-80}` and `‖Q‖ ≤ 6`, certifying the
`6 × 10^{-80}` backward-error floor. -/
theorem abs_eigenvalues₀_sub_le_floor80
    {Q Q' : Matrix ι ι ℝ} (hQ : Q.IsHermitian) (hQ' : Q'.IsHermitian) {ε : ℝ}
    (hε : ε ≤ (10 : ℝ) ^ (-80 : ℤ)) (hQnorm : ‖Q‖ ≤ 6)
    (herr : ‖Q' - Q‖ ≤ ε * ‖Q‖) (k : Fin (Fintype.card ι)) :
    |hQ'.eigenvalues₀ k - hQ.eigenvalues₀ k| ≤ 6 * (10 : ℝ) ^ (-80 : ℤ) :=
  (abs_eigenvalues₀_sub_le_backwardError hQ hQ' herr k).trans <|
    (mul_le_mul hε hQnorm (norm_nonneg Q) (by positivity)).trans_eq (by ring)

/-- **Davis–Kahan–Parlett eigenvector stability**: if `v` is an exact unit eigenvector of `Q + E`
with eigenvalue `μ` and `0 < hQ.eigengap μ i`, then
`sin (vecAngle ℝ v (hQ.eigenvectorBasis i)) ≤ ‖E‖ / hQ.eigengap μ i`. -/
theorem sin_vecAngle_eigenvector_le_div_eigengap [Nontrivial ι]
    {Q E : Matrix ι ι ℝ} (hQ : Q.IsHermitian) {v : EuclideanSpace ℝ ι} (hv : ‖v‖ = 1)
    {μ : ℝ} (heig : Matrix.toEuclideanLin (Q + E) v = μ • v) (i : ι)
    (hgap : 0 < hQ.eigengap μ i) :
    Real.sin (Submodule.vecAngle ℝ v (hQ.eigenvectorBasis i)) ≤ ‖E‖ / hQ.eigengap μ i := by
  have hres : Matrix.toEuclideanLin Q v - μ • v = -(Matrix.toEuclideanLin E v) := by
    have hadd : Matrix.toEuclideanLin Q v + Matrix.toEuclideanLin E v = μ • v := by
      simpa only [map_add, LinearMap.add_apply] using heig
    rw [← hadd]; abel
  have hEv_le : ‖Matrix.toEuclideanLin E v‖ ≤ ‖E‖ := by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (𝕜 := ℝ)]
    exact (ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) E) v).trans_eq
      (by rw [Matrix.l2_opNorm_toEuclideanCLM, hv, mul_one])
  have hbase : Real.sin (Submodule.vecAngle ℝ v (hQ.eigenvectorBasis i)) ≤
      ‖Matrix.toEuclideanLin Q v - μ • v‖ / hQ.eigengap μ i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      hQ.sin_vecAngle_le_norm_residual_div_eigengap hv μ i hgap
  rw [hres, norm_neg] at hbase
  exact hbase.trans (div_le_div_of_nonneg_right hEv_le hgap.le)

/-- Relative backward-error form of `sin_vecAngle_eigenvector_le_div_eigengap` when
`‖E‖ ≤ ε * ‖Q‖`. -/
theorem sin_vecAngle_eigenvector_le_backwardError_div_eigengap [Nontrivial ι]
    {Q E : Matrix ι ι ℝ} (hQ : Q.IsHermitian) {v : EuclideanSpace ℝ ι} (hv : ‖v‖ = 1)
    {μ ε : ℝ} (heig : Matrix.toEuclideanLin (Q + E) v = μ • v) (herr : ‖E‖ ≤ ε * ‖Q‖)
    (i : ι) (hgap : 0 < hQ.eigengap μ i) :
    Real.sin (Submodule.vecAngle ℝ v (hQ.eigenvectorBasis i)) ≤
      (ε * ‖Q‖) / hQ.eigengap μ i :=
  (sin_vecAngle_eigenvector_le_div_eigengap hQ hv heig i hgap).trans
    (div_le_div_of_nonneg_right herr hgap.le)

end BackwardErrorAndGap

/-! ### 4. Effective support `k_eff`, eigenvector overlap, bulk invariants, and Brody law -/

/-- Cumulative squared eigenvector weight `S_k = ∑_{j < k} |v_j|^2` across the first `k` modes of
`v : EuclideanSpace ℝ (Fin M)`. -/
def cumulativeWeight {M : ℕ} (v : EuclideanSpace ℝ (Fin M)) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ (j : ℕ) < k), (v j) ^ 2

/-- Definitional expansion of `cumulativeWeight`. -/
theorem cumulativeWeight_def {M : ℕ} (v : EuclideanSpace ℝ (Fin M)) (k : ℕ) :
    cumulativeWeight v k = ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ (j : ℕ) < k), (v j) ^ 2 := rfl

/-- At `k = 0`, `cumulativeWeight v 0 = 0`. -/
@[simp, grind =]
theorem cumulativeWeight_zero {M : ℕ} (v : EuclideanSpace ℝ (Fin M)) :
    cumulativeWeight v 0 = 0 := by simp [cumulativeWeight]

/-- At `k = M`, `cumulativeWeight v M` equals the full squared Euclidean norm `‖v‖ ^ 2`. -/
@[simp, grind =]
theorem cumulativeWeight_full {M : ℕ} (v : EuclideanSpace ℝ (Fin M)) :
    cumulativeWeight v M = ‖v‖ ^ 2 := by
  rw [cumulativeWeight_def, EuclideanSpace.real_norm_sq_eq]
  have hfilter : (Finset.univ.filter fun j : Fin M ↦ (j : ℕ) < M) = Finset.univ :=
    Finset.filter_eq_self.mpr fun j _ ↦ j.isLt
  rw [hfilter]

/-- Monotonicity of `cumulativeWeight v` in the mode cutoff `k`. -/
theorem cumulativeWeight_mono {M : ℕ} (v : EuclideanSpace ℝ (Fin M)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    cumulativeWeight v k₁ ≤ cumulativeWeight v k₂ := by
  rw [cumulativeWeight_def, cumulativeWeight_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ sq_nonneg _
  intro j hj; rw [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, lt_of_lt_of_le hj.2 hk⟩

/-- Effective eigenvector support `k_eff(ε) = inf {k ≤ M | 1 - S_k < ε}` at tail tolerance `ε`. -/
def effectiveSupport {M : ℕ} (v : EuclideanSpace ℝ (Fin M)) (ε : ℝ) : ℕ :=
  sInf {k : ℕ | k ≤ M ∧ 1 - cumulativeWeight v k < ε}

/-- Definitional expansion of `effectiveSupport`. -/
theorem effectiveSupport_def {M : ℕ} (v : EuclideanSpace ℝ (Fin M)) (ε : ℝ) :
    effectiveSupport v ε = sInf {k : ℕ | k ≤ M ∧ 1 - cumulativeWeight v k < ε} := rfl

private lemma effectiveSupport_set_nonempty {M : ℕ} {v : EuclideanSpace ℝ (Fin M)} (hv : ‖v‖ = 1)
    {ε : ℝ} (hε : 0 < ε) :
    {k : ℕ | k ≤ M ∧ 1 - cumulativeWeight v k < ε}.Nonempty :=
  ⟨M, le_rfl, by rw [cumulativeWeight_full, hv, one_pow, sub_self]; exact hε⟩

/-- For a unit vector `v` and `0 < ε`, `effectiveSupport v ε ≤ M`. -/
theorem effectiveSupport_le {M : ℕ} {v : EuclideanSpace ℝ (Fin M)} (hv : ‖v‖ = 1)
    {ε : ℝ} (hε : 0 < ε) : effectiveSupport v ε ≤ M :=
  (Nat.sInf_mem (effectiveSupport_set_nonempty hv hε)).1

/-- For a unit vector `v` and `0 < ε`, `1 - cumulativeWeight v (effectiveSupport v ε) < ε`. -/
theorem one_sub_cumulativeWeight_effectiveSupport_lt {M : ℕ} {v : EuclideanSpace ℝ (Fin M)}
    (hv : ‖v‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    1 - cumulativeWeight v (effectiveSupport v ε) < ε :=
  (Nat.sInf_mem (effectiveSupport_set_nonempty hv hε)).2

/-- For a unit vector `v` and `0 < ε ≤ 1`, `1 ≤ effectiveSupport v ε`. -/
theorem one_le_effectiveSupport {M : ℕ} {v : EuclideanSpace ℝ (Fin M)} (hv : ‖v‖ = 1)
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1) : 1 ≤ effectiveSupport v ε := by
  have hmem := Nat.sInf_mem (effectiveSupport_set_nonempty hv hε)
  change effectiveSupport v ε ∈ {k : ℕ | k ≤ M ∧ 1 - cumulativeWeight v k < ε} at hmem
  by_contra hlt
  have h0 : effectiveSupport v ε = 0 := by omega
  have htail := hmem.2
  rw [h0, cumulativeWeight_zero, sub_zero] at htail; linarith

/-- Antitonicity of `effectiveSupport`: `ε₁ ≤ ε₂ → effectiveSupport v ε₂ ≤ effectiveSupport v ε₁`.
-/
theorem effectiveSupport_antitone {M : ℕ} {v : EuclideanSpace ℝ (Fin M)} (hv : ‖v‖ = 1)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (h12 : ε₁ ≤ ε₂) :
    effectiveSupport v ε₂ ≤ effectiveSupport v ε₁ :=
  csInf_le_csInf (OrderBot.bddBelow _) (effectiveSupport_set_nonempty hv hε₁)
    fun _ ⟨hkM, hlt⟩ ↦ ⟨hkM, hlt.trans_le h12⟩

section OverlapAndBulk

open scoped InnerProductSpace

/-- Sign-invariant eigenvector overlap `q(u, v) = |⟪u, v⟫_ℝ|` in a real inner product space. -/
def eigenvectorOverlap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) : ℝ :=
  |⟪u, v⟫_ℝ|

/-- Definitional expansion of `eigenvectorOverlap`. -/
theorem eigenvectorOverlap_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : eigenvectorOverlap u v = |⟪u, v⟫_ℝ| := rfl

/-- Nonnegativity of `eigenvectorOverlap`. -/
theorem eigenvectorOverlap_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : 0 ≤ eigenvectorOverlap u v := abs_nonneg _

/-- Symmetry `eigenvectorOverlap u v = eigenvectorOverlap v u`. -/
theorem eigenvectorOverlap_comm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : eigenvectorOverlap u v = eigenvectorOverlap v u := by
  rw [eigenvectorOverlap_def, eigenvectorOverlap_def, real_inner_comm]

/-- Sign invariance `eigenvectorOverlap (-u) v = eigenvectorOverlap u v`. -/
@[simp, grind =]
theorem eigenvectorOverlap_neg_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : eigenvectorOverlap (-u) v = eigenvectorOverlap u v := by
  rw [eigenvectorOverlap_def, eigenvectorOverlap_def, inner_neg_left, abs_neg]

/-- Sign invariance `eigenvectorOverlap u (-v) = eigenvectorOverlap u v`. -/
@[simp, grind =]
theorem eigenvectorOverlap_neg_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : eigenvectorOverlap u (-v) = eigenvectorOverlap u v := by
  rw [eigenvectorOverlap_def, eigenvectorOverlap_def, inner_neg_right, abs_neg]

/-- Cauchy–Schwarz upper bound `eigenvectorOverlap u v ≤ 1` for unit vectors `u, v`. -/
theorem eigenvectorOverlap_le_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : eigenvectorOverlap u v ≤ 1 := by
  rw [eigenvectorOverlap_def]
  exact (abs_real_inner_le_norm u v).trans_eq (by rw [hu, hv, mul_one])

/-- Exact chordal-distance identity `min (‖u - v‖^2) (‖u + v‖^2) = 2 * (1 - eigenvectorOverlap u v)`
for unit vectors `u` and `v`. -/
theorem min_norm_sub_sq_norm_add_sq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    min (‖u - v‖ ^ 2) (‖u + v‖ ^ 2) = 2 * (1 - eigenvectorOverlap u v) := by
  rw [norm_sub_sq_real, norm_add_sq_real, hu, hv, eigenvectorOverlap_def]
  by_cases h : 0 ≤ ⟪u, v⟫_ℝ
  · rw [abs_of_nonneg h, min_eq_left (by linarith)]; ring
  · rw [abs_of_neg (lt_of_not_ge h), min_eq_right (by linarith)]; ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius-norm spectral identity**: the squared Frobenius norm `‖A‖_F^2` of a real symmetric
matrix equals `∑ i, (hA.eigenvalues i)^2`. -/
theorem frobenius_norm_sq_eq_sum_eigenvalues_sq (hA : A.IsHermitian) :
    ‖A‖ ^ 2 = ∑ i : ι, (hA.eigenvalues i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hA.eq]
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  let D : Matrix ι ι ℝ := Matrix.diagonal hA.eigenvalues
  have hspec : A = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hU_left : star U * U = 1 := hA.eigenvectorUnitary.prop.1
  have hAA : A * A = U * (D * D) * star U := by
    calc
      A * A = (U * D * star U) * (U * D * star U) := by rw [hspec]
      _ = U * D * (star U * U) * D * star U := by simp [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by simp [hU_left, Matrix.mul_assoc]
  rw [hAA, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_left, Matrix.one_mul]
  simp [D, Matrix.diagonal_mul_diagonal, Matrix.trace, sq]

end OverlapAndBulk

section TraceDetHeatKernel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

/-- Trace of a real symmetric matrix equals the sum of its eigenvalues. -/
theorem trace_eq_sum_eigenvalues_real (hA : A.IsHermitian) :
    A.trace = ∑ i : ι, hA.eigenvalues i := by simpa using hA.trace_eq_sum_eigenvalues

/-- **Log-determinant spectral identity**: for nonsingular `A` (`A.det ≠ 0`),
`log |det A| = ∑ i, log |hA.eigenvalues i|`. -/
theorem log_abs_det_eq_sum_log_abs_eigenvalues (hA : A.IsHermitian) (hdet : A.det ≠ 0) :
    Real.log |A.det| = ∑ i : ι, Real.log |hA.eigenvalues i| := by
  have hprod : A.det = ∏ i : ι, hA.eigenvalues i := by simpa using hA.det_eq_prod_eigenvalues
  have hne : ∀ i ∈ (Finset.univ : Finset ι), |hA.eigenvalues i| ≠ 0 := by
    intro i _; rw [hprod, Finset.prod_ne_zero_iff] at hdet
    exact abs_ne_zero.mpr (hdet i (Finset.mem_univ i))
  rw [hprod, Finset.abs_prod, Real.log_prod hne]

/-- **Heat-kernel trace identity**: `trace (exp (-t • A)) = ∑ i, exp (-t * hA.eigenvalues i)`. -/
theorem trace_exp_neg_smul_eq_sum_exp (hA : A.IsHermitian) (t : ℝ) :
    (NormedSpace.exp (-t • A)).trace = ∑ i : ι, Real.exp (-t * hA.eigenvalues i) := by
  let u : (Matrix ι ι ℝ)ˣ := Unitary.toUnits hA.eigenvectorUnitary
  let d : ι → ℝ := fun i ↦ -t * hA.eigenvalues i
  have hA_eq : A = (u : Matrix ι ι ℝ) * Matrix.diagonal hA.eigenvalues * (↑u⁻¹ : Matrix ι ι ℝ) := by
    simpa [u, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hspec : -t • A = (u : Matrix ι ι ℝ) * Matrix.diagonal d * (↑u⁻¹ : Matrix ι ι ℝ) := by
    ext i j
    have hij := congrFun (congrFun hA_eq i) j
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [hij]
    simp [Matrix.mul_apply, Matrix.diagonal_apply, d, Finset.mul_sum, mul_assoc, mul_left_comm]
  rw [hspec, Matrix.exp_units_conj u (Matrix.diagonal d), Matrix.exp_diagonal,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq, Pi.exp_def,
    ← Real.exp_eq_exp_ℝ, d]

/-- Strict positivity `0 < trace (exp (-t • A))` of the heat-kernel trace on a nonempty index type.
-/
theorem trace_exp_neg_smul_pos [Nonempty ι] (hA : A.IsHermitian) (t : ℝ) :
    0 < (NormedSpace.exp (-t • A)).trace := by
  rw [trace_exp_neg_smul_eq_sum_exp hA t]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

end TraceDetHeatKernel

section BrodyDistribution

/-- Scale parameter `b(β) = Γ((β + 2) / (β + 1))^{β + 1}` of the unit-mean Brody distribution. -/
def brodyScale (β : ℝ) : ℝ := (Real.Gamma ((β + 2) / (β + 1))) ^ (β + 1)

/-- Definitional expansion of `brodyScale`. -/
theorem brodyScale_def (β : ℝ) : brodyScale β = (Real.Gamma ((β + 2) / (β + 1))) ^ (β + 1) := rfl

/-- Strict positivity `0 < brodyScale β` for `-1 < β`. -/
theorem brodyScale_pos {β : ℝ} (hβ : -1 < β) : 0 < brodyScale β := by
  rw [brodyScale_def]
  exact Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (div_pos (by linarith) (by linarith))) (β + 1)

/-- Brody nearest-neighbor spacing density
`P_β(s) = (β + 1) b(β) s^β exp(-b(β) s^{β + 1})` on `[0, ∞)` (extended by `0` on `(-∞, 0)`). -/
def brodyDensity (β s : ℝ) : ℝ :=
  if 0 ≤ s then (β + 1) * brodyScale β * s ^ β * Real.exp (-brodyScale β * s ^ (β + 1)) else 0

/-- Definitional expansion of `brodyDensity`. -/
theorem brodyDensity_def (β s : ℝ) :
    brodyDensity β s =
      if 0 ≤ s then (β + 1) * brodyScale β * s ^ β * Real.exp (-brodyScale β * s ^ (β + 1))
      else 0 := rfl

/-- Pointwise nonnegativity `0 ≤ brodyDensity β s` for `0 ≤ β`. -/
theorem brodyDensity_nonneg {β : ℝ} (hβ : 0 ≤ β) (s : ℝ) : 0 ≤ brodyDensity β s := by
  rw [brodyDensity_def]
  split_ifs with hs
  · have hb : 0 < brodyScale β := brodyScale_pos (by linarith)
    have hsβ : 0 ≤ s ^ β := Real.rpow_nonneg hs β
    positivity
  · exact le_rfl

/-- At `β = 0`, `brodyScale 0 = 1`. -/
@[simp, grind =]
theorem brodyScale_zero : brodyScale 0 = 1 := by
  rw [brodyScale_def]; norm_num [Real.Gamma_two]

/-- **Poisson spacing specialization (`β = 0`)**: for `0 ≤ s`, `brodyDensity 0 s = exp (-s)`. -/
theorem brodyDensity_zero {s : ℝ} (hs : 0 ≤ s) : brodyDensity 0 s = Real.exp (-s) := by
  rw [brodyDensity_def, ite_eq_left hs, brodyScale_zero]; simp

/-- At `β = 1`, `brodyScale 1 = π / 4`. -/
@[simp, grind =]
theorem brodyScale_one : brodyScale 1 = Real.pi / 4 := by
  rw [brodyScale_def]
  rw [show ((1 : ℝ) + 2) / ((1 : ℝ) + 1) = 1 / 2 + 1 by norm_num,
    show ((1 : ℝ) + 1) = (2 : ℝ) by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, Real.rpow_two,
    mul_pow, Real.sq_sqrt Real.pi_nonneg]
  ring

/-- **Wigner GOE surmise specialization (`β = 1`)**: for `0 ≤ s` (in particular `0 < s`),
`brodyDensity 1 s = (π / 2) * s * exp (-π * s^2 / 4)`. -/
theorem brodyDensity_one {s : ℝ} (hs : 0 ≤ s) :
    brodyDensity 1 s = (Real.pi / 2) * s * Real.exp (-Real.pi * s ^ 2 / 4) := by
  rw [brodyDensity_def, ite_eq_left hs, brodyScale_one, show ((1 : ℝ) + 1) = (2 : ℝ) by norm_num,
    Real.rpow_one, Real.rpow_two]
  congr 1 <;> [ring; (congr 1; ring)]

/-- **Brody density normalization**: for every `0 ≤ β`, `∫_{s > 0} P_β(s) ds = 1`. -/
theorem integral_brodyDensity_Ioi {β : ℝ} (hβ : 0 ≤ β) :
    (∫ s in Set.Ioi (0 : ℝ), brodyDensity β s) = 1 := by
  have hp : 0 < β + 1 := by linarith
  have hq : -1 < β := by linarith
  have hb : 0 < brodyScale β := brodyScale_pos hq
  have hcongr :
      (∫ s in Set.Ioi (0 : ℝ), brodyDensity β s) =
        ((β + 1) * brodyScale β) *
          ∫ s in Set.Ioi (0 : ℝ), s ^ β * Real.exp (-brodyScale β * s ^ (β + 1)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [brodyDensity_def, ite_eq_left (le_of_lt hs)]; ring
  rw [hcongr, integral_rpow_mul_exp_neg_mul_rpow hp hq hb]
  have hdiv : (β + 1) / (β + 1) = 1 := div_self hp.ne'
  rw [hdiv, show -(β + 1) / (β + 1) = -1 by rw [neg_div, hdiv], Real.Gamma_one, Real.rpow_neg_one]
  field_simp [hp.ne', hb.ne']

/-- **Brody unit mean spacing**: for every `0 ≤ β`, `∫_{s > 0} s P_β(s) ds = 1`. -/
theorem integral_mul_brodyDensity_Ioi {β : ℝ} (hβ : 0 ≤ β) :
    (∫ s in Set.Ioi (0 : ℝ), s * brodyDensity β s) = 1 := by
  have hp : 0 < β + 1 := by linarith
  have hq : -1 < β + 1 := by linarith
  have hb : 0 < brodyScale β := brodyScale_pos (by linarith)
  set G : ℝ := Real.Gamma ((β + 2) / (β + 1))
  have hG : 0 < G := Real.Gamma_pos_of_pos (div_pos (by linarith) hp)
  have hcongr :
      (∫ s in Set.Ioi (0 : ℝ), s * brodyDensity β s) =
        ((β + 1) * brodyScale β) *
          ∫ s in Set.Ioi (0 : ℝ), s ^ (β + 1) * Real.exp (-brodyScale β * s ^ (β + 1)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs_pos : 0 < s := hs
    rw [brodyDensity_def, ite_eq_left hs_pos.le, Real.rpow_add hs_pos β 1, Real.rpow_one]; ring
  rw [hcongr, integral_rpow_mul_exp_neg_mul_rpow hp hq hb]
  have hpow : brodyScale β ^ (-(β + 2) / (β + 1)) = G ^ (-(β + 2)) := by
    rw [brodyScale_def, ← Real.rpow_mul hG.le]; congr 1; field_simp [hp.ne']
  have hmulG : brodyScale β * G ^ (-(β + 2)) * G = 1 := by
    rw [brodyScale_def, ← Real.rpow_add hG, show β + 1 + -(β + 2) = (-1 : ℝ) by ring,
      Real.rpow_neg_one, inv_mul_cancel₀ hG.ne']
  rw [show β + 1 + 1 = β + 2 by ring, hpow]
  calc
    (β + 1) * brodyScale β * (G ^ (-(β + 2)) * (1 / (β + 1)) * G) =
        ((β + 1) * (1 / (β + 1))) * (brodyScale β * G ^ (-(β + 2)) * G) := by ring
    _ = 1 := by rw [mul_one_div_cancel hp.ne', one_mul, hmulG]

end BrodyDistribution

end Papers.arxiv_2605_20224
