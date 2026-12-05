module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neophytos Charalambides, Mert Pilanci,
   Alfred O. Hero, "Approximate Matrix Multiplication through Joint Leverage Score Sampling",
   arXiv:2610.29466 (v1), https://arxiv.org/abs/2610.29466. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachUniversality.Hadamard
public import Papers.arxiv_2610_29466.ApproximationGuarantees
public import Papers.arxiv_2610_29466.ProjectionLeverage
public import Papers.arxiv_2610_29466.RademacherMoments

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Surrogate `CR-MM` Spectral Guarantee and Data-Oblivious SRHT Sampling

This module formalizes the surrogate row-norm-product (`CR-MM`) spectral approximate matrix
multiplication guarantee and the data-oblivious Subsampled Randomized Hadamard Transform (SRHT)
sampling guarantees of Neophytos Charalambides, Mert Pilanci, and Alfred O. Hero, *Approximate
Matrix Multiplication through Joint Leverage Score Sampling* (`arXiv:2610.29466v1`,
`latex_version.tex`, lines 822–881). All results in this module are
proved under standard Lean axioms.

## Main declarations

- **Surrogate `CR-MM` spectral guarantees**:
  `Papers.arxiv_2610_29466.crSurrogateBeta`,
  `Papers.arxiv_2610_29466.rowNormProdSum_pos_of_minSingularValue_pos`,
  `Papers.arxiv_2610_29466.crSurrogateBeta_mul_jointLeveragePMF_le_crPMF`,
  `Papers.arxiv_2610_29466.sp_guar_CR_general_eps`,
  `Papers.arxiv_2610_29466.sp_guar_CR`,
  `Papers.arxiv_2610_29466.sp_guar_CR_canonicalThinSVD`,
  `Papers.arxiv_2610_29466.sp_guar_CR_product_error`.
- **Uniform row subsampling and SRHT preconditioning (`\eqref{omega_un_sampling}`)**:
  `Papers.arxiv_2610_29466.uniformRowPMF`,
  `Papers.arxiv_2610_29466.uniformSubsampleSketch`,
  `Papers.arxiv_2610_29466.normalizedWalsh`,
  `Papers.arxiv_2610_29466.rademacherDiag`,
  `Papers.arxiv_2610_29466.srhtPreconditioner`,
  `Papers.arxiv_2610_29466.srhtPreconditioner_transpose_mul_self`,
  `Papers.arxiv_2610_29466.srht_flattens_orthonormal_leverageScores`.
- **Data-oblivious AMM concentration guarantee and witness**:
  `Papers.arxiv_2610_29466.cor_data_obl`,
  `Papers.arxiv_2610_29466.srht_oblivious_nonvacuous_witness`.

## Source correspondence

- `latex_version.tex`, Proposition 16 (`\label{sp_guar_CR}`, lines
  841–850), SRHT subsection and uniform subsampling sketch
  (`\eqref{omega_un_sampling}`, lines 853–866), and Corollary 17 (`\label{cor_data_obl}`,
  `arXiv:2610.29466v1`, lines 867–881).

## Formalization Notes

Because `\label{sp_guar_CR}` and `\label{cor_data_obl}` specialize `\label{general_thm}` (see
`ApproximationGuarantees.lean` and `GuaranteesCounterexamples.lean`), `sp_guar_CR` and
`cor_data_obl` inherit the repaired variance-envelope condition `assVariance` and bounded
tolerance `ε ≤ 1` (`sp_guar_CR_general_eps` retains the explicit `1 + ε / 3` factor for arbitrary
`ε > 0`).
-/

public section
noncomputable section
namespace Papers.arxiv_2610_29466

open Finset Matrix MeasureTheory NormedSpace ProbabilityTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

private lemma eq_mul_transpose_mul_of_range_le {N d K : ℕ} {U : Matrix (Fin N) (Fin d) ℝ}
    {A : Matrix (Fin N) (Fin K) ℝ} (hU : Uᵀ * U = 1)
    (hAU : LinearMap.range A.toEuclideanLin ≤ LinearMap.range U.toEuclideanLin) :
    A = U * (Uᵀ * A) := by
  ext i j; obtain ⟨y, hy⟩ := hAU ⟨EuclideanSpace.single j 1, rfl⟩
  have hy' : U *ᵥ y.ofLp = A *ᵥ Pi.single j 1 := by
    simpa [EuclideanSpace.single, PiLp.ofLp_single] using congrArg WithLp.ofLp hy
  have hy_eq : y.ofLp = Uᵀ *ᵥ (A *ᵥ Pi.single j 1) := by
    rw [← one_mulVec y.ofLp, ← hU, ← Matrix.mulVec_mulVec, hy']
  have hcol := congrFun (show (U * (Uᵀ * A)) *ᵥ Pi.single j 1 = A *ᵥ Pi.single j 1 by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hy_eq, hy']) i
  simpa only [mulVec_single_one, col_apply] using hcol.symm

private lemma range_le_of_eq_mul {N d K : ℕ} {U : Matrix (Fin N) (Fin d) ℝ}
    {A : Matrix (Fin N) (Fin K) ℝ} {R : Matrix (Fin d) (Fin K) ℝ} (hA : A = U * R) :
    LinearMap.range A.toEuclideanLin ≤ LinearMap.range U.toEuclideanLin := by
  rintro _ ⟨x, rfl⟩
  exact ⟨R.toEuclideanLin x, WithLp.ofLp_injective 2 (by simp [hA, Matrix.mulVec_mulVec])⟩

private lemma l2_opNorm_le_one_of_orthonormal {m n : ℕ} {U : Matrix (Fin m) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) : ‖U‖ ≤ 1 := by
  have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self U, conjTranspose_eq_transpose_of_trivial, hU]
    exact l2_opNorm_one_le
  nlinarith [norm_nonneg U]

private lemma l2_opNorm_mul_of_orthonormal {m n k : ℕ} {F : Matrix (Fin m) (Fin n) ℝ}
    (hF : Fᵀ * F = 1) (A : Matrix (Fin n) (Fin k) ℝ) : ‖F * A‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [sq, ← l2_opNorm_conjTranspose_mul_self, conjTranspose_eq_transpose_of_trivial,
    transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Fᵀ F A, hF, Matrix.one_mul]

private lemma opNorm_product_error_le_of_spAmmChar {N L M r_A r_B r : ℕ}
    {A : Matrix (Fin N) (Fin L) ℝ} {B : Matrix (Fin N) (Fin M) ℝ}
    {U_A : Matrix (Fin N) (Fin r_A) ℝ} {U_B : Matrix (Fin N) (Fin r_B) ℝ}
    {S : Matrix (Fin r) (Fin N) ℝ} {ε : ℝ} (hUA : U_Aᵀ * U_A = 1) (hUB : U_Bᵀ * U_B = 1)
    (hA_col : LinearMap.range A.toEuclideanLin ≤ LinearMap.range U_A.toEuclideanLin)
    (hB_col : LinearMap.range B.toEuclideanLin ≤ LinearMap.range U_B.toEuclideanLin)
    (hsp : spAmmChar U_A U_B S ε) : ‖Aᵀ * B - (S * A)ᵀ * (S * B)‖ ≤ ε * ‖A‖ * ‖B‖ := by
  have hfac : Aᵀ * B - (S * A)ᵀ * (S * B) =
      (U_Aᵀ * A)ᵀ * (U_Aᵀ * U_B - (S * U_A)ᵀ * (S * U_B)) * (U_Bᵀ * B) := by
    conv_lhs => rw [eq_mul_transpose_mul_of_range_le hUA hA_col,
      eq_mul_transpose_mul_of_range_le hUB hB_col]
    simp only [transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hUt {d k : ℕ} {U : Matrix (Fin N) (Fin d) ℝ} (hU : Uᵀ * U = 1)
      (M : Matrix (Fin N) (Fin k) ℝ) : ‖Uᵀ * M‖ ≤ ‖M‖ := by
    refine (l2_opNorm_mul _ _).trans ?_
    rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
    nlinarith [l2_opNorm_le_one_of_orthonormal hU, norm_nonneg M]
  have hRA : ‖(U_Aᵀ * A)ᵀ‖ ≤ ‖A‖ := by
    rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]; exact hUt hUA A
  have hRB : ‖U_Bᵀ * B‖ ≤ ‖B‖ := hUt hUB B
  have hε0 := hsp.nonneg; have hsp' := (spAmmChar_iff U_A U_B S ε).mp hsp; rw [hfac]
  exact ((l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _)
    (norm_nonneg _))).trans ((by gcongr : _ ≤ (‖A‖ * ε) * ‖B‖).trans_eq (by ring))

private lemma max_sqrt_div_eq_left_of_le_pos {L M : ℕ} (hM : 0 < M) (hML : M ≤ L) :
    max (Real.sqrt ((L : ℝ) / (M : ℝ))) (Real.sqrt ((M : ℝ) / (L : ℝ))) =
      Real.sqrt ((L : ℝ) / (M : ℝ)) := by
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hML_r : (M : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hML
  exact max_eq_left (Real.sqrt_le_sqrt
    (((div_le_one (lt_of_lt_of_le hMr hML_r)).mpr hML_r).trans ((one_le_div hMr).mpr hML_r)))

private lemma col_pos_of_minSingularValue_pos {N M : ℕ} {B : Matrix (Fin N) (Fin M) ℝ}
    (hσB : 0 < B.minSingularValue) : 0 < M := by
  by_contra h0; obtain rfl : M = 0 := Nat.eq_zero_of_not_pos h0; simp at hσB

section CRSurrogateGuarantee

/-- Surrogate misestimation parameter `β̃ = σ_min(A) * σ_min(B) * τ(U_A, U_B) / φ(A, B)`. -/
def crSurrogateBeta {N L M : ℕ} (A : Matrix (Fin N) (Fin L) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (U_A : Matrix (Fin N) (Fin L) ℝ) (U_B : Matrix (Fin N) (Fin M) ℝ) : ℝ :=
  A.minSingularValue * B.minSingularValue * tauJointScore U_A U_B / rowNormProdSum A B

/-- Definitional expansion of `crSurrogateBeta`. -/
theorem crSurrogateBeta_def {N L M : ℕ} (A : Matrix (Fin N) (Fin L) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (U_A : Matrix (Fin N) (Fin L) ℝ)
    (U_B : Matrix (Fin N) (Fin M) ℝ) : crSurrogateBeta A B U_A U_B =
      A.minSingularValue * B.minSingularValue * tauJointScore U_A U_B / rowNormProdSum A B := by rfl

section FullRankHypotheses

variable {N L M : ℕ} {A U_A : Matrix (Fin N) (Fin L) ℝ} {B U_B : Matrix (Fin N) (Fin M) ℝ}
  (hUA : U_Aᵀ * U_A = 1) (hUB : U_Bᵀ * U_B = 1)
  (hA_col : LinearMap.range A.toEuclideanLin ≤ LinearMap.range U_A.toEuclideanLin)
  (hB_col : LinearMap.range B.toEuclideanLin ≤ LinearMap.range U_B.toEuclideanLin)
  (hσA : 0 < A.minSingularValue) (hσB : 0 < B.minSingularValue)
  (hτ : 0 < tauJointScore U_A U_B)
include hUA hUB hA_col hB_col hσA hσB hτ

/-- Strict positivity of `rowNormProdSum A B` for full-column-rank `A`, `B` with `0 < τ`. -/
theorem rowNormProdSum_pos_of_minSingularValue_pos : 0 < rowNormProdSum A B := by
  have hA := eq_mul_transpose_mul_of_range_le hUA hA_col
  have hB := eq_mul_transpose_mul_of_range_le hUB hB_col
  refine lt_of_lt_of_le (mul_pos hτ (mul_pos hσA hσB)) ?_
  rw [tauJointScore_def, Finset.sum_mul, rowNormProdSum_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [jointLeverageScore_eq_sqrt_mul_sqrt, show Real.sqrt (leverageScore U_A i) *
      Real.sqrt (leverageScore U_B i) * (A.minSingularValue * B.minSingularValue) =
    (Real.sqrt (leverageScore U_A i) * A.minSingularValue) *
      (Real.sqrt (leverageScore U_B i) * B.minSingularValue) by ring]
  exact mul_le_mul (sqrt_leverageScore_mul_minSingularValue_le_sqrt_rowNormSq hUA hA i)
    (sqrt_leverageScore_mul_minSingularValue_le_sqrt_rowNormSq hUB hB i)
    (mul_nonneg (Real.sqrt_nonneg _) B.minSingularValue_nonneg) (Real.sqrt_nonneg _)

/-- Pointwise surrogate domination
`crSurrogateBeta A B U_A U_B * (jointLeveragePMF hτ i).toReal ≤ (crPMF hφ i).toReal`. -/
theorem crSurrogateBeta_mul_jointLeveragePMF_le_crPMF (i : Fin N) :
    let hφ := rowNormProdSum_pos_of_minSingularValue_pos hUA hUB hA_col hB_col hσA hσB hτ
    crSurrogateBeta A B U_A U_B * (jointLeveragePMF hτ i).toReal ≤ (crPMF hφ i).toReal := by
  intro hφ
  have hd := lemma_dist A U_A B U_B (U_Aᵀ * A) (U_Bᵀ * B) hUA hUB
    (eq_mul_transpose_mul_of_range_le hUA hA_col)
    (eq_mul_transpose_mul_of_range_le hUB hB_col) hφ hτ i
  rwa [jointLeveragePMF_toReal, jointLeverageScore_def, crPMF_toReal, crSurrogateBeta_def, mul_comm]

/-- Strict positivity `0 < crSurrogateBeta A B U_A U_B`. -/
theorem crSurrogateBeta_pos : 0 < crSurrogateBeta A B U_A U_B := by
  rw [crSurrogateBeta_def]
  exact div_pos (mul_pos (mul_pos hσA hσB) hτ)
    (rowNormProdSum_pos_of_minSingularValue_pos hUA hUB hA_col hB_col hσA hσB hτ)

/-- Upper bound `crSurrogateBeta A B U_A U_B ≤ 1`. -/
theorem crSurrogateBeta_le_one : crSurrogateBeta A B U_A U_B ≤ 1 :=
  beta_le_one_of_le_jointLeveragePMF hτ
    (crSurrogateBeta_mul_jointLeveragePMF_le_crPMF hUA hUB hA_col hB_col hσA hσB hτ)

/-- **`CR-MM` spectral AMM guarantee for general `ε > 0`** via surrogate `crSurrogateBeta`. -/
theorem sp_guar_CR_general_eps {r : ℕ} (hML : M ≤ L) (hass : assVariance U_A U_B) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε)
    (hr : 4 * (1 + ε / 3) * muDimBound L M * Real.log (2 * muDimBound L M / δ) /
      (crSurrogateBeta A B U_A U_B * ε ^ 2) ≤ (r : ℝ)) :
    let hφ := rowNormProdSum_pos_of_minSingularValue_pos hUA hUB hA_col hB_col hσA hσB hτ
    1 - Real.sqrt ((L : ℝ) / (M : ℝ)) * δ ≤ (crProductMeasure A B hφ r).real
      {ω | spAmmChar U_A U_B (rowSubsampleSketch (𝕜 := ℝ) (fun i ↦ (crPMF hφ i).toReal) ω) ε} := by
  intro hφ
  have hgen := general_thm_general_eps hUA hUB hτ (crPMF hφ)
    (crSurrogateBeta_pos hUA hUB hA_col hB_col hσA hσB hτ)
    (crSurrogateBeta_mul_jointLeveragePMF_le_crPMF hUA hUB hA_col hB_col hσA hσB hτ) hass hδ hε hr
  rw [max_sqrt_div_eq_left_of_le_pos (col_pos_of_minSingularValue_pos hσB) hML, mul_comm δ] at hgen
  simpa only [crProductMeasure_def, jlsSketch_def] using hgen

/-- **`CR-MM` spectral AMM concentration guarantee**: for `M ≤ L` and `0 < ε ≤ 1`,
`rowSubsampleSketch` under `crPMF` satisfies `spAmmChar` with probability `≥ 1 - √(L / M) * δ`. -/
theorem sp_guar_CR {r : ℕ} (hML : M ≤ L) (hass : assVariance U_A U_B) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hr : (16 / 3) * muDimBound L M * Real.log (2 * muDimBound L M / δ) /
      (crSurrogateBeta A B U_A U_B * ε ^ 2) ≤ (r : ℝ)) :
    let hφ := rowNormProdSum_pos_of_minSingularValue_pos hUA hUB hA_col hB_col hσA hσB hτ
    1 - Real.sqrt ((L : ℝ) / (M : ℝ)) * δ ≤ (crProductMeasure A B hφ r).real
      {ω | spAmmChar U_A U_B (rowSubsampleSketch (𝕜 := ℝ) (fun i ↦ (crPMF hφ i).toReal) ω) ε} := by
  intro hφ
  have hgen := general_thm hUA hUB hτ (crPMF hφ)
    (crSurrogateBeta_pos hUA hUB hA_col hB_col hσA hσB hτ)
    (crSurrogateBeta_mul_jointLeveragePMF_le_crPMF hUA hUB hA_col hB_col hσA hσB hτ)
    hass hδ hε hε1 hr
  rw [max_sqrt_div_eq_left_of_le_pos (col_pos_of_minSingularValue_pos hσB) hML, mul_comm δ] at hgen
  simpa only [crProductMeasure_def, jlsSketch_def] using hgen

end FullRankHypotheses

/-- Strict positivity of `rowNormProdSum A B` for compact SVDs `D_A`, `D_B` with `0 < τ`. -/
theorem rowNormProdSum_pos_of_isCompactSVD {N L M : ℕ} {A : Matrix (Fin N) (Fin L) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {D_A : CompactSVD N L L} {D_B : CompactSVD N M M}
    (hDA : D_A.IsCompactSVD A) (hDB : D_B.IsCompactSVD B) (hσA : 0 < A.minSingularValue)
    (hσB : 0 < B.minSingularValue) (hτ : 0 < tauJointScore D_A.U D_B.U) :
    0 < rowNormProdSum A B := by
  have hDA' := (CompactSVD.isCompactSVD_iff D_A A).mp hDA
  have hDB' := (CompactSVD.isCompactSVD_iff D_B B).mp hDB
  exact rowNormProdSum_pos_of_minSingularValue_pos hDA'.1 hDB'.1
    (range_le_of_eq_mul (by simpa only [CompactSVD.eval_def, Matrix.mul_assoc] using hDA'.2.2.2))
    (range_le_of_eq_mul (by simpa only [CompactSVD.eval_def, Matrix.mul_assoc] using hDB'.2.2.2))
    hσA hσB hτ

/-- Canonical thin-SVD specialization of `sp_guar_CR` for tall matrices `L ≤ N` and `M ≤ N`. -/
theorem sp_guar_CR_canonicalThinSVD {N L M r : ℕ} (hLN : L ≤ N) (hMN : M ≤ N) (hML : M ≤ L)
    (A : Matrix (Fin N) (Fin L) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (hσA : 0 < A.minSingularValue) (hσB : 0 < B.minSingularValue)
    (hτ : 0 < tauJointScore (A.canonicalThinSVD.castRank (min_eq_right hLN)).U
      (B.canonicalThinSVD.castRank (min_eq_right hMN)).U)
    (hass : assVariance (A.canonicalThinSVD.castRank (min_eq_right hLN)).U
      (B.canonicalThinSVD.castRank (min_eq_right hMN)).U) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hr : (16 / 3) * muDimBound L M * Real.log (2 * muDimBound L M / δ) /
      (crSurrogateBeta A B (A.canonicalThinSVD.castRank (min_eq_right hLN)).U
        (B.canonicalThinSVD.castRank (min_eq_right hMN)).U * ε ^ 2) ≤ (r : ℝ)) :
    let hDA := (isOrderedThinSVD_canonicalThinSVD A).1.castRank (min_eq_right hLN)
    let hDB := (isOrderedThinSVD_canonicalThinSVD B).1.castRank (min_eq_right hMN)
    let hφ := rowNormProdSum_pos_of_isCompactSVD hDA hDB hσA hσB hτ
    1 - Real.sqrt ((L : ℝ) / (M : ℝ)) * δ ≤ (crProductMeasure A B hφ r).real
      {ω | spAmmChar (A.canonicalThinSVD.castRank (min_eq_right hLN)).U
        (B.canonicalThinSVD.castRank (min_eq_right hMN)).U
        (rowSubsampleSketch (𝕜 := ℝ) (fun i ↦ (crPMF hφ i).toReal) ω) ε} := by
  intro hDA hDB _
  have hDA' := (CompactSVD.isCompactSVD_iff _ A).mp hDA
  have hDB' := (CompactSVD.isCompactSVD_iff _ B).mp hDB
  exact sp_guar_CR hDA'.1 hDB'.1
    (range_le_of_eq_mul (by simpa only [CompactSVD.eval_def, Matrix.mul_assoc] using hDA'.2.2.2))
    (range_le_of_eq_mul (by simpa only [CompactSVD.eval_def, Matrix.mul_assoc] using hDB'.2.2.2))
    hσA hσB hτ hML hass hδ hε hε1 hr

/-- Matrix-product spectral error corollary of `sp_guar_CR` via `lem_error`. -/
theorem sp_guar_CR_product_error {N L M r : ℕ} {A : Matrix (Fin N) (Fin L) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {D_A : CompactSVD N L L} {D_B : CompactSVD N M M}
    (hDA : D_A.IsCompactSVD A) (hDB : D_B.IsCompactSVD B) (hσA : 0 < A.minSingularValue)
    (hσB : 0 < B.minSingularValue) (hML : M ≤ L) (hτ : 0 < tauJointScore D_A.U D_B.U)
    (hass : assVariance D_A.U D_B.U) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hr : (16 / 3) * muDimBound L M * Real.log (2 * muDimBound L M / δ) /
      (crSurrogateBeta A B D_A.U D_B.U * ε ^ 2) ≤ (r : ℝ)) :
    let hφ := rowNormProdSum_pos_of_isCompactSVD hDA hDB hσA hσB hτ
    1 - Real.sqrt ((L : ℝ) / (M : ℝ)) * δ ≤ (crProductMeasure A B hφ r).real
      {ω | ‖Aᵀ * B - crEstimator A B (fun i ↦ (crPMF hφ i).toReal) ω‖ ≤ ε * ‖A‖ * ‖B‖} := by
  intro hφ
  have hDA' := (CompactSVD.isCompactSVD_iff D_A A).mp hDA
  have hDB' := (CompactSVD.isCompactSVD_iff D_B B).mp hDB
  refine (sp_guar_CR hDA'.1 hDB'.1
    (range_le_of_eq_mul (by simpa only [CompactSVD.eval_def, Matrix.mul_assoc] using hDA'.2.2.2))
    (range_le_of_eq_mul (by simpa only [CompactSVD.eval_def, Matrix.mul_assoc] using hDB'.2.2.2))
    hσA hσB hτ hML hass hδ hε hε1 hr).trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [mem_ofPred_eq, crEstimator_def] at hω ⊢; exact lem_error hDA hDB hω

end CRSurrogateGuarantee

section DataObliviousAMM

/-- Uniform probability mass function on `Fin N` (`0 < N`), assigning mass `1 / N` to each row. -/
def uniformRowPMF {N : ℕ} (hN : 0 < N) : PMF (Fin N) :=
  PMF.ofFintype (fun _ : Fin N ↦ (N : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top N)])

/-- Evaluation of `uniformRowPMF` at row index `i : Fin N`. -/
@[simp, grind =]
theorem uniformRowPMF_apply {N : ℕ} (hN : 0 < N) (i : Fin N) :
    uniformRowPMF hN i = (N : ℝ≥0∞)⁻¹ := by simp [uniformRowPMF]

/-- Real-valued uniform probability `(uniformRowPMF hN i).toReal = 1 / N`. -/
theorem uniformRowPMF_toReal {N : ℕ} (hN : 0 < N) (i : Fin N) :
    (uniformRowPMF hN i).toReal = 1 / (N : ℝ) := by
  rw [uniformRowPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- Uniform row-subsampling and rescaling matrix `Ω ∈ ℝ^{r × N}` with entries `√(N / r)` at
sampled row indices. -/
def uniformSubsampleSketch {N r : ℕ} (ω : Fin r → Fin N) : Matrix (Fin r) (Fin N) ℝ :=
  Matrix.of fun j i ↦ if i = ω j then Real.sqrt ((N : ℝ) / (r : ℝ)) else 0

/-- Entrywise evaluation of `uniformSubsampleSketch`. -/
@[simp, grind =]
theorem uniformSubsampleSketch_apply {N r : ℕ} (ω : Fin r → Fin N) (j : Fin r) (i : Fin N) :
    uniformSubsampleSketch ω j i = if i = ω j then Real.sqrt ((N : ℝ) / (r : ℝ)) else 0 := by rfl

/-- Equivalence between `uniformSubsampleSketch ω` and `jlsSketch` under `uniformRowPMF hN`. -/
theorem uniformSubsampleSketch_eq_jlsSketch {N r : ℕ} (hN : 0 < N) (ω : Fin r → Fin N) :
    uniformSubsampleSketch ω = jlsSketch (fun i ↦ (uniformRowPMF hN i).toReal) ω := by
  ext j i; rw [uniformSubsampleSketch_apply, jlsSketch_apply, uniformRowPMF_toReal]
  split_ifs with h
  · rw [one_div, ← Real.sqrt_inv, show (r : ℝ) * (1 / (N : ℝ)) = (r : ℝ) / (N : ℝ) by ring, inv_div]
  · rfl

/-- Normalized `2^n × 2^n` Walsh–Hadamard matrix `Ĥ_{2^n} = (1 / √(2^n)) • H_{2^n}`. -/
def normalizedWalsh (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ :=
  (1 / Real.sqrt (2 ^ n : ℝ)) • Matrix.of (NormedSpace.JohnsonSzankowski.walsh n)

/-- Entrywise evaluation of `normalizedWalsh`. -/
@[simp, grind =]
theorem normalizedWalsh_apply (n : ℕ) (i j : Fin (2 ^ n)) : normalizedWalsh n i j =
    (1 / Real.sqrt (2 ^ n : ℝ)) * NormedSpace.JohnsonSzankowski.walsh n i j := by
  simp [normalizedWalsh]

/-- Diagonal Rademacher sign matrix `D ∈ {0, ±1}^{N × N}` associated with `σ : Fin N → Bool`. -/
def rademacherDiag {N : ℕ} (σ : Fin N → Bool) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i ↦ if σ i then (1 : ℝ) else -1

/-- Definitional expansion of `rademacherDiag`. -/
theorem rademacherDiag_def {N : ℕ} (σ : Fin N → Bool) :
    rademacherDiag σ = Matrix.diagonal fun i ↦ if σ i then (1 : ℝ) else -1 := by rfl

/-- Randomized Walsh–Hadamard preconditioner `normalizedWalsh n * rademacherDiag σ` of the
subsampled randomized Hadamard transform. -/
def srhtPreconditioner (n : ℕ) (σ : Fin (2 ^ n) → Bool) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ :=
  normalizedWalsh n * rademacherDiag σ

/-- Definitional expansion of `srhtPreconditioner`. -/
theorem srhtPreconditioner_def (n : ℕ) (σ : Fin (2 ^ n) → Bool) :
    srhtPreconditioner n σ = normalizedWalsh n * rademacherDiag σ := by rfl

private lemma normalizedWalsh_transpose_mul_self (n : ℕ) :
    (normalizedWalsh n)ᵀ * normalizedWalsh n = 1 := by
  have h2n : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hsq : (1 / Real.sqrt (2 ^ n : ℝ)) * (1 / Real.sqrt (2 ^ n : ℝ)) = (2 ^ n : ℝ)⁻¹ := by
    rw [one_div, ← sq, inv_pow, Real.sq_sqrt h2n.le]
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm (k : Fin (2 ^ n)) : (normalizedWalsh n)ᵀ i k * normalizedWalsh n k j =
      (2 ^ n : ℝ)⁻¹ * (NormedSpace.JohnsonSzankowski.walsh n k i *
        NormedSpace.JohnsonSzankowski.walsh n k j) := by
    rw [transpose_apply, normalizedWalsh_apply, normalizedWalsh_apply]
    linarith [congrArg (· * (NormedSpace.JohnsonSzankowski.walsh n k i *
      NormedSpace.JohnsonSzankowski.walsh n k j)) hsq]
  simp_rw [hterm, ← Finset.mul_sum, NormedSpace.JohnsonSzankowski.walsh_col_ortho n i j]
  split_ifs with hij; · exact inv_mul_cancel₀ h2n.ne'
  · simp

private lemma rademacherDiag_transpose_mul_self {N : ℕ} (σ : Fin N → Bool) :
    (rademacherDiag σ)ᵀ * rademacherDiag σ = 1 := by
  ext i j; rw [rademacherDiag_def, diagonal_transpose, diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij; rw [diagonal_apply_eq, Matrix.one_apply_eq]; cases σ i <;> norm_num
  · rw [diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Exact column orthogonality `(Ĥ_{2^n} D)ᵀ (Ĥ_{2^n} D) = I_{2^n}` of `srhtPreconditioner`. -/
theorem srhtPreconditioner_transpose_mul_self (n : ℕ) (σ : Fin (2 ^ n) → Bool) :
    (srhtPreconditioner n σ)ᵀ * srhtPreconditioner n σ = 1 := by
  rw [srhtPreconditioner_def, transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (normalizedWalsh n)ᵀ, normalizedWalsh_transpose_mul_self, Matrix.one_mul,
    rademacherDiag_transpose_mul_self]

/-- Exact inner-product preservation `(Ĥ_{2^n} D A)ᵀ (Ĥ_{2^n} D B) = Aᵀ B`. -/
theorem srhtPreconditioner_mul_transpose_mul (n : ℕ) {L M : ℕ} (σ : Fin (2 ^ n) → Bool)
    (A : Matrix (Fin (2 ^ n)) (Fin L) ℝ) (B : Matrix (Fin (2 ^ n)) (Fin M) ℝ) :
    (srhtPreconditioner n σ * A)ᵀ * (srhtPreconditioner n σ * B) = Aᵀ * B := by
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (srhtPreconditioner n σ) B,
    ← Matrix.mul_assoc Aᵀ, srhtPreconditioner_transpose_mul_self, Matrix.mul_one]

private lemma rademacher_scalar_mgf_le {M : ℕ} (a : Fin M → ℝ) (θ : ℝ) :
    ∫ σ, Real.exp (θ * ∑ k : Fin M, (if σ k then (1 : ℝ) else -1) * a k)
        ∂(Measure.pi fun _ : Fin M ↦ boolUnifPMF.toMeasure) ≤
      Real.exp (θ ^ 2 * (∑ k : Fin M, a k ^ 2) / 2) := by
  let ν : Measure (Fin M → Bool) := Measure.pi fun _ : Fin M ↦ boolUnifPMF.toMeasure
  let X : Fin M → (Fin M → Bool) → ℝ := fun k σ ↦
    Real.exp (θ * ((if σ k then (1 : ℝ) else -1) * a k))
  have hX_ind : iIndepFun X ν :=
    (iIndepFun_pi (X := fun _ : Fin M ↦ (id : Bool → Bool)) (fun _ ↦ aemeasurable_id)).comp
      (fun k b ↦ Real.exp (θ * ((if b then 1 else -1) * a k))) (fun _ ↦ measurable_of_finite _)
  rw [show (fun σ : Fin M → Bool ↦
      Real.exp (θ * ∑ k : Fin M, (if σ k then (1 : ℝ) else -1) * a k)) = ∏ k : Fin M, X k by
        ext σ; simp [X, Finset.mul_sum, Real.exp_sum],
    hX_ind.integral_prod_eq_prod_integral fun k ↦ (measurable_of_finite (X k)).aestronglyMeasurable]
  refine (Finset.prod_le_prod₀ (g := fun k ↦ Real.exp ((θ * a k) ^ 2 / 2))
    (fun k _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le) fun k _ ↦ ?_).trans_eq ?_
  · have hmp := measurePreserving_eval (fun _ : Fin M ↦ boolUnifPMF.toMeasure) k
    have hmap : ∫ σ, X k σ ∂ν =
        ∫ b : Bool, Real.exp (θ * ((if b then (1 : ℝ) else -1) * a k)) ∂boolUnifPMF.toMeasure := by
      rw [← hmp.map_eq, integral_map (measurable_pi_apply k).aemeasurable
        (measurable_of_finite (α := Bool) _).aestronglyMeasurable]
    rw [hmap, PMF.integral_eq_sum, Fintype.sum_bool]
    simp only [boolUnifPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul,
      ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul, mul_neg]
    exact (Real.cosh_le_exp_half_sq (θ * a k)).trans_eq' (by rw [Real.cosh_eq]; ring)
  · rw [← Real.exp_sum]; congr 1; simp_rw [mul_pow, ← Finset.sum_div, ← Finset.mul_sum]

private lemma rademacher_scalar_abs_tail_le {M : ℕ} (a : Fin M → ℝ) {v t : ℝ}
    (hv : ∑ k : Fin M, a k ^ 2 = v) (hv_pos : 0 < v) (ht : 0 < t) :
    (Measure.pi fun _ : Fin M ↦ boolUnifPMF.toMeasure).real
        {σ | t < |∑ k : Fin M, (if σ k then (1 : ℝ) else -1) * a k|} ≤
      2 * Real.exp (-t ^ 2 / (2 * v)) := by
  let ν : Measure (Fin M → Bool) := Measure.pi fun _ : Fin M ↦ boolUnifPMF.toMeasure
  have hone_side (b : Fin M → ℝ) (hb : ∑ k : Fin M, b k ^ 2 = v) :
      ν.real {σ | t ≤ ∑ k : Fin M, (if σ k then (1 : ℝ) else -1) * b k} ≤
        Real.exp (-t ^ 2 / (2 * v)) := by
    let θ : ℝ := t / v; have hθ : 0 < θ := div_pos ht hv_pos
    let g : (Fin M → Bool) → ℝ := fun σ ↦
      Real.exp (θ * ∑ k : Fin M, (if σ k then (1 : ℝ) else -1) * b k)
    have hsub : {σ | t ≤ ∑ k : Fin M, (if σ k then (1 : ℝ) else -1) * b k} ⊆
        {σ | Real.exp (θ * t) ≤ g σ} := fun σ hσ ↦
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_ofPred_eq.mp hσ) hθ.le)
    have hmk : Real.exp (θ * t) * ν.real {σ | Real.exp (θ * t) ≤ g σ} ≤ ∫ σ, g σ ∂ν :=
      mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
        Integrable.of_finite _
    have hprod := (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
      (hmk.trans ((rademacher_scalar_mgf_le b θ).trans_eq (by rw [hb])))
    have hmul := mul_le_mul_of_nonneg_left hprod (Real.exp_pos (-(θ * t))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add] at hmul
    exact hmul.trans_eq (congrArg Real.exp (by dsimp only [θ]; field_simp [hv_pos.ne']; ring))
  let S : (Fin M → Bool) → ℝ := fun σ ↦ ∑ k : Fin M, (if σ k then (1 : ℝ) else -1) * a k
  have hcov : {σ | t < |S σ|} ⊆ {σ | t ≤ S σ} ∪
      {σ | t ≤ ∑ k : Fin M, (if σ k then (1 : ℝ) else -1) * (-a k)} := fun σ hσ ↦ by
    rcases lt_abs.mp (mem_ofPred_eq.mp hσ) with h1 | h2
    · exact Or.inl h1.le
    · exact Or.inr (by change t ≤ _; simpa only [S, mul_neg, Finset.sum_neg_distrib] using h2.le)
  exact ((measureReal_mono hcov).trans (measureReal_union_le _ _)).trans
    ((add_le_add (hone_side a hv) (hone_side (fun k ↦ -a k)
      (by simpa only [neg_sq] using hv))).trans_eq (two_mul _).symm)

/-- **SRHT leverage-score flattening tail bound** (Drineas–Mahoney–Muthukrishnan–Sarlós): for
`U : Matrix (Fin (2 ^ n)) (Fin d) ℝ` with `Uᵀ * U = 1` and `η > 0`, with probability `≥ 1 - η`
over uniform Rademacher signs `σ`, every row of `srhtPreconditioner n σ * U` has leverage score at
most `(2 * d / 2^n) * log (2 * 2^n * d / η)`. -/
theorem srht_flattens_orthonormal_leverageScores {n d : ℕ}
    {U : Matrix (Fin (2 ^ n)) (Fin d) ℝ} (hU : Uᵀ * U = 1) {η : ℝ} (hη : 0 < η) :
    let ν : Measure (Fin (2 ^ n) → Bool) := Measure.pi fun _ : Fin (2 ^ n) ↦ boolUnifPMF.toMeasure
    1 - η ≤ ν.real {σ | ∀ i : Fin (2 ^ n),
      leverageScore (srhtPreconditioner n σ * U) i ≤
        (2 * (d : ℝ) / (2 ^ n : ℝ)) * Real.log (2 * (2 ^ n : ℝ) * (d : ℝ) / η)} := by
  intro ν
  by_cases hd0 : d = 0
  · subst hd0; refine (show 1 - η ≤ 1 by linarith).trans_eq ?_
    rw [← probReal_univ (μ := ν)]; congr 1; ext σ; simp [leverageScore_def]
  · by_cases hη1 : 1 ≤ η
    · exact le_trans (by linarith) measureReal_nonneg
    · have hdr : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hd0)
      have hNr : (1 : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast Nat.one_le_pow n 2 (by norm_num)
      have hN_pos : (0 : ℝ) < (2 ^ n : ℝ) := by linarith
      have hd_rpos : (0 : ℝ) < (d : ℝ) := by linarith
      have hlog_pos : 0 < Real.log (2 * (2 ^ n : ℝ) * (d : ℝ) / η) :=
        Real.log_pos ((one_lt_div hη).mpr (by nlinarith))
      let t : ℝ := Real.sqrt ((2 / (2 ^ n : ℝ)) * Real.log (2 * (2 ^ n : ℝ) * (d : ℝ) / η))
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
      have ht_sq : t ^ 2 = (2 / (2 ^ n : ℝ)) * Real.log (2 * (2 ^ n : ℝ) * (d : ℝ) / η) :=
        Real.sq_sqrt (by positivity)
      let bad : Fin (2 ^ n) × Fin d → Set (Fin (2 ^ n) → Bool) :=
        fun p ↦ {σ | t < |(srhtPreconditioner n σ * U) p.1 p.2|}
      have hbad_le (p : Fin (2 ^ n) × Fin d) :
          ν.real (bad p) ≤ η / ((2 ^ n : ℝ) * (d : ℝ)) := by
        let a : Fin (2 ^ n) → ℝ := fun k ↦ normalizedWalsh n p.1 k * U k p.2
        have hentry (σ : Fin (2 ^ n) → Bool) : (srhtPreconditioner n σ * U) p.1 p.2 =
            ∑ k : Fin (2 ^ n), (if σ k then (1 : ℝ) else -1) * a k := by
          rw [srhtPreconditioner_def, Matrix.mul_assoc, Matrix.mul_apply]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [rademacherDiag_def, diagonal_mul]; ring
        have hva : ∑ k : Fin (2 ^ n), a k ^ 2 = (2 ^ n : ℝ)⁻¹ := by
          have hterm (k : Fin (2 ^ n)) : a k ^ 2 = (2 ^ n : ℝ)⁻¹ * U k p.2 ^ 2 := by
            dsimp only [a]; rw [mul_pow, normalizedWalsh_apply, mul_pow,
              ← sq_abs (NormedSpace.JohnsonSzankowski.walsh n p.1 k),
              NormedSpace.JohnsonSzankowski.abs_walsh, one_pow, mul_one, one_div, inv_pow,
              Real.sq_sqrt hN_pos.le]
          have h1 := congrFun (congrFun hU p.2) p.2
          rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
          simp_rw [hterm, ← Finset.mul_sum, show ∑ k, U k p.2 ^ 2 = 1 by
            simpa only [transpose_apply, sq] using h1, mul_one]
        have htail := rademacher_scalar_abs_tail_le a hva (inv_pos.mpr hN_pos) ht_pos
        rw [show bad p = {σ | t < |∑ k : Fin (2 ^ n), (if σ k then (1 : ℝ) else -1) * a k|} by
          ext σ; simp [bad, hentry σ]]
        refine LE.le.trans_eq htail ?_
        rw [show -t ^ 2 / (2 * (2 ^ n : ℝ)⁻¹) = -Real.log (2 * (2 ^ n : ℝ) * (d : ℝ) / η) by
          rw [ht_sq]; field_simp [hN_pos.ne'], Real.exp_neg, Real.exp_log (by positivity)]
        field_simp [hN_pos.ne', hd_rpos.ne', hη.ne']
      have hunion_le : ν.real (⋃ p ∈ (Finset.univ : Finset (Fin (2 ^ n) × Fin d)), bad p) ≤ η := by
        refine (measureReal_biUnion_finset_le _ _).trans
          ((Finset.sum_le_sum fun p _ ↦ hbad_le p).trans_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        field_simp [hN_pos.ne', hd_rpos.ne']
      refine (show 1 - η ≤ ν.real (⋃ p ∈ (Finset.univ : Finset (Fin (2 ^ n) × Fin d)), bad p)ᶜ by
        rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]; linarith).trans
          (measureReal_mono fun σ hσ i ↦ ?_)
      rw [leverageScore_def]
      refine (Finset.sum_le_sum (g := fun _ : Fin d ↦ t ^ 2) fun j _ ↦ ?_).trans_eq ?_
      · rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
          (not_lt.mp fun hlt ↦ hσ (Set.mem_biUnion (Finset.mem_univ (i, j)) hlt)) 2
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ht_sq]; ring

private lemma measurableSet_flatteningEvent {N L M : ℕ} {ΩF : Type*} [MeasurableSpace ΩF]
    {F : ΩF → Matrix (Fin N) (Fin N) ℝ} (hF : Measurable F)
    (U_A : Matrix (Fin N) (Fin L) ℝ) (U_B : Matrix (Fin N) (Fin M) ℝ) (β_tilde : ℝ) :
    MeasurableSet {ωF : ΩF | ∃ hτ' : 0 < tauJointScore (F ωF * U_A) (F ωF * U_B),
      assVariance (F ωF * U_A) (F ωF * U_B) ∧
        ∀ i : Fin N, β_tilde * (jointLeveragePMF hτ' i).toReal ≤ 1 / (N : ℝ)} := by
  have hm {d : ℕ} (Q : Matrix (Fin N) (Fin d) ℝ) (i : Fin N) :
      Measurable fun ωF : ΩF ↦ leverageScore (F ωF * Q) i := by
    simp only [leverageScore_def, Real.norm_eq_abs, sq_abs]; fun_prop
  have hj (i : Fin N) : Measurable fun ωF : ΩF ↦
      jointLeverageScore (F ωF * U_A) (F ωF * U_B) i i := by
    simp_rw [jointLeverageScore_def]
    exact Real.continuous_sqrt.measurable.comp ((hm U_A i).mul (hm U_B i))
  have hτ : Measurable fun ωF : ΩF ↦ tauJointScore (F ωF * U_A) (F ωF * U_B) := by
    simp_rw [tauJointScore_def]; exact Finset.measurable_sum Finset.univ fun i _ ↦ hj i
  have ha {d₁ d₂ : ℕ} (Q₁ : Matrix (Fin N) (Fin d₁) ℝ) (Q₂ : Matrix (Fin N) (Fin d₂) ℝ)
      (i : Fin N) : Measurable fun ωF : ΩF ↦ alphaRatio (F ωF * Q₁) (F ωF * Q₂) i := by
    simp_rw [alphaRatio_def]; exact Real.continuous_sqrt.measurable.comp ((hm Q₁ i).div (hm Q₂ i))
  suffices hS : MeasurableSet {ωF : ΩF | 0 < tauJointScore (F ωF * U_A) (F ωF * U_B) ∧
      ∀ i : Fin N, alphaRatio (F ωF * U_A) (F ωF * U_B) i ≤
          muDimBound L M / tauJointScore (F ωF * U_A) (F ωF * U_B) ∧
        alphaRatio (F ωF * U_B) (F ωF * U_A) i ≤
          muDimBound L M / tauJointScore (F ωF * U_A) (F ωF * U_B) ∧
        β_tilde * (jointLeverageScore (F ωF * U_A) (F ωF * U_B) i i /
          tauJointScore (F ωF * U_A) (F ωF * U_B)) ≤ 1 / (N : ℝ)} by
    convert hS using 1; ext ωF; simp only [mem_ofPred_eq, assVariance_def]
    exact ⟨fun ⟨h, h1, h2⟩ ↦ ⟨h, fun i ↦ ⟨(h1 i).1, (h1 i).2,
      by rw [← jointLeveragePMF_toReal h]; exact h2 i⟩⟩,
      fun ⟨h, hall⟩ ↦ ⟨h, fun i ↦ ⟨(hall i).1, (hall i).2.1⟩,
        fun i ↦ by rw [jointLeveragePMF_toReal]; exact (hall i).2.2⟩⟩
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (measurableSet_lt measurable_const hτ).inter (.iInter fun i ↦
    (measurableSet_le (ha U_A U_B i) (measurable_const.div hτ)).inter
      ((measurableSet_le (ha U_B U_A i) (measurable_const.div hτ)).inter
        (measurableSet_le (measurable_const.mul ((hj i).div hτ)) measurable_const)))

/-- **Data-oblivious AMM concentration guarantee**: if `F` is a random orthogonal matrix whose
transformed bases `F ωF * U_A`, `F ωF * U_B` satisfy `assVariance` and `β̃ * π̃_i ≤ 1 / N` with
`μF`-probability `≥ 1 - δ_F`, then `uniformSubsampleSketch ω` yields an oblivious estimator
`Ỹ = (Ω F A)ᵀ (Ω F B)` satisfying both `spAmmChar` and `‖Aᵀ * B - Ỹ‖ ≤ ε * ‖A‖ * ‖B‖` with joint
probability `≥ (1 - δ_F) * (1 - δ * κ)` (and `≥ 1 - δ_F - δ * κ`, for
`κ = max (√(L / M)) (√(M / L))`). -/
theorem cor_data_obl {N L M r : ℕ} (hN : 0 < N)
    {A U_A : Matrix (Fin N) (Fin L) ℝ} {B U_B : Matrix (Fin N) (Fin M) ℝ}
    (hUA : U_Aᵀ * U_A = 1) (hUB : U_Bᵀ * U_B = 1)
    (hA_col : LinearMap.range A.toEuclideanLin ≤ LinearMap.range U_A.toEuclideanLin)
    (hB_col : LinearMap.range B.toEuclideanLin ≤ LinearMap.range U_B.toEuclideanLin)
    {ΩF : Type*} [MeasurableSpace ΩF] (μF : Measure ΩF) [IsProbabilityMeasure μF]
    {F : ΩF → Matrix (Fin N) (Fin N) ℝ} (hF_meas : Measurable F)
    (hF_orth : ∀ ωF, (F ωF)ᵀ * F ωF = 1) {δ_F β_tilde δ ε : ℝ} (hδF1 : δ_F ≤ 1)
    (hβ : 0 < β_tilde) (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hflat : 1 - δ_F ≤ μF.real {ωF |
      ∃ hτ' : 0 < tauJointScore (F ωF * U_A) (F ωF * U_B),
        assVariance (F ωF * U_A) (F ωF * U_B) ∧
          ∀ i : Fin N, β_tilde * (jointLeveragePMF hτ' i).toReal ≤ 1 / (N : ℝ)})
    (hr : (16 / 3) * muDimBound L M * Real.log (2 * muDimBound L M / δ) /
      (β_tilde * ε ^ 2) ≤ (r : ℝ)) :
    let μ_joint := μF.prod (Measure.pi fun _ : Fin r ↦ (uniformRowPMF hN).toMeasure)
    let κ := max (Real.sqrt ((L : ℝ) / (M : ℝ))) (Real.sqrt ((M : ℝ) / (L : ℝ)))
    let good : Set (ΩF × (Fin r → Fin N)) :=
      {p | spAmmChar (F p.1 * U_A) (F p.1 * U_B) (uniformSubsampleSketch p.2) ε ∧
        ‖Aᵀ * B - (uniformSubsampleSketch p.2 * (F p.1 * A))ᵀ *
          (uniformSubsampleSketch p.2 * (F p.1 * B))‖ ≤ ε * ‖A‖ * ‖B‖}
    (1 - δ_F) * (1 - δ * κ) ≤ μ_joint.real good ∧ 1 - δ_F - δ * κ ≤ μ_joint.real good := by
  intro μ_joint κ good
  let μ_unif : Measure (Fin r → Fin N) := Measure.pi fun _ : Fin r ↦ (uniformRowPMF hN).toMeasure
  let E_F : Set ΩF := {ωF | ∃ hτ' : 0 < tauJointScore (F ωF * U_A) (F ωF * U_B),
    assVariance (F ωF * U_A) (F ωF * U_B) ∧
      ∀ i : Fin N, β_tilde * (jointLeveragePMF hτ' i).toReal ≤ 1 / (N : ℝ)}
  have hEF_le1 : μF.real E_F ≤ 1 := (measureReal_mono (Set.subset_univ E_F)).trans_eq probReal_univ
  have hδF0 : 0 ≤ δ_F := by linarith [hflat, hEF_le1]
  have hκ0 : 0 ≤ κ := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  have hprod_ge : 1 - δ_F - δ * κ ≤ (1 - δ_F) * (1 - δ * κ) := by
    nlinarith [mul_nonneg hδF0 (mul_nonneg hδ.le hκ0)]
  suffices hmain : (1 - δ_F) * (1 - δ * κ) ≤ μ_joint.real good from ⟨hmain, hprod_ge.trans hmain⟩
  by_cases htriv : 1 ≤ δ * κ
  · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)).trans measureReal_nonneg
  · have h1m_pos : 0 < 1 - δ * κ := sub_pos.mpr (lt_of_not_ge htriv)
    have hgood_meas : MeasurableSet good := by
      have hmF : Measurable fun p : ΩF × (Fin r → Fin N) ↦ F p.1 := hF_meas.comp measurable_fst
      have hmS : Measurable fun p : ΩF × (Fin r → Fin N) ↦ uniformSubsampleSketch p.2 :=
        (measurable_of_finite uniformSubsampleSketch).comp measurable_snd
      suffices h : MeasurableSet {p : ΩF × (Fin r → Fin N) | ‖(F p.1 * U_A)ᵀ * (F p.1 * U_B) -
          (uniformSubsampleSketch p.2 * (F p.1 * U_A))ᵀ *
            (uniformSubsampleSketch p.2 * (F p.1 * U_B))‖ ≤ ε ∧
        ‖Aᵀ * B - (uniformSubsampleSketch p.2 * (F p.1 * A))ᵀ *
          (uniformSubsampleSketch p.2 * (F p.1 * B))‖ ≤ ε * ‖A‖ * ‖B‖} by
        convert h using 1; ext p; simp [good, spAmmChar_iff]
      rw [Set.ofPred_and]; exact (measurableSet_le (by fun_prop) measurable_const).inter
        (measurableSet_le (by fun_prop) measurable_const)
    have hslice (ωF : ΩF) (hωF : ωF ∈ E_F) :
        ENNReal.ofReal (1 - δ * κ) ≤ μ_unif (Prod.mk ωF ⁻¹' good) := by
      obtain ⟨hτ', hass', hdom'⟩ := hωF
      have hgram {d₁ d₂ : ℕ} (X : Matrix (Fin N) (Fin d₁) ℝ) (Y : Matrix (Fin N) (Fin d₂) ℝ) :
          (F ωF * X)ᵀ * (F ωF * Y) = Xᵀ * Y := by
        rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (F ωF) Y,
          ← Matrix.mul_assoc Xᵀ, hF_orth ωF, Matrix.mul_one]
      have hUA' : (F ωF * U_A)ᵀ * (F ωF * U_A) = 1 := (hgram U_A U_A).trans hUA
      have hUB' : (F ωF * U_B)ᵀ * (F ωF * U_B) = 1 := (hgram U_B U_B).trans hUB
      have hgen := general_thm hUA' hUB' hτ' (uniformRowPMF hN) hβ
        (fun i ↦ by rw [uniformRowPMF_toReal]; exact hdom' i) hass' hδ hε hε1 hr
      have hsub : {ω : Fin r → Fin N | spAmmChar (F ωF * U_A) (F ωF * U_B)
          (jlsSketch (fun i ↦ (uniformRowPMF hN i).toReal) ω) ε} ⊆ Prod.mk ωF ⁻¹' good := by
        intro ω hω; simp only [mem_ofPred_eq, ← uniformSubsampleSketch_eq_jlsSketch hN ω] at hω
        have herr := opNorm_product_error_le_of_spAmmChar hUA' hUB'
          (range_le_of_eq_mul (R := U_Aᵀ * A)
            (by rw [Matrix.mul_assoc, ← eq_mul_transpose_mul_of_range_le hUA hA_col]))
          (range_le_of_eq_mul (R := U_Bᵀ * B)
            (by rw [Matrix.mul_assoc, ← eq_mul_transpose_mul_of_range_le hUB hB_col])) hω
        rw [hgram A B, l2_opNorm_mul_of_orthonormal (hF_orth ωF) A,
          l2_opNorm_mul_of_orthonormal (hF_orth ωF) B] at herr
        exact ⟨hω, herr⟩
      have hreal := hgen.trans (measureReal_mono hsub)
      rw [measureReal_def] at hreal; exact ENNReal.ofReal_le_of_le_toReal hreal
    have hind_le : ENNReal.ofReal (1 - δ * κ) * μF E_F ≤ μ_joint good := by
      classical
      rw [show μ_joint good = ∫⁻ ωF, μ_unif (Prod.mk ωF ⁻¹' good) ∂μF from
          Measure.prod_apply hgood_meas,
        ← lintegral_indicator_const (measurableSet_flatteningEvent hF_meas U_A U_B β_tilde)
          (ENNReal.ofReal (1 - δ * κ))]
      exact lintegral_mono fun ωF ↦ by
        rw [Set.indicator_apply]; split_ifs with hωF; exacts [hslice ωF hωF, zero_le]
    have htoReal := ENNReal.toReal_mono (measure_ne_top μ_joint good) hind_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h1m_pos.le, ← measureReal_def,
      ← measureReal_def] at htoReal
    nlinarith [mul_le_mul_of_nonneg_left hflat h1m_pos.le]

/-- **Non-vacuity witness on `N = 4` (`n = 2`, `L = M = 1`)**: spiky coordinate matrices
`A = [1, 0, 0, 0]ᵀ` and `B = [0, 1, 0, 0]ᵀ` satisfy `tauJointScore A B = 0`, whereas
`srhtPreconditioner 2 σ` deterministically flattens every row leverage score to `1 / 4` (`β̃ = 1`,
`δ_F = 0`), giving joint oblivious AMM probability `≥ 3 / 4` at `r = 64`, `ε = 1 / 2`, `δ = 1 / 4`.
-/
theorem srht_oblivious_nonvacuous_witness :
    let A : Matrix (Fin (2 ^ 2)) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let B : Matrix (Fin (2 ^ 2)) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    let ν : Measure (Fin (2 ^ 2) → Bool) := Measure.pi fun _ : Fin (2 ^ 2) ↦ boolUnifPMF.toMeasure
    let hN : 0 < 2 ^ 2 := by norm_num
    let μ_joint := ν.prod (Measure.pi fun _ : Fin 64 ↦ (uniformRowPMF hN).toMeasure)
    tauJointScore A B = 0 ∧
      (∀ σ : Fin (2 ^ 2) → Bool,
        (∀ i : Fin (2 ^ 2), leverageScore (srhtPreconditioner 2 σ * A) i = 1 / 4 ∧
          leverageScore (srhtPreconditioner 2 σ * B) i = 1 / 4) ∧
        tauJointScore (srhtPreconditioner 2 σ * A) (srhtPreconditioner 2 σ * B) = 1 ∧
        assVariance (srhtPreconditioner 2 σ * A) (srhtPreconditioner 2 σ * B)) ∧
      (3 / 4 : ℝ) ≤ μ_joint.real {p : (Fin (2 ^ 2) → Bool) × (Fin 64 → Fin (2 ^ 2)) |
        spAmmChar (srhtPreconditioner 2 p.1 * A) (srhtPreconditioner 2 p.1 * B)
          (uniformSubsampleSketch p.2) (1 / 2) ∧
        ‖Aᵀ * B - (uniformSubsampleSketch p.2 * (srhtPreconditioner 2 p.1 * A))ᵀ *
          (uniformSubsampleSketch p.2 * (srhtPreconditioner 2 p.1 * B))‖ ≤
          (1 / 2) * ‖A‖ * ‖B‖} := by
  intro A B ν hN μ_joint
  let e (idx : Fin (2 ^ 2)) : Matrix (Fin (2 ^ 2)) (Fin 1) ℝ :=
    Matrix.of fun i _ ↦ if i = idx then 1 else 0
  have hunit_orth (idx : Fin (2 ^ 2)) : (e idx)ᵀ * e idx = 1 := by
    ext j k; rw [Subsingleton.elim j 0, Subsingleton.elim k 0, Matrix.mul_apply,
      Matrix.one_apply_eq, Finset.sum_eq_single idx (fun x _ hx ↦ by simp [e, hx])
        (fun h ↦ absurd (Finset.mem_univ idx) h)]; simp [e]
  have htau0 : tauJointScore A B = 0 := by
    rw [tauJointScore_def]
    refine Finset.sum_eq_zero fun i _ ↦ (jointLeverageScore_eq_zero_iff A B i i).mpr ?_
    by_cases hi0 : i = 0; · subst hi0; right; simp [leverageScore_def, B]
    · left; simp [leverageScore_def, A, hi0]
  have hlvg (idx : Fin (2 ^ 2)) (σ : Fin (2 ^ 2) → Bool) (i : Fin (2 ^ 2)) :
      leverageScore (srhtPreconditioner 2 σ * e idx) i = 1 / 4 := by
    rw [leverageScore_def, Fintype.sum_unique, show (srhtPreconditioner 2 σ * e idx) i default =
      normalizedWalsh 2 i idx * (if σ idx then 1 else -1) by
        rw [Matrix.mul_apply, Finset.sum_eq_single idx (fun k _ hk ↦ by simp [e, hk])
          (fun h ↦ absurd (Finset.mem_univ idx) h)]
        simp [e, srhtPreconditioner_def, rademacherDiag_def, mul_diagonal],
      Real.norm_eq_abs, abs_mul, show |if σ idx then (1 : ℝ) else -1| = 1 by cases σ idx <;> simp,
      mul_one, normalizedWalsh_apply, abs_mul, NormedSpace.JohnsonSzankowski.abs_walsh, mul_one,
      sq_abs, one_div, inv_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hjls (σ : Fin (2 ^ 2) → Bool) (i : Fin (2 ^ 2)) :
      jointLeverageScore (srhtPreconditioner 2 σ * A) (srhtPreconditioner 2 σ * B) i i = 1 / 4 := by
    rw [jointLeverageScore_def, hlvg 0 σ i, hlvg 1 σ i,
      show (1 / 4 : ℝ) * (1 / 4) = (1 / 4 : ℝ) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
  have hdet (σ : Fin (2 ^ 2) → Bool) :
      (∀ i : Fin (2 ^ 2), leverageScore (srhtPreconditioner 2 σ * A) i = 1 / 4 ∧
        leverageScore (srhtPreconditioner 2 σ * B) i = 1 / 4) ∧
      tauJointScore (srhtPreconditioner 2 σ * A) (srhtPreconditioner 2 σ * B) = 1 ∧
      assVariance (srhtPreconditioner 2 σ * A) (srhtPreconditioner 2 σ * B) := by
    have htau1 : tauJointScore (srhtPreconditioner 2 σ * A) (srhtPreconditioner 2 σ * B) = 1 := by
      rw [tauJointScore_def]; simp_rw [hjls σ]; norm_num
    refine ⟨fun i ↦ ⟨hlvg 0 σ i, hlvg 1 σ i⟩, htau1, (assVariance_def _ _).mpr fun i ↦ ?_⟩
    rw [alphaRatio_def, alphaRatio_def, hlvg 0 σ i, hlvg 1 σ i, muDimBound_self, htau1]; norm_num
  have huniv : {σ : Fin (2 ^ 2) → Bool |
      ∃ hτ' : 0 < tauJointScore (srhtPreconditioner 2 σ * A) (srhtPreconditioner 2 σ * B),
        assVariance (srhtPreconditioner 2 σ * A) (srhtPreconditioner 2 σ * B) ∧
          ∀ i : Fin (2 ^ 2),
            (1 : ℝ) * (jointLeveragePMF hτ' i).toReal ≤ 1 / ((2 ^ 2 : ℕ) : ℝ)} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun σ ↦ ⟨by linarith [(hdet σ).2.1], (hdet σ).2.2, fun i ↦ by
      rw [one_mul, jointLeveragePMF_toReal, (hdet σ).2.1, hjls σ]; norm_num⟩
  have hflat : (1 : ℝ) - 0 ≤ ν.real {σ : Fin (2 ^ 2) → Bool |
      ∃ hτ' : 0 < tauJointScore (srhtPreconditioner 2 σ * A) (srhtPreconditioner 2 σ * B),
        assVariance (srhtPreconditioner 2 σ * A) (srhtPreconditioner 2 σ * B) ∧
          ∀ i : Fin (2 ^ 2),
            (1 : ℝ) * (jointLeveragePMF hτ' i).toReal ≤ 1 / ((2 ^ 2 : ℕ) : ℝ)} := by
    rw [huniv, probReal_univ]; norm_num
  have hr : (16 / 3 : ℝ) * muDimBound 1 1 * Real.log (2 * muDimBound 1 1 / (1 / 4)) /
      ((1 : ℝ) * (1 / 2) ^ 2) ≤ ((64 : ℕ) : ℝ) := by
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have hlog8 : Real.log 8 < 3 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by
      simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_one]
        using pow_lt_pow_left₀ h2 (by norm_num) (by norm_num : 3 ≠ 0))
    rw [muDimBound_self, Nat.cast_one, show (2 : ℝ) * 1 / (1 / 4) = 8 by norm_num,
      show (16 / 3 : ℝ) * 1 * Real.log 8 / (1 * (1 / 2) ^ 2) = (64 / 3) * Real.log 8 by ring,
      Nat.cast_ofNat]; linarith
  exact ⟨htau0, hdet, le_trans (by simp [Real.sqrt_one]; norm_num)
    (cor_data_obl hN (hunit_orth 0) (hunit_orth 1) le_rfl le_rfl ν
      (measurable_of_finite (srhtPreconditioner 2)) (srhtPreconditioner_transpose_mul_self 2)
      zero_le_one zero_lt_one (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) hflat hr).1⟩

end DataObliviousAMM
end Papers.arxiv_2610_29466
end
