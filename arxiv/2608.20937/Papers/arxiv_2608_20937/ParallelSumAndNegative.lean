module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xing Li, Bin Zhou,
"A negative exponent range for Audenaert's complementary McCarthy trace inequality",
arXiv:2608.20937 (v1), https://arxiv.org/abs/2608.20937v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Analysis.Matrix.SchattenNorm

import Papers.arxiv_2608_20937.Preliminaries

/-!
# Parallel Sum Trace Inequalities and the Negative Exponent Range

This module formalizes Sections 3 and 4 and
Theorem 1.1(i) of Xing Li and Bin Zhou, *A negative exponent range for Audenaert's
complementary McCarthy trace inequality* (`arXiv:2608.20937v1`):

1. **One-parameter asymmetric parallel sum trace inequality** (`parallelSum_asym_trace_rpow_le`,
   `parallelSum_asym_trace_rpow_le_scalar`, Theorem 3.1, Equation (3.1)):
   for positive definite matrices `X, Y`, `r > 0`, and `0 < t < 1` with `m_t = max(t, 1 - t)`,
   `Tr((X : Y)^r) + (m_t⁻¹ - m_t^r) ‖X^(1 - t) Y^t‖_r^r ≤ Tr(X^r) + Tr(Y^r)`.
2. **Symmetric parallel sum trace inequality and coefficient optimality**
   (`parallelSum_trace_rpow_le`, `parallelSum_trace_rpow_le_scalar`,
   `parallelSum_trace_rpow_coeff_optimal`, Theorem 3.3, Equation (3.5)): at `t = 1 / 2`,
   `Tr((X : Y)^r) + (2 - 2^(-r)) ‖X^(1/2) Y^(1/2)‖_r^r ≤ Tr(X^r) + Tr(Y^r)`, and the constant
   `2 - 2^(-r)` cannot be increased uniformly over positive definite `X, Y`.
3. **Complementary McCarthy trace inequality for negative exponents**
   (`complementary_mccarthy_negative`, `complementary_mccarthy_negative_scalar`, Theorem 4.1
   and Theorem 1.1(i), Equation (1.2)): for positive definite matrices `A, B` and every `q < 0`,
   `Tr((A + B)^q) ≤ Tr(A^q) + Tr(B^q) + (2^q - 2) Tr((A^(1/2) B A^(1/2))^(q/2))`.

## Main declarations

- `Papers.arxiv_2608_20937.asymWeight`
- `Papers.arxiv_2608_20937.parallelSum_asym_trace_rpow_le`
- `Papers.arxiv_2608_20937.parallelSum_asym_trace_rpow_le_scalar`
- `Papers.arxiv_2608_20937.parallelSum_trace_rpow_le`
- `Papers.arxiv_2608_20937.parallelSum_trace_rpow_le_scalar`
- `Papers.arxiv_2608_20937.parallelSum_trace_rpow_coeff_optimal`
- `Papers.arxiv_2608_20937.complementary_mccarthy_negative`
- `Papers.arxiv_2608_20937.complementary_mccarthy_negative_scalar`

## Source correspondence

`ak_complementary_mccarthy_arxiv.tex`:
- Theorem 3.1 and Equation (3.1) (`ak_complementary_mccarthy_arxiv.tex:302-310`):
  `parallelSum_asym_trace_rpow_le`, `parallelSum_asym_trace_rpow_le_scalar`.
- Theorem 3.3 and Equation (3.5) (`ak_complementary_mccarthy_arxiv.tex:379-388`):
  `parallelSum_trace_rpow_le`, `parallelSum_trace_rpow_le_scalar`,
  `parallelSum_trace_rpow_coeff_optimal`.
- Theorem 4.1 and Theorem 1.1(i), Equation (1.2)
  (`ak_complementary_mccarthy_arxiv.tex:73-78, 90-97, 408-416`):
  `complementary_mccarthy_negative`, `complementary_mccarthy_negative_scalar`.

## Formalization notes

- `parallelSum_trace_rpow_coeff_optimal` includes `[Nonempty n]` so that the identity matrix has
  positive trace; the parallel-sum inequalities hold for all finite `n`.
-/

public section

noncomputable section

open Finset Set
open scoped BigOperators ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2608_20937

/-! ### Asymmetric Weight Function `m_t = max(t, 1 - t)` -/

section AsymmetricWeight

/-- The asymmetric weight `m_t = max(t, 1 - t)` for `t ∈ (0, 1)`. -/
public abbrev asymWeight (t : ℝ) : ℝ := max t (1 - t)

/-- Definitional unfolding of `asymWeight`. -/
lemma asymWeight_def (t : ℝ) : asymWeight t = max t (1 - t) := rfl

/-- `1 / 2 ≤ m_t` for every `t : ℝ`. -/
lemma half_le_asymWeight (t : ℝ) : (1 : ℝ) / 2 ≤ asymWeight t := by
  rw [asymWeight_def]
  linarith [le_max_left t (1 - t), le_max_right t (1 - t)]

/-- `0 < m_t` for every `t : ℝ`. -/
lemma asymWeight_pos (t : ℝ) : 0 < asymWeight t := by
  linarith [half_le_asymWeight t]

/-- `m_t < 1` whenever `0 < t < 1`. -/
lemma asymWeight_lt_one {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : asymWeight t < 1 := by
  rw [asymWeight_def]
  exact max_lt ht.2 (sub_lt_self 1 ht.1)

/-- At `t = 2⁻¹`, `m_{1/2} = 2⁻¹`. -/
@[simp] lemma asymWeight_inv_two : asymWeight (2⁻¹ : ℝ) = (2⁻¹ : ℝ) := by
  rw [asymWeight_def]
  norm_num

/-- `0 < m_t⁻¹ - m_t^r` whenever `r > 0` and `0 < t < 1`. -/
lemma asymWeight_inv_sub_rpow_pos {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < (asymWeight t)⁻¹ - (asymWeight t) ^ r := by
  have hm_pos : 0 < asymWeight t := asymWeight_pos t
  have hm_lt : asymWeight t < 1 := asymWeight_lt_one ht
  have hinv : 1 < (asymWeight t)⁻¹ := one_lt_inv₀ hm_pos |>.mpr hm_lt
  have hrpow : (asymWeight t) ^ r < 1 := Real.rpow_lt_one hm_pos.le hm_lt hr
  linarith

end AsymmetricWeight

/-! ### Parallel Sum Trace Inequalities -/

section ParallelSumInequalities

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma parallelSum_le_asymWeight_smul_weightedHarmonicMean {X Y : Matrix n n 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Matrix.parallelSum X Y ≤ asymWeight t • weightedHarmonicMean t X Y := by
  have ht0 : 0 < t := ht.1
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hm_pos : 0 < asymWeight t := asymWeight_pos t
  have hle_left : 1 - t ≤ asymWeight t := le_max_right t (1 - t)
  have hle_right : t ≤ asymWeight t := le_max_left t (1 - t)
  have hcomb : (1 - t) • X⁻¹ + t • Y⁻¹ ≤ asymWeight t • (X⁻¹ + Y⁻¹) := by
    rw [smul_add]
    exact add_le_add (smul_le_smul_of_nonneg_right hle_left hX.inv.posSemidef.nonneg)
      (smul_le_smul_of_nonneg_right hle_right hY.inv.posSemidef.nonneg)
  have hcomb_pd : ((1 - t) • X⁻¹ + t • Y⁻¹).PosDef :=
    (hX.inv.smul h1t).add (hY.inv.smul ht0)
  have hinv_le : (asymWeight t • (X⁻¹ + Y⁻¹))⁻¹ ≤ weightedHarmonicMean t X Y := by
    rw [weightedHarmonicMean_def]
    exact hcomb_pd.inv_le_inv hcomb
  have hmul : (asymWeight t • (X⁻¹ + Y⁻¹)) * ((asymWeight t)⁻¹ • (X⁻¹ + Y⁻¹)⁻¹) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hX.add_inv_posDef hY).isUnit),
      mul_inv_cancel₀ hm_pos.ne', one_smul]
  rw [Matrix.inv_eq_right_inv hmul, ← hX.parallelSum_eq_inv_add_inv hY] at hinv_le
  have hsmul := smul_le_smul_of_nonneg_left hinv_le hm_pos.le
  rwa [smul_smul, mul_inv_cancel₀ hm_pos.ne', one_smul] at hsmul

private lemma parallelSum_le_asymWeight_smul_weightedGeometricMean {X Y : Matrix n n 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Matrix.parallelSum X Y ≤ asymWeight t • Matrix.weightedGeometricMean t X Y := by
  refine (parallelSum_le_asymWeight_smul_weightedHarmonicMean hX hY ht).trans ?_
  exact smul_le_smul_of_nonneg_left (weightedMeanChain hX hY ht).1 (asymWeight_pos t).le

/-- **One-parameter parallel sum inequality** (Theorem 3.1, Equation (3.1),
`ak_complementary_mccarthy_arxiv.tex:302-310`): for positive definite `X, Y`, `r > 0`, and
`0 < t < 1`, `re Tr((X : Y)^r) + (m_t⁻¹ - m_t^r) ‖X^(1 - t) Y^t‖_r^r ≤ re Tr(X^r) + re Tr(Y^r)`.
-/
theorem parallelSum_asym_trace_rpow_le {X Y : Matrix n n 𝕜} (hX : X.PosDef) (hY : Y.PosDef)
    {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioo (0 : ℝ) 1) :
    RCLike.re ((Matrix.parallelSum X Y) ^ r).trace +
        ((asymWeight t)⁻¹ - (asymWeight t) ^ r) *
          Matrix.schattenNorm r (X ^ ((1 : ℝ) - t) * Y ^ t) ^ r ≤
      RCLike.re (X ^ r).trace + RCLike.re (Y ^ r).trace := by
  have hm_pos : 0 < asymWeight t := asymWeight_pos t
  have h1t : 0 ≤ 1 - t := (sub_pos.mpr ht.2).le
  have ht0 : 0 ≤ t := ht.1.le
  set G : ℝ := Matrix.schattenNorm r (X ^ ((1 : ℝ) - t) * Y ^ t) ^ r
  set S : ℝ := RCLike.re (X ^ r).trace + RCLike.re (Y ^ r).trace
  have hH_le : RCLike.re ((Matrix.parallelSum X Y) ^ r).trace ≤ asymWeight t ^ r * G := by
    have hmon := re_trace_rpow_le_of_le (hX.posDef_parallelSum hY).posSemidef
      (parallelSum_le_asymWeight_smul_weightedGeometricMean hX hY ht) hr
    rw [(hX.weightedGeometricMean_posDef hY t).smul_rpow hm_pos, Matrix.trace_smul,
      RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul, RCLike.re_ofReal_mul] at hmon
    exact hmon.trans (mul_le_mul_of_nonneg_left (trace_weightedGeometricMean_rpow_le hX hY hr ht)
      (Real.rpow_nonneg hm_pos.le r))
  have hG_le : (asymWeight t)⁻¹ * G ≤ S := by
    have hx_nonneg : 0 ≤ RCLike.re (X ^ r).trace := by
      simpa only [map_zero] using
        (RCLike.le_iff_re_im.mp (Matrix.posSemidef_rpow X r).trace_nonneg).1
    have hy_nonneg : 0 ≤ RCLike.re (Y ^ r).trace := by
      simpa only [map_zero] using
        (RCLike.le_iff_re_im.mp (Matrix.posSemidef_rpow Y r).trace_nonneg).1
    have hholder := schattenNorm_rpow_mul_rpow_le hX hY hr ht
    have hamgm := Real.geom_mean_le_arith_mean2_weighted h1t ht0 hx_nonneg hy_nonneg
      (sub_add_cancel 1 t)
    have hlin : (1 - t) * RCLike.re (X ^ r).trace + t * RCLike.re (Y ^ r).trace ≤
        asymWeight t * S := by
      simp only [S, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right t (1 - t)) hx_nonneg)
        (mul_le_mul_of_nonneg_right (le_max_left t (1 - t)) hy_nonneg)
    have hGS : G ≤ asymWeight t * S := hholder.trans (hamgm.trans hlin)
    have hmul := mul_le_mul_of_nonneg_left hGS (inv_nonneg.mpr hm_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul] at hmul
  linarith

/-- Scalar-order variant of `parallelSum_asym_trace_rpow_le` in `𝕜`. -/
theorem parallelSum_asym_trace_rpow_le_scalar {X Y : Matrix n n 𝕜} (hX : X.PosDef) (hY : Y.PosDef)
    {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ((Matrix.parallelSum X Y) ^ r).trace +
        (((asymWeight t)⁻¹ - (asymWeight t) ^ r) *
          Matrix.schattenNorm r (X ^ ((1 : ℝ) - t) * Y ^ t) ^ r : ℝ) ≤
      (X ^ r).trace + (Y ^ r).trace := by
  have him : ∀ {M : Matrix n n 𝕜}, M.PosSemidef → RCLike.im (M ^ r).trace = 0 := fun {M} _ ↦ by
    rw [(Matrix.posSemidef_rpow M r).isHermitian.trace_eq_sum_eigenvalues, map_sum]
    simp
  rw [RCLike.le_iff_re_im]
  refine ⟨?_, ?_⟩
  · simpa only [map_add, RCLike.ofReal_re] using parallelSum_asym_trace_rpow_le hX hY hr ht
  · simp [him (hX.posDef_parallelSum hY).posSemidef, him hX.posSemidef, him hY.posSemidef]

/-- **Symmetric parallel sum inequality** (Theorem 3.3, Equation (3.5),
`ak_complementary_mccarthy_arxiv.tex:379-388`):
for positive definite matrices `X, Y` and `r > 0`,
`re Tr((X : Y)^r) + (2 - 2^(-r)) ‖X^(1/2) Y^(1/2)‖_r^r ≤ re Tr(X^r) + re Tr(Y^r)`. -/
theorem parallelSum_trace_rpow_le {X Y : Matrix n n 𝕜} (hX : X.PosDef) (hY : Y.PosDef) {r : ℝ}
    (hr : 0 < r) :
    RCLike.re ((Matrix.parallelSum X Y) ^ r).trace +
        (2 - (2 : ℝ) ^ (-r)) *
          Matrix.schattenNorm r (X ^ ((1 : ℝ) / 2) * Y ^ ((1 : ℝ) / 2)) ^ r ≤
      RCLike.re (X ^ r).trace + RCLike.re (Y ^ r).trace := by
  have ht : ((1 : ℝ) / 2) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := parallelSum_asym_trace_rpow_le hX hY hr ht
  rw [one_div, asymWeight_inv_two, inv_inv,
    show ((2⁻¹ : ℝ)) ^ r = (2 : ℝ) ^ (-r) by
      rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)],
    show (1 : ℝ) - 2⁻¹ = (1 : ℝ) / 2 by ring] at h
  simpa only [one_div] using h

/-- Scalar-order variant of `parallelSum_trace_rpow_le` in `𝕜`. -/
theorem parallelSum_trace_rpow_le_scalar {X Y : Matrix n n 𝕜} (hX : X.PosDef) (hY : Y.PosDef)
    {r : ℝ} (hr : 0 < r) :
    ((Matrix.parallelSum X Y) ^ r).trace +
        ((2 - (2 : ℝ) ^ (-r)) *
          Matrix.schattenNorm r (X ^ ((1 : ℝ) / 2) * Y ^ ((1 : ℝ) / 2)) ^ r : ℝ) ≤
      (X ^ r).trace + (Y ^ r).trace := by
  have him : ∀ {M : Matrix n n 𝕜}, M.PosSemidef → RCLike.im (M ^ r).trace = 0 := fun {M} _ ↦ by
    rw [(Matrix.posSemidef_rpow M r).isHermitian.trace_eq_sum_eigenvalues, map_sum]
    simp
  rw [RCLike.le_iff_re_im]
  refine ⟨?_, ?_⟩
  · simpa only [map_add, RCLike.ofReal_re] using parallelSum_trace_rpow_le hX hY hr
  · simp [him (hX.posDef_parallelSum hY).posSemidef, him hX.posSemidef, him hY.posSemidef]

/-- **Optimality of the symmetric parallel sum coefficient `2 - 2^(-r)`**:
on any nonempty index type `n`, for every `r > 0` and every `c > 2 - 2^(-r)`, there exist positive
definite matrices `X, Y` (specifically `X = Y = 1`) for which the inequality with `c` fails. -/
theorem parallelSum_trace_rpow_coeff_optimal [Nonempty n] {r c : ℝ} (hr : 0 < r)
    (hc : 2 - (2 : ℝ) ^ (-r) < c) :
    ∃ X Y : Matrix n n 𝕜, X.PosDef ∧ Y.PosDef ∧
      RCLike.re (X ^ r).trace + RCLike.re (Y ^ r).trace <
        RCLike.re ((Matrix.parallelSum X Y) ^ r).trace +
          c * Matrix.schattenNorm r (X ^ ((1 : ℝ) / 2) * Y ^ ((1 : ℝ) / 2)) ^ r := by
  refine ⟨1, 1, Matrix.PosDef.one, Matrix.PosDef.one, ?_⟩
  have h1_rpow : ∀ s : ℝ, ((1 : Matrix n n 𝕜) ^ s) = 1 := fun _ ↦ CFC.one_rpow
  have h1_tr : RCLike.re ((1 : Matrix n n 𝕜).trace) = (Fintype.card n : ℝ) := by
    simp [Matrix.trace]
  have hpar : Matrix.parallelSum (1 : Matrix n n 𝕜) 1 = ((1 : ℝ) / 2) • (1 : Matrix n n 𝕜) :=
    Matrix.PosDef.one.parallelSum_self
  have hpar_tr : RCLike.re ((Matrix.parallelSum (1 : Matrix n n 𝕜) 1) ^ r).trace =
      (2 : ℝ) ^ (-r) * (Fintype.card n : ℝ) := by
    rw [hpar, Matrix.PosDef.one.smul_rpow (by norm_num : (0 : ℝ) < 1 / 2), h1_rpow,
      Matrix.trace_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul,
      RCLike.re_ofReal_mul, h1_tr, one_div, Real.inv_rpow (by norm_num),
      Real.rpow_neg (by norm_num)]
  have hsch : Matrix.schattenNorm r
      ((1 : Matrix n n 𝕜) ^ ((1 : ℝ) / 2) * (1 : Matrix n n 𝕜) ^ ((1 : ℝ) / 2)) ^ r =
      (Fintype.card n : ℝ) := by
    rw [h1_rpow, Matrix.mul_one, Matrix.schattenNorm_eq_re_trace_rpow,
      Matrix.abs_of_posSemidef Matrix.PosSemidef.one, h1_rpow, h1_tr,
      ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hr.ne', Real.rpow_one]
  rw [h1_rpow, h1_tr, hpar_tr, hsch]
  have hcard_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  nlinarith

end ParallelSumInequalities

/-! ### Negative Exponent Complementary McCarthy Trace Inequality -/

section NegativeExponent

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma inv_sqrt_mul_mul_sqrt_eq {A : Matrix n n 𝕜} (hA : A.PosDef) (B : Matrix n n 𝕜) :
    (A ^ ((1 : ℝ) / 2) * B * A ^ ((1 : ℝ) / 2))⁻¹ =
      A⁻¹ ^ ((1 : ℝ) / 2) * B⁻¹ * A⁻¹ ^ ((1 : ℝ) / 2) := by
  have hinv_half : (A ^ ((1 : ℝ) / 2))⁻¹ = A⁻¹ ^ ((1 : ℝ) / 2) := by
    rw [← hA.rpow_neg ((1 : ℝ) / 2), Matrix.nonsing_inv_eq_ringInverse,
      CFC.inverse_rpow A ((1 : ℝ) / 2) hA.isStrictlyPositive]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hinv_half, Matrix.mul_assoc]

private lemma re_trace_sqrt_mul_mul_sqrt_rpow_eq_schattenNorm {X Y : Matrix n n 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) {r : ℝ} (hr : 0 < r) :
    RCLike.re ((X ^ ((1 : ℝ) / 2) * Y * X ^ ((1 : ℝ) / 2)) ^ (r / 2)).trace =
      Matrix.schattenNorm r (X ^ ((1 : ℝ) / 2) * Y ^ ((1 : ℝ) / 2)) ^ r := by
  set M : Matrix n n 𝕜 := X ^ ((1 : ℝ) / 2) * Y ^ ((1 : ℝ) / 2)
  have hX12 := hX.rpow_posDef ((1 : ℝ) / 2)
  have hY12 := hY.rpow_posDef ((1 : ℝ) / 2)
  have hM_unit : IsUnit M := hX12.isUnit.mul hY12.isUnit
  have hAbs_unit : IsUnit (CFC.abs M) :=
    isUnit_of_mul_isUnit_left (by rw [Matrix.abs_mul_self]; exact hM_unit.star.mul hM_unit)
  have hAbs_pd : (CFC.abs M).PosDef :=
    (Matrix.posSemidef_abs M).posDef_iff_isUnit.mpr hAbs_unit
  have hMMH : M * Mᴴ = X ^ ((1 : ℝ) / 2) * Y * X ^ ((1 : ℝ) / 2) := by
    simp only [M, Matrix.conjTranspose_mul, hX12.isHermitian.eq, hY12.isHermitian.eq,
      Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc (Y ^ ((1 : ℝ) / 2)), ← CFC.rpow_add hY.isUnit, add_halves,
      CFC.rpow_one Y hY.posSemidef.nonneg]
  have hMHM_eq : Mᴴ * M = (CFC.abs M) ^ (2 : ℝ) := by
    rw [← Matrix.abs_mul_self, show (2 : ℝ) = 1 + 1 by norm_num, CFC.rpow_add hAbs_unit,
      CFC.rpow_one (CFC.abs M) (Matrix.posSemidef_abs M).nonneg]
  have hlog := Matrix.isLogMajorizedBy_conjTranspose_mul_self M
  have htr_eq : RCLike.re ((Mᴴ * M) ^ (r / 2)).trace = RCLike.re ((M * Mᴴ) ^ (r / 2)).trace :=
    le_antisymm (hlog.re_trace_rpow_le (half_pos hr).le)
      (((Matrix.posSemidef_conjTranspose_mul_self M).isLogMajorizedBy_of_charpoly_eq
        (Matrix.isHermitian_mul_conjTranspose_self M)
        (Matrix.charpoly_mul_comm M Mᴴ)).re_trace_rpow_le (half_pos hr).le)
  have habs_nonneg : 0 ≤ RCLike.re (((CFC.abs M) ^ r).trace) := by
    simpa only [map_zero] using
      (RCLike.le_iff_re_im.mp (Matrix.posSemidef_rpow (CFC.abs M) r).trace_nonneg).1
  have habs_rpow : ((CFC.abs M) ^ (2 : ℝ)) ^ (r / 2) = (CFC.abs M) ^ r := by
    rw [CFC.rpow_rpow (CFC.abs M) 2 (r / 2) hAbs_pd.isStrictlyPositive,
      show (2 : ℝ) * (r / 2) = r by ring]
  rw [← hMMH, ← htr_eq, hMHM_eq, habs_rpow, Matrix.schattenNorm_eq_re_trace_rpow,
    ← Real.rpow_mul habs_nonneg, one_div_mul_cancel hr.ne', Real.rpow_one]

/-- **Negative exponent complementary McCarthy trace inequality** (Theorem 4.1 and Theorem 1.1(i),
Equation (1.2), `ak_complementary_mccarthy_arxiv.tex:73-78, 90-97, 408-416`): for positive
definite matrices `A, B` and every `q < 0`,
`re Tr((A + B)^q) ≤ re Tr(A^q) + re Tr(B^q) + (2^q - 2) re Tr((A^(1/2) B A^(1/2))^(q/2))`. -/
theorem complementary_mccarthy_negative {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    {q : ℝ} (hq : q < 0) :
    RCLike.re ((A + B) ^ q).trace ≤
      RCLike.re (A ^ q).trace + RCLike.re (B ^ q).trace +
        ((2 : ℝ) ^ q - 2) *
          RCLike.re ((A ^ ((1 : ℝ) / 2) * B * A ^ ((1 : ℝ) / 2)) ^ (q / 2)).trace := by
  set r : ℝ := -q
  have hr : 0 < r := neg_pos.mpr hq
  have hq_eq : q = -r := (neg_neg q).symm
  set X : Matrix n n 𝕜 := A⁻¹
  set Y : Matrix n n 𝕜 := B⁻¹
  have hX : X.PosDef := hA.inv
  have hY : Y.PosDef := hB.inv
  have hAB : (A + B) ^ q = (Matrix.parallelSum X Y) ^ r := by
    rw [hq_eq, (hA.add hB).rpow_neg r, hX.parallelSum_eq_inv_add_inv hY]
    simp only [X, Y,
      Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit),
      Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit)]
  have hAq : A ^ q = X ^ r := by
    rw [hq_eq, hA.rpow_neg r]
  have hBq : B ^ q = Y ^ r := by
    rw [hq_eq, hB.rpow_neg r]
  have hmid_pd : (A ^ ((1 : ℝ) / 2) * B * A ^ ((1 : ℝ) / 2)).PosDef := by
    have hA12 := hA.rpow_posDef ((1 : ℝ) / 2)
    have heq : A ^ ((1 : ℝ) / 2) * B * A ^ ((1 : ℝ) / 2) =
        (A ^ ((1 : ℝ) / 2))ᴴ * B * A ^ ((1 : ℝ) / 2) := by
      rw [hA12.isHermitian.eq]
    rw [heq]
    exact hB.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hA12.isUnit)
  have hmix : RCLike.re ((A ^ ((1 : ℝ) / 2) * B * A ^ ((1 : ℝ) / 2)) ^ (q / 2)).trace =
      Matrix.schattenNorm r (X ^ ((1 : ℝ) / 2) * Y ^ ((1 : ℝ) / 2)) ^ r := by
    rw [show q / 2 = -(r / 2) by simp only [r]; ring, hmid_pd.rpow_neg (r / 2),
      inv_sqrt_mul_mul_sqrt_eq hA B]
    exact re_trace_sqrt_mul_mul_sqrt_rpow_eq_schattenNorm hX hY hr
  have hpar := parallelSum_trace_rpow_le hX hY hr
  rw [← hAB, ← hAq, ← hBq, ← hmix, show -r = q by simp only [r]; ring] at hpar
  linarith

/-- Scalar-order variant of `complementary_mccarthy_negative` in `𝕜`. -/
theorem complementary_mccarthy_negative_scalar {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    {q : ℝ} (hq : q < 0) :
    ((A + B) ^ q).trace ≤
      (A ^ q).trace + (B ^ q).trace +
        (((2 : ℝ) ^ q - 2 : ℝ) : 𝕜) *
          ((A ^ ((1 : ℝ) / 2) * B * A ^ ((1 : ℝ) / 2)) ^ (q / 2)).trace := by
  have him : ∀ {M : Matrix n n 𝕜} (s : ℝ), M.PosSemidef → RCLike.im (M ^ s).trace = 0 :=
    fun s _ ↦ by
      rw [(Matrix.posSemidef_rpow _ s).isHermitian.trace_eq_sum_eigenvalues, map_sum]
      simp
  have hmid_psd : (A ^ ((1 : ℝ) / 2) * B * A ^ ((1 : ℝ) / 2)).PosSemidef := by
    have hA12 := hA.rpow_posDef ((1 : ℝ) / 2)
    have heq : A ^ ((1 : ℝ) / 2) * B * A ^ ((1 : ℝ) / 2) =
        (A ^ ((1 : ℝ) / 2))ᴴ * B * A ^ ((1 : ℝ) / 2) := by
      rw [hA12.isHermitian.eq]
    rw [heq]
    exact hB.posSemidef.conjTranspose_mul_mul_same _
  have him_mix : RCLike.im ((A ^ ((1 : ℝ) / 2) * B * A ^ ((1 : ℝ) / 2)) ^ (q / 2)).trace = 0 :=
    him (q / 2) hmid_psd
  rw [RCLike.le_iff_re_im]
  refine ⟨?_, ?_⟩
  · simpa only [map_add, RCLike.re_ofReal_mul] using complementary_mccarthy_negative hA hB hq
  · simp only [map_add, RCLike.im_ofReal_mul, him q (hA.add hB).posSemidef, him q hA.posSemidef,
      him q hB.posSemidef, him_mix, add_zero, mul_zero]

end NegativeExponent

end Papers.arxiv_2608_20937
