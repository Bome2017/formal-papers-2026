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

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

import PaperLib.Analysis.Matrix.PartitionedSchatten
import Papers.arxiv_2608_20937.ParallelSumAndNegative
import Papers.arxiv_2608_20937.Preliminaries

/-!
# The Positive Exponent Range and Main Complementary McCarthy Theorem

This module formalizes Section 5 and the combined Theorem 1.1 of Xing Li and Bin Zhou, *A
negative exponent range for Audenaert's
complementary McCarthy trace inequality* (`arXiv:2608.20937v1`):

1. **Positive exponent complementary McCarthy trace inequality**
   (`complementary_mccarthy_positive`, `complementary_mccarthy_positive_scalar`, Proposition 5.1
   and Theorem 1.1(ii), Equation (1.3)): for positive semidefinite matrices `A, B ≥ 0` and every
   `q ≥ 2`, `Tr(A^q) + Tr(B^q) + (2^q - 2) Tr((A^(1/2) B A^(1/2))^(q/2)) ≤ Tr((A + B)^q)`,
   proved by applying Audenaert's norm-compression inequality (Lemma 2.4) to the `2 × 2` positive
   semidefinite Gram block matrix `M = V V*` of `V = col(A^(1/2), B^(1/2))`.
2. **Combined main theorem** (`complementary_mccarthy_main`, `complementary_mccarthy_main_scalar`,
   Theorem 1.1): packages both the `q < 0` upper bound on positive definite matrices and the
   `q ≥ 2` lower bound on positive semidefinite matrices.

## Main declarations

- `Papers.arxiv_2608_20937.complementary_mccarthy_positive`
- `Papers.arxiv_2608_20937.complementary_mccarthy_positive_scalar`
- `Papers.arxiv_2608_20937.complementary_mccarthy_main`
- `Papers.arxiv_2608_20937.complementary_mccarthy_main_scalar`

## Source correspondence

`ak_complementary_mccarthy_arxiv.tex`:
- Proposition 5.1 (Section 5, Equations (5.1)--(5.2),
  `ak_complementary_mccarthy_arxiv.tex:459-517`):
  `complementary_mccarthy_positive`, `complementary_mccarthy_positive_scalar`.
- Theorem 1.1(i)--(ii), Equations (1.2)--(1.3) (`ak_complementary_mccarthy_arxiv.tex:73-97`):
  `complementary_mccarthy_main`, `complementary_mccarthy_main_scalar`.

## Formalization notes

None.
-/

public section

noncomputable section

open Finset Set
open scoped BigOperators ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2608_20937

section PositiveExponentAndMain

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma schattenNorm_rpow_eq_re_trace_of_posSemidef {k : Type*} [Fintype k] [DecidableEq k]
    {X : Matrix k k 𝕜} (hX : X.PosSemidef) {q : ℝ} (hq : 0 < q) :
    Matrix.schattenNorm q X ^ q = RCLike.re (X ^ q).trace := by
  have hnonneg : 0 ≤ RCLike.re (X ^ q).trace := by
    simpa only [map_zero] using
      (RCLike.le_iff_re_im.mp (Matrix.posSemidef_rpow X q).trace_nonneg).1
  rw [Matrix.schattenNorm_eq_re_trace_rpow, Matrix.abs_of_posSemidef hX,
    ← Real.rpow_mul hnonneg, one_div_mul_cancel hq.ne', Real.rpow_one]

private lemma re_trace_mul_conjTranspose_rpow_eq {k : Type*} [Fintype k] [DecidableEq k]
    (X : Matrix k k 𝕜) {s : ℝ} (hs : 0 ≤ s) :
    RCLike.re ((Xᴴ * X) ^ s).trace = RCLike.re ((X * Xᴴ) ^ s).trace :=
  le_antisymm
    ((Matrix.isLogMajorizedBy_conjTranspose_mul_self X).re_trace_rpow_le hs)
    (((Matrix.posSemidef_conjTranspose_mul_self X).isLogMajorizedBy_of_charpoly_eq
      (Matrix.isHermitian_mul_conjTranspose_self X)
      (Matrix.charpoly_mul_comm X Xᴴ)).re_trace_rpow_le hs)

private lemma schattenNorm_rpow_sqrt_mul_sqrt_eq_re_trace (A : Matrix n n 𝕜) {B : Matrix n n 𝕜}
    (hB : B.PosSemidef) {q : ℝ} (hq : 0 < q) :
    Matrix.schattenNorm q (A ^ ((1 : ℝ) / 2) * B ^ ((1 : ℝ) / 2)) ^ q =
      RCLike.re ((A ^ ((1 : ℝ) / 2) * B * A ^ ((1 : ℝ) / 2)) ^ (q / 2)).trace := by
  set SA : Matrix n n 𝕜 := A ^ ((1 : ℝ) / 2)
  set SB : Matrix n n 𝕜 := B ^ ((1 : ℝ) / 2)
  set Q : Matrix n n 𝕜 := SA * SB
  have hSA : SA.PosSemidef := Matrix.posSemidef_rpow A ((1 : ℝ) / 2)
  have hSB : SB.PosSemidef := Matrix.posSemidef_rpow B ((1 : ℝ) / 2)
  have hSB_sq : SB * SB = B := by
    simp only [SB, ← CFC.sqrt_eq_rpow, CFC.sqrt_mul_sqrt_self B hB.nonneg]
  have hQQH : Q * Qᴴ = SA * B * SA := by
    simp only [Q, Matrix.conjTranspose_mul, hSA.isHermitian.eq, hSB.isHermitian.eq,
      Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc SB, hSB_sq]
  have hQHQ : Qᴴ * Q = (CFC.abs Q) ^ (2 : ℝ) := by
    rw [← Matrix.abs_mul_self Q, ← sq,
      ← CFC.rpow_natCast (CFC.abs Q) 2 (Matrix.posSemidef_abs Q).nonneg, Nat.cast_ofNat]
  have habs_rpow : ((CFC.abs Q) ^ (2 : ℝ)) ^ (q / 2) = (CFC.abs Q) ^ q := by
    rw [CFC.rpow_rpow_of_exponent_nonneg (CFC.abs Q) 2 (q / 2) zero_le_two (half_pos hq).le
      (Matrix.posSemidef_abs Q).nonneg, show (2 : ℝ) * (q / 2) = q by ring]
  have hsch : Matrix.schattenNorm q Q ^ q = RCLike.re (((CFC.abs Q) ^ q).trace) := by
    have h := schattenNorm_rpow_eq_re_trace_of_posSemidef (Matrix.posSemidef_abs Q) hq
    rwa [Matrix.schattenNorm_eq_re_trace_rpow q (CFC.abs Q),
      Matrix.abs_of_posSemidef (Matrix.posSemidef_abs Q),
      ← Matrix.schattenNorm_eq_re_trace_rpow q Q] at h
  rw [hsch, ← habs_rpow, ← hQHQ, re_trace_mul_conjTranspose_rpow_eq Q (half_pos hq).le, hQQH]

/-- **Positive exponent complementary McCarthy trace inequality** (Proposition 5.1 and
Theorem 1.1(ii), Equation (1.3), `ak_complementary_mccarthy_arxiv.tex:80-97, 463-471`):
for positive semidefinite matrices `A, B ≥ 0` and every `q ≥ 2`,
`re Tr(A^q) + re Tr(B^q) + (2^q - 2) re Tr((A^(1/2) B A^(1/2))^(q/2)) ≤ re Tr((A + B)^q)`. -/
theorem complementary_mccarthy_positive {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) {q : ℝ} (hq : 2 ≤ q) :
    RCLike.re (A ^ q).trace + RCLike.re (B ^ q).trace +
        ((2 : ℝ) ^ q - 2) *
          RCLike.re ((A ^ ((1 : ℝ) / 2) * B * A ^ ((1 : ℝ) / 2)) ^ (q / 2)).trace ≤
      RCLike.re ((A + B) ^ q).trace := by
  have hq_pos : 0 < q := zero_lt_two.trans_le hq
  set SA : Matrix n n 𝕜 := A ^ ((1 : ℝ) / 2)
  set SB : Matrix n n 𝕜 := B ^ ((1 : ℝ) / 2)
  set Q : Matrix n n 𝕜 := SA * SB
  have hSA : SA.PosSemidef := Matrix.posSemidef_rpow A ((1 : ℝ) / 2)
  have hSB : SB.PosSemidef := Matrix.posSemidef_rpow B ((1 : ℝ) / 2)
  have hSA_sq : SA * SA = A := by
    simp only [SA, ← CFC.sqrt_eq_rpow, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  have hSB_sq : SB * SB = B := by
    simp only [SB, ← CFC.sqrt_eq_rpow, CFC.sqrt_mul_sqrt_self B hB.nonneg]
  set V : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := Matrix.fromBlocks SA 0 SB 0
  set M : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := Matrix.fromBlocks A Q Qᴴ B
  have hVVH : V * Vᴴ = M := by
    simp only [V, M, Q, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      Matrix.conjTranspose_mul, hSA.isHermitian.eq, hSB.isHermitian.eq, Matrix.conjTranspose_zero,
      Matrix.mul_zero, add_zero, hSA_sq, hSB_sq]
  have hVHV : Vᴴ * V = Matrix.fromBlocks (A + B) 0 0 0 := by
    simp only [V, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      hSA.isHermitian.eq, hSB.isHermitian.eq, Matrix.conjTranspose_zero, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, hSA_sq, hSB_sq]
  have hM_psd : M.PosSemidef := by
    have h : M = (Vᴴ)ᴴ * Vᴴ := by rw [Matrix.conjTranspose_conjTranspose, hVVH]
    exact h ▸ Matrix.posSemidef_conjTranspose_mul_self Vᴴ
  have hspec : Matrix.schattenNorm q M ^ q = RCLike.re ((A + B) ^ q).trace := by
    have hVHV_psd : (Matrix.fromBlocks (A + B) (0 : Matrix n n 𝕜) 0 0).PosSemidef :=
      hVHV ▸ Matrix.posSemidef_conjTranspose_mul_self V
    rw [schattenNorm_rpow_eq_re_trace_of_posSemidef hM_psd hq_pos, ← hVVH,
      ← re_trace_mul_conjTranspose_rpow_eq V hq_pos.le, hVHV,
      ← schattenNorm_rpow_eq_re_trace_of_posSemidef hVHV_psd hq_pos,
      Matrix.schattenNorm_rpow_fromBlocks_diag hq_pos (A + B) (0 : Matrix n n 𝕜),
      Matrix.schattenNorm_zero hq_pos, Real.zero_rpow hq_pos.ne', add_zero,
      schattenNorm_rpow_eq_re_trace_of_posSemidef (hA.add hB) hq_pos]
  have hcomp := audenaert_norm_compression_two_le hM_psd hq
  rw [hspec, schattenNorm_rpow_eq_re_trace_of_posSemidef hA hq_pos,
    schattenNorm_rpow_eq_re_trace_of_posSemidef hB hq_pos,
    schattenNorm_rpow_sqrt_mul_sqrt_eq_re_trace A hB hq_pos] at hcomp
  exact hcomp

/-- Scalar-order variant of `complementary_mccarthy_positive` in `𝕜`. -/
theorem complementary_mccarthy_positive_scalar {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) {q : ℝ} (hq : 2 ≤ q) :
    (A ^ q).trace + (B ^ q).trace +
        (((2 : ℝ) ^ q - 2 : ℝ) : 𝕜) *
          ((A ^ ((1 : ℝ) / 2) * B * A ^ ((1 : ℝ) / 2)) ^ (q / 2)).trace ≤
      ((A + B) ^ q).trace := by
  have him : ∀ {X : Matrix n n 𝕜} (s : ℝ), X.PosSemidef → RCLike.im (X ^ s).trace = 0 :=
    fun s _ ↦ by
      rw [(Matrix.posSemidef_rpow _ s).isHermitian.trace_eq_sum_eigenvalues, map_sum]
      simp
  have hmid_psd : (A ^ ((1 : ℝ) / 2) * B * A ^ ((1 : ℝ) / 2)).PosSemidef := by
    have hSA := Matrix.posSemidef_rpow A ((1 : ℝ) / 2)
    have heq : A ^ ((1 : ℝ) / 2) * B * A ^ ((1 : ℝ) / 2) =
        (A ^ ((1 : ℝ) / 2))ᴴ * B * A ^ ((1 : ℝ) / 2) := by
      rw [hSA.isHermitian.eq]
    rw [heq]
    exact hB.conjTranspose_mul_mul_same _
  rw [RCLike.le_iff_re_im]
  refine ⟨?_, ?_⟩
  · simpa only [map_add, RCLike.re_ofReal_mul] using complementary_mccarthy_positive hA hB hq
  · simp only [map_add, RCLike.im_ofReal_mul, him q hA, him q hB, him (q / 2) hmid_psd,
      him q (hA.add hB), add_zero, mul_zero]

/-- **Audenaert's complementary McCarthy trace inequalities (main result)**:
(i) for positive definite `A, B > 0` and every `q < 0`,
`re Tr((A + B)^q) ≤ re Tr(A^q) + re Tr(B^q) + (2^q - 2) re Tr((A^(1/2) B A^(1/2))^(q/2))`;
(ii) for positive semidefinite `A, B ≥ 0` and every `q ≥ 2`,
`re Tr(A^q) + re Tr(B^q) + (2^q - 2) re Tr((A^(1/2) B A^(1/2))^(q/2)) ≤ re Tr((A + B)^q)`. -/
theorem complementary_mccarthy_main (A B : Matrix n n 𝕜) :
    (A.PosDef → B.PosDef → ∀ {q : ℝ}, q < 0 →
      RCLike.re ((A + B) ^ q).trace ≤
        RCLike.re (A ^ q).trace + RCLike.re (B ^ q).trace +
          ((2 : ℝ) ^ q - 2) *
            RCLike.re ((A ^ ((1 : ℝ) / 2) * B * A ^ ((1 : ℝ) / 2)) ^ (q / 2)).trace) ∧
    (A.PosSemidef → B.PosSemidef → ∀ {q : ℝ}, 2 ≤ q →
      RCLike.re (A ^ q).trace + RCLike.re (B ^ q).trace +
          ((2 : ℝ) ^ q - 2) *
            RCLike.re ((A ^ ((1 : ℝ) / 2) * B * A ^ ((1 : ℝ) / 2)) ^ (q / 2)).trace ≤
        RCLike.re ((A + B) ^ q).trace) :=
  ⟨fun hA hB _ hq ↦ complementary_mccarthy_negative hA hB hq,
   fun hA hB _ hq ↦ complementary_mccarthy_positive hA hB hq⟩

/-- Scalar-order variant of `complementary_mccarthy_main` in `𝕜`. -/
theorem complementary_mccarthy_main_scalar (A B : Matrix n n 𝕜) :
    (A.PosDef → B.PosDef → ∀ {q : ℝ}, q < 0 →
      ((A + B) ^ q).trace ≤
        (A ^ q).trace + (B ^ q).trace +
          (((2 : ℝ) ^ q - 2 : ℝ) : 𝕜) *
            ((A ^ ((1 : ℝ) / 2) * B * A ^ ((1 : ℝ) / 2)) ^ (q / 2)).trace) ∧
    (A.PosSemidef → B.PosSemidef → ∀ {q : ℝ}, 2 ≤ q →
      (A ^ q).trace + (B ^ q).trace +
          (((2 : ℝ) ^ q - 2 : ℝ) : 𝕜) *
            ((A ^ ((1 : ℝ) / 2) * B * A ^ ((1 : ℝ) / 2)) ^ (q / 2)).trace ≤
        ((A + B) ^ q).trace) :=
  ⟨fun hA hB _ hq ↦ complementary_mccarthy_negative_scalar hA hB hq,
   fun hA hB _ hq ↦ complementary_mccarthy_positive_scalar hA hB hq⟩

/-- Non-degenerate intended-domain witness: there exist non-commuting `2 × 2` positive definite
matrices over any `RCLike` field `𝕜`, satisfying all hypotheses of the main inequalities. -/
theorem exists_noncommuting_posDef_fin_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) 𝕜, A.PosDef ∧ B.PosDef ∧ A * B ≠ B * A := by
  let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.diagonal ![1, 2]
  let C : Matrix (Fin 2) (Fin 2) 𝕜 := !![1, 1; 0, 1]
  let B : Matrix (Fin 2) (Fin 2) 𝕜 := Cᴴ * C
  have hA : A.PosDef := by
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num
  have hC_unit : IsUnit C := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp [C, Matrix.det_fin_two]
  have hB : B.PosDef := by
    have h1 : B = Cᴴ * 1 * C := by simp [B]
    rw [h1]
    exact Matrix.PosDef.one.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hC_unit)
  refine ⟨A, B, hA, hB, fun hcomm ↦ ?_⟩
  have h01 := congrFun (congrFun hcomm 0) 1
  simp [A, B, C, Matrix.mul_apply, Fin.sum_univ_two] at h01

end PositiveExponentAndMain

end Papers.arxiv_2608_20937
