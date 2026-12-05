module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Sababheh, Hamid Reza Moradi, "More
   inner product bounds with applications", arXiv:2601.01555, https://arxiv.org/abs/2601.01555.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Papers.arxiv_2601_01555.FinTwoOperators
public import TauCeti.Analysis.InnerProductSpace.Modulus
public import TauCeti.Analysis.Matrix.EuclideanLin

import PaperLib.Analysis.InnerProductSpace.CartesianNumerical.Basic
import PaperLib.Analysis.InnerProductSpace.KatoInequality

/-!
# Inner Product Bounds for Bounded Hilbert-Space Operators

Formalization of Section 2 of *More inner product bounds with applications* (`arXiv:2601.01555v1`)
by Mohammad Sababheh and Hamid Reza Moradi.

## Main declarations

* `Papers.arxiv_2601_01555.norm_inner_add_norm_inner_le_sqrt_numericalRadius`: upper bound on
  `‖⟪A x, y⟫_ℂ‖ + ‖⟪B y, x⟫_ℂ‖` via `ω(|A| + i|B†|) * ω(|A†| + i|B|) + ‖A‖ * ‖B‖ + ω(B ∘L A)`.
* `Papers.arxiv_2601_01555.numericalRadius_add_I_smul_le_sqrt_norm_sq`: Cartesian bound
  `ω(S + i T) ≤ √‖S ^ 2 + T ^ 2‖` for self-adjoint operators `S, T`.
* `Papers.arxiv_2601_01555.lemma21_bound_le_bhunia_bound` and
  `Papers.arxiv_2601_01555.bhunia_bound_le_add_norm`: refinement chain comparing the first
  inner product bound against Bhunia's inequality and `‖A‖ + ‖B‖`.
* `Papers.arxiv_2601_01555.norm_inner_add_norm_inner_le_sqrt_half_norm_sq`: second upper bound on
  `‖⟪A x, y⟫_ℂ‖ + ‖⟪B y, x⟫_ℂ‖` replacing `‖A‖ * ‖B‖` by `(1 / 2) * ‖|A| ^ 2 + |B†| ^ 2‖`.
* `Papers.arxiv_2601_01555.exists_finTwo_lemma22_strictly_better_than_lemma21` and
  `Papers.arxiv_2601_01555.exists_finTwo_lemma21_strictly_better_than_lemma22`: explicit `2 × 2`
  complex matrix examples demonstrating mutual incomparability of the two inner product bounds.

## Source correspondence

Cites `Inner_w_Mixed.tex` (`arXiv:2601.01555v1`, Section 2):
* `\label{2}`: `Papers.arxiv_2601_01555.norm_inner_add_norm_inner_le_sqrt_numericalRadius`.
* `\label{Eq_Fil}`: `Papers.arxiv_2601_01555.numericalRadius_add_I_smul_le_sqrt_norm_sq`.
* `\label{Rem_1_Bet1}`: `Papers.arxiv_2601_01555.lemma21_bound_le_bhunia_bound`,
  `Papers.arxiv_2601_01555.bhunia_bound_le_add_norm`.
* `\label{4}`: `Papers.arxiv_2601_01555.norm_inner_add_norm_inner_le_sqrt_half_norm_sq`.
* `\label{Rem_222}`: `Papers.arxiv_2601_01555.exists_finTwo_lemma22_strictly_better_than_lemma21`,
  `Papers.arxiv_2601_01555.exists_finTwo_lemma21_strictly_better_than_lemma22`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped InnerProduct InnerProductSpace ComplexConjugate ComplexOrder ComplexStarModule

namespace Papers.arxiv_2601_01555

section Helpers

private lemma norm_eq_one_of_sq_eq_one {E : Type*} [SeminormedAddCommGroup E] {x : E}
    (h : ‖x‖ ^ 2 = 1) : ‖x‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp (by simpa using h)

private lemma inner_self_eq_ofReal_re_of_isSelfAdjoint {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {S : H →L[ℂ] H}
    (hS : IsSelfAdjoint S) (x : H) :
    ⟪x, S x⟫_ℂ = (RCLike.re ⟪x, S x⟫_ℂ : ℂ) := by
  have him : (⟪x, S x⟫_ℂ).im = 0 := by
    have hadj : star ⟪x, S x⟫_ℂ = ⟪x, S x⟫_ℂ := by
      rw [RCLike.star_def, inner_conj_symm, hS.isSymmetric.apply_clm]
    exact Complex.conj_eq_iff_im.mp hadj
  apply Complex.ext <;> simp [him]

private lemma norm_inner_add_I_smul_self_sq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {S T : H →L[ℂ] H}
    (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T) (x : H) :
    ‖⟪x, (S + Complex.I • T) x⟫_ℂ‖ ^ 2 =
      RCLike.re ⟪x, S x⟫_ℂ ^ 2 + RCLike.re ⟪x, T x⟫_ℂ ^ 2 := by
  have hinner : ⟪x, (S + Complex.I • T) x⟫_ℂ =
      ⟨RCLike.re ⟪x, S x⟫_ℂ, RCLike.re ⟪x, T x⟫_ℂ⟩ := by
    rw [add_apply, smul_apply, inner_add_right, inner_smul_right]
    conv_lhs =>
      rw [inner_self_eq_ofReal_re_of_isSelfAdjoint hS x,
        inner_self_eq_ofReal_re_of_isSelfAdjoint hT x]
    apply Complex.ext <;> simp
  rw [hinner, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma real_mul_add_mul_sq_le {a₁ a₂ b₁ b₂ : ℝ} :
    (a₁ * b₁ + a₂ * b₂) ^ 2 ≤ (a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2) := by
  have h : 0 ≤ (a₁ * b₂ - a₂ * b₁) ^ 2 := sq_nonneg _
  linarith

private lemma inner_mixed_buzano_step {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (A : H₁ →L[ℂ] H₂) (B : H₂ →L[ℂ] H₁) (x : H₁) (y : H₂) :
    2 * (‖⟪A x, y⟫_ℂ‖ * ‖⟪B y, x⟫_ℂ‖) ≤
      (‖A‖ * ‖B‖ + (B ∘L A).numericalRadius) * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  have hbuz := InnerProductSpace.norm_inner_mul_inner_le (𝕜 := ℂ) (A x) ((B†) x) y
  have hprod_eq : ‖⟪A x, y⟫_ℂ * ⟪y, (B†) x⟫_ℂ‖ = ‖⟪A x, y⟫_ℂ‖ * ‖⟪B y, x⟫_ℂ‖ := by
    rw [norm_mul, ContinuousLinearMap.adjoint_inner_right, norm_inner_symm (B y) x]
  rw [hprod_eq] at hbuz
  have hinner_BA : ⟪A x, (B†) x⟫_ℂ = ⟪(B ∘L A) x, x⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.comp_apply]
  have hBA_le : ‖⟪A x, (B†) x⟫_ℂ‖ ≤ (B ∘L A).numericalRadius * ‖x‖ ^ 2 := by
    rw [hinner_BA, norm_inner_symm]
    exact (B ∘L A).norm_inner_apply_self_le_numericalRadius x
  have hnorm_prod : ‖A x‖ * ‖(B†) x‖ ≤ ‖A‖ * ‖B‖ * ‖x‖ ^ 2 := by
    have hAx : ‖A x‖ ≤ ‖A‖ * ‖x‖ := A.le_opNorm x
    have hBx : ‖(B†) x‖ ≤ ‖B‖ * ‖x‖ := by
      simpa only [LinearIsometryEquiv.norm_map] using (B†).le_opNorm x
    calc ‖A x‖ * ‖(B†) x‖ ≤ (‖A‖ * ‖x‖) * (‖B‖ * ‖x‖) :=
          mul_le_mul hAx hBx (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖A‖ * ‖B‖ * ‖x‖ ^ 2 := by ring
  nlinarith [sq_nonneg ‖y‖]

private lemma kato_half_inner_sq_le {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (T : H₁ →L[ℂ] H₂) (x : H₁) (y : H₂) :
    ‖⟪T x, y⟫_ℂ‖ ^ 2 ≤
      RCLike.re ⟪x, T.modulus x⟫_ℂ * RCLike.re ⟪y, (T†).modulus y⟫_ℂ := by
  have hkato := T.norm_inner_sq_le_re_inner_rpow_modulus_mul
    (t := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩ x y
  have htwo_half : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
  have htwo_sub : (2 : ℝ) * (1 - (1 / 2 : ℝ)) = 1 := by norm_num
  rw [htwo_half, htwo_sub, CFC.rpow_one T.modulus T.modulus_nonneg,
    CFC.rpow_one (T†).modulus (T†).modulus_nonneg] at hkato
  rw [T.isSelfAdjoint_modulus.isSymmetric.apply_clm x x,
    (T†).isSelfAdjoint_modulus.isSymmetric.apply_clm y y] at hkato
  exact hkato

end Helpers

section SectionTwo

/-- First mixed inner product bound: for bounded Hilbert-space operators `A : H₁ →L[ℂ] H₂` and
`B : H₂ →L[ℂ] H₁` and vectors `x : H₁`, `y : H₂`,
`‖⟪A x, y⟫_ℂ‖ + ‖⟪B y, x⟫_ℂ‖ ≤
  √((A.modulus + i • (B†).modulus).numericalRadius *
    ((A†).modulus + i • B.modulus).numericalRadius + ‖A‖ * ‖B‖ + (B ∘L A).numericalRadius) *
    ‖x‖ * ‖y‖`. -/
theorem norm_inner_add_norm_inner_le_sqrt_numericalRadius
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (A : H₁ →L[ℂ] H₂) (B : H₂ →L[ℂ] H₁) (x : H₁) (y : H₂) :
    ‖⟪A x, y⟫_ℂ‖ + ‖⟪B y, x⟫_ℂ‖ ≤
      √((A.modulus + Complex.I • (B†).modulus).numericalRadius *
        ((A†).modulus + Complex.I • B.modulus).numericalRadius +
        ‖A‖ * ‖B‖ + (B ∘L A).numericalRadius) * ‖x‖ * ‖y‖ := by
  set U₁ : H₁ →L[ℂ] H₁ := A.modulus + Complex.I • (B†).modulus
  set U₂ : H₂ →L[ℂ] H₂ := (A†).modulus + Complex.I • B.modulus
  set C : ℝ := U₁.numericalRadius * U₂.numericalRadius + ‖A‖ * ‖B‖ + (B ∘L A).numericalRadius
  have hC_nn : 0 ≤ C := by
    have h1 := U₁.numericalRadius_nonneg
    have h2 := U₂.numericalRadius_nonneg
    have h3 := (B ∘L A).numericalRadius_nonneg
    positivity
  have hrhs_nn : 0 ≤ √C * ‖x‖ * ‖y‖ := by positivity
  refine (sq_le_sq₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) hrhs_nn).mp ?_
  have hkA := kato_half_inner_sq_le A x y
  have hkB := kato_half_inner_sq_le B y x
  set a₁ : ℝ := RCLike.re ⟪x, A.modulus x⟫_ℂ
  set a₂ : ℝ := RCLike.re ⟪x, (B†).modulus x⟫_ℂ
  set b₁ : ℝ := RCLike.re ⟪y, (A†).modulus y⟫_ℂ
  set b₂ : ℝ := RCLike.re ⟪y, B.modulus y⟫_ℂ
  have hcs_sq : (a₁ * b₁ + a₂ * b₂) ^ 2 ≤
      (U₁.numericalRadius * ‖x‖ ^ 2) ^ 2 * (U₂.numericalRadius * ‖y‖ ^ 2) ^ 2 := by
    have h1 : a₁ ^ 2 + a₂ ^ 2 ≤ (U₁.numericalRadius * ‖x‖ ^ 2) ^ 2 := by
      rw [← norm_inner_add_I_smul_self_sq A.isSelfAdjoint_modulus (B†).isSelfAdjoint_modulus x]
      exact pow_le_pow_left₀ (norm_nonneg _) (U₁.norm_inner_apply_self_le_numericalRadius x) 2
    have h2 : b₁ ^ 2 + b₂ ^ 2 ≤ (U₂.numericalRadius * ‖y‖ ^ 2) ^ 2 := by
      rw [← norm_inner_add_I_smul_self_sq (A†).isSelfAdjoint_modulus B.isSelfAdjoint_modulus y]
      exact pow_le_pow_left₀ (norm_nonneg _) (U₂.norm_inner_apply_self_le_numericalRadius y) 2
    exact real_mul_add_mul_sq_le.trans
      (mul_le_mul h1 h2 (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
  have hcs : a₁ * b₁ + a₂ * b₂ ≤ U₁.numericalRadius * U₂.numericalRadius * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
    have hmul_nn : 0 ≤ (U₁.numericalRadius * ‖x‖ ^ 2) * (U₂.numericalRadius * ‖y‖ ^ 2) :=
      mul_nonneg (mul_nonneg U₁.numericalRadius_nonneg (sq_nonneg _))
        (mul_nonneg U₂.numericalRadius_nonneg (sq_nonneg _))
    have hsq_le : (a₁ * b₁ + a₂ * b₂) ^ 2 ≤
        ((U₁.numericalRadius * ‖x‖ ^ 2) * (U₂.numericalRadius * ‖y‖ ^ 2)) ^ 2 := by
      simpa only [mul_pow] using hcs_sq
    exact (abs_le_of_sq_le_sq' hsq_le hmul_nn).2.trans_eq (by ring)
  have hbuz := inner_mixed_buzano_step A B x y
  have hsq_expand : (‖⟪A x, y⟫_ℂ‖ + ‖⟪B y, x⟫_ℂ‖) ^ 2 =
      ‖⟪A x, y⟫_ℂ‖ ^ 2 + ‖⟪B y, x⟫_ℂ‖ ^ 2 + 2 * (‖⟪A x, y⟫_ℂ‖ * ‖⟪B y, x⟫_ℂ‖) := by ring
  have hrhs_expand : (√C * ‖x‖ * ‖y‖) ^ 2 = C * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hC_nn]
  rw [hsq_expand, hrhs_expand]
  dsimp only [C]
  linarith

/-- Cartesian numerical radius bound for self-adjoint operators: if `S, T : H →L[ℂ] H` are
self-adjoint, then `(S + Complex.I • T).numericalRadius ≤ √‖S ^ 2 + T ^ 2‖`. -/
theorem numericalRadius_add_I_smul_le_sqrt_norm_sq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S T : H →L[ℂ] H} (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T) :
    (S + Complex.I • T).numericalRadius ≤ √‖S ^ 2 + T ^ 2‖ := by
  set U : H →L[ℂ] H := S + Complex.I • T
  have hU_adj : U† = S - Complex.I • T := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_add, star_smul, Complex.star_def,
      Complex.conj_I, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      hS.adjoint_eq, hT.adjoint_eq, neg_smul, sub_eq_add_neg]
  have hre : (ℜ U : H →L[ℂ] H) = S := by
    rw [realPart_apply_coe, ContinuousLinearMap.star_eq_adjoint, hU_adj]
    ext x
    simp only [U, smul_apply, add_apply, sub_apply]
    have hsum : (S x + Complex.I • T x) + (S x - Complex.I • T x) = (2 : ℂ) • S x := by
      rw [two_smul ℂ (S x)]
      abel
    rw [hsum, ← Complex.coe_smul, smul_smul]
    have hcoeff : ((2⁻¹ : ℝ) : ℂ) * 2 = 1 := by push_cast; norm_num
    rw [hcoeff, one_smul]
  have him : (ℑ U : H →L[ℂ] H) = T := by
    rw [imaginaryPart_apply_coe, ContinuousLinearMap.star_eq_adjoint, hU_adj]
    ext x
    simp only [U, smul_apply, add_apply, sub_apply]
    have hdiff :
        (S x + Complex.I • T x) - (S x - Complex.I • T x) = (2 : ℂ) • (Complex.I • T x) := by
      rw [two_smul ℂ (Complex.I • T x)]
      abel
    rw [hdiff, ← Complex.coe_smul, smul_smul, smul_smul, smul_smul]
    have hcoeff : (-Complex.I : ℂ) * ((2⁻¹ : ℝ) : ℂ) * 2 * Complex.I = 1 := by
      push_cast
      ring_nf
      rw [Complex.I_sq]
      norm_num
    rw [hcoeff, one_smul]
  have hbound :=
    PaperLib.ContinuousLinearMap.numericalRadius_sq_le_norm_realPart_sq_add_imaginaryPart_sq U
  rw [hre, him] at hbound
  exact Real.le_sqrt_of_sq_le hbound

private lemma norm_modulus_sq_eq {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (T : H₁ →L[ℂ] H₂) : ‖T.modulus ^ 2‖ = ‖T‖ ^ 2 := by
  rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.modulus_comp_modulus]
  refine le_antisymm ?_ ?_
  · calc ‖T† ∘L T‖ ≤ ‖T†‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖T‖ * ‖T‖ := by rw [LinearIsometryEquiv.norm_map]
      _ = ‖T‖ ^ 2 := (sq _).symm
  · have hle : ‖T‖ ≤ √‖T† ∘L T‖ := by
      refine T.opNorm_le_bound (Real.sqrt_nonneg _) fun x ↦ ?_
      have hx : ‖T x‖ ^ 2 ≤ ‖T† ∘L T‖ * ‖x‖ ^ 2 := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.comp_apply]
        calc RCLike.re ⟪x, (T† ∘L T) x⟫_ℂ
            ≤ ‖⟪x, (T† ∘L T) x⟫_ℂ‖ := RCLike.re_le_norm _
          _ ≤ ‖x‖ * ‖(T† ∘L T) x‖ := norm_inner_le_norm _ _
          _ ≤ ‖x‖ * (‖T† ∘L T‖ * ‖x‖) :=
              mul_le_mul_of_nonneg_left ((T† ∘L T).le_opNorm x) (norm_nonneg x)
          _ = ‖T† ∘L T‖ * ‖x‖ ^ 2 := by ring
      have hrhs : (√‖T† ∘L T‖ * ‖x‖) ^ 2 = ‖T† ∘L T‖ * ‖x‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hx.trans_eq hrhs.symm)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    simpa only [Real.sq_sqrt (norm_nonneg _)] using hsq

/-- Comparison with Bhunia's inequality: the bound in
`norm_inner_add_norm_inner_le_sqrt_numericalRadius` is at most
`√((‖A‖ + ‖B‖) ^ 2 - (‖A‖ * ‖B‖ - (B ∘L A).numericalRadius))`. -/
theorem lemma21_bound_le_bhunia_bound
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (A : H₁ →L[ℂ] H₂) (B : H₂ →L[ℂ] H₁) :
    √((A.modulus + Complex.I • (B†).modulus).numericalRadius *
        ((A†).modulus + Complex.I • B.modulus).numericalRadius +
        ‖A‖ * ‖B‖ + (B ∘L A).numericalRadius) ≤
      √((‖A‖ + ‖B‖) ^ 2 - (‖A‖ * ‖B‖ - (B ∘L A).numericalRadius)) := by
  refine Real.sqrt_le_sqrt ?_
  have hw1 : (A.modulus + Complex.I • (B†).modulus).numericalRadius ≤
      √‖A.modulus ^ 2 + (B†).modulus ^ 2‖ :=
    numericalRadius_add_I_smul_le_sqrt_norm_sq A.isSelfAdjoint_modulus (B†).isSelfAdjoint_modulus
  have hw2 : ((A†).modulus + Complex.I • B.modulus).numericalRadius ≤
      √‖(A†).modulus ^ 2 + B.modulus ^ 2‖ :=
    numericalRadius_add_I_smul_le_sqrt_norm_sq (A†).isSelfAdjoint_modulus B.isSelfAdjoint_modulus
  have hn1 : ‖A.modulus ^ 2 + (B†).modulus ^ 2‖ ≤ ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
    calc ‖A.modulus ^ 2 + (B†).modulus ^ 2‖
        ≤ ‖A.modulus ^ 2‖ + ‖(B†).modulus ^ 2‖ := norm_add_le _ _
      _ = ‖A‖ ^ 2 + ‖B†‖ ^ 2 := by rw [norm_modulus_sq_eq A, norm_modulus_sq_eq (B†)]
      _ = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
  have hn2 : ‖(A†).modulus ^ 2 + B.modulus ^ 2‖ ≤ ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
    calc ‖(A†).modulus ^ 2 + B.modulus ^ 2‖
        ≤ ‖(A†).modulus ^ 2‖ + ‖B.modulus ^ 2‖ := norm_add_le _ _
      _ = ‖A†‖ ^ 2 + ‖B‖ ^ 2 := by rw [norm_modulus_sq_eq (A†), norm_modulus_sq_eq B]
      _ = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
  have hprod : (A.modulus + Complex.I • (B†).modulus).numericalRadius *
      ((A†).modulus + Complex.I • B.modulus).numericalRadius ≤ ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
    calc (A.modulus + Complex.I • (B†).modulus).numericalRadius *
          ((A†).modulus + Complex.I • B.modulus).numericalRadius
        ≤ √‖A.modulus ^ 2 + (B†).modulus ^ 2‖ * √‖(A†).modulus ^ 2 + B.modulus ^ 2‖ :=
          mul_le_mul hw1 hw2
            (((A†).modulus + Complex.I • B.modulus).numericalRadius_nonneg)
            (Real.sqrt_nonneg _)
      _ ≤ √(‖A‖ ^ 2 + ‖B‖ ^ 2) * √(‖A‖ ^ 2 + ‖B‖ ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt hn1) (Real.sqrt_le_sqrt hn2)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = ‖A‖ ^ 2 + ‖B‖ ^ 2 := Real.mul_self_sqrt (by positivity)
  linarith

/-- Upper bound on Bhunia's expression by `‖A‖ + ‖B‖`. -/
theorem bhunia_bound_le_add_norm
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (A : H₁ →L[ℂ] H₂) (B : H₂ →L[ℂ] H₁) :
    √((‖A‖ + ‖B‖) ^ 2 - (‖A‖ * ‖B‖ - (B ∘L A).numericalRadius)) ≤ ‖A‖ + ‖B‖ := by
  have hBA : (B ∘L A).numericalRadius ≤ ‖A‖ * ‖B‖ := by
    calc (B ∘L A).numericalRadius ≤ ‖B ∘L A‖ := (B ∘L A).numericalRadius_le_opNorm
      _ ≤ ‖B‖ * ‖A‖ := ContinuousLinearMap.opNorm_comp_le B A
      _ = ‖A‖ * ‖B‖ := mul_comm _ _
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by linarith⟩

/-- Second mixed inner product bound: for bounded Hilbert-space operators `A : H₁ →L[ℂ] H₂` and
`B : H₂ →L[ℂ] H₁` and vectors `x : H₁`, `y : H₂`,
`‖⟪A x, y⟫_ℂ‖ + ‖⟪B y, x⟫_ℂ‖ ≤
  √((A.modulus + i • (B†).modulus).numericalRadius *
    ((A†).modulus + i • B.modulus).numericalRadius +
    (1 / 2) * ‖A.modulus ^ 2 + (B†).modulus ^ 2‖ + (B ∘L A).numericalRadius) *
    ‖x‖ * ‖y‖`. -/
theorem norm_inner_add_norm_inner_le_sqrt_half_norm_sq
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (A : H₁ →L[ℂ] H₂) (B : H₂ →L[ℂ] H₁) (x : H₁) (y : H₂) :
    ‖⟪A x, y⟫_ℂ‖ + ‖⟪B y, x⟫_ℂ‖ ≤
      √((A.modulus + Complex.I • (B†).modulus).numericalRadius *
        ((A†).modulus + Complex.I • B.modulus).numericalRadius +
        (1 / 2 : ℝ) * ‖A.modulus ^ 2 + (B†).modulus ^ 2‖ +
        (B ∘L A).numericalRadius) * ‖x‖ * ‖y‖ := by
  set U₁ : H₁ →L[ℂ] H₁ := A.modulus + Complex.I • (B†).modulus
  set U₂ : H₂ →L[ℂ] H₂ := (A†).modulus + Complex.I • B.modulus
  set M : H₁ →L[ℂ] H₁ := A.modulus ^ 2 + (B†).modulus ^ 2
  set C : ℝ := U₁.numericalRadius * U₂.numericalRadius + (1 / 2 : ℝ) * ‖M‖ +
    (B ∘L A).numericalRadius
  have hC_nn : 0 ≤ C := by
    have h1 := U₁.numericalRadius_nonneg
    have h2 := U₂.numericalRadius_nonneg
    have h3 := (B ∘L A).numericalRadius_nonneg
    positivity
  have hrhs_nn : 0 ≤ √C * ‖x‖ * ‖y‖ := by positivity
  refine (sq_le_sq₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) hrhs_nn).mp ?_
  have hkA := kato_half_inner_sq_le A x y
  have hkB := kato_half_inner_sq_le B y x
  set a₁ : ℝ := RCLike.re ⟪x, A.modulus x⟫_ℂ
  set a₂ : ℝ := RCLike.re ⟪x, (B†).modulus x⟫_ℂ
  set b₁ : ℝ := RCLike.re ⟪y, (A†).modulus y⟫_ℂ
  set b₂ : ℝ := RCLike.re ⟪y, B.modulus y⟫_ℂ
  have hcs_sq : (a₁ * b₁ + a₂ * b₂) ^ 2 ≤
      (U₁.numericalRadius * ‖x‖ ^ 2) ^ 2 * (U₂.numericalRadius * ‖y‖ ^ 2) ^ 2 := by
    have h1 : a₁ ^ 2 + a₂ ^ 2 ≤ (U₁.numericalRadius * ‖x‖ ^ 2) ^ 2 := by
      rw [← norm_inner_add_I_smul_self_sq A.isSelfAdjoint_modulus (B†).isSelfAdjoint_modulus x]
      exact pow_le_pow_left₀ (norm_nonneg _) (U₁.norm_inner_apply_self_le_numericalRadius x) 2
    have h2 : b₁ ^ 2 + b₂ ^ 2 ≤ (U₂.numericalRadius * ‖y‖ ^ 2) ^ 2 := by
      rw [← norm_inner_add_I_smul_self_sq (A†).isSelfAdjoint_modulus B.isSelfAdjoint_modulus y]
      exact pow_le_pow_left₀ (norm_nonneg _) (U₂.norm_inner_apply_self_le_numericalRadius y) 2
    exact real_mul_add_mul_sq_le.trans
      (mul_le_mul h1 h2 (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
  have hcs : a₁ * b₁ + a₂ * b₂ ≤ U₁.numericalRadius * U₂.numericalRadius * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
    have hmul_nn : 0 ≤ (U₁.numericalRadius * ‖x‖ ^ 2) * (U₂.numericalRadius * ‖y‖ ^ 2) :=
      mul_nonneg (mul_nonneg U₁.numericalRadius_nonneg (sq_nonneg _))
        (mul_nonneg U₂.numericalRadius_nonneg (sq_nonneg _))
    have hsq_le : (a₁ * b₁ + a₂ * b₂) ^ 2 ≤
        ((U₁.numericalRadius * ‖x‖ ^ 2) * (U₂.numericalRadius * ‖y‖ ^ 2)) ^ 2 := by
      simpa only [mul_pow] using hcs_sq
    exact (abs_le_of_sq_le_sq' hsq_le hmul_nn).2.trans_eq (by ring)
  have hbuz := InnerProductSpace.norm_inner_mul_inner_le (𝕜 := ℂ) (A x) ((B†) x) y
  have hprod_eq : ‖⟪A x, y⟫_ℂ * ⟪y, (B†) x⟫_ℂ‖ = ‖⟪A x, y⟫_ℂ‖ * ‖⟪B y, x⟫_ℂ‖ := by
    rw [norm_mul, ContinuousLinearMap.adjoint_inner_right, norm_inner_symm (B y) x]
  rw [hprod_eq] at hbuz
  have hinner_BA : ‖⟪A x, (B†) x⟫_ℂ‖ ≤ (B ∘L A).numericalRadius * ‖x‖ ^ 2 := by
    rw [ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
    exact (B ∘L A).norm_inner_apply_self_le_numericalRadius x
  have hAx_sq : ‖A x‖ ^ 2 = RCLike.re ⟪x, (A.modulus ^ 2) x⟫_ℂ := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.modulus_comp_modulus,
      ← ContinuousLinearMap.mul_def, ← sq]
  have hBx_sq : ‖(B†) x‖ ^ 2 = RCLike.re ⟪x, ((B†).modulus ^ 2) x⟫_ℂ := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.modulus_comp_modulus,
      ← ContinuousLinearMap.mul_def, ← sq]
  have hamgm : ‖A x‖ * ‖(B†) x‖ ≤ (1 / 2 : ℝ) * (‖A x‖ ^ 2 + ‖(B†) x‖ ^ 2) := by
    have h : 0 ≤ (‖A x‖ - ‖(B†) x‖) ^ 2 := sq_nonneg _
    linarith
  have hM_sa : IsSelfAdjoint M :=
    (A.isSelfAdjoint_modulus.pow 2).add ((B†).isSelfAdjoint_modulus.pow 2)
  have hM_bound : ‖A x‖ ^ 2 + ‖(B†) x‖ ^ 2 ≤ ‖M‖ * ‖x‖ ^ 2 := by
    rw [hAx_sq, hBx_sq, ← map_add, ← inner_add_right, ← add_apply]
    calc RCLike.re ⟪x, M x⟫_ℂ ≤ |RCLike.re ⟪x, M x⟫_ℂ| := le_abs_self _
      _ ≤ ‖⟪x, M x⟫_ℂ‖ := RCLike.abs_re_le_norm ⟪x, M x⟫_ℂ
      _ ≤ M.numericalRadius * ‖x‖ ^ 2 := M.norm_inner_apply_self_le_numericalRadius x
      _ = ‖M‖ * ‖x‖ ^ 2 := by rw [hM_sa.numericalRadius_eq_opNorm]
  have hbuz2 : 2 * (‖⟪A x, y⟫_ℂ‖ * ‖⟪B y, x⟫_ℂ‖) ≤
      ((1 / 2 : ℝ) * ‖M‖ + (B ∘L A).numericalRadius) * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
    have h1 : ‖A x‖ * ‖(B†) x‖ ≤ (1 / 2 : ℝ) * ‖M‖ * ‖x‖ ^ 2 :=
      hamgm.trans (by nlinarith)
    nlinarith [sq_nonneg ‖y‖]
  have hsq_expand : (‖⟪A x, y⟫_ℂ‖ + ‖⟪B y, x⟫_ℂ‖) ^ 2 =
      ‖⟪A x, y⟫_ℂ‖ ^ 2 + ‖⟪B y, x⟫_ℂ‖ ^ 2 + 2 * (‖⟪A x, y⟫_ℂ‖ * ‖⟪B y, x⟫_ℂ‖) := by ring
  have hrhs_expand : (√C * ‖x‖ * ‖y‖) ^ 2 = C * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hC_nn]
  rw [hsq_expand, hrhs_expand]
  dsimp only [C]
  linarith

end SectionTwo

section RemarkTwoTwo

private def ex1A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinTwo 4 1 3 3)

private def ex1B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinTwo 4 1 (-3) (-1))

private def ex2A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinTwo 2 2 (-1) 2)

private def ex2B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinTwo 3 4 4 1)

private lemma ex1_half_norm_sq_lt_norm_mul :
    (1 / 2 : ℝ) * ‖ex1A.modulus ^ 2 + (ex1B†).modulus ^ 2‖ < ‖ex1A‖ * ‖ex1B‖ := by
  have hsum_eq : ex1A.modulus ^ 2 + (ex1B†).modulus ^ 2 =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinTwo ((42 : ℝ) : ℂ) 0 (star 0) ((20 : ℝ) : ℂ)) := by
    rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.modulus_comp_modulus,
      sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.modulus_comp_modulus,
      ContinuousLinearMap.adjoint_adjoint]
    simp only [ex1A, ex1B, Matrix.adjoint_toEuclideanCLM, ← ContinuousLinearMap.mul_def,
      ← map_mul, ← map_add]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofNat] <;> norm_num
  have hnorm_sum : ‖ex1A.modulus ^ 2 + (ex1B†).modulus ^ 2‖ = 42 := by
    rw [hsum_eq, opNorm_toEuclideanCLM_finTwo_of_nonneg 42 20 0
      (by norm_num) (by norm_num) (by norm_num)]
    have h484 : √((42 - 20 : ℝ) ^ 2 + 4 * ‖(0 : ℂ)‖ ^ 2) = 22 := by
      rw [norm_zero, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
      norm_num
    rw [h484]
    norm_num
  have hA_ge : 5 ≤ ‖ex1A‖ := by
    set e₀ : EuclideanSpace ℂ (Fin 2) := vecFinTwo 1 0
    have he₀ : ‖e₀‖ = 1 := norm_eq_one_of_sq_eq_one (by rw [norm_sq_vecFinTwo]; simp)
    have hAe₀_sq : ‖ex1A e₀‖ ^ 2 = 25 := by
      rw [ex1A, toEuclideanCLM_matFinTwo_apply, norm_sq_vecFinTwo]
      norm_num
    have hAe₀ : ‖ex1A e₀‖ = 5 :=
      (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by rw [hAe₀_sq]; norm_num)
    simpa [he₀, hAe₀] using ex1A.le_opNorm e₀
  have hB_ge : 5 ≤ ‖ex1B‖ := by
    set e₀ : EuclideanSpace ℂ (Fin 2) := vecFinTwo 1 0
    have he₀ : ‖e₀‖ = 1 := norm_eq_one_of_sq_eq_one (by rw [norm_sq_vecFinTwo]; simp)
    have hBe₀_sq : ‖ex1B e₀‖ ^ 2 = 25 := by
      rw [ex1B, toEuclideanCLM_matFinTwo_apply, norm_sq_vecFinTwo]
      norm_num
    have hBe₀ : ‖ex1B e₀‖ = 5 :=
      (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by rw [hBe₀_sq]; norm_num)
    simpa [he₀, hBe₀] using ex1B.le_opNorm e₀
  rw [hnorm_sum]
  nlinarith

private lemma ex2_norm_mul_lt_half_norm_sq :
    ‖ex2A‖ * ‖ex2B‖ < (1 / 2 : ℝ) * ‖ex2A.modulus ^ 2 + (ex2B†).modulus ^ 2‖ := by
  have hA_sq : ‖ex2A‖ ^ 2 = 9 := by
    rw [ex2A, opNorm_sq_toEuclideanCLM_finTwo]
    simp only [matFinTwo_apply, ↓reduceIte, one_ne_zero]
    have hnorm1 : ‖(star (2 : ℂ) * 2 + star (-1 : ℂ) * 2 : ℂ)‖ = 2 := by
      have h : (star (2 : ℂ) * 2 + star (-1 : ℂ) * 2 : ℂ) = 2 := by norm_num
      rw [h, Complex.norm_ofNat]
    have hsq25 : √(((‖(2 : ℂ)‖ ^ 2 + ‖(-1 : ℂ)‖ ^ 2) - (‖(2 : ℂ)‖ ^ 2 + ‖(2 : ℂ)‖ ^ 2)) ^ 2 +
        4 * ‖(star (2 : ℂ) * 2 + star (-1 : ℂ) * 2 : ℂ)‖ ^ 2) = 5 := by
      rw [hnorm1, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
      norm_num
    rw [hsq25]
    norm_num
  have hB_lt : ‖ex2B‖ ^ 2 < 38 := by
    rw [ex2B, opNorm_sq_toEuclideanCLM_finTwo]
    simp only [matFinTwo_apply, ↓reduceIte, one_ne_zero]
    have hnorm1 : ‖(star (3 : ℂ) * 4 + star (4 : ℂ) * 1 : ℂ)‖ = 16 := by
      have h : (star (3 : ℂ) * 4 + star (4 : ℂ) * 1 : ℂ) = 16 := by norm_num
      rw [h, Complex.norm_ofNat]
    have hsqrt_lt : √(((‖(3 : ℂ)‖ ^ 2 + ‖(4 : ℂ)‖ ^ 2) - (‖(4 : ℂ)‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2)) ^ 2 +
        4 * ‖(star (3 : ℂ) * 4 + star (4 : ℂ) * 1 : ℂ)‖ ^ 2) < 33 := by
      rw [hnorm1, Real.sqrt_lt' (by norm_num)]
      norm_num
    norm_num at hsqrt_lt ⊢
    linarith
  have hAB_lt : ‖ex2A‖ * ‖ex2B‖ < 19 := by
    have hsq : (‖ex2A‖ * ‖ex2B‖) ^ 2 < 19 ^ 2 := by
      rw [mul_pow, hA_sq]
      linarith
    exact (sq_lt_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)).mp hsq
  have hsum_eq : ex2A.modulus ^ 2 + (ex2B†).modulus ^ 2 =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinTwo ((30 : ℝ) : ℂ) 18 (star 18) ((25 : ℝ) : ℂ)) := by
    rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.modulus_comp_modulus,
      sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.modulus_comp_modulus,
      ContinuousLinearMap.adjoint_adjoint]
    simp only [ex2A, ex2B, Matrix.adjoint_toEuclideanCLM, ← ContinuousLinearMap.mul_def,
      ← map_mul, ← map_add]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofNat] <;> norm_num
  have hsum_ge : 45 ≤ ‖ex2A.modulus ^ 2 + (ex2B†).modulus ^ 2‖ := by
    rw [hsum_eq, opNorm_toEuclideanCLM_finTwo_of_nonneg 30 25 18
      (by norm_num) (by norm_num) (by norm_num)]
    have hsqrt_ge : (35 : ℝ) ≤ √((30 - 25) ^ 2 + 4 * ‖(18 : ℂ)‖ ^ 2) := by
      rw [Complex.norm_ofNat, Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    calc (45 : ℝ) = (30 + 25 + 35) / 2 := by norm_num
      _ ≤ ((30 + 25) + √((30 - 25) ^ 2 + 4 * ‖(18 : ℂ)‖ ^ 2)) / 2 := by gcongr
  linarith

/-- Concrete `2 × 2` complex matrix witness on `EuclideanSpace ℂ (Fin 2)` satisfying
`(1 / 2) * ‖|A| ^ 2 + |B†| ^ 2‖ < ‖A‖ * ‖B‖`. -/
theorem exists_finTwo_half_norm_sq_lt_norm_mul :
    ∃ (A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      (1 / 2 : ℝ) * ‖A.modulus ^ 2 + (B†).modulus ^ 2‖ < ‖A‖ * ‖B‖ :=
  ⟨ex1A, ex1B, ex1_half_norm_sq_lt_norm_mul⟩

/-- Concrete `2 × 2` complex matrix witness on `EuclideanSpace ℂ (Fin 2)` satisfying
`‖A‖ * ‖B‖ < (1 / 2) * ‖|A| ^ 2 + |B†| ^ 2‖`. -/
theorem exists_finTwo_norm_mul_lt_half_norm_sq :
    ∃ (A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      ‖A‖ * ‖B‖ < (1 / 2 : ℝ) * ‖A.modulus ^ 2 + (B†).modulus ^ 2‖ :=
  ⟨ex2A, ex2B, ex2_norm_mul_lt_half_norm_sq⟩

/-- First incomparability witness: there exist bounded operators `A, B` on
`EuclideanSpace ℂ (Fin 2)` and unit vectors `x, y` for which the second inner product bound is
strictly smaller than the first. -/
theorem exists_finTwo_lemma22_strictly_better_than_lemma21 :
    ∃ (A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (x y : EuclideanSpace ℂ (Fin 2)),
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      √((A.modulus + Complex.I • (B†).modulus).numericalRadius *
          ((A†).modulus + Complex.I • B.modulus).numericalRadius +
          (1 / 2 : ℝ) * ‖A.modulus ^ 2 + (B†).modulus ^ 2‖ +
          (B ∘L A).numericalRadius) * ‖x‖ * ‖y‖ <
        √((A.modulus + Complex.I • (B†).modulus).numericalRadius *
          ((A†).modulus + Complex.I • B.modulus).numericalRadius +
          ‖A‖ * ‖B‖ + (B ∘L A).numericalRadius) * ‖x‖ * ‖y‖ := by
  set x : EuclideanSpace ℂ (Fin 2) :=
    ((1 / √2 : ℝ) : ℂ) • vecFinTwo (-1) 1
  set y : EuclideanSpace ℂ (Fin 2) :=
    ((1 / √17 : ℝ) : ℂ) • vecFinTwo (-4) (-1)
  have hx : ‖x‖ = 1 := norm_eq_one_of_sq_eq_one (by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
      norm_sq_vecFinTwo, one_div_pow, Real.sq_sqrt (by norm_num)]
    norm_num)
  have hy : ‖y‖ = 1 := norm_eq_one_of_sq_eq_one (by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
      norm_sq_vecFinTwo, one_div_pow, Real.sq_sqrt (by norm_num)]
    norm_num)
  refine ⟨ex1A, ex1B, x, y, hx, hy, ?_⟩
  rw [hx, hy, mul_one, mul_one, mul_one, mul_one]
  refine Real.sqrt_lt_sqrt ?_ ?_
  · have h1 := (ex1A.modulus + Complex.I • (ex1B†).modulus).numericalRadius_nonneg
    have h2 := ((ex1A†).modulus + Complex.I • ex1B.modulus).numericalRadius_nonneg
    have h3 := (ex1B ∘L ex1A).numericalRadius_nonneg
    positivity
  · linarith [ex1_half_norm_sq_lt_norm_mul]

/-- Second incomparability witness: there exist bounded operators `A, B` on
`EuclideanSpace ℂ (Fin 2)` and unit vectors `x, y` for which the first inner product bound is
strictly smaller than the second. -/
theorem exists_finTwo_lemma21_strictly_better_than_lemma22 :
    ∃ (A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (x y : EuclideanSpace ℂ (Fin 2)),
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      √((A.modulus + Complex.I • (B†).modulus).numericalRadius *
          ((A†).modulus + Complex.I • B.modulus).numericalRadius +
          ‖A‖ * ‖B‖ + (B ∘L A).numericalRadius) * ‖x‖ * ‖y‖ <
        √((A.modulus + Complex.I • (B†).modulus).numericalRadius *
          ((A†).modulus + Complex.I • B.modulus).numericalRadius +
          (1 / 2 : ℝ) * ‖A.modulus ^ 2 + (B†).modulus ^ 2‖ +
          (B ∘L A).numericalRadius) * ‖x‖ * ‖y‖ := by
  set x : EuclideanSpace ℂ (Fin 2) :=
    ((1 / √10 : ℝ) : ℂ) • vecFinTwo (-3) (-1)
  set y : EuclideanSpace ℂ (Fin 2) :=
    ((1 / √13 : ℝ) : ℂ) • vecFinTwo 3 (-2)
  have hx : ‖x‖ = 1 := norm_eq_one_of_sq_eq_one (by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
      norm_sq_vecFinTwo, one_div_pow, Real.sq_sqrt (by norm_num)]
    norm_num)
  have hy : ‖y‖ = 1 := norm_eq_one_of_sq_eq_one (by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
      norm_sq_vecFinTwo, one_div_pow, Real.sq_sqrt (by norm_num)]
    norm_num)
  refine ⟨ex2A, ex2B, x, y, hx, hy, ?_⟩
  rw [hx, hy, mul_one, mul_one, mul_one, mul_one]
  refine Real.sqrt_lt_sqrt ?_ ?_
  · have h1 := (ex2A.modulus + Complex.I • (ex2B†).modulus).numericalRadius_nonneg
    have h2 := ((ex2A†).modulus + Complex.I • ex2B.modulus).numericalRadius_nonneg
    have h3 := (ex2B ∘L ex2A).numericalRadius_nonneg
    positivity
  · linarith [ex2_norm_mul_lt_half_norm_sq]

end RemarkTwoTwo

end Papers.arxiv_2601_01555
