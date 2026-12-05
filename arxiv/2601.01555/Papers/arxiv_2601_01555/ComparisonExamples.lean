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

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Papers.arxiv_2601_01555.BlockOperatorBounds
public import Papers.arxiv_2601_01555.FinTwoOperators
public import TauCeti.Analysis.InnerProductSpace.Modulus
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Concrete Two-by-Two Comparison and Sharpness Examples

Formalization of the concrete `2 × 2` matrix examples and sharpness calculations in Remarks 3.2,
3.4, 3.5, 3.6, and 3.7 of Section 3 of *More inner product bounds with applications*
(`arXiv:2601.01555v1`) by Mohammad Sababheh and Hamid Reza Moradi.

## Main declarations

* `Papers.arxiv_2601_01555.exists_finTwo_cor1_strictly_better_than_hirzallah`: `2 × 2` block
  witness where Corollary 3.1 strictly improves upon Hirzallah–Kittaneh–Shebrawi's bound
  (Remark 3.2).
* `Papers.arxiv_2601_01555.exists_finTwo_upperRow_strictly_better_than_shebrawi` and
  `Papers.arxiv_2601_01555.exists_finTwo_upperRow_eq`: `2 × 2` upper-row witness showing both
  strict improvement over Shebrawi's bound and exact equality in the upper-row inequality
  (Remark 3.4).
* `Papers.arxiv_2601_01555.exists_finTwo_cor1_strictly_better_than_shebrawi`: `2 × 2` block
  witness where Corollary 3.1 strictly improves upon Shebrawi's four-block bound (Remark 3.5).
* `Papers.arxiv_2601_01555.exists_finTwo_cor2_strictly_better_than_kittaneh` and
  `Papers.arxiv_2601_01555.exists_finTwo_kittaneh_strictly_better_than_cor2`: `2 × 2` operator
  witnesses demonstrating mutual incomparability between Corollary 3.2 and Kittaneh's bound
  (Remark 3.6).
* `Papers.arxiv_2601_01555.exists_finTwo_cor3_strictly_better_than_cor1` and
  `Papers.arxiv_2601_01555.exists_finTwo_cor1_strictly_better_than_cor3`: `2 × 2` block
  witnesses demonstrating mutual incomparability between Corollaries 3.1 and 3.3 (Remark 3.7).

## Source correspondence

Cites `Inner_w_Mixed.tex` (`arXiv:2601.01555v1`, Section 3):
* Remark 3.2 (comparing `\label{Cor_1}` and `\label{Eq_Hirz_op2}`):
  `Papers.arxiv_2601_01555.exists_finTwo_cor1_strictly_better_than_hirzallah`.
* Remark 3.4 (comparing `\label{Eq_Ned_Comp_Sh1}` and `\label{Eq_Ned_Comp_Sh2}` + sharpness):
  `Papers.arxiv_2601_01555.exists_finTwo_upperRow_strictly_better_than_shebrawi`,
  `Papers.arxiv_2601_01555.exists_finTwo_upperRow_eq`.
* Remark 3.5 (comparing `\label{Cor_1}` and `\label{Eq_Shebrawi_3}`):
  `Papers.arxiv_2601_01555.exists_finTwo_cor1_strictly_better_than_shebrawi`.
* Remark 3.6 (comparing `\label{7}` and `\label{Eq_Kitt_Stud}`):
  `Papers.arxiv_2601_01555.exists_finTwo_cor2_strictly_better_than_kittaneh`,
  `Papers.arxiv_2601_01555.exists_finTwo_kittaneh_strictly_better_than_cor2`.
* Remark 3.7 (comparing `\label{Cor_1}` and `\label{Cor_2}`):
  `Papers.arxiv_2601_01555.exists_finTwo_cor3_strictly_better_than_cor1`,
  `Papers.arxiv_2601_01555.exists_finTwo_cor1_strictly_better_than_cor3`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped InnerProduct InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2601_01555

section Helpers

private abbrev H2 : Type := EuclideanSpace ℂ (Fin 2)

private lemma norm_eq_one_of_sq_eq_one {E : Type*} [SeminormedAddCommGroup E] {x : E}
    (h : ‖x‖ ^ 2 = 1) : ‖x‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp (by simpa using h)

private def op2 (a b c d : ℂ) : H2 →L[ℂ] H2 :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinTwo a b c d)

private lemma op2_add (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    op2 a₁ b₁ c₁ d₁ + op2 a₂ b₂ c₂ d₂ = op2 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) := by
  rw [op2, op2, op2, ← map_add]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma op2_sub (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    op2 a₁ b₁ c₁ d₁ - op2 a₂ b₂ c₂ d₂ = op2 (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) := by
  rw [op2, op2, op2, ← map_sub]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma op2_smul (r a b c d : ℂ) :
    r • op2 a b c d = op2 (r * a) (r * b) (r * c) (r * d) := by
  rw [op2, op2, ← map_smul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma op2_adjoint (a b c d : ℂ) :
    (op2 a b c d)† = op2 (star a) (star c) (star b) (star d) := by
  rw [op2, op2, Matrix.adjoint_toEuclideanCLM]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma op2_comp (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    op2 a₁ b₁ c₁ d₁ ∘L op2 a₂ b₂ c₂ d₂ =
      op2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  rw [op2, op2, op2, ← ContinuousLinearMap.mul_def, ← map_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma op2_sq (a b c d : ℂ) :
    op2 a b c d ^ 2 =
      op2 (a * a + b * c) (a * b + b * d) (c * a + d * c) (c * b + d * d) := by
  rw [sq, ContinuousLinearMap.mul_def, op2_comp]

private lemma one_eq_op2 : (1 : H2 →L[ℂ] H2) = op2 1 0 0 1 := by
  ext u i
  have hu : u = vecFinTwo (u 0) (u 1) := by
    ext j
    fin_cases j <;> simp
  rw [one_apply_eq_self]
  conv_lhs => rw [hu]
  conv_rhs => rw [hu, op2, toEuclideanCLM_matFinTwo_apply]
  fin_cases i <;> simp

private lemma numericalRadius_op2_le_of_bounds (a b c d : ℂ) {t s r : ℝ}
    (ht : ‖a + d‖ / 2 ≤ t)
    (hs_nn : 0 ≤ s)
    (hs : let α : ℂ := (a - d) / 2
      let β : ℂ := (b + c) / 2
      let γ : ℂ := Complex.I * (b - c) / 2
      let nR : ℝ := α.re ^ 2 + β.re ^ 2 + γ.re ^ 2
      let nI : ℝ := α.im ^ 2 + β.im ^ 2 + γ.im ^ 2
      let dotRI : ℝ := α.re * α.im + β.re * β.im + γ.re * γ.im
      (nR - nI) ^ 2 + 4 * dotRI ^ 2 ≤ s ^ 2)
    (hr_nn : 0 ≤ r)
    (hr : let α : ℂ := (a - d) / 2
      let β : ℂ := (b + c) / 2
      let γ : ℂ := Complex.I * (b - c) / 2
      let nR : ℝ := α.re ^ 2 + β.re ^ 2 + γ.re ^ 2
      let nI : ℝ := α.im ^ 2 + β.im ^ 2 + γ.im ^ 2
      ((nR + nI) + s) / 2 ≤ r ^ 2) :
    (op2 a b c d).numericalRadius ≤ t + r := by
  refine (numericalRadius_toEuclideanCLM_finTwo_le a b c d).trans ?_
  rw [finTwoNumRadBound_def]
  dsimp only at hs hr ⊢
  have h1 : √((((a - d) / 2).re ^ 2 + ((b + c) / 2).re ^ 2 +
      (Complex.I * (b - c) / 2).re ^ 2 -
      (((a - d) / 2).im ^ 2 + ((b + c) / 2).im ^ 2 +
      (Complex.I * (b - c) / 2).im ^ 2)) ^ 2 +
      4 * (((a - d) / 2).re * ((a - d) / 2).im +
      ((b + c) / 2).re * ((b + c) / 2).im +
      (Complex.I * (b - c) / 2).re * (Complex.I * (b - c) / 2).im) ^ 2) ≤ s :=
    Real.sqrt_le_iff.mpr ⟨hs_nn, hs⟩
  have h2 : √(((((a - d) / 2).re ^ 2 + ((b + c) / 2).re ^ 2 +
      (Complex.I * (b - c) / 2).re ^ 2 +
      (((a - d) / 2).im ^ 2 + ((b + c) / 2).im ^ 2 +
      (Complex.I * (b - c) / 2).im ^ 2)) +
      √((((a - d) / 2).re ^ 2 + ((b + c) / 2).re ^ 2 +
      (Complex.I * (b - c) / 2).re ^ 2 -
      (((a - d) / 2).im ^ 2 + ((b + c) / 2).im ^ 2 +
      (Complex.I * (b - c) / 2).im ^ 2)) ^ 2 +
      4 * (((a - d) / 2).re * ((a - d) / 2).im +
      ((b + c) / 2).re * ((b + c) / 2).im +
      (Complex.I * (b - c) / 2).re * (Complex.I * (b - c) / 2).im) ^ 2)) / 2) ≤ r :=
    Real.sqrt_le_iff.mpr ⟨hr_nn, by linarith⟩
  linarith

private lemma opNorm_sq_op2_le (a b c d : ℂ) {s r : ℝ} (hs_nn : 0 ≤ s)
    (hs : ((‖a‖ ^ 2 + ‖c‖ ^ 2) - (‖b‖ ^ 2 + ‖d‖ ^ 2)) ^ 2 +
      4 * ‖star a * b + star c * d‖ ^ 2 ≤ s ^ 2)
    (hr : ((‖a‖ ^ 2 + ‖c‖ ^ 2 + (‖b‖ ^ 2 + ‖d‖ ^ 2)) + s) / 2 ≤ r) :
    ‖op2 a b c d‖ ^ 2 ≤ r := by
  rw [op2, opNorm_sq_toEuclideanCLM_finTwo]
  simp only [matFinTwo_apply, ↓reduceIte, one_ne_zero]
  have hrt : √(((‖a‖ ^ 2 + ‖c‖ ^ 2) - (‖b‖ ^ 2 + ‖d‖ ^ 2)) ^ 2 +
      4 * ‖star a * b + star c * d‖ ^ 2) ≤ s :=
    Real.sqrt_le_iff.mpr ⟨hs_nn, hs⟩
  linarith

private lemma opNorm_sq_op2_ge (a b c d : ℂ) {s r : ℝ}
    (hs : s ^ 2 ≤ ((‖a‖ ^ 2 + ‖c‖ ^ 2) - (‖b‖ ^ 2 + ‖d‖ ^ 2)) ^ 2 +
      4 * ‖star a * b + star c * d‖ ^ 2)
    (hr : r ≤ ((‖a‖ ^ 2 + ‖c‖ ^ 2 + (‖b‖ ^ 2 + ‖d‖ ^ 2)) + s) / 2) :
    r ≤ ‖op2 a b c d‖ ^ 2 := by
  rw [op2, opNorm_sq_toEuclideanCLM_finTwo]
  simp only [matFinTwo_apply, ↓reduceIte, one_ne_zero]
  have hrt : s ≤ √(((‖a‖ ^ 2 + ‖c‖ ^ 2) - (‖b‖ ^ 2 + ‖d‖ ^ 2)) ^ 2 +
      4 * ‖star a * b + star c * d‖ ^ 2) :=
    Real.le_sqrt_of_sq_le hs
  linarith

private lemma numericalRadius_op2_ge_of_sq_one (a b c d x y : ℂ) (hxy : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1) :
    ‖star x * (a * x + b * y) + star y * (c * x + d * y)‖ ≤ (op2 a b c d).numericalRadius := by
  have hv : ‖vecFinTwo x y‖ = 1 :=
    norm_eq_one_of_sq_eq_one ((norm_sq_vecFinTwo x y).trans hxy)
  have hinner := inner_vecFinTwo_matFinTwo a b c d x y
  change ⟪vecFinTwo x y, op2 a b c d (vecFinTwo x y)⟫_ℂ =
    star x * (a * x + b * y) + star y * (c * x + d * y) at hinner
  rw [← hinner]
  simpa only [hv, one_pow, mul_one] using
    (op2 a b c d).norm_inner_apply_self_le_numericalRadius (vecFinTwo x y)

private lemma opNorm_op2_ge_of_sq_one (a b c d x y : ℂ) (hxy : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1) :
    √(‖a * x + b * y‖ ^ 2 + ‖c * x + d * y‖ ^ 2) ≤ ‖op2 a b c d‖ := by
  have hv : ‖vecFinTwo x y‖ = 1 :=
    norm_eq_one_of_sq_eq_one ((norm_sq_vecFinTwo x y).trans hxy)
  have happ : op2 a b c d (vecFinTwo x y) = vecFinTwo (a * x + b * y) (c * x + d * y) :=
    toEuclideanCLM_matFinTwo_apply a b c d x y
  have hnorm : ‖op2 a b c d (vecFinTwo x y)‖ =
      √(‖a * x + b * y‖ ^ 2 + ‖c * x + d * y‖ ^ 2) := by
    rw [happ, ← Real.sqrt_sq (norm_nonneg _), norm_sq_vecFinTwo]
  rw [← hnorm]
  simpa only [hv, mul_one] using (op2 a b c d).le_opNorm (vecFinTwo x y)

private lemma norm_modulus_add_I_smul_modulus_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (B C : H →L[ℂ] H) :
    (B.modulus + Complex.I • (C†).modulus).numericalRadius ≤ ‖B‖ + ‖C‖ := by
  calc (B.modulus + Complex.I • (C†).modulus).numericalRadius
      ≤ ‖B.modulus + Complex.I • (C†).modulus‖ :=
        ContinuousLinearMap.numericalRadius_le_opNorm _
    _ ≤ ‖B.modulus‖ + ‖Complex.I • (C†).modulus‖ := norm_add_le _ _
    _ = ‖B‖ + ‖C‖ := by
        rw [B.norm_modulus, norm_smul, Complex.norm_I, one_mul, (C†).norm_modulus,
          LinearIsometryEquiv.norm_map]

end Helpers

section Remark32

/-- Concrete `2 × 2` block witness showing that the bound in `numericalRadius_blockOp_le_cor1`
can be strictly tighter than Hirzallah, Kittaneh, and Shebrawi's inequality
`max ω(A) ω(D) + (ω(B + C) + ω(B - C)) / 2`. -/
theorem exists_finTwo_cor1_strictly_better_than_hirzallah :
    ∃ (A B C D : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      (1 / 2 : ℝ) * (A.numericalRadius + D.numericalRadius) +
        (1 / 2 : ℝ) * √((A.numericalRadius - D.numericalRadius) ^ 2 +
          (B.modulus + Complex.I • (C†).modulus).numericalRadius *
          ((B†).modulus + Complex.I • C.modulus).numericalRadius +
          ‖B‖ * ‖C‖ + (C ∘L B).numericalRadius) <
      max A.numericalRadius D.numericalRadius +
        ((B + C).numericalRadius + (B - C).numericalRadius) / 2 := by
  let A : H2 →L[ℂ] H2 := op2 (-1) (-2) (-1) 2
  let B : H2 →L[ℂ] H2 := op2 2 1 0 (-2)
  let C : H2 →L[ℂ] H2 := op2 (-3) (-1) (-3) (-3)
  let D : H2 →L[ℂ] H2 := op2 (-2) 3 (-3) 0
  have hA_le : A.numericalRadius ≤ (27 : ℝ) / 10 := by
    refine (numericalRadius_op2_le_of_bounds (-1) (-2) (-1) 2 (t := 1 / 2) (s := 17 / 4)
      (r := 22 / 10) (by norm_num) (by norm_num) ?_ (by norm_num) ?_).trans_eq (by norm_num)
    · norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
    · norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  have hD_le : D.numericalRadius ≤ 4 := by
    refine (numericalRadius_op2_le_of_bounds (-2) 3 (-3) 0 (t := 1) (s := 8) (r := 3)
      (by norm_num) (by norm_num) ?_ (by norm_num) ?_).trans_eq (by norm_num)
    · norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
    · norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  have hB_le : ‖B‖ ≤ (26 : ℝ) / 10 := by
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    refine opNorm_sq_op2_le 2 1 0 (-2) (s := 45 / 10) (by norm_num) ?_ (by norm_num)
    have hq : ‖star (2 : ℂ) * 1 + star (0 : ℂ) * (-2)‖ = 2 := by
      have h : star (2 : ℂ) * 1 + star (0 : ℂ) * (-2) = 2 := by norm_num
      rw [h, Complex.norm_ofNat]
    rw [hq]
    norm_num
  have hC_le : ‖C‖ ≤ (52 : ℝ) / 10 := by
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    refine opNorm_sq_op2_le (-3) (-1) (-3) (-3) (s := 26) (by norm_num) ?_ (by norm_num)
    have hq : ‖star (-3 : ℂ) * (-1) + star (-3 : ℂ) * (-3)‖ = 12 := by
      have h : star (-3 : ℂ) * (-1) + star (-3 : ℂ) * (-3) = 12 := by norm_num
      rw [h, Complex.norm_ofNat]
    rw [hq]
    norm_num
  have hw1_le : (B.modulus + Complex.I • (C†).modulus).numericalRadius ≤ (78 : ℝ) / 10 :=
    (norm_modulus_add_I_smul_modulus_le B C).trans (by linarith)
  have hw2_le : ((B†).modulus + Complex.I • C.modulus).numericalRadius ≤ (78 : ℝ) / 10 := by
    have h := norm_modulus_add_I_smul_modulus_le (B†) (C†)
    rw [ContinuousLinearMap.adjoint_adjoint, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map] at h
    exact h.trans (by linarith)
  have hCB_le : (C ∘L B).numericalRadius ≤ (73 : ℝ) / 10 := by
    have hcomp : C ∘L B = op2 (-6) (-1) (-6) 3 := by
      dsimp only [C, B]
      rw [op2_comp]
      congr 1 <;> norm_num
    rw [hcomp]
    refine (numericalRadius_op2_le_of_bounds (-6) (-1) (-6) 3 (t := 3 / 2) (s := 105 / 4)
      (r := 58 / 10) (by norm_num) (by norm_num) ?_ (by norm_num) ?_).trans_eq (by norm_num)
    · norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
    · norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  have hdiff_sq : (A.numericalRadius - D.numericalRadius) ^ 2 ≤ 16 := by
    have hA_nn := A.numericalRadius_nonneg
    have hD_nn := D.numericalRadius_nonneg
    have habs : |A.numericalRadius - D.numericalRadius| ≤ 4 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc (A.numericalRadius - D.numericalRadius) ^ 2
        = |A.numericalRadius - D.numericalRadius| ^ 2 := (sq_abs _).symm
      _ ≤ 4 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = 16 := by norm_num
  have hcor1_lt : (1 / 2 : ℝ) * (A.numericalRadius + D.numericalRadius) +
      (1 / 2 : ℝ) * √((A.numericalRadius - D.numericalRadius) ^ 2 +
        (B.modulus + Complex.I • (C†).modulus).numericalRadius *
        ((B†).modulus + Complex.I • C.modulus).numericalRadius +
        ‖B‖ * ‖C‖ + (C ∘L B).numericalRadius) < (85 : ℝ) / 10 := by
    have h2 := ((B†).modulus + Complex.I • C.modulus).numericalRadius_nonneg
    have hprod1 : (B.modulus + Complex.I • (C†).modulus).numericalRadius *
        ((B†).modulus + Complex.I • C.modulus).numericalRadius ≤
        ((78 : ℝ) / 10) * ((78 : ℝ) / 10) :=
      mul_le_mul hw1_le hw2_le h2 (by norm_num)
    have hprod2 : ‖B‖ * ‖C‖ ≤ ((26 : ℝ) / 10) * ((52 : ℝ) / 10) :=
      mul_le_mul hB_le hC_le (norm_nonneg _) (by norm_num)
    have hrad : √((A.numericalRadius - D.numericalRadius) ^ 2 +
        (B.modulus + Complex.I • (C†).modulus).numericalRadius *
        ((B†).modulus + Complex.I • C.modulus).numericalRadius +
        ‖B‖ * ‖C‖ + (C ∘L B).numericalRadius) ≤ 10 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      linarith
    linarith
  have hD_ge : (318 : ℝ) / 100 ≤ D.numericalRadius := by
    set x : ℂ := ((3 / 4 : ℝ) : ℂ)
    set y : ℂ := Complex.I * ((√7 / 4 : ℝ) : ℂ)
    have hxy : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1 := by
      have hx : ‖x‖ ^ 2 = 9 / 16 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
        norm_num
      have hy : ‖y‖ ^ 2 = 7 / 16 := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), div_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      linarith
    have hlow := numericalRadius_op2_ge_of_sq_one (-2) 3 (-3) 0 x y hxy
    have hval : ‖star x * ((-2 : ℂ) * x + 3 * y) + star y * ((-3 : ℂ) * x + 0 * y)‖ ^ 2 =
        81 / 8 := by
      have hcalc : star x * ((-2 : ℂ) * x + 3 * y) + star y * ((-3 : ℂ) * x + 0 * y) =
          ⟨-9 / 8, 9 * √7 / 8⟩ := by
        apply Complex.ext
        · simp [x, y]
          ring
        · simp [x, y]
          ring
      rw [hcalc, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hsq7 : √7 * √7 = 7 := Real.mul_self_sqrt (by norm_num)
      calc (-9 / 8 : ℝ) * (-9 / 8) + 9 * √7 / 8 * (9 * √7 / 8)
          = 81 / 64 + 81 * (√7 * √7) / 64 := by ring
        _ = 81 / 8 := by rw [hsq7]; norm_num
    have hsq_le : ((318 : ℝ) / 100) ^ 2 ≤ D.numericalRadius ^ 2 := by
      have h1 : ((318 : ℝ) / 100) ^ 2 ≤ (81 : ℝ) / 8 := by norm_num
      have h2 := pow_le_pow_left₀ (norm_nonneg _) hlow 2
      rw [hval] at h2
      exact h1.trans h2
    exact (sq_le_sq₀ (by norm_num) D.numericalRadius_nonneg).mp hsq_le
  have hBC_add_ge : (11 : ℝ) / 2 ≤ (B + C).numericalRadius := by
    have hsum : B + C = op2 (-1) 0 (-3) (-5) := by
      dsimp only [B, C]
      rw [op2_add]
      congr 1 <;> norm_num
    rw [hsum]
    set x : ℂ := ((1 / √10 : ℝ) : ℂ)
    set y : ℂ := ((3 / √10 : ℝ) : ℂ)
    have hxy : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hlow := numericalRadius_op2_ge_of_sq_one (-1) 0 (-3) (-5) x y hxy
    have hval : star x * ((-1 : ℂ) * x + 0 * y) + star y * ((-3 : ℂ) * x + (-5 : ℂ) * y) =
        ((-11 / 2 : ℝ) : ℂ) := by
      have hcalc : star x * ((-1 : ℂ) * x + 0 * y) + star y * ((-3 : ℂ) * x + (-5 : ℂ) * y) =
          (((-55 : ℝ) / (√10 * √10) : ℝ) : ℂ) := by
        simp only [x, y, Complex.star_def, Complex.conj_ofReal]
        push_cast
        ring
      rw [hcalc, Real.mul_self_sqrt (by norm_num)]
      norm_num
    rw [hval, Complex.norm_real, Real.norm_of_nonpos (by norm_num)] at hlow
    linarith
  have hBC_sub_ge : (149 : ℝ) / 25 ≤ (B - C).numericalRadius := by
    have hdiff : B - C = op2 5 2 3 1 := by
      dsimp only [B, C]
      rw [op2_sub]
      congr 1 <;> norm_num
    rw [hdiff]
    have hxy : ‖(4 / 5 : ℂ)‖ ^ 2 + ‖(3 / 5 : ℂ)‖ ^ 2 = 1 := by norm_num
    have hlow := numericalRadius_op2_ge_of_sq_one 5 2 3 1 (4 / 5) (3 / 5) hxy
    have hval : ‖star (4 / 5 : ℂ) * (5 * (4 / 5) + 2 * (3 / 5)) +
        star (3 / 5 : ℂ) * (3 * (4 / 5) + 1 * (3 / 5))‖ = (149 : ℝ) / 25 := by
      have h : star (4 / 5 : ℂ) * (5 * (4 / 5) + 2 * (3 / 5)) +
          star (3 / 5 : ℂ) * (3 * (4 / 5) + 1 * (3 / 5)) = ((149 / 25 : ℝ) : ℂ) := by
        norm_num
      rw [h, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hhirz_ge : (891 : ℝ) / 100 ≤
      max A.numericalRadius D.numericalRadius +
        ((B + C).numericalRadius + (B - C).numericalRadius) / 2 := by
    have hmax : (318 : ℝ) / 100 ≤ max A.numericalRadius D.numericalRadius :=
      hD_ge.trans (le_max_right _ _)
    linarith
  exact ⟨A, B, C, D, by linarith⟩

end Remark32

section Remark34

/-- Concrete `2 × 2` upper-row witness showing that the bound in
`numericalRadius_blockOp_upperRow_le` can strictly improve upon Shebrawi's upper-row bound
`(1 / 2) * (‖A‖ + ‖A ∘L A† + B ∘L B†‖ ^ (1 / 2))`. -/
theorem exists_finTwo_upperRow_strictly_better_than_shebrawi :
    ∃ (A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      (1 / 2 : ℝ) * (A.numericalRadius + √(A.numericalRadius ^ 2 + ‖B‖ ^ 2)) <
        (1 / 2 : ℝ) * (‖A‖ + ‖A ∘L A† + B ∘L B†‖ ^ (1 / 2 : ℝ)) := by
  let A : H2 →L[ℂ] H2 := op2 3 2 (-1) (-3)
  let B : H2 →L[ℂ] H2 := op2 1 1 1 (-1)
  have hA_w : A.numericalRadius ≤ √37 / 2 := by
    refine (numericalRadius_op2_le_of_bounds 3 2 (-1) (-3) (t := 0) (s := 7) (r := √37 / 2)
      (by norm_num) (by norm_num) ?_ (by positivity) ?_).trans_eq (zero_add _)
    · norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
    · rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  have hB_sq : ‖B‖ ^ 2 ≤ 2 := by
    refine opNorm_sq_op2_le 1 1 1 (-1) (s := 0) (by norm_num) ?_ (by norm_num)
    have hq : ‖star (1 : ℂ) * 1 + star (1 : ℂ) * (-1)‖ = 0 := by
      have h : star (1 : ℂ) * 1 + star (1 : ℂ) * (-1) = 0 := by norm_num
      rw [h, norm_zero]
    rw [hq]
    norm_num
  have h_our : (1 / 2 : ℝ) * (A.numericalRadius + √(A.numericalRadius ^ 2 + ‖B‖ ^ 2)) <
      (33 : ℝ) / 10 := by
    have hw_sq : A.numericalRadius ^ 2 ≤ 37 / 4 := by
      calc A.numericalRadius ^ 2 ≤ (√37 / 2) ^ 2 :=
            pow_le_pow_left₀ A.numericalRadius_nonneg hA_w 2
        _ = 37 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have h37 : √37 < (61 : ℝ) / 10 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hsum_lt : A.numericalRadius ^ 2 + ‖B‖ ^ 2 < ((34 : ℝ) / 10) ^ 2 := by
      linarith
    have h45 : √(A.numericalRadius ^ 2 + ‖B‖ ^ 2) < (34 : ℝ) / 10 :=
      (Real.sqrt_lt' (by norm_num)).mpr hsum_lt
    linarith
  have hA_norm_ge : (9 : ℝ) / 2 ≤ ‖A‖ := by
    refine (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp ?_
    refine opNorm_sq_op2_ge 3 2 (-1) (-3) (s := 18) ?_ (by norm_num)
    have hq : ‖star (3 : ℂ) * 2 + star (-1 : ℂ) * (-3)‖ = 9 := by
      have h : star (3 : ℂ) * 2 + star (-1 : ℂ) * (-3) = 9 := by norm_num
      rw [h, Complex.norm_ofNat]
    rw [hq]
    norm_num
  have hgram_ge : (47 : ℝ) / 10 ≤ ‖A ∘L A† + B ∘L B†‖ ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (norm_nonneg _)]
    have hsum : A ∘L A† + B ∘L B† = op2 15 (-9) (-9) 12 := by
      dsimp only [A, B]
      rw [op2_adjoint, op2_adjoint, op2_comp, op2_comp, op2_add]
      congr 1 <;> norm_num
    rw [hsum]
    have hsq : ((47 : ℝ) / 10) ^ 4 ≤ ‖op2 15 (-9) (-9) 12‖ ^ 2 := by
      refine opNorm_sq_op2_ge 15 (-9) (-9) 12 (s := 486) ?_ (by norm_num)
      have hq : ‖star (15 : ℂ) * (-9) + star (-9 : ℂ) * 12‖ = 243 := by
        have h : star (15 : ℂ) * (-9) + star (-9 : ℂ) * 12 = -243 := by norm_num
        rw [h, norm_neg, Complex.norm_ofNat]
      rw [hq]
      norm_num
    have hpow : (((47 : ℝ) / 10) ^ 2) ^ 2 ≤ ‖op2 15 (-9) (-9) 12‖ ^ 2 := by
      linarith
    exact (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp hpow
  exact ⟨A, B, by linarith⟩

/-- Sharpness witness with `A ≠ 0` and `B ≠ 0` achieving exact equality
`(blockOp A B 0 0).numericalRadius = (1 / 2) * (ω(A) + √(ω(A) ^ 2 + ‖B‖ ^ 2))`. -/
theorem exists_finTwo_upperRow_eq :
    ∃ (A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      A ≠ 0 ∧ B ≠ 0 ∧
      (ContinuousLinearMap.blockOp A B
        (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))).numericalRadius =
        (1 / 2 : ℝ) * (A.numericalRadius + √(A.numericalRadius ^ 2 + ‖B‖ ^ 2)) := by
  let A : H2 →L[ℂ] H2 := op2 3 2 (-1) (-3)
  let B : H2 →L[ℂ] H2 := op2 1 1 1 (-1)
  have hA_ne : A ≠ 0 := by
    intro h
    have hv := DFunLike.congr_fun h (vecFinTwo 1 0)
    dsimp only [A] at hv
    rw [op2, toEuclideanCLM_matFinTwo_apply, zero_apply] at hv
    have h0 := congrArg (fun w : H2 ↦ w 0) hv
    simp at h0
  have hB_ne : B ≠ 0 := by
    intro h
    have hv := DFunLike.congr_fun h (vecFinTwo 1 0)
    dsimp only [B] at hv
    rw [op2, toEuclideanCLM_matFinTwo_apply, zero_apply] at hv
    have h0 := congrArg (fun w : H2 ↦ w 0) hv
    simp at h0
  obtain ⟨s37, hs37_pos, hs37_sq⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = 37 :=
    ⟨√37, Real.sqrt_pos.mpr (by norm_num), Real.sq_sqrt (by norm_num)⟩
  obtain ⟨s45, hs45_pos, hs45_sq⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = 45 :=
    ⟨√45, Real.sqrt_pos.mpr (by norm_num), Real.sq_sqrt (by norm_num)⟩
  obtain ⟨s2, hs2_pos, hs2_sq⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = 2 :=
    ⟨√2, Real.sqrt_pos.mpr (by norm_num), Real.sq_sqrt (by norm_num)⟩
  have h6_lt_s37 : 6 < s37 := by
    refine (sq_lt_sq₀ (by norm_num) hs37_pos.le).mp ?_
    rw [hs37_sq]
    norm_num
  have hs37_lt_s45 : s37 < s45 := by
    refine (sq_lt_sq₀ hs37_pos.le hs45_pos.le).mp ?_
    rw [hs37_sq, hs45_sq]
    norm_num
  obtain ⟨u₀, hu₀_nn, hu₀_sq⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ^ 2 = (s37 + 6) / (2 * s37) :=
    ⟨√((s37 + 6) / (2 * s37)), Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  obtain ⟨u₁, hu₁_nn, hu₁_sq⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ^ 2 = (s37 - 6) / (2 * s37) :=
    ⟨√((s37 - 6) / (2 * s37)), Real.sqrt_nonneg _,
      Real.sq_sqrt (div_nonneg (sub_nonneg.mpr h6_lt_s37.le) (by positivity))⟩
  have hu_sum : u₀ ^ 2 + u₁ ^ 2 = 1 := by
    rw [hu₀_sq, hu₁_sq]
    field_simp
    ring
  have hu_prod : u₀ * u₁ = 1 / (2 * s37) := by
    refine (sq_eq_sq₀ (mul_nonneg hu₀_nn hu₁_nn) (by positivity)).mp ?_
    have h1 : (u₀ * u₁) ^ 2 = (s37 ^ 2 - 36) / (4 * s37 ^ 2) := by
      calc (u₀ * u₁) ^ 2 = u₀ ^ 2 * u₁ ^ 2 := by ring
        _ = ((s37 + 6) / (2 * s37)) * ((s37 - 6) / (2 * s37)) := by rw [hu₀_sq, hu₁_sq]
        _ = (s37 ^ 2 - 36) / (4 * s37 ^ 2) := by ring
    have h2 : (1 / (2 * s37)) ^ 2 = 1 / (4 * s37 ^ 2) := by ring
    rw [h1, h2, hs37_sq]
    norm_num
  let u : H2 := vecFinTwo (u₀ : ℂ) (u₁ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    refine norm_eq_one_of_sq_eq_one ?_
    rw [norm_sq_vecFinTwo, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hu₀_nn, Real.norm_of_nonneg hu₁_nn]
    exact hu_sum
  have huAu : ⟪u, A u⟫_ℂ = ((s37 / 2 : ℝ) : ℂ) := by
    dsimp only [u, A]
    rw [op2, inner_vecFinTwo_matFinTwo]
    simp only [Complex.star_def, Complex.conj_ofReal]
    have hid : (u₀ : ℂ) * (3 * (u₀ : ℂ) + 2 * (u₁ : ℂ)) +
        (u₁ : ℂ) * (-1 * (u₀ : ℂ) + -3 * (u₁ : ℂ)) =
        ((3 * (u₀ ^ 2 - u₁ ^ 2) + u₀ * u₁ : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hid]
    congr 1
    calc 3 * (u₀ ^ 2 - u₁ ^ 2) + u₀ * u₁
        = 3 * ((s37 + 6) / (2 * s37) - (s37 - 6) / (2 * s37)) + 1 / (2 * s37) := by
          rw [hu₀_sq, hu₁_sq, hu_prod]
      _ = 37 / (2 * s37) := by ring
      _ = s37 ^ 2 / (2 * s37) := by rw [hs37_sq]
      _ = s37 / 2 := by field_simp
  have hA_w_ge : s37 / 2 ≤ A.numericalRadius := by
    have hlow := A.norm_inner_apply_self_le_numericalRadius u
    rw [huAu, hu_norm, one_pow, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at hlow
    exact hlow
  have hA_w_le : A.numericalRadius ≤ s37 / 2 := by
    refine (numericalRadius_op2_le_of_bounds 3 2 (-1) (-3) (t := 0) (s := 7) (r := s37 / 2)
      (by norm_num) (by norm_num) ?_ (by positivity) ?_).trans_eq (zero_add _)
    · norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
    · rw [div_pow, hs37_sq]
      norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  have hA_w : A.numericalRadius = s37 / 2 := le_antisymm hA_w_le hA_w_ge
  have hB_sq : ‖B‖ ^ 2 = 2 := by
    have hle : ‖B‖ ^ 2 ≤ 2 := by
      refine opNorm_sq_op2_le 1 1 1 (-1) (s := 0) (by norm_num) ?_ (by norm_num)
      have hq : ‖star (1 : ℂ) * 1 + star (1 : ℂ) * (-1)‖ = 0 := by
        have h : star (1 : ℂ) * 1 + star (1 : ℂ) * (-1) = 0 := by norm_num
        rw [h, norm_zero]
      rw [hq]
      norm_num
    have hge : 2 ≤ ‖B‖ ^ 2 := by
      refine opNorm_sq_op2_ge 1 1 1 (-1) (s := 0) (by norm_num) (by norm_num)
    exact le_antisymm hle hge
  have hrhs_eq : (1 / 2 : ℝ) * (A.numericalRadius + √(A.numericalRadius ^ 2 + ‖B‖ ^ 2)) =
      (s37 + s45) / 4 := by
    rw [hA_w, hB_sq]
    have h45 : √((s37 / 2) ^ 2 + 2) = s45 / 2 := by
      rw [div_pow, hs37_sq]
      have hid : (37 : ℝ) / 2 ^ 2 + 2 = (s45 / 2) ^ 2 := by
        rw [div_pow, hs45_sq]
        norm_num
      rw [hid, Real.sqrt_sq (by positivity)]
    rw [h45]
    ring
  let M : WithLp 2 (H2 × H2) →L[ℂ] WithLp 2 (H2 × H2) :=
    ContinuousLinearMap.blockOp A B (0 : H2 →L[ℂ] H2) (0 : H2 →L[ℂ] H2)
  have hle : M.numericalRadius ≤ (s37 + s45) / 4 :=
    (numericalRadius_blockOp_upperRow_le A B).trans_eq hrhs_eq
  have hBu_sq : ‖(B†) u‖ ^ 2 = 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.comp_apply]
    have hBB : B ∘L B† = op2 2 0 0 2 := by
      dsimp only [B]
      rw [op2_adjoint, op2_comp]
      congr 1 <;> norm_num
    dsimp only [u]
    rw [hBB, inner_re_symm, op2, inner_vecFinTwo_matFinTwo]
    simp only [Complex.star_def, Complex.conj_ofReal]
    have hid : ((u₀ : ℂ) * (2 * (u₀ : ℂ) + 0 * (u₁ : ℂ)) +
        (u₁ : ℂ) * (0 * (u₀ : ℂ) + 2 * (u₁ : ℂ))).re = 2 * (u₀ ^ 2 + u₁ ^ 2) := by
      norm_num [Complex.add_re, Complex.mul_re]
      ring
    change ((u₀ : ℂ) * (2 * (u₀ : ℂ) + 0 * (u₁ : ℂ)) +
        (u₁ : ℂ) * (0 * (u₀ : ℂ) + 2 * (u₁ : ℂ))).re = 2
    rw [hid, hu_sum, mul_one]
  let v : H2 := ((1 / s2 : ℝ) : ℂ) • ((B†) u)
  have hv_norm : ‖v‖ = 1 := by
    refine norm_eq_one_of_sq_eq_one ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, hBu_sq,
      one_div_pow, hs2_sq]
    norm_num
  have huBv : ⟪u, B v⟫_ℂ = (s2 : ℂ) := by
    dsimp only [v]
    rw [map_smul, inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left]
    have hinner : ⟪(B†) u, (B†) u⟫_ℂ = (2 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      calc (↑‖(B†) u‖ : ℂ) ^ 2 = ((‖(B†) u‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        _ = ((2 : ℝ) : ℂ) := by rw [hBu_sq]
        _ = (2 : ℂ) := by norm_num
    rw [hinner]
    have hreal : (1 / s2) * 2 = s2 := by
      field_simp
      exact hs2_sq.symm
    exact_mod_cast hreal
  obtain ⟨c₁, hc₁_nn, hc₁_sq⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ^ 2 = (s45 + s37) / (2 * s45) :=
    ⟨√((s45 + s37) / (2 * s45)), Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  obtain ⟨c₂, hc₂_nn, hc₂_sq⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ^ 2 = (s45 - s37) / (2 * s45) :=
    ⟨√((s45 - s37) / (2 * s45)), Real.sqrt_nonneg _,
      Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hs37_lt_s45.le) (by positivity))⟩
  have hc_sum : c₁ ^ 2 + c₂ ^ 2 = 1 := by
    rw [hc₁_sq, hc₂_sq]
    field_simp
    ring
  have hc_prod : c₁ * c₂ = s2 / s45 := by
    refine (sq_eq_sq₀ (mul_nonneg hc₁_nn hc₂_nn) (by positivity)).mp ?_
    have h1 : (c₁ * c₂) ^ 2 = (s45 ^ 2 - s37 ^ 2) / (4 * s45 ^ 2) := by
      calc (c₁ * c₂) ^ 2 = c₁ ^ 2 * c₂ ^ 2 := by ring
        _ = ((s45 + s37) / (2 * s45)) * ((s45 - s37) / (2 * s45)) := by rw [hc₁_sq, hc₂_sq]
        _ = (s45 ^ 2 - s37 ^ 2) / (4 * s45 ^ 2) := by ring
    have h2 : (s2 / s45) ^ 2 = s2 ^ 2 / s45 ^ 2 := by ring
    rw [h1, h2, hs45_sq, hs37_sq, hs2_sq]
    norm_num
  let z : WithLp 2 (H2 × H2) := WithLp.toLp 2 ((c₁ : ℂ) • u, (c₂ : ℂ) • v)
  have hz_norm : ‖z‖ = 1 := by
    refine norm_eq_one_of_sq_eq_one ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, norm_smul,
      hu_norm, hv_norm, mul_one, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hc₁_nn, Real.norm_of_nonneg hc₂_nn]
    exact hc_sum
  have hzMz : ⟪z, M z⟫_ℂ = (((s37 + s45) / 4 : ℝ) : ℂ) := by
    dsimp only [z, M]
    rw [ContinuousLinearMap.inner_blockOp_apply]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, zero_apply, inner_zero_right, add_zero]
    rw [map_smul, map_smul, inner_smul_left, inner_smul_right, inner_smul_left,
      inner_smul_right, huAu, huBv]
    simp only [Complex.conj_ofReal]
    have hid : (c₁ : ℂ) * ((c₁ : ℂ) * ((s37 / 2 : ℝ) : ℂ)) +
        (c₁ : ℂ) * ((c₂ : ℂ) * (s2 : ℂ)) =
        ((c₁ ^ 2 * (s37 / 2) + (c₁ * c₂) * s2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hid]
    congr 1
    calc c₁ ^ 2 * (s37 / 2) + (c₁ * c₂) * s2
        = ((s45 + s37) / (2 * s45)) * (s37 / 2) + (s2 / s45) * s2 := by
          rw [hc₁_sq, hc_prod]
      _ = (s45 * s37 + (s37 ^ 2 + 4 * s2 ^ 2)) / (4 * s45) := by ring
      _ = (s45 * s37 + 45) / (4 * s45) := by rw [hs37_sq, hs2_sq]; norm_num
      _ = (s45 * s37 + s45 ^ 2) / (4 * s45) := by rw [hs45_sq]
      _ = (s37 + s45) / 4 := by field_simp
  have hge : (s37 + s45) / 4 ≤ M.numericalRadius := by
    have hlow := M.norm_inner_apply_self_le_numericalRadius z
    rw [hzMz, hz_norm, one_pow, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at hlow
    exact hlow
  exact ⟨A, B, hA_ne, hB_ne, (le_antisymm hle hge).trans hrhs_eq.symm⟩

end Remark34

section Remark35

/-- Concrete `2 × 2` block witness showing that `numericalRadius_blockOp_le_cor1` can yield a
strictly tighter upper bound than Shebrawi's four-block inequality. -/
theorem exists_finTwo_cor1_strictly_better_than_shebrawi :
    ∃ (A B C D : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      (1 / 2 : ℝ) * (A.numericalRadius + D.numericalRadius) +
        (1 / 2 : ℝ) * √((A.numericalRadius - D.numericalRadius) ^ 2 +
          (B.modulus + Complex.I • (C†).modulus).numericalRadius *
          ((B†).modulus + Complex.I • C.modulus).numericalRadius +
          ‖B‖ * ‖C‖ + (C ∘L B).numericalRadius) <
      (1 / 2 : ℝ) * A.numericalRadius + (1 / 2 : ℝ) * D.numericalRadius +
        (1 / 4 : ℝ) * ‖(1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
          A ∘L A† + B ∘L B†‖ +
        (1 / 4 : ℝ) * ‖(1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
          C ∘L C† + D ∘L D†‖ := by
  let A : H2 →L[ℂ] H2 := op2 2 1 (-1) (-3)
  let B : H2 →L[ℂ] H2 := op2 (-2) 0 (-3) 3
  let C : H2 →L[ℂ] H2 := op2 2 1 (-3) (-3)
  let D : H2 →L[ℂ] H2 := op2 2 (-3) 3 (-2)
  have hA_le : A.numericalRadius ≤ 3 := by
    refine (numericalRadius_op2_le_of_bounds 2 1 (-1) (-3) (t := 1 / 2) (s := 21 / 4) (r := 5 / 2)
      (by norm_num) (by norm_num) ?_ (by norm_num) ?_).trans_eq (by norm_num)
    · norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
    · norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  have hD_le : D.numericalRadius ≤ 3 := by
    refine (numericalRadius_op2_le_of_bounds 2 (-3) 3 (-2) (t := 0) (s := 5) (r := 3)
      (by norm_num) (by norm_num) ?_ (by norm_num) ?_).trans_eq (zero_add 3)
    · norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
    · norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  have hB_le : ‖B‖ ≤ (45 : ℝ) / 10 := by
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    refine opNorm_sq_op2_le (-2) 0 (-3) 3 (s := 37 / 2) (by norm_num) ?_ (by norm_num)
    have hq : ‖star (-2 : ℂ) * 0 + star (-3 : ℂ) * 3‖ = 9 := by
      have h : star (-2 : ℂ) * 0 + star (-3 : ℂ) * 3 = -9 := by norm_num
      rw [h, norm_neg, Complex.norm_ofNat]
    rw [hq]
    norm_num
  have hC_le : ‖C‖ ≤ (48 : ℝ) / 10 := by
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    refine opNorm_sq_op2_le 2 1 (-3) (-3) (s := 23) (by norm_num) ?_ (by norm_num)
    have hq : ‖star (2 : ℂ) * 1 + star (-3 : ℂ) * (-3)‖ = 11 := by
      have h : star (2 : ℂ) * 1 + star (-3 : ℂ) * (-3) = 11 := by norm_num
      rw [h, Complex.norm_ofNat]
    rw [hq]
    norm_num
  have hw1_le : (B.modulus + Complex.I • (C†).modulus).numericalRadius ≤ (93 : ℝ) / 10 :=
    (norm_modulus_add_I_smul_modulus_le B C).trans (by linarith)
  have hw2_le : ((B†).modulus + Complex.I • C.modulus).numericalRadius ≤ (93 : ℝ) / 10 := by
    have h := norm_modulus_add_I_smul_modulus_le (B†) (C†)
    rw [ContinuousLinearMap.adjoint_adjoint, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map] at h
    exact h.trans (by linarith)
  have hCB_le : (C ∘L B).numericalRadius ≤ ‖B‖ * ‖C‖ := by
    calc (C ∘L B).numericalRadius ≤ ‖C ∘L B‖ := (C ∘L B).numericalRadius_le_opNorm
      _ ≤ ‖C‖ * ‖B‖ := ContinuousLinearMap.opNorm_comp_le C B
      _ = ‖B‖ * ‖C‖ := mul_comm _ _
  have hdiff_sq : (A.numericalRadius - D.numericalRadius) ^ 2 ≤ 9 := by
    have hA_nn := A.numericalRadius_nonneg
    have hD_nn := D.numericalRadius_nonneg
    have habs : |A.numericalRadius - D.numericalRadius| ≤ 3 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc (A.numericalRadius - D.numericalRadius) ^ 2
        = |A.numericalRadius - D.numericalRadius| ^ 2 := (sq_abs _).symm
      _ ≤ 3 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = 9 := by norm_num
  have hcor1_le : (1 / 2 : ℝ) * (A.numericalRadius + D.numericalRadius) +
      (1 / 2 : ℝ) * √((A.numericalRadius - D.numericalRadius) ^ 2 +
        (B.modulus + Complex.I • (C†).modulus).numericalRadius *
        ((B†).modulus + Complex.I • C.modulus).numericalRadius +
        ‖B‖ * ‖C‖ + (C ∘L B).numericalRadius) ≤ 9 := by
    have h2 := ((B†).modulus + Complex.I • C.modulus).numericalRadius_nonneg
    have hprod1 : (B.modulus + Complex.I • (C†).modulus).numericalRadius *
        ((B†).modulus + Complex.I • C.modulus).numericalRadius ≤
        ((93 : ℝ) / 10) * ((93 : ℝ) / 10) :=
      mul_le_mul hw1_le hw2_le h2 (by norm_num)
    have hprod2 : ‖B‖ * ‖C‖ ≤ ((45 : ℝ) / 10) * ((48 : ℝ) / 10) :=
      mul_le_mul hB_le hC_le (norm_nonneg _) (by norm_num)
    have hrad : √((A.numericalRadius - D.numericalRadius) ^ 2 +
        (B.modulus + Complex.I • (C†).modulus).numericalRadius *
        ((B†).modulus + Complex.I • C.modulus).numericalRadius +
        ‖B‖ * ‖C‖ + (C ∘L B).numericalRadius) ≤ 12 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      linarith
    linarith
  have h1AB_ge : 29 ≤ ‖(1 : H2 →L[ℂ] H2) + A ∘L A† + B ∘L B†‖ := by
    have hsum : (1 : H2 →L[ℂ] H2) + A ∘L A† + B ∘L B† = op2 10 1 1 29 := by
      rw [one_eq_op2]
      dsimp only [A, B]
      rw [op2_adjoint, op2_adjoint, op2_comp, op2_comp, op2_add, op2_add]
      congr 1 <;> norm_num
    rw [hsum]
    have hlow := opNorm_op2_ge_of_sq_one 10 1 1 29 0 1 (by norm_num)
    have hval : (29 : ℝ) ≤ √(‖(10 : ℂ) * 0 + 1 * 1‖ ^ 2 + ‖(1 : ℂ) * 0 + 29 * 1‖ ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    exact hval.trans hlow
  have h1CD_ge : 32 ≤ ‖(1 : H2 →L[ℂ] H2) + C ∘L C† + D ∘L D†‖ := by
    have hsum : (1 : H2 →L[ℂ] H2) + C ∘L C† + D ∘L D† = op2 19 3 3 32 := by
      rw [one_eq_op2]
      dsimp only [C, D]
      rw [op2_adjoint, op2_adjoint, op2_comp, op2_comp, op2_add, op2_add]
      congr 1 <;> norm_num
    rw [hsum]
    have hlow := opNorm_op2_ge_of_sq_one 19 3 3 32 0 1 (by norm_num)
    have hval : (32 : ℝ) ≤ √(‖(19 : ℂ) * 0 + 3 * 1‖ ^ 2 + ‖(3 : ℂ) * 0 + 32 * 1‖ ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    exact hval.trans hlow
  have hA_nn := A.numericalRadius_nonneg
  have hD_nn := D.numericalRadius_nonneg
  exact ⟨A, B, C, D, by linarith⟩

end Remark35

section Remark36

/-- Concrete `2 × 2` witness showing that `numericalRadius_le_cor2` can yield a strictly tighter
upper bound than Kittaneh's inequality `(1 / 2) * ‖|B| + |B†|‖`. -/
theorem exists_finTwo_cor2_strictly_better_than_kittaneh :
    ∃ (B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      (1 / 2 : ℝ) * √((B.modulus + Complex.I • (B†).modulus).numericalRadius ^ 2 +
        ‖B‖ ^ 2 + (B ^ 2).numericalRadius) <
      (1 / 2 : ℝ) * ‖B.modulus + (B†).modulus‖ := by
  let B : H2 →L[ℂ] H2 := op2 (-4) 7 (-4) (-8)
  set τ : ℝ := √265
  have hτ_pos : 0 < τ := Real.sqrt_pos.mpr (by norm_num)
  have hτ_sq : τ ^ 2 = 265 := Real.sq_sqrt (by norm_num)
  have hB_mod : B.modulus =
      op2 ((92 / τ : ℝ) : ℂ) ((4 / τ : ℝ) : ℂ) ((4 / τ : ℝ) : ℂ) ((173 / τ : ℝ) : ℂ) := by
    have h1 : star (-4 : ℂ) * 7 + star (-4 : ℂ) * (-8) = 4 := by norm_num
    have hδ : √((‖(-4 : ℂ)‖ ^ 2 + ‖(-4 : ℂ)‖ ^ 2) * (‖(7 : ℂ)‖ ^ 2 + ‖(-8 : ℂ)‖ ^ 2) -
        ‖(4 : ℂ)‖ ^ 2) = 60 := by
      rw [Complex.norm_ofNat, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
      norm_num
    have hτ' : √((‖(-4 : ℂ)‖ ^ 2 + ‖(-4 : ℂ)‖ ^ 2) + (‖(7 : ℂ)‖ ^ 2 + ‖(-8 : ℂ)‖ ^ 2) +
        2 * 60) = τ := by
      norm_num [τ]
    have hpos : 0 < √((‖(-4 : ℂ)‖ ^ 2 + ‖(-4 : ℂ)‖ ^ 2) + (‖(7 : ℂ)‖ ^ 2 + ‖(-8 : ℂ)‖ ^ 2) +
        2 * √((‖(-4 : ℂ)‖ ^ 2 + ‖(-4 : ℂ)‖ ^ 2) * (‖(7 : ℂ)‖ ^ 2 + ‖(-8 : ℂ)‖ ^ 2) -
          ‖star (-4 : ℂ) * 7 + star (-4 : ℂ) * (-8)‖ ^ 2)) := by
      rw [h1, hδ, hτ']
      exact hτ_pos
    have hm := modulus_toEuclideanCLM_finTwo (matFinTwo (-4) 7 (-4) (-8)) hpos
    simp only [matFinTwo_apply, ↓reduceIte, one_ne_zero] at hm
    rw [h1, hδ, hτ'] at hm
    change B.modulus = _ at hm
    have h92 : (((‖(-4 : ℂ)‖ ^ 2 + ‖(-4 : ℂ)‖ ^ 2 + 60) / τ : ℝ) : ℂ) = ((92 / τ : ℝ) : ℂ) := by
      congr 1; norm_num
    have h173 : (((‖(7 : ℂ)‖ ^ 2 + ‖(-8 : ℂ)‖ ^ 2 + 60) / τ : ℝ) : ℂ) =
        ((173 / τ : ℝ) : ℂ) := by
      congr 1; norm_num
    have h4 : (((τ⁻¹ : ℝ) : ℂ) * (4 : ℂ)) = ((4 / τ : ℝ) : ℂ) := by
      push_cast; ring
    have h4s : star (((τ⁻¹ : ℝ) : ℂ) * (4 : ℂ)) = ((4 / τ : ℝ) : ℂ) := by
      rw [h4, Complex.star_def, Complex.conj_ofReal]
    rw [hm, h92, h173, h4s, h4, op2]
  have hBs_mod : (B†).modulus =
      op2 ((125 / τ : ℝ) : ℂ) ((-40 / τ : ℝ) : ℂ)
        ((-40 / τ : ℝ) : ℂ) ((140 / τ : ℝ) : ℂ) := by
    have hBs : B† = op2 (-4) (-4) 7 (-8) := by
      dsimp only [B]
      rw [op2_adjoint]
      congr 1 <;> norm_num
    rw [hBs]
    have h1 : star (-4 : ℂ) * (-4) + star (7 : ℂ) * (-8) = -40 := by norm_num
    have hδ : √((‖(-4 : ℂ)‖ ^ 2 + ‖(7 : ℂ)‖ ^ 2) * (‖(-4 : ℂ)‖ ^ 2 + ‖(-8 : ℂ)‖ ^ 2) -
        ‖(-40 : ℂ)‖ ^ 2) = 60 := by
      rw [norm_neg, Complex.norm_ofNat, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
      norm_num
    have hτ' : √((‖(-4 : ℂ)‖ ^ 2 + ‖(7 : ℂ)‖ ^ 2) + (‖(-4 : ℂ)‖ ^ 2 + ‖(-8 : ℂ)‖ ^ 2) +
        2 * 60) = τ := by
      norm_num [τ]
    have hpos : 0 < √((‖(-4 : ℂ)‖ ^ 2 + ‖(7 : ℂ)‖ ^ 2) + (‖(-4 : ℂ)‖ ^ 2 + ‖(-8 : ℂ)‖ ^ 2) +
        2 * √((‖(-4 : ℂ)‖ ^ 2 + ‖(7 : ℂ)‖ ^ 2) * (‖(-4 : ℂ)‖ ^ 2 + ‖(-8 : ℂ)‖ ^ 2) -
          ‖star (-4 : ℂ) * (-4) + star (7 : ℂ) * (-8)‖ ^ 2)) := by
      rw [h1, hδ, hτ']
      exact hτ_pos
    have hm := modulus_toEuclideanCLM_finTwo (matFinTwo (-4) (-4) 7 (-8)) hpos
    simp only [matFinTwo_apply, ↓reduceIte, one_ne_zero] at hm
    rw [h1, hδ, hτ'] at hm
    have h125 : (((‖(-4 : ℂ)‖ ^ 2 + ‖(7 : ℂ)‖ ^ 2 + 60) / τ : ℝ) : ℂ) =
        ((125 / τ : ℝ) : ℂ) := by
      congr 1; norm_num
    have h140 : (((‖(-4 : ℂ)‖ ^ 2 + ‖(-8 : ℂ)‖ ^ 2 + 60) / τ : ℝ) : ℂ) =
        ((140 / τ : ℝ) : ℂ) := by
      congr 1; norm_num
    have h40 : (((τ⁻¹ : ℝ) : ℂ) * (-40 : ℂ)) = ((-40 / τ : ℝ) : ℂ) := by
      push_cast; ring
    have h40s : star (((τ⁻¹ : ℝ) : ℂ) * (-40 : ℂ)) = ((-40 / τ : ℝ) : ℂ) := by
      rw [h40, Complex.star_def, Complex.conj_ofReal]
    rw [op2, hm, h125, h140, h40s, h40, op2]
  have hkitt_eq : ‖B.modulus + (B†).modulus‖ = 325 / τ := by
    have hsum : B.modulus + (B†).modulus =
        op2 ((217 / τ : ℝ) : ℂ) ((-36 / τ : ℝ) : ℂ)
          ((-36 / τ : ℝ) : ℂ) ((313 / τ : ℝ) : ℂ) := by
      rw [hB_mod, hBs_mod, op2_add]
      congr 1 <;> push_cast <;> ring
    have hstar : star ((-36 / τ : ℝ) : ℂ) = ((-36 / τ : ℝ) : ℂ) := by
      simp only [Complex.star_def, Complex.conj_ofReal]
    have hnorm36 : ‖((-36 / τ : ℝ) : ℂ)‖ = 36 / τ := by
      rw [Complex.norm_real, Real.norm_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (by norm_num) hτ_pos.le)]
      ring
    have hdet : ‖((-36 / τ : ℝ) : ℂ)‖ ^ 2 ≤ (217 / τ) * (313 / τ) := by
      rw [hnorm36, div_pow, div_mul_div_comm, ← sq]
      exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg τ)
    rw [hsum, op2]
    have hop := opNorm_toEuclideanCLM_finTwo_of_nonneg (217 / τ) (313 / τ)
      ((-36 / τ : ℝ) : ℂ) (by positivity) (by positivity) hdet
    rw [hstar] at hop
    rw [hop, hnorm36]
    have hdisc : √((217 / τ - 313 / τ) ^ 2 + 4 * (36 / τ) ^ 2) = 120 / τ := by
      have hid : (217 / τ - 313 / τ) ^ 2 + 4 * (36 / τ) ^ 2 = (120 / τ) ^ 2 := by
        ring
      rw [hid, Real.sqrt_sq (by positivity)]
    rw [hdisc]
    ring
  have hw_sq_le : (B.modulus + Complex.I • (B†).modulus).numericalRadius ^ 2 ≤ 21125 / 106 := by
    have hcomb : B.modulus + Complex.I • (B†).modulus =
        ((1 / τ : ℝ) : ℂ) • op2 ⟨92, 125⟩ ⟨4, -40⟩ ⟨4, -40⟩ ⟨173, 140⟩ := by
      rw [hB_mod, hBs_mod, op2_smul, op2_add, op2_smul]
      congr 1 <;> apply Complex.ext <;>
        simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] <;> ring
    have hw_bound : (B.modulus + Complex.I • (B†).modulus).numericalRadius ≤
        (325 * √2) / (2 * τ) := by
      rw [hcomb, ContinuousLinearMap.numericalRadius_smul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      have hM : (op2 ⟨92, 125⟩ ⟨4, -40⟩ ⟨4, -40⟩ ⟨173, 140⟩).numericalRadius ≤
          (265 * √2) / 2 + 30 * √2 := by
        refine numericalRadius_op2_le_of_bounds ⟨92, 125⟩ ⟨4, -40⟩ ⟨4, -40⟩ ⟨173, 140⟩
          (t := (265 * √2) / 2) (s := 575 / 2) (r := 30 * √2) ?_ (by norm_num) ?_ (by positivity) ?_
        · have hs : (⟨92, 125⟩ + ⟨173, 140⟩ : ℂ) = (265 : ℂ) * ⟨1, 1⟩ := by
            apply Complex.ext <;> norm_num
          rw [hs, norm_mul, Complex.norm_ofNat, ← Real.sqrt_sq (norm_nonneg _),
            ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          norm_num
        · norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
        · rw [mul_pow, Real.sq_sqrt (by norm_num)]
          norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
      calc (1 / τ) * (op2 ⟨92, 125⟩ ⟨4, -40⟩ ⟨4, -40⟩ ⟨173, 140⟩).numericalRadius
          ≤ (1 / τ) * ((265 * √2) / 2 + 30 * √2) := mul_le_mul_of_nonneg_left hM (by positivity)
        _ = (325 * √2) / (2 * τ) := by ring
    have hsq := pow_le_pow_left₀
      (B.modulus + Complex.I • (B†).modulus).numericalRadius_nonneg hw_bound 2
    have hid : ((325 * √2) / (2 * τ)) ^ 2 = 21125 / 106 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), hτ_sq]
      norm_num
    exact hsq.trans_eq hid
  have hB_norm_sq : ‖B‖ ^ 2 ≤ 114 := by
    refine opNorm_sq_op2_le (-4) 7 (-4) (-8) (s := 83) (by norm_num) ?_ (by norm_num)
    have hq : ‖star (-4 : ℂ) * 7 + star (-4 : ℂ) * (-8)‖ = 4 := by
      have h : star (-4 : ℂ) * 7 + star (-4 : ℂ) * (-8) = 4 := by norm_num
      rw [h, Complex.norm_ofNat]
    rw [hq]
    norm_num
  have hBsq_w : (B ^ 2).numericalRadius ≤ 78 := by
    have hsq : B ^ 2 = op2 (-12) (-84) 48 36 := by
      dsimp only [B]
      rw [op2_sq]
      congr 1 <;> norm_num
    rw [hsq]
    refine (numericalRadius_op2_le_of_bounds (-12) (-84) 48 36 (t := 12) (s := 3456) (r := 66)
      (by norm_num) (by norm_num) ?_ (by norm_num) ?_).trans_eq (by norm_num)
    · norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
    · norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  have hrad_lt : √((B.modulus + Complex.I • (B†).modulus).numericalRadius ^ 2 +
      ‖B‖ ^ 2 + (B ^ 2).numericalRadius) < 325 / τ := by
    rw [Real.sqrt_lt' (by positivity), div_pow, hτ_sq]
    linarith
  refine ⟨B, ?_⟩
  rw [hkitt_eq]
  linarith

/-- Concrete `2 × 2` witness showing that Kittaneh's inequality `(1 / 2) * ‖|B| + |B†|‖` can
yield a strictly tighter upper bound than `numericalRadius_le_cor2`. -/
theorem exists_finTwo_kittaneh_strictly_better_than_cor2 :
    ∃ (B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      (1 / 2 : ℝ) * ‖B.modulus + (B†).modulus‖ <
        (1 / 2 : ℝ) * √((B.modulus + Complex.I • (B†).modulus).numericalRadius ^ 2 +
          ‖B‖ ^ 2 + (B ^ 2).numericalRadius) := by
  let B : H2 →L[ℂ] H2 := op2 0 1 0 0
  have hB_mod : B.modulus = op2 0 0 0 1 := by
    refine (ContinuousLinearMap.eq_modulus_iff.mpr ⟨?_, ?_⟩).symm
    · have hsa : IsSelfAdjoint (op2 0 0 0 1) := by
        rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint, op2_adjoint]
        simp
      refine ContinuousLinearMap.isPositive_def.mpr ⟨hsa.isSymmetric, fun v ↦ ?_⟩
      change 0 ≤ RCLike.re ⟪op2 0 0 0 1 v, v⟫_ℂ
      rw [inner_re_symm]
      set v₀ : ℂ := v 0
      set v₁ : ℂ := v 1
      have hv : v = vecFinTwo v₀ v₁ := by
        ext i; fin_cases i <;> simp [v₀, v₁]
      rw [hv, op2, inner_vecFinTwo_matFinTwo]
      have hre : (star v₀ * (0 * v₀ + 0 * v₁) + star v₁ * (0 * v₀ + 1 * v₁)).re =
          v₁.re ^ 2 + v₁.im ^ 2 := by
        simp [Complex.mul_re]
        ring
      change 0 ≤ (star v₀ * (0 * v₀ + 0 * v₁) + star v₁ * (0 * v₀ + 1 * v₁)).re
      rw [hre]
      positivity
    · dsimp only [B]
      rw [op2_adjoint, op2_comp, op2_comp]
      congr 1 <;> norm_num
  have hBs_mod : (B†).modulus = op2 1 0 0 0 := by
    have hBs : B† = op2 0 0 1 0 := by
      dsimp only [B]
      rw [op2_adjoint]
      congr 1 <;> norm_num
    rw [hBs]
    refine (ContinuousLinearMap.eq_modulus_iff.mpr ⟨?_, ?_⟩).symm
    · have hsa : IsSelfAdjoint (op2 1 0 0 0) := by
        rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint, op2_adjoint]
        simp
      refine ContinuousLinearMap.isPositive_def.mpr ⟨hsa.isSymmetric, fun v ↦ ?_⟩
      change 0 ≤ RCLike.re ⟪op2 1 0 0 0 v, v⟫_ℂ
      rw [inner_re_symm]
      set v₀ : ℂ := v 0
      set v₁ : ℂ := v 1
      have hv : v = vecFinTwo v₀ v₁ := by
        ext i; fin_cases i <;> simp [v₀, v₁]
      rw [hv, op2, inner_vecFinTwo_matFinTwo]
      have hre : (star v₀ * (1 * v₀ + 0 * v₁) + star v₁ * (0 * v₀ + 0 * v₁)).re =
          v₀.re ^ 2 + v₀.im ^ 2 := by
        simp [Complex.mul_re]
        ring
      change 0 ≤ (star v₀ * (1 * v₀ + 0 * v₁) + star v₁ * (0 * v₀ + 0 * v₁)).re
      rw [hre]
      positivity
    · rw [op2_adjoint, op2_comp, op2_comp]
      congr 1 <;> norm_num
  have hkitt_eq : ‖B.modulus + (B†).modulus‖ = 1 := by
    have hsum : B.modulus + (B†).modulus = (1 : H2 →L[ℂ] H2) := by
      rw [hB_mod, hBs_mod, op2_add, one_eq_op2]
      congr 1 <;> norm_num
    rw [hsum]
    have hne : (vecFinTwo 1 0 : H2) ≠ 0 := by
      intro h
      have h0 := congrArg (fun w : H2 ↦ w 0) h
      simp at h0
    have : Nontrivial H2 := ⟨⟨vecFinTwo 1 0, 0, hne⟩⟩
    exact ContinuousLinearMap.norm_id
  have hw_ge : 1 ≤ (B.modulus + Complex.I • (B†).modulus).numericalRadius := by
    have hcomb : B.modulus + Complex.I • (B†).modulus = op2 Complex.I 0 0 1 := by
      rw [hB_mod, hBs_mod, op2_smul, op2_add]
      congr 1 <;> norm_num
    rw [hcomb]
    have hlow := numericalRadius_op2_ge_of_sq_one Complex.I 0 0 1 0 1 (by norm_num)
    simpa using hlow
  have hB_ge : 1 ≤ ‖B‖ := by
    dsimp only [B]
    have hlow := opNorm_op2_ge_of_sq_one 0 1 0 0 0 1 (by norm_num)
    simpa using hlow
  have hrad_gt : 1 < √((B.modulus + Complex.I • (B†).modulus).numericalRadius ^ 2 +
      ‖B‖ ^ 2 + (B ^ 2).numericalRadius) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    have h1 : 1 ≤ (B.modulus + Complex.I • (B†).modulus).numericalRadius ^ 2 :=
      one_le_pow₀ hw_ge
    have h2 : 1 ≤ ‖B‖ ^ 2 := one_le_pow₀ hB_ge
    have h3 := (B ^ 2).numericalRadius_nonneg
    linarith
  refine ⟨B, ?_⟩
  rw [hkitt_eq]
  linarith

end Remark36

section Remark37

/-- Concrete `2 × 2` block witness where `numericalRadius_blockOp_le_cor3` yields a strictly
tighter upper bound than `numericalRadius_blockOp_le_cor1`. -/
theorem exists_finTwo_cor3_strictly_better_than_cor1 :
    ∃ (A B C D : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      (1 / 2 : ℝ) * (A.numericalRadius + D.numericalRadius) +
        (1 / 2 : ℝ) * √((A.numericalRadius - D.numericalRadius) ^ 2 +
          (B.modulus + Complex.I • (C†).modulus).numericalRadius *
          ((B†).modulus + Complex.I • C.modulus).numericalRadius +
          (1 / 2 : ℝ) * ‖B.modulus ^ 2 + (C†).modulus ^ 2‖ + (C ∘L B).numericalRadius) <
      (1 / 2 : ℝ) * (A.numericalRadius + D.numericalRadius) +
        (1 / 2 : ℝ) * √((A.numericalRadius - D.numericalRadius) ^ 2 +
          (B.modulus + Complex.I • (C†).modulus).numericalRadius *
          ((B†).modulus + Complex.I • C.modulus).numericalRadius +
          ‖B‖ * ‖C‖ + (C ∘L B).numericalRadius) := by
  obtain ⟨B, C, hBC⟩ := exists_finTwo_half_norm_sq_lt_norm_mul
  refine ⟨0, B, C, 0, ?_⟩
  simp only [ContinuousLinearMap.numericalRadius_zero, add_zero, sub_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  have h1 := (B.modulus + Complex.I • (C†).modulus).numericalRadius_nonneg
  have h2 := ((B†).modulus + Complex.I • C.modulus).numericalRadius_nonneg
  have h3 := (C ∘L B).numericalRadius_nonneg
  gcongr

/-- Concrete `2 × 2` block witness where `numericalRadius_blockOp_le_cor1` yields a strictly
tighter upper bound than `numericalRadius_blockOp_le_cor3`. -/
theorem exists_finTwo_cor1_strictly_better_than_cor3 :
    ∃ (A B C D : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      (1 / 2 : ℝ) * (A.numericalRadius + D.numericalRadius) +
        (1 / 2 : ℝ) * √((A.numericalRadius - D.numericalRadius) ^ 2 +
          (B.modulus + Complex.I • (C†).modulus).numericalRadius *
          ((B†).modulus + Complex.I • C.modulus).numericalRadius +
          ‖B‖ * ‖C‖ + (C ∘L B).numericalRadius) <
      (1 / 2 : ℝ) * (A.numericalRadius + D.numericalRadius) +
        (1 / 2 : ℝ) * √((A.numericalRadius - D.numericalRadius) ^ 2 +
          (B.modulus + Complex.I • (C†).modulus).numericalRadius *
          ((B†).modulus + Complex.I • C.modulus).numericalRadius +
          (1 / 2 : ℝ) * ‖B.modulus ^ 2 + (C†).modulus ^ 2‖ + (C ∘L B).numericalRadius) := by
  obtain ⟨B, C, hBC⟩ := exists_finTwo_norm_mul_lt_half_norm_sq
  refine ⟨0, B, C, 0, ?_⟩
  simp only [ContinuousLinearMap.numericalRadius_zero, add_zero, sub_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  have h1 := (B.modulus + Complex.I • (C†).modulus).numericalRadius_nonneg
  have h2 := ((B†).modulus + Complex.I • C.modulus).numericalRadius_nonneg
  have h3 := (C ∘L B).numericalRadius_nonneg
  gcongr

end Remark37

end Papers.arxiv_2601_01555
