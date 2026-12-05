module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tomasz Kobos and Marin Varivoda, "A Complex Analogue of Spencer's Six Standard Deviations Theorem
and the Complex Banach--Mazur Distance", arXiv:2602.12868 (v1), https://arxiv.org/abs/2602.12868.
Original paper copyright (c) 2026 Tomasz Kobos and Marin Varivoda, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2602_12868/README.md. -/

public import PaperLib.Analysis.BanachLocalTheory.ComplexLpDistance
public import PaperLib.Combinatorics.Discrepancy.ComplexSpencer
public import Papers.arxiv_2602_12868.HigherDimCounterexample

import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Two-Dimensional Complex Spencer Theorem and Complex `ℓ_p` Banach–Mazur Distances
# (`arXiv:2602.12868v1`, Section 3)

Complete, `sorry`-free Lean 4 formalization of Section 3 (`\label{sec2d}`, lines 240–334) of
Tomasz Kobos and Marin Varivoda, *A Complex Analogue of Spencer's Six Standard Deviations Theorem
and the Complex Banach--Mazur Distance* (`arXiv:2602.12868v1`,
`PaperArxiv.tex`), built over `Mathlib`, `TauCeti`,
`PaperLib.Analysis.BanachLocalTheory.ComplexLpDistance`,
`PaperLib.Combinatorics.Discrepancy.ComplexSpencer`, and `HigherDimCounterexample`:

1. **Two-dimensional complex Spencer theorem (`complexSpencer_two`, `complexSpencer_two_family`,
   `complexSpencerConjectureAt_two`)**: for any `a₁, a₂ : Fin 2 → ℂ` with `‖a₁ j‖ ≤ 1` and
   `‖a₂ j‖ ≤ 1`, there exists a unimodular vector `x : Fin 2 → ℂ` (`‖x j‖ = 1`) such that
   `‖∑ j, x j * star (aᵢ j)‖ ≤ √2` for `i = 1, 2`, establishing
   `Discrepancy.ComplexSpencerConjectureAt 2` via the Section 3 semicircle argument.
2. **Maximal-volume copy of `B_1^n(ℂ)` in `B_∞^n(ℂ)` (`norm_det_le_rpow_of_opNorm_one_top_le_one`,
   `norm_det_eq_of_isHadamard`, `opNorm_piLpCLM_one_top_le_of_isHadamard`,
   `opNorm_piLpCLM_one_top_eq_of_isHadamard`)**: any `n × n` complex matrix (`1 ≤ n`) with
   `‖Matrix.piLpCLM ℂ 1 ⊤ A‖ ≤ 1` satisfies `‖A.det‖ ≤ n ^ (n / 2)`, with equality attained by
   every complex Hadamard matrix.
3. **Two-dimensional `ℓ_∞ → ℓ_1` volume inequality and `1 / 4` volume optimality
   (`norm_piLpCLM_top_one_ge_two_sqrt_det`, `norm_det_le_quarter_of_opNorm_top_one_le_one`,
   `norm_det_half_one`, `opNorm_piLpCLM_top_one_half_one`,
   `exists_opNorm_top_one_le_one_norm_det_eq_quarter`)**:
   for every `A : Matrix (Fin 2) (Fin 2) ℂ`, `2 * √‖A.det‖ ≤ ‖Matrix.piLpCLM ℂ ⊤ 1 A‖`; hence
   `‖Matrix.piLpCLM ℂ ⊤ 1 A‖ ≤ 1` implies `‖A.det‖ ≤ 1 / 4`, with equality attained by
   `(1 / 2 : ℂ) • 1`.
4. **Two-dimensional complex `ℓ_p`–`ℓ_q` Banach–Mazur distance
   (`complexBanachMazurLpLqConjectureAt_two`, `complexBanachMazurL1LInfConjectureAt_two`)**:
   unconditional proof of `TauCeti.ComplexBanachMazurLpLqConjectureAt 2` (and hence
   `TauCeti.ComplexBanachMazurL1LInfConjectureAt 2` via `.toL1LInf`): for all `1 ≤ q ≤ 2 ≤ p ≤ ∞`,
   `d_BM(ℓ_p^2(ℂ), ℓ_q^2(ℂ)) = 2 ^ max (1 / 2 - 1 / p) (1 / q - 1 / 2)`.
5. **Higher-dimensional counterexamples (`HigherDimCounterexample`)**: for every `n ≥ 3`, there
   exists `A : Matrix (Fin n) (Fin n) ℂ` with `‖A.det‖ = 1` and `‖Matrix.piLpCLM ℂ ⊤ 1 A‖ < n`.

## Main declarations

- `Papers.arxiv_2602_12868.complexSpencer_two`,
  `Papers.arxiv_2602_12868.complexSpencer_two_family`,
  `Papers.arxiv_2602_12868.complexSpencerConjectureAt_two`.
- `Papers.arxiv_2602_12868.norm_det_le_rpow_of_opNorm_one_top_le_one`.
- `Papers.arxiv_2602_12868.norm_det_eq_of_isHadamard`.
- `Papers.arxiv_2602_12868.opNorm_piLpCLM_one_top_le_of_isHadamard`,
  `Papers.arxiv_2602_12868.opNorm_piLpCLM_one_top_eq_of_isHadamard`.
- `Papers.arxiv_2602_12868.norm_piLpCLM_top_one_ge_two_sqrt_det`,
  `Papers.arxiv_2602_12868.norm_det_le_quarter_of_opNorm_top_one_le_one`,
  `Papers.arxiv_2602_12868.norm_det_half_one`,
  `Papers.arxiv_2602_12868.opNorm_piLpCLM_top_one_half_one`,
  `Papers.arxiv_2602_12868.exists_opNorm_top_one_le_one_norm_det_eq_quarter`.
- `Papers.arxiv_2602_12868.complexBanachMazurLpLqConjectureAt_two`,
  `Papers.arxiv_2602_12868.complexBanachMazurL1LInfConjectureAt_two`.
- Re-exported from `HigherDimCounterexample`: `A₃Raw`, `one_lt_norm_det_A₃Raw`,
  `norm_piLpCLM_top_one_A₃Raw_le`, `exists_matrix_norm_top_one_lt_card_mul_det`,
  `exists_matrix_norm_top_one_lt_card_mul_det_rpow`.

## Source correspondence

Corresponds to `PaperArxiv.tex`, Section 3:
- Lines 246–252 (Conjecture 1 for `n = 2`): `complexSpencer_two`, `complexSpencer_two_family`,
  `complexSpencerConjectureAt_two`.
- Lines 254–255 (maximal-volume copy of `B_1^n(ℂ)` in `B_∞^n(ℂ)`):
  `norm_det_le_rpow_of_opNorm_one_top_le_one`, `norm_det_eq_of_isHadamard`,
  `opNorm_piLpCLM_one_top_le_of_isHadamard`, `opNorm_piLpCLM_one_top_eq_of_isHadamard`.
- Line 256 (maximal-volume copy of `B_∞^2(ℂ)` in `B_1^2(ℂ)`):
  `norm_det_le_quarter_of_opNorm_top_one_le_one`, `norm_det_half_one`,
  `opNorm_piLpCLM_top_one_half_one`, `exists_opNorm_top_one_le_one_norm_det_eq_quarter`.
- Lines 258–281: `norm_piLpCLM_top_one_ge_two_sqrt_det`.
- Lines 285–299 (Conjecture 3 / 2 for `n = 2`): `complexBanachMazurLpLqConjectureAt_two`,
  `complexBanachMazurL1LInfConjectureAt_two`.
- Lines 306–333 (Remark 3.2): `HigherDimCounterexample`.

## Formalization Notes

- **Section 3 prose (`PaperArxiv.tex`, `arXiv:2602.12868v1`, `line 254`)**: the inline bound
  `‖A(e_i)‖_2 ≤ √n ‖A(e_i)‖_∞ ≤ 1` for `‖A‖_{1 → ∞} ≤ 1` omits the factor `√n` on the right
  for `n ≥ 2` (it should read `≤ √n`, which yields `‖A.det‖ ≤ n^{n/2}`). Formalized counterexample
  and sharp bound appear in `Papers.arxiv_2602_12868.Errata` and `README.md`.
-/

@[expose] public section

namespace Papers.arxiv_2602_12868

open Complex NormedSpace Real
open scoped ENNReal Matrix

/-! ### Unimodular half-space avoidance and two-dimensional complex Spencer theorem -/

private lemma exists_norm_one_re_mul_le_zero (c₁ c₂ : ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ (c₁ * u).re ≤ 0 ∧ (c₂ * u).re ≤ 0 := by
  by_cases h1 : c₁ = 0
  · subst h1
    by_cases h2 : c₂ = 0
    · subst h2; exact ⟨1, by simp, by simp, by simp⟩
    · refine ⟨-(star c₂) / (‖c₂‖ : ℂ), ?_, by simp, ?_⟩
      · rw [norm_div, norm_neg, norm_star, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h2)]
      · have hmul : c₂ * (-(star c₂) / (‖c₂‖ : ℂ)) = -((‖c₂‖ : ℝ) : ℂ) := by
          have hnorm : c₂ * star c₂ = ((‖c₂‖ ^ 2 : ℝ) : ℂ) := by
            rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [mul_div_assoc', mul_neg, hnorm,
            div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h2))]
          push_cast; ring
        rw [hmul, neg_re, ofReal_re]
        linarith [norm_nonneg c₂]
  · by_cases h2 : c₂ = 0
    · subst h2
      refine ⟨-(star c₁) / (‖c₁‖ : ℂ), ?_, ?_, by simp⟩
      · rw [norm_div, norm_neg, norm_star, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h1)]
      · have hmul : c₁ * (-(star c₁) / (‖c₁‖ : ℂ)) = -((‖c₁‖ : ℝ) : ℂ) := by
          have hnorm : c₁ * star c₁ = ((‖c₁‖ ^ 2 : ℝ) : ℂ) := by
            rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [mul_div_assoc', mul_neg, hnorm,
            div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h1))]
          push_cast; ring
        rw [hmul, neg_re, ofReal_re]
        linarith [norm_nonneg c₁]
    · set w₁ : ℂ := c₁ / (‖c₁‖ : ℂ)
      set w₂ : ℂ := c₂ / (‖c₂‖ : ℂ)
      have hw₁ : ‖w₁‖ = 1 := by simp [w₁, div_self (norm_ne_zero_iff.mpr h1)]
      have hw₂ : ‖w₂‖ = 1 := by simp [w₂, div_self (norm_ne_zero_iff.mpr h2)]
      by_cases hsum : w₁ + w₂ = 0
      · refine ⟨Complex.I * star w₁, ?_, ?_, ?_⟩
        · simp [hw₁]
        · have hre : (w₁ * (Complex.I * star w₁)).re = 0 := by
            have hmul : w₁ * (Complex.I * star w₁) = Complex.I * ((‖w₁‖ ^ 2 : ℝ) : ℂ) := by
              rw [mul_left_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            rw [hmul, hw₁, one_pow, ofReal_one, mul_one, I_re]
          have hc : c₁ * (Complex.I * star w₁) = (‖c₁‖ : ℂ) * (w₁ * (Complex.I * star w₁)) := by
            dsimp [w₁]
            field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h1)]
          rw [hc, re_ofReal_mul, hre, mul_zero]
        · have hw₂_eq : w₂ = -w₁ := eq_neg_of_add_eq_zero_right hsum
          have hre : (w₂ * (Complex.I * star w₁)).re = 0 := by
            have hmul : w₁ * (Complex.I * star w₁) = Complex.I * ((‖w₁‖ ^ 2 : ℝ) : ℂ) := by
              rw [mul_left_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            rw [hw₂_eq, neg_mul, hmul, hw₁, one_pow, ofReal_one, mul_one, neg_re, I_re, neg_zero]
          have hc : c₂ * (Complex.I * star w₁) = (‖c₂‖ : ℂ) * (w₂ * (Complex.I * star w₁)) := by
            dsimp [w₂]
            field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h2)]
          rw [hc, re_ofReal_mul, hre, mul_zero]
      · set s := w₁ + w₂
        refine ⟨-star s / (‖s‖ : ℂ), ?_, ?_, ?_⟩
        · rw [norm_div, norm_neg, norm_star, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hsum)]
        · have h12 : (w₁ * star w₂).re ≥ -1 := by
            have hle : |(w₁ * star w₂).re| ≤ 1 := by
              calc |(w₁ * star w₂).re| ≤ ‖w₁ * star w₂‖ := abs_re_le_norm _
                _ = 1 := by rw [norm_mul, norm_star, hw₁, hw₂, mul_one]
            exact (abs_le.mp hle).1
          have hre_num : (w₁ * -star s).re ≤ 0 := by
            have hprod : w₁ * -star s = -((w₁ * star w₁) + (w₁ * star w₂)) := by
              simp [s, star_add]; ring
            rw [hprod, neg_re, add_re, RCLike.star_def, Complex.mul_conj,
              Complex.normSq_eq_norm_sq, hw₁, one_pow, ofReal_one, one_re]
            rw [RCLike.star_def] at h12
            linarith
          have hc : c₁ * (-star s / (‖s‖ : ℂ)) =
              ((‖c₁‖ / ‖s‖ : ℝ) : ℂ) * (w₁ * -star s) := by
            dsimp [w₁]
            push_cast
            field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h1),
              Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hsum)]
          rw [hc, re_ofReal_mul]
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hre_num
        · have h21 : (w₂ * star w₁).re ≥ -1 := by
            have hle : |(w₂ * star w₁).re| ≤ 1 := by
              calc |(w₂ * star w₁).re| ≤ ‖w₂ * star w₁‖ := abs_re_le_norm _
                _ = 1 := by rw [norm_mul, norm_star, hw₂, hw₁, mul_one]
            exact (abs_le.mp hle).1
          have hre_num : (w₂ * -star s).re ≤ 0 := by
            have hprod : w₂ * -star s = -((w₂ * star w₁) + (w₂ * star w₂)) := by
              simp [s, star_add]; ring
            rw [hprod, neg_re, add_re, RCLike.star_def, Complex.mul_conj,
              Complex.normSq_eq_norm_sq, hw₂, one_pow, ofReal_one, one_re]
            rw [RCLike.star_def] at h21
            linarith
          have hc : c₂ * (-star s / (‖s‖ : ℂ)) =
              ((‖c₂‖ / ‖s‖ : ℝ) : ℂ) * (w₂ * -star s) := by
            dsimp [w₂]
            push_cast
            field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h2),
              Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hsum)]
          rw [hc, re_ofReal_mul]
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hre_num

private lemma re_mul_star_mul_eq (a b u : ℂ) :
    (a * starRingEnd ℂ (b * u)).re = (star a * b * u).re := by
  simp only [RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma norm_add_mul_star_sq (a b u : ℂ) :
    ‖star a + u * star b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 * ‖u‖ ^ 2 + 2 * (a * star b * u).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, norm_star, norm_mul, norm_star, mul_pow]
  have hre : (star a * starRingEnd ℂ (u * star b)).re = (a * star b * u).re := by
    simp only [RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [hre]
  ring

/-- Two-dimensional complex analogue of Spencer's vector-balancing theorem: given vectors
`a₁, a₂ : Fin 2 → ℂ` with `‖a₁ j‖ ≤ 1` and `‖a₂ j‖ ≤ 1` for all `j : Fin 2`, there exists a
unimodular vector `x : Fin 2 → ℂ` (`‖x j‖ = 1` for every `j`) such that
`‖∑ j, x j * star (a₁ j)‖ ≤ √2` and `‖∑ j, x j * star (a₂ j)‖ ≤ √2`. -/
theorem complexSpencer_two (a₁ a₂ : Fin 2 → ℂ)
    (ha₁ : ∀ j : Fin 2, ‖a₁ j‖ ≤ 1) (ha₂ : ∀ j : Fin 2, ‖a₂ j‖ ≤ 1) :
    ∃ x : Fin 2 → ℂ, (∀ j : Fin 2, ‖x j‖ = 1) ∧
      ‖∑ j : Fin 2, x j * star (a₁ j)‖ ≤ √2 ∧ ‖∑ j : Fin 2, x j * star (a₂ j)‖ ≤ √2 := by
  obtain ⟨u, hu, hu1, hu2⟩ :=
    exists_norm_one_re_mul_le_zero (a₁ 0 * star (a₁ 1)) (a₂ 0 * star (a₂ 1))
  refine ⟨![1, u], fun j ↦ by fin_cases j <;> simp [hu], ?_, ?_⟩
  · have hsq : ‖∑ j : Fin 2, (![1, u] : Fin 2 → ℂ) j * star (a₁ j)‖ ^ 2 ≤ 2 := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, one_mul, Matrix.cons_val_one]
      rw [norm_add_mul_star_sq, hu, one_pow, mul_one]
      have h0 : ‖a₁ 0‖ ^ 2 ≤ 1 := by nlinarith [ha₁ 0, norm_nonneg (a₁ 0)]
      have h1 : ‖a₁ 1‖ ^ 2 ≤ 1 := by nlinarith [ha₁ 1, norm_nonneg (a₁ 1)]
      linarith
    exact Real.le_sqrt_of_sq_le hsq
  · have hsq : ‖∑ j : Fin 2, (![1, u] : Fin 2 → ℂ) j * star (a₂ j)‖ ^ 2 ≤ 2 := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, one_mul, Matrix.cons_val_one]
      rw [norm_add_mul_star_sq, hu, one_pow, mul_one]
      have h0 : ‖a₂ 0‖ ^ 2 ≤ 1 := by nlinarith [ha₂ 0, norm_nonneg (a₂ 0)]
      have h1 : ‖a₂ 1‖ ^ 2 ≤ 1 := by nlinarith [ha₂ 1, norm_nonneg (a₂ 1)]
      linarith
    exact Real.le_sqrt_of_sq_le hsq

/-- Family form of the two-dimensional complex vector-balancing theorem: for `a : Fin 2 → Fin 2 → ℂ`
with `‖a i j‖ ≤ 1` for all `i, j : Fin 2`, there exists a unimodular vector `x : Fin 2 → ℂ` such
that `‖∑ j, x j * star (a i j)‖ ≤ √2` for every `i : Fin 2`. -/
theorem complexSpencer_two_family (a : Fin 2 → Fin 2 → ℂ) (ha : ∀ i j : Fin 2, ‖a i j‖ ≤ 1) :
    ∃ x : Fin 2 → ℂ, (∀ j : Fin 2, ‖x j‖ = 1) ∧
      ∀ i : Fin 2, ‖∑ j : Fin 2, x j * star (a i j)‖ ≤ √2 := by
  obtain ⟨x, hx, h0, h1⟩ := complexSpencer_two (a 0) (a 1) (ha 0) (ha 1)
  exact ⟨x, hx, fun i ↦ by fin_cases i <;> assumption⟩

/-- Unconditional verification of `Discrepancy.ComplexSpencerConjectureAt 2` via the
Section 3 semicircle argument. -/
theorem complexSpencerConjectureAt_two : Discrepancy.ComplexSpencerConjectureAt 2 := by
  rw [Discrepancy.complexSpencerConjectureAt_iff]
  exact complexSpencer_two_family

/-! ### Maximal-volume copy of `B_1^n(ℂ)` in `B_∞^n(ℂ)` and Hadamard equality -/

private lemma norm_det_le_prod_col_norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A.det‖ ≤ ∏ j : Fin n, ‖WithLp.toLp 2 (fun i ↦ A i j)‖ := by
  let b := EuclideanSpace.basisFun (Fin n) ℂ
  let v : Fin n → EuclideanSpace ℂ (Fin n) := fun j ↦ WithLp.toLp 2 (fun i ↦ A i j)
  have hmat : b.toBasis.toMatrix v = A := by
    ext i j
    simp [b, v, Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_toBasis]
  have hdet : b.toBasis.det v = A.det := by
    rw [Module.Basis.det_apply, hmat]
  simpa [hdet, v] using b.norm_det_le_prod_norm v

/-- Every `n × n` complex matrix (`1 ≤ n`) with `ℓ_1^n(ℂ) → ℓ_∞^n(ℂ)` operator norm at most `1`
satisfies Hadamard's maximal-volume determinant bound `‖A.det‖ ≤ n ^ (n / 2)`. -/
theorem norm_det_le_rpow_of_opNorm_one_top_le_one {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : ‖Matrix.piLpCLM ℂ 1 ⊤ A‖ ≤ 1) :
    ‖A.det‖ ≤ (n : ℝ) ^ ((n : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hentry (i j : Fin n) : ‖A i j‖ ≤ 1 := by
    let ej : PiLp 1 (fun _ : Fin n ↦ ℂ) := PiLp.single 1 j (1 : ℂ)
    have hej : ‖ej‖ = 1 := by simp [ej]
    have hval : Matrix.piLpCLM ℂ 1 ⊤ A ej i = A i j := by
      simp [Matrix.piLpCLM_apply, ej]
    calc ‖A i j‖ = ‖Matrix.piLpCLM ℂ 1 ⊤ A ej i‖ := by rw [hval]
      _ ≤ ‖Matrix.piLpCLM ℂ 1 ⊤ A ej‖ := PiLp.norm_apply_le _ i
      _ ≤ ‖Matrix.piLpCLM ℂ 1 ⊤ A‖ * ‖ej‖ := (Matrix.piLpCLM ℂ 1 ⊤ A).le_opNorm ej
      _ ≤ 1 * 1 := mul_le_mul hA hej.le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hcol (j : Fin n) : ‖WithLp.toLp 2 (fun i ↦ A i j)‖ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq : ‖WithLp.toLp 2 (fun i ↦ A i j)‖ ^ 2 ≤ n := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ i : Fin n, ‖A i j‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact pow_le_pow_left₀ (norm_nonneg _) (hentry i j) 2
        _ = n := by simp
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le hsq
  calc ‖A.det‖ ≤ ∏ j : Fin n, ‖WithLp.toLp 2 (fun i ↦ A i j)‖ := norm_det_le_prod_col_norm A
    _ ≤ ∏ _j : Fin n, (n : ℝ) ^ (1 / 2 : ℝ) := by
        gcongr with j
        exact hcol j
    _ = ((n : ℝ) ^ (1 / 2 : ℝ)) ^ n := by simp
    _ = (n : ℝ) ^ ((n : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        congr 1
        ring

/-- Every `n × n` complex Hadamard matrix attains the maximal determinant norm
`‖H.det‖ = n ^ (n / 2)`. -/
theorem norm_det_eq_of_isHadamard {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHadamard) :
    ‖H.det‖ = (n : ℝ) ^ ((n : ℝ) / 2) := by
  have hdet := congrArg Complex.re hH.det_mul_star_det
  have hre_lhs : (H.det * star H.det).re = ‖H.det‖ ^ 2 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ofReal_re]
  have hre_rhs : (((Fintype.card (Fin n) : ℂ) ^ Fintype.card (Fin n))).re = (n : ℝ) ^ n := by
    rw [Fintype.card_fin]
    norm_cast
  rw [hre_lhs, hre_rhs] at hdet
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [CharP.cast_eq_zero, pow_zero, zero_div, Real.rpow_zero] at hdet ⊢
    nlinarith [norm_nonneg H.det]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn0)
    have hsqrt : ‖H.det‖ = √((n : ℝ) ^ n) := by
      rw [← hdet, Real.sqrt_sq (norm_nonneg _)]
    rw [hsqrt, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    congr 1
    ring

/-- Every `n × n` complex Hadamard matrix has `ℓ_1^n(ℂ) → ℓ_∞^n(ℂ)` operator norm at most `1`. -/
theorem opNorm_piLpCLM_one_top_le_of_isHadamard {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (hH : H.IsHadamard) : ‖Matrix.piLpCLM ℂ 1 ⊤ H‖ ≤ 1 := by
  refine Matrix.opNorm_piLpCLM_one_top_le H zero_le_one fun i j ↦ ?_
  have hsq : ‖H i j‖ * ‖H i j‖ = 1 := by
    nth_rw 1 [← norm_star (H i j)]
    rw [← norm_mul, mul_comm, Unitary.mul_star_self_of_mem (hH.apply_mem i j), norm_one]
  nlinarith [norm_nonneg (H i j)]

/-- For `1 ≤ n`, every `n × n` complex Hadamard matrix has `ℓ_1^n(ℂ) → ℓ_∞^n(ℂ)` operator norm
equal to `1`. -/
theorem opNorm_piLpCLM_one_top_eq_of_isHadamard {n : ℕ} (hn : 1 ≤ n)
    (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHadamard) : ‖Matrix.piLpCLM ℂ 1 ⊤ H‖ = 1 := by
  refine le_antisymm (opNorm_piLpCLM_one_top_le_of_isHadamard H hH) ?_
  let i0 : Fin n := ⟨0, hn⟩
  let e0 : PiLp 1 (fun _ : Fin n ↦ ℂ) := PiLp.single 1 i0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hentry : ‖H i0 i0‖ = 1 := by
    have hsq : ‖H i0 i0‖ * ‖H i0 i0‖ = 1 := by
      nth_rw 1 [← norm_star (H i0 i0)]
      rw [← norm_mul, mul_comm, Unitary.mul_star_self_of_mem (hH.apply_mem i0 i0), norm_one]
    nlinarith [norm_nonneg (H i0 i0)]
  have hval : Matrix.piLpCLM ℂ 1 ⊤ H e0 i0 = H i0 i0 := by
    simp [Matrix.piLpCLM_apply, e0]
  calc (1 : ℝ) = ‖Matrix.piLpCLM ℂ 1 ⊤ H e0 i0‖ := by rw [hval, hentry]
    _ ≤ ‖Matrix.piLpCLM ℂ 1 ⊤ H e0‖ := PiLp.norm_apply_le _ i0
    _ ≤ ‖Matrix.piLpCLM ℂ 1 ⊤ H‖ * ‖e0‖ := (Matrix.piLpCLM ℂ 1 ⊤ H).le_opNorm e0
    _ = ‖Matrix.piLpCLM ℂ 1 ⊤ H‖ := by rw [he0, mul_one]

/-! ### Two-dimensional `ℓ_∞ → ℓ_1` volume inequality -/

/-- For every `2 × 2` complex matrix `A`, `2 * √‖A.det‖ ≤ ‖Matrix.piLpCLM ℂ ⊤ 1 A‖`. -/
theorem norm_piLpCLM_top_one_ge_two_sqrt_det (A : Matrix (Fin 2) (Fin 2) ℂ) :
    2 * √‖A.det‖ ≤ ‖Matrix.piLpCLM ℂ ⊤ 1 A‖ := by
  set a := A 0 0
  set b := A 0 1
  set c := A 1 0
  set d := A 1 1
  obtain ⟨u, hu, hua, huc⟩ :=
    exists_norm_one_re_mul_le_zero (-(star a * b)) (-(star c * d))
  have hua' : 0 ≤ (star a * b * u).re := by
    have hneg : -(star a * b) * u = -(star a * b * u) := by ring
    rw [hneg, neg_re] at hua
    linarith
  have huc' : 0 ≤ (star c * d * u).re := by
    have hneg : -(star c * d) * u = -(star c * d * u) := by ring
    rw [hneg, neg_re] at huc
    linarith
  let x : PiLp ⊤ (fun _ : Fin 2 ↦ ℂ) := WithLp.toLp ⊤ ![1, u]
  have hx_norm : ‖x‖ = 1 := by
    rw [PiLp.norm_eq_ciSup]
    refine le_antisymm (ciSup_le fun j ↦ by fin_cases j <;> simp [x, hu]) ?_
    exact le_ciSup_of_le (Finite.bddAbove_range _) 0 (by simp [x])
  have hrow0 : √(‖a‖ ^ 2 + ‖b‖ ^ 2) ≤ ‖a + b * u‖ := by
    refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
    have hsq : ‖a + b * u‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (star a * b * u).re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq, norm_mul, hu, mul_one, re_mul_star_mul_eq]
    linarith
  have hrow1 : √(‖c‖ ^ 2 + ‖d‖ ^ 2) ≤ ‖c + d * u‖ := by
    refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
    have hsq : ‖c + d * u‖ ^ 2 = ‖c‖ ^ 2 + ‖d‖ ^ 2 + 2 * (star c * d * u).re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq, norm_mul, hu, mul_one, re_mul_star_mul_eq]
    linarith
  set r₁ : ℝ := √(‖a‖ ^ 2 + ‖b‖ ^ 2)
  set r₂ : ℝ := √(‖c‖ ^ 2 + ‖d‖ ^ 2)
  have hr₁ : 0 ≤ r₁ := Real.sqrt_nonneg _
  have hr₂ : 0 ≤ r₂ := Real.sqrt_nonneg _
  have hamgm : 2 * √(r₁ * r₂) ≤ r₁ + r₂ := by
    have hsq : 4 * (r₁ * r₂) ≤ (r₁ + r₂) ^ 2 := by nlinarith [sq_nonneg (r₁ - r₂)]
    have h2 : 2 * √(r₁ * r₂) = √(4 * (r₁ * r₂)) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity) (r₁ * r₂),
        Real.sqrt_sq zero_le_two]
    rw [h2]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have hdet_le : ‖A.det‖ ≤ r₁ * r₂ := by
    have hhad := norm_det_le_prod_col_norm Aᵀ
    rw [Matrix.det_transpose, Fin.prod_univ_two] at hhad
    have h0 : ‖WithLp.toLp 2 (fun i ↦ Aᵀ i 0)‖ = r₁ := by
      rw [PiLp.norm_eq_of_L2, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),
        Real.sq_sqrt (by positivity), Fin.sum_univ_two]
      simp [a, b]
    have h1 : ‖WithLp.toLp 2 (fun i ↦ Aᵀ i 1)‖ = r₂ := by
      rw [PiLp.norm_eq_of_L2, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),
        Real.sq_sqrt (by positivity), Fin.sum_univ_two]
      simp [c, d]
    simp only [Matrix.transpose_apply] at h0 h1
    simpa [h0, h1] using hhad
  have hsqrt_det : 2 * √‖A.det‖ ≤ 2 * √(r₁ * r₂) := by
    gcongr
  have hop : ‖a + b * u‖ + ‖c + d * u‖ ≤ ‖Matrix.piLpCLM ℂ ⊤ 1 A‖ := by
    have hAx : ‖Matrix.piLpCLM ℂ ⊤ 1 A x‖ = ‖a + b * u‖ + ‖c + d * u‖ := by
      rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
      simp [Matrix.piLpCLM_apply, x, a, b, c, d]
    have hle := (Matrix.piLpCLM ℂ ⊤ 1 A).le_opNorm x
    rw [hx_norm, mul_one, hAx] at hle
    exact hle
  linarith

/-- Maximal-volume copy of `B_∞^2(ℂ)` inside `B_1^2(ℂ)` (`PaperArxiv.tex`, line 256): any `2 × 2`
complex matrix `A` with `‖Matrix.piLpCLM ℂ ⊤ 1 A‖ ≤ 1` satisfies `‖A.det‖ ≤ 1 / 4`. -/
theorem norm_det_le_quarter_of_opNorm_top_one_le_one (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : ‖Matrix.piLpCLM ℂ ⊤ 1 A‖ ≤ 1) : ‖A.det‖ ≤ 1 / 4 := by
  have hsqrt : √‖A.det‖ ≤ 1 / 2 := by
    linarith [norm_piLpCLM_top_one_ge_two_sqrt_det A]
  have hsq : ‖A.det‖ ≤ (1 / 2 : ℝ) ^ 2 := by
    calc ‖A.det‖ = (√‖A.det‖) ^ 2 := (Real.sq_sqrt (norm_nonneg _)).symm
      _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
  exact hsq.trans_eq (by norm_num)

/-- The standard scaled identity `(1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)` has determinant
modulus `1 / 4`. -/
theorem norm_det_half_one :
    ‖((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det‖ = 1 / 4 := by
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, norm_pow]
  norm_num

/-- The standard scaled identity `(1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)` has
`ℓ_∞^2(ℂ) → ℓ_1^2(ℂ)` operator norm equal to `1`. -/
theorem opNorm_piLpCLM_top_one_half_one :
    ‖Matrix.piLpCLM ℂ ⊤ 1 ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two, one_mul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    have h0 : ‖Matrix.piLpCLM ℂ ⊤ 1 ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) x 0‖ ≤
        (1 / 2 : ℝ) * ‖x‖ := by
      simp only [Matrix.piLpCLM_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, mul_one, mul_zero,
        zero_mul, add_zero, norm_mul, hhalf]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x 0) (by positivity)
    have h1 : ‖Matrix.piLpCLM ℂ ⊤ 1 ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) x 1‖ ≤
        (1 / 2 : ℝ) * ‖x‖ := by
      simp only [Matrix.piLpCLM_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one, mul_zero,
        zero_mul, zero_add, norm_mul, hhalf]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x 1) (by positivity)
    linarith
  · have hlow :=
      norm_piLpCLM_top_one_ge_two_sqrt_det ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    rw [norm_det_half_one, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)] at hlow
    linarith

/-- Joint optimality witness for the `2 × 2` `ℓ_∞ → ℓ_1` volume bound (`PaperArxiv.tex`, line
256): `(1 / 2 : ℂ) • 1` satisfies `‖Matrix.piLpCLM ℂ ⊤ 1 A‖ ≤ 1` and `‖A.det‖ = 1 / 4`. -/
theorem exists_opNorm_top_one_le_one_norm_det_eq_quarter :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ, ‖Matrix.piLpCLM ℂ ⊤ 1 A‖ ≤ 1 ∧ ‖A.det‖ = 1 / 4 :=
  ⟨(1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ),
    opNorm_piLpCLM_top_one_half_one.le, norm_det_half_one⟩

/-! ### Exact two-dimensional complex `ℓ_p`–`ℓ_q` Banach–Mazur distance -/

private lemma continuousLinearEquiv_fin_two_matrices (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (T : PiLp q (fun _ : Fin 2 ↦ ℂ) ≃L[ℂ] PiLp p (fun _ : Fin 2 ↦ ℂ)) :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.piLpCLM ℂ q p A = (T : PiLp q (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp p (fun _ : Fin 2 ↦ ℂ)) ∧
      Matrix.piLpCLM ℂ p q B =
        (T.symm : PiLp p (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp q (fun _ : Fin 2 ↦ ℂ)) ∧
      ‖A.det‖ * ‖B.det‖ = 1 ∧
      0 < ‖(T : PiLp q (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp p (fun _ : Fin 2 ↦ ℂ))‖ := by
  let vq := PiLp.basisFun q ℂ (Fin 2)
  let vp := PiLp.basisFun p ℂ (Fin 2)
  let fT : PiLp q (fun _ : Fin 2 ↦ ℂ) →ₗ[ℂ] PiLp p (fun _ : Fin 2 ↦ ℂ) :=
    (T : PiLp q (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp p (fun _ : Fin 2 ↦ ℂ)).toLinearMap
  let fS : PiLp p (fun _ : Fin 2 ↦ ℂ) →ₗ[ℂ] PiLp q (fun _ : Fin 2 ↦ ℂ) :=
    (T.symm : PiLp p (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp q (fun _ : Fin 2 ↦ ℂ)).toLinearMap
  let A : Matrix (Fin 2) (Fin 2) ℂ := LinearMap.toMatrix vq vp fT
  let B : Matrix (Fin 2) (Fin 2) ℂ := LinearMap.toMatrix vp vq fS
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · ext x i
    have hlin : Matrix.toLpLin q p A x = T x := by
      rw [Matrix.toLpLin_eq_toLin]
      exact congrArg (fun g : PiLp q (fun _ : Fin 2 ↦ ℂ) →ₗ[ℂ] PiLp p (fun _ : Fin 2 ↦ ℂ) ↦ g x)
        (Matrix.toLin_toMatrix vq vp fT)
    simpa [Matrix.piLpCLM_def, Matrix.toLpLin_apply] using
      congrArg (fun z : PiLp p (fun _ : Fin 2 ↦ ℂ) ↦ z i) hlin
  · ext x i
    have hlin : Matrix.toLpLin p q B x = T.symm x := by
      rw [Matrix.toLpLin_eq_toLin]
      exact congrArg (fun g : PiLp p (fun _ : Fin 2 ↦ ℂ) →ₗ[ℂ] PiLp q (fun _ : Fin 2 ↦ ℂ) ↦ g x)
        (Matrix.toLin_toMatrix vp vq fS)
    simpa [Matrix.piLpCLM_def, Matrix.toLpLin_apply] using
      congrArg (fun z : PiLp q (fun _ : Fin 2 ↦ ℂ) ↦ z i) hlin
  · have hAB : A * B = 1 := by
      dsimp [A, B]
      rw [← LinearMap.toMatrix_comp vp vq vp fT fS]
      have hcomp : fT.comp fS = LinearMap.id := by ext x i; simp [fT, fS]
      rw [hcomp, LinearMap.toMatrix_id]
    rw [← norm_mul, ← Matrix.det_mul, hAB, Matrix.det_one, norm_one]
  · have h1 : (1 : ℝ) ≤
        ‖(T.symm : PiLp p (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp q (fun _ : Fin 2 ↦ ℂ))‖ *
          ‖(T : PiLp q (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp p (fun _ : Fin 2 ↦ ℂ))‖ := by
      calc (1 : ℝ) = ‖(T.symm : PiLp p (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp q (fun _ : Fin 2 ↦ ℂ)).comp
              (T : PiLp q (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp p (fun _ : Fin 2 ↦ ℂ))‖ := by simp
        _ ≤ _ := ContinuousLinearMap.opNorm_comp_le _ _
    by_contra! hle
    have h0 : ‖(T : PiLp q (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp p (fun _ : Fin 2 ↦ ℂ))‖ = 0 :=
      le_antisymm hle (norm_nonneg _)
    rw [h0, mul_zero] at h1
    linarith

private lemma rpow_sub_half_le_norm_mul_norm_symm_fin_two (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hq2 : q ≤ 2) (h2p : 2 ≤ p)
    (T : PiLp q (fun _ : Fin 2 ↦ ℂ) ≃L[ℂ] PiLp p (fun _ : Fin 2 ↦ ℂ)) :
    (2 : ℝ) ^ ((q⁻¹).toReal - 1 / 2) ≤
      ‖(T : PiLp q (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp p (fun _ : Fin 2 ↦ ℂ))‖ *
        ‖(T.symm : PiLp p (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp q (fun _ : Fin 2 ↦ ℂ))‖ := by
  obtain ⟨A, B, hTA, hTB, hdet_prod, hM_pos⟩ := continuousLinearEquiv_fin_two_matrices p q T
  have h2inv : ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by norm_num
  have hnorm_id_p2 : ‖PiLp.idCLM ℂ (Fin 2) p 2‖ = (2 : ℝ) ^ (1 / 2 - (p⁻¹).toReal) := by
    rcases eq_or_lt_of_le h2p with rfl | h2p_lt
    · rw [PiLp.norm_idCLM_of_le le_rfl]; simp
    · rw [PiLp.norm_idCLM_of_lt h2p_lt, Fintype.card_fin, Nat.cast_ofNat, h2inv]
  have hnorm_id_top_p : ‖PiLp.idCLM ℂ (Fin 2) ⊤ p‖ = (2 : ℝ) ^ (p⁻¹).toReal := by
    rcases eq_or_lt_of_le (le_top : p ≤ ∞) with rfl | hp_lt
    · rw [PiLp.norm_idCLM_of_le le_rfl]; simp
    · rw [PiLp.norm_idCLM_of_lt hp_lt, Fintype.card_fin, Nat.cast_ofNat]; simp
  have hnorm_id_q_1 : ‖PiLp.idCLM ℂ (Fin 2) q 1‖ = (2 : ℝ) ^ (1 - (q⁻¹).toReal) := by
    rcases eq_or_lt_of_le (Fact.out : 1 ≤ q) with hq1 | h1q_lt
    · have hq1' : q = 1 := hq1.symm
      subst hq1'
      rw [PiLp.norm_idCLM_of_le le_rfl]; simp
    · rw [PiLp.norm_idCLM_of_lt h1q_lt, Fintype.card_fin, Nat.cast_ofNat]; simp
  have hcolA (j : Fin 2) :
      ‖WithLp.toLp 2 (fun i ↦ A i j)‖ ≤
        (2 : ℝ) ^ (1 / 2 - (p⁻¹).toReal) *
          ‖(T : PiLp q (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp p (fun _ : Fin 2 ↦ ℂ))‖ := by
    let ej : PiLp q (fun _ : Fin 2 ↦ ℂ) := PiLp.single q j 1
    have hej : ‖ej‖ = 1 := by simp [ej]
    have hAej : Matrix.piLpCLM ℂ q p A ej = WithLp.toLp p (fun i ↦ A i j) := by
      ext i
      simp [Matrix.piLpCLM_apply, ej]
    have hcol_p : ‖WithLp.toLp p (fun i ↦ A i j)‖ ≤
        ‖(T : PiLp q (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp p (fun _ : Fin 2 ↦ ℂ))‖ := by
      rw [← hAej, hTA]
      calc ‖T ej‖ ≤ ‖(T : PiLp q (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp p (fun _ : Fin 2 ↦ ℂ))‖ * ‖ej‖ :=
            (T : PiLp q (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp p (fun _ : Fin 2 ↦ ℂ)).le_opNorm ej
        _ = ‖(T : PiLp q (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp p (fun _ : Fin 2 ↦ ℂ))‖ := by
            rw [hej, mul_one]
    have hid_eq : PiLp.idCLM ℂ (Fin 2) p 2 (WithLp.toLp p (fun i ↦ A i j)) =
        WithLp.toLp 2 (fun i ↦ A i j) := by
      ext i; simp
    rw [← hid_eq]
    calc ‖PiLp.idCLM ℂ (Fin 2) p 2 (WithLp.toLp p (fun i ↦ A i j))‖
        ≤ ‖PiLp.idCLM ℂ (Fin 2) p 2‖ * ‖WithLp.toLp p (fun i ↦ A i j)‖ :=
          (PiLp.idCLM ℂ (Fin 2) p 2).le_opNorm _
      _ ≤ (2 : ℝ) ^ (1 / 2 - (p⁻¹).toReal) *
            ‖(T : PiLp q (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp p (fun _ : Fin 2 ↦ ℂ))‖ := by
          rw [hnorm_id_p2]; gcongr
  have hdetA : √‖A.det‖ ≤
      (2 : ℝ) ^ (1 / 2 - (p⁻¹).toReal) *
        ‖(T : PiLp q (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp p (fun _ : Fin 2 ↦ ℂ))‖ := by
    have hhad := norm_det_le_prod_col_norm A
    rw [Fin.prod_univ_two] at hhad
    have hsq : ‖A.det‖ ≤
        ((2 : ℝ) ^ (1 / 2 - (p⁻¹).toReal) *
          ‖(T : PiLp q (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp p (fun _ : Fin 2 ↦ ℂ))‖) ^ 2 := by
      calc ‖A.det‖ ≤ ‖WithLp.toLp 2 (fun i ↦ A i 0)‖ * ‖WithLp.toLp 2 (fun i ↦ A i 1)‖ := hhad
        _ ≤ _ := mul_le_mul (hcolA 0) (hcolA 1) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have hsqrt_detA_pos : 0 < √‖A.det‖ := by
    rw [Real.sqrt_pos]
    by_contra! hle
    have h0 : ‖A.det‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0, zero_mul] at hdet_prod
    linarith
  have hdetB : (2 : ℝ) ^ ((p⁻¹).toReal - 1 / 2) *
      ‖(T : PiLp q (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp p (fun _ : Fin 2 ↦ ℂ))‖⁻¹ ≤ √‖B.det‖ := by
    have hprod_sqrt : √‖A.det‖ * √‖B.det‖ = 1 := by
      rw [← Real.sqrt_mul (norm_nonneg _), hdet_prod, Real.sqrt_one]
    have hinv : √‖B.det‖ = (√‖A.det‖)⁻¹ := eq_inv_of_mul_eq_one_right hprod_sqrt
    rw [hinv]
    calc (2 : ℝ) ^ ((p⁻¹).toReal - 1 / 2) *
          ‖(T : PiLp q (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp p (fun _ : Fin 2 ↦ ℂ))‖⁻¹
        = ((2 : ℝ) ^ (1 / 2 - (p⁻¹).toReal) *
            ‖(T : PiLp q (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp p (fun _ : Fin 2 ↦ ℂ))‖)⁻¹ := by
          rw [mul_inv, ← Real.rpow_neg zero_le_two, neg_sub]
      _ ≤ (√‖A.det‖)⁻¹ := inv_anti₀ hsqrt_detA_pos hdetA
  have hB_low : (2 : ℝ) ^ (1 / 2 + (p⁻¹).toReal) *
      ‖(T : PiLp q (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp p (fun _ : Fin 2 ↦ ℂ))‖⁻¹ ≤
      ‖Matrix.piLpCLM ℂ ⊤ 1 B‖ := by
    have hvol := norm_piLpCLM_top_one_ge_two_sqrt_det B
    calc (2 : ℝ) ^ (1 / 2 + (p⁻¹).toReal) *
          ‖(T : PiLp q (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp p (fun _ : Fin 2 ↦ ℂ))‖⁻¹
        = 2 * ((2 : ℝ) ^ ((p⁻¹).toReal - 1 / 2) *
            ‖(T : PiLp q (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp p (fun _ : Fin 2 ↦ ℂ))‖⁻¹) := by
          rw [← mul_assoc, show (2 : ℝ) * (2 : ℝ) ^ ((p⁻¹).toReal - 1 / 2) =
              (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((p⁻¹).toReal - 1 / 2) by simp,
            ← Real.rpow_add zero_lt_two]
          congr 2; ring
      _ ≤ 2 * √‖B.det‖ := by gcongr
      _ ≤ ‖Matrix.piLpCLM ℂ ⊤ 1 B‖ := hvol
  have hB_fact : Matrix.piLpCLM ℂ ⊤ 1 B =
      (PiLp.idCLM ℂ (Fin 2) q 1).comp
        ((Matrix.piLpCLM ℂ p q B).comp (PiLp.idCLM ℂ (Fin 2) ⊤ p)) := by
    ext x i
    simp [Matrix.piLpCLM_apply]
  have hB_up : ‖Matrix.piLpCLM ℂ ⊤ 1 B‖ ≤
      (2 : ℝ) ^ (1 - (q⁻¹).toReal + (p⁻¹).toReal) *
        ‖(T.symm : PiLp p (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp q (fun _ : Fin 2 ↦ ℂ))‖ := by
    rw [hB_fact]
    calc ‖(PiLp.idCLM ℂ (Fin 2) q 1).comp
            ((Matrix.piLpCLM ℂ p q B).comp (PiLp.idCLM ℂ (Fin 2) ⊤ p))‖
        ≤ ‖PiLp.idCLM ℂ (Fin 2) q 1‖ *
            ‖(Matrix.piLpCLM ℂ p q B).comp (PiLp.idCLM ℂ (Fin 2) ⊤ p)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖PiLp.idCLM ℂ (Fin 2) q 1‖ *
            (‖Matrix.piLpCLM ℂ p q B‖ * ‖PiLp.idCLM ℂ (Fin 2) ⊤ p‖) := by
          gcongr
          exact ContinuousLinearMap.opNorm_comp_le _ _
      _ = (2 : ℝ) ^ (1 - (q⁻¹).toReal) *
            (‖(T.symm : PiLp p (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp q (fun _ : Fin 2 ↦ ℂ))‖ *
              (2 : ℝ) ^ (p⁻¹).toReal) := by
          rw [hnorm_id_q_1, hnorm_id_top_p, hTB]
      _ = (2 : ℝ) ^ (1 - (q⁻¹).toReal + (p⁻¹).toReal) *
            ‖(T.symm : PiLp p (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp q (fun _ : Fin 2 ↦ ℂ))‖ := by
          rw [mul_left_comm, ← Real.rpow_add zero_lt_two, mul_comm]
  have hcomb : (2 : ℝ) ^ (1 / 2 + (p⁻¹).toReal) ≤
      (2 : ℝ) ^ (1 - (q⁻¹).toReal + (p⁻¹).toReal) *
        (‖(T : PiLp q (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp p (fun _ : Fin 2 ↦ ℂ))‖ *
          ‖(T.symm : PiLp p (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp q (fun _ : Fin 2 ↦ ℂ))‖) := by
    have hmul := mul_le_mul_of_nonneg_right (hB_low.trans hB_up) hM_pos.le
    rw [mul_assoc, inv_mul_cancel₀ hM_pos.ne', mul_one] at hmul
    calc (2 : ℝ) ^ (1 / 2 + (p⁻¹).toReal) ≤ _ := hmul
      _ = _ := by ring
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (1 - (q⁻¹).toReal + (p⁻¹).toReal) := by positivity
  calc (2 : ℝ) ^ ((q⁻¹).toReal - 1 / 2)
      = (2 : ℝ) ^ (1 / 2 + (p⁻¹).toReal) / (2 : ℝ) ^ (1 - (q⁻¹).toReal + (p⁻¹).toReal) := by
        rw [← Real.rpow_sub zero_lt_two]
        congr 1; ring
    _ ≤ ‖(T : PiLp q (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp p (fun _ : Fin 2 ↦ ℂ))‖ *
          ‖(T.symm : PiLp p (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp q (fun _ : Fin 2 ↦ ℂ))‖ :=
        (div_le_iff₀' hpow_pos).mpr hcomb

/-- Unconditional verification of the complex `ℓ_p`–`ℓ_q` Banach–Mazur conjecture at dimension
`2`: for all `1 ≤ q ≤ 2 ≤ p ≤ ∞`,
`d_BM(ℓ_p^2(ℂ), ℓ_q^2(ℂ)) = 2 ^ max (1 / 2 - (p⁻¹).toReal) ((q⁻¹).toReal - 1 / 2)`. -/
theorem complexBanachMazurLpLqConjectureAt_two :
    TauCeti.ComplexBanachMazurLpLqConjectureAt 2 := by
  rw [TauCeti.complexBanachMazurLpLqConjectureAt_iff]
  intro _ p q _ _ hq2 h2p
  refine le_antisymm (TauCeti.banachMazurDist_complex_piLp_le 2 (by decide) p q hq2 h2p) ?_
  by_cases hmax : 1 / 2 - (p⁻¹).toReal ≤ (q⁻¹).toReal - 1 / 2
  · rw [max_eq_right hmax, TauCeti.banachMazurDist_comm]
    have hne : Nonempty (PiLp q (fun _ : Fin 2 ↦ ℂ) ≃L[ℂ] PiLp p (fun _ : Fin 2 ↦ ℂ)) :=
      ⟨PiLp.idCLE ℂ (Fin 2) q p⟩
    rw [TauCeti.le_banachMazurDist_iff]
    exact fun T ↦ rpow_sub_half_le_norm_mul_norm_symm_fin_two p q hq2 h2p T
  · have hmax' : (q⁻¹).toReal - 1 / 2 ≤ 1 / 2 - (p⁻¹).toReal := le_of_not_ge hmax
    rw [max_eq_left hmax']
    let p' := p.conjExponent
    let q' := q.conjExponent
    have hpp' : p.HolderConjugate p' := ENNReal.HolderConjugate.conjExponent Fact.out
    have hqq' : q.HolderConjugate q' := ENNReal.HolderConjugate.conjExponent Fact.out
    have hp'_fact : Fact (1 ≤ p') := ⟨ENNReal.HolderConjugate.one_le p' p⟩
    have hq'_fact : Fact (1 ≤ q') := ⟨ENNReal.HolderConjugate.one_le q' q⟩
    have hp'_le2 : p' ≤ 2 := by
      have hconj := ENNReal.HolderConjugate.inv_add_inv_eq_one p p'
      have h2 : p'⁻¹ = 1 - p⁻¹ :=
        (ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le Fact.out).ne')
          (add_comm p⁻¹ p'⁻¹ ▸ hconj).symm).symm
      have h2_le : (2 : ℝ≥0∞)⁻¹ ≤ p'⁻¹ := by
        rw [h2]
        refine ENNReal.le_sub_of_add_le_left
          (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le Fact.out).ne') ?_
        have hadd : p⁻¹ + (2 : ℝ≥0∞)⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ :=
          add_le_add (ENNReal.inv_le_inv.2 h2p) le_rfl
        exact hadd.trans_eq (ENNReal.HolderConjugate.inv_add_inv_eq_one 2 2)
      exact ENNReal.inv_le_inv.1 h2_le
    have h2_leq' : 2 ≤ q' := by
      have hconj := ENNReal.HolderConjugate.inv_add_inv_eq_one q q'
      have h2 : q'⁻¹ = 1 - q⁻¹ :=
        (ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le Fact.out).ne')
          (add_comm q⁻¹ q'⁻¹ ▸ hconj).symm).symm
      have h2_le : q'⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := by
        rw [h2]
        refine tsub_le_iff_left.mpr ?_
        have hhalf : (1 : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ :=
          (ENNReal.HolderConjugate.inv_add_inv_eq_one 2 2).symm
        rw [hhalf]
        exact add_le_add (ENNReal.inv_le_inv.2 hq2) le_rfl
      exact ENNReal.inv_le_inv.1 h2_le
    have hinv_p : (p'⁻¹).toReal + (p⁻¹).toReal = 1 := by
      rw [← ENNReal.toReal_add (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le Fact.out).ne')
          (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le Fact.out).ne'),
        ENNReal.HolderConjugate.inv_add_inv_eq_one p' p]
      simp
    have hexp : 1 / 2 - (p⁻¹).toReal = (p'⁻¹).toReal - 1 / 2 := by linarith
    rw [hexp, TauCeti.banachMazurDist_piLp_conj ℂ p p' q q']
    have hne : Nonempty (PiLp p' (fun _ : Fin 2 ↦ ℂ) ≃L[ℂ] PiLp q' (fun _ : Fin 2 ↦ ℂ)) :=
      ⟨PiLp.idCLE ℂ (Fin 2) p' q'⟩
    rw [TauCeti.le_banachMazurDist_iff]
    exact fun T ↦ rpow_sub_half_le_norm_mul_norm_symm_fin_two q' p' hp'_le2 h2_leq' T

/-- Unconditional verification of the complex `ℓ_1`–`ℓ_∞` Banach–Mazur conjecture at dimension
`2`: `d_BM(ℓ_1^2(ℂ), ℓ_∞^2(ℂ)) = √2`. -/
theorem complexBanachMazurL1LInfConjectureAt_two :
    TauCeti.ComplexBanachMazurL1LInfConjectureAt 2 :=
  complexBanachMazurLpLqConjectureAt_two.toL1LInf

end Papers.arxiv_2602_12868
