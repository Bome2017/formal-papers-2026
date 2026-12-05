module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabadwip Sarkar, Pradip Das, "Hankel,
   Toeplitz, Hermitian--Toeplitz Determinants and the Zalcman Functional for a Class of
   Biholomorphic Mappings on Complex Banach Spaces", arXiv:2607.12511,
   https://arxiv.org/abs/2607.12511. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12511.CaratheodoryCoeffs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# One-Dimensional Sharp Determinant and Zalcman Bounds for Ozaki Close-to-Convex Functions

This module formalizes the one-dimensional sharp determinant and generalized Zalcman bounds
cited from Allu, Lecko, and Thomas (`\cite{ALT2022}`) in Sarkar and Das (`arXiv:2607.12511`),
together with explicit one-dimensional extremal witnesses in `IsOzakiCloseToConvex lam` and
`Complex.IsSchlicht`, proved completely under standard Lean axioms.

## Main declarations

* `theoremA_hankel`, `theoremA_hankel_sharp`: Theorem A (`\cite[Theorem 3.1]{ALT2022}`),
  the sharp bound $|H_2(2)(f)| \le \frac{(1+2\lambda)^2(17-10\lambda)}{192(3-2\lambda)}$
  attained by `ozakiQuadExtremal lam (Real.sqrt (2 / (3 - 2 * lam)))`.
* `theoremB_toeplitz_one`, `theoremB_toeplitz_one_sharp`: Theorem B (`\cite[Theorem 4.2]{ALT2022}`),
  the sharp bound $|T_3(1)(f)| \le \frac{(4+3\lambda+2\lambda^2)(7+6\lambda+8\lambda^2)}{18}$
  attained by `ozakiLinearExtremal lam Complex.I`.
* `theoremC_toeplitz_two`, `theoremC_toeplitz_two_sharp`: Theorem C (`\cite[Theorem 4.3]{ALT2022}`),
  the sharp bound
  $|T_3(2)(f)| \le \frac{(1+2\lambda)^3(9+5\lambda+2\lambda^2)(25+17\lambda+10\lambda^2)}{864}$
  attained by `ozakiLinearExtremal lam Complex.I`.
* `theoremD_hermitian_toeplitz_im`, `theoremD_hermitian_toeplitz`,
  `theoremD_hermitian_toeplitz_upper_sharp_case1`, `theoremD_hermitian_toeplitz_upper_sharp_case2`,
  `theoremD_hermitian_toeplitz_lower_sharp`: Theorem D (`\cite[Theorem 5.1]{ALT2022}`), realness
  and sharp lower and upper bounds for $T_{3,1}(f)$.
* `theoremE_zalcman`, `theoremE_zalcman_sharp`: Theorem E (`\cite[Theorem 6.1]{ALT2022}`),
  the sharp bound $|J_{2,3}(f)| \le \frac{(1+2\lambda)(7+2\lambda)^{3/2}}{36\sqrt{3(9-4\lambda^2)}}$
  attained by `ozakiQuadExtremal lam (2 * Real.sqrt ((2 * lam + 7) / (3 * (9 - 4 * lam ^ 2))))`.
-/

@[expose] public section

open scoped ComplexConjugate

namespace Papers.arxiv_2607_12511

/-! ### Private Carathéodory rotation and algebraic helpers -/

section Helpers

private lemma exists_caratheodory_rotate_real_p1 {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) :
    ∃ (q : ℂ → ℂ) (u : ℂ) (c : ℝ),
      Complex.IsNormalizedCaratheodory q ∧
      ‖u‖ = 1 ∧
      0 ≤ c ∧ c ≤ 2 ∧
      taylorCoeff q 1 = (c : ℂ) ∧
      ∀ k : ℕ, taylorCoeff q k = u ^ k * taylorCoeff p k := by
  set p₁ := taylorCoeff p 1
  have hp1_le : ‖p₁‖ ≤ 2 := (exists_caratheodory_coeff_param hp).1
  by_cases hp1_zero : p₁ = 0
  · obtain ⟨hq, hrot⟩ := isNormalizedCaratheodory_rotate hp 0
    refine ⟨fun z ↦ p (Complex.exp ((0 : ℝ) * Complex.I) * z), 1, 0, hq, norm_one, le_rfl,
      by norm_num, ?_, fun k ↦ ?_⟩
    · rw [hrot 1]; simp [p₁, hp1_zero]
    · rw [hrot k]; simp
  · set θ : ℝ := -Complex.arg p₁
    set u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    set q : ℂ → ℂ := fun z ↦ p (Complex.exp ((θ : ℂ) * Complex.I) * z)
    obtain ⟨hq, hrot⟩ := isNormalizedCaratheodory_rotate hp θ
    have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hrot_pow : ∀ k : ℕ, taylorCoeff q k = u ^ k * taylorCoeff p k := fun k ↦ by
      rw [hrot k]
      congr 1
      dsimp only [u]
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    refine ⟨q, u, ‖p₁‖, hq, hu_norm, norm_nonneg p₁, hp1_le, ?_, hrot_pow⟩
    rw [hrot_pow 1, pow_one]
    have hpolar := Complex.norm_mul_exp_arg_mul_I p₁
    calc u * p₁
        = Complex.exp (-(Complex.arg p₁ : ℂ) * Complex.I) *
            ((‖p₁‖ : ℂ) * Complex.exp ((Complex.arg p₁ : ℂ) * Complex.I)) := by
          rw [hpolar]; simp [u, θ]
      _ = (‖p₁‖ : ℂ) * (Complex.exp (-(Complex.arg p₁ : ℂ) * Complex.I) *
            Complex.exp ((Complex.arg p₁ : ℂ) * Complex.I)) := by ring
      _ = (‖p₁‖ : ℂ) * Complex.exp 0 := by
          rw [← Complex.exp_add]; congr 2; ring
      _ = (‖p₁‖ : ℂ) := by simp

private lemma norm_ofReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) : ‖(x : ℂ)‖ = x := by
  rw [Complex.norm_real, Real.norm_of_nonneg hx]

private lemma norm_ofReal_of_nonpos {x : ℝ} (hx : x ≤ 0) : ‖(x : ℂ)‖ = -x := by
  rw [Complex.norm_real, Real.norm_of_nonpos hx]

end Helpers

/-! ### Theorem A: Second Hankel determinant $H_2(2)(f)$ -/

section TheoremA

/-- **Theorem A (`\cite[Theorem 3.1]{ALT2022}`).** For $f \in \mathcal{F}_O(\lambda)$ with
$1/2 \le \lambda \le 1$,
$\lvert H_2(2)(f) \rvert \le \frac{(1 + 2\lambda)^2 (17 - 10\lambda)}{192 (3 - 2\lambda)}$. -/
theorem theoremA_hankel {lam : ℝ} {f : ℂ → ℂ} (hf : IsOzakiCloseToConvex lam f) :
    ‖funcHankelDet f 2 2‖ ≤ (1 + 2 * lam) ^ 2 * (17 - 10 * lam) / (192 * (3 - 2 * lam)) := by
  have hlam1 : 1 / 2 ≤ lam := hf.1
  have hlam2 : lam ≤ 1 := hf.2.1
  obtain ⟨p, hp, hdet⟩ := exists_caratheodory_funcHankelDet_two_two hf
  obtain ⟨q, u, c, hq, hu_norm, hc0, hc2, hq1_eq, hrot⟩ := exists_caratheodory_rotate_real_p1 hp
  set s : ℝ := 1 + 2 * lam
  have hs2 : 2 ≤ s := by dsimp [s]; linarith
  have hs3 : s ≤ 3 := by dsimp [s]; linarith
  have hs4 : 0 < 4 - s := by linarith
  set sc : ℂ := (s : ℂ)
  have hrot_det :
      -(sc ^ 4 / 2304 * taylorCoeff q 1 ^ 4) +
        sc ^ 3 / 1152 * taylorCoeff q 1 ^ 2 * taylorCoeff q 2 -
        sc ^ 2 / 144 * taylorCoeff q 2 ^ 2 +
        sc ^ 2 / 96 * taylorCoeff q 1 * taylorCoeff q 3 =
      u ^ 4 * funcHankelDet f 2 2 := by
    rw [hdet, hrot 1, hrot 2, hrot 3]
    ring
  have hnorm_eq : ‖funcHankelDet f 2 2‖ =
      ‖-(sc ^ 4 / 2304 * taylorCoeff q 1 ^ 4) +
        sc ^ 3 / 1152 * taylorCoeff q 1 ^ 2 * taylorCoeff q 2 -
        sc ^ 2 / 144 * taylorCoeff q 2 ^ 2 +
        sc ^ 2 / 96 * taylorCoeff q 1 * taylorCoeff q 3‖ := by
    rw [hrot_det, norm_mul, norm_pow, hu_norm, one_pow, one_mul]
  obtain ⟨_, x, y, hx1, hy1, hq2_eq, hq3_eq⟩ := exists_caratheodory_coeff_param hq
  have hnorm_q1 : ‖taylorCoeff q 1‖ = c := by rw [hq1_eq, norm_ofReal_of_nonneg hc0]
  have hconj_q1 : starRingEnd ℂ (taylorCoeff q 1) = (c : ℂ) := by
    rw [hq1_eq, Complex.conj_ofReal]
  set X : ℝ := 4 - c ^ 2
  have hX0 : 0 ≤ X := by dsimp [X]; nlinarith
  have hq2_val : taylorCoeff q 2 = ((c : ℂ) ^ 2 + (X : ℂ) * x) / 2 := by
    rw [hq1_eq] at hq2_eq
    simp only [norm_ofReal_of_nonneg hc0] at hq2_eq
    linear_combination (1 / 2 : ℂ) * hq2_eq
  have hq3_val : taylorCoeff q 3 =
      ((c : ℂ) ^ 3 + 2 * (X : ℂ) * (c : ℂ) * x - (X : ℂ) * (c : ℂ) * x ^ 2 +
        2 * (X : ℂ) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * y) / 4 := by
    rw [hq1_eq] at hq3_eq
    simp only [norm_ofReal_of_nonneg hc0, Complex.conj_ofReal] at hq3_eq
    linear_combination (1 / 4 : ℂ) * hq3_eq
  set r : ℝ := ‖x‖
  have hr0 : 0 ≤ r := norm_nonneg x
  have h1r2 : 0 ≤ 1 - r ^ 2 := by nlinarith
  set hA : ℝ := -((s - 2) * (s + 1) * c ^ 4)
  set hB : ℝ := (s + 4) * c ^ 2 * X
  set hC : ℝ := -(2 * (8 + c ^ 2) * X)
  set hD : ℝ := 12 * c * X * (1 - r ^ 2)
  have hexpand :
      -(sc ^ 4 / 2304 * taylorCoeff q 1 ^ 4) +
        sc ^ 3 / 1152 * taylorCoeff q 1 ^ 2 * taylorCoeff q 2 -
        sc ^ 2 / 144 * taylorCoeff q 2 ^ 2 +
        sc ^ 2 / 96 * taylorCoeff q 1 * taylorCoeff q 3 =
      (sc ^ 2 / 2304) *
        ((hA : ℂ) + (hB : ℂ) * x + (hC : ℂ) * x ^ 2 + (hD : ℂ) * y) := by
    rw [hq1_eq, hq2_val, hq3_val]
    dsimp only [hA, hB, hC, hD, X, sc, r]
    push_cast
    ring
  have hA_le : hA ≤ 0 := by
    have hs2' : 0 ≤ s - 2 := by linarith
    have hpos : 0 ≤ (s - 2) * (s + 1) * c ^ 4 := by positivity
    dsimp [hA]; linarith
  have hB_ge : 0 ≤ hB := by dsimp [hB]; positivity
  have hC_le : hC ≤ 0 := by dsimp [hC]; nlinarith [sq_nonneg c]
  have hD_ge : 0 ≤ hD := by dsimp [hD]; positivity
  have htri : ‖(hA : ℂ) + (hB : ℂ) * x + (hC : ℂ) * x ^ 2 + (hD : ℂ) * y‖ ≤
      (s - 2) * (s + 1) * c ^ 4 + (s + 4) * c ^ 2 * X * r +
        2 * (8 + c ^ 2) * X * r ^ 2 + 12 * c * X * (1 - r ^ 2) := by
    calc ‖(hA : ℂ) + (hB : ℂ) * x + (hC : ℂ) * x ^ 2 + (hD : ℂ) * y‖
        ≤ ‖(hA : ℂ) + (hB : ℂ) * x + (hC : ℂ) * x ^ 2‖ + ‖(hD : ℂ) * y‖ := norm_add_le _ _
      _ ≤ ‖(hA : ℂ) + (hB : ℂ) * x‖ + ‖(hC : ℂ) * x ^ 2‖ + ‖(hD : ℂ)‖ * ‖y‖ := by
          rw [norm_mul]; gcongr; exact norm_add_le _ _
      _ ≤ ‖(hA : ℂ)‖ + ‖(hB : ℂ) * x‖ + ‖(hC : ℂ)‖ * ‖x ^ 2‖ + ‖(hD : ℂ)‖ * 1 := by
          rw [norm_mul]; gcongr; exact norm_add_le _ _
      _ = -hA + hB * r + (-hC) * r ^ 2 + hD := by
          rw [norm_mul, norm_pow, norm_ofReal_of_nonpos hA_le, norm_ofReal_of_nonneg hB_ge,
            norm_ofReal_of_nonpos hC_le, norm_ofReal_of_nonneg hD_ge, mul_one]
      _ = (s - 2) * (s + 1) * c ^ 4 + (s + 4) * c ^ 2 * X * r +
            2 * (8 + c ^ 2) * X * r ^ 2 + 12 * c * X * (1 - r ^ 2) := by
          dsimp [hA, hB, hC, hD]; ring
  have hstep_r :
      (s - 2) * (s + 1) * c ^ 4 + (s + 4) * c ^ 2 * X * r +
        2 * (8 + c ^ 2) * X * r ^ 2 + 12 * c * X * (1 - r ^ 2) ≤
      (s - 2) * (s + 1) * c ^ 4 + (s + 4) * c ^ 2 * X + 2 * (8 + c ^ 2) * X := by
    have hdiff :
        ((s - 2) * (s + 1) * c ^ 4 + (s + 4) * c ^ 2 * X + 2 * (8 + c ^ 2) * X) -
          ((s - 2) * (s + 1) * c ^ 4 + (s + 4) * c ^ 2 * X * r +
            2 * (8 + c ^ 2) * X * r ^ 2 + 12 * c * X * (1 - r ^ 2)) =
        (1 - r) * X * ((s + 4) * c ^ 2 + 2 * (2 - c) * (4 - c) * (1 + r)) := by ring
    have hpos1 : 0 ≤ 1 - r := by linarith
    have hpos2 : 0 ≤ (s + 4) * c ^ 2 + 2 * (2 - c) * (4 - c) * (1 + r) := by
      have : 0 ≤ 2 * (2 - c) * (4 - c) * (1 + r) := by nlinarith
      positivity
    have hprod : 0 ≤ (1 - r) * X * ((s + 4) * c ^ 2 + 2 * (2 - c) * (4 - c) * (1 + r)) := by
      positivity
    linarith
  have hstep_c :
      (s - 2) * (s + 1) * c ^ 4 + (s + 4) * c ^ 2 * X + 2 * (8 + c ^ 2) * X ≤
      12 * (22 - 5 * s) / (4 - s) := by
    rw [le_div_iff₀ hs4]
    have hsq : 12 * (22 - 5 * s) -
        ((s - 2) * (s + 1) * c ^ 4 + (s + 4) * c ^ 2 * X + 2 * (8 + c ^ 2) * X) * (4 - s) =
        ((4 - s) * c ^ 2 - 2) ^ 2 * (s + 2) := by
      dsimp [X]; ring
    have hnonneg : 0 ≤ ((4 - s) * c ^ 2 - 2) ^ 2 * (s + 2) := by
      have : 0 ≤ s + 2 := by linarith
      positivity
    linarith
  have hsc_norm : ‖sc ^ 2 / 2304‖ = s ^ 2 / 2304 := by
    have hreal : sc ^ 2 / 2304 = ((s ^ 2 / 2304 : ℝ) : ℂ) := by dsimp [sc]; push_cast; ring
    rw [hreal, norm_ofReal_of_nonneg (by positivity)]
  rw [hnorm_eq, hexpand, norm_mul, hsc_norm]
  have htarget : (s ^ 2 / 2304) * (12 * (22 - 5 * s) / (4 - s)) =
      (1 + 2 * lam) ^ 2 * (17 - 10 * lam) / (192 * (3 - 2 * lam)) := by
    dsimp [s]; field_simp; ring
  calc (s ^ 2 / 2304) * ‖(hA : ℂ) + (hB : ℂ) * x + (hC : ℂ) * x ^ 2 + (hD : ℂ) * y‖
      ≤ (s ^ 2 / 2304) * (12 * (22 - 5 * s) / (4 - s)) := by
        gcongr; linarith
    _ = (1 + 2 * lam) ^ 2 * (17 - 10 * lam) / (192 * (3 - 2 * lam)) := htarget

/-- Sharpness of Theorem A (`\cite[Theorem 3.1]{ALT2022}`): for $1/2 \le \lambda \le 1$, the
quadratic extremal mapping `ozakiQuadExtremal lam (Real.sqrt (2 / (3 - 2 * lam)))` belongs to
`IsOzakiCloseToConvex lam` and `Complex.IsSchlicht`, and attains equality in `theoremA_hankel`. -/
theorem theoremA_hankel_sharp {lam : ℝ} (hlam1 : 1 / 2 ≤ lam) (hlam2 : lam ≤ 1) :
    let t₀ : ℝ := Real.sqrt (2 / (3 - 2 * lam))
    let f : ℂ → ℂ := ozakiQuadExtremal lam t₀
    |t₀| ≤ 2 ∧
      IsOzakiCloseToConvex lam f ∧
      Complex.IsSchlicht f ∧
      ‖funcHankelDet f 2 2‖ = (1 + 2 * lam) ^ 2 * (17 - 10 * lam) / (192 * (3 - 2 * lam)) := by
  intro t₀ f
  have hden_pos : 0 < 3 - 2 * lam := by linarith
  have hrad_nonneg : 0 ≤ 2 / (3 - 2 * lam) := by positivity
  have ht₀_nonneg : 0 ≤ t₀ := Real.sqrt_nonneg _
  have ht₀_sq : t₀ ^ 2 = 2 / (3 - 2 * lam) := Real.sq_sqrt hrad_nonneg
  have ht₀_le : |t₀| ≤ 2 := by
    rw [abs_of_nonneg ht₀_nonneg]
    have hle4 : t₀ ^ 2 ≤ 2 ^ 2 := by
      rw [ht₀_sq, div_le_iff₀ hden_pos]
      linarith
    nlinarith
  refine ⟨ht₀_le, ozakiQuadExtremal_isOzakiCloseToConvex hlam1 hlam2 ht₀_le,
    ozakiQuadExtremal_isSchlicht hlam1 hlam2 ht₀_le, ?_⟩
  obtain ⟨ha2, ha3, ha4⟩ := ozakiQuadExtremal_taylorCoeff lam ht₀_le
  have hdet_eq : funcHankelDet f 2 2 =
      ((-(1 + 2 * lam) ^ 2 * (17 - 10 * lam) / (192 * (3 - 2 * lam)) : ℝ) : ℂ) := by
    change hankelDet (taylorCoeff f) 2 2 = _
    rw [hankelDet_two_two_eq, ha2, ha3, ha4]
    set t : ℂ := (t₀ : ℂ)
    set s : ℂ := ((1 + 2 * lam : ℝ) : ℂ)
    set a : ℂ := ((3 + 2 * lam : ℝ) : ℂ)
    set b : ℂ := ((5 + 2 * lam : ℝ) : ℂ)
    have ht_sq : t ^ 2 = ((2 / (3 - 2 * lam) : ℝ) : ℂ) := by
      dsimp [t]; rw [← Complex.ofReal_pow, ht₀_sq]
    have hfactor :
        (s * t / 4) * (s * t * (a * b * t ^ 2 - 12 * a) / 192) -
          (s * (a * t ^ 2 - 4) / 24) ^ 2 =
        s ^ 2 / 2304 * (3 * t ^ 2 * (a * b * t ^ 2 - 12 * a) - 4 * (a * t ^ 2 - 4) ^ 2) := by ring
    rw [hfactor, ht_sq]
    have hden_c : (3 - 2 * (lam : ℂ)) ≠ 0 := by exact_mod_cast hden_pos.ne'
    dsimp [t, s, a, b]; push_cast; field_simp [hden_c]; ring
  have hnonpos : -(1 + 2 * lam) ^ 2 * (17 - 10 * lam) / (192 * (3 - 2 * lam)) ≤ 0 := by
    have : 0 ≤ (1 + 2 * lam) ^ 2 * (17 - 10 * lam) / (192 * (3 - 2 * lam)) :=
      div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith)
    linarith [show -(1 + 2 * lam) ^ 2 * (17 - 10 * lam) / (192 * (3 - 2 * lam)) =
      -((1 + 2 * lam) ^ 2 * (17 - 10 * lam) / (192 * (3 - 2 * lam))) by ring]
  rw [hdet_eq, norm_ofReal_of_nonpos hnonpos]; ring

end TheoremA

/-! ### Theorem B: Symmetric Toeplitz determinant $T_3(1)(f)$ -/

section TheoremB

/-- **Theorem B (`\cite[Theorem 4.2]{ALT2022}`).** For $f \in \mathcal{F}_O(\lambda)$ with
$1/2 \le \lambda \le 1$,
$\lvert T_3(1)(f) \rvert \le \frac{(4 + 3\lambda + 2\lambda^2)(7 + 6\lambda + 8\lambda^2)}{18}$. -/
theorem theoremB_toeplitz_one {lam : ℝ} {f : ℂ → ℂ} (hf : IsOzakiCloseToConvex lam f) :
    ‖funcToeplitzDet f 3 1‖ ≤ (4 + 3 * lam + 2 * lam ^ 2) * (7 + 6 * lam + 8 * lam ^ 2) / 18 := by
  have hlam1 : 1 / 2 ≤ lam := hf.1
  have hlam2 : lam ≤ 1 := hf.2.1
  obtain ⟨p, hp, hdet⟩ := exists_caratheodory_funcToeplitzDet_three_one hf
  obtain ⟨hp1_le, x, _, hx1, _, hp2_eq, _⟩ := exists_caratheodory_coeff_param hp
  set s : ℝ := 1 + 2 * lam
  have hs2 : 2 ≤ s := by dsimp [s]; linarith
  have hs3 : s ≤ 3 := by dsimp [s]; linarith
  set sc : ℂ := (s : ℂ)
  set c : ℝ := ‖taylorCoeff p 1‖
  have hc0 : 0 ≤ c := norm_nonneg _
  set X : ℝ := 4 - c ^ 2
  have hX0 : 0 ≤ X := by dsimp [X]; nlinarith
  have hp2_val : taylorCoeff p 2 = (taylorCoeff p 1 ^ 2 + (X : ℂ) * x) / 2 := by
    linear_combination (1 / 2 : ℂ) * hp2_eq
  have hexpand :
      funcToeplitzDet f 3 1 =
      1 - sc ^ 2 / 8 * taylorCoeff p 1 ^ 2 +
        sc ^ 2 * (2 * sc ^ 2 + sc - 1) / 576 * taylorCoeff p 1 ^ 4 +
        ((X * s ^ 2 * (s - 2) / 576 : ℝ) : ℂ) * taylorCoeff p 1 ^ 2 * x -
        ((s ^ 2 * X ^ 2 / 576 : ℝ) : ℂ) * x ^ 2 := by
    rw [hdet, hp2_val]
    dsimp only [sc]
    push_cast
    ring
  have hcoeff1 : 0 ≤ s ^ 2 * (2 * s ^ 2 + s - 1) / 576 := by
    have : 0 ≤ 2 * s ^ 2 + s - 1 := by nlinarith
    positivity
  have hcoeff2 : 0 ≤ X * s ^ 2 * (s - 2) / 576 := by
    have : 0 ≤ s - 2 := by linarith
    positivity
  have hcoeff3 : 0 ≤ s ^ 2 * X ^ 2 / 576 := by positivity
  have hsc_term : ‖sc ^ 2 * (2 * sc ^ 2 + sc - 1) / 576‖ =
      s ^ 2 * (2 * s ^ 2 + s - 1) / 576 := by
    have hreal : sc ^ 2 * (2 * sc ^ 2 + sc - 1) / 576 =
        ((s ^ 2 * (2 * s ^ 2 + s - 1) / 576 : ℝ) : ℂ) := by dsimp [sc]; push_cast; ring
    rw [hreal, norm_ofReal_of_nonneg hcoeff1]
  have hsc8 : ‖sc ^ 2 / 8‖ = s ^ 2 / 8 := by
    have hreal : sc ^ 2 / 8 = ((s ^ 2 / 8 : ℝ) : ℂ) := by dsimp [sc]; push_cast; ring
    rw [hreal, norm_ofReal_of_nonneg (by positivity)]
  have htri : ‖funcToeplitzDet f 3 1‖ ≤
      1 + s ^ 2 / 8 * c ^ 2 + s ^ 2 * (2 * s ^ 2 + s - 1) / 576 * c ^ 4 +
        X * s ^ 2 * (s - 2) / 576 * c ^ 2 + s ^ 2 * X ^ 2 / 576 := by
    rw [hexpand]
    have ht_mid :
        ‖((X * s ^ 2 * (s - 2) / 576 : ℝ) : ℂ) * taylorCoeff p 1 ^ 2 * x‖ ≤
        X * s ^ 2 * (s - 2) / 576 * c ^ 2 := by
      rw [norm_mul, norm_mul, norm_pow, norm_ofReal_of_nonneg hcoeff2]
      calc (X * s ^ 2 * (s - 2) / 576) * c ^ 2 * ‖x‖
          ≤ (X * s ^ 2 * (s - 2) / 576) * c ^ 2 * 1 := by gcongr
        _ = X * s ^ 2 * (s - 2) / 576 * c ^ 2 := mul_one _
    have ht_last : ‖((s ^ 2 * X ^ 2 / 576 : ℝ) : ℂ) * x ^ 2‖ ≤ s ^ 2 * X ^ 2 / 576 := by
      rw [norm_mul, norm_pow, norm_ofReal_of_nonneg hcoeff3]
      calc (s ^ 2 * X ^ 2 / 576) * ‖x‖ ^ 2
          ≤ (s ^ 2 * X ^ 2 / 576) * 1 ^ 2 := by gcongr
        _ = s ^ 2 * X ^ 2 / 576 := by ring
    calc ‖1 - sc ^ 2 / 8 * taylorCoeff p 1 ^ 2 +
          sc ^ 2 * (2 * sc ^ 2 + sc - 1) / 576 * taylorCoeff p 1 ^ 4 +
          ((X * s ^ 2 * (s - 2) / 576 : ℝ) : ℂ) * taylorCoeff p 1 ^ 2 * x -
          ((s ^ 2 * X ^ 2 / 576 : ℝ) : ℂ) * x ^ 2‖
        ≤ ‖1 - sc ^ 2 / 8 * taylorCoeff p 1 ^ 2 +
            sc ^ 2 * (2 * sc ^ 2 + sc - 1) / 576 * taylorCoeff p 1 ^ 4 +
            ((X * s ^ 2 * (s - 2) / 576 : ℝ) : ℂ) * taylorCoeff p 1 ^ 2 * x‖ +
          ‖((s ^ 2 * X ^ 2 / 576 : ℝ) : ℂ) * x ^ 2‖ := norm_sub_le _ _
      _ ≤ ‖1 - sc ^ 2 / 8 * taylorCoeff p 1 ^ 2 +
            sc ^ 2 * (2 * sc ^ 2 + sc - 1) / 576 * taylorCoeff p 1 ^ 4‖ +
          ‖((X * s ^ 2 * (s - 2) / 576 : ℝ) : ℂ) * taylorCoeff p 1 ^ 2 * x‖ +
          s ^ 2 * X ^ 2 / 576 := by
          gcongr
          exact norm_add_le _ _
      _ ≤ ‖1 - sc ^ 2 / 8 * taylorCoeff p 1 ^ 2‖ +
          ‖sc ^ 2 * (2 * sc ^ 2 + sc - 1) / 576 * taylorCoeff p 1 ^ 4‖ +
          X * s ^ 2 * (s - 2) / 576 * c ^ 2 + s ^ 2 * X ^ 2 / 576 := by
          gcongr
          exact norm_add_le _ _
      _ ≤ ‖(1 : ℂ)‖ + ‖sc ^ 2 / 8 * taylorCoeff p 1 ^ 2‖ +
          ‖sc ^ 2 * (2 * sc ^ 2 + sc - 1) / 576 * taylorCoeff p 1 ^ 4‖ +
          X * s ^ 2 * (s - 2) / 576 * c ^ 2 + s ^ 2 * X ^ 2 / 576 := by
          gcongr
          exact norm_sub_le _ _
      _ = 1 + s ^ 2 / 8 * c ^ 2 + s ^ 2 * (2 * s ^ 2 + s - 1) / 576 * c ^ 4 +
            X * s ^ 2 * (s - 2) / 576 * c ^ 2 + s ^ 2 * X ^ 2 / 576 := by
          rw [norm_one, norm_mul, norm_mul, norm_pow, norm_pow, hsc8, hsc_term]
  have hpoly :
      1 + s ^ 2 / 8 * c ^ 2 + s ^ 2 * (2 * s ^ 2 + s - 1) / 576 * c ^ 4 +
        X * s ^ 2 * (s - 2) / 576 * c ^ 2 + s ^ 2 * X ^ 2 / 576 ≤
      (4 + 3 * lam + 2 * lam ^ 2) * (7 + 6 * lam + 8 * lam ^ 2) / 18 := by
    have hdiff :
        (4 + 3 * lam + 2 * lam ^ 2) * (7 + 6 * lam + 8 * lam ^ 2) / 18 -
          (1 + s ^ 2 / 8 * c ^ 2 + s ^ 2 * (2 * s ^ 2 + s - 1) / 576 * c ^ 4 +
            X * s ^ 2 * (s - 2) / 576 * c ^ 2 + s ^ 2 * X ^ 2 / 576) =
        s ^ 2 / 576 * (4 - c ^ 2) * ((2 * s ^ 2 + 2) * (4 + c ^ 2) + 56 + 4 * s) := by
      dsimp [X, s]; ring
    have hnonneg :
        0 ≤ s ^ 2 / 576 * (4 - c ^ 2) * ((2 * s ^ 2 + 2) * (4 + c ^ 2) + 56 + 4 * s) := by
      have : 0 ≤ (2 * s ^ 2 + 2) * (4 + c ^ 2) + 56 + 4 * s := by positivity
      positivity
    linarith
  linarith

/-- Sharpness of Theorem B (`\cite[Theorem 4.2]{ALT2022}`): for $1/2 \le \lambda \le 1$, the
linear extremal mapping `ozakiLinearExtremal lam Complex.I` belongs to `IsOzakiCloseToConvex lam`
and `Complex.IsSchlicht`, and attains equality in `theoremB_toeplitz_one`. -/
theorem theoremB_toeplitz_one_sharp {lam : ℝ} (hlam1 : 1 / 2 ≤ lam) (hlam2 : lam ≤ 1) :
    let f : ℂ → ℂ := ozakiLinearExtremal lam Complex.I
    IsOzakiCloseToConvex lam f ∧
      Complex.IsSchlicht f ∧
      ‖funcToeplitzDet f 3 1‖ = (4 + 3 * lam + 2 * lam ^ 2) * (7 + 6 * lam + 8 * lam ^ 2) / 18 := by
  intro f
  have hI : ‖Complex.I‖ ≤ 1 := by simp
  have hf_oz := ozakiLinearExtremal_isOzakiCloseToConvex hlam1 hlam2 hI
  refine ⟨hf_oz, ozakiLinearExtremal_isSchlicht hlam1 hlam2 hI, ?_⟩
  obtain ⟨ha2, ha3, _⟩ := ozakiLinearExtremal_taylorCoeff lam hI
  have ha1 : taylorCoeff f 1 = 1 := by
    rw [taylorCoeff_def, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]
    exact hf_oz.2.2.2.2.1
  have hdet_eq : funcToeplitzDet f 3 1 =
      (((4 + 3 * lam + 2 * lam ^ 2) * (7 + 6 * lam + 8 * lam ^ 2) / 18 : ℝ) : ℂ) := by
    change toeplitzDet (taylorCoeff f) 3 1 = _
    rw [toeplitzDet_three_one_eq ha1, ha2, ha3]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI4 : Complex.I ^ 4 = 1 := by
      calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = 1 := by rw [hI2]; norm_num
    ring_nf
    rw [hI2, hI4]
    push_cast
    ring
  have hnonneg : 0 ≤ (4 + 3 * lam + 2 * lam ^ 2) * (7 + 6 * lam + 8 * lam ^ 2) / 18 := by
    positivity
  rw [hdet_eq, norm_ofReal_of_nonneg hnonneg]

end TheoremB

/-! ### Theorem C: Symmetric Toeplitz determinant $T_3(2)(f)$ -/

section TheoremC

private lemma poly_bound_C_F1 {s c r : ℝ} (hs2 : 2 ≤ s) (hc0 : 0 ≤ c) (hc2 : c ≤ 2)
    (hr1 : r ≤ 1) :
    let X := 4 - c ^ 2
    s / 4 * c + s * (2 + 3 * s + s ^ 2) / 192 * c ^ 3 +
      s * (4 + 3 * s) * X / 192 * c * r + s * X / 96 * c * r ^ 2 +
      s * X * (1 - r ^ 2) / 48 ≤ s * (14 + 3 * s + s ^ 2) / 24 := by
  dsimp only
  have hX0 : 0 ≤ 4 - c ^ 2 := by nlinarith
  have h2c : 0 ≤ 2 - c := by linarith
  have h1r : 0 ≤ 1 - r := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hs_sq : 0 ≤ s ^ 2 - 2 := by nlinarith
  have hstep1 :
      s / 4 * c + s * (2 + 3 * s + s ^ 2) / 192 * c ^ 3 +
        s * (4 + 3 * s) * (4 - c ^ 2) / 192 * c * r + s * (4 - c ^ 2) / 96 * c * r ^ 2 +
        s * (4 - c ^ 2) * (1 - r ^ 2) / 48 ≤
      s / 192 * (16 + (64 + 12 * s) * c - 4 * c ^ 2 + (s ^ 2 - 2) * c ^ 3) := by
    have hdiff :
        s / 192 * (16 + (64 + 12 * s) * c - 4 * c ^ 2 + (s ^ 2 - 2) * c ^ 3) -
          (s / 4 * c + s * (2 + 3 * s + s ^ 2) / 192 * c ^ 3 +
            s * (4 + 3 * s) * (4 - c ^ 2) / 192 * c * r + s * (4 - c ^ 2) / 96 * c * r ^ 2 +
            s * (4 - c ^ 2) * (1 - r ^ 2) / 48) =
        s * (4 - c ^ 2) / 192 * ((4 + 3 * s) * c * (1 - r) + 2 * (2 - c) * r ^ 2) := by ring
    have hnn : 0 ≤ s * (4 - c ^ 2) / 192 * ((4 + 3 * s) * c * (1 - r) + 2 * (2 - c) * r ^ 2) := by
      positivity
    linarith
  have hstep2 :
      s / 192 * (16 + (64 + 12 * s) * c - 4 * c ^ 2 + (s ^ 2 - 2) * c ^ 3) ≤
      s * (14 + 3 * s + s ^ 2) / 24 := by
    have hdiff :
        s * (14 + 3 * s + s ^ 2) / 24 -
          s / 192 * (16 + (64 + 12 * s) * c - 4 * c ^ 2 + (s ^ 2 - 2) * c ^ 3) =
        s / 192 * (2 - c) * (64 + 12 * s - 4 * (2 + c) + (s ^ 2 - 2) * (4 + 2 * c + c ^ 2)) := by
      ring
    have hlin : 0 ≤ 64 + 12 * s - 4 * (2 + c) := by linarith
    have hnn :
        0 ≤ s / 192 * (2 - c) *
          (64 + 12 * s - 4 * (2 + c) + (s ^ 2 - 2) * (4 + 2 * c + c ^ 2)) := by
      positivity
    linarith
  linarith

private lemma poly_bound_C_F2 {s c r : ℝ} (hs2 : 2 ≤ s) (hc0 : 0 ≤ c) (hc2 : c ≤ 2)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    let X := 4 - c ^ 2
    s ^ 2 / 16 * c ^ 2 + s ^ 2 * (2 + 7 * s + 5 * s ^ 2) / 2304 * c ^ 4 +
      s ^ 2 * (4 + 7 * s) * X / 2304 * c ^ 2 * r +
      s ^ 2 * X * (16 - c ^ 2) / 1152 * r ^ 2 +
      s ^ 2 * X * (1 - r ^ 2) / 192 * c ≤ s ^ 2 * (38 + 7 * s + 5 * s ^ 2) / 144 := by
  dsimp only
  have hX0 : 0 ≤ 4 - c ^ 2 := by nlinarith
  have h2c : 0 ≤ 2 - c := by linarith
  have h1r : 0 ≤ 1 - r := by linarith
  have h1r2 : 0 ≤ 1 - r ^ 2 := by nlinarith
  have hs0 : 0 ≤ s := by linarith
  have hstep1 :
      s ^ 2 / 16 * c ^ 2 + s ^ 2 * (2 + 7 * s + 5 * s ^ 2) / 2304 * c ^ 4 +
        s ^ 2 * (4 + 7 * s) * (4 - c ^ 2) / 2304 * c ^ 2 * r +
        s ^ 2 * (4 - c ^ 2) * (16 - c ^ 2) / 1152 * r ^ 2 +
        s ^ 2 * (4 - c ^ 2) * (1 - r ^ 2) / 192 * c ≤
      s ^ 2 / 2304 * (128 + (120 + 28 * s) * c ^ 2 + 5 * s ^ 2 * c ^ 4) := by
    have hdiff :
        s ^ 2 / 2304 * (128 + (120 + 28 * s) * c ^ 2 + 5 * s ^ 2 * c ^ 4) -
          (s ^ 2 / 16 * c ^ 2 + s ^ 2 * (2 + 7 * s + 5 * s ^ 2) / 2304 * c ^ 4 +
            s ^ 2 * (4 + 7 * s) * (4 - c ^ 2) / 2304 * c ^ 2 * r +
            s ^ 2 * (4 - c ^ 2) * (16 - c ^ 2) / 1152 * r ^ 2 +
            s ^ 2 * (4 - c ^ 2) * (1 - r ^ 2) / 192 * c) =
        s ^ 2 * (4 - c ^ 2) / 2304 *
          ((4 + 7 * s) * c ^ 2 * (1 - r) + 2 * (2 - c) * (8 + c) * (1 - r ^ 2)) := by ring
    have hnn :
        0 ≤ s ^ 2 * (4 - c ^ 2) / 2304 *
          ((4 + 7 * s) * c ^ 2 * (1 - r) + 2 * (2 - c) * (8 + c) * (1 - r ^ 2)) := by
      positivity
    linarith
  have hstep2 :
      s ^ 2 / 2304 * (128 + (120 + 28 * s) * c ^ 2 + 5 * s ^ 2 * c ^ 4) ≤
      s ^ 2 * (38 + 7 * s + 5 * s ^ 2) / 144 := by
    have hdiff :
        s ^ 2 * (38 + 7 * s + 5 * s ^ 2) / 144 -
          s ^ 2 / 2304 * (128 + (120 + 28 * s) * c ^ 2 + 5 * s ^ 2 * c ^ 4) =
        s ^ 2 / 2304 * (4 - c ^ 2) * (120 + 28 * s + 5 * s ^ 2 * (4 + c ^ 2)) := by ring
    have hnn : 0 ≤ s ^ 2 / 2304 * (4 - c ^ 2) * (120 + 28 * s + 5 * s ^ 2 * (4 + c ^ 2)) := by
      positivity
    linarith
  linarith

/-- **Theorem C (`\cite[Theorem 4.3]{ALT2022}`).** For $f \in \mathcal{F}_O(\lambda)$ with
$1/2 \le \lambda \le 1$,
$\lvert T_3(2)(f) \rvert \le
\frac{(1 + 2\lambda)^3 (9 + 5\lambda + 2\lambda^2)(25 + 17\lambda + 10\lambda^2)}{864}$. -/
theorem theoremC_toeplitz_two {lam : ℝ} {f : ℂ → ℂ} (hf : IsOzakiCloseToConvex lam f) :
    ‖funcToeplitzDet f 3 2‖ ≤
      (1 + 2 * lam) ^ 3 * (9 + 5 * lam + 2 * lam ^ 2) * (25 + 17 * lam + 10 * lam ^ 2) / 864 := by
  have hlam1 : 1 / 2 ≤ lam := hf.1
  have hlam2 : lam ≤ 1 := hf.2.1
  obtain ⟨p, hp, hdet⟩ := exists_caratheodory_funcToeplitzDet_three_two hf
  obtain ⟨hp1_le, x, y, hx1, hy1, hp2_eq, hp3_eq⟩ := exists_caratheodory_coeff_param hp
  set s : ℝ := 1 + 2 * lam
  have hs2 : 2 ≤ s := by dsimp [s]; linarith
  have hs0 : 0 ≤ s := by linarith
  set sc : ℂ := (s : ℂ)
  set p₁ := taylorCoeff p 1
  set c : ℝ := ‖p₁‖
  have hc0 : 0 ≤ c := norm_nonneg p₁
  set X : ℝ := 4 - c ^ 2
  have hX0 : 0 ≤ X := by dsimp [X]; nlinarith
  set r : ℝ := ‖x‖
  have hr0 : 0 ≤ r := norm_nonneg x
  have h1r2 : 0 ≤ 1 - r ^ 2 := by nlinarith
  have h16c2 : 0 ≤ 16 - c ^ 2 := by nlinarith
  have hp2_val : taylorCoeff p 2 = (p₁ ^ 2 + (X : ℂ) * x) / 2 := by
    linear_combination (1 / 2 : ℂ) * hp2_eq
  have hp3_val : taylorCoeff p 3 =
      (p₁ ^ 3 + 2 * (X : ℂ) * p₁ * x - (X : ℂ) * starRingEnd ℂ p₁ * x ^ 2 +
        2 * (X : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) * y) / 4 := by
    linear_combination (1 / 4 : ℂ) * hp3_eq
  have hp1_mul_conj : p₁ * starRingEnd ℂ p₁ = ((c ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
  set F₁ : ℂ := sc / 4 * p₁ - sc / 24 * taylorCoeff p 3 -
    sc ^ 2 / 32 * p₁ * taylorCoeff p 2 - sc ^ 3 / 192 * p₁ ^ 3
  set F₂ : ℂ := sc ^ 2 / 16 * p₁ ^ 2 - sc ^ 2 / 72 * taylorCoeff p 2 ^ 2 +
    sc ^ 2 / 96 * p₁ * taylorCoeff p 3 - 7 * sc ^ 3 / 1152 * p₁ ^ 2 * taylorCoeff p 2 -
    5 * sc ^ 4 / 2304 * p₁ ^ 4
  have hF1_eq : F₁ =
      ((s / 4 : ℝ) : ℂ) * p₁ -
        ((s * (2 + 3 * s + s ^ 2) / 192 : ℝ) : ℂ) * p₁ ^ 3 -
        ((s * (4 + 3 * s) * X / 192 : ℝ) : ℂ) * p₁ * x +
        ((s * X / 96 : ℝ) : ℂ) * starRingEnd ℂ p₁ * x ^ 2 -
        ((s * X * (1 - r ^ 2) / 48 : ℝ) : ℂ) * y := by
    dsimp only [F₁]
    rw [hp2_val, hp3_val]
    dsimp only [sc]
    push_cast
    ring
  have hF2_eq : F₂ =
      ((s ^ 2 / 16 : ℝ) : ℂ) * p₁ ^ 2 -
        ((s ^ 2 * (2 + 7 * s + 5 * s ^ 2) / 2304 : ℝ) : ℂ) * p₁ ^ 4 -
        ((s ^ 2 * (4 + 7 * s) * X / 2304 : ℝ) : ℂ) * p₁ ^ 2 * x -
        ((s ^ 2 * X * (16 - c ^ 2) / 1152 : ℝ) : ℂ) * x ^ 2 +
        ((s ^ 2 * X * (1 - r ^ 2) / 192 : ℝ) : ℂ) * p₁ * y := by
    dsimp only [F₂]
    rw [hp2_val, hp3_val]
    have haux :
        sc ^ 2 / 16 * p₁ ^ 2 - sc ^ 2 / 72 * ((p₁ ^ 2 + (X : ℂ) * x) / 2) ^ 2 +
          sc ^ 2 / 96 *
            (p₁ * (p₁ ^ 3 + 2 * (X : ℂ) * p₁ * x - (X : ℂ) * starRingEnd ℂ p₁ * x ^ 2 +
              2 * (X : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) * y) / 4) -
          7 * sc ^ 3 / 1152 * p₁ ^ 2 * ((p₁ ^ 2 + (X : ℂ) * x) / 2) -
          5 * sc ^ 4 / 2304 * p₁ ^ 4 =
        sc ^ 2 / 16 * p₁ ^ 2 -
          sc ^ 2 * (2 + 7 * sc + 5 * sc ^ 2) / 2304 * p₁ ^ 4 -
          sc ^ 2 * (4 + 7 * sc) * (X : ℂ) / 2304 * p₁ ^ 2 * x -
          sc ^ 2 * (X : ℂ) * (X : ℂ) / 288 * x ^ 2 -
          sc ^ 2 * (X : ℂ) / 384 * (p₁ * starRingEnd ℂ p₁) * x ^ 2 +
          sc ^ 2 * (X : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) / 192 * p₁ * y := by ring
    rw [show sc ^ 2 / 96 * p₁ *
        ((p₁ ^ 3 + 2 * (X : ℂ) * p₁ * x - (X : ℂ) * starRingEnd ℂ p₁ * x ^ 2 +
          2 * (X : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) * y) / 4) =
        sc ^ 2 / 96 *
          (p₁ * (p₁ ^ 3 + 2 * (X : ℂ) * p₁ * x - (X : ℂ) * starRingEnd ℂ p₁ * x ^ 2 +
            2 * (X : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) * y) / 4) by ring,
      haux, hp1_mul_conj]
    dsimp only [sc, X]
    push_cast
    ring
  have hF1_norm : ‖F₁‖ ≤ s * (14 + 3 * s + s ^ 2) / 24 := by
    have htri1 : ‖F₁‖ ≤
        s / 4 * c + s * (2 + 3 * s + s ^ 2) / 192 * c ^ 3 +
          s * (4 + 3 * s) * X / 192 * c * r + s * X / 96 * c * r ^ 2 +
          s * X * (1 - r ^ 2) / 48 := by
      rw [hF1_eq]
      calc ‖((s / 4 : ℝ) : ℂ) * p₁ -
            ((s * (2 + 3 * s + s ^ 2) / 192 : ℝ) : ℂ) * p₁ ^ 3 -
            ((s * (4 + 3 * s) * X / 192 : ℝ) : ℂ) * p₁ * x +
            ((s * X / 96 : ℝ) : ℂ) * starRingEnd ℂ p₁ * x ^ 2 -
            ((s * X * (1 - r ^ 2) / 48 : ℝ) : ℂ) * y‖
          ≤ ‖((s / 4 : ℝ) : ℂ) * p₁ -
              ((s * (2 + 3 * s + s ^ 2) / 192 : ℝ) : ℂ) * p₁ ^ 3 -
              ((s * (4 + 3 * s) * X / 192 : ℝ) : ℂ) * p₁ * x +
              ((s * X / 96 : ℝ) : ℂ) * starRingEnd ℂ p₁ * x ^ 2‖ +
            ‖((s * X * (1 - r ^ 2) / 48 : ℝ) : ℂ) * y‖ := norm_sub_le _ _
        _ ≤ ‖((s / 4 : ℝ) : ℂ) * p₁ -
              ((s * (2 + 3 * s + s ^ 2) / 192 : ℝ) : ℂ) * p₁ ^ 3 -
              ((s * (4 + 3 * s) * X / 192 : ℝ) : ℂ) * p₁ * x‖ +
            ‖((s * X / 96 : ℝ) : ℂ) * starRingEnd ℂ p₁ * x ^ 2‖ +
            (s * X * (1 - r ^ 2) / 48) * 1 := by
            rw [norm_mul, norm_ofReal_of_nonneg (by positivity)]
            gcongr
            exact norm_add_le _ _
        _ ≤ ‖((s / 4 : ℝ) : ℂ) * p₁ -
              ((s * (2 + 3 * s + s ^ 2) / 192 : ℝ) : ℂ) * p₁ ^ 3‖ +
            ‖((s * (4 + 3 * s) * X / 192 : ℝ) : ℂ) * p₁ * x‖ +
            (s * X / 96) * c * r ^ 2 + s * X * (1 - r ^ 2) / 48 := by
            rw [norm_mul, norm_mul, norm_pow, norm_ofReal_of_nonneg (by positivity),
              RCLike.norm_conj, mul_one]
            gcongr
            exact norm_sub_le _ _
        _ ≤ ‖((s / 4 : ℝ) : ℂ) * p₁‖ +
            ‖((s * (2 + 3 * s + s ^ 2) / 192 : ℝ) : ℂ) * p₁ ^ 3‖ +
            (s * (4 + 3 * s) * X / 192) * c * r +
            s * X / 96 * c * r ^ 2 + s * X * (1 - r ^ 2) / 48 := by
            rw [norm_mul, norm_mul, norm_ofReal_of_nonneg (by positivity)]
            gcongr
            exact norm_sub_le _ _
        _ = s / 4 * c + s * (2 + 3 * s + s ^ 2) / 192 * c ^ 3 +
              s * (4 + 3 * s) * X / 192 * c * r + s * X / 96 * c * r ^ 2 +
              s * X * (1 - r ^ 2) / 48 := by
            rw [norm_mul, norm_mul, norm_pow, norm_ofReal_of_nonneg (by positivity),
              norm_ofReal_of_nonneg (by positivity)]
    exact htri1.trans (poly_bound_C_F1 hs2 hc0 hp1_le hx1)
  have hF2_norm : ‖F₂‖ ≤ s ^ 2 * (38 + 7 * s + 5 * s ^ 2) / 144 := by
    have htri2 : ‖F₂‖ ≤
        s ^ 2 / 16 * c ^ 2 + s ^ 2 * (2 + 7 * s + 5 * s ^ 2) / 2304 * c ^ 4 +
          s ^ 2 * (4 + 7 * s) * X / 2304 * c ^ 2 * r +
          s ^ 2 * X * (16 - c ^ 2) / 1152 * r ^ 2 +
          s ^ 2 * X * (1 - r ^ 2) / 192 * c := by
      rw [hF2_eq]
      calc ‖((s ^ 2 / 16 : ℝ) : ℂ) * p₁ ^ 2 -
            ((s ^ 2 * (2 + 7 * s + 5 * s ^ 2) / 2304 : ℝ) : ℂ) * p₁ ^ 4 -
            ((s ^ 2 * (4 + 7 * s) * X / 2304 : ℝ) : ℂ) * p₁ ^ 2 * x -
            ((s ^ 2 * X * (16 - c ^ 2) / 1152 : ℝ) : ℂ) * x ^ 2 +
            ((s ^ 2 * X * (1 - r ^ 2) / 192 : ℝ) : ℂ) * p₁ * y‖
          ≤ ‖((s ^ 2 / 16 : ℝ) : ℂ) * p₁ ^ 2 -
              ((s ^ 2 * (2 + 7 * s + 5 * s ^ 2) / 2304 : ℝ) : ℂ) * p₁ ^ 4 -
              ((s ^ 2 * (4 + 7 * s) * X / 2304 : ℝ) : ℂ) * p₁ ^ 2 * x -
              ((s ^ 2 * X * (16 - c ^ 2) / 1152 : ℝ) : ℂ) * x ^ 2‖ +
            ‖((s ^ 2 * X * (1 - r ^ 2) / 192 : ℝ) : ℂ) * p₁ * y‖ := norm_add_le _ _
        _ ≤ ‖((s ^ 2 / 16 : ℝ) : ℂ) * p₁ ^ 2 -
              ((s ^ 2 * (2 + 7 * s + 5 * s ^ 2) / 2304 : ℝ) : ℂ) * p₁ ^ 4 -
              ((s ^ 2 * (4 + 7 * s) * X / 2304 : ℝ) : ℂ) * p₁ ^ 2 * x‖ +
            ‖((s ^ 2 * X * (16 - c ^ 2) / 1152 : ℝ) : ℂ) * x ^ 2‖ +
            (s ^ 2 * X * (1 - r ^ 2) / 192) * c * 1 := by
            rw [norm_mul, norm_mul, norm_ofReal_of_nonneg (by positivity)]
            gcongr
            exact norm_sub_le _ _
        _ ≤ ‖((s ^ 2 / 16 : ℝ) : ℂ) * p₁ ^ 2 -
              ((s ^ 2 * (2 + 7 * s + 5 * s ^ 2) / 2304 : ℝ) : ℂ) * p₁ ^ 4‖ +
            ‖((s ^ 2 * (4 + 7 * s) * X / 2304 : ℝ) : ℂ) * p₁ ^ 2 * x‖ +
            (s ^ 2 * X * (16 - c ^ 2) / 1152) * r ^ 2 +
            s ^ 2 * X * (1 - r ^ 2) / 192 * c := by
            rw [norm_mul, norm_pow, norm_ofReal_of_nonneg (by positivity), mul_one]
            gcongr
            exact norm_sub_le _ _
        _ ≤ ‖((s ^ 2 / 16 : ℝ) : ℂ) * p₁ ^ 2‖ +
            ‖((s ^ 2 * (2 + 7 * s + 5 * s ^ 2) / 2304 : ℝ) : ℂ) * p₁ ^ 4‖ +
            (s ^ 2 * (4 + 7 * s) * X / 2304) * c ^ 2 * r +
            s ^ 2 * X * (16 - c ^ 2) / 1152 * r ^ 2 +
            s ^ 2 * X * (1 - r ^ 2) / 192 * c := by
            rw [norm_mul, norm_mul, norm_pow, norm_ofReal_of_nonneg (by positivity)]
            gcongr
            exact norm_sub_le _ _
        _ = s ^ 2 / 16 * c ^ 2 + s ^ 2 * (2 + 7 * s + 5 * s ^ 2) / 2304 * c ^ 4 +
              s ^ 2 * (4 + 7 * s) * X / 2304 * c ^ 2 * r +
              s ^ 2 * X * (16 - c ^ 2) / 1152 * r ^ 2 +
              s ^ 2 * X * (1 - r ^ 2) / 192 * c := by
            rw [norm_mul, norm_mul, norm_pow, norm_pow,
              norm_ofReal_of_nonneg (by positivity), norm_ofReal_of_nonneg (by positivity)]
    exact htri2.trans (poly_bound_C_F2 hs2 hc0 hp1_le hr0 hx1)
  have hprod_target :
      (s * (14 + 3 * s + s ^ 2) / 24) * (s ^ 2 * (38 + 7 * s + 5 * s ^ 2) / 144) =
      (1 + 2 * lam) ^ 3 * (9 + 5 * lam + 2 * lam ^ 2) * (25 + 17 * lam + 10 * lam ^ 2) / 864 := by
    dsimp [s]; ring
  rw [hdet, norm_mul, ← hprod_target]
  exact mul_le_mul hF1_norm hF2_norm (norm_nonneg _) (by positivity)

/-- Sharpness of Theorem C (`\cite[Theorem 4.3]{ALT2022}`): for $1/2 \le \lambda \le 1$, the
linear extremal mapping `ozakiLinearExtremal lam Complex.I` belongs to `IsOzakiCloseToConvex lam`
and `Complex.IsSchlicht`, and attains equality in `theoremC_toeplitz_two`. -/
theorem theoremC_toeplitz_two_sharp {lam : ℝ} (hlam1 : 1 / 2 ≤ lam) (hlam2 : lam ≤ 1) :
    let f : ℂ → ℂ := ozakiLinearExtremal lam Complex.I
    IsOzakiCloseToConvex lam f ∧
      Complex.IsSchlicht f ∧
      ‖funcToeplitzDet f 3 2‖ =
        (1 + 2 * lam) ^ 3 * (9 + 5 * lam + 2 * lam ^ 2) * (25 + 17 * lam + 10 * lam ^ 2) / 864 := by
  intro f
  have hI : ‖Complex.I‖ ≤ 1 := by simp
  refine ⟨ozakiLinearExtremal_isOzakiCloseToConvex hlam1 hlam2 hI,
    ozakiLinearExtremal_isSchlicht hlam1 hlam2 hI, ?_⟩
  obtain ⟨ha2, ha3, ha4⟩ := ozakiLinearExtremal_taylorCoeff lam hI
  have hdet_eq : funcToeplitzDet f 3 2 =
      (-Complex.I) *
        (((1 + 2 * lam) ^ 3 * (9 + 5 * lam + 2 * lam ^ 2) *
          (25 + 17 * lam + 10 * lam ^ 2) / 864 : ℝ) : ℂ) := by
    change toeplitzDet (taylorCoeff f) 3 2 = _
    rw [toeplitzDet_three_two_eq, ha2, ha3, ha4]
    set s : ℂ := ((1 + 2 * lam : ℝ) : ℂ)
    set a : ℂ := ((1 + lam : ℝ) : ℂ)
    set b : ℂ := ((3 + 2 * lam : ℝ) : ℂ)
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = -Complex.I := by rw [hI2]; ring
    have hf1 : Complex.I * s / 2 - Complex.I ^ 3 * a * s * b / 12 =
        Complex.I * (((1 + 2 * lam) * (9 + 5 * lam + 2 * lam ^ 2) / 12 : ℝ) : ℂ) := by
      rw [hI3]; dsimp [s, a, b]; push_cast; ring
    have hf2 :
        (Complex.I * s / 2) ^ 2 - 2 * (Complex.I ^ 2 * a * s / 3) ^ 2 +
          (Complex.I * s / 2) * (Complex.I ^ 3 * a * s * b / 12) =
        -(((1 + 2 * lam) ^ 2 * (25 + 17 * lam + 10 * lam ^ 2) / 72 : ℝ) : ℂ) := by
      have hI4' : Complex.I * Complex.I ^ 3 = 1 := by rw [hI3]; linear_combination -hI2
      have hI2sq : (Complex.I ^ 2) ^ 2 = 1 := by rw [hI2]; norm_num
      calc (Complex.I * s / 2) ^ 2 - 2 * (Complex.I ^ 2 * a * s / 3) ^ 2 +
            (Complex.I * s / 2) * (Complex.I ^ 3 * a * s * b / 12)
          = Complex.I ^ 2 * (s ^ 2 / 4) - (Complex.I ^ 2) ^ 2 * (2 * a ^ 2 * s ^ 2 / 9) +
              (Complex.I * Complex.I ^ 3) * (a * s ^ 2 * b / 24) := by ring
        _ = -(((1 + 2 * lam) ^ 2 * (25 + 17 * lam + 10 * lam ^ 2) / 72 : ℝ) : ℂ) := by
            rw [hI2sq, hI2, hI4']; dsimp [s, a, b]; push_cast; ring
    rw [hf1, hf2]; push_cast; ring
  have hnonneg :
      0 ≤ (1 + 2 * lam) ^ 3 * (9 + 5 * lam + 2 * lam ^ 2) *
        (25 + 17 * lam + 10 * lam ^ 2) / 864 := by
    positivity
  rw [hdet_eq, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_ofReal_of_nonneg hnonneg]

end TheoremC

/-! ### Theorem D: Hermitian--Toeplitz determinant $T_{3,1}(f)$ -/

section TheoremD

private lemma poly_bound_D_lower {lam c u v : ℝ} (hlam1 : 1 / 2 ≤ lam) (hc0 : 0 ≤ c)
    (hc2 : c ≤ 2) (huv : u ^ 2 + v ^ 2 ≤ 1) :
    let s := 1 + 2 * lam;
    let X := 4 - c ^ 2;
    -(2 * lam - 1) ^ 2 * (2 * lam + 5) ^ 2 / (64 * lam * (2 * lam + 3)) ≤
      1 - s ^ 2 / 8 * c ^ 2 + s ^ 2 * (2 * s ^ 2 + s - 1) / 576 * c ^ 4 +
        s ^ 2 * (s - 2) / 576 * c ^ 2 * X * u -
        s ^ 2 / 576 * X ^ 2 * (u ^ 2 + v ^ 2) := by
  dsimp only
  have hX0 : 0 ≤ 4 - c ^ 2 := by nlinarith
  have hu_ge : -1 ≤ u := by nlinarith [sq_nonneg v]
  have hu1 : 0 ≤ u + 1 := by linarith
  have h1uv : 0 ≤ 1 - (u ^ 2 + v ^ 2) := by linarith
  have hlam0 : 0 < lam := by linarith
  have hlam3 : 0 < 2 * lam + 3 := by linarith
  have hs0 : 0 ≤ 1 + 2 * lam := by linarith
  have hs2 : 0 ≤ (1 + 2 * lam) - 2 := by linarith
  have hs1 : 0 ≤ (1 + 2 * lam) - 1 := by linarith
  rw [← sub_nonneg]
  have hdecomp :
      (1 - (1 + 2 * lam) ^ 2 / 8 * c ^ 2 +
          (1 + 2 * lam) ^ 2 * (2 * (1 + 2 * lam) ^ 2 + (1 + 2 * lam) - 1) / 576 * c ^ 4 +
          (1 + 2 * lam) ^ 2 * ((1 + 2 * lam) - 2) / 576 * c ^ 2 * (4 - c ^ 2) * u -
          (1 + 2 * lam) ^ 2 / 576 * (4 - c ^ 2) ^ 2 * (u ^ 2 + v ^ 2)) -
        (-(2 * lam - 1) ^ 2 * (2 * lam + 5) ^ 2 / (64 * lam * (2 * lam + 3))) =
      (1 + 2 * lam) ^ 2 * ((1 + 2 * lam) - 2) / 576 * c ^ 2 * (4 - c ^ 2) * (u + 1) +
        (1 + 2 * lam) ^ 2 / 576 * (4 - c ^ 2) ^ 2 * (1 - (u ^ 2 + v ^ 2)) +
        (1 + 2 * lam) ^ 2 * ((1 + 2 * lam) - 1) * ((1 + 2 * lam) + 2) / 288 *
          (c ^ 2 - (2 * lam + 15) / (2 * lam * (2 * lam + 3))) ^ 2 := by
    field_simp [hlam0.ne', hlam3.ne']; ring
  rw [hdecomp]; positivity

private lemma poly_bound_D_upper {lam c u v : ℝ} (hlam1 : 1 / 2 ≤ lam) (hc0 : 0 ≤ c)
    (hc2 : c ≤ 2) (huv : u ^ 2 + v ^ 2 ≤ 1) :
    let s := 1 + 2 * lam;
    let X := 4 - c ^ 2;
    1 - s ^ 2 / 8 * c ^ 2 + s ^ 2 * (2 * s ^ 2 + s - 1) / 576 * c ^ 4 +
      s ^ 2 * (s - 2) / 576 * c ^ 2 * X * u -
      s ^ 2 / 576 * X ^ 2 * (u ^ 2 + v ^ 2) ≤
    if lam ≤ (Real.sqrt 153 - 5) / 8 then 1
    else 1 + (1 + 2 * lam) ^ 2 * (4 * lam ^ 2 + 5 * lam - 8) / 18 := by
  dsimp only
  have hX0 : 0 ≤ 4 - c ^ 2 := by nlinarith
  have hu_le : u ≤ 1 := by nlinarith [sq_nonneg v]
  have h1u : 0 ≤ 1 - u := by linarith
  have huv0 : 0 ≤ u ^ 2 + v ^ 2 := by positivity
  have hs0 : 0 ≤ 1 + 2 * lam := by linarith
  have hs2 : 0 ≤ (1 + 2 * lam) - 2 := by linarith
  have hquad_ub :
      1 - (1 + 2 * lam) ^ 2 / 8 * c ^ 2 +
        (1 + 2 * lam) ^ 2 * (2 * (1 + 2 * lam) ^ 2 + (1 + 2 * lam) - 1) / 576 * c ^ 4 +
        (1 + 2 * lam) ^ 2 * ((1 + 2 * lam) - 2) / 576 * c ^ 2 * (4 - c ^ 2) * u -
        (1 + 2 * lam) ^ 2 / 576 * (4 - c ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ≤
      1 + (1 + 2 * lam) ^ 2 / 576 * c ^ 2 *
        ((4 * (1 + 2 * lam) - 80) + (2 * (1 + 2 * lam) ^ 2 + 1) * c ^ 2) := by
    rw [← sub_nonneg]
    have hdiff :
        (1 + (1 + 2 * lam) ^ 2 / 576 * c ^ 2 *
          ((4 * (1 + 2 * lam) - 80) + (2 * (1 + 2 * lam) ^ 2 + 1) * c ^ 2)) -
        (1 - (1 + 2 * lam) ^ 2 / 8 * c ^ 2 +
          (1 + 2 * lam) ^ 2 * (2 * (1 + 2 * lam) ^ 2 + (1 + 2 * lam) - 1) / 576 * c ^ 4 +
          (1 + 2 * lam) ^ 2 * ((1 + 2 * lam) - 2) / 576 * c ^ 2 * (4 - c ^ 2) * u -
          (1 + 2 * lam) ^ 2 / 576 * (4 - c ^ 2) ^ 2 * (u ^ 2 + v ^ 2)) =
        (1 + 2 * lam) ^ 2 * ((1 + 2 * lam) - 2) / 576 * c ^ 2 * (4 - c ^ 2) * (1 - u) +
          (1 + 2 * lam) ^ 2 / 576 * (4 - c ^ 2) ^ 2 * (u ^ 2 + v ^ 2) := by ring
    rw [hdiff]; positivity
  have hsqrt_iff : lam ≤ (Real.sqrt 153 - 5) / 8 ↔ 4 * lam ^ 2 + 5 * lam - 8 ≤ 0 := by
    have h85 : 0 ≤ 8 * lam + 5 := by linarith
    constructor
    · intro hle
      have h1 : 8 * lam + 5 ≤ Real.sqrt 153 := by linarith
      have h2 : (8 * lam + 5) ^ 2 ≤ 153 := by
        calc (8 * lam + 5) ^ 2 ≤ Real.sqrt 153 ^ 2 := by nlinarith [Real.sqrt_nonneg 153]
          _ = 153 := Real.sq_sqrt (by norm_num)
      linarith [show (8 * lam + 5) ^ 2 = 16 * (4 * lam ^ 2 + 5 * lam - 8) + 153 by ring]
    · intro hle
      have h2 : (8 * lam + 5) ^ 2 ≤ 153 := by
        linarith [show (8 * lam + 5) ^ 2 = 16 * (4 * lam ^ 2 + 5 * lam - 8) + 153 by ring]
      have h1 : 8 * lam + 5 ≤ Real.sqrt 153 := by
        rw [← Real.sqrt_sq h85]
        exact Real.sqrt_le_sqrt h2
      linarith
  have hc2_le4 : c ^ 2 ≤ 4 := by nlinarith
  split_ifs with hcase
  · have hsign : 4 * lam ^ 2 + 5 * lam - 8 ≤ 0 := hsqrt_iff.mp hcase
    have hval4 :
        (4 * (1 + 2 * lam) - 80) + (2 * (1 + 2 * lam) ^ 2 + 1) * 4 ≤ 0 := by
      have hid : (4 * (1 + 2 * lam) - 80) + (2 * (1 + 2 * lam) ^ 2 + 1) * 4 =
          8 * (4 * lam ^ 2 + 5 * lam - 8) := by ring
      linarith
    have hlin :
        (4 * (1 + 2 * lam) - 80) + (2 * (1 + 2 * lam) ^ 2 + 1) * c ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg (1 + 2 * lam)]
    have hterm :
        (1 + 2 * lam) ^ 2 / 576 * c ^ 2 *
          ((4 * (1 + 2 * lam) - 80) + (2 * (1 + 2 * lam) ^ 2 + 1) * c ^ 2) ≤ 0 := by
      have : 0 ≤ (1 + 2 * lam) ^ 2 / 576 * c ^ 2 := by positivity
      nlinarith
    linarith
  · have hsign : 0 < 4 * lam ^ 2 + 5 * lam - 8 := by
      by_contra hnot
      exact hcase (hsqrt_iff.mpr (by linarith))
    have hval4 :
        0 ≤ (4 * (1 + 2 * lam) - 80) + (2 * (1 + 2 * lam) ^ 2 + 1) * 4 := by
      have hid : (4 * (1 + 2 * lam) - 80) + (2 * (1 + 2 * lam) ^ 2 + 1) * 4 =
          8 * (4 * lam ^ 2 + 5 * lam - 8) := by ring
      linarith
    have hlin :
        (4 * (1 + 2 * lam) - 80) + (2 * (1 + 2 * lam) ^ 2 + 1) * c ^ 2 ≤
        (4 * (1 + 2 * lam) - 80) + (2 * (1 + 2 * lam) ^ 2 + 1) * 4 := by
      nlinarith [sq_nonneg (1 + 2 * lam)]
    have hterm :
        (1 + 2 * lam) ^ 2 / 576 * c ^ 2 *
          ((4 * (1 + 2 * lam) - 80) + (2 * (1 + 2 * lam) ^ 2 + 1) * c ^ 2) ≤
        (1 + 2 * lam) ^ 2 * (4 * lam ^ 2 + 5 * lam - 8) / 18 := by
      have hend :
          (1 + 2 * lam) ^ 2 / 576 * 4 *
            ((4 * (1 + 2 * lam) - 80) + (2 * (1 + 2 * lam) ^ 2 + 1) * 4) =
          (1 + 2 * lam) ^ 2 * (4 * lam ^ 2 + 5 * lam - 8) / 18 := by ring
      have hmul :
          c ^ 2 * ((4 * (1 + 2 * lam) - 80) + (2 * (1 + 2 * lam) ^ 2 + 1) * c ^ 2) ≤
          4 * ((4 * (1 + 2 * lam) - 80) + (2 * (1 + 2 * lam) ^ 2 + 1) * 4) := by
        by_cases hL : 0 ≤ (4 * (1 + 2 * lam) - 80) + (2 * (1 + 2 * lam) ^ 2 + 1) * c ^ 2
        · exact mul_le_mul hc2_le4 hlin hL zero_le_four
        · have hneg :
              c ^ 2 * ((4 * (1 + 2 * lam) - 80) + (2 * (1 + 2 * lam) ^ 2 + 1) * c ^ 2) ≤ 0 := by
            nlinarith [sq_nonneg c]
          nlinarith
      have hpre : 0 ≤ (1 + 2 * lam) ^ 2 / 576 := by positivity
      have hmul2 := mul_le_mul_of_nonneg_left hmul hpre
      linarith
    linarith

/-- **Theorem D (realness).** For $f \in \mathcal{F}_O(\lambda)$, the Hermitian--Toeplitz
determinant $T_{3,1}(f)$ is real. -/
theorem theoremD_hermitian_toeplitz_im {lam : ℝ} {f : ℂ → ℂ} (hf : IsOzakiCloseToConvex lam f) :
    (funcHermitianToeplitzDet f 3 1).im = 0 := by
  obtain ⟨_, _, hdet⟩ := exists_caratheodory_funcHermitianToeplitzDet_three_one hf
  rw [hdet, Complex.ofReal_im]

/-- **Theorem D (`\cite[Theorem 5.1]{ALT2022}`).** For $f \in \mathcal{F}_O(\lambda)$ with
$1/2 \le \lambda \le 1$,
$-\frac{(2\lambda - 1)^2 (2\lambda + 5)^2}{64\lambda(2\lambda + 3)} \le \mathrm{Re}\, T_{3,1}(f)
\le \begin{cases} 1, & \lambda \in [1/2, (\sqrt{153} - 5)/8], \\
1 + \frac{(1 + 2\lambda)^2 (4\lambda^2 + 5\lambda - 8)}{18}, &
\lambda \in ((\sqrt{153} - 5)/8, 1]. \end{cases}$ -/
theorem theoremD_hermitian_toeplitz {lam : ℝ} {f : ℂ → ℂ} (hf : IsOzakiCloseToConvex lam f) :
    -(2 * lam - 1) ^ 2 * (2 * lam + 5) ^ 2 / (64 * lam * (2 * lam + 3)) ≤
      (funcHermitianToeplitzDet f 3 1).re ∧
    (funcHermitianToeplitzDet f 3 1).re ≤
      if lam ≤ (Real.sqrt 153 - 5) / 8 then 1
      else 1 + (1 + 2 * lam) ^ 2 * (4 * lam ^ 2 + 5 * lam - 8) / 18 := by
  have hlam1 : 1 / 2 ≤ lam := hf.1
  obtain ⟨p, hp, hdet⟩ := exists_caratheodory_funcHermitianToeplitzDet_three_one hf
  obtain ⟨q, u, c, hq, hu_norm, hc0, hc2, hq1_eq, hrot⟩ := exists_caratheodory_rotate_real_p1 hp
  set s : ℝ := 1 + 2 * lam
  have hnorm_p1 : ‖taylorCoeff q 1‖ = ‖taylorCoeff p 1‖ := by
    rw [hrot 1, pow_one, norm_mul, hu_norm, one_mul]
  have hnorm_p2 : ‖taylorCoeff q 2‖ = ‖taylorCoeff p 2‖ := by
    rw [hrot 2, norm_mul, norm_pow, hu_norm, one_pow, one_mul]
  have hinner_eq : taylorCoeff q 1 ^ 2 * starRingEnd ℂ (taylorCoeff q 2) =
      taylorCoeff p 1 ^ 2 * starRingEnd ℂ (taylorCoeff p 2) := by
    rw [hrot 1, hrot 2, map_mul, map_pow]
    have hu_conj : u * starRingEnd ℂ u = 1 := by
      rw [mul_comm, Complex.conj_mul', hu_norm, Complex.ofReal_one, one_pow]
    calc (u ^ 1 * taylorCoeff p 1) ^ 2 * (starRingEnd ℂ u ^ 2 * starRingEnd ℂ (taylorCoeff p 2))
        = (u * starRingEnd ℂ u) ^ 2 * (taylorCoeff p 1 ^ 2 * starRingEnd ℂ (taylorCoeff p 2)) := by
          ring
      _ = taylorCoeff p 1 ^ 2 * starRingEnd ℂ (taylorCoeff p 2) := by rw [hu_conj]; ring
  have hre_formula : (funcHermitianToeplitzDet f 3 1).re =
      1 - s ^ 2 / 8 * ‖taylorCoeff q 1‖ ^ 2 - s ^ 2 / 144 * ‖taylorCoeff q 2‖ ^ 2 +
        s ^ 3 / 288 * (taylorCoeff q 1 ^ 2 * starRingEnd ℂ (taylorCoeff q 2)).re +
        s ^ 4 / 288 * ‖taylorCoeff q 1‖ ^ 4 := by
    rw [hdet, Complex.ofReal_re, hnorm_p1, hnorm_p2, hinner_eq]
  obtain ⟨_, x, _, hx1, _, hq2_eq, _⟩ := exists_caratheodory_coeff_param hq
  have hnorm_q1 : ‖taylorCoeff q 1‖ = c := by rw [hq1_eq, norm_ofReal_of_nonneg hc0]
  set X : ℝ := 4 - c ^ 2
  have hq2_val : taylorCoeff q 2 = (((c ^ 2 + X * x.re) / 2 : ℝ) : ℂ) +
      ((X * x.im / 2 : ℝ) : ℂ) * Complex.I := by
    have hhalf : taylorCoeff q 2 = ((c : ℂ) ^ 2 + (X : ℂ) * x) / 2 := by
      rw [hq1_eq] at hq2_eq
      simp only [norm_ofReal_of_nonneg hc0] at hq2_eq
      linear_combination (1 / 2 : ℂ) * hq2_eq
    rw [hhalf, ← Complex.ofReal_pow]
    apply Complex.ext
    · simp
    · simp; ring
  have hq2_re : (taylorCoeff q 2).re = (c ^ 2 + X * x.re) / 2 := by
    rw [hq2_val]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hq2_im : (taylorCoeff q 2).im = X * x.im / 2 := by
    rw [hq2_val]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hq2_norm_sq : ‖taylorCoeff q 2‖ ^ 2 =
      ((c ^ 2 + X * x.re) ^ 2 + (X * x.im) ^ 2) / 4 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hq2_re, hq2_im]
    ring
  have hq_inner_re : (taylorCoeff q 1 ^ 2 * starRingEnd ℂ (taylorCoeff q 2)).re =
      c ^ 2 * (c ^ 2 + X * x.re) / 2 := by
    rw [hq1_eq, ← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, hq2_re]
    ring
  have hx_sq : x.re ^ 2 + x.im ^ 2 ≤ 1 := by
    have hnsq : x.re ^ 2 + x.im ^ 2 = ‖x‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    have hx_norm_sq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    linarith
  have hphi : (funcHermitianToeplitzDet f 3 1).re =
      1 - s ^ 2 / 8 * c ^ 2 + s ^ 2 * (2 * s ^ 2 + s - 1) / 576 * c ^ 4 +
        s ^ 2 * (s - 2) / 576 * c ^ 2 * X * x.re -
        s ^ 2 / 576 * X ^ 2 * (x.re ^ 2 + x.im ^ 2) := by
    rw [hre_formula, hnorm_q1, hq2_norm_sq, hq_inner_re]
    ring
  rw [hphi]
  exact ⟨poly_bound_D_lower hlam1 hc0 hc2 hx_sq, poly_bound_D_upper hlam1 hc0 hc2 hx_sq⟩

/-- Sharpness of Theorem D upper bound in Case I (`\cite[Theorem 5.1]{ALT2022}`): for
$1/2 \le \lambda \le (\sqrt{153} - 5)/8$, `ozakiLinearExtremal lam 0` attains value `1`. -/
theorem theoremD_hermitian_toeplitz_upper_sharp_case1 {lam : ℝ}
    (hlam1 : 1 / 2 ≤ lam) (hlam2 : lam ≤ (Real.sqrt 153 - 5) / 8) :
    let f : ℂ → ℂ := ozakiLinearExtremal lam 0
    IsOzakiCloseToConvex lam f ∧
      Complex.IsSchlicht f ∧
      (funcHermitianToeplitzDet f 3 1).re = 1 := by
  intro f
  have hlam_le1 : lam ≤ 1 := by
    have h153 : Real.sqrt 153 ≤ 13 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13)]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have h0 : ‖(0 : ℂ)‖ ≤ 1 := by simp
  have hf_oz := ozakiLinearExtremal_isOzakiCloseToConvex hlam1 hlam_le1 h0
  refine ⟨hf_oz, ozakiLinearExtremal_isSchlicht hlam1 hlam_le1 h0, ?_⟩
  obtain ⟨ha2, ha3, _⟩ := ozakiLinearExtremal_taylorCoeff lam h0
  have ha1 : taylorCoeff f 1 = 1 := by
    rw [taylorCoeff_def, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]
    exact hf_oz.2.2.2.2.1
  change (hermitianToeplitzDet (taylorCoeff f) 3 1).re = 1
  rw [hermitianToeplitzDet_three_one_eq ha1, ha2, ha3]; simp

/-- Sharpness of Theorem D upper bound in Case II (`\cite[Theorem 5.1]{ALT2022}`): for
$(\sqrt{153} - 5)/8 < \lambda \le 1$, `ozakiLinearExtremal lam 1` attains
$1 + \frac{(1 + 2\lambda)^2 (4\lambda^2 + 5\lambda - 8)}{18}$. -/
theorem theoremD_hermitian_toeplitz_upper_sharp_case2 {lam : ℝ}
    (hlam1 : (Real.sqrt 153 - 5) / 8 < lam) (hlam2 : lam ≤ 1) :
    let f : ℂ → ℂ := ozakiLinearExtremal lam 1
    IsOzakiCloseToConvex lam f ∧
      Complex.IsSchlicht f ∧
      (funcHermitianToeplitzDet f 3 1).re =
        1 + (1 + 2 * lam) ^ 2 * (4 * lam ^ 2 + 5 * lam - 8) / 18 := by
  intro f
  have hlam_ge : 1 / 2 ≤ lam := by
    have h153 : (9 : ℝ) ≤ Real.sqrt 153 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9)]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have h1 : ‖(1 : ℂ)‖ ≤ 1 := by simp
  have hf_oz := ozakiLinearExtremal_isOzakiCloseToConvex hlam_ge hlam2 h1
  refine ⟨hf_oz, ozakiLinearExtremal_isSchlicht hlam_ge hlam2 h1, ?_⟩
  obtain ⟨ha2, ha3, _⟩ := ozakiLinearExtremal_taylorCoeff lam h1
  have ha1 : taylorCoeff f 1 = 1 := by
    rw [taylorCoeff_def, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]
    exact hf_oz.2.2.2.2.1
  change (hermitianToeplitzDet (taylorCoeff f) 3 1).re = _
  rw [hermitianToeplitzDet_three_one_eq ha1, ha2, ha3, Complex.ofReal_re]
  have ha2_eq : (((1 : ℂ) * ((1 + 2 * lam : ℝ) : ℂ) / 2)) = (((1 + 2 * lam) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  have ha3_eq : (((1 : ℂ) ^ 2 * ((1 + lam : ℝ) : ℂ) * ((1 + 2 * lam : ℝ) : ℂ) / 3)) =
      (((1 + lam) * (1 + 2 * lam) / 3 : ℝ) : ℂ) := by push_cast; ring
  rw [ha2_eq, ha3_eq]; simp only [Complex.conj_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re, norm_ofReal_of_nonneg (by linarith : 0 ≤ (1 + 2 * lam) / 2),
    norm_ofReal_of_nonneg (by positivity : 0 ≤ (1 + lam) * (1 + 2 * lam) / 3)]; ring

/-- Sharpness of Theorem D lower bound (`\cite[Theorem 5.1]{ALT2022}`): for $1/2 \le \lambda \le 1$,
`ozakiQuadExtremal lam (2 * Real.sqrt ((2 * lam + 15) / (8 * lam * (2 * lam + 3))))` attains
$-\frac{(2\lambda - 1)^2 (2\lambda + 5)^2}{64\lambda(2\lambda + 3)}$. -/
theorem theoremD_hermitian_toeplitz_lower_sharp {lam : ℝ} (hlam1 : 1 / 2 ≤ lam) (hlam2 : lam ≤ 1) :
    let a : ℝ := 2 * Real.sqrt ((2 * lam + 15) / (8 * lam * (2 * lam + 3)))
    let f : ℂ → ℂ := ozakiQuadExtremal lam a
    |a| ≤ 2 ∧ IsOzakiCloseToConvex lam f ∧ Complex.IsSchlicht f ∧
      (funcHermitianToeplitzDet f 3 1).re =
        -(2 * lam - 1) ^ 2 * (2 * lam + 5) ^ 2 / (64 * lam * (2 * lam + 3)) := by
  intro a f
  have hden_pos : 0 < 8 * lam * (2 * lam + 3) := by positivity
  have hrad_nonneg : 0 ≤ (2 * lam + 15) / (8 * lam * (2 * lam + 3)) := by positivity
  have ha_nonneg : 0 ≤ a := by dsimp [a]; positivity
  have hrad_le1 : (2 * lam + 15) / (8 * lam * (2 * lam + 3)) ≤ 1 := by
    rw [div_le_one hden_pos]; nlinarith
  have ha_le : |a| ≤ 2 := by
    rw [abs_of_nonneg ha_nonneg, show (2 : ℝ) = 2 * 1 by ring]
    dsimp [a]; gcongr; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hrad_le1
  have hf_oz := ozakiQuadExtremal_isOzakiCloseToConvex hlam1 hlam2 ha_le
  refine ⟨ha_le, hf_oz, ozakiQuadExtremal_isSchlicht hlam1 hlam2 ha_le, ?_⟩
  obtain ⟨ha2, ha3, _⟩ := ozakiQuadExtremal_taylorCoeff lam ha_le
  have ha1 : taylorCoeff f 1 = 1 := by
    rw [taylorCoeff_def, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]
    exact hf_oz.2.2.2.2.1
  have ha_sq : a ^ 2 = 4 * (2 * lam + 15) / (8 * lam * (2 * lam + 3)) := by
    dsimp [a]; rw [mul_pow, Real.sq_sqrt hrad_nonneg]; ring
  change (hermitianToeplitzDet (taylorCoeff f) 3 1).re = _
  rw [hermitianToeplitzDet_three_one_eq ha1, ha2, ha3, Complex.ofReal_re]
  have ha2_eq : (((1 + 2 * lam : ℝ) : ℂ) * (a : ℂ) / 4) =
      (((1 + 2 * lam) * a / 4 : ℝ) : ℂ) := by push_cast; ring
  have ha3_eq : (((1 + 2 * lam : ℝ) : ℂ) * (((3 + 2 * lam : ℝ) : ℂ) * (a : ℂ) ^ 2 - 4) / 24) =
      (((1 + 2 * lam) * ((3 + 2 * lam) * a ^ 2 - 4) / 24 : ℝ) : ℂ) := by push_cast; ring
  rw [ha2_eq, ha3_eq]
  simp only [Complex.conj_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_ofReal]
  have hpoly :
      1 - 2 * (((1 + 2 * lam) * a / 4) * ((1 + 2 * lam) * a / 4)) +
        2 * (((1 + 2 * lam) * a / 4) ^ 2 * ((1 + 2 * lam) * ((3 + 2 * lam) * a ^ 2 - 4) / 24)) -
        ((1 + 2 * lam) * ((3 + 2 * lam) * a ^ 2 - 4) / 24) *
          ((1 + 2 * lam) * ((3 + 2 * lam) * a ^ 2 - 4) / 24) =
      1 - (1 + 2 * lam) ^ 2 / 36 -
        (1 + 2 * lam) ^ 2 * (2 * lam + 15) / 144 * a ^ 2 +
        (1 + 2 * lam) ^ 2 * lam * (2 * lam + 3) / 144 * (a ^ 2) ^ 2 := by ring
  rw [hpoly, ha_sq]
  have hlam_ne : lam ≠ 0 := by linarith
  have hlam3_ne : 2 * lam + 3 ≠ 0 := by linarith
  field_simp [hlam_ne, hlam3_ne]; ring

end TheoremD

/-! ### Theorem E: Generalized Zalcman functional $J_{2,3}(f)$ -/

section TheoremE

private lemma poly_bound_E_large {s c r c₀ : ℝ} (hs2 : 2 ≤ s) (hs3 : s ≤ 3)
    (hc0 : 0 ≤ c) (hc2 : c ≤ 2) (hr1 : r ≤ 1)
    (hc₀_nonneg : 0 ≤ c₀) (hc₀_sq : c₀ ^ 2 = 4 * (s + 6) / (3 * (4 - s) * (s + 2)))
    (hcase : 8 ≤ (s + 8) * c) :
    (s - 2) * (s + 1) * c ^ 3 + (s + 4) * c * (4 - c ^ 2) * r + 2 * c * (4 - c ^ 2) * r ^ 2 +
      4 * (4 - c ^ 2) * (1 - r ^ 2) ≤ 8 / 3 * (s + 6) * c₀ := by
  have hs4 : 0 < 4 - s := by linarith
  have hX0 : 0 ≤ 4 - c ^ 2 := by nlinarith
  have h2c : 0 ≤ 2 - c := by linarith
  have h1r : 0 ≤ 1 - r := by linarith
  have hr_le :
      (s - 2) * (s + 1) * c ^ 3 + (s + 4) * c * (4 - c ^ 2) * r + 2 * c * (4 - c ^ 2) * r ^ 2 +
        4 * (4 - c ^ 2) * (1 - r ^ 2) ≤
      4 * (s + 6) * c - (4 - s) * (s + 2) * c ^ 3 := by
    have hdiff :
        (4 * (s + 6) * c - (4 - s) * (s + 2) * c ^ 3) -
          ((s - 2) * (s + 1) * c ^ 3 + (s + 4) * c * (4 - c ^ 2) * r +
            2 * c * (4 - c ^ 2) * r ^ 2 + 4 * (4 - c ^ 2) * (1 - r ^ 2)) =
        (4 - c ^ 2) * (1 - r) * ((s + 8) * c - 8 + 2 * (2 - c) * (1 - r)) := by ring
    have hnn : 0 ≤ (4 - c ^ 2) * (1 - r) * ((s + 8) * c - 8 + 2 * (2 - c) * (1 - r)) := by
      have : 0 ≤ (s + 8) * c - 8 + 2 * (2 - c) * (1 - r) := by nlinarith
      positivity
    linarith
  have hc_le : 4 * (s + 6) * c - (4 - s) * (s + 2) * c ^ 3 ≤ 8 / 3 * (s + 6) * c₀ := by
    have hdiff :
        8 / 3 * (s + 6) * c₀ - (4 * (s + 6) * c - (4 - s) * (s + 2) * c ^ 3) =
        (4 - s) * (s + 2) * (c - c₀) ^ 2 * (c + 2 * c₀) := by
      have hexp :
          (4 - s) * (s + 2) * (c - c₀) ^ 2 * (c + 2 * c₀) =
          (4 - s) * (s + 2) * c ^ 3 - 3 * (4 - s) * (s + 2) * c * c₀ ^ 2 +
            2 * (4 - s) * (s + 2) * c₀ ^ 2 * c₀ := by ring
      rw [hexp, hc₀_sq]
      have hne1 : 4 - s ≠ 0 := hs4.ne'
      have hne2 : s + 2 ≠ 0 := by linarith
      field_simp [hne1, hne2]
      ring
    have hnn : 0 ≤ (4 - s) * (s + 2) * (c - c₀) ^ 2 * (c + 2 * c₀) := by
      have : 0 ≤ s + 2 := by linarith
      have : 0 ≤ c + 2 * c₀ := by linarith
      positivity
    linarith
  linarith

private lemma poly_bound_E_small_le {s c r c₀ : ℝ} (hs2 : 2 ≤ s) (hs3 : s ≤ 3)
    (hc0 : 0 ≤ c) (hc_twothirds : c ≤ 2 / 3) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hc₀_nonneg : 0 ≤ c₀) (hc₀_sq : c₀ ^ 2 = 4 * (s + 6) / (3 * (4 - s) * (s + 2))) :
    (s - 2) * (s + 1) * c ^ 3 + (s + 4) * c * (4 - c ^ 2) * r + 2 * c * (4 - c ^ 2) * r ^ 2 +
      4 * (4 - c ^ 2) * (1 - r ^ 2) ≤ 8 / 3 * (s + 6) * c₀ := by
  have hs4 : 0 < 4 - s := by linarith
  have hc₀_gt : 115 / 100 ≤ c₀ := by
    have hc₀_sq_ge : (115 / 100 : ℝ) ^ 2 ≤ c₀ ^ 2 := by
      rw [hc₀_sq, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (s - 2)]
    nlinarith
  clear hc₀_sq
  have hbig : 46 / 15 * (s + 6) ≤ 8 / 3 * (s + 6) * c₀ := by
    have h1 : 8 / 3 * (s + 6) * (115 / 100) ≤ 8 / 3 * (s + 6) * c₀ :=
      mul_le_mul_of_nonneg_left hc₀_gt (by positivity)
    linarith
  have hs2_nn : 0 ≤ s - 2 := by linarith
  have ht1 : (s - 2) * (s + 1) * c ^ 3 ≤ 32 / 27 * (s - 2) := by
    have hprod : (s + 1) * c ^ 3 ≤ 32 / 27 := by
      have hs_le4 : s + 1 ≤ 4 := by linarith
      have hc3_le : c ^ 3 ≤ (2 / 3) ^ 3 := by nlinarith [sq_nonneg c]
      nlinarith [sq_nonneg c]
    have hassoc : (s - 2) * (s + 1) * c ^ 3 = (s - 2) * ((s + 1) * c ^ 3) := by ring
    rw [hassoc]
    have hmul := mul_le_mul_of_nonneg_left hprod hs2_nn
    linarith
  have hbr_ub : 4 + (s + 4) * c * r - 2 * (2 - c) * r ^ 2 ≤ 145 / 24 := by
    have hsc : (s + 4) * c ≤ 14 / 3 := by nlinarith
    have hdiff :
        145 / 24 - (4 + (s + 4) * c * r - 2 * (2 - c) * r ^ 2) =
        (14 / 3 - (s + 4) * c) * r + 8 / 3 * (r - 7 / 8) ^ 2 +
          2 * (2 / 3 - c) * r ^ 2 := by ring
    have h1 : 0 ≤ (14 / 3 - (s + 4) * c) * r := by positivity
    have h2 : 0 ≤ 2 * (2 / 3 - c) * r ^ 2 := by positivity
    nlinarith [sq_nonneg (r - 7 / 8)]
  have hbr_nn : 0 ≤ 4 + (s + 4) * c * r - 2 * (2 - c) * r ^ 2 := by
    have h2r : 2 * (2 - c) * r ^ 2 ≤ 4 := by nlinarith [sq_nonneg r]
    have hscr : 0 ≤ (s + 4) * c * r := by positivity
    linarith
  have hX0 : 0 ≤ 4 - c ^ 2 := by nlinarith
  have hX_ub : 4 - c ^ 2 ≤ 4 := by nlinarith
  have ht2 : (4 - c ^ 2) * (4 + (s + 4) * c * r - 2 * (2 - c) * r ^ 2) ≤ 4 * (145 / 24) := by
    nlinarith
  have hrewrite :
      (s - 2) * (s + 1) * c ^ 3 + (s + 4) * c * (4 - c ^ 2) * r +
        2 * c * (4 - c ^ 2) * r ^ 2 + 4 * (4 - c ^ 2) * (1 - r ^ 2) =
      (s - 2) * (s + 1) * c ^ 3 + (4 - c ^ 2) * (4 + (s + 4) * c * r - 2 * (2 - c) * r ^ 2) := by
    ring
  rw [hrewrite]
  linarith

private lemma poly_bound_E_small_gt {s c r c₀ : ℝ} (hs2 : 2 ≤ s) (hs3 : s ≤ 3)
    (hc_twothirds : 2 / 3 < c) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hc₀_nonneg : 0 ≤ c₀) (hc₀_sq : c₀ ^ 2 = 4 * (s + 6) / (3 * (4 - s) * (s + 2)))
    (hcase : (s + 8) * c < 8) :
    (s - 2) * (s + 1) * c ^ 3 + (s + 4) * c * (4 - c ^ 2) * r + 2 * c * (4 - c ^ 2) * r ^ 2 +
      4 * (4 - c ^ 2) * (1 - r ^ 2) ≤ 8 / 3 * (s + 6) * c₀ := by
  have hs4 : 0 < 4 - s := by linarith
  have hc_lt : c < 4 / 5 := by nlinarith
  have hs2_nn : 0 ≤ s - 2 := by linarith
  have hsc_le : (s + 4) * c ≤ 24 / 5 + 3 / 5 * (s - 2) := by
    have h1 : (s + 8) * ((s + 4) * c) ≤ (s + 4) * 8 := by nlinarith
    have h2 : (s + 4) * 8 ≤ (s + 8) * (24 / 5 + 3 / 5 * (s - 2)) := by
      nlinarith [sq_nonneg (s - 2)]
    exact le_of_mul_le_mul_left (h1.trans h2) (by linarith : 0 < s + 8)
  have hbr_ub : 4 + (s + 4) * c * r - 2 * (2 - c) * r ^ 2 ≤ 33 / 5 + 3 / 5 * (s - 2) := by
    have hdiff :
        (33 / 5 + 3 / 5 * (s - 2)) - (4 + (s + 4) * c * r - 2 * (2 - c) * r ^ 2) =
        (24 / 5 + 3 / 5 * (s - 2) - (s + 4) * c) * r +
          12 / 5 * (r - 1) ^ 2 + 1 / 5 + 3 / 5 * (s - 2) * (1 - r) +
          2 * (4 / 5 - c) * r ^ 2 := by ring
    have h1 : 0 ≤ (24 / 5 + 3 / 5 * (s - 2) - (s + 4) * c) * r := by positivity
    have h2 : 0 ≤ 3 / 5 * (s - 2) * (1 - r) := by positivity
    have h3 : 0 ≤ 2 * (4 / 5 - c) * r ^ 2 := by positivity
    nlinarith [sq_nonneg (r - 1)]
  have hbr_nn : 0 ≤ 4 + (s + 4) * c * r - 2 * (2 - c) * r ^ 2 := by
    have h2r : 2 * (2 - c) * r ^ 2 ≤ 4 := by nlinarith [sq_nonneg r]
    have hscr : 0 ≤ (s + 4) * c * r := by positivity
    linarith
  have ht1 : (s - 2) * (s + 1) * c ^ 3 ≤ 21 / 10 * (s - 2) := by
    have hprod : (s + 1) * c ^ 3 ≤ 21 / 10 := by
      have hs_le4 : s + 1 ≤ 4 := by linarith
      have hc3_le : c ^ 3 ≤ (4 / 5) ^ 3 := by nlinarith [sq_nonneg c]
      nlinarith [sq_nonneg c]
    have hassoc : (s - 2) * (s + 1) * c ^ 3 = (s - 2) * ((s + 1) * c ^ 3) := by ring
    rw [hassoc]
    have hmul := mul_le_mul_of_nonneg_left hprod hs2_nn
    linarith
  have hX0 : 0 ≤ 4 - c ^ 2 := by nlinarith
  have hX_ub : 4 - c ^ 2 ≤ 32 / 9 := by nlinarith
  have ht2 : (4 - c ^ 2) * (4 + (s + 4) * c * r - 2 * (2 - c) * r ^ 2) ≤
      (32 / 9) * (33 / 5 + 3 / 5 * (s - 2)) := by nlinarith
  have hrewrite :
      (s - 2) * (s + 1) * c ^ 3 + (s + 4) * c * (4 - c ^ 2) * r +
        2 * c * (4 - c ^ 2) * r ^ 2 + 4 * (4 - c ^ 2) * (1 - r ^ 2) =
      (s - 2) * (s + 1) * c ^ 3 + (4 - c ^ 2) * (4 + (s + 4) * c * r - 2 * (2 - c) * r ^ 2) := by
    ring
  have hQ_lin :
      (s - 2) * (s + 1) * c ^ 3 + (s + 4) * c * (4 - c ^ 2) * r +
        2 * c * (4 - c ^ 2) * r ^ 2 + 4 * (4 - c ^ 2) * (1 - r ^ 2) ≤
      352 / 15 + 127 / 30 * (s - 2) := by
    rw [hrewrite]; linarith
  by_cases hs_mid : s ≤ 12 / 5
  · have hc₀_gt : 115 / 100 ≤ c₀ := by
      have hc₀_sq_ge : (115 / 100 : ℝ) ^ 2 ≤ c₀ ^ 2 := by
        rw [hc₀_sq, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (s - 2)]
      nlinarith
    have hbig : 46 / 15 * (s + 6) ≤ 8 / 3 * (s + 6) * c₀ := by
      have h1 : 8 / 3 * (s + 6) * (115 / 100) ≤ 8 / 3 * (s + 6) * c₀ :=
        mul_le_mul_of_nonneg_left hc₀_gt (by positivity)
      linarith
    linarith
  · push Not at hs_mid
    have hc₀_gt2 : 5 / 4 ≤ c₀ := by
      have hc₀_sq_ge : (5 / 4 : ℝ) ^ 2 ≤ c₀ ^ 2 := by
        rw [hc₀_sq, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (s - 12 / 5)]
      nlinarith
    have hbig2 : 10 / 3 * (s + 6) ≤ 8 / 3 * (s + 6) * c₀ := by
      have h1 : 8 / 3 * (s + 6) * (5 / 4) ≤ 8 / 3 * (s + 6) * c₀ :=
        mul_le_mul_of_nonneg_left hc₀_gt2 (by positivity)
      linarith
    linarith

private lemma poly_bound_E {s c r c₀ : ℝ} (hs2 : 2 ≤ s) (hs3 : s ≤ 3)
    (hc0 : 0 ≤ c) (hc2 : c ≤ 2) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hc₀_nonneg : 0 ≤ c₀) (hc₀_sq : c₀ ^ 2 = 4 * (s + 6) / (3 * (4 - s) * (s + 2))) :
    let X := 4 - c ^ 2
    (s - 2) * (s + 1) * c ^ 3 + (s + 4) * c * X * r + 2 * c * X * r ^ 2 +
      4 * X * (1 - r ^ 2) ≤ 8 / 3 * (s + 6) * c₀ := by
  dsimp only
  by_cases hcase : 8 ≤ (s + 8) * c
  · exact poly_bound_E_large hs2 hs3 hc0 hc2 hr1 hc₀_nonneg hc₀_sq hcase
  · by_cases hc_twothirds : c ≤ 2 / 3
    · exact poly_bound_E_small_le hs2 hs3 hc0 hc_twothirds hr0 hr1 hc₀_nonneg hc₀_sq
    · exact poly_bound_E_small_gt hs2 hs3 (not_le.mp hc_twothirds) hr0 hr1 hc₀_nonneg hc₀_sq
        (not_le.mp hcase)

/-- **Theorem E (`\cite[Theorem 6.1]{ALT2022}`).** For $f \in \mathcal{F}_O(\lambda)$ with
$1/2 \le \lambda \le 1$,
$\lvert J_{2,3}(f) \rvert \le \frac{(1 + 2\lambda)(7 + 2\lambda)\sqrt{7 + 2\lambda}}
{36\sqrt{3(9 - 4\lambda^2)}}$. -/
theorem theoremE_zalcman {lam : ℝ} {f : ℂ → ℂ} (hf : IsOzakiCloseToConvex lam f) :
    ‖funcZalcman f 2 3‖ ≤
      (1 + 2 * lam) * (7 + 2 * lam) * Real.sqrt (7 + 2 * lam) /
        (36 * Real.sqrt (3 * (9 - 4 * lam ^ 2))) := by
  have hlam1 : 1 / 2 ≤ lam := hf.1
  have hlam2 : lam ≤ 1 := hf.2.1
  obtain ⟨p, hp, hzalc⟩ := exists_caratheodory_funcZalcman_two_three hf
  obtain ⟨q, u, c, hq, hu_norm, hc0, hc2, hq1_eq, hrot⟩ := exists_caratheodory_rotate_real_p1 hp
  set s : ℝ := 1 + 2 * lam
  have hs2 : 2 ≤ s := by dsimp [s]; linarith
  have hs3 : s ≤ 3 := by dsimp [s]; linarith
  set sc : ℂ := (s : ℂ)
  have hrot_zalc :
      sc ^ 3 / 192 * taylorCoeff q 1 ^ 3 -
        sc ^ 2 / 96 * taylorCoeff q 1 * taylorCoeff q 2 -
        sc / 24 * taylorCoeff q 3 =
      u ^ 3 * funcZalcman f 2 3 := by
    rw [hzalc, hrot 1, hrot 2, hrot 3]
    ring
  have hnorm_eq : ‖funcZalcman f 2 3‖ =
      ‖sc ^ 3 / 192 * taylorCoeff q 1 ^ 3 -
        sc ^ 2 / 96 * taylorCoeff q 1 * taylorCoeff q 2 -
        sc / 24 * taylorCoeff q 3‖ := by
    rw [hrot_zalc, norm_mul, norm_pow, hu_norm, one_pow, one_mul]
  obtain ⟨_, x, y, hx1, hy1, hq2_eq, hq3_eq⟩ := exists_caratheodory_coeff_param hq
  have hnorm_q1 : ‖taylorCoeff q 1‖ = c := by rw [hq1_eq, norm_ofReal_of_nonneg hc0]
  have hconj_q1 : starRingEnd ℂ (taylorCoeff q 1) = (c : ℂ) := by
    rw [hq1_eq, Complex.conj_ofReal]
  set X : ℝ := 4 - c ^ 2
  have hX0 : 0 ≤ X := by dsimp [X]; nlinarith
  have hq2_val : taylorCoeff q 2 = ((c : ℂ) ^ 2 + (X : ℂ) * x) / 2 := by
    rw [hq1_eq] at hq2_eq
    simp only [norm_ofReal_of_nonneg hc0] at hq2_eq
    linear_combination (1 / 2 : ℂ) * hq2_eq
  have hq3_val : taylorCoeff q 3 =
      ((c : ℂ) ^ 3 + 2 * (X : ℂ) * (c : ℂ) * x - (X : ℂ) * (c : ℂ) * x ^ 2 +
        2 * (X : ℂ) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * y) / 4 := by
    rw [hq1_eq] at hq3_eq
    simp only [norm_ofReal_of_nonneg hc0, Complex.conj_ofReal] at hq3_eq
    linear_combination (1 / 4 : ℂ) * hq3_eq
  set r : ℝ := ‖x‖
  have hr0 : 0 ≤ r := norm_nonneg x
  have h1r2 : 0 ≤ 1 - r ^ 2 := by nlinarith
  set hA : ℝ := (s - 2) * (s + 1) * c ^ 3
  set hB : ℝ := -((s + 4) * c * X)
  set hC : ℝ := 2 * c * X
  set hD : ℝ := -(4 * X * (1 - r ^ 2))
  have hexpand :
      sc ^ 3 / 192 * taylorCoeff q 1 ^ 3 -
        sc ^ 2 / 96 * taylorCoeff q 1 * taylorCoeff q 2 -
        sc / 24 * taylorCoeff q 3 =
      (sc / 192) * ((hA : ℂ) + (hB : ℂ) * x + (hC : ℂ) * x ^ 2 + (hD : ℂ) * y) := by
    rw [hq1_eq, hq2_val, hq3_val]
    dsimp only [hA, hB, hC, hD, X, sc, r]
    push_cast
    ring
  have hA_ge : 0 ≤ hA := by dsimp [hA]; positivity
  have hB_le : hB ≤ 0 := by
    have hpos : 0 ≤ (s + 4) * c * X := by positivity
    dsimp [hB]; linarith
  have hC_ge : 0 ≤ hC := by dsimp [hC]; positivity
  have hD_le : hD ≤ 0 := by
    have hpos : 0 ≤ 4 * X * (1 - r ^ 2) := by positivity
    dsimp [hD]; linarith
  have htri : ‖(hA : ℂ) + (hB : ℂ) * x + (hC : ℂ) * x ^ 2 + (hD : ℂ) * y‖ ≤
      (s - 2) * (s + 1) * c ^ 3 + (s + 4) * c * X * r + 2 * c * X * r ^ 2 +
        4 * X * (1 - r ^ 2) := by
    calc ‖(hA : ℂ) + (hB : ℂ) * x + (hC : ℂ) * x ^ 2 + (hD : ℂ) * y‖
        ≤ ‖(hA : ℂ) + (hB : ℂ) * x + (hC : ℂ) * x ^ 2‖ + ‖(hD : ℂ) * y‖ := norm_add_le _ _
      _ ≤ ‖(hA : ℂ) + (hB : ℂ) * x‖ + ‖(hC : ℂ) * x ^ 2‖ + ‖(hD : ℂ)‖ * ‖y‖ := by
          rw [norm_mul]; gcongr; exact norm_add_le _ _
      _ ≤ ‖(hA : ℂ)‖ + ‖(hB : ℂ) * x‖ + ‖(hC : ℂ)‖ * ‖x ^ 2‖ + ‖(hD : ℂ)‖ * 1 := by
          rw [norm_mul]; gcongr; exact norm_add_le _ _
      _ = hA + (-hB) * r + hC * r ^ 2 + (-hD) := by
          rw [norm_mul, norm_pow, norm_ofReal_of_nonneg hA_ge, norm_ofReal_of_nonpos hB_le,
            norm_ofReal_of_nonneg hC_ge, norm_ofReal_of_nonpos hD_le, mul_one]
      _ = (s - 2) * (s + 1) * c ^ 3 + (s + 4) * c * X * r + 2 * c * X * r ^ 2 +
            4 * X * (1 - r ^ 2) := by
          dsimp [hA, hB, hC, hD]; ring
  set c₀ : ℝ := 2 * Real.sqrt ((2 * lam + 7) / (3 * (9 - 4 * lam ^ 2)))
  have hden0 : 0 < 3 * (9 - 4 * lam ^ 2) := by nlinarith
  have hc₀_nonneg : 0 ≤ c₀ := by dsimp [c₀]; positivity
  have hc₀_sq : c₀ ^ 2 = 4 * (s + 6) / (3 * (4 - s) * (s + 2)) := by
    dsimp [c₀]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hs4 : 4 - s = 3 - 2 * lam := by dsimp [s]; ring
    have hs2' : s + 2 = 3 + 2 * lam := by dsimp [s]; ring
    have hs6 : s + 6 = 2 * lam + 7 := by dsimp [s]; ring
    have h9 : 9 - 4 * lam ^ 2 = (3 - 2 * lam) * (3 + 2 * lam) := by ring
    rw [hs4, hs2', hs6, h9]
    have hne1 : 3 - 2 * lam ≠ 0 := by linarith
    have hne2 : 3 + 2 * lam ≠ 0 := by linarith
    field_simp [hne1, hne2]
    norm_num
  have htarget :
      (s / 192) * (8 / 3 * (s + 6) * c₀) =
      (1 + 2 * lam) * (7 + 2 * lam) * Real.sqrt (7 + 2 * lam) /
        (36 * Real.sqrt (3 * (9 - 4 * lam ^ 2))) := by
    have hsqrt_div : Real.sqrt ((2 * lam + 7) / (3 * (9 - 4 * lam ^ 2))) =
        Real.sqrt (7 + 2 * lam) / Real.sqrt (3 * (9 - 4 * lam ^ 2)) := by
      rw [show 2 * lam + 7 = 7 + 2 * lam by ring, Real.sqrt_div (by linarith)]
    dsimp only [c₀, s]
    rw [hsqrt_div]
    ring
  have hsc_norm : ‖sc / 192‖ = s / 192 := by
    have hreal : sc / 192 = ((s / 192 : ℝ) : ℂ) := by dsimp [sc]; push_cast; ring
    rw [hreal, norm_ofReal_of_nonneg (by positivity)]
  rw [hnorm_eq, hexpand, norm_mul, hsc_norm, ← htarget]
  gcongr
  exact htri.trans (poly_bound_E hs2 hs3 hc0 hc2 hr0 hx1 hc₀_nonneg hc₀_sq)

/-- Sharpness of Theorem E (`\cite[Theorem 6.1]{ALT2022}`): for $1/2 \le \lambda \le 1$, the
quadratic extremal mapping
`ozakiQuadExtremal lam (2 * Real.sqrt ((2 * lam + 7) / (3 * (9 - 4 * lam ^ 2))))` belongs to
`IsOzakiCloseToConvex lam` and `Complex.IsSchlicht`, and attains equality in `theoremE_zalcman`. -/
theorem theoremE_zalcman_sharp {lam : ℝ} (hlam1 : 1 / 2 ≤ lam) (hlam2 : lam ≤ 1) :
    let u₀ : ℝ := 2 * Real.sqrt ((2 * lam + 7) / (3 * (9 - 4 * lam ^ 2)))
    let f : ℂ → ℂ := ozakiQuadExtremal lam u₀
    |u₀| ≤ 2 ∧
      IsOzakiCloseToConvex lam f ∧
      Complex.IsSchlicht f ∧
      ‖funcZalcman f 2 3‖ =
        (1 + 2 * lam) * (7 + 2 * lam) * Real.sqrt (7 + 2 * lam) /
          (36 * Real.sqrt (3 * (9 - 4 * lam ^ 2))) := by
  intro u₀ f
  have hden_pos : 0 < 3 * (9 - 4 * lam ^ 2) := by nlinarith
  have hrad_nonneg : 0 ≤ (2 * lam + 7) / (3 * (9 - 4 * lam ^ 2)) := by positivity
  have hu₀_nonneg : 0 ≤ u₀ := by dsimp [u₀]; positivity
  have hrad_le1 : (2 * lam + 7) / (3 * (9 - 4 * lam ^ 2)) ≤ 1 := by
    rw [div_le_one hden_pos]
    nlinarith
  have hu₀_le : |u₀| ≤ 2 := by
    rw [abs_of_nonneg hu₀_nonneg]
    have hsq1 : Real.sqrt ((2 * lam + 7) / (3 * (9 - 4 * lam ^ 2))) ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hrad_le1
    dsimp [u₀]; linarith
  refine ⟨hu₀_le, ozakiQuadExtremal_isOzakiCloseToConvex hlam1 hlam2 hu₀_le,
    ozakiQuadExtremal_isSchlicht hlam1 hlam2 hu₀_le, ?_⟩
  obtain ⟨ha2, ha3, ha4⟩ := ozakiQuadExtremal_taylorCoeff lam hu₀_le
  have hu₀_sq : u₀ ^ 2 = 4 * (2 * lam + 7) / (3 * (9 - 4 * lam ^ 2)) := by
    dsimp [u₀]; rw [mul_pow, Real.sq_sqrt hrad_nonneg]; ring
  have hzalc_eq : funcZalcman f 2 3 = ((u₀ * (1 + 2 * lam) * (7 + 2 * lam) / 72 : ℝ) : ℂ) := by
    change zalcmanFunctional (taylorCoeff f) 2 3 = _
    rw [zalcmanFunctional_two_three_eq, ha2, ha3, ha4]
    have hreal :
        (1 + 2 * lam) * u₀ / 4 * ((1 + 2 * lam) * ((3 + 2 * lam) * u₀ ^ 2 - 4) / 24) -
          (1 + 2 * lam) * u₀ * ((3 + 2 * lam) * (5 + 2 * lam) * u₀ ^ 2 -
            12 * (3 + 2 * lam)) / 192 =
        u₀ * (1 + 2 * lam) * (7 + 2 * lam) / 72 := by
      have hfac :
          (1 + 2 * lam) * u₀ / 4 * ((1 + 2 * lam) * ((3 + 2 * lam) * u₀ ^ 2 - 4) / 24) -
            (1 + 2 * lam) * u₀ * ((3 + 2 * lam) * (5 + 2 * lam) * u₀ ^ 2 -
              12 * (3 + 2 * lam)) / 192 =
          u₀ * (1 + 2 * lam) / 192 *
            (2 * (1 + 2 * lam) * ((3 + 2 * lam) * u₀ ^ 2 - 4) -
              ((3 + 2 * lam) * (5 + 2 * lam) * u₀ ^ 2 - 12 * (3 + 2 * lam))) := by ring
      rw [hfac, hu₀_sq]
      apply mul_left_cancel₀ (show (72 * (3 * (9 - 4 * lam ^ 2)) : ℝ) ≠ 0 by nlinarith)
      have hinv : (3 * (9 - 4 * lam ^ 2)) * (3 * (9 - 4 * lam ^ 2))⁻¹ = 1 :=
        mul_inv_cancel₀ hden_pos.ne'
      calc (72 * (3 * (9 - 4 * lam ^ 2))) *
            (u₀ * (1 + 2 * lam) / 192 *
              (2 * (1 + 2 * lam) *
                  ((3 + 2 * lam) * (4 * (2 * lam + 7) / (3 * (9 - 4 * lam ^ 2))) - 4) -
                ((3 + 2 * lam) * (5 + 2 * lam) *
                  (4 * (2 * lam + 7) / (3 * (9 - 4 * lam ^ 2))) - 12 * (3 + 2 * lam))))
          = u₀ * (1 + 2 * lam) * 3 / 8 *
              ((3 * (9 - 4 * lam ^ 2)) * (3 * (9 - 4 * lam ^ 2))⁻¹ *
                  (4 * (2 * lam + 7) *
                    (2 * (1 + 2 * lam) * (3 + 2 * lam) - (3 + 2 * lam) * (5 + 2 * lam))) +
                (3 * (9 - 4 * lam ^ 2)) * (12 * (3 + 2 * lam) - 8 * (1 + 2 * lam))) := by
              rw [div_eq_mul_inv]; ring
        _ = (72 * (3 * (9 - 4 * lam ^ 2))) * (u₀ * (1 + 2 * lam) * (7 + 2 * lam) / 72) := by
              rw [hinv]; ring
    exact_mod_cast hreal
  have hnonneg : 0 ≤ u₀ * (1 + 2 * lam) * (7 + 2 * lam) / 72 := by positivity
  rw [hzalc_eq, norm_ofReal_of_nonneg hnonneg]
  have hsqrt_div : Real.sqrt ((2 * lam + 7) / (3 * (9 - 4 * lam ^ 2))) =
      Real.sqrt (7 + 2 * lam) / Real.sqrt (3 * (9 - 4 * lam ^ 2)) := by
    rw [show 2 * lam + 7 = 7 + 2 * lam by ring, Real.sqrt_div (by linarith)]
  dsimp only [u₀]; rw [hsqrt_div]; ring

end TheoremE

end Papers.arxiv_2607_12511
