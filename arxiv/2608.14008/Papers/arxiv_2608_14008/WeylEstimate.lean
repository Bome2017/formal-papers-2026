module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ushangi Goginava, "Cesaro Means along
   Polynomial Subsequences of Fourier Partial Sums at Lebesgue Points", arXiv:2608.14008v1,
   https://arxiv.org/abs/2608.14008v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Polynomial Weyl Exponential-Sum Estimate

This module formalizes the polynomial Weyl exponential-sum estimate under standard Lean axioms
for real polynomials of degree `r ≥ 2` with leading coefficient `c * t` (`c ≠ 0`, `0 < t ≤ 1`),
uniformly in the lower-order coefficients and summation length `L ≥ 1`.

The proof proceeds completely elementarily via:
1. A discrete Kusmin--Landau bound for monotonic phase increments separated from multiples of `2π`.
2. Partitioning of quadratic polynomial sums (`r = 2`) into `2π`-intervals with border caps and
   interior Kusmin--Landau sums.
3. The Weyl--van der Corput `A`-process differencing inequality on finite intervals.
4. Polynomial shift-differencing degree reduction and an inductive van der Corput `r`-th
   difference step (`r - 1 → r` for `r ≥ 3`).

## Main declarations

- `Papers.«arxiv-2608.14008».exists_polynomial_weyl_estimate`: the uniform polynomial Weyl
  exponential-sum bound for degree `r ≥ 2` and leading coefficient `c * t`.
- `Papers.«arxiv-2608.14008».exists_quadratic_weyl_estimate`: concrete `r = 2` specialization of
  the polynomial Weyl estimate.
- `Papers.«arxiv-2608.14008».norm_quadratic_weyl_sum_benchmark`: concrete quadratic Weyl sum
  evaluation and non-trivial cancellation witness.

## Source correspondence

- `Cesaro_polynomial_subsequences.tex`, Lemma 2 (`\label{Weyl}`,
  `\eqref{weyl-estimate}`): `Papers.«arxiv-2608.14008».exists_polynomial_weyl_estimate`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_14008

/-! ### Conjugation symmetry and basic trigonometric identities -/

private lemma norm_sum_exp_I_mul_neg (L : ℕ) (f : ℕ → ℝ) :
    ‖∑ j ∈ Finset.range L, Complex.exp (Complex.I * ((-f j : ℝ) : ℂ))‖ =
      ‖∑ j ∈ Finset.range L, Complex.exp (Complex.I * (f j : ℂ))‖ := by
  have hconj : star (∑ j ∈ Finset.range L, Complex.exp (Complex.I * (f j : ℂ))) =
      ∑ j ∈ Finset.range L, Complex.exp (Complex.I * ((-f j : ℝ) : ℂ)) := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
    ring_nf
  rw [← hconj, norm_star]

private lemma inv_exp_I_mul_sub_one_eq {θ : ℝ} (hsin : Real.sin (θ / 2) ≠ 0) :
    (Complex.exp (Complex.I * (θ : ℂ)) - 1)⁻¹ =
      (-(1 / 2 : ℝ) : ℂ) -
        Complex.I * ((Real.cos (θ / 2) / (2 * Real.sin (θ / 2)) : ℝ) : ℂ) := by
  set s : ℝ := Real.sin (θ / 2)
  set c : ℝ := Real.cos (θ / 2)
  apply inv_eq_of_mul_eq_one_left
  have hcis : Complex.exp (Complex.I * (θ : ℂ)) =
      ((c ^ 2 - s ^ 2 : ℝ) : ℂ) + ((2 * s * c : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I, show θ = 2 * (θ / 2) by ring,
      Real.cos_two_mul', Real.sin_two_mul]
  have hpyth : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
  have hre : (-(1 / 2 : ℝ)) * (c ^ 2 - s ^ 2 - 1) + (c / (2 * s)) * (2 * s * c) = 1 := by
    field_simp [hsin]; nlinarith [hpyth]
  have him : (-(1 / 2 : ℝ)) * (2 * s * c) - (c / (2 * s)) * (c ^ 2 - s ^ 2 - 1) = 0 := by
    field_simp [hsin]; linear_combination -c * hpyth
  rw [hcis,
    show ((c ^ 2 - s ^ 2 : ℝ) : ℂ) + ((2 * s * c : ℝ) : ℂ) * Complex.I - 1 =
      ((c ^ 2 - s ^ 2 - 1 : ℝ) : ℂ) + ((2 * s * c : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show ((-(1 / 2 : ℝ) : ℂ) - Complex.I * ((c / (2 * s) : ℝ) : ℂ)) *
        (((c ^ 2 - s ^ 2 - 1 : ℝ) : ℂ) + ((2 * s * c : ℝ) : ℂ) * Complex.I) =
      ((-(1 / 2 : ℝ)) * (c ^ 2 - s ^ 2 - 1) : ℝ) -
        ((c / (2 * s)) * (2 * s * c) : ℝ) * Complex.I ^ 2 +
        (((-(1 / 2 : ℝ)) * (2 * s * c) - (c / (2 * s)) * (c ^ 2 - s ^ 2 - 1) : ℝ) : ℂ) *
          Complex.I by push_cast; ring,
    Complex.I_sq, him, Complex.ofReal_zero, zero_mul, add_zero, mul_neg_one, sub_neg_eq_add,
    ← Complex.ofReal_add, hre, Complex.ofReal_one]

private lemma sin_shift_int_mul_pi (x : ℝ) (m : ℤ) :
    Real.sin (x + (m : ℝ) * Real.pi) = (-1 : ℝ) ^ m * Real.sin x := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, Real.sin_add_pi, ih,
      zpow_add₀ (by norm_num), zpow_one]; ring
  | pred k ih =>
    rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, ← add_sub_assoc, Real.sin_sub_pi, ih,
      zpow_sub₀ (by norm_num), zpow_one]; ring

private lemma abs_sin_half_ge_of_mem_interval {θ δ : ℝ} {m : ℤ}
    (hδ0 : 0 < δ) (hδ_pi : δ ≤ Real.pi / 2)
    (hlo : 2 * Real.pi * (m : ℝ) + δ ≤ θ) (hhi : θ ≤ 2 * Real.pi * ((m : ℝ) + 1) - δ) :
    Real.sin (δ / 2) ≤ |Real.sin (θ / 2)| := by
  set u : ℝ := θ / 2 - (m : ℝ) * Real.pi
  have hsin_eq : |Real.sin (θ / 2)| = Real.sin u := by
    rw [show θ / 2 = u + (m : ℝ) * Real.pi by dsimp [u]; ring, sin_shift_int_mul_pi,
      abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by dsimp [u]; linarith) (by dsimp [u]; linarith))]
  rw [hsin_eq]
  rcases le_or_gt u (Real.pi / 2) with hu | hu
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hu
      (by dsimp [u]; linarith)
  · rw [← Real.sin_pi_sub u]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
      (by dsimp [u]; linarith)

private lemma norm_inv_exp_I_sub_one_diff_eq {θ₁ θ₂ δ : ℝ} {m : ℤ}
    (hδ0 : 0 < δ) (hδ_pi : δ ≤ Real.pi / 2)
    (hlo₁ : 2 * Real.pi * (m : ℝ) + δ ≤ θ₁) (hhi₂ : θ₂ ≤ 2 * Real.pi * ((m : ℝ) + 1) - δ)
    (hle : θ₁ ≤ θ₂) :
    ‖(Complex.exp (Complex.I * (θ₂ : ℂ)) - 1)⁻¹ -
        (Complex.exp (Complex.I * (θ₁ : ℂ)) - 1)⁻¹‖ =
      Real.cos (θ₁ / 2) / (2 * Real.sin (θ₁ / 2)) -
        Real.cos (θ₂ / 2) / (2 * Real.sin (θ₂ / 2)) := by
  have hsin_δ : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hsin₁_ne : Real.sin (θ₁ / 2) ≠ 0 := fun h0 ↦ by
    have := abs_sin_half_ge_of_mem_interval hδ0 hδ_pi hlo₁ (hle.trans hhi₂)
    rw [h0, abs_zero] at this; linarith
  have hsin₂_ne : Real.sin (θ₂ / 2) ≠ 0 := fun h0 ↦ by
    have := abs_sin_half_ge_of_mem_interval hδ0 hδ_pi (hlo₁.trans hle) hhi₂
    rw [h0, abs_zero] at this; linarith
  have hsub : (Complex.exp (Complex.I * (θ₂ : ℂ)) - 1)⁻¹ -
      (Complex.exp (Complex.I * (θ₁ : ℂ)) - 1)⁻¹ =
      Complex.I * ((Real.cos (θ₁ / 2) / (2 * Real.sin (θ₁ / 2)) -
        Real.cos (θ₂ / 2) / (2 * Real.sin (θ₂ / 2)) : ℝ) : ℂ) := by
    rw [inv_exp_I_mul_sub_one_eq hsin₂_ne, inv_exp_I_mul_sub_one_eq hsin₁_ne]; push_cast; ring
  set u₁ : ℝ := θ₁ / 2 - (m : ℝ) * Real.pi
  set u₂ : ℝ := θ₂ / 2 - (m : ℝ) * Real.pi
  have hu₁ : 0 < Real.sin u₁ :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp [u₁]; linarith) (by dsimp [u₁]; linarith)
  have hu₂ : 0 < Real.sin u₂ :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp [u₂]; linarith) (by dsimp [u₂]; linarith)
  have hprod_pos : 0 < (2 * Real.sin (θ₁ / 2)) * (2 * Real.sin (θ₂ / 2)) := by
    have hs1 : Real.sin (θ₁ / 2) = (-1 : ℝ) ^ m * Real.sin u₁ := by
      rw [show θ₁ / 2 = u₁ + (m : ℝ) * Real.pi by dsimp [u₁]; ring, sin_shift_int_mul_pi]
    have hs2 : Real.sin (θ₂ / 2) = (-1 : ℝ) ^ m * Real.sin u₂ := by
      rw [show θ₂ / 2 = u₂ + (m : ℝ) * Real.pi by dsimp [u₂]; ring, sin_shift_int_mul_pi]
    have hsq : ((-1 : ℝ) ^ m) * ((-1 : ℝ) ^ m) = 1 := by
      rw [← zpow_add₀ (by norm_num), show m + m = 2 * m by ring, zpow_mul]; norm_num
    calc (0 : ℝ) < 4 * (Real.sin u₁ * Real.sin u₂) := by positivity
      _ = (2 * ((-1 : ℝ) ^ m * Real.sin u₁)) * (2 * ((-1 : ℝ) ^ m * Real.sin u₂)) := by
          linear_combination -4 * Real.sin u₁ * Real.sin u₂ * hsq
      _ = (2 * Real.sin (θ₁ / 2)) * (2 * Real.sin (θ₂ / 2)) := by rw [hs1, hs2]
  have hanti : Real.cos (θ₂ / 2) / (2 * Real.sin (θ₂ / 2)) ≤
      Real.cos (θ₁ / 2) / (2 * Real.sin (θ₁ / 2)) := by
    have hdiff_nn : 0 ≤ Real.cos (θ₁ / 2) / (2 * Real.sin (θ₁ / 2)) -
        Real.cos (θ₂ / 2) / (2 * Real.sin (θ₂ / 2)) := by
      rw [div_sub_div _ _ (mul_ne_zero two_ne_zero hsin₁_ne) (mul_ne_zero two_ne_zero hsin₂_ne)]
      refine div_nonneg ?_ hprod_pos.le
      have hnum : Real.cos (θ₁ / 2) * (2 * Real.sin (θ₂ / 2)) -
          2 * Real.sin (θ₁ / 2) * Real.cos (θ₂ / 2) = 2 * Real.sin ((θ₂ - θ₁) / 2) := by
        rw [show (θ₂ - θ₁) / 2 = θ₂ / 2 - θ₁ / 2 by ring, Real.sin_sub]; ring
      rw [hnum]
      have hsin_nn : 0 ≤ Real.sin ((θ₂ - θ₁) / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      linarith
    linarith
  rw [hsub, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr hanti)]

/-! ### Discrete Kusmin--Landau inequality and quadratic base case (`k = 2`) -/

private lemma norm_sum_Icc_exp_le_kusmin_landau {A B : ℕ} {u : ℕ → ℝ} {m : ℤ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ_pi : δ ≤ Real.pi / 2)
    (hrange : ∀ j, A ≤ j → j < B →
      2 * Real.pi * (m : ℝ) + δ ≤ u (j + 1) - u j ∧
        u (j + 1) - u j ≤ 2 * Real.pi * ((m : ℝ) + 1) - δ)
    (hmono : ∀ j, A ≤ j → j + 1 < B → u (j + 1) - u j ≤ u (j + 2) - u (j + 1)) :
    ‖∑ j ∈ Finset.Icc A B, Complex.exp (Complex.I * (u j : ℂ))‖ ≤ 1 + 2 * Real.pi / δ := by
  by_cases hAB : B ≤ A
  · have hsub : Finset.Icc A B ⊆ {A} := fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; rw [Finset.mem_singleton]; omega
    calc ‖∑ j ∈ Finset.Icc A B, Complex.exp (Complex.I * (u j : ℂ))‖
        ≤ ∑ j ∈ Finset.Icc A B, ‖Complex.exp (Complex.I * (u j : ℂ))‖ := norm_sum_le _ _
      _ = ((Finset.Icc A B).card : ℝ) := by
          simp [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      _ ≤ 1 := by exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
      _ ≤ 1 + 2 * Real.pi / δ := le_add_of_nonneg_right (by positivity)
  push Not at hAB
  set z : ℕ → ℂ := fun j ↦ Complex.exp (Complex.I * (u j : ℂ))
  set θ : ℕ → ℝ := fun j ↦ u (j + 1) - u j
  set w : ℕ → ℂ := fun j ↦ (Complex.exp (Complex.I * (θ j : ℂ)) - 1)⁻¹
  have hz_norm : ∀ j, ‖z j‖ = 1 := fun j ↦ by
    dsimp [z]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hsin_δ : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hsin_ge_lin : δ / Real.pi ≤ Real.sin (δ / 2) := by
    calc δ / Real.pi = 2 / Real.pi * (δ / 2) := by ring
      _ ≤ Real.sin (δ / 2) := Real.mul_le_sin (by linarith) (by linarith)
  have hw_norm : ∀ j, A ≤ j → j < B → ‖w j‖ ≤ 1 / (2 * Real.sin (δ / 2)) := by
    intro j hjA hjB
    obtain ⟨hlo, hhi⟩ := hrange j hjA hjB
    have hsin_ge := abs_sin_half_ge_of_mem_interval hδ0 hδ_pi hlo hhi
    dsimp [w]
    rw [norm_inv, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (two_pos : (0 : ℝ) < 2), ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hstep : ∀ j, A ≤ j → j < B → z j = w j * (z (j + 1) - z j) := by
    intro j hjA hjB
    obtain ⟨hlo, hhi⟩ := hrange j hjA hjB
    have hsin_ge := abs_sin_half_ge_of_mem_interval hδ0 hδ_pi hlo hhi
    have hne : Complex.exp (Complex.I * (θ j : ℂ)) - 1 ≠ 0 := fun hz0 ↦ by
      have h0 : ‖Complex.exp (Complex.I * (θ j : ℂ)) - 1‖ = 0 := by rw [hz0, norm_zero]
      rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (two_pos : (0 : ℝ) < 2)] at h0
      linarith
    have hz_next : z (j + 1) = z j * Complex.exp (Complex.I * (θ j : ℂ)) := by
      dsimp [z, θ]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    dsimp [w]
    rw [hz_next, ← mul_sub_one, mul_left_comm, inv_mul_cancel₀ hne, mul_one]
  set K : ℕ := B - 1
  have hAK : A ≤ K := by omega
  have hBK : B = K + 1 := by omega
  have habel : ∀ M : ℕ, A ≤ M → ∑ j ∈ Finset.Icc A M, w j * (z (j + 1) - z j) =
      w M * z (M + 1) - w A * z A - ∑ j ∈ Finset.Ico A M, (w (j + 1) - w j) * z (j + 1) := by
    intro M hAM
    induction M with
    | zero =>
      obtain rfl : A = 0 := by omega
      simp; ring
    | succ r ih =>
      by_cases hr : r < A
      · obtain rfl : A = r + 1 := by omega
        simp; ring
      · push Not at hr
        rw [show Finset.Icc A (r + 1) = insert (r + 1) (Finset.Icc A r) by
            ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), ih hr,
          show Finset.Ico A (r + 1) = insert r (Finset.Ico A r) by
            ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp)]; ring
  have hIcc_split : Finset.Icc A B = insert B (Finset.Icc A K) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  change ‖∑ j ∈ Finset.Icc A B, z j‖ ≤ 1 + 2 * Real.pi / δ
  have hsum_step : ∑ j ∈ Finset.Icc A K, z j =
      ∑ j ∈ Finset.Icc A K, w j * (z (j + 1) - z j) :=
    Finset.sum_congr rfl fun j hj ↦ hstep j (Finset.mem_Icc.mp hj).1 (by
      have := (Finset.mem_Icc.mp hj).2; omega)
  rw [hIcc_split, Finset.sum_insert (by simp; omega), hsum_step, habel K hAK, ← hBK]
  set cotHalf : ℕ → ℝ := fun j ↦ Real.cos (θ j / 2) / (2 * Real.sin (θ j / 2))
  have hcot_abs : ∀ j, A ≤ j → j ≤ K → |cotHalf j| ≤ 1 / (2 * Real.sin (δ / 2)) := by
    intro j hjA hjK
    obtain ⟨hlo, hhi⟩ := hrange j hjA (by omega)
    have hsin_ge := abs_sin_half_ge_of_mem_interval hδ0 hδ_pi hlo hhi
    dsimp [cotHalf]
    rw [abs_div, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    calc |Real.cos (θ j / 2)| / (2 * |Real.sin (θ j / 2)|)
        ≤ 1 / (2 * |Real.sin (θ j / 2)|) :=
          div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by linarith)
      _ ≤ 1 / (2 * Real.sin (δ / 2)) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have htele_sum : ∀ M : ℕ, A ≤ M →
      ∑ j ∈ Finset.Ico A M, (cotHalf j - cotHalf (j + 1)) = cotHalf A - cotHalf M := by
    intro M hAM
    induction M with
    | zero =>
      obtain rfl : A = 0 := by omega
      simp
    | succ r ih =>
      by_cases hr : r < A
      · obtain rfl : A = r + 1 := by omega
        simp
      · push Not at hr
        rw [show Finset.Ico A (r + 1) = insert r (Finset.Ico A r) by
            ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), ih hr]; ring
  have htele_norm :
      ‖∑ j ∈ Finset.Ico A K, (w (j + 1) - w j) * z (j + 1)‖ ≤ 1 / Real.sin (δ / 2) := by
    calc ‖∑ j ∈ Finset.Ico A K, (w (j + 1) - w j) * z (j + 1)‖
        ≤ ∑ j ∈ Finset.Ico A K, ‖(w (j + 1) - w j) * z (j + 1)‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.Ico A K, ‖w (j + 1) - w j‖ :=
          Finset.sum_congr rfl fun j _ ↦ by rw [norm_mul, hz_norm, mul_one]
      _ = ∑ j ∈ Finset.Ico A K, (cotHalf j - cotHalf (j + 1)) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Ico] at hj
          exact norm_inv_exp_I_sub_one_diff_eq hδ0 hδ_pi
            (hrange j hj.1 (by omega)).1 (hrange (j + 1) (by omega) (by omega)).2
            (hmono j hj.1 (by omega))
      _ = cotHalf A - cotHalf K := htele_sum K hAK
      _ ≤ |cotHalf A| + |cotHalf K| := by linarith [le_abs_self (cotHalf A), neg_le_abs (cotHalf K)]
      _ ≤ 1 / (2 * Real.sin (δ / 2)) + 1 / (2 * Real.sin (δ / 2)) :=
          add_le_add (hcot_abs A le_rfl hAK) (hcot_abs K hAK le_rfl)
      _ = 1 / Real.sin (δ / 2) := by field_simp [hsin_δ.ne']; ring
  have hwK : ‖w K * z B‖ ≤ 1 / (2 * Real.sin (δ / 2)) := by
    rw [norm_mul, hz_norm, mul_one]; exact hw_norm K hAK (by omega)
  have hwA : ‖w A * z A‖ ≤ 1 / (2 * Real.sin (δ / 2)) := by
    rw [norm_mul, hz_norm, mul_one]; exact hw_norm A le_rfl hAB
  have h1 := norm_add_le (z B)
    (w K * z B - w A * z A - ∑ j ∈ Finset.Ico A K, (w (j + 1) - w j) * z (j + 1))
  have h2 := norm_sub_le (w K * z B - w A * z A)
    (∑ j ∈ Finset.Ico A K, (w (j + 1) - w j) * z (j + 1))
  have h3 := norm_sub_le (w K * z B) (w A * z A)
  rw [hz_norm] at h1
  have hsin_sum : 1 / (2 * Real.sin (δ / 2)) + 1 / (2 * Real.sin (δ / 2)) + 1 / Real.sin (δ / 2) =
      2 / Real.sin (δ / 2) := by field_simp [hsin_δ.ne']; ring
  have hpi_bound : 2 / Real.sin (δ / 2) ≤ 2 * Real.pi / δ := by
    calc 2 / Real.sin (δ / 2) ≤ 2 / (δ / Real.pi) :=
          div_le_div_of_nonneg_left zero_le_two (div_pos hδ0 Real.pi_pos) hsin_ge_lin
      _ = 2 * Real.pi / δ := by field_simp [hδ0.ne', Real.pi_ne_zero]
  linarith

private lemma quadratic_forward_diff_eval (P : Polynomial ℝ) (hdeg : P.natDegree = 2) (x : ℝ) :
    P.eval (x + 1) - P.eval x =
      2 * P.leadingCoeff * x + (P.leadingCoeff + P.coeff 1) := by
  have hexp : ∀ y : ℝ, P.eval y = P.coeff 0 + P.coeff 1 * y + P.leadingCoeff * y ^ 2 := fun y ↦ by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg.le)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
    rw [← Polynomial.coeff_natDegree, hdeg]
  rw [hexp (x + 1), hexp x]; ring

private lemma norm_sum_quadratic_weyl_le {P : Polynomial ℝ} {lam : ℝ} {L : ℕ}
    (hdeg : P.natDegree = 2) (hlead : P.leadingCoeff = lam)
    (hlam0 : 0 < lam) (hlam_hi : lam ≤ Real.pi / 8) (hL : 1 ≤ L) :
    ‖∑ j ∈ Finset.range L, Complex.exp (Complex.I * ((P.eval (j : ℝ) : ℝ) : ℂ))‖ ≤
      40 * ((L : ℝ) * lam ^ (1 / 2 : ℝ) + (L : ℝ) ^ (1 - (1 / 2 : ℝ)) +
        lam ^ (-(1 / 2 : ℝ)) * (L : ℝ) ^ (1 - 2 * (1 / 2 : ℝ))) := by
  set u : ℕ → ℝ := fun j ↦ P.eval (j : ℝ)
  set θ : ℕ → ℝ := fun j ↦ u (j + 1) - u j
  have hθ_eq : ∀ j : ℕ, θ j = 2 * lam * (j : ℝ) + (lam + P.coeff 1) := fun j ↦ by
    dsimp [θ, u]
    rw [Nat.cast_add, Nat.cast_one, quadratic_forward_diff_eval P hdeg (j : ℝ), hlead]
  have hθ_diff : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ →
      θ j₂ - θ j₁ = 2 * lam * ((j₂ - j₁ : ℕ) : ℝ) := fun j₁ j₂ hle ↦ by
    rw [hθ_eq j₁, hθ_eq j₂, Nat.cast_sub hle]; ring
  have hθ_mono : Monotone θ := fun j₁ j₂ hle ↦ by
    have hd := hθ_diff j₁ j₂ hle
    linarith [show 0 ≤ 2 * lam * ((j₂ - j₁ : ℕ) : ℝ) by positivity]
  set δ : ℝ := Real.sqrt (2 * Real.pi * lam)
  have hδ0 : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hδ_pi : δ ≤ Real.pi / 2 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.pi / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
  set m₀ : ℤ := ⌊θ 0 / (2 * Real.pi)⌋
  set m₁ : ℤ := ⌊θ (L - 1) / (2 * Real.pi)⌋
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hm_le : m₀ ≤ m₁ := Int.floor_mono
    (div_le_div_of_nonneg_right (hθ_mono (Nat.zero_le _)) h2pi_pos.le)
  set Ms : Finset ℤ := Finset.Icc m₀ m₁
  have hMs_card : (Ms.card : ℝ) ≤ (L : ℝ) * lam + 2 := by
    have hcard_eq : (Ms.card : ℝ) = ((m₁ - m₀ : ℤ) : ℝ) + 1 := by
      dsimp [Ms]; rw [Int.card_Icc m₀ m₁]
      have hcast : (((m₁ + 1 - m₀).toNat : ℕ) : ℝ) = ((m₁ + 1 - m₀ : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (a := m₁ + 1 - m₀) (by omega)
      rw [hcast]; push_cast; ring
    have hm1_le : (m₁ : ℝ) ≤ θ (L - 1) / (2 * Real.pi) := Int.floor_le _
    have hm0_gt : θ 0 / (2 * Real.pi) - 1 < (m₀ : ℝ) := Int.sub_one_lt_floor _
    have hdiff_θ : (θ (L - 1) - θ 0) / (2 * Real.pi) ≤ (L : ℝ) * lam / Real.pi := by
      rw [hθ_diff 0 (L - 1) (Nat.zero_le _), Nat.sub_zero]
      have hL1 : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L 1
      calc 2 * lam * ((L - 1 : ℕ) : ℝ) / (2 * Real.pi)
          = ((L - 1 : ℕ) : ℝ) * lam / Real.pi := by field_simp [Real.pi_ne_zero]
        _ ≤ (L : ℝ) * lam / Real.pi :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hL1 hlam0.le) Real.pi_pos.le
    have hlamL : (L : ℝ) * lam / Real.pi ≤ (L : ℝ) * lam :=
      div_le_self (by positivity) (by linarith [Real.pi_gt_three])
    have hspan : ((m₁ - m₀ : ℤ) : ℝ) ≤ (L : ℝ) * lam + 1 := by
      push_cast
      linarith [show θ (L - 1) / (2 * Real.pi) - θ 0 / (2 * Real.pi) =
        (θ (L - 1) - θ 0) / (2 * Real.pi) by ring]
    linarith
  set B_left : ℤ → Finset ℕ := fun m ↦
    (Finset.range L).filter (fun j ↦ 2 * Real.pi * (m : ℝ) ≤ θ j ∧ θ j < 2 * Real.pi * (m : ℝ) + δ)
  set B_right : ℤ → Finset ℕ := fun m ↦
    (Finset.range L).filter
      (fun j ↦ 2 * Real.pi * ((m : ℝ) + 1) - δ < θ j ∧ θ j < 2 * Real.pi * ((m : ℝ) + 1))
  set G_int : ℤ → Finset ℕ := fun m ↦
    (Finset.range L).filter
      (fun j ↦ 2 * Real.pi * (m : ℝ) + δ ≤ θ j ∧ θ j ≤ 2 * Real.pi * ((m : ℝ) + 1) - δ)
  set Bucket : ℤ → Finset ℕ := fun m ↦ B_left m ∪ B_right m ∪ G_int m
  have hcov : Finset.range L ⊆ Ms.biUnion Bucket := by
    intro j hj
    have hj_lt : j < L := Finset.mem_range.mp hj
    set m : ℤ := ⌊θ j / (2 * Real.pi)⌋
    have hm_mem : m ∈ Ms := Finset.mem_Icc.mpr
      ⟨Int.floor_mono (div_le_div_of_nonneg_right (hθ_mono (Nat.zero_le j)) h2pi_pos.le),
        Int.floor_mono (div_le_div_of_nonneg_right (hθ_mono (by omega)) h2pi_pos.le)⟩
    have hlo_m : 2 * Real.pi * (m : ℝ) ≤ θ j := by
      linarith [(le_div_iff₀ h2pi_pos).mp (Int.floor_le (θ j / (2 * Real.pi)))]
    have hhi_m : θ j < 2 * Real.pi * ((m : ℝ) + 1) := by
      linarith [(div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (θ j / (2 * Real.pi)))]
    rw [Finset.mem_biUnion]; refine ⟨m, hm_mem, ?_⟩
    simp only [Bucket, Finset.mem_union, B_left, B_right, G_int, Finset.mem_filter]
    by_cases h1 : θ j < 2 * Real.pi * (m : ℝ) + δ
    · exact Or.inl (Or.inl ⟨hj, hlo_m, h1⟩)
    · by_cases h2 : 2 * Real.pi * ((m : ℝ) + 1) - δ < θ j
      · exact Or.inl (Or.inr ⟨hj, h2, hhi_m⟩)
      · exact Or.inr ⟨hj, le_of_not_gt h1, le_of_not_gt h2⟩
  have hsub_range : Ms.biUnion Bucket ⊆ Finset.range L := fun j hj ↦ by
    rcases Finset.mem_biUnion.mp hj with ⟨m, _, hjm⟩
    simp only [Bucket, Finset.mem_union, B_left, B_right, G_int, Finset.mem_filter] at hjm
    rcases hjm with ((⟨hjL, _⟩ | ⟨hjL, _⟩) | ⟨hjL, _⟩) <;> exact hjL
  have hrange_eq : Finset.range L = Ms.biUnion Bucket := Finset.Subset.antisymm hcov hsub_range
  have hdisj_buckets : (Ms : Set ℤ).PairwiseDisjoint Bucket := by
    intro m₁' _ m₂' _ hne
    change Disjoint (Bucket m₁') (Bucket m₂')
    rw [Finset.disjoint_left]; intro j hj1 hj2
    have hbounds : ∀ m : ℤ, j ∈ Bucket m →
        2 * Real.pi * (m : ℝ) ≤ θ j ∧ θ j < 2 * Real.pi * ((m : ℝ) + 1) := fun m hjm ↦ by
      simp only [Bucket, Finset.mem_union, B_left, B_right, G_int, Finset.mem_filter] at hjm
      rcases hjm with ((⟨_, h1, h2⟩ | ⟨_, h1, h2⟩) | ⟨_, h1, h2⟩)
      · exact ⟨h1, by linarith [hδ_pi, Real.pi_pos]⟩
      · exact ⟨by linarith [hδ_pi, Real.pi_pos], h2⟩
      · exact ⟨by linarith, by linarith⟩
    obtain ⟨h1lo, h1hi⟩ := hbounds m₁' hj1
    obtain ⟨h2lo, h2hi⟩ := hbounds m₂' hj2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (m₁' : ℝ) + 1 ≤ (m₂' : ℝ) := by exact_mod_cast hlt
      nlinarith [Real.pi_pos]
    · have : (m₂' : ℝ) + 1 ≤ (m₁' : ℝ) := by exact_mod_cast hgt
      nlinarith [Real.pi_pos]
  have hspan_card : ∀ S : Finset ℕ, (∀ j₁ ∈ S, ∀ j₂ ∈ S, θ j₂ - θ j₁ ≤ δ) →
      (S.card : ℝ) ≤ δ / (2 * lam) + 1 := by
    intro S hspan
    by_cases hne : S.Nonempty
    · set a := S.min' hne; set b := S.max' hne
      have hab : a ≤ b := Finset.min'_le S b (Finset.max'_mem S hne)
      have hsub_ab : S ⊆ Finset.Icc a b := fun j hj ↦
        Finset.mem_Icc.mpr ⟨Finset.min'_le S j hj, Finset.le_max' S j hj⟩
      have hcard_le : (S.card : ℝ) ≤ ((b - a : ℕ) : ℝ) + 1 := by
        exact_mod_cast ((Finset.card_le_card hsub_ab).trans (by rw [Nat.card_Icc])).trans_eq
          (by omega)
      have hsp := hspan a (Finset.min'_mem S hne) b (Finset.max'_mem S hne)
      rw [hθ_diff a b hab] at hsp
      have hba : ((b - a : ℕ) : ℝ) ≤ δ / (2 * lam) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
  have hBleft_card : ∀ m : ℤ, ((B_left m).card : ℝ) ≤ δ / (2 * lam) + 1 := fun m ↦
    hspan_card (B_left m) fun j₁ hj₁ j₂ hj₂ ↦ by
      simp only [B_left, Finset.mem_filter] at hj₁ hj₂; linarith
  have hBright_card : ∀ m : ℤ, ((B_right m).card : ℝ) ≤ δ / (2 * lam) + 1 := fun m ↦
    hspan_card (B_right m) fun j₁ hj₁ j₂ hj₂ ↦ by
      simp only [B_right, Finset.mem_filter] at hj₁ hj₂; linarith
  have hGint_bound : ∀ m : ℤ,
      ‖∑ j ∈ G_int m, Complex.exp (Complex.I * (u j : ℂ))‖ ≤ 1 + 2 * Real.pi / δ := by
    intro m
    by_cases hne : (G_int m).Nonempty
    · set A := (G_int m).min' hne; set B := (G_int m).max' hne
      have hA_mem : A ∈ G_int m := Finset.min'_mem (G_int m) hne
      have hB_mem : B ∈ G_int m := Finset.max'_mem (G_int m) hne
      have hG_eq : G_int m = Finset.Icc A B := by
        ext j
        refine ⟨fun hj ↦ Finset.mem_Icc.mpr
          ⟨Finset.min'_le (G_int m) j hj, Finset.le_max' (G_int m) j hj⟩, fun hj ↦ ?_⟩
        rw [Finset.mem_Icc] at hj
        simp only [G_int, Finset.mem_filter, Finset.mem_range] at hA_mem hB_mem ⊢
        exact ⟨by omega, hA_mem.2.1.trans (hθ_mono hj.1), (hθ_mono hj.2).trans hB_mem.2.2⟩
      rw [hG_eq]
      refine norm_sum_Icc_exp_le_kusmin_landau (m := m) hδ0 hδ_pi (fun j hjA hjB ↦ ?_)
        (fun j _ _ ↦ hθ_mono (Nat.le_succ j))
      have hj_mem : j ∈ G_int m := hG_eq ▸ Finset.mem_Icc.mpr ⟨hjA, hjB.le⟩
      exact (Finset.mem_filter.mp hj_mem).2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]; positivity
  have hbucket_bound : ∀ m : ℤ,
      ‖∑ j ∈ Bucket m, Complex.exp (Complex.I * (u j : ℂ))‖ ≤
        3 + δ / lam + 2 * Real.pi / δ := by
    intro m
    have hd1 : Disjoint (B_left m) (B_right m) := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      simp only [B_left, B_right, Finset.mem_filter] at hj1 hj2; linarith [hδ_pi]
    have hd2 : Disjoint (B_left m ∪ B_right m) (G_int m) :=
      Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        simp only [Finset.mem_union, B_left, B_right, G_int, Finset.mem_filter] at hj1 hj2
        rcases hj1 with ⟨_, _, hlt⟩ | ⟨_, hgt, _⟩ <;> linarith [hj2.2.1, hj2.2.2]
    dsimp [Bucket]; rw [Finset.sum_union hd2, Finset.sum_union hd1]
    have htri1 := norm_add_le
      ((∑ j ∈ B_left m, Complex.exp (Complex.I * (u j : ℂ))) +
        ∑ j ∈ B_right m, Complex.exp (Complex.I * (u j : ℂ)))
      (∑ j ∈ G_int m, Complex.exp (Complex.I * (u j : ℂ)))
    have htri2 := norm_add_le (∑ j ∈ B_left m, Complex.exp (Complex.I * (u j : ℂ)))
      (∑ j ∈ B_right m, Complex.exp (Complex.I * (u j : ℂ)))
    have hbl : ‖∑ j ∈ B_left m, Complex.exp (Complex.I * (u j : ℂ))‖ ≤ δ / (2 * lam) + 1 :=
      (norm_sum_le _ _).trans
        (by simpa [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I] using hBleft_card m)
    have hbr : ‖∑ j ∈ B_right m, Complex.exp (Complex.I * (u j : ℂ))‖ ≤ δ / (2 * lam) + 1 :=
      (norm_sum_le _ _).trans
        (by simpa [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I] using hBright_card m)
    have hgi := hGint_bound m
    have hdiv_add : δ / (2 * lam) + δ / (2 * lam) = δ / lam := by field_simp [hlam0.ne']; ring
    linarith
  have hfactor : 3 + δ / lam + 2 * Real.pi / δ ≤ 10 * lam ^ (-(1 / 2 : ℝ)) := by
    have hlam_inv_sqrt : lam ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt lam := by
      rw [Real.rpow_neg hlam0.le, ← Real.sqrt_eq_rpow, one_div]
    have hsqrt_lam_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
    have h1 : δ / lam = Real.sqrt (2 * Real.pi) * (1 / Real.sqrt lam) := by
      rw [div_eq_iff hlam0.ne']
      calc δ = Real.sqrt (2 * Real.pi) * Real.sqrt lam :=
            Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) lam
        _ = Real.sqrt (2 * Real.pi) * (1 / Real.sqrt lam) * (Real.sqrt lam * Real.sqrt lam) := by
            field_simp [hsqrt_lam_pos.ne']
        _ = Real.sqrt (2 * Real.pi) * (1 / Real.sqrt lam) * lam := by
            rw [Real.mul_self_sqrt hlam0.le]
    have h2 : 2 * Real.pi / δ = Real.sqrt (2 * Real.pi) * (1 / Real.sqrt lam) := by
      rw [div_eq_iff hδ0.ne']
      calc 2 * Real.pi = Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) :=
            (Real.mul_self_sqrt (by positivity)).symm
        _ = Real.sqrt (2 * Real.pi) * (1 / Real.sqrt lam) *
              (Real.sqrt (2 * Real.pi) * Real.sqrt lam) := by
            field_simp [hsqrt_lam_pos.ne']
        _ = Real.sqrt (2 * Real.pi) * (1 / Real.sqrt lam) * δ := by
            dsimp [δ]; rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) lam]
    have hsqrt_2pi : Real.sqrt (2 * Real.pi) ≤ 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
    have hsqrt_lam_le1 : Real.sqrt lam ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
    have hone_le : 1 ≤ 1 / Real.sqrt lam := (one_le_div hsqrt_lam_pos).mpr hsqrt_lam_le1
    rw [hlam_inv_sqrt, h1, h2]; nlinarith
  change ‖∑ j ∈ Finset.range L, Complex.exp (Complex.I * (u j : ℂ))‖ ≤ _
  rw [hrange_eq, Finset.sum_biUnion hdisj_buckets]
  have htotal : ‖∑ m ∈ Ms, ∑ j ∈ Bucket m, Complex.exp (Complex.I * (u j : ℂ))‖ ≤
      ((L : ℝ) * lam + 2) * (10 * lam ^ (-(1 / 2 : ℝ))) := by
    calc ‖∑ m ∈ Ms, ∑ j ∈ Bucket m, Complex.exp (Complex.I * (u j : ℂ))‖
        ≤ ∑ m ∈ Ms, ‖∑ j ∈ Bucket m, Complex.exp (Complex.I * (u j : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Ms, (10 * lam ^ (-(1 / 2 : ℝ))) :=
          Finset.sum_le_sum fun m _ ↦ (hbucket_bound m).trans hfactor
      _ = (Ms.card : ℝ) * (10 * lam ^ (-(1 / 2 : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((L : ℝ) * lam + 2) * (10 * lam ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_right hMs_card (by positivity)
  have hlam_prod : lam * lam ^ (-(1 / 2 : ℝ)) = lam ^ (1 / 2 : ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one lam]
    rw [← Real.rpow_add hlam0]; norm_num
  have hL_pow0 : (L : ℝ) ^ (1 - 2 * (1 / 2 : ℝ)) = 1 := by norm_num
  have hL_nn : 0 ≤ (L : ℝ) ^ (1 - (1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg L) _
  calc ‖∑ m ∈ Ms, ∑ j ∈ Bucket m, Complex.exp (Complex.I * (u j : ℂ))‖
      ≤ 10 * (L : ℝ) * (lam * lam ^ (-(1 / 2 : ℝ))) + 20 * lam ^ (-(1 / 2 : ℝ)) := by
          linarith [htotal, show ((L : ℝ) * lam + 2) * (10 * lam ^ (-(1 / 2 : ℝ))) =
            10 * (L : ℝ) * (lam * lam ^ (-(1 / 2 : ℝ))) + 20 * lam ^ (-(1 / 2 : ℝ)) by ring]
    _ = 10 * ((L : ℝ) * lam ^ (1 / 2 : ℝ)) +
          20 * (lam ^ (-(1 / 2 : ℝ)) * (L : ℝ) ^ (1 - 2 * (1 / 2 : ℝ))) := by
          rw [hlam_prod, hL_pow0]; ring
    _ ≤ 40 * ((L : ℝ) * lam ^ (1 / 2 : ℝ) + (L : ℝ) ^ (1 - (1 / 2 : ℝ)) +
          lam ^ (-(1 / 2 : ℝ)) * (L : ℝ) ^ (1 - 2 * (1 / 2 : ℝ))) := by
          nlinarith [show 0 ≤ (L : ℝ) * lam ^ (1 / 2 : ℝ) by positivity,
            show 0 ≤ lam ^ (-(1 / 2 : ℝ)) * (L : ℝ) ^ (1 - 2 * (1 / 2 : ℝ)) by positivity]

/-! ### Weyl--van der Corput `A`-process inequality -/

private lemma norm_sq_sum_eq_re_double_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, (f i * star (f j)).re := by
  have h1 : ‖∑ i ∈ s, f i‖ ^ 2 = ((∑ i ∈ s, f i) * star (∑ i ∈ s, f i)).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [h1, star_sum, Finset.sum_mul]; simp only [Finset.mul_sum, Complex.re_sum]

private lemma sum_Ico_int_shift_support {a b : ℤ} {M d : ℕ} {f : ℤ → ℂ}
    (ha : a ≤ -(d : ℤ)) (hb : (M : ℤ) - (d : ℤ) ≤ b)
    (hsupp : ∀ m : ℤ, ¬(0 ≤ m ∧ m < (M : ℤ)) → f m = 0) :
    ∑ n ∈ Finset.Ico a b, f (n + (d : ℤ)) = ∑ j ∈ Finset.range M, f (j : ℤ) := by
  have hfilt := (Finset.sum_filter_of_ne (s := Finset.Ico a b)
    (p := fun n ↦ 0 ≤ n + (d : ℤ) ∧ n + (d : ℤ) < (M : ℤ))
    (f := fun n ↦ f (n + (d : ℤ))) fun n _ hne ↦ by
      by_contra hnot; exact hne (hsupp (n + (d : ℤ)) hnot)).symm
  rw [hfilt]
  refine Finset.sum_nbij (fun n ↦ (n + (d : ℤ)).toNat)
    (fun n hn ↦ by rw [Finset.mem_filter] at hn; rw [Finset.mem_range]; omega)
    (fun n₁ hn₁ n₂ hn₂ heq ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
      have h3 := congrArg (Nat.cast : ℕ → ℤ) heq
      rw [Int.toNat_of_nonneg hn₁.2.1, Int.toNat_of_nonneg hn₂.2.1] at h3; omega)
    (fun j hj ↦ ?_)
    (fun n hn ↦ by rw [Finset.mem_filter] at hn; rw [Int.toNat_of_nonneg hn.2.1])
  rw [Set.mem_image]; rw [Finset.mem_coe, Finset.mem_range] at hj
  refine ⟨(j : ℤ) - (d : ℤ), ?_, by omega⟩
  rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
  exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩

private lemma norm_sum_range_sq_le_van_der_corput {L H : ℕ} {v : ℕ → ℂ}
    (hH1 : 1 ≤ H) (hHL : H ≤ L) (hv : ∀ j < L, ‖v j‖ ≤ 1) :
    ‖∑ j ∈ Finset.range L, v j‖ ^ 2 ≤
      2 * (L : ℝ) ^ 2 / (H : ℝ) +
        4 * (L : ℝ) / (H : ℝ) *
          ∑ h ∈ Finset.Ico 1 H, ‖∑ j ∈ Finset.range (L - h), v (j + h) * star (v j)‖ := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH1
  set v' : ℤ → ℂ := fun m ↦ if 0 ≤ m ∧ m < (L : ℤ) then v m.toNat else 0
  set J : Finset ℤ := Finset.Ico (-(H : ℤ)) (L : ℤ)
  have hJ_card : (J.card : ℝ) ≤ 2 * (L : ℝ) := by
    have hc : J.card = L + H := by dsimp [J]; rw [Int.card_Ico]; omega
    rw [hc, Nat.cast_add]; linarith [show (H : ℝ) ≤ (L : ℝ) from Nat.cast_le.mpr hHL]
  have hv'_shift : ∀ h < H, ∑ n ∈ J, v' (n + (h : ℤ)) = ∑ j ∈ Finset.range L, v j := fun h hh ↦ by
    rw [sum_Ico_int_shift_support (M := L) (by omega) (by omega) (fun m hm ↦ by simp [v', hm])]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjL : j < L := Finset.mem_range.mp hj
    simp [v', show (0 : ℤ) ≤ (j : ℤ) ∧ (j : ℤ) < (L : ℤ) by omega]
  have havg : (H : ℂ) * ∑ j ∈ Finset.range L, v j =
      ∑ n ∈ J, ∑ h ∈ Finset.range H, v' (n + (h : ℤ)) := by
    rw [Finset.sum_comm]
    calc (H : ℂ) * ∑ j ∈ Finset.range L, v j
        = ∑ _h ∈ Finset.range H, ∑ j ∈ Finset.range L, v j := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ∑ h ∈ Finset.range H, ∑ n ∈ J, v' (n + (h : ℤ)) :=
            Finset.sum_congr rfl fun h hh ↦ (hv'_shift h (Finset.mem_range.mp hh)).symm
  have hcs : (H : ℝ) ^ 2 * ‖∑ j ∈ Finset.range L, v j‖ ^ 2 ≤
      2 * (L : ℝ) * ∑ n ∈ J, ‖∑ h ∈ Finset.range H, v' (n + (h : ℤ))‖ ^ 2 := by
    calc (H : ℝ) ^ 2 * ‖∑ j ∈ Finset.range L, v j‖ ^ 2
        = ‖∑ n ∈ J, ∑ h ∈ Finset.range H, v' (n + (h : ℤ))‖ ^ 2 := by
            rw [← havg, norm_mul, Complex.norm_natCast, mul_pow]
      _ ≤ (∑ n ∈ J, ‖∑ h ∈ Finset.range H, v' (n + (h : ℤ))‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (J.card : ℝ) * ∑ n ∈ J, ‖∑ h ∈ Finset.range H, v' (n + (h : ℤ))‖ ^ 2 :=
            sq_sum_le_card_mul_sum_sq
      _ ≤ 2 * (L : ℝ) * ∑ n ∈ J, ‖∑ h ∈ Finset.range H, v' (n + (h : ℤ))‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hJ_card (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  set W : ℕ → ℝ := fun h ↦ ‖∑ j ∈ Finset.range (L - h), v (j + h) * star (v j)‖
  set T : ℕ → ℕ → ℝ := fun h₁ h₂ ↦ (∑ n ∈ J, v' (n + (h₁ : ℤ)) * star (v' (n + (h₂ : ℤ)))).re
  have hT_symm : ∀ h₁ h₂, T h₁ h₂ = T h₂ h₁ := fun h₁ h₂ ↦ by
    dsimp [T]; simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hconj : star (v' (n + (h₂ : ℤ)) * star (v' (n + (h₁ : ℤ)))) =
        v' (n + (h₁ : ℤ)) * star (v' (n + (h₂ : ℤ))) := by rw [star_mul, star_star, mul_comm]
    calc (v' (n + (h₁ : ℤ)) * star (v' (n + (h₂ : ℤ)))).re
        = (star (v' (n + (h₂ : ℤ)) * star (v' (n + (h₁ : ℤ))))).re := by rw [hconj]
      _ = (v' (n + (h₂ : ℤ)) * star (v' (n + (h₁ : ℤ)))).re := Complex.conj_re _
  have hT_diag : ∀ h < H, T h h ≤ (L : ℝ) := fun h hh ↦ by
    dsimp [T]
    have h1 : ∑ n ∈ J, v' (n + (h : ℤ)) * star (v' (n + (h : ℤ))) =
        ∑ j ∈ Finset.range L, v j * star (v j) := by
      rw [sum_Ico_int_shift_support (M := L) (d := h)
        (f := fun m ↦ v' m * star (v' m)) (by omega) (by omega) (fun m hm ↦ by simp [v', hm])]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjL : j < L := Finset.mem_range.mp hj
      simp [v', show (0 : ℤ) ≤ (j : ℤ) ∧ (j : ℤ) < (L : ℤ) by omega]
    change (∑ n ∈ J, v' (n + (h : ℤ)) * star (v' (n + (h : ℤ)))).re ≤ (L : ℝ)
    rw [h1, Complex.re_sum]
    calc ∑ j ∈ Finset.range L, (v j * star (v j)).re
        = ∑ j ∈ Finset.range L, ‖v j‖ ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
            rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      _ ≤ ∑ _j ∈ Finset.range L, (1 : ℝ) := Finset.sum_le_sum fun j hj ↦ by
            have := hv j (Finset.mem_range.mp hj); nlinarith [norm_nonneg (v j)]
      _ = (L : ℝ) := by simp
  have hT_gt : ∀ h₁ < H, ∀ h₂ < H, h₂ < h₁ → T h₁ h₂ ≤ W (h₁ - h₂) := by
    intro h₁ hh₁ h₂ hh₂ hlt
    set d : ℕ := h₁ - h₂
    have hsum_eq : ∑ n ∈ J, v' (n + (h₁ : ℤ)) * star (v' (n + (h₂ : ℤ))) =
        ∑ j ∈ Finset.range (L - d), v (j + d) * star (v j) := by
      have hrew : ∀ n : ℤ, v' (n + (h₁ : ℤ)) * star (v' (n + (h₂ : ℤ))) =
          (fun m : ℤ ↦ v' (m + (d : ℤ)) * star (v' m)) (n + (h₂ : ℤ)) := fun n ↦ by
        dsimp; rw [show n + (h₂ : ℤ) + (d : ℤ) = n + (h₁ : ℤ) by omega]
      simp_rw [hrew]
      rw [sum_Ico_int_shift_support (M := L - d) (d := h₂)
        (f := fun m ↦ v' (m + (d : ℤ)) * star (v' m)) (by omega) (by omega)
        (fun m hm ↦ by
          by_cases hm0 : 0 ≤ m ∧ m < (L : ℤ)
          · simp [v', show ¬(0 ≤ m + (d : ℤ) ∧ m + (d : ℤ) < (L : ℤ)) by omega]
          · simp [v', hm0])]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < L - d := Finset.mem_range.mp hj
      simp [v', show (0 : ℤ) ≤ (j : ℤ) + (d : ℤ) ∧ (j : ℤ) + (d : ℤ) < (L : ℤ) by omega,
        show (0 : ℤ) ≤ (j : ℤ) ∧ (j : ℤ) < (L : ℤ) by omega,
        show ((j : ℤ) + (d : ℤ)).toNat = j + d by omega]
    change (∑ n ∈ J, v' (n + (h₁ : ℤ)) * star (v' (n + (h₂ : ℤ)))).re ≤ W d
    rw [hsum_eq]; exact Complex.re_le_norm _
  have hdouble_eq : ∑ n ∈ J, ‖∑ h ∈ Finset.range H, v' (n + (h : ℤ))‖ ^ 2 =
      ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H, T h₁ h₂ := by
    calc ∑ n ∈ J, ‖∑ h ∈ Finset.range H, v' (n + (h : ℤ))‖ ^ 2
        = ∑ n ∈ J, ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
            (v' (n + (h₁ : ℤ)) * star (v' (n + (h₂ : ℤ)))).re :=
          Finset.sum_congr rfl fun n _ ↦ norm_sq_sum_eq_re_double_sum _ _
      _ = ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H, T h₁ h₂ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₂ _ ↦ ?_
          dsimp [T]; rw [Complex.re_sum]
  have hrow_bound : ∀ h₁ ∈ Finset.range H,
      ∑ h₂ ∈ Finset.range H, T h₁ h₂ ≤ (L : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 H, W h := by
    intro h₁ hh₁
    have hh₁_lt : h₁ < H := Finset.mem_range.mp hh₁
    have hsplit1 : Finset.range H =
        insert h₁ ((Finset.range H).filter (fun h₂ ↦ h₂ < h₁) ∪
          (Finset.range H).filter (fun h₂ ↦ h₁ < h₂)) := by
      ext h₂; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
      omega
    have hdisj_un : Disjoint ((Finset.range H).filter (fun h₂ ↦ h₂ < h₁))
        ((Finset.range H).filter (fun h₂ ↦ h₁ < h₂)) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        simp only [Finset.mem_filter] at hx1 hx2; omega
    rw [hsplit1, Finset.sum_insert (by simp), Finset.sum_union hdisj_un]
    have hlt_le : ∑ h₂ ∈ (Finset.range H).filter (fun h₂ ↦ h₂ < h₁), T h₁ h₂ ≤
        ∑ h ∈ Finset.Ico 1 H, W h := by
      calc ∑ h₂ ∈ (Finset.range H).filter (fun h₂ ↦ h₂ < h₁), T h₁ h₂
          ≤ ∑ h₂ ∈ (Finset.range H).filter (fun h₂ ↦ h₂ < h₁), W (h₁ - h₂) :=
            Finset.sum_le_sum fun h₂ hh₂ ↦ by
              simp only [Finset.mem_filter, Finset.mem_range] at hh₂
              exact hT_gt h₁ hh₁_lt h₂ hh₂.1 hh₂.2
        _ = ∑ h ∈ ((Finset.range H).filter (fun h₂ ↦ h₂ < h₁)).image (fun h₂ ↦ h₁ - h₂), W h := by
            rw [Finset.sum_image]; intro a ha b hb hab
            simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
            have ha1 := ha.2; have hb1 := hb.2; dsimp only at hab; omega
        _ ≤ ∑ h ∈ Finset.Ico 1 H, W h :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun h hh ↦ by
              rcases Finset.mem_image.mp hh with ⟨h₂, hh₂, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_range] at hh₂
              rw [Finset.mem_Ico]; omega) (fun _ _ _ ↦ norm_nonneg _)
    have hgt_le : ∑ h₂ ∈ (Finset.range H).filter (fun h₂ ↦ h₁ < h₂), T h₁ h₂ ≤
        ∑ h ∈ Finset.Ico 1 H, W h := by
      calc ∑ h₂ ∈ (Finset.range H).filter (fun h₂ ↦ h₁ < h₂), T h₁ h₂
          = ∑ h₂ ∈ (Finset.range H).filter (fun h₂ ↦ h₁ < h₂), T h₂ h₁ :=
            Finset.sum_congr rfl fun h₂ _ ↦ hT_symm h₁ h₂
        _ ≤ ∑ h₂ ∈ (Finset.range H).filter (fun h₂ ↦ h₁ < h₂), W (h₂ - h₁) :=
            Finset.sum_le_sum fun h₂ hh₂ ↦ by
              simp only [Finset.mem_filter, Finset.mem_range] at hh₂
              exact hT_gt h₂ hh₂.1 h₁ hh₁_lt hh₂.2
        _ = ∑ h ∈ ((Finset.range H).filter (fun h₂ ↦ h₁ < h₂)).image (fun h₂ ↦ h₂ - h₁), W h := by
            rw [Finset.sum_image]; intro a ha b hb hab
            simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
            have ha1 := ha.2; have hb1 := hb.2; dsimp only at hab; omega
        _ ≤ ∑ h ∈ Finset.Ico 1 H, W h :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun h hh ↦ by
              rcases Finset.mem_image.mp hh with ⟨h₂, hh₂, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_range] at hh₂
              rw [Finset.mem_Ico]; omega) (fun _ _ _ ↦ norm_nonneg _)
    linarith [hT_diag h₁ hh₁_lt]
  have hdouble_le : ∑ n ∈ J, ‖∑ h ∈ Finset.range H, v' (n + (h : ℤ))‖ ^ 2 ≤
      (H : ℝ) * ((L : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 H, W h) := by
    rw [hdouble_eq]
    calc ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H, T h₁ h₂
        ≤ ∑ _h₁ ∈ Finset.range H, ((L : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 H, W h) :=
          Finset.sum_le_sum hrow_bound
      _ = (H : ℝ) * ((L : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 H, W h) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hcomb : (H : ℝ) ^ 2 * ‖∑ j ∈ Finset.range L, v j‖ ^ 2 ≤
      2 * (L : ℝ) * ((H : ℝ) * ((L : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 H, W h)) :=
    hcs.trans (mul_le_mul_of_nonneg_left hdouble_le (by positivity))
  rw [← le_div_iff₀' (sq_pos_of_pos hH_pos)] at hcomb
  refine hcomb.trans_eq ?_
  dsimp [W]; field_simp [hH_pos.ne']; ring

/-! ### Polynomial shift-differencing and fractional-power sums -/

private lemma poly_shift_diff_degree_and_lead {P : Polynomial ℝ} {k : ℕ} {h : ℝ}
    (hk : 2 ≤ k) (hdeg : P.natDegree = k) (hh : h ≠ 0) :
    (P.comp (Polynomial.X + Polynomial.C h) - P).natDegree = k - 1 ∧
      (P.comp (Polynomial.X + Polynomial.C h) - P).leadingCoeff =
        (k : ℝ) * h * P.leadingCoeff := by
  set Q : Polynomial ℝ := P.comp (Polynomial.X + Polynomial.C h) - P
  have hQ_taylor : Q = Polynomial.taylor h P - P := rfl
  have hP_ne : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have hlead_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  have hcoeff_zero : ∀ j : ℕ, k - 1 < j → Q.coeff j = 0 := fun j hj ↦ by
    rw [hQ_taylor, Polynomial.coeff_sub, Polynomial.taylor_coeff]
    rcases lt_or_eq_of_le (by omega : k ≤ j) with hgt | rfl
    · rw [Polynomial.hasseDeriv_eq_zero_of_lt_natDegree P j (by omega), Polynomial.eval_zero,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_self]
    · rw [← hdeg, Polynomial.hasseDeriv_natDegree_eq_C, Polynomial.eval_C,
        Polynomial.coeff_natDegree, sub_self]
  have hcoeff_km1 : Q.coeff (k - 1) = (k : ℝ) * h * P.leadingCoeff := by
    rw [hQ_taylor, Polynomial.coeff_sub, Polynomial.taylor_coeff]
    set D : Polynomial ℝ := Polynomial.hasseDeriv (k - 1) P
    have hD_deg : D.natDegree ≤ 1 := by
      have h1 := Polynomial.natDegree_hasseDeriv_le P (k - 1)
      change D.natDegree ≤ P.natDegree - (k - 1) at h1; omega
    have hD_eval : D.eval h = D.coeff 0 + D.coeff 1 * h := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hD_deg)]; simp [Finset.sum_range_succ]
    have hD0 : D.coeff 0 = P.coeff (k - 1) := by
      dsimp [D]; rw [Polynomial.hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul]
    have hD1 : D.coeff 1 = (k : ℝ) * P.leadingCoeff := by
      dsimp [D]; rw [Polynomial.hasseDeriv_coeff, show 1 + (k - 1) = k by omega]
      have hch : k.choose (k - 1) = k := by
        have hks : k = (k - 1) + 1 := by omega
        calc k.choose (k - 1) = ((k - 1) + 1).choose (k - 1) := by rw [← hks]
          _ = (k - 1) + 1 := Nat.choose_succ_self_right (k - 1)
          _ = k := hks.symm
      rw [hch, ← hdeg, Polynomial.coeff_natDegree]
    rw [hD_eval, hD0, hD1]; ring
  have hkm1_ne : Q.coeff (k - 1) ≠ 0 := by
    rw [hcoeff_km1]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hh) hlead_ne
  have hQ_deg : Q.natDegree = k - 1 :=
    le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcoeff_zero)
      (Polynomial.le_natDegree_of_ne_zero hkm1_ne)
  exact ⟨hQ_deg, by rw [Polynomial.leadingCoeff, hQ_deg, hcoeff_km1]⟩

private lemma sum_Ico_rpow_pos_le {H : ℕ} {η : ℝ} (hη : 0 ≤ η) :
    ∑ h ∈ Finset.Ico 1 H, (h : ℝ) ^ η ≤ (H : ℝ) * (H : ℝ) ^ η := by
  calc ∑ h ∈ Finset.Ico 1 H, (h : ℝ) ^ η
      ≤ ∑ _h ∈ Finset.Ico 1 H, (H : ℝ) ^ η := Finset.sum_le_sum fun h hh ↦
          Real.rpow_le_rpow (Nat.cast_nonneg h) (Nat.cast_le.mpr (Finset.mem_Ico.mp hh).2.le) hη
    _ = ((Finset.Ico 1 H).card : ℝ) * (H : ℝ) ^ η := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (H : ℝ) * (H : ℝ) ^ η := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg H) η)
        rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le H 1

private lemma sum_Ico_rpow_neg_le {H : ℕ} {η : ℝ}
    (hH : 1 ≤ H) (hη0 : 0 < η) (hη_half : η ≤ 1 / 2) :
    ∑ h ∈ Finset.Ico 1 H, (h : ℝ) ^ (-η) ≤ 2 * (H : ℝ) * (H : ℝ) ^ (-η) := by
  have hstep : ∀ m : ℕ, 1 ≤ m →
      ((m + 1 : ℕ) : ℝ) ^ (-η) ≤
        2 * (((m + 1 : ℕ) : ℝ) ^ (1 - η) - (m : ℝ) ^ (1 - η)) := fun m hm ↦ by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hlt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
    have hcd : ContinuousOn (fun x : ℝ ↦ x ^ (1 - η)) (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :=
      fun x hx ↦ (Real.continuousAt_rpow_const x (1 - η)
        (Or.inl (lt_of_lt_of_le hm_pos hx.1).ne')).continuousWithinAt
    have hd : ∀ x ∈ Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ ↦ t ^ (1 - η)) ((1 - η) * x ^ (-η)) x := fun x hx ↦ by
      simpa [show 1 - η - 1 = -η by ring] using
        Real.hasDerivAt_rpow_const (p := 1 - η) (Or.inl (lt_trans hm_pos hx.1).ne')
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - η))
      (fun x ↦ (1 - η) * x ^ (-η)) hlt hcd hd
    rw [show ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 by push_cast; ring, div_one] at hslope
    have hξ_pos : 0 < ξ := lt_trans hm_pos hξ.1
    have hpow_le : ((m + 1 : ℕ) : ℝ) ^ (-η) ≤ ξ ^ (-η) :=
      Real.rpow_le_rpow_of_nonpos hξ_pos hξ.2.le (by linarith)
    have hhalf : 1 / 2 ≤ 1 - η := by linarith
    have hξ_nn : 0 ≤ ξ ^ (-η) := Real.rpow_nonneg hξ_pos.le _
    nlinarith
  have hIcc_le : ∀ m : ℕ, 1 ≤ m →
      ∑ h ∈ Finset.Icc 1 m, (h : ℝ) ^ (-η) ≤ 2 * (m : ℝ) ^ (1 - η) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ r hr ih =>
      rw [show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
      linarith [hstep r hr]
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hH_pow : 2 * (H : ℝ) ^ (1 - η) = 2 * (H : ℝ) * (H : ℝ) ^ (-η) := by
    rw [mul_assoc, show (1 : ℝ) - η = 1 + (-η) by ring, Real.rpow_add hH_pos, Real.rpow_one]
  rcases eq_or_lt_of_le hH with rfl | hH_gt
  · simp only [Finset.Ico_self, Finset.sum_empty]; positivity
  · set m : ℕ := H - 1
    have hIco_eq : Finset.Ico 1 H = Finset.Icc 1 m := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hIco_eq, ← hH_pow]
    exact (hIcc_le m (by omega)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast (show m ≤ H by omega))
        (by linarith)) zero_le_two)

/-! ### Inductive polynomial Weyl / van der Corput bound -/

private lemma weyl_step_bound {m : ℕ} (hm : 2 ≤ m) {η c₀ C : ℝ}
    (hη0 : 0 < η) (hmη_le1 : (m : ℝ) * η ≤ 1) (hc₀0 : 0 < c₀) (hC0 : 0 < C)
    (hIH : ∀ {lam : ℝ}, 0 < lam → lam ≤ c₀ →
      ∀ (P : Polynomial ℝ), P.natDegree = m → P.leadingCoeff = lam →
        ∀ {L : ℕ}, 1 ≤ L →
          ‖∑ j ∈ Finset.range L, Complex.exp (Complex.I * ((P.eval (j : ℝ) : ℝ) : ℂ))‖ ≤
            C * ((L : ℝ) * lam ^ η + (L : ℝ) ^ (1 - η) +
              lam ^ (-η) * (L : ℝ) ^ (1 - (m : ℝ) * η)))
    {lam : ℝ} (hlam0 : 0 < lam)
    (hlam_hi : lam ≤ min (1 / (2 * ((m + 1 : ℕ) : ℝ))) (c₀ ^ 2 / ((m + 1 : ℕ) : ℝ)))
    (P : Polynomial ℝ) (hdeg : P.natDegree = m + 1) (hlead : P.leadingCoeff = lam)
    {L : ℕ} (hL : 1 ≤ L) :
    let k : ℕ := m + 1
    let η' : ℝ := η / 4
    let B : ℝ := max 1 (4 * (k : ℝ) + 48 * C * (k : ℝ))
    let C' : ℝ := 3 * Real.sqrt B
    ‖∑ j ∈ Finset.range L, Complex.exp (Complex.I * ((P.eval (j : ℝ) : ℝ) : ℂ))‖ ≤
      C' * ((L : ℝ) * lam ^ η' + (L : ℝ) ^ (1 - η') +
        lam ^ (-η') * (L : ℝ) ^ (1 - (k : ℝ) * η')) := by
  intro k η' B C'
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hη_half : η ≤ 1 / 2 := by nlinarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by dsimp [k]; omega)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by dsimp [k]; omega)
  have hη'0 : 0 < η' := by dsimp [η']; linarith
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB_ge : 4 * (k : ℝ) + 48 * C * (k : ℝ) ≤ B := le_max_right _ _
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  set v : ℕ → ℂ := fun j ↦ Complex.exp (Complex.I * ((P.eval (j : ℝ) : ℝ) : ℂ))
  have hv_norm : ∀ j, ‖v j‖ = 1 := fun j ↦ by
    dsimp [v]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  by_cases hsmall_phase : lam * (L : ℝ) ^ k < 1
  · have htriv : ‖∑ j ∈ Finset.range L, v j‖ ≤ (L : ℝ) :=
      (norm_sum_le _ _).trans_eq (by simp [hv_norm])
    have hrpow_ge1 : 1 ≤ (lam * (L : ℝ) ^ k) ^ (-η') :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity) hsmall_phase.le (by linarith)
    have hterm3 : (L : ℝ) * (lam * (L : ℝ) ^ k) ^ (-η') =
        lam ^ (-η') * (L : ℝ) ^ (1 - (k : ℝ) * η') := by
      rw [Real.mul_rpow hlam0.le (by positivity), ← Real.rpow_natCast (L : ℝ) k,
        ← Real.rpow_mul hL_pos.le, mul_left_comm,
        show (L : ℝ) * (L : ℝ) ^ ((k : ℝ) * -η') =
            (L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ ((k : ℝ) * -η') by rw [Real.rpow_one],
        ← Real.rpow_add hL_pos]
      congr 2; ring
    have hC'_ge1 : 1 ≤ C' := by
      have hsqrt1 : 1 ≤ Real.sqrt B := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hB1
      dsimp [C']; linarith
    have h1 := (htriv.trans (le_mul_of_one_le_right hL_pos.le hrpow_ge1)).trans_eq hterm3
    have hsum_le : lam ^ (-η') * (L : ℝ) ^ (1 - (k : ℝ) * η') ≤
        (L : ℝ) * lam ^ η' + (L : ℝ) ^ (1 - η') + lam ^ (-η') * (L : ℝ) ^ (1 - (k : ℝ) * η') := by
      have : 0 ≤ (L : ℝ) * lam ^ η' := by positivity
      have : 0 ≤ (L : ℝ) ^ (1 - η') := by positivity
      linarith
    exact (h1.trans hsum_le).trans (le_mul_of_one_le_left (by positivity) hC'_ge1)
  push Not at hsmall_phase
  set Λ : ℝ := (k : ℝ) * lam
  have hΛ_pos : 0 < Λ := by positivity
  have hΛ_half : Λ ≤ 1 / 2 := by
    have h1 : lam ≤ 1 / (2 * (k : ℝ)) := hlam_hi.trans (min_le_left _ _)
    dsimp [Λ]; rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hΛ_c₀ : Λ ≤ c₀ ^ 2 := by
    have h1 : lam ≤ c₀ ^ 2 / (k : ℝ) := hlam_hi.trans (min_le_right _ _)
    dsimp [Λ]; rwa [le_div_iff₀ hk_pos, mul_comm] at h1
  set X : ℝ := Λ ^ (-(1 / 2 : ℝ))
  have hX_pos : 0 < X := Real.rpow_pos_of_pos hΛ_pos _
  have hΛX : Λ * X = Λ ^ (1 / 2 : ℝ) := by
    dsimp [X]; conv_lhs => lhs; rw [← Real.rpow_one Λ]
    rw [← Real.rpow_add hΛ_pos]; norm_num
  have hX_gt1 : (1 : ℝ) < X :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg hΛ_pos (by linarith) (by norm_num)
  set N₀ : ℕ := ⌊X⌋₊
  have hN₀_ge1 : 1 ≤ N₀ := Nat.floor_pos.mpr hX_gt1.le
  have hN₀_le_X : (N₀ : ℝ) ≤ X := Nat.floor_le hX_pos.le
  have hX_le_2N₀ : X ≤ 2 * (N₀ : ℝ) := by
    have hlt : X < (N₀ : ℝ) + 1 := Nat.lt_floor_add_one X
    have h1 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀_ge1
    linarith
  set H : ℕ := min L N₀
  have hH1 : 1 ≤ H := le_min hL hN₀_ge1
  have hHL : H ≤ L := min_le_left L N₀
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH1
  have hH_le_X : (H : ℝ) ≤ X := (Nat.cast_le.mpr (min_le_right L N₀)).trans hN₀_le_X
  have hvdc := norm_sum_range_sq_le_van_der_corput hH1 hHL (v := v) (fun j _ ↦ (hv_norm j).le)
  have hshift_sum : ∀ h ∈ Finset.Ico 1 H,
      ‖∑ j ∈ Finset.range (L - h), v (j + h) * star (v j)‖ ≤
        C * ((L : ℝ) * (Λ * (h : ℝ)) ^ η + (L : ℝ) ^ (1 - η) +
          (Λ * (h : ℝ)) ^ (-η) * (L : ℝ) ^ (1 - (m : ℝ) * η)) := by
    intro h hh
    rw [Finset.mem_Ico] at hh
    have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh.1
    have hLh1 : 1 ≤ L - h := by omega
    set Ph : Polynomial ℝ := P.comp (Polynomial.X + Polynomial.C (h : ℝ)) - P
    obtain ⟨hPh_deg, hPh_lead⟩ := poly_shift_diff_degree_and_lead
      (by dsimp [k]; omega) (show P.natDegree = k from hdeg) hh_pos.ne'
    have hkm1 : k - 1 = m := by dsimp [k]
    have hPh_deg' : Ph.natDegree = m := hkm1 ▸ hPh_deg
    have hlead_eq : Ph.leadingCoeff = Λ * (h : ℝ) := by rw [hPh_lead, hlead]; dsimp [Λ]; ring
    have hμ_pos : 0 < Λ * (h : ℝ) := by positivity
    have hμ_le_c₀ : Λ * (h : ℝ) ≤ c₀ := by
      have hh_le_X : (h : ℝ) ≤ X := (Nat.cast_le.mpr hh.2.le).trans hH_le_X
      have hΛ_sqrt : Λ ^ (1 / 2 : ℝ) ≤ c₀ := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq hc₀0.le]; exact Real.sqrt_le_sqrt hΛ_c₀
      calc Λ * (h : ℝ) ≤ Λ * X := mul_le_mul_of_nonneg_left hh_le_X hΛ_pos.le
        _ = Λ ^ (1 / 2 : ℝ) := hΛX
        _ ≤ c₀ := hΛ_sqrt
    have hterm_id : ∀ j : ℕ, v (j + h) * star (v j) =
        Complex.exp (Complex.I * ((Ph.eval (j : ℝ) : ℝ) : ℂ)) := fun j ↦ by
      dsimp [v, Ph]
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
      congr 1
      have heval : (P.comp (Polynomial.X + Polynomial.C (h : ℝ)) - P).eval (j : ℝ) =
          P.eval ((j + h : ℕ) : ℝ) - P.eval (j : ℝ) := by
        simp [Polynomial.eval_sub, Polynomial.eval_comp, Nat.cast_add]
      rw [heval]; push_cast; ring
    simp_rw [hterm_id]
    refine (hIH hμ_pos hμ_le_c₀ Ph hPh_deg' hlead_eq hLh1).trans
      (mul_le_mul_of_nonneg_left ?_ hC0.le)
    have hLh_le : ((L - h : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L h
    have hLh_pos : (0 : ℝ) < ((L - h : ℕ) : ℝ) := Nat.cast_pos.mpr hLh1
    have h1 := mul_le_mul_of_nonneg_right hLh_le (by positivity : 0 ≤ (Λ * (h : ℝ)) ^ η)
    have h2 := Real.rpow_le_rpow hLh_pos.le hLh_le (by linarith : 0 ≤ 1 - η)
    have h3 := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hLh_pos.le hLh_le (by linarith : 0 ≤ 1 - (m : ℝ) * η))
      (by positivity : 0 ≤ (Λ * (h : ℝ)) ^ (-η))
    linarith
  have hsum_Ico : ∑ h ∈ Finset.Ico 1 H, ‖∑ j ∈ Finset.range (L - h), v (j + h) * star (v j)‖ ≤
      C * (H : ℝ) * ((L : ℝ) * (Λ * (H : ℝ)) ^ η + (L : ℝ) ^ (1 - η) +
        2 * (Λ * (H : ℝ)) ^ (-η) * (L : ℝ) ^ (1 - (m : ℝ) * η)) := by
    have hs1 : ∑ x ∈ Finset.Ico 1 H, (L : ℝ) * (Λ * (x : ℝ)) ^ η =
        (L : ℝ) * Λ ^ η * ∑ x ∈ Finset.Ico 1 H, (x : ℝ) ^ η := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Real.mul_rpow hΛ_pos.le (Nat.cast_nonneg x), mul_assoc]
    have hs2 : ∑ _x ∈ Finset.Ico 1 H, (L : ℝ) ^ (1 - η) =
        ((Finset.Ico 1 H).card : ℝ) * (L : ℝ) ^ (1 - η) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hs3 : ∑ x ∈ Finset.Ico 1 H, (Λ * (x : ℝ)) ^ (-η) * (L : ℝ) ^ (1 - (m : ℝ) * η) =
        Λ ^ (-η) * (L : ℝ) ^ (1 - (m : ℝ) * η) * ∑ x ∈ Finset.Ico 1 H, (x : ℝ) ^ (-η) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Real.mul_rpow hΛ_pos.le (Nat.cast_nonneg x)]; ring
    have hc_le : ((Finset.Ico 1 H).card : ℝ) ≤ (H : ℝ) := by
      rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le H 1
    have hb1 := mul_le_mul_of_nonneg_left (sum_Ico_rpow_pos_le (H := H) hη0.le)
      (by positivity : 0 ≤ (L : ℝ) * Λ ^ η)
    have hb2 := mul_le_mul_of_nonneg_right hc_le (by positivity : 0 ≤ (L : ℝ) ^ (1 - η))
    have hb3 := mul_le_mul_of_nonneg_left (sum_Ico_rpow_neg_le hH1 hη0 hη_half)
      (by positivity : 0 ≤ Λ ^ (-η) * (L : ℝ) ^ (1 - (m : ℝ) * η))
    calc ∑ h ∈ Finset.Ico 1 H, ‖∑ j ∈ Finset.range (L - h), v (j + h) * star (v j)‖
        ≤ ∑ h ∈ Finset.Ico 1 H, C * ((L : ℝ) * (Λ * (h : ℝ)) ^ η + (L : ℝ) ^ (1 - η) +
            (Λ * (h : ℝ)) ^ (-η) * (L : ℝ) ^ (1 - (m : ℝ) * η)) := Finset.sum_le_sum hshift_sum
      _ = C * ((L : ℝ) * Λ ^ η * (∑ h ∈ Finset.Ico 1 H, (h : ℝ) ^ η) +
            ((Finset.Ico 1 H).card : ℝ) * (L : ℝ) ^ (1 - η) +
            Λ ^ (-η) * (L : ℝ) ^ (1 - (m : ℝ) * η) * ∑ h ∈ Finset.Ico 1 H, (h : ℝ) ^ (-η)) := by
          rw [← Finset.mul_sum]; congr 1; simp only [Finset.sum_add_distrib]; rw [hs1, hs2, hs3]
      _ ≤ C * ((L : ℝ) * Λ ^ η * ((H : ℝ) * (H : ℝ) ^ η) + (H : ℝ) * (L : ℝ) ^ (1 - η) +
            Λ ^ (-η) * (L : ℝ) ^ (1 - (m : ℝ) * η) * (2 * (H : ℝ) * (H : ℝ) ^ (-η))) :=
          mul_le_mul_of_nonneg_left (by linarith) hC0.le
      _ = C * (H : ℝ) * ((L : ℝ) * (Λ * (H : ℝ)) ^ η + (L : ℝ) ^ (1 - η) +
            2 * (Λ * (H : ℝ)) ^ (-η) * (L : ℝ) ^ (1 - (m : ℝ) * η)) := by
          rw [Real.mul_rpow hΛ_pos.le hH_pos.le, Real.mul_rpow hΛ_pos.le hH_pos.le]; ring
  have hvdc_bound : ‖∑ j ∈ Finset.range L, v j‖ ^ 2 ≤
      2 * (L : ℝ) ^ 2 / (H : ℝ) +
        4 * C * ((L : ℝ) ^ 2 * (Λ * (H : ℝ)) ^ η + (L : ℝ) ^ (2 - η) +
          2 * (Λ * (H : ℝ)) ^ (-η) * (L : ℝ) ^ (2 - (m : ℝ) * η)) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_Ico (by positivity : 0 ≤ 4 * (L : ℝ) / (H : ℝ))
    have hL2 : (L : ℝ) * (L : ℝ) ^ (1 - η) = (L : ℝ) ^ (2 - η) := by
      conv_lhs => lhs; rw [← Real.rpow_one (L : ℝ)]
      rw [← Real.rpow_add hL_pos]; congr 1; ring
    have hLm : (L : ℝ) * (L : ℝ) ^ (1 - (m : ℝ) * η) = (L : ℝ) ^ (2 - (m : ℝ) * η) := by
      conv_lhs => lhs; rw [← Real.rpow_one (L : ℝ)]
      rw [← Real.rpow_add hL_pos]; congr 1; ring
    have hstep : 4 * (L : ℝ) / (H : ℝ) * (C * (H : ℝ)) = 4 * (L : ℝ) * C := by
      field_simp [hH_pos.ne']
    have hdiv_eq : 4 * (L : ℝ) / (H : ℝ) * (C * (H : ℝ) * ((L : ℝ) * (Λ * (H : ℝ)) ^ η +
          (L : ℝ) ^ (1 - η) + 2 * (Λ * (H : ℝ)) ^ (-η) * (L : ℝ) ^ (1 - (m : ℝ) * η))) =
        4 * C * ((L : ℝ) ^ 2 * (Λ * (H : ℝ)) ^ η + (L : ℝ) ^ (2 - η) +
          2 * (Λ * (H : ℝ)) ^ (-η) * (L : ℝ) ^ (2 - (m : ℝ) * η)) := by
      rw [← mul_assoc, hstep]
      calc 4 * (L : ℝ) * C * ((L : ℝ) * (Λ * (H : ℝ)) ^ η + (L : ℝ) ^ (1 - η) +
            2 * (Λ * (H : ℝ)) ^ (-η) * (L : ℝ) ^ (1 - (m : ℝ) * η))
          = 4 * C * ((L : ℝ) ^ 2 * (Λ * (H : ℝ)) ^ η + (L : ℝ) * (L : ℝ) ^ (1 - η) +
              2 * (Λ * (H : ℝ)) ^ (-η) * ((L : ℝ) * (L : ℝ) ^ (1 - (m : ℝ) * η))) := by ring
        _ = _ := by rw [hL2, hLm]
    rw [hdiv_eq] at hmul; linarith [hvdc]
  set M₁ : ℝ := (L : ℝ) ^ 2 * lam ^ (2 * η')
  set M₂ : ℝ := (L : ℝ) ^ (2 - 2 * η')
  set M₃ : ℝ := lam ^ (-2 * η') * (L : ℝ) ^ (2 - 2 * (k : ℝ) * η')
  set M_rhs : ℝ := M₁ + M₂ + M₃
  have hM1_nn : 0 ≤ M₁ := by dsimp [M₁]; positivity
  have hM2_nn : 0 ≤ M₂ := by dsimp [M₂]; positivity
  have hM3_nn : 0 ≤ M₃ := by dsimp [M₃]; positivity
  have hΛ_η2 : (L : ℝ) ^ 2 * Λ ^ (η / 2) ≤ (k : ℝ) * M₁ := by
    have hk_pow : (k : ℝ) ^ (2 * η') ≤ (k : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (k : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hk_ge1 (by dsimp [η']; linarith)
    rw [show η / 2 = 2 * η' by dsimp [η']; ring]
    dsimp [Λ, M₁]; rw [Real.mul_rpow hk_pos.le hlam0.le]
    calc (L : ℝ) ^ 2 * ((k : ℝ) ^ (2 * η') * lam ^ (2 * η'))
        = (k : ℝ) ^ (2 * η') * ((L : ℝ) ^ 2 * lam ^ (2 * η')) := by ring
      _ ≤ (k : ℝ) * ((L : ℝ) ^ 2 * lam ^ (2 * η')) :=
          mul_le_mul_of_nonneg_right hk_pow (by positivity)
  have hL_2mη : (L : ℝ) ^ (2 - η) ≤ M₂ :=
    Real.rpow_le_rpow_of_exponent_le hL_ge1 (by dsimp [η']; linarith)
  have hterm1_common : (L : ℝ) ^ 2 * (Λ * (H : ℝ)) ^ η ≤ (k : ℝ) * M₁ := by
    have hΛH : (Λ * (H : ℝ)) ^ η ≤ Λ ^ (η / 2) := by
      calc (Λ * (H : ℝ)) ^ η ≤ (Λ * X) ^ η :=
            Real.rpow_le_rpow (by positivity)
              (mul_le_mul_of_nonneg_left hH_le_X hΛ_pos.le) hη0.le
        _ = (Λ ^ (1 / 2 : ℝ)) ^ η := by rw [hΛX]
        _ = Λ ^ (η / 2) := by rw [← Real.rpow_mul hΛ_pos.le]; congr 1; ring
    exact (mul_le_mul_of_nonneg_left hΛH (by positivity)).trans hΛ_η2
  have hcase_sq : ‖∑ j ∈ Finset.range L, v j‖ ^ 2 ≤ B * M_rhs := by
    rcases le_or_gt N₀ L with hN₀L | hLN₀
    · have hH_eq : H = N₀ := min_eq_right hN₀L
      have hX_le_2L : X ≤ 2 * (L : ℝ) :=
        hX_le_2N₀.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hN₀L) zero_le_two)
      have hX_ge_half : X / 2 ≤ (H : ℝ) := by rw [hH_eq]; linarith
      have hterm0 : 2 * (L : ℝ) ^ 2 / (H : ℝ) ≤ 4 * (k : ℝ) * M₁ := by
        have hdiv : 2 * (L : ℝ) ^ 2 / (H : ℝ) ≤ 4 * (L : ℝ) ^ 2 / X := by
          calc 2 * (L : ℝ) ^ 2 / (H : ℝ) ≤ 2 * (L : ℝ) ^ 2 / (X / 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hX_ge_half
            _ = 4 * (L : ℝ) ^ 2 / X := by ring
        have hdivX : 1 / X = Λ ^ (1 / 2 : ℝ) := by
          dsimp [X]; rw [one_div, ← Real.rpow_neg hΛ_pos.le, neg_neg]
        have hΛ_pow : Λ ^ (1 / 2 : ℝ) ≤ Λ ^ (η / 2) :=
          Real.rpow_le_rpow_of_exponent_ge hΛ_pos (by linarith) (by linarith)
        calc 2 * (L : ℝ) ^ 2 / (H : ℝ)
            ≤ 4 * (L : ℝ) ^ 2 * (1 / X) := by
              linarith [hdiv, show 4 * (L : ℝ) ^ 2 / X = 4 * (L : ℝ) ^ 2 * (1 / X) by ring]
          _ = 4 * ((L : ℝ) ^ 2 * Λ ^ (1 / 2 : ℝ)) := by rw [hdivX]; ring
          _ ≤ 4 * ((L : ℝ) ^ 2 * Λ ^ (η / 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΛ_pow (by positivity))
                (by norm_num)
          _ ≤ 4 * ((k : ℝ) * M₁) := mul_le_mul_of_nonneg_left hΛ_η2 (by norm_num)
          _ = 4 * (k : ℝ) * M₁ := by ring
      have hterm3 : (Λ * (H : ℝ)) ^ (-η) * (L : ℝ) ^ (2 - (m : ℝ) * η) ≤ 4 * M₂ := by
        have hΛH_lo : Λ * (X / 2) ≤ Λ * (H : ℝ) := mul_le_mul_of_nonneg_left hX_ge_half hΛ_pos.le
        have hΛX_half : Λ * (X / 2) = (2 * X)⁻¹ := by
          have hprod1 : Λ * X * X = 1 := by
            rw [hΛX]; dsimp [X]; rw [← Real.rpow_add hΛ_pos]; norm_num
          field_simp [hX_pos.ne']; linarith
        have hinv_le : (Λ * (H : ℝ)) ^ (-η) ≤ (4 * (L : ℝ)) ^ η := by
          calc (Λ * (H : ℝ)) ^ (-η) ≤ (Λ * (X / 2)) ^ (-η) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hΛH_lo (by linarith)
            _ = ((2 * X)⁻¹) ^ (-η) := by rw [hΛX_half]
            _ = (2 * X) ^ η := by
                rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg]
            _ ≤ (4 * (L : ℝ)) ^ η := Real.rpow_le_rpow (by positivity) (by linarith) hη0.le
        have h4_pow : (4 : ℝ) ^ η ≤ 4 := by
          conv_rhs => rw [← Real.rpow_one 4]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have hL_merge : (L : ℝ) ^ η * (L : ℝ) ^ (2 - (m : ℝ) * η) ≤ (L : ℝ) ^ (2 - η) := by
          rw [← Real.rpow_add hL_pos]
          have h2η : 2 * η ≤ (m : ℝ) * η := mul_le_mul_of_nonneg_right hm_ge2 hη0.le
          exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith)
        calc (Λ * (H : ℝ)) ^ (-η) * (L : ℝ) ^ (2 - (m : ℝ) * η)
            ≤ (4 * (L : ℝ)) ^ η * (L : ℝ) ^ (2 - (m : ℝ) * η) :=
              mul_le_mul_of_nonneg_right hinv_le (by positivity)
          _ = (4 : ℝ) ^ η * ((L : ℝ) ^ η * (L : ℝ) ^ (2 - (m : ℝ) * η)) := by
              rw [Real.mul_rpow (by norm_num) hL_pos.le, mul_assoc]
          _ ≤ 4 * (L : ℝ) ^ (2 - η) := mul_le_mul h4_pow hL_merge (by positivity) (by norm_num)
          _ ≤ 4 * M₂ := mul_le_mul_of_nonneg_left hL_2mη (by norm_num)
      have hsum_terms : ‖∑ j ∈ Finset.range L, v j‖ ^ 2 ≤
          (4 * (k : ℝ) + 4 * C * (k : ℝ)) * M₁ + 36 * C * M₂ := by
        have hmul4C : 4 * C * ((L : ℝ) ^ 2 * (Λ * (H : ℝ)) ^ η + (L : ℝ) ^ (2 - η) +
              2 * (Λ * (H : ℝ)) ^ (-η) * (L : ℝ) ^ (2 - (m : ℝ) * η)) ≤
            4 * C * ((k : ℝ) * M₁ + M₂ + 2 * (4 * M₂)) :=
          mul_le_mul_of_nonneg_left (by linarith [hterm1_common, hL_2mη, hterm3]) (by positivity)
        linarith [hvdc_bound, hterm0, hmul4C]
      have hc1 : 4 * (k : ℝ) + 4 * C * (k : ℝ) ≤ B := by
        have hnn : 0 ≤ C * (k : ℝ) := by positivity
        linarith [hB_ge]
      have hc2 : 36 * C ≤ B := by
        have h1 : 36 * C ≤ 48 * C * (k : ℝ) := by
          have : 36 * C ≤ 48 * C := by linarith
          exact this.trans (le_mul_of_one_le_right (by positivity) hk_ge1)
        linarith [hB_ge, show 0 ≤ 4 * (k : ℝ) by positivity]
      have hb1 := mul_le_mul_of_nonneg_right hc1 hM1_nn
      have hb2 := mul_le_mul_of_nonneg_right hc2 hM2_nn
      have hb3 : 0 ≤ B * M₃ := mul_nonneg hB0.le hM3_nn
      dsimp [M_rhs]; linarith
    · have hH_eq : H = L := min_eq_left hLN₀.le
      have hterm0 : 2 * (L : ℝ) ^ 2 / (H : ℝ) ≤ 2 * M₂ := by
        rw [hH_eq, show 2 * (L : ℝ) ^ 2 / (L : ℝ) = 2 * (L : ℝ) by field_simp [hL_pos.ne']]
        have hL1 : (L : ℝ) ≤ M₂ := by
          conv_lhs => rw [← Real.rpow_one (L : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by dsimp [η']; linarith)
        linarith
      have hterm3 : (Λ * (H : ℝ)) ^ (-η) * (L : ℝ) ^ (2 - (m : ℝ) * η) ≤ M₃ := by
        rw [hH_eq]
        have hΛ_ge_lam : lam ≤ Λ := by
          dsimp [Λ]; exact le_mul_of_one_le_left hlam0.le hk_ge1
        have hΛ_inv : Λ ^ (-η) ≤ lam ^ (-η) :=
          Real.rpow_le_rpow_of_nonpos hlam0 hΛ_ge_lam (by linarith)
        have hmerge : (Λ * (L : ℝ)) ^ (-η) * (L : ℝ) ^ (2 - (m : ℝ) * η) ≤
            (L : ℝ) ^ 2 * (lam * (L : ℝ) ^ k) ^ (-η) := by
          rw [Real.mul_rpow hΛ_pos.le hL_pos.le]
          calc Λ ^ (-η) * (L : ℝ) ^ (-η) * (L : ℝ) ^ (2 - (m : ℝ) * η)
              ≤ lam ^ (-η) * (L : ℝ) ^ (-η) * (L : ℝ) ^ (2 - (m : ℝ) * η) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hΛ_inv (by positivity)) (by positivity)
            _ = lam ^ (-η) * ((L : ℝ) ^ (-η) * (L : ℝ) ^ (2 - (m : ℝ) * η)) := by ring
            _ = lam ^ (-η) * (L : ℝ) ^ (2 - (k : ℝ) * η) := by
                rw [← Real.rpow_add hL_pos]; congr 2; dsimp [k]; push_cast; ring
            _ = (L : ℝ) ^ 2 * (lam * (L : ℝ) ^ k) ^ (-η) := by
                rw [Real.mul_rpow hlam0.le (by positivity),
                  ← Real.rpow_natCast (L : ℝ) k, ← Real.rpow_mul hL_pos.le,
                  show 2 - (k : ℝ) * η = 2 + (k : ℝ) * (-η) by ring,
                  Real.rpow_add hL_pos, Real.rpow_two]
                ring
        have hphase_decay : (lam * (L : ℝ) ^ k) ^ (-η) ≤ (lam * (L : ℝ) ^ k) ^ (-2 * η') :=
          Real.rpow_le_rpow_of_exponent_le hsmall_phase (by dsimp [η']; linarith)
        have htarget : (L : ℝ) ^ 2 * (lam * (L : ℝ) ^ k) ^ (-2 * η') = M₃ := by
          dsimp [M₃]
          rw [Real.mul_rpow hlam0.le (by positivity),
            ← Real.rpow_natCast (L : ℝ) k, ← Real.rpow_mul hL_pos.le,
            show 2 - 2 * (k : ℝ) * η' = 2 + (k : ℝ) * (-2 * η') by ring,
            Real.rpow_add hL_pos, Real.rpow_two]
          ring
        exact hmerge.trans
          ((mul_le_mul_of_nonneg_left hphase_decay (by positivity)).trans_eq htarget)
      have hsum_terms : ‖∑ j ∈ Finset.range L, v j‖ ^ 2 ≤
          4 * C * (k : ℝ) * M₁ + (2 + 4 * C) * M₂ + 8 * C * M₃ := by
        have hmul4C : 4 * C * ((L : ℝ) ^ 2 * (Λ * (H : ℝ)) ^ η + (L : ℝ) ^ (2 - η) +
              2 * (Λ * (H : ℝ)) ^ (-η) * (L : ℝ) ^ (2 - (m : ℝ) * η)) ≤
            4 * C * ((k : ℝ) * M₁ + M₂ + 2 * M₃) :=
          mul_le_mul_of_nonneg_left (by linarith [hterm1_common, hL_2mη, hterm3]) (by positivity)
        linarith [hvdc_bound, hterm0, hmul4C]
      have hc1 : 4 * C * (k : ℝ) ≤ B := by
        have hnn : 0 ≤ C * (k : ℝ) := by positivity
        linarith [hB_ge]
      have hc2 : 2 + 4 * C ≤ B := by
        have h1 : 4 * C ≤ 48 * C * (k : ℝ) :=
          (by linarith : 4 * C ≤ 48 * C).trans (le_mul_of_one_le_right (by positivity) hk_ge1)
        linarith [hB_ge, hk_ge1]
      have hc3 : 8 * C ≤ B := by
        have h1 : 8 * C ≤ 48 * C * (k : ℝ) :=
          (by linarith : 8 * C ≤ 48 * C).trans (le_mul_of_one_le_right (by positivity) hk_ge1)
        linarith [hB_ge, hk_ge1]
      have hb1 := mul_le_mul_of_nonneg_right hc1 hM1_nn
      have hb2 := mul_le_mul_of_nonneg_right hc2 hM2_nn
      have hb3 := mul_le_mul_of_nonneg_right hc3 hM3_nn
      dsimp [M_rhs]; linarith
  set S_rhs : ℝ := (L : ℝ) * lam ^ η' + (L : ℝ) ^ (1 - η') +
    lam ^ (-η') * (L : ℝ) ^ (1 - (k : ℝ) * η')
  have hM_le_3sq : M_rhs ≤ 3 * S_rhs ^ 2 := by
    set a : ℝ := (L : ℝ) * lam ^ η'
    set b : ℝ := (L : ℝ) ^ (1 - η')
    set d : ℝ := lam ^ (-η') * (L : ℝ) ^ (1 - (k : ℝ) * η')
    have ha_sq : a ^ 2 = M₁ := by
      dsimp [a, M₁]; rw [mul_pow, ← Real.rpow_natCast (lam ^ η') 2, ← Real.rpow_mul hlam0.le]
      congr 2; ring
    have hb_sq : b ^ 2 = M₂ := by
      dsimp [b, M₂]; rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; congr 1; ring
    have hd_sq : d ^ 2 = M₃ := by
      dsimp [d, M₃]
      rw [mul_pow, ← Real.rpow_natCast (lam ^ (-η')) 2, ← Real.rpow_mul hlam0.le,
        ← Real.rpow_natCast ((L : ℝ) ^ (1 - (k : ℝ) * η')) 2, ← Real.rpow_mul hL_pos.le]
      congr 2 <;> ring
    dsimp [M_rhs, S_rhs]; rw [← ha_sq, ← hb_sq, ← hd_sq]
    have hab : 0 ≤ a * b := mul_nonneg (by dsimp [a]; positivity) (by dsimp [b]; positivity)
    have hbd : 0 ≤ b * d := mul_nonneg (by dsimp [b]; positivity) (by dsimp [d]; positivity)
    have hda : 0 ≤ d * a := mul_nonneg (by dsimp [d]; positivity) (by dsimp [a]; positivity)
    have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
    have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
    have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
    linarith [show (a + b + d) ^ 2 = a ^ 2 + b ^ 2 + d ^ 2 + 2 * (a * b + b * d + d * a) by ring]
  have hsq_final : ‖∑ j ∈ Finset.range L, v j‖ ^ 2 ≤ (C' * S_rhs) ^ 2 := by
    have h1 : B * M_rhs ≤ B * (3 * S_rhs ^ 2) := mul_le_mul_of_nonneg_left hM_le_3sq hB0.le
    have h2 : 3 * S_rhs ^ 2 ≤ 9 * S_rhs ^ 2 := by linarith [sq_nonneg S_rhs]
    have h3 : B * (3 * S_rhs ^ 2) ≤ B * (9 * S_rhs ^ 2) := mul_le_mul_of_nonneg_left h2 hB0.le
    have h4 : B * (9 * S_rhs ^ 2) = (C' * S_rhs) ^ 2 := by
      dsimp [C']; rw [mul_pow, mul_pow, Real.sq_sqrt hB0.le]; ring
    linarith [hcase_sq, h1, h3, h4]
  have hS_nn : 0 ≤ C' * S_rhs := by dsimp [S_rhs]; positivity
  have habs := sq_le_sq.mp hsq_final
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hS_nn] at habs

private lemma exists_small_lead_weyl_estimate :
    ∀ k : ℕ, 2 ≤ k →
      ∃ (η c₀ C : ℝ), 0 < η ∧ (k : ℝ) * η ≤ 1 ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < C ∧
        ∀ {lam : ℝ}, 0 < lam → lam ≤ c₀ →
          ∀ (P : Polynomial ℝ), P.natDegree = k → P.leadingCoeff = lam →
            ∀ {L : ℕ}, 1 ≤ L →
              ‖∑ j ∈ Finset.range L,
                  Complex.exp (Complex.I * ((P.eval (j : ℝ) : ℝ) : ℂ))‖ ≤
                C * ((L : ℝ) * lam ^ η + (L : ℝ) ^ (1 - η) +
                  lam ^ (-η) * (L : ℝ) ^ (1 - (k : ℝ) * η)) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨1 / 2, Real.pi / 8, 40, by norm_num, by norm_num, by positivity,
      by linarith [Real.pi_lt_four], by norm_num,
      fun {lam} hlam0 hlam_hi P hdeg hlead {L} hL ↦ ?_⟩
    simpa [Nat.cast_ofNat] using norm_sum_quadratic_weyl_le hdeg hlead hlam0 hlam_hi hL
  | succ m hm ih =>
    rcases ih with ⟨η, c₀, C, hη0, hmη_le1, hc₀0, _, hC0, hIH⟩
    have hη'0 : 0 < η / 4 := by linarith
    have hkη' : ((m + 1 : ℕ) : ℝ) * (η / 4) ≤ 1 := by
      have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hη_half : η ≤ 1 / 2 := by nlinarith
      push_cast; linarith
    set c' : ℝ := min (1 / (2 * ((m + 1 : ℕ) : ℝ))) (c₀ ^ 2 / ((m + 1 : ℕ) : ℝ))
    have hc'0 : 0 < c' := lt_min (by positivity) (by positivity)
    have hc'1 : c' ≤ 1 := (min_le_left _ _).trans (by
      rw [div_le_one (by positivity)]; linarith [show (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by norm_num])
    set B : ℝ := max 1 (4 * ((m + 1 : ℕ) : ℝ) + 48 * C * ((m + 1 : ℕ) : ℝ))
    have hC'0 : 0 < 3 * Real.sqrt B := by positivity
    refine ⟨η / 4, c', 3 * Real.sqrt B, hη'0, hkη', hc'0, hc'1, hC'0,
      fun {lam} hlam0 hlam_hi P hdeg hlead {L} hL ↦
        weyl_step_bound hm hη0 hmη_le1 hc₀0 hC0 hIH hlam0 hlam_hi P hdeg hlead hL⟩

/-! ### Uniform polynomial Weyl estimate and concrete benchmarks -/

/-- **Polynomial Weyl exponential-sum estimate**: for every degree `r ≥ 2`, there exists an
exponent threshold `η₀ > 0` depending only on `r` such that for every nonzero real `c ≠ 0` and
every `0 < η < η₀`, there exists `C > 0` (independent of `t`, `L`, and the lower-order
coefficients of `Q`) such that every real polynomial `Q` of degree `r` with leading coefficient
`c * t` satisfies
`‖∑_{j = 0}^{L - 1} exp (i Q(j))‖ ≤ C * (L * t^η + L^(1 - η) + t^(-η) * L^(1 - r * η))`
for all `0 < t ≤ 1` and `1 ≤ L`. -/
theorem exists_polynomial_weyl_estimate {r : ℕ} (hr : 2 ≤ r) :
    ∃ η₀ > (0 : ℝ), ∀ {c : ℝ}, c ≠ 0 → ∀ {η : ℝ}, 0 < η → η < η₀ →
      ∃ C > (0 : ℝ), ∀ {t : ℝ}, 0 < t → t ≤ 1 →
        ∀ (Q : Polynomial ℝ), Q.natDegree = r → Q.leadingCoeff = c * t →
          ∀ {L : ℕ}, 1 ≤ L →
            ‖∑ j ∈ Finset.range L, Complex.exp (Complex.I * ((Q.eval (j : ℝ) : ℝ) : ℂ))‖ ≤
              C * ((L : ℝ) * t ^ η + (L : ℝ) ^ (1 - η) +
                t ^ (-η) * (L : ℝ) ^ (1 - (r : ℝ) * η)) := by
  obtain ⟨η₀, c₀, C₀, hη₀_pos, _, hc₀_pos, _, hC₀_pos, hsmall⟩ :=
    exists_small_lead_weyl_estimate r hr
  refine ⟨η₀, hη₀_pos, fun {c} hc {η} hη0 hη_lt ↦ ?_⟩
  have habs_c : 0 < |c| := abs_pos.mpr hc
  set C : ℝ := max 1 (max ((|c| / c₀) ^ η) (C₀ * max (|c| ^ η₀) (|c| ^ (-η₀))))
  have hC_ge1 : 1 ≤ C := le_max_left _ _
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge1
  refine ⟨C, hC_pos, fun {t} ht0 ht1 Q hQ_deg hQ_lead {L} hL ↦ ?_⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hS1_nn : 0 ≤ (L : ℝ) * t ^ η := by positivity
  have hS2_nn : 0 ≤ (L : ℝ) ^ (1 - η) := by positivity
  have hS3_nn : 0 ≤ t ^ (-η) * (L : ℝ) ^ (1 - (r : ℝ) * η) := by positivity
  have htriv :
      ‖∑ j ∈ Finset.range L, Complex.exp (Complex.I * ((Q.eval (j : ℝ) : ℝ) : ℂ))‖ ≤ (L : ℝ) := by
    calc ‖∑ j ∈ Finset.range L, Complex.exp (Complex.I * ((Q.eval (j : ℝ) : ℝ) : ℂ))‖
        ≤ ∑ j ∈ Finset.range L, ‖Complex.exp (Complex.I * ((Q.eval (j : ℝ) : ℝ) : ℂ))‖ :=
          norm_sum_le _ _
      _ = (L : ℝ) := by simp [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hid_phase : ∀ θ : ℝ, t ^ (-θ) * (L : ℝ) ^ (1 - (r : ℝ) * θ) =
      (L : ℝ) * (t * (L : ℝ) ^ r) ^ (-θ) := fun θ ↦ by
    rw [Real.mul_rpow ht0.le (by positivity), ← Real.rpow_natCast (L : ℝ) r,
      ← Real.rpow_mul hL_pos.le, mul_left_comm,
      show (L : ℝ) * (L : ℝ) ^ ((r : ℝ) * -θ) =
          (L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ ((r : ℝ) * -θ) by rw [Real.rpow_one],
      ← Real.rpow_add hL_pos]
    congr 2; ring
  by_cases hphase : t * (L : ℝ) ^ r < 1
  · have hrpow_ge1 : 1 ≤ (t * (L : ℝ) ^ r) ^ (-η) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity) hphase.le (by linarith)
    have h1 : (L : ℝ) ≤ t ^ (-η) * (L : ℝ) ^ (1 - (r : ℝ) * η) :=
      (le_mul_of_one_le_right hL_pos.le hrpow_ge1).trans_eq (hid_phase η).symm
    nlinarith [htriv, h1, hC_ge1, hS1_nn, hS2_nn, hS3_nn]
  push Not at hphase
  by_cases hlarge_t : c₀ < |c| * t
  · have ht_lo : c₀ / |c| ≤ t := (div_le_iff₀ habs_c).mpr (by linarith)
    have hprod_ge1 : 1 ≤ (|c| / c₀) * t := by
      have h1 : (|c| / c₀) * (c₀ / |c|) = 1 := by field_simp [habs_c.ne', hc₀_pos.ne']
      have h2 := mul_le_mul_of_nonneg_left ht_lo (by positivity : 0 ≤ |c| / c₀)
      linarith
    have h1_le_prod : 1 ≤ (|c| / c₀) ^ η * t ^ η := by
      rw [← Real.mul_rpow (by positivity) ht0.le]
      exact Real.one_le_rpow hprod_ge1 hη0.le
    have hC_ge_ratio : (|c| / c₀) ^ η ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hL_le : (L : ℝ) ≤ (|c| / c₀) ^ η * ((L : ℝ) * t ^ η) := by
      nlinarith [mul_le_mul_of_nonneg_left h1_le_prod hL_pos.le]
    nlinarith [htriv, hL_le, hC_ge_ratio, hS1_nn, hS2_nn, hS3_nn]
  push Not at hlarge_t
  set lam : ℝ := |c| * t
  have hlam0 : 0 < lam := by positivity
  set P : Polynomial ℝ := if 0 < c then Q else -Q
  have hP_deg : P.natDegree = r := by
    dsimp [P]; split_ifs
    · exact hQ_deg
    · rw [Polynomial.natDegree_neg, hQ_deg]
  have hP_lead : P.leadingCoeff = lam := by
    dsimp [P, lam]; split_ifs with hc_pos
    · rw [hQ_lead, abs_of_pos hc_pos]
    · have hc_neg : c < 0 := lt_of_le_of_ne (le_of_not_gt hc_pos) hc
      rw [Polynomial.leadingCoeff_neg, hQ_lead, abs_of_neg hc_neg, neg_mul]
  have hnorm_eq :
      ‖∑ j ∈ Finset.range L, Complex.exp (Complex.I * ((Q.eval (j : ℝ) : ℝ) : ℂ))‖ =
        ‖∑ j ∈ Finset.range L, Complex.exp (Complex.I * ((P.eval (j : ℝ) : ℝ) : ℂ))‖ := by
    dsimp [P]; split_ifs
    · rfl
    · simp only [Polynomial.eval_neg]
      exact (norm_sum_exp_I_mul_neg L (fun j ↦ Q.eval (j : ℝ))).symm
  rw [hnorm_eq]
  have hP_bound := hsmall hlam0 hlarge_t P hP_deg hP_lead hL
  set K_c : ℝ := max (|c| ^ η₀) (|c| ^ (-η₀))
  have hKc_ge_pos : |c| ^ η₀ ≤ K_c := le_max_left _ _
  have hKc_ge_neg : |c| ^ (-η₀) ≤ K_c := le_max_right _ _
  have hKc_ge1 : 1 ≤ K_c := by
    rcases le_or_gt 1 |c| with hc1 | hc1
    · exact (Real.one_le_rpow hc1 hη₀_pos.le).trans hKc_ge_pos
    · exact (Real.one_le_rpow_of_pos_of_le_one_of_nonpos habs_c hc1.le
        (by linarith)).trans hKc_ge_neg
  have ht_pow : t ^ η₀ ≤ t ^ η := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hη_lt.le
  have hL_pow : (L : ℝ) ^ (1 - η₀) ≤ (L : ℝ) ^ (1 - η) :=
    Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith)
  have hphase_pow : t ^ (-η₀) * (L : ℝ) ^ (1 - (r : ℝ) * η₀) ≤
      t ^ (-η) * (L : ℝ) ^ (1 - (r : ℝ) * η) := by
    rw [hid_phase η₀, hid_phase η]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hphase (by linarith)) hL_pos.le
  have h1 : (L : ℝ) * lam ^ η₀ ≤ K_c * ((L : ℝ) * t ^ η) := by
    dsimp [lam]; rw [Real.mul_rpow habs_c.le ht0.le]
    calc (L : ℝ) * (|c| ^ η₀ * t ^ η₀) = |c| ^ η₀ * ((L : ℝ) * t ^ η₀) := by ring
      _ ≤ K_c * ((L : ℝ) * t ^ η) :=
          mul_le_mul hKc_ge_pos (mul_le_mul_of_nonneg_left ht_pow hL_pos.le)
            (by positivity) (by linarith)
  have h2 : (L : ℝ) ^ (1 - η₀) ≤ K_c * (L : ℝ) ^ (1 - η) :=
    hL_pow.trans (le_mul_of_one_le_left hS2_nn hKc_ge1)
  have h3 : lam ^ (-η₀) * (L : ℝ) ^ (1 - (r : ℝ) * η₀) ≤
      K_c * (t ^ (-η) * (L : ℝ) ^ (1 - (r : ℝ) * η)) := by
    dsimp [lam]; rw [Real.mul_rpow habs_c.le ht0.le, mul_assoc]
    exact mul_le_mul hKc_ge_neg hphase_pow (by positivity) (by linarith)
  have hC_ge_C0Kc : C₀ * K_c ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  calc ‖∑ j ∈ Finset.range L, Complex.exp (Complex.I * ((P.eval (j : ℝ) : ℝ) : ℂ))‖
      ≤ C₀ * ((L : ℝ) * lam ^ η₀ + (L : ℝ) ^ (1 - η₀) +
          lam ^ (-η₀) * (L : ℝ) ^ (1 - (r : ℝ) * η₀)) := hP_bound
    _ ≤ C₀ * (K_c * ((L : ℝ) * t ^ η + (L : ℝ) ^ (1 - η) +
          t ^ (-η) * (L : ℝ) ^ (1 - (r : ℝ) * η))) :=
        mul_le_mul_of_nonneg_left (by linarith) hC₀_pos.le
    _ = (C₀ * K_c) * ((L : ℝ) * t ^ η + (L : ℝ) ^ (1 - η) +
          t ^ (-η) * (L : ℝ) ^ (1 - (r : ℝ) * η)) := by ring
    _ ≤ C * ((L : ℝ) * t ^ η + (L : ℝ) ^ (1 - η) +
          t ^ (-η) * (L : ℝ) ^ (1 - (r : ℝ) * η)) :=
        mul_le_mul_of_nonneg_right hC_ge_C0Kc (by positivity)

/-- Concrete degree-`2` specialization of `exists_polynomial_weyl_estimate` for quadratic real
polynomials with leading coefficient `c * t`. -/
theorem exists_quadratic_weyl_estimate :
    ∃ η₀ > (0 : ℝ), ∀ {c : ℝ}, c ≠ 0 → ∀ {η : ℝ}, 0 < η → η < η₀ →
      ∃ C > (0 : ℝ), ∀ {t : ℝ}, 0 < t → t ≤ 1 →
        ∀ (Q : Polynomial ℝ), Q.natDegree = 2 → Q.leadingCoeff = c * t →
          ∀ {L : ℕ}, 1 ≤ L →
            ‖∑ j ∈ Finset.range L, Complex.exp (Complex.I * ((Q.eval (j : ℝ) : ℝ) : ℂ))‖ ≤
              C * ((L : ℝ) * t ^ η + (L : ℝ) ^ (1 - η) +
                t ^ (-η) * (L : ℝ) ^ (1 - 2 * η)) := by
  simpa [Nat.cast_ofNat] using exists_polynomial_weyl_estimate (r := 2) le_rfl

/-- Concrete quadratic Weyl Gauss-sum benchmark: for `Q(X) = (π / 2) X^2` (degree `2`, nonzero
leading coefficient `π / 2`), the four-term exponential sum `∑_{j = 0}^3 exp(i Q(j))` evaluates to
`2 + 2 i` of norm `2 √2 < 4`, exhibiting strict square-root cancellation below the trivial bound
`L = 4`. -/
theorem norm_quadratic_weyl_sum_benchmark :
    let Q : Polynomial ℝ := Polynomial.C (Real.pi / 2) * Polynomial.X ^ 2
    Q.natDegree = 2 ∧ Q.leadingCoeff = Real.pi / 2 ∧
      ‖∑ j ∈ Finset.range 4, Complex.exp (Complex.I * ((Q.eval (j : ℝ) : ℝ) : ℂ))‖ =
        2 * Real.sqrt 2 := by
  intro Q
  have hdeg : Q.natDegree = 2 := by
    dsimp [Q]; rw [Polynomial.natDegree_C_mul_X_pow 2 (Real.pi / 2) (by positivity)]
  have hlead : Q.leadingCoeff = Real.pi / 2 := by
    rw [Polynomial.leadingCoeff, hdeg]; dsimp [Q]; simp
  refine ⟨hdeg, hlead, ?_⟩
  have hsum : ∑ j ∈ Finset.range 4, Complex.exp (Complex.I * ((Q.eval (j : ℝ) : ℝ) : ℂ)) =
      2 + 2 * Complex.I := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    dsimp [Q]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Nat.cast_zero, Nat.cast_one]
    have h0 : Complex.exp (Complex.I * (((Real.pi / 2 * 0 ^ 2 : ℝ) : ℂ))) = 1 := by simp
    have h1 : Complex.exp (Complex.I * (((Real.pi / 2 * 1 ^ 2 : ℝ) : ℂ))) = Complex.I := by
      rw [one_pow, mul_one, mul_comm Complex.I, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two,
        Real.sin_pi_div_two]; simp
    have h2 : Complex.exp (Complex.I * (((Real.pi / 2 * (2 : ℝ) ^ 2 : ℝ) : ℂ))) = 1 := by
      rw [show (Real.pi / 2 * (2 : ℝ) ^ 2 : ℝ) = 2 * Real.pi by ring, mul_comm Complex.I,
        Complex.exp_ofReal_mul_I, Real.cos_two_pi, Real.sin_two_pi]; simp
    have h3 : Complex.exp (Complex.I * (((Real.pi / 2 * (3 : ℝ) ^ 2 : ℝ) : ℂ))) = Complex.I := by
      have h3eq : (Real.pi / 2 * (3 : ℝ) ^ 2 : ℝ) = Real.pi / 2 + 2 * (2 * Real.pi) := by ring
      rw [h3eq, mul_comm Complex.I, Complex.exp_ofReal_mul_I,
        show Real.cos (Real.pi / 2 + 2 * (2 * Real.pi)) = Real.cos (Real.pi / 2) by
          simpa [Nat.cast_ofNat] using Real.cos_add_nat_mul_two_pi (Real.pi / 2) 2,
        show Real.sin (Real.pi / 2 + 2 * (2 * Real.pi)) = Real.sin (Real.pi / 2) by
          simpa [Nat.cast_ofNat] using Real.sin_add_nat_mul_two_pi (Real.pi / 2) 2,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    rw [h0, h1, h2, h3]; ring
  rw [hsum]
  have hnsq : ‖(2 + 2 * Complex.I : ℂ)‖ ^ 2 = (2 * Real.sqrt 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    have hre : (2 + 2 * Complex.I : ℂ).re = 2 := by simp
    have him : (2 + 2 * Complex.I : ℂ).im = 2 := by simp
    rw [Complex.normSq_apply, hre, him, mul_pow, Real.sq_sqrt zero_le_two]; norm_num
  have habs := congrArg Real.sqrt hnsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at habs

end Papers.arxiv_2608_14008
